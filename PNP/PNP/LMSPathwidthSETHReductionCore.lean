/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IPZSERFReductionsAndETHSETH
import PNP.GraphBranchWidthAndTreeWidthCore
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SETH-Tight Pathwidth and Treewidth Lower Bounds: Core Framework and Independent Set (LMS '11/'18)

This module formalizes the core fine-grained pathwidth/treewidth lower-bound framework of
Lokshtanov, Marx, and Saurabh (*SODA '11*, `doi:10.1137/1.9781611973082.61`; *ACM Trans.
Algorithms* 14(2):13, 2018, `doi:10.1145/3170442`, `arXiv:1007.5450`), anchored to
`PNP.IPZSERFReductionsAndETHSETH` and `PNP.GraphBranchWidthAndTreeWidthCore`:

1. **Path Decompositions, Interval Builder, and `tw ≤ pw` (`Section 1`):**
   - Converts `SimpleGraphSpec N` to `FiniteHypergraph`, defines `PathDecomp`, `HasPathWidth`, and
     `pathWidth`, constructs `IntervalPathDecomp` from closed vertex lifetimes `[lo v, hi v]`, and
     proves `hasTreeWidth_of_hasPathWidth`, `treeWidth_le_pathWidth`, and
     `hasBranchWidth_of_hasPathWidth` (`bw ≤ tw + 1 ≤ pw + 1`).

2. **Variable-Count `SETH` Clocking Guard & Arbitrary-Base Transfer (`Section 2`):**
   - Verifies that `kSAT k` is parameterized by the exact Boolean variable count `n` (never by a
     padded bit-length, which would degenerate `SETH` as shown by `padded_param_collapses_exp`),
     defines rational-base exponential time bounds `InBaseTime`, proves the elementary `(b, g)`
     base-`q` block-packing existence lemma (`exists_block_encoding_params`), and proves the general
     `SETH` transfer theorem `not_inBaseTime_of_block_pw_reduction`.

3. **LMS Pathwidth-`n + 3` Independent Set Reduction (`Section 3`):**
   - Formalizes the `P_{2r}` synchronization gadget (`syncPathGraph`) with zero `'ba'` transitions
     and at most one `'a' → 'b'` switch per variable, the `n + 1`-round pigeonhole clean-round
     lemma, the pathwidth-`2` clause-chain gadget `clauseChainGraph`, and the full `k`-SAT to
     Independent Set reduction `lmsScheduleGraph` of pathwidth `≤ n + 3` (independent of `k` and
     `m`), yielding the conditional `(2 - ε)^{pw}` lower bound under `SETH`.

Companion modules `PNP.LMSBlockEncodingColoringCore` and `PNP.LMSDomSetAndCKNSharpnessCore` build
on this framework to prove the `(q - ε)^{pw}` `q`-Coloring, `(3 - ε)^{pw}` Dominating Set, and
Cygan–Kratsch–Nederlof (*J. ACM* 65(3):12, 2018) `(2 + √2 - ε)^{pw}` Hamiltonian Cycle sharpness
bounds together with choice-free finite witnesses.

## References

- Daniel Lokshtanov, Dániel Marx, and Saket Saurabh (2011), *"Known Algorithms on Graphs of Bounded
  Treewidth are Probably Optimal"*, *Proc. 22nd ACM-SIAM SODA*, pp. 777–789
  (`doi:10.1137/1.9781611973082.61`).
- Daniel Lokshtanov, Dániel Marx, and Saket Saurabh (2018), *"Known Algorithms on Graphs of Bounded
  Treewidth Are Probably Optimal"*, *ACM Trans. Algorithms* 14(2):Art. 13 (`doi:10.1145/3170442`,
  `arXiv:1007.5450`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LMSPathwidthSETHReductionCore

open Finset
open PNP.IPZSparsificationCore (Lit Clause CNF Assignment clauseHolds cnfHolds Satisfiable IsKCNF)
open PNP.IPZSERFReductionsAndETHSETH
  (ParamProblem ExpBound TimeModel InTime SubExp InP ETH SETH kSAT clauseList mem_clauseList
   length_clauseList le_mul_of_pow_le add_pow_le_two_pow)
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet HasIndSet)
open PNP.GraphKColoringCNFCore (IsProperKColoring IsKColorable)
open PNP.GraphBranchWidthAndTreeWidthCore
  (FiniteHypergraph BagTree TreeDecomp HasTreeWidth treeWidth treeWidth_le_of_hasTreeWidth
   hasTreeWidth_treeWidth HasBranchWidth branchWidth bw_le_tw_plus_one bagCard)
open PNP.DAGResolutionWidthSize (memBool dedupLits length_dedupLits_le)

/-! ## Section 1: Simple-Graph Hypergraphs, Path Decompositions, & `tw ≤ pw` -/

private theorem memBool_eq_true_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memBool]
  | cons y ys ih =>
      simp only [memBool, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      exact ⟨fun h => h.elim Or.inl (fun hy => Or.inr (ih.mp hy)),
        fun h => h.elim Or.inl (fun hy => Or.inr (ih.mpr hy))⟩

/-- Canonical duplicate-free list of undirected edges `(u, v)` (`u < v`) of `G`. -/
def simpleGraphEdges {N : ℕ} (G : SimpleGraphSpec N) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun u =>
    ((List.finRange N).filter fun v => decide (u < v) && G.adj u v).map fun v => (u, v)

/-- Membership characterization for `simpleGraphEdges G`. -/
theorem mem_simpleGraphEdges_iff {N : ℕ} (G : SimpleGraphSpec N) (e : Fin N × Fin N) :
    e ∈ simpleGraphEdges G ↔ e.1 < e.2 ∧ G.adj e.1 e.2 = true := by
  simp only [simpleGraphEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨u, v, ⟨huv, hadj⟩, hEq⟩
    cases hEq
    exact ⟨huv, hadj⟩
  · rintro ⟨huv, hadj⟩
    exact ⟨e.1, e.2, ⟨huv, hadj⟩, Prod.mk.eta⟩

/-- View a `SimpleGraphSpec N` as a rank-`≤ 2` `FiniteHypergraph`. -/
def simpleGraphToHypergraph {N : ℕ} (G : SimpleGraphSpec N) : FiniteHypergraph where
  numV := N
  numE := (simpleGraphEdges G).length
  inc e v :=
    let es := simpleGraphEdges G
    let p := es[e.val]'e.isLt
    decide (p.1 = v) || decide (p.2 = v)

/-- Every hyperedge of `simpleGraphToHypergraph G` corresponds to an adjacent pair in `G`. -/
theorem simpleGraphToHypergraph_edge_adj {N : ℕ} (G : SimpleGraphSpec N)
    (e : Fin (simpleGraphToHypergraph G).numE) :
    let es := simpleGraphEdges G
    let p := es[e.val]'e.isLt
    p.1 < p.2 ∧ G.adj p.1 p.2 = true :=
  (mem_simpleGraphEdges_iff G _).mp (List.getElem_mem e.isLt)

/-- Characterization of incidence in `simpleGraphToHypergraph G`. -/
theorem simpleGraphToHypergraph_inc_iff {N : ℕ} (G : SimpleGraphSpec N)
    (e : Fin (simpleGraphToHypergraph G).numE) (v : Fin N) :
    let es := simpleGraphEdges G
    (simpleGraphToHypergraph G).inc e v = true ↔
      (es[e.val]'e.isLt).1 = v ∨ (es[e.val]'e.isLt).2 = v := by
  simp [simpleGraphToHypergraph]
  exact Iff.rfl

/-- A **Path Decomposition** of a `FiniteHypergraph H`: a nonempty linear sequence of vertex bags
covering every vertex and hyperedge and satisfying the closed-interval running-intersection
property. -/
structure PathDecomp (H : FiniteHypergraph) where
  -- Linear sequence of vertex bags.
  bags : List (List (Fin H.numV))
  -- The bag sequence is nonempty.
  nonempty : bags ≠ []
  -- Every vertex appears in at least one bag.
  vert_covered : ∀ v : Fin H.numV, ∃ i : ℕ, ∃ hi : i < bags.length, v ∈ bags[i]'hi
  -- Every hyperedge is entirely contained in at least one bag.
  edge_covered : ∀ e : Fin H.numE, ∃ i : ℕ, ∃ hi : i < bags.length,
    ∀ v : Fin H.numV, H.inc e v = true → v ∈ bags[i]'hi
  -- Interval running-intersection property: bags containing `v` form a contiguous interval.
  interval_ri : ∀ (v : Fin H.numV) (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k < bags.length),
    v ∈ bags[i]'(by omega) → v ∈ bags[k]'hk → v ∈ bags[j]'(by omega)

/-- Maximum distinct-vertex bag cardinality in a bag list. -/
def maxListBagCard {numV : ℕ} (bags : List (List (Fin numV))) : ℕ :=
  bags.foldl (fun m b => max m (bagCard b)) 0

/-- Width of a `PathDecomp H`: `max |bag| - 1`. -/
def PathDecomp.width {H : FiniteHypergraph} (pd : PathDecomp H) : ℕ :=
  maxListBagCard pd.bags - 1

/-- Existence of a path decomposition of `H` of width at most `k`. -/
def HasPathWidth (H : FiniteHypergraph) (k : ℕ) : Prop :=
  ∃ pd : PathDecomp H, pd.width ≤ k

/-- Trivial one-bag path decomposition of `H` containing all vertices (`width ≤ H.numV - 1`). -/
def trivialPathDecomp (H : FiniteHypergraph) : PathDecomp H where
  bags := [List.finRange H.numV]
  nonempty := by simp
  vert_covered v := ⟨0, by simp, List.mem_finRange v⟩
  edge_covered e := ⟨0, by simp, fun v _ => List.mem_finRange v⟩
  interval_ri v i j k hij hjk hk hi _ := by
    have hi0 : i = 0 := by simp at hk; omega
    have hj0 : j = 0 := by simp at hk; omega
    subst hi0; subst hj0; exact hi

/-- `trivialPathDecomp H` has width at most `H.numV - 1`. -/
theorem trivialPathDecomp_width_le (H : FiniteHypergraph) :
    (trivialPathDecomp H).width ≤ H.numV - 1 := by
  dsimp only [PathDecomp.width, trivialPathDecomp, maxListBagCard, List.foldl_cons, List.foldl_nil,
    bagCard]
  rw [Nat.zero_max]
  have h1 : (dedupLits (List.finRange H.numV)).length ≤ (List.finRange H.numV).length :=
    length_dedupLits_le _
  rw [List.length_finRange] at h1
  omega

/-- Intrinsic pathwidth `pw(H)` of a finite hypergraph `H`. -/
noncomputable def pathWidth (H : FiniteHypergraph) : ℕ := by
  classical
  exact Nat.find (⟨H.numV - 1, trivialPathDecomp H, trivialPathDecomp_width_le H⟩ :
    ∃ k : ℕ, HasPathWidth H k)

/-- `HasPathWidth H k` implies `pathWidth H ≤ k`. -/
theorem pathWidth_le_of_hasPathWidth {H : FiniteHypergraph} {k : ℕ}
    (h : HasPathWidth H k) : pathWidth H ≤ k := by
  classical
  exact Nat.find_min' _ h

/-- `HasPathWidth H (pathWidth H)` holds for every finite hypergraph `H`. -/
theorem hasPathWidth_pathWidth (H : FiniteHypergraph) : HasPathWidth H (pathWidth H) := by
  classical
  exact Nat.find_spec _

/-- Helper: bound `foldl max` by a uniform upper bound `M`. -/
theorem maxListBagCard_le_of_forall {numV : ℕ} (bags : List (List (Fin numV))) (M : ℕ)
    (h : ∀ b ∈ bags, bagCard b ≤ M) : maxListBagCard bags ≤ M := by
  unfold maxListBagCard
  suffices ∀ init, init ≤ M → bags.foldl (fun m b => max m (bagCard b)) init ≤ M from
    this 0 (Nat.zero_le M)
  induction bags with
  | nil => intro init hi; exact hi
  | cons b bs ih =>
      intro init hi
      dsimp only [List.foldl_cons]
      exact ih (fun x hx => h x (List.mem_cons_of_mem b hx)) (max init (bagCard b))
        (Nat.max_le.mpr ⟨hi, h b List.mem_cons_self⟩)

/-- Helper: every bag has `bagCard b ≤ b.length`. -/
theorem bagCard_le_length {numV : ℕ} (b : List (Fin numV)) : bagCard b ≤ b.length :=
  length_dedupLits_le b

/-- Convert a nonempty bag list into a linear chain `BagTree`. -/
def chainBagTree {numV : ℕ} : (bags : List (List (Fin numV))) → bags ≠ [] → BagTree numV
  | [b], _ => .node b []
  | b :: b' :: bs, _ => .node b [chainBagTree (b' :: bs) (by simp)]

private theorem chainBagTree_allBags {numV : ℕ} :
    ∀ (bags : List (List (Fin numV))) (hne : bags ≠ []),
      (chainBagTree bags hne).allBags = bags
  | [b], _ => by simp [chainBagTree, BagTree.allBags_node]
  | b :: b' :: bs, _ => by
      simp only [chainBagTree, BagTree.allBags_node, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [chainBagTree_allBags (b' :: bs) (by simp)]

private theorem chainBagTree_maxBagCard_le {numV : ℕ} (bags : List (List (Fin numV)))
    (hne : bags ≠ []) (M : ℕ) (h : ∀ b ∈ bags, bagCard b ≤ M) :
    (chainBagTree bags hne).maxBagCard ≤ M := by
  refine BagTree.maxBagCard_le_of_allBags M _ fun b hb => ?_
  rw [chainBagTree_allBags] at hb
  exact h b hb

private theorem chainBagTree_maxBagCard_eq_aux {numV : ℕ} :
    ∀ (bags : List (List (Fin numV))) (hne : bags ≠ []) (init : ℕ),
      max init (chainBagTree bags hne).maxBagCard =
        bags.foldl (fun m b => max m (bagCard b)) init
  | [b], _, init => by
      simp [chainBagTree, BagTree.maxBagCard_node]
  | b :: b' :: bs, _, init => by
      dsimp only [chainBagTree]
      rw [BagTree.maxBagCard_node, List.foldl_cons, List.foldl_nil, Nat.zero_max,
        ← Nat.max_assoc, chainBagTree_maxBagCard_eq_aux (b' :: bs) (by simp) (max init (bagCard b))]
      rfl

/-- Exact bag-cardinality equality between `chainBagTree` and `maxListBagCard`. -/
theorem chainBagTree_maxBagCard_eq {numV : ℕ} (bags : List (List (Fin numV))) (hne : bags ≠ []) :
    (chainBagTree bags hne).maxBagCard = maxListBagCard bags := by
  have h := chainBagTree_maxBagCard_eq_aux bags hne 0
  simpa [maxListBagCard] using h

private theorem chainBagTree_hasVert_iff {numV : ℕ} (v : Fin numV)
    (bags : List (List (Fin numV))) (hne : bags ≠ []) :
    (chainBagTree bags hne).hasVert v = true ↔ ∃ b ∈ bags, v ∈ b := by
  rw [BagTree.hasVert_iff_mem_allBags, chainBagTree_allBags]

private theorem chainBagTree_coversHyperedge_iff (H : FiniteHypergraph) (e : Fin H.numE) :
    ∀ (bags : List (List (Fin H.numV))) (hne : bags ≠ []),
      (chainBagTree bags hne).coversHyperedge H e = true ↔
        ∃ b ∈ bags, ∀ v : Fin H.numV, H.inc e v = true → v ∈ b
  | [b], _ => by
      simp only [chainBagTree, BagTree.coversHyperedge_node, List.any_nil, Bool.or_false,
        List.all_eq_true, List.mem_singleton, exists_eq_left]
      constructor
      · intro h v hv
        exact memBool_eq_true_iff.mp (h v (by simp [FiniteHypergraph.incVerts, hv]))
      · intro h v hv
        simp only [FiniteHypergraph.incVerts, PNP.GraphBranchWidthAndTreeWidthCore.mem_canonSubset] at hv
        exact memBool_eq_true_iff.mpr (h v hv)
  | b :: b' :: bs, _ => by
      dsimp only [chainBagTree]
      rw [BagTree.coversHyperedge_node]
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, List.all_eq_true]
      rw [chainBagTree_coversHyperedge_iff H e (b' :: bs) (by simp)]
      constructor
      · rintro (h | ⟨b0, hb0, hv⟩)
        · refine ⟨b, List.mem_cons_self, fun v hv => memBool_eq_true_iff.mp
            (h v (by simp [FiniteHypergraph.incVerts, hv]))⟩
        · exact ⟨b0, List.mem_cons_of_mem b hb0, hv⟩
      · rintro ⟨b0, hb0, hv⟩
        rcases List.mem_cons.mp hb0 with rfl | hb0'
        · left
          intro v hvm
          simp only [FiniteHypergraph.incVerts,
            PNP.GraphBranchWidthAndTreeWidthCore.mem_canonSubset] at hvm
          exact memBool_eq_true_iff.mpr (hv v hvm)
        · exact Or.inr ⟨b0, hb0', hv⟩

private theorem chainBagTree_localRI {numV : ℕ} (v : Fin numV) :
    ∀ (bags : List (List (Fin numV))) (hne : bags ≠ []),
      (∀ (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k < bags.length),
        v ∈ bags[i]'(by omega) → v ∈ bags[k]'hk → v ∈ bags[j]'(by omega)) →
      (chainBagTree bags hne).LocalRI v
  | [b], _, _ => by
      rw [chainBagTree, BagTree.localRI_node]
      exact ⟨by simp, by simp, by simp⟩
  | b :: b' :: bs, _, hri => by
      rw [chainBagTree, BagTree.localRI_node]
      let tail := b' :: bs
      have hsub : ∀ (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k < tail.length),
          v ∈ tail[i]'(by omega) → v ∈ tail[k]'hk → v ∈ tail[j]'(by omega) := by
        intro i j k hij hjk hk hi hkv
        have hk' : k + 1 < (b :: b' :: bs).length := by dsimp [tail] at hk; simp at hk ⊢; omega
        have := hri (i + 1) (j + 1) (k + 1) (by omega) (by omega) hk' hi hkv
        simpa [tail] using this
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        rw [List.mem_singleton] at hc
        subst hc
        exact chainBagTree_localRI v (b' :: bs) (by simp) hsub
      · intro c hc hvb hvc
        rw [List.mem_singleton] at hc
        subst hc
        rw [chainBagTree_hasVert_iff] at hvc
        obtain ⟨b0, hb0, hvb0⟩ := hvc
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hb0
        have hidx' : idx + 1 < (b :: b' :: bs).length := by simp at hidx ⊢; omega
        have h1 := hri 0 1 (idx + 1) (by omega) (by omega) hidx' hvb hvb0
        cases bs with
        | nil => simpa [chainBagTree, BagTree.bag] using h1
        | cons b'' bs' => simpa [chainBagTree, BagTree.bag] using h1
      · intro i j hi hj hij _ _
        simp at hi hj
        omega

/-- Convert any `PathDecomp H` into a `TreeDecomp H` of identical width. -/
def PathDecomp.toTreeDecomp {H : FiniteHypergraph} (pd : PathDecomp H) : TreeDecomp H where
  root := chainBagTree pd.bags pd.nonempty
  vert_covered v := by
    rw [chainBagTree_hasVert_iff]
    obtain ⟨i, hi, hvi⟩ := pd.vert_covered v
    exact ⟨pd.bags[i]'hi, List.getElem_mem hi, hvi⟩
  edge_covered e := by
    rw [chainBagTree_coversHyperedge_iff]
    obtain ⟨i, hi, hei⟩ := pd.edge_covered e
    exact ⟨pd.bags[i]'hi, List.getElem_mem hi, hei⟩
  running_intersection v := chainBagTree_localRI v pd.bags pd.nonempty (pd.interval_ri v)

/-- `pd.toTreeDecomp` preserves width identically. -/
theorem PathDecomp.toTreeDecomp_width {H : FiniteHypergraph} (pd : PathDecomp H) :
    pd.toTreeDecomp.width = pd.width := by
  dsimp only [TreeDecomp.width, PathDecomp.width, PathDecomp.toTreeDecomp]
  rw [chainBagTree_maxBagCard_eq]

/-- **Pathwidth bounds treewidth (`HasPathWidth H k → HasTreeWidth H k`).** -/
theorem hasTreeWidth_of_hasPathWidth {H : FiniteHypergraph} {k : ℕ}
    (h : HasPathWidth H k) : HasTreeWidth H k := by
  obtain ⟨pd, hpd⟩ := h
  exact ⟨pd.toTreeDecomp, by rw [pd.toTreeDecomp_width]; exact hpd⟩

/-- **Intrinsic `tw(H) ≤ pw(H)`** for every finite hypergraph `H`. -/
theorem treeWidth_le_pathWidth (H : FiniteHypergraph) : treeWidth H ≤ pathWidth H :=
  treeWidth_le_of_hasTreeWidth (hasTreeWidth_of_hasPathWidth (hasPathWidth_pathWidth H))

/-- **Pathwidth bounds branchwidth (`HasPathWidth H k → HasBranchWidth H (k + 1)`).** -/
theorem hasBranchWidth_of_hasPathWidth {H : FiniteHypergraph} {k : ℕ}
    (h : HasPathWidth H k) : HasBranchWidth H (k + 1) :=
  bw_le_tw_plus_one (hasTreeWidth_of_hasPathWidth h)

/-- Construct a `PathDecomp` of `simpleGraphToHypergraph G` directly from explicit closed vertex
lifetimes `[lo v, hi v]` inside `{0, ..., numBags - 1}` where every edge has a witnessing bag
inside both endpoint intervals. -/
def intervalPathDecomp {N : ℕ} (G : SimpleGraphSpec N) (numBags : ℕ) (hnum : 0 < numBags)
    (lo hi : Fin N → ℕ)
    (hlo_le : ∀ v : Fin N, lo v ≤ hi v)
    (hhi_lt : ∀ v : Fin N, hi v < numBags)
    (hedge : ∀ u v : Fin N, G.adj u v = true →
      ∃ t < numBags, lo u ≤ t ∧ t ≤ hi u ∧ lo v ≤ t ∧ t ≤ hi v) :
    PathDecomp (simpleGraphToHypergraph G) where
  bags := (List.range numBags).map fun t =>
    (List.finRange N).filter fun v => decide (lo v ≤ t ∧ t ≤ hi v)
  nonempty := by
    intro h
    have hlen := congrArg List.length h
    simp at hlen
    omega
  vert_covered v := by
    let v' : Fin N := v
    let bs := (List.range numBags).map fun t =>
      (List.finRange N).filter fun w => decide (lo w ≤ t ∧ t ≤ hi w)
    refine ⟨lo v', by simp; exact lt_of_le_of_lt (hlo_le v') (hhi_lt v'), ?_⟩
    change v' ∈ bs[lo v']'(by simp [bs]; exact lt_of_le_of_lt (hlo_le v') (hhi_lt v'))
    dsimp only [bs]
    rw [List.getElem_map, List.getElem_range, List.mem_filter]
    exact ⟨List.mem_finRange v', decide_eq_true ⟨le_refl _, hlo_le v'⟩⟩
  edge_covered e := by
    have hadj := simpleGraphToHypergraph_edge_adj G e
    let es := simpleGraphEdges G
    set p := es[e.val]'e.isLt
    obtain ⟨t, ht, hlu, hhu, hlv, hhv⟩ := hedge p.1 p.2 hadj.2
    let bs := (List.range numBags).map fun t =>
      (List.finRange N).filter fun w => decide (lo w ≤ t ∧ t ≤ hi w)
    refine ⟨t, by simp; exact ht, fun v hv => ?_⟩
    let v' : Fin N := v
    change v' ∈ bs[t]'(by simp [bs]; exact ht)
    dsimp only [bs]
    rw [List.getElem_map, List.getElem_range, List.mem_filter]
    refine ⟨List.mem_finRange v', decide_eq_true ?_⟩
    rcases (simpleGraphToHypergraph_inc_iff G e v).mp hv with h1 | h2
    · have h1' : p.1 = v' := h1
      rw [← h1']; exact ⟨hlu, hhu⟩
    · have h2' : p.2 = v' := h2
      rw [← h2']; exact ⟨hlv, hhv⟩
  interval_ri v i j k hij hjk hk hvi hvk := by
    let v' : Fin N := v
    let bs := (List.range numBags).map fun t =>
      (List.finRange N).filter fun v => decide (lo v ≤ t ∧ t ≤ hi v)
    have hlen : bs.length = numBags := by simp [bs]
    have hk' : k < bs.length := hk
    have hi : i < bs.length := by omega
    have hj : j < bs.length := by omega
    change v' ∈ bs[i]'hi at hvi
    change v' ∈ bs[k]'hk' at hvk
    change v' ∈ bs[j]'hj
    dsimp only [bs] at hvi hvk ⊢
    rw [List.getElem_map, List.getElem_range, List.mem_filter] at hvi hvk ⊢
    have h1 := of_decide_eq_true hvi.2
    have h2 := of_decide_eq_true hvk.2
    exact ⟨List.mem_finRange v', decide_eq_true ⟨by omega, by omega⟩⟩

/-- Width bound for `intervalPathDecomp` whenever at most `W` vertices are active at each bag. -/
theorem intervalPathDecomp_width_le {N : ℕ} (G : SimpleGraphSpec N) (numBags : ℕ) (hnum : 0 < numBags)
    (lo hi : Fin N → ℕ)
    (hlo_le : ∀ v : Fin N, lo v ≤ hi v)
    (hhi_lt : ∀ v : Fin N, hi v < numBags)
    (hedge : ∀ u v : Fin N, G.adj u v = true →
      ∃ t < numBags, lo u ≤ t ∧ t ≤ hi u ∧ lo v ≤ t ∧ t ≤ hi v)
    (W : ℕ)
    (hcard : ∀ t < numBags,
      ((List.finRange N).filter fun v => decide (lo v ≤ t ∧ t ≤ hi v)).length ≤ W) :
    (intervalPathDecomp G numBags hnum lo hi hlo_le hhi_lt hedge).width ≤ W - 1 := by
  dsimp only [PathDecomp.width, intervalPathDecomp]
  have hle : maxListBagCard ((List.range numBags).map fun t =>
      (List.finRange N).filter fun v => decide (lo v ≤ t ∧ t ≤ hi v)) ≤ W := by
    refine maxListBagCard_le_of_forall _ W fun b hb => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    rw [List.mem_range] at ht
    exact Nat.le_trans (bagCard_le_length _) (hcard t ht)
  exact Nat.sub_le_sub_right hle 1

/-! ## Section 2: Variable-Count `SETH` Clocking Guard & Arbitrary-Base Exponential Transfer -/

/-- **Variable-Count `SETH` Clocking Guard:** `kSAT k` is parameterized strictly by the exact
number of Boolean variables `n`, never by a padded encoding length. -/
theorem kSAT_param_eq_varCount (k : ℕ) (x : (kSAT k).Inst) : (kSAT k).param x = x.1 := rfl

/-- Reparameterizing a problem by squaring its parameter (`param' x = (param x)^2`) makes even a
naive `2 ^ (param x)` algorithm sub-exponential in the padded parameter `param'`: this illustrates
why `SETH` MUST be clocked by exact variable count `n` rather than padded encoding length. -/
theorem padded_param_collapses_exp (A : ParamProblem) (T : A.Inst → ℕ)
    (hT : ∃ K c : ℕ, ∀ x, T x ≤ K * 2 ^ A.param x * (A.size x + 1) ^ c) :
    let A_pad : ParamProblem :=
      { Inst := A.Inst, param := fun x => A.param x * A.param x, size := A.size, Yes := A.Yes }
    ∀ b : ℕ, 1 ≤ b → ExpBound A_pad 1 b T := by
  intro A_pad b hb
  obtain ⟨K, c, hK⟩ := hT
  refine ⟨K ^ b * 2 ^ (b * b), c * b, fun x => ?_⟩
  have hquad : b * A.param x ≤ b * b + A.param x * A.param x := by
    by_cases h : A.param x ≤ b
    · have : b * A.param x ≤ b * b := Nat.mul_le_mul_left b h
      omega
    · have h' : b ≤ A.param x := by omega
      have : b * A.param x ≤ A.param x * A.param x := Nat.mul_le_mul_right (A.param x) h'
      omega
  have hpow : (2 ^ A.param x) ^ b ≤ 2 ^ (b * b) * 2 ^ (1 * (A.param x * A.param x)) := by
    rw [← pow_mul, ← pow_add, one_mul, mul_comm (A.param x) b]
    exact Nat.pow_le_pow_right (by norm_num) hquad
  calc T x ^ b ≤ (K * 2 ^ A.param x * (A.size x + 1) ^ c) ^ b := Nat.pow_le_pow_left (hK x) b
    _ = K ^ b * (2 ^ A.param x) ^ b * (A.size x + 1) ^ (c * b) := by
        rw [mul_pow, mul_pow, pow_mul]
    _ ≤ K ^ b * (2 ^ (b * b) * 2 ^ (1 * (A.param x * A.param x))) * (A.size x + 1) ^ (c * b) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = K ^ b * 2 ^ (b * b) * 2 ^ (1 * A_pad.param x) * (A_pad.size x + 1) ^ (c * b) := by
        dsimp only [A_pad]; ring

/-- Rational-base exponential time bound `T x ≤ K * (num / den) ^ (param x) * (size x + 1) ^ c`,
stated without division as `T x * den ^ (param x) ≤ K * num ^ (param x) * (size x + 1) ^ c`. -/
def BaseExpBound (A : ParamProblem) (num den : ℕ) (T : A.Inst → ℕ) : Prop :=
  ∃ K c : ℕ, ∀ x, T x * den ^ A.param x ≤ K * num ^ A.param x * (A.size x + 1) ^ c

/-- `A` is decidable in model `M` within rational base `(num / den) ^ (param x) * poly(size)`. -/
def InBaseTime (M : TimeModel) (A : ParamProblem) (num den : ℕ) : Prop :=
  ∃ T : A.Inst → ℕ, BaseExpBound A num den T ∧ M.Decides A T

/-- Bernoulli lower bound over `ℕ`: `(a + 1) ^ k ≥ a ^ k + k * a ^ (k - 1)` for `k ≥ 1`. -/
theorem nat_bernoulli_succ_pow (a : ℕ) : ∀ k : ℕ, 1 ≤ k → a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := nat_bernoulli_succ_pow a (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have h1 : (a + 1) ^ (k + 2) = (a + 1) ^ (k + 1) * (a + 1) := by rw [pow_succ]
      rw [h1]
      have h2 : (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) ≤ (a + 1) ^ (k + 1) * (a + 1) :=
        Nat.mul_le_mul_right _ ih
      have h3 : a ^ (k + 2) + (k + 2) * a ^ (k + 1) ≤
          (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) := by
        have hpow : a ^ (k + 2) = a ^ (k + 1) * a := by rw [pow_succ]
        have hpow2 : a ^ (k + 1) = a ^ k * a := by rw [pow_succ]
        rw [hpow, hpow2]
        have hdist : (a ^ k * a + (k + 1) * a ^ k) * (a + 1) =
            a ^ k * a * a + (k + 2) * (a ^ k * a) + (k + 1) * a ^ k := by ring
        omega
      exact Nat.le_trans h3 h2

/-- `(a + 1) ^ a ≥ 2 * a ^ a` for all `a ≥ 1`. -/
theorem two_mul_pow_le_succ_pow (a : ℕ) (ha : 1 ≤ a) : 2 * a ^ a ≤ (a + 1) ^ a := by
  have h := nat_bernoulli_succ_pow a a ha
  have ha_pow : a * a ^ (a - 1) = a ^ a := by
    cases a with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  rw [ha_pow] at h
  omega

/-- **Base-`q` `(b, g)` Block-Packing Parameter Existence Lemma:**
For every integer base `q ≥ 2` and every rational base `num / den < q` (`1 ≤ den`,
`num < q * den`), there exist integers `b ≥ 2` and `g ≥ 1` such that:
1. `2 ^ b ≤ q ^ g` (injective block encoding of `b` Boolean variables into `g` base-`q` states);
2. `num ^ (g * b) ≤ den ^ (g * b) * 2 ^ ((b - 1) * b)` (`(num / den) ^ (g / b) ≤ 2 ^ (1 - 1/b)`). -/
theorem exists_block_encoding_params {q num den : ℕ} (hq : 2 ≤ q) (hden : 1 ≤ den)
    (hlt : num < q * den) :
    ∃ b g : ℕ, 2 ≤ b ∧ 1 ≤ g ∧ 2 ^ b ≤ q ^ g ∧
      num ^ (g * b) ≤ den ^ (g * b) * 2 ^ ((b - 1) * b) := by
  by_cases hnum : num = 0
  · subst hnum
    refine ⟨2, 2, le_refl 2, by omega, ?_, by simp⟩
    have : 2 * 2 ≤ q * q := Nat.mul_le_mul hq hq
    simpa [pow_two] using this
  · have hnum1 : 1 ≤ num := by omega
    set g := 3 * num with hg_def
    have hg3 : 3 ≤ g := by omega
    have hq_pow : 8 ≤ q ^ g := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg3
        _ ≤ q ^ g := Nat.pow_le_pow_left hq g
    set b := Nat.log 2 (q ^ g) with hb_def
    have hb3 : 3 ≤ b := by
      rw [hb_def, Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      exact hq_pow
    have h2b_le : 2 ^ b ≤ q ^ g := Nat.pow_log_le_self 2 (by omega)
    have hq_lt : q ^ g < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) (q ^ g)
    have hsucc : 2 * num ^ num ≤ (num + 1) ^ num := two_mul_pow_le_succ_pow num hnum1
    have hcube : 8 * num ^ g ≤ (q * den) ^ g := by
      have h1 : (2 * num ^ num) ^ 3 ≤ ((num + 1) ^ num) ^ 3 := Nat.pow_le_pow_left hsucc 3
      have h2 : ((num + 1) ^ num) ^ 3 ≤ (q * den) ^ g := by
        rw [← pow_mul, hg_def, mul_comm num 3]
        exact Nat.pow_le_pow_left (by omega) (3 * num)
      have h3 : (2 * num ^ num) ^ 3 = 8 * num ^ g := by
        rw [mul_pow, ← pow_mul, hg_def, mul_comm num 3]; norm_num
      omega
    have hstep : 2 * num ^ g ≤ 2 ^ b * den ^ g := by
      rw [mul_pow] at hcube
      have hlt2 : q ^ g * den ^ g < 2 ^ (b + 1) * den ^ g :=
        Nat.mul_lt_mul_of_pos_right hq_lt (Nat.pow_pos hden)
      rw [pow_succ] at hlt2
      have h2eq : 2 ^ b * 2 * den ^ g = 2 * (2 ^ b * den ^ g) := by ring
      omega
    have hpowb : (2 * num ^ g) ^ b ≤ (2 ^ b * den ^ g) ^ b := Nat.pow_le_pow_left hstep b
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpowb
    have hsplit : 2 ^ (b * b) = 2 ^ b * 2 ^ ((b - 1) * b) := by
      rw [← pow_add]
      congr 1
      have : b + (b - 1) * b = (1 + (b - 1)) * b := by ring
      rw [this, show 1 + (b - 1) = b by omega]
    rw [hsplit] at hpowb
    have hcancel : 2 ^ b * num ^ (g * b) ≤ 2 ^ b * (den ^ (g * b) * 2 ^ ((b - 1) * b)) := by
      linarith
    have hfinal : num ^ (g * b) ≤ den ^ (g * b) * 2 ^ ((b - 1) * b) :=
      Nat.le_of_mul_le_mul_left hcancel (Nat.pow_pos (by norm_num))
    exact ⟨b, g, by omega, by omega, h2b_le, hfinal⟩

/-- **General Single-Query Block-Encoding Pathwidth Reduction Transfer to `SETH`:**
If for fixed `(b, g)` with `b ≥ 2`, `g ≥ 1` and `num ^ (g * b) ≤ den ^ (g * b) * 2 ^ ((b - 1) * b)`
every `k`-SAT instance `x` maps efficiently in a single query `f x` into problem `P` with
`b * P.param (f x) ≤ g * x.1 + C` and polynomial size, then `InBaseTime M P num den` implies
`InTime M (kSAT k) (b - 1) b`. -/
theorem inTime_kSAT_of_block_pw_reduction {M : TimeModel} {P : ParamProblem} {k b g num den C : ℕ}
    (hb : 2 ≤ b) (hden : 1 ≤ den)
    (hpack : num ^ (g * b) ≤ den ^ (g * b) * 2 ^ ((b - 1) * b))
    (f : (kSAT k).Inst → P.Inst)
    (hcorr : ∀ x, (kSAT k).Yes x ↔ P.Yes (f x))
    (hparam : ∀ x, b * P.param (f x) ≤ g * x.1 + C)
    (S e : ℕ) (hsize : ∀ x, P.size (f x) + 1 ≤ S * ((kSAT k).size x + 1) ^ e)
    (hcomp : ∃ U : (kSAT k).Inst → ℕ, ∃ Ku cu : ℕ,
      (∀ x, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧ M.Computes (fun x => [f x]) U)
    (hP : InBaseTime M P num den) :
    InTime M (kSAT k) (b - 1) b := by
  obtain ⟨U, Ku, cu, hU, hUcomp⟩ := hcomp
  obtain ⟨T, ⟨Kt, ct, hT⟩, hTdec⟩ := hP
  have hdec : M.Decides (kSAT k) (fun x => U x + T (f x)) := by
    have h1 := M.oracle hUcomp (fun x => by
      simp only [List.mem_singleton, exists_eq_left]
      exact hcorr x) hTdec
    simpa [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using h1
  refine ⟨fun x => U x + T (f x), ?_, hdec⟩
  by_cases hnd : num < den
  · -- Polynomial-time regime `num < den`: `T (f x) ≤ Kt * (size(f x) + 1)^ct`.
    have hTpoly : ∀ x, T (f x) ≤ Kt * S ^ ct * ((kSAT k).size x + 1) ^ (e * ct) := by
      intro x
      have h1 := hT (f x)
      have hpow_le : num ^ P.param (f x) ≤ den ^ P.param (f x) :=
        Nat.pow_le_pow_left (by omega) _
      have h2 : T (f x) * den ^ P.param (f x) ≤
          (Kt * (P.size (f x) + 1) ^ ct) * den ^ P.param (f x) := by
        calc T (f x) * den ^ P.param (f x)
            ≤ Kt * num ^ P.param (f x) * (P.size (f x) + 1) ^ ct := h1
          _ ≤ Kt * den ^ P.param (f x) * (P.size (f x) + 1) ^ ct :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
          _ = (Kt * (P.size (f x) + 1) ^ ct) * den ^ P.param (f x) := by ring
      have h3 : T (f x) ≤ Kt * (P.size (f x) + 1) ^ ct :=
        Nat.le_of_mul_le_mul_right h2 (Nat.pow_pos hden)
      have h4 : (P.size (f x) + 1) ^ ct ≤ S ^ ct * ((kSAT k).size x + 1) ^ (e * ct) := by
        calc (P.size (f x) + 1) ^ ct ≤ (S * ((kSAT k).size x + 1) ^ e) ^ ct :=
              Nat.pow_le_pow_left (hsize x) ct
          _ = S ^ ct * ((kSAT k).size x + 1) ^ (e * ct) := by rw [mul_pow, ← pow_mul]
      calc T (f x) ≤ Kt * (P.size (f x) + 1) ^ ct := h3
        _ ≤ Kt * (S ^ ct * ((kSAT k).size x + 1) ^ (e * ct)) := Nat.mul_le_mul_left _ h4
        _ = Kt * S ^ ct * ((kSAT k).size x + 1) ^ (e * ct) := by ring
    refine ⟨(Ku + Kt * S ^ ct) ^ b, (cu + e * ct) * b, fun x => ?_⟩
    set s := (kSAT k).size x + 1
    have hs1 : 1 ≤ s := Nat.succ_pos _
    have hsum : U x + T (f x) ≤ (Ku + Kt * S ^ ct) * s ^ (cu + e * ct) := by
      have h1 : U x ≤ Ku * s ^ (cu + e * ct) :=
        (hU x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega)))
      have h2 : T (f x) ≤ Kt * S ^ ct * s ^ (cu + e * ct) :=
        (hTpoly x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega)))
      linarith
    calc (U x + T (f x)) ^ b ≤ ((Ku + Kt * S ^ ct) * s ^ (cu + e * ct)) ^ b :=
          Nat.pow_le_pow_left hsum b
      _ = (Ku + Kt * S ^ ct) ^ b * 1 * s ^ ((cu + e * ct) * b) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ (Ku + Kt * S ^ ct) ^ b * 2 ^ ((b - 1) * x.1) * s ^ ((cu + e * ct) * b) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.one_le_two_pow)
  · -- Genuine exponential regime `den ≤ num`.
    have hdn : den ≤ num := by omega
    set K2 := Kt ^ (b * b) * num ^ (b * C) * S ^ (ct * (b * b)) + 1
    refine ⟨2 ^ b * (Ku ^ b + K2), cu * b + e * ct * b, fun x => ?_⟩
    set s := (kSAT k).size x + 1
    have hs1 : 1 ≤ s := Nat.succ_pos _
    have hUx : U x ^ b ≤ Ku ^ b * 2 ^ ((b - 1) * x.1) * s ^ (cu * b + e * ct * b) := by
      calc U x ^ b ≤ (Ku * s ^ cu) ^ b := Nat.pow_le_pow_left (hU x) b
        _ = Ku ^ b * 1 * s ^ (cu * b) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ Ku ^ b * 2 ^ ((b - 1) * x.1) * s ^ (cu * b + e * ct * b) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.one_le_two_pow)
              (Nat.pow_le_pow_right hs1 (by omega))
    -- Bound `T (f x) ^ b` via raising to power `b * b` and extracting the `b`-th root.
    set m1 := b * b * P.param (f x)
    set m2 := g * b * x.1 + b * C
    have hm_le : m1 ≤ m2 := by
      have hp := hparam x
      calc m1 = b * (b * P.param (f x)) := by dsimp [m1]; ring
        _ ≤ b * (g * x.1 + C) := Nat.mul_le_mul_left b hp
        _ = m2 := by dsimp [m2]; ring
    have hTbb_raw : T (f x) ^ (b * b) * den ^ m1 ≤
        Kt ^ (b * b) * num ^ m1 * (P.size (f x) + 1) ^ (ct * (b * b)) := by
      have h1 := Nat.pow_le_pow_left (hT (f x)) (b * b)
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h1
      simpa [m1, mul_comm (P.param (f x)) (b * b)] using h1
    have hTbb_m2 : T (f x) ^ (b * b) * den ^ m2 ≤
        Kt ^ (b * b) * num ^ m2 * (P.size (f x) + 1) ^ (ct * (b * b)) := by
      have hmul := Nat.mul_le_mul_right (den ^ (m2 - m1)) hTbb_raw
      have hL : T (f x) ^ (b * b) * den ^ m1 * den ^ (m2 - m1) =
          T (f x) ^ (b * b) * den ^ m2 := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hm_le]
      have hR : num ^ m1 * den ^ (m2 - m1) ≤ num ^ m2 := by
        calc num ^ m1 * den ^ (m2 - m1) ≤ num ^ m1 * num ^ (m2 - m1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdn _)
          _ = num ^ m2 := by rw [← pow_add, Nat.add_sub_of_le hm_le]
      rw [hL] at hmul
      calc T (f x) ^ (b * b) * den ^ m2
          ≤ Kt ^ (b * b) * num ^ m1 * (P.size (f x) + 1) ^ (ct * (b * b)) * den ^ (m2 - m1) :=
            hmul
        _ = Kt ^ (b * b) * (num ^ m1 * den ^ (m2 - m1)) * (P.size (f x) + 1) ^ (ct * (b * b)) := by
            ring
        _ ≤ Kt ^ (b * b) * num ^ m2 * (P.size (f x) + 1) ^ (ct * (b * b)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR)
    have hnum_m2 : num ^ m2 ≤ den ^ (g * b * x.1) * 2 ^ ((b - 1) * b * x.1) * num ^ (b * C) := by
      calc num ^ m2 = (num ^ (g * b)) ^ x.1 * num ^ (b * C) := by
            dsimp [m2]; rw [pow_add, ← pow_mul]
        _ ≤ (den ^ (g * b) * 2 ^ ((b - 1) * b)) ^ x.1 * num ^ (b * C) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpack x.1)
        _ = den ^ (g * b * x.1) * 2 ^ ((b - 1) * b * x.1) * num ^ (b * C) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
    have hden_le : den ^ (g * b * x.1) ≤ den ^ m2 :=
      Nat.pow_le_pow_right hden (by dsimp [m2]; omega)
    have hsize_pow : (P.size (f x) + 1) ^ (ct * (b * b)) ≤
        S ^ (ct * (b * b)) * (s ^ (e * ct * b)) ^ b := by
      calc (P.size (f x) + 1) ^ (ct * (b * b))
          ≤ (S * s ^ e) ^ (ct * (b * b)) := Nat.pow_le_pow_left (hsize x) _
        _ = S ^ (ct * (b * b)) * s ^ (e * (ct * (b * b))) := by rw [mul_pow, ← pow_mul]
        _ = S ^ (ct * (b * b)) * (s ^ (e * ct * b)) ^ b := by
            rw [← pow_mul]; congr 2; ring
    have hTbb_cancel : T (f x) ^ (b * b) * den ^ (g * b * x.1) ≤
        (K2 * (2 ^ ((b - 1) * x.1) * s ^ (e * ct * b)) ^ b) * den ^ (g * b * x.1) := by
      have h1 : T (f x) ^ (b * b) * den ^ (g * b * x.1) ≤ T (f x) ^ (b * b) * den ^ m2 :=
        Nat.mul_le_mul_left _ hden_le
      have h2 := Nat.le_trans h1 hTbb_m2
      have h3 : Kt ^ (b * b) * num ^ m2 * (P.size (f x) + 1) ^ (ct * (b * b)) ≤
          Kt ^ (b * b) * (den ^ (g * b * x.1) * 2 ^ ((b - 1) * b * x.1) * num ^ (b * C)) *
            (S ^ (ct * (b * b)) * (s ^ (e * ct * b)) ^ b) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hnum_m2) hsize_pow
      have h4 : Kt ^ (b * b) * (den ^ (g * b * x.1) * 2 ^ ((b - 1) * b * x.1) * num ^ (b * C)) *
          (S ^ (ct * (b * b)) * (s ^ (e * ct * b)) ^ b) =
          (Kt ^ (b * b) * num ^ (b * C) * S ^ (ct * (b * b))) *
            (2 ^ ((b - 1) * x.1) * s ^ (e * ct * b)) ^ b * den ^ (g * b * x.1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have heq : (b - 1) * x.1 * b = (b - 1) * b * x.1 := by ring
        rw [heq]; ring
      have h5 : Kt ^ (b * b) * num ^ (b * C) * S ^ (ct * (b * b)) ≤ K2 := by dsimp [K2]; omega
      calc T (f x) ^ (b * b) * den ^ (g * b * x.1)
          ≤ Kt ^ (b * b) * num ^ m2 * (P.size (f x) + 1) ^ (ct * (b * b)) := h2
        _ ≤ _ := h3
        _ = _ := h4
        _ ≤ K2 * (2 ^ ((b - 1) * x.1) * s ^ (e * ct * b)) ^ b * den ^ (g * b * x.1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h5)
    have hTbb_clean : (T (f x) ^ b) ^ b ≤ K2 * (2 ^ ((b - 1) * x.1) * s ^ (e * ct * b)) ^ b := by
      rw [← pow_mul]
      exact Nat.le_of_mul_le_mul_right hTbb_cancel (Nat.pow_pos hden)
    have hTb : T (f x) ^ b ≤ K2 * 2 ^ ((b - 1) * x.1) * s ^ (cu * b + e * ct * b) := by
      have hroot := le_mul_of_pow_le (by omega) hTbb_clean
      calc T (f x) ^ b ≤ K2 * (2 ^ ((b - 1) * x.1) * s ^ (e * ct * b)) := hroot
        _ = K2 * 2 ^ ((b - 1) * x.1) * s ^ (e * ct * b) := by ring
        _ ≤ K2 * 2 ^ ((b - 1) * x.1) * s ^ (cu * b + e * ct * b) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega))
    calc (U x + T (f x)) ^ b ≤ 2 ^ b * (U x ^ b + T (f x) ^ b) := add_pow_le_two_pow _ _ _
      _ ≤ 2 ^ b * (Ku ^ b * 2 ^ ((b - 1) * x.1) * s ^ (cu * b + e * ct * b) +
            K2 * 2 ^ ((b - 1) * x.1) * s ^ (cu * b + e * ct * b)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hUx hTb)
      _ = 2 ^ b * (Ku ^ b + K2) * 2 ^ ((b - 1) * (kSAT k).param x) *
            ((kSAT k).size x + 1) ^ (cu * b + e * ct * b) := by
          dsimp only [s, kSAT]; ring

/-- **Master `SETH` Lower-Bound Transfer for `(q - ε)^{pw}`:**
If for every `k ≥ 1` and valid block parameters `(b, g)` (`2 ≤ b`, `1 ≤ g`, `2 ^ b ≤ q ^ g`)
there is an efficient polynomial-time reduction from `kSAT k` to `P` with
`b * P.param (f x) ≤ g * x.1 + C`, then `SETH M` rules out `InBaseTime M P num den` for EVERY
rational base `num / den < q` (`1 ≤ den`, `num < q * den`). -/
theorem not_inBaseTime_of_block_pw_reduction {M : TimeModel} {P : ParamProblem} {q : ℕ}
    (hq : 2 ≤ q) (hseth : SETH M)
    (hred : ∀ (k b g : ℕ), 2 ≤ b → 1 ≤ g → 2 ^ b ≤ q ^ g →
      ∃ (C S e : ℕ) (f : (kSAT k).Inst → P.Inst),
        (∀ x, (kSAT k).Yes x ↔ P.Yes (f x)) ∧
        (∀ x, b * P.param (f x) ≤ g * x.1 + C) ∧
        (∀ x, P.size (f x) + 1 ≤ S * ((kSAT k).size x + 1) ^ e) ∧
        (∃ U Ku cu, (∀ x, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
          M.Computes (fun x => [f x]) U))
    {num den : ℕ} (hden : 1 ≤ den) (hlt : num < q * den) :
    ¬ InBaseTime M P num den := by
  intro hP
  obtain ⟨b, g, hb, hg, h2b, hpack⟩ := exists_block_encoding_params hq hden hlt
  obtain ⟨k, hk⟩ := hseth b (by omega)
  obtain ⟨C, S, e, f, hcorr, hparam, hsize, hcomp⟩ := hred k b g hb hg h2b
  exact hk (inTime_kSAT_of_block_pw_reduction hb hden hpack f hcorr hparam S e hsize hcomp hP)

/-! ## Section 3: LMS `P_{2r}` Synchronization Gadget & Pathwidth-`n + 3` SAT-to-IS Reduction -/

/-- Even-length path graph `P_{2r}` (`a_0 - b_0 - a_1 - b_1 - ... - a_{r-1} - b_{r-1}`), where
vertex `2t` represents `a_t` (`true`) and `2t + 1` represents `b_t` (`false`). -/
def syncPathGraph (r : ℕ) : SimpleGraphSpec (2 * r) where
  adj u v := decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm u v := by simp [or_comm]
  irrefl u := by simp

/-- Every independent set of `syncPathGraph r` contains at most `1` vertex from each pair
`{2t, 2t + 1}`, hence has total cardinality at most `r`. -/
theorem syncPathGraph_indSet_card_le (r : ℕ) (S : Finset (Fin (2 * r)))
    (hS : IsIndSet (syncPathGraph r) S) : S.card ≤ r := by
  have hinj : Set.InjOn (fun u : Fin (2 * r) => u.val / 2) S := by
    intro u hu v hv huv
    dsimp only at huv
    by_contra hne
    have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
    have hadj : (syncPathGraph r).adj u v = true := by
      simp only [syncPathGraph, decide_eq_true_eq]
      omega
    have := hS u hu v hv
    rw [hadj] at this
    cases this
  have hsub : S.image (fun u : Fin (2 * r) => u.val / 2) ⊆ Finset.range r := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range]
    omega
  calc S.card = (S.image (fun u : Fin (2 * r) => u.val / 2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range r).card := Finset.card_le_card hsub
    _ = r := Finset.card_range r

/-- **Zero `'ba'` transitions on `P_{2r}`:** In any maximum-size (`r`-vertex) independent set `S`
of `syncPathGraph r`, every pair `{2t, 2t + 1}` contributes exactly one vertex to `S`, and if
`b_t = 2t + 1 ∈ S` then `a_{t+1} = 2(t + 1) ∉ S` (hence `b_{t+1} ∈ S`). -/
theorem syncPathGraph_exact_and_monotone (r : ℕ) (S : Finset (Fin (2 * r)))
    (hS : IsIndSet (syncPathGraph r) S) (hcard : S.card = r) :
    (∀ t : Fin r,
      (⟨2 * t.val, by omega⟩ ∈ S ∧ ⟨2 * t.val + 1, by omega⟩ ∉ S) ∨
      (⟨2 * t.val, by omega⟩ ∉ S ∧ ⟨2 * t.val + 1, by omega⟩ ∈ S)) ∧
    (∀ t : ℕ, (ht : t + 1 < r) →
      (⟨2 * t + 1, by omega⟩ : Fin (2 * r)) ∈ S →
      (⟨2 * (t + 1) + 1, by omega⟩ : Fin (2 * r)) ∈ S) := by
  have hinj : Set.InjOn (fun u : Fin (2 * r) => u.val / 2) S := by
    intro u hu v hv huv
    dsimp only at huv
    by_contra hne
    have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
    have hadj : (syncPathGraph r).adj u v = true := by
      simp only [syncPathGraph, decide_eq_true_eq]; omega
    have := hS u hu v hv; rw [hadj] at this; cases this
  have himg_eq : S.image (fun u : Fin (2 * r) => u.val / 2) = Finset.range r := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range]; omega
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj, hcard]
  have hpairs : ∀ t : Fin r,
      (⟨2 * t.val, by omega⟩ ∈ S ∧ ⟨2 * t.val + 1, by omega⟩ ∉ S) ∨
      (⟨2 * t.val, by omega⟩ ∉ S ∧ ⟨2 * t.val + 1, by omega⟩ ∈ S) := by
    intro t
    have ht_mem : t.val ∈ S.image (fun u : Fin (2 * r) => u.val / 2) := by
      rw [himg_eq, Finset.mem_range]; exact t.isLt
    obtain ⟨u, huS, hut⟩ := Finset.mem_image.mp ht_mem
    have hnotboth : ¬ ((⟨2 * t.val, by omega⟩ : Fin (2 * r)) ∈ S ∧
        (⟨2 * t.val + 1, by omega⟩ : Fin (2 * r)) ∈ S) := by
      rintro ⟨h1, h2⟩
      have := hS _ h1 _ h2
      simp [syncPathGraph] at this
    by_cases heven : u.val = 2 * t.val
    · left
      have hu' : (⟨2 * t.val, by omega⟩ : Fin (2 * r)) ∈ S := by
        have : u = ⟨2 * t.val, by omega⟩ := Fin.ext heven
        rwa [← this]
      exact ⟨hu', fun h2 => hnotboth ⟨hu', h2⟩⟩
    · right
      have hodd : u.val = 2 * t.val + 1 := by omega
      have hu' : (⟨2 * t.val + 1, by omega⟩ : Fin (2 * r)) ∈ S := by
        have : u = ⟨2 * t.val + 1, by omega⟩ := Fin.ext hodd
        rwa [← this]
      exact ⟨fun h1 => hnotboth ⟨h1, hu'⟩, hu'⟩
  refine ⟨hpairs, fun t ht hbt => ?_⟩
  rcases hpairs ⟨t + 1, ht⟩ with ⟨ha, _⟩ | ⟨_, hb⟩
  · exfalso
    have := hS _ hbt _ ha
    have hadj : (syncPathGraph r).adj ⟨2 * t + 1, by omega⟩ ⟨2 * (t + 1), by omega⟩ = true := by
      simp only [syncPathGraph, decide_eq_true_eq]; omega
    rw [hadj] at this
    cases this
  · exact hb

/-- **Monotone `Bool` Sequence Switch Bound:** Any monotone `f : ℕ → Bool` (`f i = false → f j =
false` for `i ≤ j`) disagrees between two indices inside at most `1` disjoint round `[ρ * L,
(ρ + 1) * L)`. -/
theorem monotone_bool_at_most_one_bad_round (R L : ℕ) (f : ℕ → Bool)
    (hmono : ∀ i j, i ≤ j → f i = false → f j = false) :
    (Finset.univ.filter fun ρ : Fin R =>
      ∃ a b : Fin L, f (ρ.val * L + a.val) ≠ f (ρ.val * L + b.val)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro ρ₁ h₁ ρ₂ h₂
  rw [Finset.mem_filter] at h₁ h₂
  obtain ⟨a₁, b₁, hab₁⟩ := h₁.2
  obtain ⟨a₂, b₂, hab₂⟩ := h₂.2
  by_contra hne
  have hlt_or : ρ₁.val < ρ₂.val ∨ ρ₂.val < ρ₁.val := by
    rcases Nat.lt_trichotomy ρ₁.val ρ₂.val with h | h | h
    · exact Or.inl h
    · exact absurd (Fin.ext h) hne
    · exact Or.inr h
  have hbad : ∀ (r₁ r₂ : Fin R) (x₁ y₁ x₂ y₂ : Fin L), r₁.val < r₂.val →
      f (r₁.val * L + x₁.val) ≠ f (r₁.val * L + y₁.val) →
      f (r₂.val * L + x₂.val) ≠ f (r₂.val * L + y₂.val) → False := by
    intro r₁ r₂ x₁ y₁ x₂ y₂ hlt h1 h2
    have hexF : ∃ z₁ : Fin L, f (r₁.val * L + z₁.val) = false := by
      cases hx : f (r₁.val * L + x₁.val) with
      | false => exact ⟨x₁, hx⟩
      | true =>
        cases hy : f (r₁.val * L + y₁.val) with
        | false => exact ⟨y₁, hy⟩
        | true => rw [hx, hy] at h1; exact absurd rfl h1
    have hexT : ∃ z₂ : Fin L, f (r₂.val * L + z₂.val) = true := by
      cases hx : f (r₂.val * L + x₂.val) with
      | true => exact ⟨x₂, hx⟩
      | false =>
        cases hy : f (r₂.val * L + y₂.val) with
        | true => exact ⟨y₂, hy⟩
        | false => rw [hx, hy] at h2; exact absurd rfl h2
    obtain ⟨z₁, hz₁⟩ := hexF
    obtain ⟨z₂, hz₂⟩ := hexT
    have hle : r₁.val * L + z₁.val ≤ r₂.val * L + z₂.val := by
      have : (r₁.val + 1) * L ≤ r₂.val * L := Nat.mul_le_mul_right L hlt
      rw [Nat.succ_mul] at this
      omega
    have := hmono _ _ hle hz₁
    rw [hz₂] at this
    cases this
  rcases hlt_or with hlt | hlt
  · exact hbad ρ₁ ρ₂ a₁ b₁ a₂ b₂ hlt hab₁ hab₂
  · exact hbad ρ₂ ρ₁ a₂ b₂ a₁ b₁ hlt hab₂ hab₁

/-- **Pigeonhole Clean-Round Lemma (`n + 1` rounds for `n` monotone variables):**
Given `n` monotone Boolean functions across `n + 1` rounds of length `L`, there exists a clean
round `ρ ∈ Fin (n + 1)` in which every variable `q ∈ Fin n` is constant throughout round `ρ`. -/
theorem exists_clean_round (n L : ℕ) (f : Fin n → ℕ → Bool)
    (hmono : ∀ q i j, i ≤ j → f q i = false → f q j = false) :
    ∃ ρ : Fin (n + 1), ∀ (q : Fin n) (a b : Fin L),
      f q (ρ.val * L + a.val) = f q (ρ.val * L + b.val) := by
  let bad : Fin n → Finset (Fin (n + 1)) := fun q =>
    Finset.univ.filter fun ρ : Fin (n + 1) =>
      ∃ a b : Fin L, f q (ρ.val * L + a.val) ≠ f q (ρ.val * L + b.val)
  have hbad_le : ∀ q : Fin n, (bad q).card ≤ 1 := fun q =>
    monotone_bool_at_most_one_bad_round (n + 1) L (f q) (hmono q)
  let allBad : Finset (Fin (n + 1)) := Finset.univ.biUnion bad
  have hall_le : allBad.card ≤ n := by
    calc allBad.card ≤ ∑ q : Fin n, (bad q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q : Fin n, 1 := Finset.sum_le_sum fun q _ => hbad_le q
      _ = n := by simp
  have hlt : allBad.card < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨ρ, _, hρ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨ρ, fun q a b => ?_⟩
  by_contra hne
  apply hρ
  exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
    Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, a, b, hne⟩⟩

/-- **Generalized `k`-Switch Pigeonhole Clean-Round Lemma:**
Given `M` functions `f : Fin M → ℕ → Fin (k + 1)` that are monotonically non-increasing (hence
disagree inside at most `k` rounds each), across `k * M + 1` rounds there exists a clean round
in which every function is constant throughout the round. -/
theorem exists_clean_round_multistate (M k L : ℕ) (f : Fin M → ℕ → ℕ)
    (hbound : ∀ q i, f q i ≤ k)
    (hmono : ∀ q i j, i ≤ j → f q j ≤ f q i) :
    ∃ ρ : Fin (k * M + 1), ∀ (q : Fin M) (a b : Fin L),
      f q (ρ.val * L + a.val) = f q (ρ.val * L + b.val) := by
  have hbad_card : ∀ q : Fin M,
      (Finset.univ.filter fun ρ : Fin (k * M + 1) =>
        ∃ a b : Fin L, f q (ρ.val * L + a.val) ≠ f q (ρ.val * L + b.val)).card ≤ k := by
    intro q
    let S := Finset.univ.filter fun ρ : Fin (k * M + 1) =>
      ∃ a b : Fin L, f q (ρ.val * L + a.val) ≠ f q (ρ.val * L + b.val)
    -- Map each bad round `ρ` to its minimum value `f q (ρ * L + L - 1) < f q (ρ * L)`!
    by_cases hL : L = 0
    · subst hL
      have hS0 : S = ∅ := by
        ext ρ; simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _; rintro ⟨a, _⟩; exact a.elim0
      change S.card ≤ k
      rw [hS0]; simp
    · have hLpos : 0 < L := by omega
      let loVal : Fin (k * M + 1) → ℕ := fun ρ => f q (ρ.val * L + (L - 1))
      have hinj : Set.InjOn loVal S := by
        intro r₁ hr₁ r₂ hr₂ heq
        by_contra hne
        have hstep : ∀ r ∈ S, loVal r < f q (r.val * L) := by
          intro r hr
          rw [Finset.mem_filter] at hr
          obtain ⟨a, b, hab⟩ := hr.2
          have hle1 : loVal r ≤ f q (r.val * L + a.val) :=
            hmono q _ _ (by omega)
          have hle2 : f q (r.val * L + a.val) ≤ f q (r.val * L) :=
            hmono q _ _ (by omega)
          have hle3 : loVal r ≤ f q (r.val * L + b.val) :=
            hmono q _ _ (by omega)
          have hle4 : f q (r.val * L + b.val) ≤ f q (r.val * L) :=
            hmono q _ _ (by omega)
          omega
        rcases Nat.lt_trichotomy r₁.val r₂.val with hlt | hEq | hlt
        · have h1 : f q (r₂.val * L) ≤ loVal r₁ := by
            apply hmono q
            have : (r₁.val + 1) * L ≤ r₂.val * L := Nat.mul_le_mul_right L hlt
            rw [Nat.succ_mul] at this
            omega
          have h2 := hstep r₂ hr₂
          omega
        · exact hne (Fin.ext hEq)
        · have h1 : f q (r₁.val * L) ≤ loVal r₂ := by
            apply hmono q
            have : (r₂.val + 1) * L ≤ r₁.val * L := Nat.mul_le_mul_right L hlt
            rw [Nat.succ_mul] at this
            omega
          have h2 := hstep r₁ hr₁
          omega
      have hsub : S.image loVal ⊆ Finset.range k := by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_range]
        rw [Finset.mem_filter] at hr
        obtain ⟨a, b, hab⟩ := hr.2
        have hle1 : loVal r ≤ f q (r.val * L + a.val) := hmono q _ _ (by omega)
        have hle2 : f q (r.val * L + a.val) ≤ f q (r.val * L) := hmono q _ _ (by omega)
        have hle3 : loVal r ≤ f q (r.val * L + b.val) := hmono q _ _ (by omega)
        have hle4 : f q (r.val * L + b.val) ≤ f q (r.val * L) := hmono q _ _ (by omega)
        have hbk := hbound q (r.val * L)
        omega
      calc S.card = (S.image loVal).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range k).card := Finset.card_le_card hsub
        _ = k := Finset.card_range k
  let bad : Fin M → Finset (Fin (k * M + 1)) := fun q =>
    Finset.univ.filter fun ρ : Fin (k * M + 1) =>
      ∃ a b : Fin L, f q (ρ.val * L + a.val) ≠ f q (ρ.val * L + b.val)
  let allBad : Finset (Fin (k * M + 1)) := Finset.univ.biUnion bad
  have hall_le : allBad.card ≤ k * M := by
    calc allBad.card ≤ ∑ q : Fin M, (bad q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q : Fin M, k := Finset.sum_le_sum fun q _ => hbad_card q
      _ = M * k := by simp
      _ = k * M := Nat.mul_comm M k
  have hlt : allBad.card < (Finset.univ : Finset (Fin (k * M + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨ρ, _, hρ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨ρ, fun q a b => ?_⟩
  by_contra hne
  apply hρ
  exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
    Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, a, b, hne⟩⟩

/-! ### Pathwidth-2 Clause-Chain Gadget `H_d` (`d` Cliques on `3d` Uniform Slots) -/

/-- For each literal position `s ∈ Fin d` in a clause, we allocate `3` slots `(3s, 3s+1, 3s+2)` =
`(v_{s-1}, c_s, u_s)` (with `3s` unused at `s = 0` and `3s+2` unused at `s = d - 1`, modeled simply
by `3 * d` vertices where `{3s, 3s+1, 3s+2}` is a triangle clique `K_3` and `(3s+2, 3(s+1))` is a
cross-edge, EXCEPT we connect dummy `0` and `3d - 1` into their own triangles so `3 * s + 1` is
always the anchor `c_s`, wait: if `0` is in triangle `{0, 1, 2}` and has NO cross-edge, then
picking `{0, 3, 6, ...}` avoids all anchors `c_s`!).
To prevent avoiding all anchors `c_s`, vertex `0` is absent (represented by deleting `v_{-1}` and
`u_{d-1}`: exact `3 * d - 2` vertices for `d ≥ 1`!):
- `c_s` is at index `3 * s` (for `s < d`),
- `u_s` is at index `3 * s + 1` (for `s < d - 1`),
- `v_s` is at index `3 * s + 2` (for `s < d - 1`).
Cliques: `{c_0, u_0}`, `{v_{s-1}, c_s, u_s}` (`0 < s < d - 1`), `{v_{d-2}, c_{d-1}}`, plus edges
`(u_s, v_s)` (`s < d - 1`). -/
def clauseChainAdj (x y : ℕ) : Bool :=
  decide (x ≠ y) &&
  (decide (x / 3 = y / 3 ∧ x % 3 ≠ 2 ∧ y % 3 ≠ 2) ||
   decide (x % 3 = 2 ∧ y / 3 = x / 3 + 1 ∧ y % 3 ≠ 2) ||
   decide (y % 3 = 2 ∧ x / 3 = y / 3 + 1 ∧ x % 3 ≠ 2) ||
   decide (x / 3 = y / 3 ∧ ((x % 3 = 1 ∧ y % 3 = 2) ∨ (x % 3 = 2 ∧ y % 3 = 1))))

/-- Pathwidth-`2` clause-chain gadget `clauseChainGraph d` on `3 * d - 2` vertices (`d ≥ 1`):
partitioned into `d` cliques with `d` literal anchors `c_s = 3 * s`. Every `d`-IS hits at least
one anchor `c_s`, and every single anchor `c_s` extends to a `d`-IS avoiding all other anchors. -/
def clauseChainGraph (d : ℕ) : SimpleGraphSpec (3 * d - 2) where
  adj x y := clauseChainAdj x.val y.val
  symm x y := by
    apply Bool.eq_iff_iff.mpr
    simp only [clauseChainAdj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hne, ((h1 | h2) | h3) | h4⟩
      · exact ⟨hne.symm, Or.inl (Or.inl (Or.inl ⟨h1.1.symm, h1.2.2, h1.2.1⟩))⟩
      · exact ⟨hne.symm, Or.inl (Or.inr h2)⟩
      · exact ⟨hne.symm, Or.inl (Or.inl (Or.inr h3))⟩
      · exact ⟨hne.symm, Or.inr ⟨h4.1.symm, h4.2.elim (fun h => Or.inr ⟨h.2, h.1⟩)
          (fun h => Or.inl ⟨h.2, h.1⟩)⟩⟩
    · rintro ⟨hne, ((h1 | h2) | h3) | h4⟩
      · exact ⟨hne.symm, Or.inl (Or.inl (Or.inl ⟨h1.1.symm, h1.2.2, h1.2.1⟩))⟩
      · exact ⟨hne.symm, Or.inl (Or.inr h2)⟩
      · exact ⟨hne.symm, Or.inl (Or.inl (Or.inr h3))⟩
      · exact ⟨hne.symm, Or.inr ⟨h4.1.symm, h4.2.elim (fun h => Or.inr ⟨h.2, h.1⟩)
          (fun h => Or.inl ⟨h.2, h.1⟩)⟩⟩
  irrefl x := by simp [clauseChainAdj]

/-- Clique index `(x + 1) / 3 ∈ Fin d` partitioning all `3 * d - 2` vertices of `clauseChainGraph d`
into `d` disjoint cliques (`{0, 1}`, `{2, 3, 4}`, ..., `{3d - 4, 3d - 3}`). -/
def clauseChainCliqueIdx (d : ℕ) (hd : 1 ≤ d) (x : Fin (3 * d - 2)) : Fin d :=
  ⟨(x.val + 1) / 3, by omega⟩

/-- Distinct vertices in the same clique of `clauseChainGraph d` are adjacent. -/
theorem clauseChainGraph_same_clique_adj {d : ℕ} (hd : 1 ≤ d) {x y : Fin (3 * d - 2)}
    (hne : x ≠ y) (hcliq : clauseChainCliqueIdx d hd x = clauseChainCliqueIdx d hd y) :
    (clauseChainGraph d).adj x y = true := by
  have hval : (x.val + 1) / 3 = (y.val + 1) / 3 := congrArg Fin.val hcliq
  have hxne : x.val ≠ y.val := fun h => hne (Fin.ext h)
  simp only [clauseChainGraph, clauseChainAdj, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  refine ⟨hxne, ?_⟩
  omega

/-- Every independent set of `clauseChainGraph d` (`d ≥ 1`) has cardinality at most `d`. -/
theorem clauseChainGraph_indSet_card_le {d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin (3 * d - 2)))
    (hS : IsIndSet (clauseChainGraph d) S) : S.card ≤ d := by
  have hinj : Set.InjOn (clauseChainCliqueIdx d hd) S := by
    intro x hx y hy hxy
    by_contra hne
    have hadj := clauseChainGraph_same_clique_adj hd hne hxy
    have := hS x hx y hy
    rw [hadj] at this
    cases this
  calc S.card = (S.image (clauseChainCliqueIdx d hd)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
    _ = d := Fintype.card_fin d

/-- **Anchor-Hitting Property of `clauseChainGraph d`:** Every `d`-element independent set of
`clauseChainGraph d` (`d ≥ 1`) contains at least one literal anchor `3 * s` (`s < d`). -/
theorem clauseChainGraph_indSet_hits_anchor {d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin (3 * d - 2)))
    (hS : IsIndSet (clauseChainGraph d) S) (hcard : S.card = d) :
    ∃ s : Fin d, (⟨3 * s.val, by omega⟩ : Fin (3 * d - 2)) ∈ S := by
  by_contra hno
  push Not at hno
  -- Every vertex in `S` has `x.val % 3 ≠ 0`, so it belongs to one of the `d - 1` edges `{3j+1, 3j+2}`.
  have hmod : ∀ x ∈ S, x.val % 3 = 1 ∨ x.val % 3 = 2 := by
    intro x hx
    by_cases h0 : x.val % 3 = 0
    · exfalso
      have hs : x.val / 3 < d := by omega
      have hxeq : x = ⟨3 * (x.val / 3), by omega⟩ := Fin.ext (by simp; omega)
      exact hno ⟨x.val / 3, hs⟩ (hxeq ▸ hx)
    · omega
  have hinj : Set.InjOn (fun x : Fin (3 * d - 2) => x.val / 3) S := by
    intro x hx y hy hxy
    dsimp only at hxy
    by_contra hne
    have hmx := hmod x hx
    have hmy := hmod y hy
    have hadj : (clauseChainGraph d).adj x y = true := by
      simp only [clauseChainGraph, clauseChainAdj, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq]
      refine ⟨fun h => hne (Fin.ext h), Or.inr ?_⟩
      omega
    have := hS x hx y hy
    rw [hadj] at this
    cases this
  have hsub : S.image (fun x : Fin (3 * d - 2) => x.val / 3) ⊆ Finset.range (d - 1) := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range]
    have hmx := hmod x hx
    omega
  have hle : S.card ≤ d - 1 := by
    calc S.card = (S.image (fun x : Fin (3 * d - 2) => x.val / 3)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (d - 1)).card := Finset.card_le_card hsub
      _ = d - 1 := Finset.card_range (d - 1)
  omega

/-- Canonical `d`-element independent set of `clauseChainGraph d` selecting ONLY anchor `c_s`:
`{u_0, ..., u_{s-1}, c_s, v_s, ..., v_{d-2}}`. -/
def clauseChainSingleIS (d : ℕ) (hd : 1 ≤ d) (s : Fin d) : Finset (Fin (3 * d - 2)) :=
  Finset.univ.image fun j : Fin d =>
    if hj : j.val < s.val then ⟨3 * j.val + 1, by omega⟩
    else if hj2 : j.val = s.val then ⟨3 * s.val, by omega⟩
    else ⟨3 * (j.val - 1) + 2, by omega⟩

/-- `clauseChainSingleIS d hd s` is a `d`-element independent set containing `c_s` and NO other
anchor `c_{s'}` (`s' ≠ s`). -/
theorem clauseChainSingleIS_spec {d : ℕ} (hd : 1 ≤ d) (s : Fin d) :
    (clauseChainSingleIS d hd s).card = d ∧
    IsIndSet (clauseChainGraph d) (clauseChainSingleIS d hd s) ∧
    (∀ t : Fin d, (⟨3 * t.val, by omega⟩ : Fin (3 * d - 2)) ∈ clauseChainSingleIS d hd s ↔
      t = s) := by
  let f : Fin d → Fin (3 * d - 2) := fun j =>
    if hj : j.val < s.val then ⟨3 * j.val + 1, by omega⟩
    else if hj2 : j.val = s.val then ⟨3 * s.val, by omega⟩
    else ⟨3 * (j.val - 1) + 2, by omega⟩
  have hf_cliq : ∀ j : Fin d, clauseChainCliqueIdx d hd (f j) = j := by
    intro j
    apply Fin.ext
    dsimp only [f, clauseChainCliqueIdx]
    split_ifs <;> simp only [Fin.val_mk] <;> omega
  have hfinj : Function.Injective f := fun j₁ j₂ h => by
    have := congrArg (clauseChainCliqueIdx d hd) h
    rwa [hf_cliq, hf_cliq] at this
  have hcard : (clauseChainSingleIS d hd s).card = d := by
    dsimp only [clauseChainSingleIS]
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hind : IsIndSet (clauseChainGraph d) (clauseChainSingleIS d hd s) := by
    intro x hx y hy
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hy
    simp only [clauseChainGraph, clauseChainAdj, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    by_cases hEq : j₁ = j₂
    · subst hEq; left; simp
    · right
      have hne : j₁.val ≠ j₂.val := fun h => hEq (Fin.ext h)
      split_ifs <;> simp only [Fin.val_mk] <;> omega
  have hanch : ∀ t : Fin d,
      (⟨3 * t.val, by omega⟩ : Fin (3 * d - 2)) ∈ clauseChainSingleIS d hd s ↔ t = s := by
    intro t
    constructor
    · intro hm
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      have hval := congrArg Fin.val hj
      simp only [Fin.val_mk] at hval
      split_ifs at hval with h1 h2
      · simp only [Fin.val_mk] at hval; omega
      · simp only [Fin.val_mk] at hval; exact Fin.ext (by omega)
      · simp only [Fin.val_mk] at hval; omega
    · rintro rfl
      refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ?_⟩
      simp
  exact ⟨hcard, hind, hanch⟩

/-! ### Full LMS `k`-SAT → Pathwidth-`n + 3` Independent Set Reduction -/

/-- A single literal occurrence step in the flattened LMS clause schedule. -/
structure LitStep (n : ℕ) where
  -- Round index in `0 .. n`.
  roundIdx : ℕ
  -- Clause index within the round.
  clauseIdx : ℕ
  -- Literal position within its clause.
  litPos : ℕ
  -- Width of the clause containing this literal (`litPos < clauseWidth`).
  clauseWidth : ℕ
  -- The Boolean literal tested at this step.
  stepLit : Lit n

/-- Flatten one nonempty clause `C` into its sequence of `LitStep` entries at `(roundIdx, cIdx)`. -/
def flattenClause {n : ℕ} (roundIdx cIdx : ℕ) (C : Clause n) : List (LitStep n) :=
  let ls := C.sort
  (List.finRange ls.length).map fun i =>
    ⟨roundIdx, cIdx, i.val, ls.length, ls[i.val]'i.isLt⟩

/-- Flatten one full round of clauses `cs` into a list of `LitStep`s. -/
def flattenRound {n : ℕ} (roundIdx : ℕ) (cs : List (Clause n)) : List (LitStep n) :=
  (List.finRange cs.length).flatMap fun i => flattenClause roundIdx i.val (cs[i.val]'i.isLt)

/-- Full LMS schedule repeating `cs` for `r = n + 1` synchronization rounds. -/
def lmsSchedule {n : ℕ} (cs : List (Clause n)) : List (LitStep n) :=
  (List.finRange (n + 1)).flatMap fun ρ => flattenRound ρ.val cs

/-- Length of `flattenClause`. -/
theorem length_flattenClause {n : ℕ} (roundIdx cIdx : ℕ) (C : Clause n) :
    (flattenClause roundIdx cIdx C).length = C.card := by
  simp [flattenClause, Finset.length_sort]

/-- Length of `flattenRound` equals the sum of clause widths in `cs`. -/
theorem length_flattenRound {n : ℕ} (roundIdx : ℕ) (cs : List (Clause n)) :
    (flattenRound roundIdx cs).length = (cs.map Finset.card).sum := by
  unfold flattenRound
  rw [List.length_flatMap]
  have hmap : ((List.finRange cs.length).map fun i =>
      (flattenClause roundIdx i.val (cs[i.val]'i.isLt)).length) = cs.map Finset.card := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp [length_flattenClause]
  rw [hmap]

/-- Length of `lmsSchedule cs` is `(n + 1) * (cs.map Finset.card).sum`. -/
theorem length_lmsSchedule {n : ℕ} (cs : List (Clause n)) :
    (lmsSchedule cs).length = (n + 1) * (cs.map Finset.card).sum := by
  unfold lmsSchedule
  rw [List.length_flatMap]
  have hmap : ((List.finRange (n + 1)).map fun ρ => (flattenRound ρ.val cs).length) =
      List.replicate (n + 1) (cs.map Finset.card).sum := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp [length_flattenRound]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Next step index `> t` referencing variable `q` in `steps`, if one exists. -/
def nextStepFor {n : ℕ} (steps : List (LitStep n)) (t : ℕ) (q : Fin n) : Option ℕ :=
  (List.range steps.length).find? fun t' => decide (t < t') &&
    match steps[t']? with
    | some st => decide (st.stepLit.var = q)
    | none => false

/-- First step index `≥ t` referencing variable `q` in `steps`, if one exists. -/
def firstStepGeFor {n : ℕ} (steps : List (LitStep n)) (t : ℕ) (q : Fin n) : Option ℕ :=
  (List.range steps.length).find? fun t' => decide (t ≤ t') &&
    match steps[t']? with
    | some st => decide (st.stepLit.var = q)
    | none => false

/-- Previous step index `< t` referencing variable `q` in `steps`, if one exists. -/
def prevStepFor {n : ℕ} (steps : List (LitStep n)) (t : ℕ) (q : Fin n) : Option ℕ :=
  ((List.range t).reverse).find? fun t' =>
    match steps[t']? with
    | some st => decide (st.stepLit.var = q)
    | none => false

/-- Every step `t < steps.length` owns `5` vertex slots `(5t + 0..4)`:
- `5t + 0`: variable path `a_t` (`true` choice for `(steps[t]).stepLit.var`),
- `5t + 1`: variable path `b_t` (`false` choice for `(steps[t]).stepLit.var`),
- `5t + 2`: clause literal anchor `c_t`,
- `5t + 3`, `5t + 4`: clause chain vertices `u_t, v_t` for non-final literals (`litPos + 1 < clauseWidth`),
  or an isolated dummy edge `K_2` disconnected from `c_t` at the final literal of each clause
  (`litPos + 1 = clauseWidth`).

The `5 * steps.length` vertices partition into `2 * steps.length + numClauseEnds` cliques: one
variable pair `{a_t, b_t}` per step, one clause-step clique (`{c_t}`, `{c_t, u_t}`,
`{v_{t-1}, c_t, u_t}`, or `{v_{t-1}, c_t}`) per step, and one dummy edge `{5t+3, 5t+4}` per
clause end. Each `c_t` connects to `b_t` (if `val = true`) or `a_t` (if `val = false`), and
variable paths carry synchronization edges `(b_t, a_{t'})` along `nextStepFor`. -/
def isClauseEnd {n : ℕ} (steps : List (LitStep n)) (t : ℕ) : Bool :=
  match steps[t]? with
  | some st => decide (st.litPos + 1 = st.clauseWidth)
  | none => true

/-- Adjacency relation for the LMS pathwidth-`n + 3` Independent Set graph on `5 * steps.length`
vertices. -/
def lmsScheduleAdj {n : ℕ} (steps : List (LitStep n)) (x y : Fin (5 * steps.length)) : Bool :=
  let tx := x.val / 5; let rx := x.val % 5
  let ty := y.val / 5; let ry := y.val % 5
  if x = y then false
  else
    -- 1. Variable pair edge `(a_t, b_t)`.
    let varPair := decide (tx = ty ∧ ((rx = 0 ∧ ry = 1) ∨ (rx = 1 ∧ ry = 0)))
    -- 2. Variable path synchronization edge `(b_t, a_{t'})` where `t' = nextStepFor steps t var`.
    let varSyncFwd := match steps[tx]? with
      | some st => decide (rx = 1 ∧ ry = 0 ∧ nextStepFor steps tx st.stepLit.var = some ty)
      | none => false
    let varSyncBwd := match steps[ty]? with
      | some st => decide (ry = 1 ∧ rx = 0 ∧ nextStepFor steps ty st.stepLit.var = some tx)
      | none => false
    -- 3. Clause-literal conflict edge `(c_t, b_t)` if `val = true`, `(c_t, a_t)` if `val = false`.
    let litConflict := match steps[tx]? with
      | some st =>
          let badSlot := if st.stepLit.val then 1 else 0
          decide (tx = ty ∧ ((rx = 2 ∧ ry = badSlot) ∨ (ry = 2 ∧ rx = badSlot)))
      | none => false
    -- 4. Clause-chain edges within step `t`:
    --    non-end: `(c_t, u_t)` (`2-3`) and `(u_t, v_t)` (`3-4`);
    --    end: isolated dummy edge `(3, 4)`.
    let sameStepChain :=
      if isClauseEnd steps tx then
        decide (tx = ty ∧ ((rx = 3 ∧ ry = 4) ∨ (rx = 4 ∧ ry = 3)))
      else
        decide (tx = ty ∧ ((rx = 2 ∧ ry = 3) ∨ (rx = 3 ∧ ry = 2) ∨
                           (rx = 3 ∧ ry = 4) ∨ (rx = 4 ∧ ry = 3)))
    -- 5. Cross-step clause-chain edges from `v_t` (`4`) to `c_{t+1}` (`2`) and (if `t+1` non-end)
    --    `u_{t+1}` (`3`) whenever `t` is NOT a clause end.
    let crossFwd :=
      !isClauseEnd steps tx &&
        decide (ty = tx + 1 ∧ rx = 4 ∧ (ry = 2 ∨ (!isClauseEnd steps ty && ry = 3)))
    let crossBwd :=
      !isClauseEnd steps ty &&
        decide (tx = ty + 1 ∧ ry = 4 ∧ (rx = 2 ∨ (!isClauseEnd steps tx && rx = 3)))
    varPair || varSyncFwd || varSyncBwd || litConflict || sameStepChain || crossFwd || crossBwd

/-- The LMS pathwidth-`n + 3` Independent Set graph built from a schedule `steps`. -/
def lmsScheduleGraph {n : ℕ} (steps : List (LitStep n)) : SimpleGraphSpec (5 * steps.length) where
  adj := lmsScheduleAdj steps
  symm x y := by
    unfold lmsScheduleAdj
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte]
      have h1 : decide (x.val / 5 = y.val / 5 ∧ ((x.val % 5 = 0 ∧ y.val % 5 = 1) ∨
            (x.val % 5 = 1 ∧ y.val % 5 = 0))) =
          decide (y.val / 5 = x.val / 5 ∧ ((y.val % 5 = 0 ∧ x.val % 5 = 1) ∨
            (y.val % 5 = 1 ∧ x.val % 5 = 0))) := by
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; tauto
      have h2 : (match steps[x.val / 5]? with
            | some st => decide (x.val / 5 = y.val / 5 ∧
                ((x.val % 5 = 2 ∧ y.val % 5 = if st.stepLit.val then 1 else 0) ∨
                 (y.val % 5 = 2 ∧ x.val % 5 = if st.stepLit.val then 1 else 0)))
            | none => false) =
          (match steps[y.val / 5]? with
            | some st => decide (y.val / 5 = x.val / 5 ∧
                ((y.val % 5 = 2 ∧ x.val % 5 = if st.stepLit.val then 1 else 0) ∨
                 (x.val % 5 = 2 ∧ y.val % 5 = if st.stepLit.val then 1 else 0)))
            | none => false) := by
        by_cases htx : x.val / 5 = y.val / 5
        · rw [htx]; cases steps[y.val / 5]? <;> simp [or_comm]
        · have hty : y.val / 5 ≠ x.val / 5 := Ne.symm htx
          cases steps[x.val / 5]? <;> cases steps[y.val / 5]? <;> simp [htx, hty]
      have h3 : (if isClauseEnd steps (x.val / 5) then
            decide (x.val / 5 = y.val / 5 ∧
              ((x.val % 5 = 3 ∧ y.val % 5 = 4) ∨ (x.val % 5 = 4 ∧ y.val % 5 = 3)))
          else decide (x.val / 5 = y.val / 5 ∧
              ((x.val % 5 = 2 ∧ y.val % 5 = 3) ∨ (x.val % 5 = 3 ∧ y.val % 5 = 2) ∨
               (x.val % 5 = 3 ∧ y.val % 5 = 4) ∨ (x.val % 5 = 4 ∧ y.val % 5 = 3)))) =
          (if isClauseEnd steps (y.val / 5) then
            decide (y.val / 5 = x.val / 5 ∧
              ((y.val % 5 = 3 ∧ x.val % 5 = 4) ∨ (y.val % 5 = 4 ∧ x.val % 5 = 3)))
          else decide (y.val / 5 = x.val / 5 ∧
              ((y.val % 5 = 2 ∧ x.val % 5 = 3) ∨ (y.val % 5 = 3 ∧ x.val % 5 = 2) ∨
               (y.val % 5 = 3 ∧ x.val % 5 = 4) ∨ (y.val % 5 = 4 ∧ x.val % 5 = 3)))) := by
        by_cases htx : x.val / 5 = y.val / 5
        · rw [htx]; split_ifs <;> (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; tauto)
        · have hty : y.val / 5 ≠ x.val / 5 := Ne.symm htx
          split_ifs <;> simp [htx, hty]
      rw [h1, h2, h3]
      generalize (match steps[x.val / 5]? with
        | some st => decide (x.val % 5 = 1 ∧ y.val % 5 = 0 ∧
            nextStepFor steps (x.val / 5) st.stepLit.var = some (y.val / 5))
        | none => false) = a
      generalize (match steps[y.val / 5]? with
        | some st => decide (y.val % 5 = 1 ∧ x.val % 5 = 0 ∧
            nextStepFor steps (y.val / 5) st.stepLit.var = some (x.val / 5))
        | none => false) = b
      generalize (!isClauseEnd steps (x.val / 5) &&
        decide (y.val / 5 = x.val / 5 + 1 ∧ x.val % 5 = 4 ∧
          (y.val % 5 = 2 ∨ (!isClauseEnd steps (y.val / 5) && y.val % 5 = 3)))) = c
      generalize (!isClauseEnd steps (y.val / 5) &&
        decide (x.val / 5 = y.val / 5 + 1 ∧ y.val % 5 = 4 ∧
          (x.val % 5 = 2 ∨ (!isClauseEnd steps (x.val / 5) && x.val % 5 = 3)))) = d
      cases a <;> cases b <;> cases c <;> cases d <;> simp [Bool.or_assoc, Bool.or_comm]
  irrefl x := by simp [lmsScheduleAdj]

/-- Structural invariant on a well-formed clause schedule `steps`: consecutive literals of the same
clause appear contiguously with `litPos = 0, 1, ..., clauseWidth - 1` (`clauseWidth ≥ 1`). -/
def ScheduleWF {n : ℕ} (steps : List (LitStep n)) : Prop :=
  (∀ t (ht : t < steps.length),
    (steps[t]'ht).litPos < (steps[t]'ht).clauseWidth) ∧
  (∀ t (ht : t < steps.length),
    (steps[t]'ht).litPos + 1 < (steps[t]'ht).clauseWidth →
      ∃ ht1 : t + 1 < steps.length,
        (steps[t + 1]'ht1).litPos = (steps[t]'ht).litPos + 1 ∧
        (steps[t + 1]'ht1).clauseWidth = (steps[t]'ht).clauseWidth) ∧
  (∀ t (ht : t < steps.length),
    0 < (steps[t]'ht).litPos →
      ∃ ht0 : t - 1 < steps.length,
        (steps[t - 1]'ht0).litPos + 1 = (steps[t]'ht).litPos ∧
        (steps[t - 1]'ht0).clauseWidth = (steps[t]'ht).clauseWidth)

private theorem nextStepFor_spec {n : ℕ} (steps : List (LitStep n)) (t t' : ℕ) (q : Fin n)
    (h : nextStepFor steps t q = some t') :
    t < t' ∧ t' < steps.length ∧
      (∀ ht' : t' < steps.length, (steps[t']'ht').stepLit.var = q) ∧
      (∀ s (hs : s < steps.length), t < s → s < t' → (steps[s]'hs).stepLit.var ≠ q) := by
  unfold nextStepFor at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  rw [List.mem_range] at hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  refine ⟨hpred.1, hmem, fun ht' => ?_, fun s hs hts hst' hq => ?_⟩
  · have h2 := hpred.2
    rw [List.getElem?_eq_getElem ht'] at h2
    simpa using h2
  · have hlt_find := List.find?_eq_some_iff_getElem.mp h
    obtain ⟨_, i, hi, hir, hmin⟩ := hlt_find
    rw [List.getElem_range] at hir
    subst hir
    have hfalse := hmin s (by omega)
    rw [List.getElem_range] at hfalse
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      List.getElem?_eq_getElem hs, hq, decide_true, Bool.true_eq_false, or_false] at hfalse
    exact hfalse hts

private theorem prevStepFor_spec {n : ℕ} (steps : List (LitStep n)) (t p : ℕ) (q : Fin n)
    (_ht : t ≤ steps.length) (h : prevStepFor steps t q = some p) :
    p < t ∧ (∀ hp : p < steps.length, (steps[p]'hp).stepLit.var = q) ∧
      (∀ s (hs : s < steps.length), p < s → s < t → (steps[s]'hs).stepLit.var ≠ q) := by
  unfold prevStepFor at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  rw [List.mem_reverse, List.mem_range] at hmem
  refine ⟨hmem, fun hp => ?_, fun s hs hps hst hq => ?_⟩
  · rw [List.getElem?_eq_getElem hp] at hpred
    simpa using hpred
  · obtain ⟨_, i, hi, hir, hmin⟩ := List.find?_eq_some_iff_getElem.mp h
    rw [List.length_reverse, List.length_range] at hi
    rw [List.getElem_reverse, List.getElem_range] at hir
    simp only [List.length_range] at hir
    have hi_eq : i = t - 1 - p := by omega
    let j := t - 1 - s
    have hj_lt : j < i := by omega
    have hfalse := hmin j hj_lt
    rw [List.getElem_reverse, List.getElem_range] at hfalse
    simp only [List.length_range] at hfalse
    have hs_eq : t - 1 - j = s := by omega
    rw [hs_eq, List.getElem?_eq_getElem hs] at hfalse
    simp [hq] at hfalse

private theorem prevStepFor_none_spec {n : ℕ} (steps : List (LitStep n)) (t : ℕ) (q : Fin n)
    (h : prevStepFor steps t q = none) :
    ∀ s (hs : s < steps.length), s < t → (steps[s]'hs).stepLit.var ≠ q := by
  intro s hs hst hq
  unfold prevStepFor at h
  rw [List.find?_eq_none] at h
  have hmem : s ∈ (List.range t).reverse := List.mem_reverse.mpr (List.mem_range.mpr hst)
  have hf := h s hmem
  rw [List.getElem?_eq_getElem hs] at hf
  simp [hq] at hf

/-- Vertex lifetime lower bound `lo x` in the `3 * steps.length`-bag path decomposition of
`lmsScheduleGraph steps`:
- `a_t` (`r = 0`): enters at `3 * prev(t) + 1` (or `0` if `t` is first for its variable),
- `b_t` (`r = 1`): enters at `3 * t`,
- `c_t` (`r = 2`): enters at `3 * t`,
- `u_t` (`r = 3`): enters at `3 * t` (non-end) or `3 * t + 2` (clause-end dummy edge),
- `v_t` (`r = 4`): always enters at `3 * t + 2`. -/
def lmsVertLo {n : ℕ} (steps : List (LitStep n)) (x : Fin (5 * steps.length)) : ℕ :=
  let t := x.val / 5; let r := x.val % 5
  if r = 0 then
    match steps[t]? with
    | some st =>
      match prevStepFor steps t st.stepLit.var with
      | some p => 3 * p + 1
      | none => 0
    | none => 3 * t
  else if r = 3 then
    if isClauseEnd steps t then 3 * t + 2 else 3 * t
  else if r = 4 then 3 * t + 2
  else 3 * t

/-- Vertex lifetime upper bound `hi x` in the `3 * steps.length`-bag path decomposition of
`lmsScheduleGraph steps`:
- `a_t` (`r = 0`): leaves after `3 * t`,
- `b_t` (`r = 1`): leaves after `3 * t + 1`,
- `c_t` (`r = 2`): leaves after `3 * t`,
- `u_t` (`r = 3`): always leaves after `3 * t + 2`,
- `v_t` (`r = 4`): leaves after `3 * (t + 1)` if non-end and `t + 1 < steps.length`, else
  `3 * t + 2`. -/
def lmsVertHi {n : ℕ} (steps : List (LitStep n)) (x : Fin (5 * steps.length)) : ℕ :=
  let t := x.val / 5; let r := x.val % 5
  if r = 0 then 3 * t
  else if r = 1 then 3 * t + 1
  else if r = 2 then 3 * t
  else if r = 3 then 3 * t + 2
  else
    if isClauseEnd steps t then 3 * t + 2
    else if t + 1 < steps.length then 3 * (t + 1) else 3 * t + 2

/-- **Pathwidth `≤ n + 3` for `lmsScheduleGraph steps`:**
Every nonempty schedule over `n` variables produces a graph of pathwidth at most `n + 3`
(bag size `≤ n + 4`), completely independent of clause width `k` and schedule length! -/
theorem lmsScheduleGraph_hasPathWidth {n : ℕ} (steps : List (LitStep n))
    (hne : 0 < steps.length) :
    HasPathWidth (simpleGraphToHypergraph (lmsScheduleGraph steps)) (n + 3) := by
  have hnum : 0 < 3 * steps.length := by omega
  have hlo_le : ∀ x : Fin (5 * steps.length), lmsVertLo steps x ≤ lmsVertHi steps x := by
    intro x
    have ht : x.val / 5 < steps.length := by omega
    dsimp only [lmsVertLo, lmsVertHi]
    split_ifs with h0
    · rw [List.getElem?_eq_getElem ht]
      dsimp only
      cases hp : prevStepFor steps (x.val / 5) (steps[x.val / 5]'ht).stepLit.var with
      | none => dsimp only; omega
      | some p =>
          dsimp only
          have hps := prevStepFor_spec steps (x.val / 5) p _ (le_of_lt ht) hp
          omega
    all_goals omega
  have hhi_lt : ∀ x : Fin (5 * steps.length), lmsVertHi steps x < 3 * steps.length := by
    intro x
    have ht : x.val / 5 < steps.length := by omega
    dsimp only [lmsVertHi]
    split_ifs <;> omega
  have hedge : ∀ x y : Fin (5 * steps.length), (lmsScheduleGraph steps).adj x y = true →
      ∃ b < 3 * steps.length, lmsVertLo steps x ≤ b ∧ b ≤ lmsVertHi steps x ∧
        lmsVertLo steps y ≤ b ∧ b ≤ lmsVertHi steps y := by
    intro x y hadj
    have htx : x.val / 5 < steps.length := by omega
    have hty : y.val / 5 < steps.length := by omega
    unfold lmsScheduleGraph lmsScheduleAdj at hadj
    dsimp only at hadj
    by_cases hxy : x = y
    · simp [hxy] at hadj
    simp only [hxy, ↓reduceIte, Bool.or_eq_true] at hadj
    have hprev_eq_of_next : ∀ (t t' : ℕ) (ht : t < steps.length) (ht' : t' < steps.length)
        (q : Fin n), (steps[t]'ht).stepLit.var = q → nextStepFor steps t q = some t' →
        prevStepFor steps t' q = some t := by
      intro t t' ht ht' q hqt hnext
      obtain ⟨htt', _, hqt', hnone⟩ := nextStepFor_spec steps t t' q hnext
      unfold prevStepFor
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by rw [List.getElem?_eq_getElem ht]; simp [hqt], t' - 1 - t,
        by simp; omega, ?_, ?_⟩
      · rw [List.getElem_reverse, List.getElem_range]
        simp only [List.length_range]; omega
      · intro j hj
        rw [List.getElem_reverse, List.getElem_range]
        simp only [List.length_range]
        have hs_lt : t' - 1 - j < steps.length := by omega
        rw [List.getElem?_eq_getElem hs_lt]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact hnone (t' - 1 - j) hs_lt (by omega) (by omega)
    rcases hadj with (((((hvp | hvsf) | hvsb) | hlc) | hsc) | hcf) | hcb
    · -- 1. Variable pair `(a_t, b_t)` covered at `3 * tx`.
      simp only [decide_eq_true_eq] at hvp
      refine ⟨3 * (x.val / 5), by omega, ?_, ?_, ?_, ?_⟩
      · exact hlo_le x |> fun h => by
          have hhi : lmsVertHi steps x ≤ 3 * (x.val / 5) + 1 := by
            unfold lmsVertHi; rcases hvp.2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> simp [r1]
          rcases hvp.2 with ⟨r1, r2⟩ | ⟨r1, r2⟩
          · have hhi0 : lmsVertHi steps x = 3 * (x.val / 5) := by unfold lmsVertHi; simp [r1]
            omega
          · unfold lmsVertLo; simp [r1]
      · unfold lmsVertHi; rcases hvp.2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> simp [r1]
      · rw [hvp.1]
        rcases hvp.2 with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · unfold lmsVertLo; simp [r2]
        · have hhi0 : lmsVertHi steps y = 3 * (y.val / 5) := by unfold lmsVertHi; simp [r2]
          have := hlo_le y; omega
      · rw [hvp.1]; unfold lmsVertHi; rcases hvp.2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> simp [r2]
    · -- 2a. Variable sync `(b_tx, a_ty)` covered at `3 * tx + 1`.
      rw [List.getElem?_eq_getElem htx] at hvsf
      simp only [decide_eq_true_eq] at hvsf
      obtain ⟨hrx, hry, hnext⟩ := hvsf
      obtain ⟨htt', _, hqt', _⟩ := nextStepFor_spec steps _ _ _ hnext
      have hprev := hprev_eq_of_next (x.val / 5) (y.val / 5) htx hty _ rfl hnext
      refine ⟨3 * (x.val / 5) + 1, by omega, ?_, ?_, ?_, ?_⟩
      · unfold lmsVertLo; simp [hrx]
      · unfold lmsVertHi; simp [hrx]
      · unfold lmsVertLo; simp [hry, List.getElem?_eq_getElem hty, hqt' hty, hprev]
      · unfold lmsVertHi; simp [hry]; omega
    · -- 2b. Variable sync `(a_tx, b_ty)` covered at `3 * ty + 1`.
      rw [List.getElem?_eq_getElem hty] at hvsb
      simp only [decide_eq_true_eq] at hvsb
      obtain ⟨hry, hrx, hnext⟩ := hvsb
      obtain ⟨htt', _, hqt', _⟩ := nextStepFor_spec steps _ _ _ hnext
      have hprev := hprev_eq_of_next (y.val / 5) (x.val / 5) hty htx _ rfl hnext
      refine ⟨3 * (y.val / 5) + 1, by omega, ?_, ?_, ?_, ?_⟩
      · unfold lmsVertLo; simp [hrx, List.getElem?_eq_getElem htx, hqt' htx, hprev]
      · unfold lmsVertHi; simp [hrx]; omega
      · unfold lmsVertLo; simp [hry]
      · unfold lmsVertHi; simp [hry]
    · -- 3. Literal conflict `(c_t, a_t/b_t)` covered at `3 * tx`.
      rw [List.getElem?_eq_getElem htx] at hlc
      simp only [decide_eq_true_eq] at hlc
      refine ⟨3 * (x.val / 5), by omega, ?_, ?_, ?_, ?_⟩
      · have := hlo_le x
        rcases hlc.2 with ⟨hrx, _⟩ | ⟨_, hrx⟩
        · dsimp only [lmsVertLo]; simp [hrx]
        · rcases Bool.eq_false_or_eq_true (steps[x.val / 5]'htx).stepLit.val with hv | hv <;>
            simp only [hv, ↓reduceIte, Bool.false_eq_true] at hrx
          · dsimp only [lmsVertLo]; simp [hrx]
          · have hhi0 : lmsVertHi steps x = 3 * (x.val / 5) := by dsimp only [lmsVertHi]; simp [hrx]
            omega
      · rcases hlc.2 with ⟨hrx, _⟩ | ⟨_, hrx⟩
        · dsimp only [lmsVertHi]; simp [hrx]
        · rcases Bool.eq_false_or_eq_true (steps[x.val / 5]'htx).stepLit.val with hv | hv <;>
            simp only [hv, ↓reduceIte, Bool.false_eq_true] at hrx <;>
            (dsimp only [lmsVertHi]; simp [hrx])
      · rw [hlc.1]
        have := hlo_le y
        rcases hlc.2 with ⟨_, hry⟩ | ⟨hry, _⟩
        · rcases Bool.eq_false_or_eq_true (steps[x.val / 5]'htx).stepLit.val with hv | hv <;>
            simp only [hv, ↓reduceIte, Bool.false_eq_true] at hry
          · dsimp only [lmsVertLo]; simp [hry]
          · have hhi0 : lmsVertHi steps y = 3 * (y.val / 5) := by dsimp only [lmsVertHi]; simp [hry]
            omega
        · dsimp only [lmsVertLo]; simp [hry]
      · rw [hlc.1]
        rcases hlc.2 with ⟨_, hry⟩ | ⟨hry, _⟩
        · rcases Bool.eq_false_or_eq_true (steps[x.val / 5]'htx).stepLit.val with hv | hv <;>
            simp only [hv, ↓reduceIte, Bool.false_eq_true] at hry <;>
            (dsimp only [lmsVertHi]; simp [hry])
        · dsimp only [lmsVertHi]; simp [hry]
    · -- 4. Same-step chain edges: `(2,3)` at `3*tx`, `(3,4)` always at `3*tx+2`.
      by_cases hend : isClauseEnd steps (x.val / 5) = true
      · simp only [hend, ↓reduceIte, decide_eq_true_eq] at hsc
        refine ⟨3 * (x.val / 5) + 2, by omega, ?_, ?_, ?_, ?_⟩
        · unfold lmsVertLo; rcases hsc.2 with ⟨r1, _⟩ | ⟨r1, _⟩ <;> simp [r1, hend]
        · unfold lmsVertHi; rcases hsc.2 with ⟨r1, _⟩ | ⟨r1, _⟩ <;> simp [r1, hend]
        · rw [hsc.1]; unfold lmsVertLo; rcases hsc.2 with ⟨_, r2⟩ | ⟨_, r2⟩ <;>
            simp [r2, ← hsc.1, hend]
        · rw [hsc.1]; unfold lmsVertHi; rcases hsc.2 with ⟨_, r2⟩ | ⟨_, r2⟩ <;>
            simp [r2, ← hsc.1, hend]
      · have hendf : isClauseEnd steps (x.val / 5) = false := Bool.eq_false_iff.mpr hend
        simp only [hendf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsc
        rcases hsc.2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
        · refine ⟨3 * (x.val / 5), by omega, ?_, ?_, ?_, ?_⟩ <;>
            (try rw [hsc.1]) <;> dsimp only [lmsVertLo, lmsVertHi] <;>
            simp [r1, r2, ← hsc.1, hendf]
        · refine ⟨3 * (x.val / 5), by omega, ?_, ?_, ?_, ?_⟩ <;>
            (try rw [hsc.1]) <;> dsimp only [lmsVertLo, lmsVertHi] <;>
            simp [r1, r2, ← hsc.1, hendf]
        · refine ⟨3 * (x.val / 5) + 2, by omega, ?_, ?_, ?_, ?_⟩ <;>
            (try rw [hsc.1]) <;> dsimp only [lmsVertLo, lmsVertHi] <;>
            (simp [r1, r2, ← hsc.1, hendf]; try (split_ifs <;> omega))
        · refine ⟨3 * (x.val / 5) + 2, by omega, ?_, ?_, ?_, ?_⟩ <;>
            (try rw [hsc.1]) <;> dsimp only [lmsVertLo, lmsVertHi] <;>
            (simp [r1, r2, ← hsc.1, hendf]; try (split_ifs <;> omega))
    · -- 5a. Cross-step `(v_tx, c_{tx+1}/u_{tx+1})` covered at `3 * (tx + 1)`.
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcf
      obtain ⟨hendf, hty_eq, hrx, hry⟩ := hcf
      have hlt1 : x.val / 5 + 1 < steps.length := by omega
      refine ⟨3 * (x.val / 5 + 1), by omega, ?_, ?_, ?_, ?_⟩
      · unfold lmsVertLo; simp [hrx]; omega
      · unfold lmsVertHi; simp [hrx, hendf, hlt1]
      · rw [← hty_eq]; unfold lmsVertLo
        rcases hry with r2 | ⟨hyend, r3⟩
        · simp [r2]
        · simp [r3, hyend]
      · rw [← hty_eq]; unfold lmsVertHi
        rcases hry with r2 | ⟨_, r3⟩
        · simp [r2]
        · simp [r3]
    · -- 5b. Cross-step `(c_{ty+1}/u_{ty+1}, v_ty)` covered at `3 * (ty + 1)`.
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcb
      obtain ⟨hendf, htx_eq, hry, hrx⟩ := hcb
      have hlt1 : y.val / 5 + 1 < steps.length := by omega
      refine ⟨3 * (y.val / 5 + 1), by omega, ?_, ?_, ?_, ?_⟩
      · rw [← htx_eq]; unfold lmsVertLo
        rcases hrx with r2 | ⟨hxend, r3⟩
        · simp [r2]
        · simp [r3, hxend]
      · rw [← htx_eq]; unfold lmsVertHi
        rcases hrx with r2 | ⟨_, r3⟩
        · simp [r2]
        · simp [r3]
      · unfold lmsVertLo; simp [hry]; omega
      · unfold lmsVertHi; simp [hry, hendf, hlt1]
  -- Now bound every bag cardinality by `n + 4`:
  -- At bag `b = 3 * t + m` (`m ∈ {0, 1, 2}`):
  --   * Slot `r = 0` (`a_s`): AT MOST ONE `s` per variable `q ∈ Fin n` (hence `≤ n` vertices!).
  --   * Slots `r ∈ {1, 2, 3, 4}`: AT MOST `4` vertices total across steps `t - 1` and `t`!
  refine ⟨intervalPathDecomp (lmsScheduleGraph steps) (3 * steps.length) hnum
    (lmsVertLo steps) (lmsVertHi steps) hlo_le hhi_lt hedge, ?_⟩
  have hcard : ∀ b < 3 * steps.length,
      ((List.finRange (5 * steps.length)).filter fun x =>
        decide (lmsVertLo steps x ≤ b ∧ b ≤ lmsVertHi steps x)).length ≤ n + 4 := by
    intro b hb
    set L := (List.finRange (5 * steps.length)).filter fun x =>
      decide (lmsVertLo steps x ≤ b ∧ b ≤ lmsVertHi steps x)
    have hL_nd : L.Nodup := (List.nodup_finRange _).filter _
    set S := L.toFinset
    have hL_card : L.length = S.card := (List.toFinset_card_of_nodup hL_nd).symm
    rw [hL_card]
    let S0 := S.filter fun x => x.val % 5 = 0
    let S1 := S.filter fun x => x.val % 5 ≠ 0
    have hsplit : S.card = S0.card + S1.card := by
      simpa [S0, S1] using (Finset.card_filter_add_card_filter_not (s := S)
        (p := fun x : Fin (5 * steps.length) => x.val % 5 = 0)).symm
    -- Part A: `S0.card ≤ n` because `x ↦ (steps[x.val/5]).stepLit.var` is injective on `S0`!
    have hS0_le : S0.card ≤ n := by
      let varOf : Fin (5 * steps.length) → Fin n := fun x =>
        (steps[x.val / 5]'(by omega)).stepLit.var
      have hinj : Set.InjOn varOf S0 := by
        intro x hx y hy hvar
        have hxS := (Finset.mem_filter.mp hx).1
        have hxr := (Finset.mem_filter.mp hx).2
        have hyS := (Finset.mem_filter.mp hy).1
        have hyr := (Finset.mem_filter.mp hy).2
        rw [List.mem_toFinset] at hxS hyS
        have hxb := of_decide_eq_true (List.mem_filter.mp hxS).2
        have hyb := of_decide_eq_true (List.mem_filter.mp hyS).2
        have htx : x.val / 5 < steps.length := by omega
        have hty : y.val / 5 < steps.length := by omega
        have hhi_x : b ≤ 3 * (x.val / 5) := by
          have := hxb.2; unfold lmsVertHi at this; simpa [hxr] using this
        have hhi_y : b ≤ 3 * (y.val / 5) := by
          have := hyb.2; unfold lmsVertHi at this; simpa [hyr] using this
        by_contra hne
        have htd : x.val / 5 ≠ y.val / 5 := fun h => hne (Fin.ext (by omega))
        have hlt_contra : ∀ (u v : Fin (5 * steps.length)),
            u.val % 5 = 0 → v.val % 5 = 0 →
            u.val / 5 < v.val / 5 →
            varOf u = varOf v →
            lmsVertLo steps v ≤ b → b ≤ 3 * (u.val / 5) → False := by
          intro u v hur hvr hlt huv hlov hhiu
          have htu : u.val / 5 < steps.length := by omega
          have htv : v.val / 5 < steps.length := by omega
          unfold lmsVertLo at hlov
          simp only [hvr, ↓reduceIte, List.getElem?_eq_getElem htv] at hlov
          cases hp : prevStepFor steps (v.val / 5) (steps[v.val / 5]'htv).stepLit.var with
          | none =>
              have hnone := prevStepFor_none_spec steps (v.val / 5) _ hp (u.val / 5) htu hlt
              exact hnone huv
          | some p =>
              rw [hp] at hlov
              dsimp only at hlov
              have ⟨hpt, _, hnone⟩ := prevStepFor_spec steps (v.val / 5) p _ (le_of_lt htv) hp
              have hup : u.val / 5 ≤ p := by
                by_contra hgt
                exact hnone (u.val / 5) htu (by omega) hlt huv
              omega
        rcases Nat.lt_trichotomy (x.val / 5) (y.val / 5) with hlt | hEq | hlt
        · exact hlt_contra x y hxr hyr hlt hvar hyb.1 hhi_x
        · exact htd hEq
        · exact hlt_contra y x hyr hxr hlt hvar.symm hxb.1 hhi_y
      calc S0.card = (S0.image varOf).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    -- Part B: `S1.card ≤ 4` because at bag `b = 3 * t + m`, only `4` specific `(step, slot)` pairs
    -- can have `lo ≤ b ≤ hi` with `slot ∈ {1, 2, 3, 4}`!
    have hS1_le : S1.card ≤ 4 := by
      set t := b / 3
      set m := b % 3
      have ht_lt : t < steps.length := by omega
      let cand : Finset (Fin (5 * steps.length)) :=
        if m = 0 then
          let c4 : Fin (5 * steps.length) :=
            if 0 < t then ⟨5 * (t - 1) + 4, by omega⟩
            else ⟨5 * t + 1, by omega⟩
          {⟨5 * t + 1, by omega⟩, ⟨5 * t + 2, by omega⟩, ⟨5 * t + 3, by omega⟩, c4}
        else if m = 1 then
          {⟨5 * t + 1, by omega⟩, ⟨5 * t + 3, by omega⟩}
        else
          {⟨5 * t + 3, by omega⟩, ⟨5 * t + 4, by omega⟩}
      have hsub : S1 ⊆ cand := by
        intro x hx
        have hxS := (Finset.mem_filter.mp hx).1
        have hxr := (Finset.mem_filter.mp hx).2
        rw [List.mem_toFinset] at hxS
        have hxb := of_decide_eq_true (List.mem_filter.mp hxS).2
        have hlo := hxb.1
        have hhi := hxb.2
        dsimp only [lmsVertLo] at hlo
        dsimp only [lmsVertHi] at hhi
        simp only [hxr, ↓reduceIte] at hlo hhi
        have hrx_cases : x.val % 5 = 1 ∨ x.val % 5 = 2 ∨ x.val % 5 = 3 ∨ x.val % 5 = 4 := by
          omega
        dsimp only [cand]
        by_cases hm0 : m = 0
        · simp only [hm0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
          rcases hrx_cases with r1 | r2 | r3 | r4
          · simp only [r1, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hlo hhi
            have hxt : x.val / 5 = t := by omega
            left; exact Fin.ext (by dsimp; omega)
          · simp only [r2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hlo hhi
            have hxt : x.val / 5 = t := by omega
            right; left; exact Fin.ext (by dsimp; omega)
          · simp only [r3, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hlo hhi
            have hxt : x.val / 5 = t := by split_ifs at hlo <;> omega
            right; right; left; exact Fin.ext (by dsimp; omega)
          · simp only [r4, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hlo hhi
            right; right; right
            have hxt1 : x.val / 5 + 1 = t := by split_ifs at hhi <;> omega
            have htpos : 0 < t := by omega
            simp only [htpos, ↓reduceIte]
            exact Fin.ext (by dsimp; omega)
        · by_cases hm1 : m = 1
          · simp only [hm0, ↓reduceIte]
            simp only [hm1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
            rcases hrx_cases with r1 | r2 | r3 | r4
            · simp only [r1, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hlo hhi
              have hxt : x.val / 5 = t := by omega
              left; exact Fin.ext (by dsimp; omega)
            · simp only [r2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hlo hhi; omega
            · simp only [r3, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hlo hhi
              have hxt : x.val / 5 = t := by split_ifs at hlo <;> omega
              right; exact Fin.ext (by dsimp; omega)
            · simp only [r4, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hlo hhi
              split_ifs at hhi <;> omega
          · simp only [hm0, ↓reduceIte]
            simp only [hm1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
            rcases hrx_cases with r1 | r2 | r3 | r4
            · simp only [r1, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hlo hhi; omega
            · simp only [r2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hlo hhi; omega
            · simp only [r3, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hlo hhi
              have hxt : x.val / 5 = t := by split_ifs at hlo <;> omega
              left; exact Fin.ext (by dsimp; omega)
            · simp only [r4, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hlo hhi
              have hxt : x.val / 5 = t := by split_ifs at hhi <;> omega
              right; exact Fin.ext (by dsimp; omega)
      have hcand_le : cand.card ≤ 4 := by
        dsimp only [cand]
        by_cases hm0 : m = 0
        · simp only [hm0, ↓reduceIte]
          set c4 : Fin (5 * steps.length) :=
            if 0 < t then ⟨5 * (t - 1) + 4, by omega⟩ else ⟨5 * t + 1, by omega⟩
          have h1 := Finset.card_insert_le (⟨5 * t + 1, by omega⟩ : Fin (5 * steps.length))
            ({⟨5 * t + 2, by omega⟩, ⟨5 * t + 3, by omega⟩, c4} : Finset _)
          have h2 := Finset.card_insert_le (⟨5 * t + 2, by omega⟩ : Fin (5 * steps.length))
            ({⟨5 * t + 3, by omega⟩, c4} : Finset _)
          have h3 := Finset.card_insert_le (⟨5 * t + 3, by omega⟩ : Fin (5 * steps.length))
            ({c4} : Finset _)
          simp only [Finset.card_singleton] at h3
          omega
        · by_cases hm1 : m = 1
          · simp only [hm0, ↓reduceIte]
            simp only [hm1, ↓reduceIte]
            have h1 := Finset.card_insert_le (⟨5 * t + 1, by omega⟩ : Fin (5 * steps.length))
              ({⟨5 * t + 3, by omega⟩} : Finset _)
            simp only [Finset.card_singleton] at h1
            omega
          · simp only [hm0, ↓reduceIte]
            simp only [hm1, ↓reduceIte]
            have h1 := Finset.card_insert_le (⟨5 * t + 3, by omega⟩ : Fin (5 * steps.length))
              ({⟨5 * t + 4, by omega⟩} : Finset _)
            simp only [Finset.card_singleton] at h1
            omega
      exact (Finset.card_le_card hsub).trans hcand_le
    omega
  exact (intervalPathDecomp_width_le _ _ _ _ _ _ _ _ _ hcard).trans (by omega)

/-! ### Correctness of `lmsScheduleGraph` & `(2 - ε)^{pw}` Independent Set Lower Bound -/

/-- Number of clause-end steps in `steps`. -/
def numClauseEnds {n : ℕ} (steps : List (LitStep n)) : ℕ :=
  (List.range steps.length).countP (isClauseEnd steps)

/-- Exact target independent-set size `2 * steps.length + numClauseEnds steps` for
`lmsScheduleGraph steps`. -/
def lmsScheduleTarget {n : ℕ} (steps : List (LitStep n)) : ℕ :=
  2 * steps.length + numClauseEnds steps

/-- Clique-cover key mapping every vertex of `lmsScheduleGraph steps` into one of
`2 * steps.length + numClauseEnds steps` pairwise-disjoint cliques. -/
def lmsCliqueKey {n : ℕ} (steps : List (LitStep n)) (x : Fin (5 * steps.length)) : ℕ × ℕ :=
  let t := x.val / 5; let r := x.val % 5
  if r = 0 ∨ r = 1 then (0, t)
  else if r = 2 then (1, t)
  else if r = 3 then
    if isClauseEnd steps t then (2, t) else (1, t)
  else
    if isClauseEnd steps t then (2, t) else (1, t + 1)

/-- Finite set of all active clique keys for `steps`. -/
def lmsCliqueKeys {n : ℕ} (steps : List (LitStep n)) : Finset (ℕ × ℕ) :=
  ((Finset.range steps.length).image fun t => (0, t)) ∪
  ((Finset.range steps.length).image fun t => (1, t)) ∪
  (((Finset.range steps.length).filter fun t => isClauseEnd steps t = true).image fun t => (2, t))

private theorem card_lmsCliqueKeys {n : ℕ} (steps : List (LitStep n)) :
    (lmsCliqueKeys steps).card = lmsScheduleTarget steps := by
  unfold lmsCliqueKeys lmsScheduleTarget numClauseEnds
  have hdisj1 : Disjoint ((Finset.range steps.length).image fun t => (0, t))
      ((Finset.range steps.length).image fun t => (1, t)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp2
    cases hEq
  have hdisj2 : Disjoint (((Finset.range steps.length).image fun t => (0, t)) ∪
      ((Finset.range steps.length).image fun t => (1, t)))
      (((Finset.range steps.length).filter fun t => isClauseEnd steps t = true).image
        fun t => (2, t)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp2
    rcases Finset.mem_union.mp hp1 with h | h <;>
      (obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq)
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_range]
  have hcount : ((Finset.range steps.length).filter fun t => isClauseEnd steps t = true).card =
      (List.range steps.length).countP (isClauseEnd steps) := by
    rw [List.countP_eq_length_filter]
    have hnd : ((List.range steps.length).filter (isClauseEnd steps)).Nodup :=
      (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext t; simp [List.mem_filter, List.mem_range]
  rw [hcount]; omega

private theorem lmsCliqueKey_mem {n : ℕ} {steps : List (LitStep n)} (hwf : ScheduleWF steps)
    (x : Fin (5 * steps.length)) : lmsCliqueKey steps x ∈ lmsCliqueKeys steps := by
  have ht : x.val / 5 < steps.length := by omega
  unfold lmsCliqueKey lmsCliqueKeys
  by_cases h01 : x.val % 5 = 0 ∨ x.val % 5 = 1
  · simp only [h01, ↓reduceIte]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨x.val / 5, Finset.mem_range.mpr ht, rfl⟩))
  · by_cases h2 : x.val % 5 = 2
    · simp only [h01, h2, ↓reduceIte]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x.val / 5, Finset.mem_range.mpr ht, rfl⟩))
    · by_cases h3 : x.val % 5 = 3
      · simp only [h01, h2, h3, ↓reduceIte]
        by_cases hend : isClauseEnd steps (x.val / 5) = true
        · simp only [hend, ↓reduceIte]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x.val / 5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hend⟩, rfl⟩)
        · simp only [hend, ↓reduceIte]
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨x.val / 5, Finset.mem_range.mpr ht, rfl⟩))
      · simp only [h01, h2, h3, ↓reduceIte]
        by_cases hend : isClauseEnd steps (x.val / 5) = true
        · simp only [hend, ↓reduceIte]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x.val / 5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hend⟩, rfl⟩)
        · simp only [hend, ↓reduceIte]
          have hlt1 : x.val / 5 + 1 < steps.length := by
            have h1 := hwf.1 (x.val / 5) ht
            have hne : (steps[x.val / 5]'ht).litPos + 1 ≠ (steps[x.val / 5]'ht).clauseWidth := by
              intro heq; apply hend
              unfold isClauseEnd; rw [List.getElem?_eq_getElem ht]; simp [heq]
            obtain ⟨ht1, _, _⟩ := hwf.2.1 (x.val / 5) ht (by omega)
            exact ht1
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨x.val / 5 + 1, Finset.mem_range.mpr hlt1, rfl⟩))

private theorem lmsScheduleGraph_adj_of_same_cliqueKey {n : ℕ} (steps : List (LitStep n))
    {x y : Fin (5 * steps.length)} (hxy : x ≠ y)
    (hkey : lmsCliqueKey steps x = lmsCliqueKey steps y) :
    (lmsScheduleGraph steps).adj x y = true := by
  have hval_ne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  dsimp only [lmsScheduleGraph, lmsScheduleAdj]
  simp only [hxy, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  unfold lmsCliqueKey at hkey
  have hrx : x.val % 5 = 0 ∨ x.val % 5 = 1 ∨ x.val % 5 = 2 ∨ x.val % 5 = 3 ∨ x.val % 5 = 4 := by
    omega
  have hry : y.val % 5 = 0 ∨ y.val % 5 = 1 ∨ y.val % 5 = 2 ∨ y.val % 5 = 3 ∨ y.val % 5 = 4 := by
    omega
  rcases hrx with rx | rx | rx | rx | rx <;> rcases hry with ry | ry | ry | ry | ry
  all_goals
    simp only [rx, ry, true_or, or_true, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
      or_self, Prod.mk.injEq] at hkey ⊢
  all_goals
    try (exfalso; (try split_ifs at hkey) <;> simp_all <;> omega)
  · left; left; left; left; left; left; exact ⟨hkey.2, Or.inl ⟨trivial, trivial⟩⟩
  · left; left; left; left; left; left; exact ⟨hkey.2, Or.inr ⟨trivial, trivial⟩⟩
  · cases hy3 : isClauseEnd steps (y.val / 5) <;> simp [hy3] at hkey
    left; left; right; simp [hkey, hy3]
  · cases hy4 : isClauseEnd steps (y.val / 5) <;> simp [hy4] at hkey
    right; simp [hkey]
  · cases hx3 : isClauseEnd steps (x.val / 5) <;> simp [hx3] at hkey
    left; left; right; simp [hkey]
  · cases hx3 : isClauseEnd steps (x.val / 5) <;> cases hy4 : isClauseEnd steps (y.val / 5) <;>
      simp [hx3, hy4] at hkey
    · right; simp [hkey]
    · left; left; right; simp [hkey]
  · cases hx4 : isClauseEnd steps (x.val / 5) <;> simp [hx4] at hkey
    left; right; simp [hkey.symm]
  · cases hx4 : isClauseEnd steps (x.val / 5) <;> cases hy3 : isClauseEnd steps (y.val / 5) <;>
      simp [hx4, hy3] at hkey
    · left; right; simp [hkey.symm]
    · left; left; right; simp [hkey]

/-- Every independent set of `lmsScheduleGraph steps` (for `ScheduleWF steps`) has cardinality at
most `lmsScheduleTarget steps`, and equality forces every clique key to be hit. -/
theorem lmsScheduleGraph_indSet_card_le {n : ℕ} {steps : List (LitStep n)} (hwf : ScheduleWF steps)
    (S : Finset (Fin (5 * steps.length))) (hS : IsIndSet (lmsScheduleGraph steps) S) :
    S.card ≤ lmsScheduleTarget steps ∧
    (S.card = lmsScheduleTarget steps →
      S.image (lmsCliqueKey steps) = lmsCliqueKeys steps) := by
  have hinj : Set.InjOn (lmsCliqueKey steps) S := by
    intro x hx y hy hkey
    by_contra hne
    have hadj := lmsScheduleGraph_adj_of_same_cliqueKey steps hne hkey
    have hf := hS x hx y hy
    rw [hadj] at hf; cases hf
  have hsub : S.image (lmsCliqueKey steps) ⊆ lmsCliqueKeys steps := by
    intro k hk
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
    exact lmsCliqueKey_mem hwf x
  have hcard_img : (S.image (lmsCliqueKey steps)).card = S.card :=
    Finset.card_image_of_injOn hinj
  have hle : S.card ≤ lmsScheduleTarget steps := by
    rw [← card_lmsCliqueKeys steps, ← hcard_img]
    exact Finset.card_le_card hsub
  refine ⟨hle, fun heq => Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [card_lmsCliqueKeys, hcard_img, heq]

/-- Helper indexing `flattenRound`: within `cs`, clause `i` starting at offset `off` occupies
contiguous steps `[off, off + (cs[i]).card)` with `litPos = 0, ..., card - 1`. -/
private theorem flattenClause_getElem {n : ℕ} (rIdx cIdx : ℕ) (C : Clause n) (j : ℕ)
    (hj : j < (flattenClause rIdx cIdx C).length) :
    let fc := flattenClause rIdx cIdx C
    (fc[j]'hj).roundIdx = rIdx ∧
    (fc[j]'hj).clauseIdx = cIdx ∧
    (fc[j]'hj).litPos = j ∧
    (fc[j]'hj).clauseWidth = C.card ∧
    (fc[j]'hj).stepLit ∈ C := by
  intro fc
  dsimp only [fc, flattenClause] at hj ⊢
  simp only [List.length_map, List.length_finRange, Finset.length_sort] at hj
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, Fin.val_mk,
    Finset.length_sort, true_and]
  let ls := C.sort
  have hmem : ls[j]'(by dsimp [ls]; rw [Finset.length_sort]; exact hj) ∈ ls := List.getElem_mem _
  exact (Finset.mem_sort _).mp hmem

private theorem scheduleWF_append {n : ℕ} {xs ys : List (LitStep n)}
    (hx : ScheduleWF xs) (hy : ScheduleWF ys) : ScheduleWF (xs ++ ys) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [List.length_append] at ht
    by_cases hlt : t < xs.length
    · rw [List.getElem_append_left hlt]; exact hx.1 t hlt
    · rw [List.getElem_append_right (by omega)]; exact hy.1 (t - xs.length) (by omega)
  · intro t ht hpos
    rw [List.length_append] at ht
    by_cases hlt : t < xs.length
    · rw [List.getElem_append_left hlt] at hpos ⊢
      obtain ⟨ht1, hp, hw⟩ := hx.2.1 t hlt hpos
      refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
      · rw [List.getElem_append_left ht1]; exact hp
      · rw [List.getElem_append_left ht1]; exact hw
    · rw [List.getElem_append_right (by omega)] at hpos ⊢
      obtain ⟨ht1, hp, hw⟩ := hy.2.1 (t - xs.length) (by omega) hpos
      have hge1 : xs.length ≤ t + 1 := by omega
      have hsub : t + 1 - xs.length = t - xs.length + 1 := by omega
      refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
      · rw [List.getElem_append_right hge1]; simpa [hsub] using hp
      · rw [List.getElem_append_right hge1]; simpa [hsub] using hw
  · intro t ht hpos
    rw [List.length_append] at ht
    by_cases hlt : t < xs.length
    · rw [List.getElem_append_left hlt] at hpos ⊢
      obtain ⟨ht0, hp, hw⟩ := hx.2.2 t hlt hpos
      refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega)]; exact hp
      · rw [List.getElem_append_left (by omega)]; exact hw
    · rw [List.getElem_append_right (by omega)] at hpos ⊢
      obtain ⟨ht0, hp, hw⟩ := hy.2.2 (t - xs.length) (by omega) hpos
      have hpos_sub : 0 < t - xs.length := by
        by_contra h0; push Not at h0
        have hzero : t - xs.length = 0 := by omega
        -- `t - xs.length = 0` would contradict `hp : ... + 1 = litPos`? Wait: `t - 1 < xs.length`
        -- cannot happen if `0 < (ys[0]).litPos`, wait `hy.2.2` holds for `0` only if `0 < 0`? No,
        -- `0 - 1 = 0`, so `hp : (ys[0]).litPos + 1 = (ys[0]).litPos` is impossible!
        simp only [hzero, Nat.zero_sub] at hp; omega
      have hge0 : xs.length ≤ t - 1 := by omega
      have hsub : t - 1 - xs.length = t - xs.length - 1 := by omega
      refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
      · rw [List.getElem_append_right hge0]; simpa [hsub] using hp
      · rw [List.getElem_append_right hge0]; simpa [hsub] using hw

private theorem scheduleWF_flatMap {n : ℕ} {α : Type} (xs : List α) (f : α → List (LitStep n))
    (hf : ∀ a ∈ xs, ScheduleWF (f a)) : ScheduleWF (xs.flatMap f) := by
  induction xs with
  | nil => exact ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons a as ih =>
      rw [List.flatMap_cons]
      exact scheduleWF_append (hf a List.mem_cons_self)
        (ih fun b hb => hf b (List.mem_cons_of_mem a hb))

private theorem flattenClause_wf {n : ℕ} (rIdx cIdx : ℕ) (C : Clause n) :
    ScheduleWF (flattenClause rIdx cIdx C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, _, hpos, hw, _⟩ := flattenClause_getElem rIdx cIdx C t ht
    rw [hpos, hw]; rw [length_flattenClause] at ht; exact ht
  · intro t ht hlt
    obtain ⟨_, _, hpos, hw, _⟩ := flattenClause_getElem rIdx cIdx C t ht
    have ht1 : t + 1 < (flattenClause rIdx cIdx C).length := by
      rw [length_flattenClause]; omega
    obtain ⟨_, _, hpos1, hw1, _⟩ := flattenClause_getElem rIdx cIdx C (t + 1) ht1
    exact ⟨ht1, by omega, by omega⟩
  · intro t ht hgt
    obtain ⟨_, _, hpos, hw, _⟩ := flattenClause_getElem rIdx cIdx C t ht
    have ht0 : t - 1 < (flattenClause rIdx cIdx C).length := by omega
    obtain ⟨_, _, hpos0, hw0, _⟩ := flattenClause_getElem rIdx cIdx C (t - 1) ht0
    exact ⟨ht0, by omega, by omega⟩

/-- `lmsSchedule cs` satisfies `ScheduleWF` for every list of clauses `cs`. -/
theorem lmsSchedule_wf {n : ℕ} (cs : List (Clause n)) : ScheduleWF (lmsSchedule cs) :=
  scheduleWF_flatMap _ _ fun ρ _ =>
    scheduleWF_flatMap _ _ fun i _ => flattenClause_wf ρ.val i.val _

private theorem flatMap_block_slice {α β : Type} (xs : List α) (f : α → List β)
    (i : ℕ) (hi : i < xs.length) :
    let fm := xs.flatMap f
    let fi := f (xs[i]'hi)
    ∃ off : ℕ, ∃ hoff : off + fi.length ≤ fm.length,
      ∀ (j : ℕ) (hj : j < fi.length),
        fm[off + j]'(by omega) = fi[j]'hj := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
      cases i with
      | zero =>
          refine ⟨0, by simp [List.flatMap_cons], fun j hj => ?_⟩
          simp only [Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
          exact List.getElem_append_left hj
      | succ i =>
          simp only [List.length_cons] at hi
          obtain ⟨off, hoff, hget⟩ := ih i (by omega)
          refine ⟨(f a).length + off,
            by simp only [List.flatMap_cons, List.length_append, List.getElem_cons_succ]; omega,
            fun j hj => ?_⟩
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          have hge : (f a).length ≤ (f a).length + off + j := by omega
          rw [List.getElem_append_right hge]
          have hsub : (f a).length + off + j - (f a).length = off + j := by omega
          simpa [hsub] using hget j hj

/-- Uniform slice lemma for `lmsSchedule cs`: round `ρ` occupies steps `[ρ * L, (ρ + 1) * L)`
where `L = (cs.map Finset.card).sum`, and every clause `C ∈ cs` appears as a contiguous block of
length `C.card` inside round `ρ`. -/
private theorem lmsSchedule_round_clause_slice {n : ℕ} (cs : List (Clause n))
    (ρ : Fin (n + 1)) (C : Clause n) (hC : C ∈ cs) :
    let L := (cs.map Finset.card).sum
    let sc := lmsSchedule cs
    ∃ off : ℕ, ρ.val * L ≤ off ∧ ∃ hoff : off + C.card ≤ (ρ.val + 1) * L,
      (∀ (j : ℕ) (hj : j < C.card),
        let hlt : off + j < sc.length := by
          dsimp [sc]; rw [length_lmsSchedule]
          have h1 : (ρ.val + 1) * L ≤ (n + 1) * L := Nat.mul_le_mul_right L ρ.isLt
          dsimp [L] at hoff h1; omega
        (sc[off + j]'hlt).litPos = j ∧
        (sc[off + j]'hlt).clauseWidth = C.card ∧
        (sc[off + j]'hlt).stepLit ∈ C) := by
  intro L sc
  obtain ⟨cIdx, hcIdx, rfl⟩ := List.mem_iff_getElem.mp hC
  have hround : ∀ (r : ℕ) (hr : r < n + 1) (k : ℕ) (hk : k < L),
      let fr := flattenRound r cs
      sc[r * L + k]'(by
        dsimp [sc]; rw [length_lmsSchedule]
        have h1 : r * L + k < (r + 1) * L := by rw [Nat.succ_mul]; omega
        have h2 : (r + 1) * L ≤ (n + 1) * L := Nat.mul_le_mul_right L hr
        dsimp only [L] at h1 h2 ⊢; omega) =
      fr[k]'(by dsimp [fr]; rw [length_flattenRound]; exact hk) := by
    intro r hr k hk
    have haux : ∀ (m : ℕ) (f : ℕ → List (LitStep n)) (hf : ∀ u < m, (f u).length = L),
        ∀ (r : ℕ) (hr : r < m) (k : ℕ) (hk : k < L),
          let fm := (List.finRange m).flatMap fun u => f u.val
          let fr := f r
          fm[r * L + k]? = some (fr[k]'(by dsimp only [fr]; rw [hf r hr]; exact hk)) := by
      intro m
      induction m with
      | zero => intro _ _ r hr; omega
      | succ m ih =>
          intro f hf r hr k hk
          dsimp only
          rw [List.finRange_succ, List.flatMap_cons]
          cases r with
          | zero =>
              simp only [Nat.zero_mul, Nat.zero_add, Fin.val_zero]
              have hk0 : k < (f 0).length := by rw [hf 0 (by omega)]; exact hk
              rw [List.getElem?_append_left hk0, List.getElem?_eq_getElem hk0]
          | succ r =>
              simp only [Fin.val_zero]
              have hlen0 : (f 0).length = L := hf 0 (by omega)
              have hge : (f 0).length ≤ (r + 1) * L + k := by
                rw [hlen0, Nat.succ_mul]; omega
              rw [List.getElem?_append_right hge]
              have hsub : (r + 1) * L + k - (f 0).length = r * L + k := by
                rw [hlen0, Nat.succ_mul]; omega
              have hmap : (List.map Fin.succ (List.finRange m)).flatMap (fun u => f u.val) =
                  (List.finRange m).flatMap (fun u => f (u.val + 1)) := by
                rw [List.flatMap_map]; rfl
              rw [hmap, hsub]
              exact ih (fun u => f (u + 1)) (fun u hu => hf (u + 1) (by omega)) r (by omega) k hk
    have hopt := haux (n + 1) (fun u => flattenRound u cs) (fun u _ => length_flattenRound u cs)
      r hr k hk
    have hlt : r * L + k < sc.length := by
      dsimp only [sc]; rw [length_lmsSchedule]
      have h1 : r * L + k < (r + 1) * L := by rw [Nat.succ_mul]; omega
      have h2 : (r + 1) * L ≤ (n + 1) * L := Nat.mul_le_mul_right L hr
      dsimp only [L] at h1 h2 ⊢; omega
    let fr0 := flattenRound r cs
    have hopt' : sc[r * L + k]? = some (fr0[k]'(by dsimp only [fr0]; rw [length_flattenRound]; exact hk)) :=
      hopt
    rw [List.getElem?_eq_getElem hlt] at hopt'
    exact Option.some.inj hopt'
  obtain ⟨off0, hoff0, hget0⟩ := flatMap_block_slice (List.finRange cs.length)
    (fun i => flattenClause ρ.val i.val (cs[i.val]'i.isLt)) cIdx (by simp [hcIdx])
  simp only [List.getElem_finRange, Fin.val_cast, Fin.val_mk, length_flattenClause] at hoff0 hget0
  have hoff0' : off0 + (cs[cIdx]'hcIdx).card ≤ L := by
    have hlen_fr : ((List.finRange cs.length).flatMap fun i : Fin cs.length =>
        flattenClause ρ.val i.val (cs[i.val]'i.isLt)).length = L := length_flattenRound ρ.val cs
    omega
  refine ⟨ρ.val * L + off0, by omega, ⟨by rw [Nat.succ_mul]; omega, fun j hj => ?_⟩⟩
  have hkj : off0 + j < L := by omega
  have hstep1 := hround ρ.val ρ.isLt (off0 + j) hkj
  let fr := flattenRound ρ.val cs
  let fc := flattenClause ρ.val cIdx (cs[cIdx]'hcIdx)
  have hstep2 : fr[off0 + j]'(by dsimp [fr]; rw [length_flattenRound]; exact hkj) =
      fc[j]'(by dsimp [fc]; rw [length_flattenClause]; exact hj) := by
    simpa [fr, fc, flattenRound] using hget0 j hj
  have hEq : sc[ρ.val * L + off0 + j]'(by
      dsimp only [sc]; rw [length_lmsSchedule]
      have h1 : (ρ.val + 1) * L ≤ (n + 1) * L := Nat.mul_le_mul_right L ρ.isLt
      rw [Nat.succ_mul] at h1; dsimp only [L] at h1 hoff0' hkj ⊢; omega) =
      fc[j]'(by dsimp [fc]; rw [length_flattenClause]; exact hj) := by
    have hidx : ρ.val * L + off0 + j = ρ.val * L + (off0 + j) := by omega
    simpa [hidx] using hstep1.trans hstep2
  dsimp only
  rw [hEq]
  obtain ⟨_, _, h1, h2, h3⟩ := flattenClause_getElem ρ.val cIdx (cs[cIdx]'hcIdx) j
    (by rw [length_flattenClause]; exact hj)
  exact ⟨h1, h2, h3⟩

private theorem flatMap_index_in_block {α β : Type} (xs : List α) (f : α → List β)
    (t : ℕ) (ht : t < (xs.flatMap f).length) :
    let fm := xs.flatMap f
    ∃ a ∈ xs, ∃ off : ℕ, off ≤ t ∧ t < off + (f a).length ∧
      ∃ h3 : off + (f a).length ≤ fm.length,
      ∀ (j : ℕ) (hj : j < (f a).length),
        let fa := f a
        fm[off + j]'(by omega) = fa[j]'hj := by
  induction xs generalizing t with
  | nil => simp at ht
  | cons a as ih =>
      rw [List.flatMap_cons, List.length_append] at ht
      by_cases hlt : t < (f a).length
      · refine ⟨a, List.mem_cons_self, 0, Nat.zero_le _, by omega,
          ⟨by rw [List.flatMap_cons, List.length_append]; omega, fun j hj => ?_⟩⟩
        simp only [Nat.zero_add, List.flatMap_cons]
        exact List.getElem_append_left hj
      · obtain ⟨b, hb, off, h1, h2, h3, hget⟩ := ih (t - (f a).length) (by omega)
        refine ⟨b, List.mem_cons_of_mem a hb, (f a).length + off, by omega, by omega,
          ⟨by rw [List.flatMap_cons, List.length_append]; omega, fun j hj => ?_⟩⟩
        let fm' := (a :: as).flatMap f
        let fb := f b
        have hopt : fm'[(f a).length + off + j]? = some (fb[j]'hj) := by
          dsimp only [fm', fb]
          rw [List.flatMap_cons, List.getElem?_append_right (by omega)]
          have hsub : (f a).length + off + j - (f a).length = off + j := by omega
          rw [hsub, List.getElem?_eq_getElem (by omega), hget j hj]
        have hlt_tot : (f a).length + off + j < fm'.length := by
          dsimp only [fm']; rw [List.flatMap_cons, List.length_append]; omega
        rw [List.getElem?_eq_getElem hlt_tot] at hopt
        exact Option.some.inj hopt

/-- Every step `t` in `lmsSchedule cs` lies inside a contiguous `flattenClause` block for some
`C ∈ cs` starting at `t0 = t - litPos` of length `C.card = clauseWidth`, with `litPos ≤ t`. -/
private theorem lmsSchedule_step_clause_block {n : ℕ} (cs : List (Clause n))
    (t : ℕ) (ht : t < (lmsSchedule cs).length) :
    let steps := lmsSchedule cs
    let t0 := t - (steps[t]'ht).litPos
    let w := (steps[t]'ht).clauseWidth
    (steps[t]'ht).litPos ≤ t ∧
    ∃ C ∈ cs, C.card = w ∧ ∃ hbound : t0 + w ≤ steps.length,
      (∀ (j : ℕ) (hj : j < w), (steps[t0 + j]'(by omega)).stepLit ∈ C) ∧
      (∀ ℓ ∈ C, ∃ j, ∃ hj : j < w, (steps[t0 + j]'(by omega)).stepLit = ℓ) := by
  intro steps t0 w
  obtain ⟨ρ, _, offR, hR1, hR2, hR3, hRget⟩ :=
    flatMap_index_in_block (List.finRange (n + 1)) (fun ρ => flattenRound ρ.val cs) t ht
  have hR_len : (flattenRound ρ.val cs).length =
      ((List.finRange cs.length).flatMap fun i : Fin cs.length =>
        flattenClause ρ.val i.val (cs[i.val]'i.isLt)).length := rfl
  have hS_len : steps.length =
      ((List.finRange (n + 1)).flatMap fun ρ => flattenRound ρ.val cs).length := rfl
  obtain ⟨i, _, offC, hC1, hC2, hC3, hCget⟩ :=
    flatMap_index_in_block (List.finRange cs.length)
      (fun i => flattenClause ρ.val i.val (cs[i.val]'i.isLt)) (t - offR) (by omega)
  let C := cs[i.val]'i.isLt
  let fc := flattenClause ρ.val i.val C
  have hlenC : fc.length = C.card := length_flattenClause _ _ _
  have hlenC' : (flattenClause ρ.val i.val (cs[i.val]'i.isLt)).length = C.card := hlenC
  have hget : ∀ (j : ℕ) (hj : j < C.card),
      steps[offR + offC + j]'(by rw [hS_len]; omega) = fc[j]'(by rw [hlenC]; exact hj) :=
    fun j hj => by
      have h1 := hRget (offC + j) (by rw [hR_len]; omega)
      have h2 := hCget j (by rw [hlenC']; exact hj)
      have hidx : offR + offC + j = offR + (offC + j) := by omega
      simpa [steps, lmsSchedule, fc, C, hidx] using h1.trans h2
  have hjt : t - (offR + offC) < C.card := by omega
  have hstep_t := hget (t - (offR + offC)) hjt
  have hidx_t : offR + offC + (t - (offR + offC)) = t := by omega
  obtain ⟨_, _, hp_t, hw_t, _⟩ := flattenClause_getElem ρ.val i.val C (t - (offR + offC))
    (by rw [hlenC]; exact hjt)
  have hlit_t : (steps[t]'ht).litPos = t - (offR + offC) := by
    have := congrArg LitStep.litPos hstep_t
    simpa [fc, hidx_t, hp_t] using this
  have hwid_t : w = C.card := by
    have := congrArg LitStep.clauseWidth hstep_t
    simpa [w, fc, hidx_t, hw_t] using this
  have ht0_eq : t0 = offR + offC := by dsimp [t0]; omega
  have hbound : t0 + w ≤ steps.length := by rw [hS_len]; omega
  refine ⟨by omega, C, List.getElem_mem i.isLt, hwid_t.symm, ⟨hbound, fun j hj => ?_, fun ℓ hℓ => ?_⟩⟩
  · have h1 := hget j (by omega)
    obtain ⟨_, _, _, _, hm⟩ := flattenClause_getElem ρ.val i.val C j (by rw [hlenC]; omega)
    simpa [ht0_eq, h1] using hm
  · have hmem_sort : ℓ ∈ C.sort := (Finset.mem_sort _).mpr hℓ
    obtain ⟨j, hj, hℓeq⟩ := List.mem_iff_getElem.mp hmem_sort
    rw [Finset.length_sort] at hj
    refine ⟨j, by omega, ?_⟩
    have h1 := hget j hj
    simpa [ht0_eq, h1, fc, flattenClause] using hℓeq

/-- **Main LMS SAT-to-Independent-Set Equivalence (`lmsSchedule_sat_iff_hasIndSet`):**
For any list of nonempty clauses `cs : List (Clause n)`, `cs` is satisfiable if and only if
`lmsScheduleGraph (lmsSchedule cs)` has an independent set of size
`lmsScheduleTarget (lmsSchedule cs)`. -/
theorem lmsSchedule_sat_iff_hasIndSet {n : ℕ} (cs : List (Clause n))
    (hne : ∀ C ∈ cs, C.Nonempty) :
    (∃ α : Assignment n, ∀ C ∈ cs, clauseHolds α C) ↔
      HasIndSet (lmsScheduleGraph (lmsSchedule cs)) (lmsScheduleTarget (lmsSchedule cs)) := by
  let steps := lmsSchedule cs
  have hwf : ScheduleWF steps := lmsSchedule_wf cs
  constructor
  · -- Forward direction: build an exact target-sized independent set from `α`.
    rintro ⟨α, hα⟩
    let witPos : ℕ → ℕ → ℕ := fun t0 w =>
      ((List.range w).find? fun j =>
        match steps[t0 + j]? with
        | some st => decide (α st.stepLit.var = st.stepLit.val)
        | none => false).getD 0
    have hwit_spec : ∀ (t : ℕ) (ht : t < steps.length),
        let t0 := t - (steps[t]'ht).litPos
        let w := (steps[t]'ht).clauseWidth
        (steps[t]'ht).litPos ≤ t ∧
        witPos t0 w < w ∧
        ∃ htj : t0 + witPos t0 w < steps.length,
          α (steps[t0 + witPos t0 w]'htj).stepLit.var =
            (steps[t0 + witPos t0 w]'htj).stepLit.val := by
      intro t ht t0 w
      obtain ⟨hlit_le, C, hC, hCw, hbound, _, hsurj⟩ := lmsSchedule_step_clause_block cs t ht
      obtain ⟨ℓ, hℓC, hℓsat⟩ := hα C hC
      obtain ⟨j0, hj0, hℓ0⟩ := hsurj ℓ hℓC
      have hbound' : t0 + w ≤ steps.length := hbound
      have hj0' : j0 < w := hj0
      have hsome : ∃ j, (List.range w).find? (fun j =>
          match steps[t0 + j]? with
          | some st => decide (α st.stepLit.var = st.stepLit.val)
          | none => false) = some j := by
        cases hf : (List.range w).find? (fun j =>
            match steps[t0 + j]? with
            | some st => decide (α st.stepLit.var = st.stepLit.val)
            | none => false) with
        | some j => exact ⟨j, rfl⟩
        | none =>
            exfalso
            have h0 := List.find?_eq_none.mp hf j0 (List.mem_range.mpr hj0')
            have ht0j0 : t0 + j0 < steps.length := by omega
            rw [List.getElem?_eq_getElem ht0j0] at h0
            dsimp only at h0
            have hℓ0' : (steps[t0 + j0]'ht0j0).stepLit = ℓ := hℓ0
            rw [hℓ0'] at h0
            simp [hℓsat] at h0
      obtain ⟨j, hj⟩ := hsome
      have hjw : j < w := List.mem_range.mp (List.mem_of_find?_eq_some hj)
      have hpred := List.find?_some (p := fun j =>
          match steps[t0 + j]? with
          | some st => decide (α st.stepLit.var = st.stepLit.val)
          | none => false) hj
      have htj : t0 + j < steps.length := by omega
      rw [List.getElem?_eq_getElem htj] at hpred
      have hEq : witPos t0 w = j := by dsimp [witPos]; rw [hj]; rfl
      rw [hEq]
      exact ⟨hlit_le, hjw, htj, of_decide_eq_true hpred⟩
    let memS : Fin (5 * steps.length) → Bool := fun x =>
      let t := x.val / 5; let r := x.val % 5
      if ht : t < steps.length then
        let st := steps[t]'ht
        let jStar := witPos (t - st.litPos) st.clauseWidth
        if r = 0 then α st.stepLit.var
        else if r = 1 then !α st.stepLit.var
        else if r = 2 then decide (st.litPos = jStar)
        else if r = 3 then
          if isClauseEnd steps t then true else decide (st.litPos < jStar)
        else !isClauseEnd steps t && decide (jStar ≤ st.litPos)
      else false
    let S : Finset (Fin (5 * steps.length)) := Finset.univ.filter fun x => memS x = true
    have hS_ind : IsIndSet (lmsScheduleGraph steps) S := by
      intro x hx y hy
      have hmx : memS x = true := (Finset.mem_filter.mp hx).2
      have hmy : memS y = true := (Finset.mem_filter.mp hy).2
      have htx : x.val / 5 < steps.length := by omega
      have hty : y.val / 5 < steps.length := by omega
      by_contra hadj
      have hadjt : (lmsScheduleGraph steps).adj x y = true := by
        cases h : (lmsScheduleGraph steps).adj x y <;> simp_all
      dsimp only [lmsScheduleGraph, lmsScheduleAdj] at hadjt
      by_cases hxy : x = y
      · simp [hxy] at hadjt
      · simp only [hxy, ↓reduceIte, Bool.or_eq_true] at hadjt
        dsimp only [memS] at hmx hmy
        simp only [htx, hty, ↓reduceDIte] at hmx hmy
        rcases hadjt with (((((hvp | hvsf) | hvsb) | hlc) | hsc) | hcf) | hcb
        · simp only [decide_eq_true_eq] at hvp
          rcases hvp with ⟨hdiv, ⟨rx, ry⟩ | ⟨rx, ry⟩⟩ <;>
            simp only [rx, ry, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
              Bool.not_eq_true', hdiv] at hmx hmy <;> simp_all
        · rw [List.getElem?_eq_getElem htx] at hvsf
          simp only [decide_eq_true_eq] at hvsf
          obtain ⟨rx, ry, hnext⟩ := hvsf
          have hq := (nextStepFor_spec steps _ _ _ hnext).2.2.1 hty
          simp only [rx, ry, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
            Bool.not_eq_true', hq] at hmx hmy
          rw [hmy] at hmx; cases hmx
        · rw [List.getElem?_eq_getElem hty] at hvsb
          simp only [decide_eq_true_eq] at hvsb
          obtain ⟨ry, rx, hnext⟩ := hvsb
          have hq := (nextStepFor_spec steps _ _ _ hnext).2.2.1 htx
          simp only [rx, ry, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
            Bool.not_eq_true', hq] at hmx hmy
          rw [hmx] at hmy; cases hmy
        · rw [List.getElem?_eq_getElem htx] at hlc
          simp only [decide_eq_true_eq] at hlc
          obtain ⟨hdiv, ⟨rx, ry⟩ | ⟨ry, rx⟩⟩ := hlc
          · simp only [rx, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
              decide_eq_true_eq] at hmx
            have ⟨hlit_le, _, htj, hsat⟩ := hwit_spec (x.val / 5) htx
            have hidx : x.val / 5 - (steps[x.val / 5]'htx).litPos +
                witPos (x.val / 5 - (steps[x.val / 5]'htx).litPos)
                  (steps[x.val / 5]'htx).clauseWidth = x.val / 5 := by omega
            have hsatx : α (steps[x.val / 5]'htx).stepLit.var =
                (steps[x.val / 5]'htx).stepLit.val := by simpa [hidx] using hsat
            cases hv : (steps[x.val / 5]'htx).stepLit.val <;>
              simp only [hv, ↓reduceIte, Bool.false_eq_true] at ry hsatx <;>
              simp only [ry, ← hdiv, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                Bool.not_eq_true', hsatx] at hmy <;> cases hmy
          · simp only [ry, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
              decide_eq_true_eq, ← hdiv] at hmy
            have ⟨hlit_le, _, htj, hsat⟩ := hwit_spec (x.val / 5) htx
            have hidx : x.val / 5 - (steps[x.val / 5]'htx).litPos +
                witPos (x.val / 5 - (steps[x.val / 5]'htx).litPos)
                  (steps[x.val / 5]'htx).clauseWidth = x.val / 5 := by omega
            have hsatx : α (steps[x.val / 5]'htx).stepLit.var =
                (steps[x.val / 5]'htx).stepLit.val := by simpa [hidx] using hsat
            cases hv : (steps[x.val / 5]'htx).stepLit.val <;>
              simp only [hv, ↓reduceIte, Bool.false_eq_true] at rx hsatx <;>
              simp only [rx, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                Bool.not_eq_true', hsatx] at hmx <;> cases hmx
        · by_cases hend : isClauseEnd steps (x.val / 5) = true
          · simp only [hend, ↓reduceIte, decide_eq_true_eq] at hsc
            rcases hsc with ⟨hdiv, ⟨rx, ry⟩ | ⟨rx, ry⟩⟩ <;>
              simp only [rx, ry, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                ← hdiv, hend, Bool.not_true, Bool.false_and] at hmx hmy <;> simp_all
          · have hendf : isClauseEnd steps (x.val / 5) = false := Bool.eq_false_iff.mpr hend
            simp only [hendf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsc
            rcases hsc with ⟨hdiv, ⟨rx, ry⟩ | ⟨rx, ry⟩ | ⟨rx, ry⟩ | ⟨rx, ry⟩⟩ <;>
              simp only [rx, ry, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                ← hdiv, hendf, Bool.false_eq_true, Bool.not_false, Bool.true_and,
                decide_eq_true_eq] at hmx hmy <;> omega
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcf
          obtain ⟨hendf, hdiv, rx, hry⟩ := hcf
          have hltw : (steps[x.val / 5]'htx).litPos + 1 < (steps[x.val / 5]'htx).clauseWidth := by
            have h1 := hwf.1 (x.val / 5) htx
            have hne : (steps[x.val / 5]'htx).litPos + 1 ≠ (steps[x.val / 5]'htx).clauseWidth := by
              intro heq; unfold isClauseEnd at hendf
              rw [List.getElem?_eq_getElem htx] at hendf; simp [heq] at hendf
            omega
          obtain ⟨_, hp1, hw1⟩ := hwf.2.1 (x.val / 5) htx hltw
          have hpy : (steps[y.val / 5]'hty).litPos = (steps[x.val / 5]'htx).litPos + 1 := by
            simpa [hdiv] using hp1
          have hwy : (steps[y.val / 5]'hty).clauseWidth = (steps[x.val / 5]'htx).clauseWidth := by
            simpa [hdiv] using hw1
          have hsub_eq : y.val / 5 - (steps[y.val / 5]'hty).litPos =
              x.val / 5 - (steps[x.val / 5]'htx).litPos := by omega
          simp only [rx, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hendf, Bool.not_false,
            Bool.true_and, decide_eq_true_eq] at hmx
          rcases hry with ry | ⟨hyf, ry⟩
          · simp only [ry, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
              decide_eq_true_eq] at hmy
            rw [hsub_eq, hwy, hpy] at hmy; omega
          · simp only [ry, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
              hyf, Bool.false_eq_true, decide_eq_true_eq] at hmy
            rw [hsub_eq, hwy, hpy] at hmy; omega
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcb
          obtain ⟨hendf, hdiv, ry, hrx⟩ := hcb
          have hltw : (steps[y.val / 5]'hty).litPos + 1 < (steps[y.val / 5]'hty).clauseWidth := by
            have h1 := hwf.1 (y.val / 5) hty
            have hne : (steps[y.val / 5]'hty).litPos + 1 ≠ (steps[y.val / 5]'hty).clauseWidth := by
              intro heq; unfold isClauseEnd at hendf
              rw [List.getElem?_eq_getElem hty] at hendf; simp [heq] at hendf
            omega
          obtain ⟨_, hp1, hw1⟩ := hwf.2.1 (y.val / 5) hty hltw
          have hpx : (steps[x.val / 5]'htx).litPos = (steps[y.val / 5]'hty).litPos + 1 := by
            simpa [hdiv] using hp1
          have hwx : (steps[x.val / 5]'htx).clauseWidth = (steps[y.val / 5]'hty).clauseWidth := by
            simpa [hdiv] using hw1
          have hsub_eq : x.val / 5 - (steps[x.val / 5]'htx).litPos =
              y.val / 5 - (steps[y.val / 5]'hty).litPos := by omega
          simp only [ry, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hendf, Bool.not_false,
            Bool.true_and, decide_eq_true_eq] at hmy
          rcases hrx with rx | ⟨hxf, rx⟩
          · simp only [rx, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
              decide_eq_true_eq] at hmx
            rw [hsub_eq, hwx, hpx] at hmx; omega
          · simp only [rx, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
              hxf, Bool.false_eq_true, decide_eq_true_eq] at hmx
            rw [hsub_eq, hwx, hpx] at hmx; omega
    have hcard_ge : lmsScheduleTarget steps ≤ S.card := by
      rw [← card_lmsCliqueKeys steps]
      have hsurj_keys : lmsCliqueKeys steps ⊆ S.image (lmsCliqueKey steps) := by
        intro k hk
        unfold lmsCliqueKeys at hk
        rcases Finset.mem_union.mp hk with h01 | h2
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h0
            rw [Finset.mem_range] at ht
            cases hαv : α (steps[t]'ht).stepLit.var with
            | true =>
                refine Finset.mem_image.mpr ⟨⟨5 * t, by omega⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · dsimp only [memS]; simp [ht, hαv]
                · unfold lmsCliqueKey; simp
            | false =>
                have hd : (5 * t + 1) / 5 = t := by omega
                have hm : (5 * t + 1) % 5 = 1 := by omega
                refine Finset.mem_image.mpr ⟨⟨5 * t + 1, by omega⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · dsimp only [memS]; simp [hd, hm, ht, hαv]
                · unfold lmsCliqueKey; simp [hd, hm]
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
            rw [Finset.mem_range] at ht
            have ⟨hlit_le, hjStar_lt, _, _⟩ := hwit_spec t ht
            set jStar := witPos (t - (steps[t]'ht).litPos) (steps[t]'ht).clauseWidth
            rcases lt_trichotomy (steps[t]'ht).litPos jStar with hlt | heq | hgt
            · have hendf : isClauseEnd steps t = false := by
                unfold isClauseEnd; rw [List.getElem?_eq_getElem ht]; simp; omega
              have hd : (5 * t + 3) / 5 = t := by omega
              have hm : (5 * t + 3) % 5 = 3 := by omega
              refine Finset.mem_image.mpr ⟨⟨5 * t + 3, by omega⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · dsimp only [memS]; simp [hd, hm, ht, hendf, jStar, hlt]
              · unfold lmsCliqueKey; simp [hd, hm, hendf]
            · have hd : (5 * t + 2) / 5 = t := by omega
              have hm : (5 * t + 2) % 5 = 2 := by omega
              refine Finset.mem_image.mpr ⟨⟨5 * t + 2, by omega⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · dsimp only [memS]
                simp only [hd, hm, ht, ↓reduceDIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                  ↓reduceIte, decide_eq_true_eq]
                exact heq
              · unfold lmsCliqueKey; simp [hd, hm]
            · have hpos : 0 < (steps[t]'ht).litPos := by omega
              obtain ⟨ht0, hp0, hw0⟩ := hwf.2.2 t ht hpos
              have hlt_w := hwf.1 t ht
              have ht_pos : 0 < t := by omega
              have hend0 : isClauseEnd steps (t - 1) = false := by
                unfold isClauseEnd; rw [List.getElem?_eq_getElem ht0]
                simp only [decide_eq_false_iff_not]; omega
              have hsub0 : t - 1 - (steps[t - 1]'ht0).litPos = t - (steps[t]'ht).litPos := by omega
              have hd : (5 * (t - 1) + 4) / 5 = t - 1 := by omega
              have hm : (5 * (t - 1) + 4) % 5 = 4 := by omega
              refine Finset.mem_image.mpr ⟨⟨5 * (t - 1) + 4, by omega⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · dsimp only [memS]
                simp only [hd, hm, ht0, ↓reduceDIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                  ↓reduceIte, hend0, Bool.not_false, Bool.true_and, decide_eq_true_eq]
                rw [hsub0, hw0]
                dsimp only [jStar] at hgt; omega
              · unfold lmsCliqueKey; simp [hd, hm, hend0]; omega
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
          obtain ⟨htr, hend⟩ := Finset.mem_filter.mp ht
          rw [Finset.mem_range] at htr
          have hd : (5 * t + 3) / 5 = t := by omega
          have hm : (5 * t + 3) % 5 = 3 := by omega
          refine Finset.mem_image.mpr ⟨⟨5 * t + 3, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp only [memS]; simp [hd, hm, htr, hend]
          · unfold lmsCliqueKey; simp [hd, hm, hend]
      exact (Finset.card_le_card hsurj_keys).trans Finset.card_image_le
    exact ⟨S, le_antisymm (lmsScheduleGraph_indSet_card_le hwf S hS_ind).1 hcard_ge, hS_ind⟩
  · -- Reverse direction: extract a satisfying assignment via pigeonhole over `n + 1` rounds.
    rintro ⟨S, hScard, hSind⟩
    by_cases hcs_nil : cs = []
    · subst hcs_nil; exact ⟨fun _ => false, fun _ h => nomatch h⟩
    have hkeys := (lmsScheduleGraph_indSet_card_le hwf S hSind).2 hScard
    let valS : ℕ → Bool := fun t =>
      if ht : t < steps.length then decide ((⟨5 * t, by omega⟩ : Fin (5 * steps.length)) ∈ S)
      else false
    have hvalS_false_b : ∀ (t : ℕ) (ht : t < steps.length),
        valS t = false → (⟨5 * t + 1, by omega⟩ : Fin (5 * steps.length)) ∈ S := by
      intro t ht hf
      have hmem : (0, t) ∈ S.image (lmsCliqueKey steps) := by
        rw [hkeys]; unfold lmsCliqueKeys
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩))
      obtain ⟨x, hxS, hxkey⟩ := Finset.mem_image.mp hmem
      unfold lmsCliqueKey at hxkey
      have h01 : x.val % 5 = 0 ∨ x.val % 5 = 1 := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hxkey
        split_ifs at hxkey <;> simp at hxkey
      simp only [h01, ↓reduceIte, Prod.mk.injEq] at hxkey
      rcases h01 with r0 | r1
      · exfalso
        have hxa : x = ⟨5 * t, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hxa] at hxS
        dsimp only [valS] at hf; simp [ht, hxS] at hf
      · have hxb : x = ⟨5 * t + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [← hxb]
    have hvalS_mono : ∀ (t t' : ℕ) (ht : t < steps.length) (ht' : t' < steps.length),
        t ≤ t' → (steps[t]'ht).stepLit.var = (steps[t']'ht').stepLit.var →
        valS t = false → valS t' = false := by
      intro t t' ht ht' hle hvar hft
      obtain ⟨d, hd⟩ : ∃ d, t' - t = d := ⟨t' - t, rfl⟩
      induction d using Nat.strongRecOn generalizing t with
      | ind d ih =>
          by_cases heq : t = t'
          · subst heq; exact hft
          · have hlt : t < t' := by omega
            have hsome : ∃ s, nextStepFor steps t (steps[t]'ht).stepLit.var = some s := by
              unfold nextStepFor
              cases hf : (List.range steps.length).find? (fun s => decide (t < s) &&
                  match steps[s]? with
                  | some st => decide (st.stepLit.var = (steps[t]'ht).stepLit.var)
                  | none => false) with
              | some s => exact ⟨s, rfl⟩
              | none =>
                  exfalso
                  have h0 := List.find?_eq_none.mp hf t' (List.mem_range.mpr ht')
                  rw [List.getElem?_eq_getElem ht'] at h0
                  simp [hlt, hvar] at h0
            obtain ⟨s, hs⟩ := hsome
            obtain ⟨hts, hslt, hsq, hsmin⟩ := nextStepFor_spec steps t s _ hs
            have hst' : s ≤ t' := by
              by_contra hgt; exact hsmin t' ht' hlt (by omega) hvar.symm
            have hfs : valS s = false := by
              by_contra hnt
              have hts_true : valS s = true := by cases h : valS s <;> simp_all
              dsimp only [valS] at hts_true
              simp only [hslt, ↓reduceDIte, decide_eq_true_eq] at hts_true
              have hb := hvalS_false_b t ht hft
              have hadj : (lmsScheduleGraph steps).adj ⟨5 * t + 1, by omega⟩
                  ⟨5 * s, by omega⟩ = true := by
                dsimp only [lmsScheduleGraph, lmsScheduleAdj]
                have hne_v : (⟨5 * t + 1, by omega⟩ : Fin (5 * steps.length)) ≠
                    ⟨5 * s, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp only [hne_v, ↓reduceIte, Bool.or_eq_true]
                left; left; left; left; left; right
                have hd1 : (5 * t + 1) / 5 = t := by omega
                have hr1 : (5 * t + 1) % 5 = 1 := by omega
                have hd2 : (5 * s) / 5 = s := by omega
                have hr2 : (5 * s) % 5 = 0 := by omega
                simp only [hd1, hr1, hd2, hr2, List.getElem?_eq_getElem ht, hs, decide_eq_true_eq,
                  and_self]
              have hf0 := hSind _ hb _ hts_true
              rw [hadj] at hf0; cases hf0
            exact ih (t' - s) (by omega) s hslt hst' ((hsq hslt).trans hvar) hfs rfl
    -- Pigeonhole across the `n + 1` rounds of length `L = (cs.map Finset.card).sum`.
    let L := (cs.map Finset.card).sum
    have hLpos : 0 < L := by
      cases cs with
      | nil => exact absurd rfl hcs_nil
      | cons C cs' =>
          have hCpos : 0 < C.card := Finset.card_pos.mpr (hne C List.mem_cons_self)
          dsimp only [L]; rw [List.map_cons, List.sum_cons]; omega
    let firstFalse : Fin n → ℕ := fun q =>
      ((List.range steps.length).find? fun t =>
        match steps[t]? with
        | some st => decide (st.stepLit.var = q ∧ valS t = false)
        | none => false).getD steps.length
    have hff_spec : ∀ (q : Fin n) (t : ℕ) (ht : t < steps.length),
        (steps[t]'ht).stepLit.var = q →
        (t < firstFalse q → valS t = true) ∧ (firstFalse q ≤ t → valS t = false) := by
      intro q t ht hq
      cases hf : (List.range steps.length).find? (fun s =>
          match steps[s]? with
          | some st => decide (st.stepLit.var = q ∧ valS s = false)
          | none => false) with
      | none =>
          have hff : firstFalse q = steps.length := by dsimp [firstFalse]; rw [hf]; rfl
          rw [hff]
          refine ⟨fun _ => ?_, fun hge => by omega⟩
          by_contra hnt
          have hft : valS t = false := by cases h : valS t <;> simp_all
          have h0 := List.find?_eq_none.mp hf t (List.mem_range.mpr ht)
          rw [List.getElem?_eq_getElem ht] at h0
          simp [hq, hft] at h0
      | some p =>
          have hff : firstFalse q = p := by dsimp [firstFalse]; rw [hf]; rfl
          rw [hff]
          have hplt : p < steps.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          have hpred := List.find?_some (p := fun s =>
              match steps[s]? with
              | some st => decide (st.stepLit.var = q ∧ valS s = false)
              | none => false) hf
          rw [List.getElem?_eq_getElem hplt] at hpred
          obtain ⟨hpq, hpf⟩ := of_decide_eq_true hpred
          refine ⟨fun hlt => ?_, fun hle => hvalS_mono p t hplt ht hle (hpq.trans hq.symm) hpf⟩
          by_contra hnt
          have hft : valS t = false := by cases h : valS t <;> simp_all
          obtain ⟨_, i, hi, hir, hmin⟩ := List.find?_eq_some_iff_getElem.mp hf
          rw [List.getElem_range] at hir; subst hir
          have hfalse := hmin t hlt
          rw [List.getElem_range, List.getElem?_eq_getElem ht] at hfalse
          simp [hq, hft] at hfalse
    -- At most `n` rounds contain `firstFalse q` for some `q : Fin n`, so one round `ρ*` is clean!
    let badMap : Fin n → Fin (n + 1) := fun q =>
      if h : firstFalse q < steps.length then
        ⟨firstFalse q / L, by
          have hlen : steps.length = (n + 1) * L := length_lmsSchedule cs
          have hlt : firstFalse q < L * (n + 1) := by rw [Nat.mul_comm]; omega
          exact Nat.div_lt_of_lt_mul hlt⟩
      else ⟨0, Nat.succ_pos n⟩
    have hclean : ∃ ρ : Fin (n + 1), ∀ q : Fin n,
        firstFalse q < steps.length → firstFalse q / L ≠ ρ.val := by
      have hcard_lt : (Finset.univ.image badMap).card < (Finset.univ : Finset (Fin (n + 1))).card := by
        calc (Finset.univ.image badMap).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := Fintype.card_fin n
          _ < n + 1 := Nat.lt_succ_self n
          _ = (Finset.univ : Finset (Fin (n + 1))).card := (Fintype.card_fin (n + 1)).symm
      have hss : Finset.univ.image badMap ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hEq => by
          rw [hEq] at hcard_lt; exact lt_irrefl _ hcard_lt⟩
      obtain ⟨ρ, _, hρ_nmem⟩ := Finset.exists_of_ssubset hss
      refine ⟨ρ, fun q hq hdiv => hρ_nmem (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, ?_⟩)⟩
      apply Fin.ext; dsimp [badMap]; simp [hq, hdiv]
    obtain ⟨ρ, hρ⟩ := hclean
    let α : Assignment n := fun q => decide ((ρ.val + 1) * L ≤ firstFalse q)
    have hα_round : ∀ (t : ℕ) (ht : t < steps.length),
        ρ.val * L ≤ t → t < (ρ.val + 1) * L →
        valS t = α (steps[t]'ht).stepLit.var := by
      intro t ht hlo hhi
      set q := (steps[t]'ht).stepLit.var
      by_cases hle : (ρ.val + 1) * L ≤ firstFalse q
      · simp only [α, hle, decide_true]
        exact (hff_spec q t ht rfl).1 (by omega)
      · simp only [α, hle, decide_false]
        have hlt_len : firstFalse q < steps.length := by
          have : steps.length = (n + 1) * L := length_lmsSchedule cs
          have : (ρ.val + 1) * L ≤ (n + 1) * L := Nat.mul_le_mul_right L ρ.isLt
          omega
        have hne_ρ : firstFalse q / L ≠ ρ.val := hρ q hlt_len
        have hdiv_le : firstFalse q / L ≤ ρ.val := by
          have h1 : firstFalse q < (ρ.val + 1) * L := by omega
          have h2 : firstFalse q / L < ρ.val + 1 := Nat.div_lt_of_lt_mul (by linarith)
          omega
        have hff_lt : firstFalse q < ρ.val * L := by
          have hdiv_lt : firstFalse q / L < ρ.val := by omega
          have h1 := Nat.div_add_mod (firstFalse q) L
          have h2 := Nat.mod_lt (firstFalse q) hLpos
          have h3 : (firstFalse q / L + 1) * L ≤ ρ.val * L := Nat.mul_le_mul_right L hdiv_lt
          rw [Nat.succ_mul] at h3
          rw [Nat.mul_comm L] at h1
          omega
        exact (hff_spec q t ht rfl).2 (by omega)
    refine ⟨α, fun C hC => ?_⟩
    obtain ⟨off, hoff_lo, hoff_hi, hslice⟩ := lmsSchedule_round_clause_slice cs ρ C hC
    have hCpos : 0 < C.card := Finset.card_pos.mpr (hne C hC)
    -- Some step `off + j` (`j < C.card`) MUST have its literal anchor `c_{off + j} ∈ S`!
    have hex_c : ∃ j < C.card,
        ∃ hlt : off + j < steps.length, (⟨5 * (off + j) + 2, by omega⟩ : Fin (5 * steps.length)) ∈ S := by
      by_contra hnone
      push Not at hnone
      have hind_u : ∀ j < C.card, j + 1 < C.card ∧
          ∃ hlt : off + j < steps.length,
            (⟨5 * (off + j) + 3, by omega⟩ : Fin (5 * steps.length)) ∈ S := by
        intro j hj
        induction j with
        | zero =>
            have hlt0 : off + 0 < steps.length := by
              dsimp [steps]; rw [length_lmsSchedule]
              have h1 : (ρ.val + 1) * L ≤ (n + 1) * L := Nat.mul_le_mul_right L ρ.isLt
              dsimp [L] at h1; omega
            obtain ⟨hp0, hw0, _⟩ := hslice 0 hCpos
            have hmem : (1, off + 0) ∈ S.image (lmsCliqueKey steps) := by
              rw [hkeys]; unfold lmsCliqueKeys
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨off + 0, Finset.mem_range.mpr hlt0, rfl⟩))
            obtain ⟨x, hxS, hxkey⟩ := Finset.mem_image.mp hmem
            have hrx : x.val % 5 = 0 ∨ x.val % 5 = 1 ∨ x.val % 5 = 2 ∨
                x.val % 5 = 3 ∨ x.val % 5 = 4 := by omega
            unfold lmsCliqueKey at hxkey
            rcases hrx with r0 | r1 | r2 | r3 | r4
            · simp [r0] at hxkey
            · simp [r1] at hxkey
            · simp only [r2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                or_self, Prod.mk.injEq] at hxkey
              exfalso
              have hxEq : x = ⟨5 * (off + 0) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
              exact hnone 0 hCpos hlt0 (hxEq ▸ hxS)
            · simp only [r3, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                or_self] at hxkey
              by_cases hend : isClauseEnd steps (x.val / 5) = true
              · simp [hend] at hxkey
              · have hendf := Bool.eq_false_iff.mpr hend
                simp only [hendf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hxkey
                have hxEq : x = ⟨5 * (off + 0) + 3, by omega⟩ := Fin.ext (by dsimp; omega)
                have hne_end : ¬(0 + 1 = C.card) := by
                  intro heq; apply hend; unfold isClauseEnd
                  rw [hxkey.2, List.getElem?_eq_getElem hlt0]
                  have hp0' : (steps[off + 0]'hlt0).litPos = 0 := hp0
                  have hw0' : (steps[off + 0]'hlt0).clauseWidth = C.card := hw0
                  simp only [Nat.add_zero] at hp0' hw0'
                  simp [hp0', hw0', heq]
                exact ⟨by omega, hlt0, hxEq ▸ hxS⟩
            · simp only [r4, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                or_self] at hxkey
              by_cases hend : isClauseEnd steps (x.val / 5) = true
              · simp [hend] at hxkey
              · have hendf := Bool.eq_false_iff.mpr hend
                simp only [hendf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hxkey
                exfalso
                have htx : x.val / 5 < steps.length := by omega
                have hltw : (steps[x.val / 5]'htx).litPos + 1 < (steps[x.val / 5]'htx).clauseWidth := by
                  have h1 := hwf.1 (x.val / 5) htx
                  have hne' : (steps[x.val / 5]'htx).litPos + 1 ≠ (steps[x.val / 5]'htx).clauseWidth := by
                    intro heq; apply hend; unfold isClauseEnd
                    rw [List.getElem?_eq_getElem htx]; simp [heq]
                  omega
                obtain ⟨ht1, hp1, _⟩ := hwf.2.1 (x.val / 5) htx hltw
                have hidx1 : x.val / 5 + 1 = off + 0 := hxkey.2
                have hp0' : (steps[x.val / 5 + 1]'ht1).litPos = 0 := by simpa [hidx1] using hp0
                omega
        | succ j ih =>
            obtain ⟨_, hltj, huj⟩ := ih (by omega)
            have hltj1 : off + (j + 1) < steps.length := by
              dsimp [steps]; rw [length_lmsSchedule]
              have h1 : (ρ.val + 1) * L ≤ (n + 1) * L := Nat.mul_le_mul_right L ρ.isLt
              dsimp [L] at h1; omega
            obtain ⟨hpj, hwj, _⟩ := hslice j (by omega)
            obtain ⟨hpj1, hwj1, _⟩ := hslice (j + 1) hj
            have hmem : (1, off + (j + 1)) ∈ S.image (lmsCliqueKey steps) := by
              rw [hkeys]; unfold lmsCliqueKeys
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨off + (j + 1), Finset.mem_range.mpr hltj1, rfl⟩))
            obtain ⟨x, hxS, hxkey⟩ := Finset.mem_image.mp hmem
            have hrx : x.val % 5 = 0 ∨ x.val % 5 = 1 ∨ x.val % 5 = 2 ∨
                x.val % 5 = 3 ∨ x.val % 5 = 4 := by omega
            unfold lmsCliqueKey at hxkey
            rcases hrx with r0 | r1 | r2 | r3 | r4
            · simp [r0] at hxkey
            · simp [r1] at hxkey
            · simp only [r2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                or_self, Prod.mk.injEq] at hxkey
              exfalso
              have hxEq : x = ⟨5 * (off + (j + 1)) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
              exact hnone (j + 1) hj hltj1 (hxEq ▸ hxS)
            · simp only [r3, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                or_self] at hxkey
              by_cases hend : isClauseEnd steps (x.val / 5) = true
              · simp [hend] at hxkey
              · have hendf := Bool.eq_false_iff.mpr hend
                simp only [hendf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hxkey
                have hxEq : x = ⟨5 * (off + (j + 1)) + 3, by omega⟩ := Fin.ext (by dsimp; omega)
                have hne_end : ¬(j + 1 + 1 = C.card) := by
                  intro heq; apply hend; unfold isClauseEnd
                  rw [hxkey.2, List.getElem?_eq_getElem hltj1]
                  have hpj1' : (steps[off + (j + 1)]'hltj1).litPos = j + 1 := hpj1
                  have hwj1' : (steps[off + (j + 1)]'hltj1).clauseWidth = C.card := hwj1
                  simp [hpj1', hwj1', heq]
                exact ⟨by omega, hltj1, hxEq ▸ hxS⟩
            · simp only [r4, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                or_self] at hxkey
              by_cases hend : isClauseEnd steps (x.val / 5) = true
              · simp [hend] at hxkey
              · have hendf := Bool.eq_false_iff.mpr hend
                simp only [hendf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hxkey
                exfalso
                have hxEq : x = ⟨5 * (off + j) + 4, by omega⟩ := Fin.ext (by dsimp; omega)
                have hxS' : (⟨5 * (off + j) + 4, by omega⟩ : Fin (5 * steps.length)) ∈ S :=
                  hxEq ▸ hxS
                have hadj : (lmsScheduleGraph steps).adj ⟨5 * (off + j) + 3, by omega⟩
                    ⟨5 * (off + j) + 4, by omega⟩ = true := by
                  dsimp only [lmsScheduleGraph, lmsScheduleAdj]
                  have hne_v : (⟨5 * (off + j) + 3, by omega⟩ : Fin (5 * steps.length)) ≠
                      ⟨5 * (off + j) + 4, by omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp only [hne_v, ↓reduceIte, Bool.or_eq_true]
                  left; left; right
                  have hd1 : (5 * (off + j) + 3) / 5 = off + j := by omega
                  have hr1 : (5 * (off + j) + 3) % 5 = 3 := by omega
                  have hd2 : (5 * (off + j) + 4) / 5 = off + j := by omega
                  have hr2 : (5 * (off + j) + 4) % 5 = 4 := by omega
                  simp only [hd1, hr1, hd2, hr2]; split_ifs <;> simp
                have hf0 := hSind _ huj _ hxS'
                rw [hadj] at hf0; cases hf0
      have hcontra := (hind_u (C.card - 1) (by omega)).1
      omega
    obtain ⟨j, hj, hltj, hcS⟩ := hex_c
    obtain ⟨_, _, hlitC⟩ := hslice j hj
    refine ⟨(steps[off + j]'hltj).stepLit, hlitC, ?_⟩
    have hval_eq := hα_round (off + j) hltj (by dsimp only [L]; omega) (by dsimp only [L]; omega)
    rw [← hval_eq]
    -- `c_{off + j} ∈ S` rules out the conflicting variable slot via `litConflict`!
    cases hv : (steps[off + j]'hltj).stepLit.val with
    | true =>
        by_contra hnt
        have hvf : valS (off + j) = false := by cases h : valS (off + j) <;> simp_all
        have hb := hvalS_false_b (off + j) hltj hvf
        have hadj : (lmsScheduleGraph steps).adj ⟨5 * (off + j) + 2, by omega⟩
            ⟨5 * (off + j) + 1, by omega⟩ = true := by
          dsimp only [lmsScheduleGraph, lmsScheduleAdj]
          have hne_v : (⟨5 * (off + j) + 2, by omega⟩ : Fin (5 * steps.length)) ≠
              ⟨5 * (off + j) + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne_v, ↓reduceIte, Bool.or_eq_true]
          left; left; left; right
          have hd1 : (5 * (off + j) + 2) / 5 = off + j := by omega
          have hr1 : (5 * (off + j) + 2) % 5 = 2 := by omega
          have hd2 : (5 * (off + j) + 1) / 5 = off + j := by omega
          have hr2 : (5 * (off + j) + 1) % 5 = 1 := by omega
          simp [hd1, hr1, hd2, hr2, List.getElem?_eq_getElem hltj, hv]
        have hf0 := hSind _ hcS _ hb
        rw [hadj] at hf0; cases hf0
    | false =>
        by_contra hnt
        have hvt : valS (off + j) = true := by cases h : valS (off + j) <;> simp_all
        dsimp only [valS] at hvt
        simp only [hltj, ↓reduceDIte, decide_eq_true_eq] at hvt
        have hadj : (lmsScheduleGraph steps).adj ⟨5 * (off + j) + 2, by omega⟩
            ⟨5 * (off + j), by omega⟩ = true := by
          dsimp only [lmsScheduleGraph, lmsScheduleAdj]
          have hne_v : (⟨5 * (off + j) + 2, by omega⟩ : Fin (5 * steps.length)) ≠
              ⟨5 * (off + j), by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne_v, ↓reduceIte, Bool.or_eq_true]
          left; left; left; right
          have hd1 : (5 * (off + j) + 2) / 5 = off + j := by omega
          have hr1 : (5 * (off + j) + 2) % 5 = 2 := by omega
          have hd2 : (5 * (off + j)) / 5 = off + j := by omega
          have hr2 : (5 * (off + j)) % 5 = 0 := by omega
          simp [hd1, hr1, hd2, hr2, List.getElem?_eq_getElem hltj, hv]
        have hf0 := hSind _ hcS _ hvt
        rw [hadj] at hf0; cases hf0

/-- Independent Set instance parameterized by pathwidth: a finite simple graph and target size `k`. -/
abbrev PWIndSetInst : Type := Σ N : ℕ, SimpleGraphSpec N × ℕ

/-- **Independent Set parameterized by pathwidth (`pwIndSetProblem`):**
`param = pathWidth (simpleGraphToHypergraph G)`, `size = N + k`, `Yes = HasIndSet G k`. -/
noncomputable def pwIndSetProblem : ParamProblem where
  Inst := PWIndSetInst
  param x := pathWidth (simpleGraphToHypergraph x.2.1)
  size x := x.1 + x.2.2
  Yes x := HasIndSet x.2.1 x.2.2

/-- Trivial `1`-vertex edgeless graph used for empty-CNF and empty-clause base cases. -/
def unitEmptyGraph : SimpleGraphSpec 1 where
  adj _ _ := false
  symm _ _ := rfl
  irrefl _ := rfl

private theorem unitEmptyGraph_pathWidth_zero :
    HasPathWidth (simpleGraphToHypergraph unitEmptyGraph) 0 := by
  refine ⟨intervalPathDecomp unitEmptyGraph 1 (by omega) (fun _ => 0) (fun _ => 0)
    (fun _ => le_refl 0) (fun _ => by omega) (fun _ _ h => by simp [unitEmptyGraph] at h), ?_⟩
  have h1 := intervalPathDecomp_width_le unitEmptyGraph 1 (by omega) (fun _ => 0) (fun _ => 0)
    (fun _ => le_refl 0) (fun _ => by omega) (fun _ _ h => by simp [unitEmptyGraph] at h) 1
    (fun b _ => by
      have hlen : ((List.finRange 1).filter fun _ => decide (0 ≤ b ∧ b ≤ 0)).length ≤
          (List.finRange 1).length := List.length_filter_le _ _
      simpa using hlen)
  omega

/-- Full LMS `k`-SAT → Pathwidth-`n + 3` Independent Set reduction `lmsISReduce`. -/
noncomputable def lmsISReduce {k : ℕ} (x : (kSAT k).Inst) : PWIndSetInst :=
  let φ := x.2.1
  if (∅ : Clause x.1) ∈ φ then
    ⟨1, unitEmptyGraph, 2⟩
  else if φ = ∅ then
    ⟨1, unitEmptyGraph, 1⟩
  else
    let steps := lmsSchedule φ.toList
    ⟨5 * steps.length, lmsScheduleGraph steps, lmsScheduleTarget steps⟩

private theorem lmsISReduce_eq_emptyClause {k : ℕ} (x : (kSAT k).Inst)
    (h : (∅ : Clause x.1) ∈ x.2.1) : lmsISReduce x = ⟨1, unitEmptyGraph, 2⟩ := by
  unfold lmsISReduce; simp [h]

private theorem lmsISReduce_eq_empty {k : ℕ} (x : (kSAT k).Inst)
    (_h1 : (∅ : Clause x.1) ∉ x.2.1) (h2 : x.2.1 = ∅) :
    lmsISReduce x = ⟨1, unitEmptyGraph, 1⟩ := by
  unfold lmsISReduce; simp [_h1, h2]

private theorem lmsISReduce_eq_main {k : ℕ} (x : (kSAT k).Inst)
    (h1 : (∅ : Clause x.1) ∉ x.2.1) (h2 : x.2.1 ≠ ∅) :
    lmsISReduce x =
      ⟨5 * (lmsSchedule x.2.1.toList).length,
        lmsScheduleGraph (lmsSchedule x.2.1.toList),
        lmsScheduleTarget (lmsSchedule x.2.1.toList)⟩ := by
  unfold lmsISReduce; simp [h1, h2]

/-- Correctness of `lmsISReduce`: `Satisfiable φ ↔ HasIndSet (lmsISReduce x)`. -/
theorem lmsISReduce_correct {k : ℕ} (x : (kSAT k).Inst) :
    (kSAT k).Yes x ↔ pwIndSetProblem.Yes (lmsISReduce x) := by
  by_cases hempC : (∅ : Clause x.1) ∈ x.2.1
  · rw [lmsISReduce_eq_emptyClause x hempC]
    dsimp only [kSAT, pwIndSetProblem]
    constructor
    · rintro ⟨α, hα⟩
      obtain ⟨_, hmem, _⟩ := hα ∅ hempC
      exact absurd hmem (Finset.notMem_empty _)
    · rintro ⟨S, hSc, _⟩
      have hle : S.card ≤ 1 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      omega
  · by_cases hempF : x.2.1 = ∅
    · rw [lmsISReduce_eq_empty x hempC hempF]
      dsimp only [kSAT, pwIndSetProblem]
      constructor
      · intro _
        refine ⟨Finset.univ, by simp, fun u _ v _ => rfl⟩
      · intro _
        exact ⟨fun _ => false, fun _ h => absurd (hempF ▸ h) (Finset.notMem_empty _)⟩
    · rw [lmsISReduce_eq_main x hempC hempF]
      dsimp only [kSAT, pwIndSetProblem]
      have hne : ∀ C ∈ x.2.1.toList, C.Nonempty := fun C hC =>
        Finset.nonempty_iff_ne_empty.mpr fun h => hempC (h ▸ Finset.mem_toList.mp hC)
      rw [← lmsSchedule_sat_iff_hasIndSet x.2.1.toList hne]
      constructor
      · rintro ⟨α, hα⟩
        exact ⟨α, fun C hC => hα C (Finset.mem_toList.mp hC)⟩
      · rintro ⟨α, hα⟩
        exact ⟨α, fun C hC => hα C (Finset.mem_toList.mpr hC)⟩

/-- Pathwidth bound of `lmsISReduce`: `pw(lmsISReduce x) ≤ n + 3` for EVERY `k`-CNF `x`! -/
theorem lmsISReduce_param_le {k : ℕ} (x : (kSAT k).Inst) :
    pwIndSetProblem.param (lmsISReduce x) ≤ x.1 + 3 := by
  by_cases hempC : (∅ : Clause x.1) ∈ x.2.1
  · rw [lmsISReduce_eq_emptyClause x hempC]
    dsimp only [pwIndSetProblem]
    exact (pathWidth_le_of_hasPathWidth unitEmptyGraph_pathWidth_zero).trans (Nat.zero_le _)
  · by_cases hempF : x.2.1 = ∅
    · rw [lmsISReduce_eq_empty x hempC hempF]
      dsimp only [pwIndSetProblem]
      exact (pathWidth_le_of_hasPathWidth unitEmptyGraph_pathWidth_zero).trans (Nat.zero_le _)
    · rw [lmsISReduce_eq_main x hempC hempF]
      dsimp only [pwIndSetProblem]
      have hne_list : x.2.1.toList ≠ [] := fun h => hempF (Finset.toList_eq_nil.mp h)
      have hsteps_pos : 0 < (lmsSchedule x.2.1.toList).length := by
        rw [length_lmsSchedule]
        cases hL : x.2.1.toList with
        | nil => exact absurd hL hne_list
        | cons C cs' =>
            have hC : C ∈ x.2.1 := Finset.mem_toList.mp (hL ▸ List.mem_cons_self)
            have hCne : C ≠ ∅ := fun h => hempC (h ▸ hC)
            have hCpos : 0 < C.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hCne)
            rw [List.map_cons, List.sum_cons]
            exact Nat.mul_pos (Nat.succ_pos _) (by omega)
      exact pathWidth_le_of_hasPathWidth (lmsScheduleGraph_hasPathWidth _ hsteps_pos)

/-- Polynomial (quadratic) size bound of `lmsISReduce` for `k`-CNF formulas. -/
theorem lmsISReduce_size_le {k : ℕ} (x : (kSAT k).Inst) :
    pwIndSetProblem.size (lmsISReduce x) + 1 ≤ (8 * k + 8) * ((kSAT k).size x + 1) ^ 2 := by
  set s := x.2.1.card + x.1 + 1
  have hs1 : 1 ≤ s := by omega
  have h1le : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs1
  by_cases hempC : (∅ : Clause x.1) ∈ x.2.1
  · rw [lmsISReduce_eq_emptyClause x hempC]
    dsimp only [pwIndSetProblem, kSAT]; nlinarith
  · by_cases hempF : x.2.1 = ∅
    · rw [lmsISReduce_eq_empty x hempC hempF]
      dsimp only [pwIndSetProblem, kSAT]; nlinarith
    · rw [lmsISReduce_eq_main x hempC hempF]
      dsimp only [pwIndSetProblem, kSAT]
      set L := (x.2.1.toList.map Finset.card).sum
      have hL_le : L ≤ x.2.1.card * k := by
        have hsum := List.sum_le_length_nsmul (x.2.1.toList.map Finset.card) k (fun c hc => by
          obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
          exact x.2.2 C (Finset.mem_toList.mp hC))
        simp only [List.length_map, Finset.length_toList, smul_eq_mul] at hsum
        exact hsum
      have hlen : (lmsSchedule x.2.1.toList).length = (x.1 + 1) * L := length_lmsSchedule _
      have hends : numClauseEnds (lmsSchedule x.2.1.toList) ≤ (lmsSchedule x.2.1.toList).length := by
        unfold numClauseEnds
        exact (List.countP_le_length).trans (by simp)
      have htarget : lmsScheduleTarget (lmsSchedule x.2.1.toList) ≤
          3 * (lmsSchedule x.2.1.toList).length := by
        unfold lmsScheduleTarget; omega
      have hprod : (x.1 + 1) * L ≤ k * s ^ 2 := by
        have h1 : (x.1 + 1) * L ≤ (x.1 + 1) * (x.2.1.card * k) := Nat.mul_le_mul_left _ hL_le
        have h2 : (x.1 + 1) * x.2.1.card ≤ s ^ 2 := by dsimp only [s]; nlinarith
        nlinarith
      nlinarith

/-- **LMS '11/'18 `(2 - ε)^{pw}` Independent Set Lower Bound under `SETH`:**
Assuming `SETH M` and polynomial-time implementability of `lmsISReduce` in `M`, no algorithm in
`M` decides `pwIndSetProblem` in time `O^*((num / den)^{pw})` for any rational `num / den < 2`. -/
theorem not_inBaseTime_pwIndSet_of_seth {M : TimeModel} (hseth : SETH M)
    (himpl : ∀ k : ℕ, ∃ U Ku cu,
      (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
      M.Computes (fun x => [lmsISReduce x]) U)
    {num den : ℕ} (hden : 1 ≤ den) (hlt : num < 2 * den) :
    ¬ InBaseTime M pwIndSetProblem num den := by
  refine not_inBaseTime_of_block_pw_reduction (q := 2) (le_refl 2) hseth ?_ hden hlt
  intro k b g hb hg h2b
  have hbg : b ≤ g := by
    by_contra hgt
    have : 2 ^ g < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  refine ⟨3 * b, 8 * k + 8, 2, lmsISReduce, lmsISReduce_correct, fun x => ?_,
    lmsISReduce_size_le, himpl k⟩
  have hpw := lmsISReduce_param_le x
  have hmul : b * pwIndSetProblem.param (lmsISReduce x) ≤ b * (x.1 + 3) :=
    Nat.mul_le_mul_left b hpw
  have hbgx : b * x.1 ≤ g * x.1 := Nat.mul_le_mul_right x.1 hbg
  linarith

end PNP.LMSPathwidthSETHReductionCore
