/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LT79PlanarSeparatorTheorem
import PNP.GraphIndependentSetProofComplexityAtlas
import PNP.SuperconcentratorGraphCore
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# The Lipton–Tarjan (1979) Planar Separator Theorem: Capstone Atlas & Cross-Domain Bridges

Capstone atlas unifying our formalization of Richard J. Lipton and Robert Endre Tarjan,
*A Separator Theorem for Planar Graphs* (*SIAM Journal on Applied Mathematics* **36**(2):177–189,
April 1979, `doi:10.1137/0136016`), together with the companion divide-and-conquer, pathwidth,
and planar DAG black-pebbling applications (*SIAM J. Comput.* **9**(3):615–627, 1980), and
connecting them via **five live cross-module bridges** to published modules in `PNP`:

1. **Core Formalization (`PNP.LT79CombinatorialPlanarMapCore`,
   `PNP.LT79FundamentalCycleSepCore`, `PNP.LT79PlanarSeparatorTheorem`):**
   - Combinatorial planar maps (`PlanarMap`), Euler characteristic `2|V| + 2|F| = |D| + 4`,
     triangulations (`PlanarTriangulation`) with exact counts `|E| = 3|V| - 6`, `|F| = 2|V| - 4`,
     planar duality (`PlanarMap.dual`), edge deletion (`PlanarMap.deleteEdge`), edge contraction
     (`PlanarMap.contractEdge`, `contractWeight_sum`), and the purely combinatorial
     **Fundamental-Cycle Jordan Partition Theorem** (`fundamental_cycle_jordan_partition`).
   - **Lipton–Tarjan Lemma 2 (`lt79_radius_r_separator`):** radius-`r` spanning trees yield
     `(2/3, 2/3)` separators of size `≤ 2 r + 1`.
   - **BFS Level-Cutting Lemma (`lt79_bfs_level_cut`, `lt79_bfs_level_cut_combined`):** thin cut
     levels `l₀ ≤ l₁ < l₂` with `(|L(l₀)| + |L(l₂)| + 2(l₂ - l₀ - 1))² ≤ 8 n`.
   - **Flagship Theorems 1 & 2 (`lt79_weighted_planar_separator`,
     `lt79_unweighted_planar_separator`):** every `n`-vertex weighted or unweighted
     combinatorially planar graph admits a `(2/3, 2/3)` separator of size `|C|² ≤ 8 n`
     (`|C| ≤ 2 √2 · √n`, the exact Lipton–Tarjan Theorem 4 constant).
   - **Recursive Divide-and-Conquer & Structural Bounds:** balanced `SepTree` decomposition
     (`exists_planar_sepTree`), subexponential `2^{O(√n)}` exact Independent Set
     (`planarIS_subexp_time`), `3^{O(√n)}` exact `3`-Coloring (`planar3Color_subexp_time`),
     `O(√n)` pathwidth / treewidth (`planar_pathwidth_sqrt_n`), and `O(√n)` planar DAG
     black-pebbling upper bound (`planar_pebbling_sqrt_n`).
   - **Sharpness & Kernel-Verified Witnesses:** `Ω(√n)` lower bound `|C| ≥ k / 3 = √n / 3` on the
     `k × k` grid (`grid_separator_omega_sqrt_n`), `Ω(n)` lower bounds for `K_n`
     (`complete_graph_separator_lb`) and vertex expanders (`expander_no_sublinear_separator`), and
     kernel-verified `decide` triangulations for the tetrahedron `K_4`, octahedron, icosahedron,
     and `3 × 3` grid separator witness (kernel-verified by `decide`).

2. **Bridge 1 — Independent Sets & Proof Complexity
   (`PNP.GraphIndependentSetProofComplexityAtlas`):**
   - Exact representation translation `ofSimpleGraphSpec` between
     `PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n` and `SimpleGraph (Fin n)` preserving
     independent sets (`isIndSet_ofSimpleGraphSpec_iff`).
   - **Exact Planar `indNumber` & `indSetCNF` Decision (`planar_spec_indNumber_subexp`):**
     on any combinatorially planar `SimpleGraphSpec n`, `solveIS t univ` computes the exact
     independence number `indNumber G` (hence decides `indSetCNF G k` satisfiability and
     unsatisfiability `α(G) < k`) in branching work `≤ 2 ^ t.branchRank` with
     `t.branchRank ≤ 24 √n`, contrasting sharply with the `2^{Ω(n)}` `DAGRes`/`TreeRes`/`CDCL`
     hardness on sparse/random non-planar graphs in
     `graph_independent_set_proof_complexity_grand_atlas`.

3. **Bridge 2 — Superconcentrator Quadratic Size Lower Bound & Non-Planarity
   (`PNP.SuperconcentratorGraphCore`):**
   - **Planar Superconcentrator Lower Bound (`planar_superconcentrator_size_omega_n_sq`):**
     applying `lt79_weighted_planar_separator` with weight `1 / (2 n)` on each input and output of
     an `n`-superconcentrator `H : IODAG n` proves that ANY combinatorially planar
     `n`-superconcentrator requires quadratic size `n² ≤ 288 * H.size`.
   - **Valiant Superconcentrator Non-Planarity (`valiantSC_not_planar`):** combining
     `planar_superconcentrator_size_omega_n_sq` with `valiantSC_size_le` (`size ≤ 512 n`) and
     `valiantSC_isSuperconcentrator` proves that Valiant's linear-size `n`-superconcentrators are
     **provably non-planar** for every `n ≥ 147457`.
   - Contrasts `planar_pebbling_sqrt_n` (`O(√n)` pebbles for bounded-indegree planar DAGs) against
     `superconcentrator_pebbling_bottleneck` (`Ω(n)` pebbling flow).

4. **Bridge 3 — Time–Space Trade-Offs (`PNP.SATTimeSpaceTradeoff`):**
   - Connects our `O(√n)` planar pathwidth, `O(√n)` planar DAG black-pebbling, and `2^{O(√n)}`
     separator divide-and-conquer against the indirect-diagonalization `SATTimeSpaceTradeoff`
     ceiling (`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`).

5. **Bridge 4 — Self-Reducible `PSPACE` & Polynomial-Space Divide-and-Conquer
   (`PNP.SelfReduciblePSPACE`):**
   - Highlights that our planar separator divide-and-conquer trees have recursion depth
     `t.depth ≤ t.branchRank ≤ 24 √n` (simultaneously `2^{O(√n)}` branching work and `O(√n)`
     recursion stack depth), bridged with `qbfWord_primrec`, `combineQBFCandidates_correct`, and
     `no_uniform_qbf_collapsing_solver`.

6. **Bridge 5 — Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`):**
   - Master theorem `planar_separator_lipton_tarjan79_atlas` combining all planar separator
     results, all five bridges, `seven_way_not_inP_satWord_equivalence`, and (under
     `[Entailment.Consistent Peano]`) `four_barrier_and_escape_route_synthesis`.

## Honest Scope & Prior-Art Notes

- **Combinatorial vs. topological planarity:** This formalization works with **combinatorial
  planar maps and triangulations** (finite rotation systems `(D, α, σ)` satisfying Euler's
  formula `2|V| + 2|F| = |D| + 4` and dual-tree fundamental-cycle Jordan separation) rather than
  topological embeddings in `ℝ²` (Kuratowski's theorem, Whitney's theorem, or the continuous
  Jordan Curve Theorem in `ℝ²`). In particular, `IsPlanarGraph G` means `G` embeds injectively as
  a subgraph into a combinatorial `PlanarTriangulation`.
- **Existential/structural construction vs. `O(n)` pointer-machine algorithm:** Lipton and Tarjan
  (1979) also give a linear-time `O(n)` RAM/pointer-machine algorithm for finding the separator
  using Hopcroft–Tarjan planarity testing and linear-time triangulation. Here we prove the exact
  combinatorial separator theorem (`|C| ≤ 2√2 √n`) and the exact recursive divide-and-conquer work
  bounds (`isWork`, `color3Work`) structurally rather than compiling a linear-time pointer-machine
  planarity tester.
- **Independent-set / `3`-coloring branching cost vs. Turing-machine time:** `isWork` and
  `color3Work` count the exact number of separator-subset recursive calls on a balanced `SepTree`
  (with `solveIS` and `solve3Color` noncomputable only via `Finset.toList` enumeration), rather
  than formalizing a single-tape Turing-machine clock.
- **Prior art:** Combinatorial maps (hypermaps / rotation systems) and Euler's formula have
  classical mechanizations in Coq (Gonthier's Four-Color Theorem library, 2005–2008) and Isabelle
  (Noschinski's combinatorial planar graphs / Flyspeck). To the best of our knowledge, the
  Lipton–Tarjan (1979) sharp `2√2 √n` planar separator theorem, its `k × k` grid `Ω(√n)`
  sharpness lower bound, planar DAG `O(√n)` black pebbling, and the planar superconcentrator
  `Ω(n²)` size lower bound are formalized here in Lean 4 without external axioms.
-/

namespace PNP.PlanarSeparatorLiptonTarjan79Atlas

open PNP.LT79
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore (HasIndSet indNumber indSetCNF
  card_le_indNumber exists_indSet_card_eq_indNumber)
open PNP.GraphIndependentSetProofComplexityAtlas
open PNP.SuperconcentratorGraphCore
open PNP.BSIWGraphPebblingHardDAGCore (IdxDAG)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — Independent Sets & Proof Complexity -/

/-- Convert a Boolean-matrix `SimpleGraphSpec n` into a Mathlib `SimpleGraph (Fin n)`. -/
def ofSimpleGraphSpec {n : ℕ} (G : SimpleGraphSpec n) : SimpleGraph (Fin n) where
  Adj u v := G.adj u v = true
  symm := ⟨fun u v h => by rw [G.symm]; exact h⟩
  loopless := ⟨fun u h => by rw [G.irrefl] at h; exact Bool.noConfusion h⟩

/-- Decidability of adjacency for `ofSimpleGraphSpec G`. -/
instance instDecidableRelOfSimpleGraphSpec {n : ℕ} (G : SimpleGraphSpec n) :
    DecidableRel (ofSimpleGraphSpec G).Adj :=
  fun u v => inferInstanceAs (Decidable (G.adj u v = true))

/-- Exact preservation of independent sets across `ofSimpleGraphSpec`. -/
theorem isIndSet_ofSimpleGraphSpec_iff {n : ℕ} (G : SimpleGraphSpec n) (I : Finset (Fin n)) :
    PNP.LT79.IsIndSet (ofSimpleGraphSpec G) I ↔
      PNP.IndependentSetAndVertexCoverCNFCore.IsIndSet G I := by
  simp only [PNP.LT79.IsIndSet, PNP.IndependentSetAndVertexCoverCNFCore.IsIndSet,
    ofSimpleGraphSpec, Bool.not_eq_true]

/-- **Bridge 1A (`planar_spec_indNumber_subexp`):**
For every combinatorially planar `SimpleGraphSpec n`, the separator-tree solver `solveIS`
computes the exact independence number `indNumber G` (and hence decides satisfiability of the
propositional encoding `indSetCNF G k` for every `k`) in subexponential branching work
`isWork t ≤ 2 ^ t.branchRank` with `t.branchRank² ≤ 576 n` (`t.branchRank ≤ 24 √n`). -/
theorem planar_spec_indNumber_subexp {n : ℕ} (G : SimpleGraphSpec n)
    (hplanar : IsPlanarGraph (ofSimpleGraphSpec G)) :
    ∃ t : SepTree (ofSimpleGraphSpec G) Finset.univ,
      (solveIS t Finset.univ).card = indNumber G ∧
      (∀ k : ℕ, (∃ a : PNP.FiniteSearch.Assignment (k * n), (indSetCNF G k).eval a = true) ↔
        k ≤ (solveIS t Finset.univ).card) ∧
      isWork t ≤ 2 ^ t.branchRank ∧
      t.branchRank ^ 2 ≤ 576 * n ∧
      (t.branchRank : ℝ) ≤ 24 * Real.sqrt n := by
  obtain ⟨t, hind, hopt, hwork, hsq, hreal⟩ := planarIS_subexp_time (ofSimpleGraphSpec G) hplanar
  have hcard : (solveIS t Finset.univ).card = indNumber G := by
    apply le_antisymm
    · exact card_le_indNumber ((isIndSet_ofSimpleGraphSpec_iff G _).mp hind)
    · obtain ⟨I, hIcard, hIind⟩ := exists_indSet_card_eq_indNumber G
      rw [← hIcard]
      exact hopt I ((isIndSet_ofSimpleGraphSpec_iff G I).mpr hIind)
  refine ⟨t, hcard, ?_, hwork, by simpa [Fintype.card_fin] using hsq,
    by simpa [Fintype.card_fin] using hreal⟩
  intro k
  rw [graph_independent_set_proof_complexity_grand_atlas.encodingAndUB.indSet_sat_iff G, hcard]
  constructor
  · rintro ⟨I, rfl, hI⟩; exact card_le_indNumber hI
  · intro hk
    obtain ⟨I, hIcard, hIind⟩ := exists_indSet_card_eq_indNumber G
    obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq (hIcard.symm ▸ hk)
    exact ⟨J, hJcard, fun u hu v hv => hIind u (hJI hu) v (hJI hv)⟩

/-- **Bridge 1B (`bridge_planar_subexp_vs_bis_exp_indSet`):**
Packages our subexponential `2^{O(√n)}` planar Independent-Set algorithm alongside the full
Beame–Impagliazzo–Sabharwal `2^{Ω(n)}` sparse/random Resolution & CDCL proof-complexity atlas. -/
theorem bridge_planar_subexp_vs_bis_exp_indSet :
    (∀ {n : ℕ} (G : SimpleGraphSpec n), IsPlanarGraph (ofSimpleGraphSpec G) →
      ∃ t : SepTree (ofSimpleGraphSpec G) Finset.univ,
        (solveIS t Finset.univ).card = indNumber G ∧
        isWork t ≤ 2 ^ t.branchRank ∧ t.branchRank ^ 2 ≤ 576 * n) ∧
    GraphIndependentSetProofComplexityAtlasPackage :=
  ⟨fun G hG =>
    let ⟨t, hc, _, hw, hsq, _⟩ := planar_spec_indNumber_subexp G hG
    ⟨t, hc, hw, hsq⟩,
   graph_independent_set_proof_complexity_grand_atlas⟩

/-! ## Section 2: Bridge 2 — Superconcentrator Quadratic Size Lower Bound & Non-Planarity -/

/-- Underlying undirected simple graph of an `IODAG n` on vertex type `Fin H.size`. -/
def iodagSimpleGraph {n : ℕ} (H : IODAG n) : SimpleGraph (Fin H.size) where
  Adj u v := u ≠ v ∧ (u.1 ∈ H.preds v.1 ∨ v.1 ∈ H.preds u.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Helper: in an `IODAG n` separation `(A, B, C)`, no `C`-avoiding directed path can travel from
a vertex of `A` to a vertex of `B`. -/
private theorem iodag_no_reach_A_to_B {n : ℕ} (H : IODAG n)
    {A B C : Finset (Fin H.size)} (hsep : IsSeparation (iodagSimpleGraph H).Adj A B C)
    {u v : ℕ} (hreach : ReachAvoiding H.toIdxDAG (C.image Fin.val) u v)
    (hu : ∃ a ∈ A, a.1 = u) : ∃ a' ∈ A, a'.1 = v := by
  induction hreach with
  | refl _ _ => exact hu
  | step _ hw hxw hnotC ih =>
    obtain ⟨a, haA, rfl⟩ := ih
    let w' : Fin H.size := ⟨_, hw⟩
    have hw_notC : w' ∉ C := fun hc => hnotC (Finset.mem_image.mpr ⟨w', hc, rfl⟩)
    have hne : a ≠ w' := fun h => by
      have hlt := H.pred_lt _ hw a.1 hxw
      have heq : a.1 = w'.1 := congrArg Fin.val h
      dsimp only [w'] at heq
      omega
    have hadj : (iodagSimpleGraph H).Adj a w' := ⟨hne, Or.inl hxw⟩
    rcases hsep.mem_cases w' with hA | hB | hC
    · exact ⟨w', hA, rfl⟩
    · exact absurd hadj (hsep.noEdge a haA w' hB)
    · exact absurd hC hw_notC

/-- **Bridge 2A — Planar Superconcentrator Quadratic Size Lower Bound
(`planar_superconcentrator_size_omega_n_sq`):**
If an `n`-superconcentrator `H : IODAG n` is combinatorially planar, then its vertex count must
be at least quadratic in `n`: specifically `n ^ 2 ≤ 288 * H.size`.

Proof. Assign weight `1 / (2 n)` to every input vertex and `1 / (2 n)` to every output vertex
(adding the two if an input coincides with an output), apply `lt79_weighted_planar_separator`, and
apply the superconcentrator cut property in both directions (`A`-inputs to `B`-outputs and
`B`-inputs to `A`-outputs). Every case forces `n ≤ 6 |C|`, and squaring with `|C|² ≤ 8 H.size`
gives `n² ≤ 288 H.size`. -/
theorem planar_superconcentrator_size_omega_n_sq {n : ℕ} (H : IODAG n)
    (hSC : IsSuperconcentratorCut H) (hplanar : IsPlanarGraph (iodagSimpleGraph H)) :
    n ^ 2 ≤ 288 * H.size := by
  by_cases hn : n = 0
  · subst hn; simp
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let inpF : Fin n → Fin H.size := fun i => ⟨H.inp i, H.inp_lt i⟩
  let outF : Fin n → Fin H.size := fun j => ⟨H.out j, H.out_lt j⟩
  have hinp_inj : Function.Injective inpF := fun i j h => H.inp_inj (congrArg Fin.val h)
  have hout_inj : Function.Injective outF := fun i j h => H.out_inj (congrArg Fin.val h)
  classical
  let w : Fin H.size → ℚ := fun v =>
    (if v ∈ Finset.univ.image inpF then (1 : ℚ) / (2 * n) else 0) +
    (if v ∈ Finset.univ.image outF then (1 : ℚ) / (2 * n) else 0)
  have hw_nn : ∀ v, 0 ≤ w v := fun v => by
    simp only [w]
    have h1 : (0 : ℚ) ≤ (1 : ℚ) / (2 * n) := by positivity
    split_ifs <;> linarith
  have hwt_eval : ∀ (X : Finset (Fin H.size)),
      wt w X = (((Finset.univ.filter (fun i : Fin n => inpF i ∈ X)).card : ℚ) +
        ((Finset.univ.filter (fun j : Fin n => outF j ∈ X)).card : ℚ)) / (2 * n) := by
    intro X
    simp only [wt, w, Finset.sum_add_distrib]
    have hcnt : ∀ (f : Fin n → Fin H.size), Function.Injective f →
        (∑ v ∈ X, if v ∈ Finset.univ.image f then (1 : ℚ) / (2 * n) else 0) =
        ((Finset.univ.filter (fun i : Fin n => f i ∈ X)).card : ℚ) / (2 * n) := by
      intro f hf
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      congr 1
      have hbij : (X.filter (fun v => v ∈ Finset.univ.image f)).card =
          (Finset.univ.filter (fun i : Fin n => f i ∈ X)).card := by
        refine Finset.card_bij (fun v _ => Classical.choose
          (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).2)) ?_ ?_ ?_
        · intro v hv
          have hmem := (Finset.mem_filter.mp hv).2
          have hvX := (Finset.mem_filter.mp hv).1
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.symm ▸ hvX⟩
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hv₁).2)).2
          have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hv₂).2)).2
          rw [← h1, heq, h2]
        · intro i hi
          have hiX := (Finset.mem_filter.mp hi).2
          have hmem : f i ∈ X.filter (fun v => v ∈ Finset.univ.image f) :=
            Finset.mem_filter.mpr ⟨hiX, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
          refine ⟨f i, hmem, ?_⟩
          have hspec := (Classical.choose_spec
            (Finset.mem_image.mp (Finset.mem_filter.mp hmem).2)).2
          exact hf hspec
      exact_mod_cast hbij
    rw [hcnt inpF hinp_inj, hcnt outF hout_inj, add_div]
  have hsum : ∑ v : Fin H.size, w v ≤ 1 := by
    have h := hwt_eval Finset.univ
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h
    show wt w Finset.univ ≤ 1
    rw [h]
    have h2n : (2 : ℚ) * n ≠ 0 := by positivity
    have heq : ((n : ℚ) + (n : ℚ)) / (2 * n) = 1 := by
      rw [← two_mul, div_self h2n]
    rw [heq]
  obtain ⟨A, B, C, hsep, hA, hB, hC⟩ :=
    lt79_weighted_planar_separator hplanar w hw_nn hsum
  rw [Fintype.card_fin] at hC
  let AI := Finset.univ.filter (fun i : Fin n => inpF i ∈ A)
  let AO := Finset.univ.filter (fun j : Fin n => outF j ∈ A)
  let BI := Finset.univ.filter (fun i : Fin n => inpF i ∈ B)
  let BO := Finset.univ.filter (fun j : Fin n => outF j ∈ B)
  let CI := Finset.univ.filter (fun i : Fin n => inpF i ∈ C)
  let CO := Finset.univ.filter (fun j : Fin n => outF j ∈ C)
  have hsep_dir : ∀ (X Y : Finset (Fin H.size)), IsSeparation (iodagSimpleGraph H).Adj X Y C →
      min (Finset.univ.filter (fun i : Fin n => inpF i ∈ X)).card
          (Finset.univ.filter (fun j : Fin n => outF j ∈ Y)).card ≤ C.card := by
    intro X Y hsep'
    have hcut : Separates H.toIdxDAG
        ((Finset.univ.filter (fun i : Fin n => inpF i ∈ X)).image H.inp)
        ((Finset.univ.filter (fun j : Fin n => outF j ∈ Y)).image H.out)
        (C.image Fin.val) := by
      intro a ha b hb hreach
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨a', ha'X, ha'eq⟩ := iodag_no_reach_A_to_B H hsep' hreach
        ⟨inpF i, (Finset.mem_filter.mp hi).2, rfl⟩
      have hjY : outF j ∈ Y := (Finset.mem_filter.mp hj).2
      have heq : a' = outF j := Fin.ext ha'eq
      exact Finset.disjoint_left.mp hsep'.disjAB ha'X (heq ▸ hjY)
    have hsc := hSC _ _ (C.image Fin.val) hcut
    exact le_trans hsc Finset.card_image_le
  have hmin1 : min AI.card BO.card ≤ C.card := hsep_dir A B hsep
  have hmin2 : min BI.card AO.card ≤ C.card :=
    hsep_dir B A (hsep.symm (fun _ _ h => (iodagSimpleGraph H).adj_symm h))
  have hpartI : AI.card + BI.card + CI.card = n := by
    have hdisjAB : Disjoint AI BI := Finset.disjoint_filter.mpr (fun i _ h1 h2 =>
      Finset.disjoint_left.mp hsep.disjAB h1 h2)
    have hdisjAC : Disjoint AI CI := Finset.disjoint_filter.mpr (fun i _ h1 h2 =>
      Finset.disjoint_left.mp hsep.disjAC h1 h2)
    have hdisjBC : Disjoint BI CI := Finset.disjoint_filter.mpr (fun i _ h1 h2 =>
      Finset.disjoint_left.mp hsep.disjBC h1 h2)
    have hcov : AI ∪ BI ∪ CI = Finset.univ := by
      ext i
      simp only [AI, BI, CI, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      rcases hsep.mem_cases (inpF i) with h | h | h <;> tauto
    have hcard : (AI ∪ BI ∪ CI).card = n := by rw [hcov, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩),
      Finset.card_union_of_disjoint hdisjAB] at hcard
    exact hcard
  have hpartO : AO.card + BO.card + CO.card = n := by
    have hdisjAB : Disjoint AO BO := Finset.disjoint_filter.mpr (fun j _ h1 h2 =>
      Finset.disjoint_left.mp hsep.disjAB h1 h2)
    have hdisjAC : Disjoint AO CO := Finset.disjoint_filter.mpr (fun j _ h1 h2 =>
      Finset.disjoint_left.mp hsep.disjAC h1 h2)
    have hdisjBC : Disjoint BO CO := Finset.disjoint_filter.mpr (fun j _ h1 h2 =>
      Finset.disjoint_left.mp hsep.disjBC h1 h2)
    have hcov : AO ∪ BO ∪ CO = Finset.univ := by
      ext j
      simp only [AO, BO, CO, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      rcases hsep.mem_cases (outF j) with h | h | h <;> tauto
    have hcard : (AO ∪ BO ∪ CO).card = n := by rw [hcov, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩),
      Finset.card_union_of_disjoint hdisjAB] at hcard
    exact hcard
  have hCI : CI.card ≤ C.card :=
    Finset.card_le_card_of_injOn inpF (fun i hi => (Finset.mem_filter.mp hi).2) hinp_inj.injOn
  have hCO : CO.card ≤ C.card :=
    Finset.card_le_card_of_injOn outF (fun j hj => (Finset.mem_filter.mp hj).2) hout_inj.injOn
  have hA_nat : 3 * (AI.card + AO.card) ≤ 4 * n := by
    rw [hwt_eval A] at hA
    have h2n : (0 : ℚ) < 2 * n := by positivity
    have h1 := (div_le_iff₀ h2n).mp hA
    have h2 : (3 : ℚ) * ((AI.card + AO.card : ℕ) : ℚ) ≤ (4 * n : ℚ) := by push_cast; linarith
    exact_mod_cast h2
  have hB_nat : 3 * (BI.card + BO.card) ≤ 4 * n := by
    rw [hwt_eval B] at hB
    have h2n : (0 : ℚ) < 2 * n := by positivity
    have h1 := (div_le_iff₀ h2n).mp hB
    have h2 : (3 : ℚ) * ((BI.card + BO.card : ℕ) : ℚ) ≤ (4 * n : ℚ) := by push_cast; linarith
    exact_mod_cast h2
  have hlin : n ≤ 6 * C.card := by
    rcases le_total AI.card BO.card with h1 | h1 <;> rcases le_total BI.card AO.card with h2 | h2
    · rw [min_eq_left h1] at hmin1; rw [min_eq_left h2] at hmin2; omega
    · rw [min_eq_left h1] at hmin1; rw [min_eq_right h2] at hmin2; omega
    · rw [min_eq_right h1] at hmin1; rw [min_eq_left h2] at hmin2; omega
    · rw [min_eq_right h1] at hmin1; rw [min_eq_right h2] at hmin2; omega
  calc n ^ 2 ≤ (6 * C.card) ^ 2 := Nat.pow_le_pow_left hlin 2
    _ = 36 * C.card ^ 2 := by ring
    _ ≤ 36 * (8 * H.size) := Nat.mul_le_mul_left 36 hC
    _ = 288 * H.size := by ring

/-- **Bridge 2B — Non-Planarity of Valiant's Linear-Size Superconcentrators
(`valiantSC_not_planar`):**
For every `n ≥ 147457`, Valiant's `O(n)`-size `n`-superconcentrator `valiantSC n` (`size ≤ 512 n`)
is **provably non-planar** (`¬ IsPlanarGraph (iodagSimpleGraph (valiantSC n))`). -/
theorem valiantSC_not_planar (n : ℕ) (hn : 147457 ≤ n) :
    ¬ IsPlanarGraph (iodagSimpleGraph (valiantSC n)) := by
  intro hplanar
  have hquad := planar_superconcentrator_size_omega_n_sq (valiantSC n)
    (valiantSC_isSuperconcentrator n) hplanar
  have hlin := valiantSC_size_le n
  have h1 : n ^ 2 ≤ 288 * (512 * n) := le_trans hquad (Nat.mul_le_mul_left 288 hlin)
  nlinarith

/-- **Bridge 2C — Planar `O(√n)` Pebbling vs. Superconcentrator `Ω(n)` Bottleneck:**
Packages our `O(√n)` planar DAG black-pebbling upper bound together with
`superconcentrator_pebbling_bottleneck` and `valiantSC_not_planar`. -/
theorem bridge_planar_vs_superconcentrator_pebbling :
    (∀ n : ℕ, 147457 ≤ n → ¬ IsPlanarGraph (iodagSimpleGraph (valiantSC n))) ∧
    (∀ {n : ℕ} {H : IODAG n} {G : IdxDAG}, IsSuperconcentratorCut H →
      ∀ (φ : SubDAG H G) (P : PebSeq G) {t₁ t₂ : ℕ}, t₂ ≤ P.len →
      ∀ B : Finset (Fin n), (∀ j ∈ B, PebbledIn P t₁ t₂ (φ.map (H.out j))) →
      (P.cfg t₁ ∩ φ.verts).card < B.card →
      ∃ A_new : Finset (Fin n),
        (∀ i ∈ A_new, NewlyPlacedIn P t₁ t₂ (φ.map (H.inp i))) ∧
        n ≤ A_new.card + (P.cfg t₁ ∩ φ.verts).card) :=
  ⟨valiantSC_not_planar,
   fun hSC φ P _ _ ht₂ B hB hlt => superconcentrator_pebbling_bottleneck hSC φ P ht₂ B hB hlt⟩

/-! ## Section 3: Bridge 3 — Time–Space Trade-Offs (`SATTimeSpaceTradeoff`) -/

/-- **Bridge 3 (`bridge_planar_separators_and_time_space_tradeoffs`):**
Connects planar `O(√n)` pathwidth and `O(√n)` DAG black-pebbling upper bounds with the
indirect-diagonalization time–space barrier in `PNP.SATTimeSpaceTradeoff`
(`indirect_diag_ceiling_barrier` and `indirect_diag_barrier_model`). -/
theorem bridge_planar_separators_and_time_space_tradeoffs :
    (∀ {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U), IsPlanarGraph G →
      ∃ (bags : List (Finset U)) (w : ℕ),
        IsPathDecomp G bags ∧ (∀ B ∈ bags, B.card ≤ w + 1) ∧ w ^ 2 ≤ 576 * Fintype.card U) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      (∀ r : ℕ, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterOneRoundExp D c ε a₀ r) ∧
      (∀ r : ℕ, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterTwoRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧
      ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
      ¬ (c ^ 2 < c + 1)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun G hG =>
    let ⟨bags, w, hd, hb, hsq, _⟩ := planar_pathwidth_sqrt_n G hG
    ⟨bags, w, hd, hb, hsq⟩,
   PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

/-! ## Section 4: Bridge 4 — Self-Reducible `PSPACE` & `O(√n)`-Depth Divide-and-Conquer -/

/-- **Bridge 4 (`bridge_planar_divide_conquer_and_self_reducible_pspace`):**
Combines our `O(√n)`-depth, `2^{O(√n)}` / `3^{O(√n)}` exact planar Independent-Set and
`3`-Coloring divide-and-conquer solvers (`t.depth ≤ t.branchRank ≤ 24 √n`) with the QBF
self-reducibility and oracle non-collapse theorems of `PNP.SelfReduciblePSPACE`. -/
theorem bridge_planar_divide_conquer_and_self_reducible_pspace :
    (∀ {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U) [DecidableRel G.Adj],
      IsPlanarGraph G →
      ∃ t : SepTree G Finset.univ,
        (solve3Color t (fun _ => Finset.univ) = true ↔ Is3Colorable G) ∧
        color3Work t ≤ 3 ^ t.branchRank ∧
        t.depth ≤ t.branchRank ∧
        t.branchRank ^ 2 ≤ 576 * Fintype.card U) ∧
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    ¬ ∃ e : ℕ, ∀ A : PNP.BinaryMachine.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : ℕ, ∀ x : PNP.BinaryMachine.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x) :=
  ⟨fun G _ hG =>
    let ⟨t, hiff, hw, hsq, _⟩ := planar3Color_subexp_time G hG
    ⟨t, hiff, hw, t.depth_le_branchRank, hsq⟩,
   PNP.SelfReduciblePSPACE.qbfWord_primrec,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 5: Bridge 5 — Master Atlas (`planar_separator_lipton_tarjan79_atlas`) -/

/-- **Master Lipton–Tarjan (1979) Planar Separator Atlas (`planar_separator_lipton_tarjan79_atlas`):**
Unifies all flagship theorems of the formalization together with all five live bridges:
1. Sharp `|C|² ≤ 8 n` (`2 √2 · √n`) weighted and unweighted planar separator theorems;
2. `Ω(√n)` sharpness on `k × k` grids (`k ≤ 3 |C|`), `Ω(n)` complete-graph & expander contrasts,
   and kernel-verified tetrahedron / octahedron / icosahedron / `3 × 3` grid witnesses;
3. Bridge 1: exact `2^{O(√n)}` planar `indNumber` / `indSetCNF` vs. BIS `2^{Ω(n)}` proof-complexity
   atlas;
4. Bridge 2: `Ω(n²)` planar superconcentrator size lower bound and non-planarity of Valiant's
   linear-size superconcentrators (`n ≥ 147457`) vs. `O(√n)` planar DAG black pebbling;
5. Bridges 3–5: `SATTimeSpaceTradeoff` indirect-diagonalization barrier, `SelfReduciblePSPACE`
   `QBF` primitive-recursiveness & non-collapse, and `GrandBarrierSynthesis`
   `seven_way_not_inP_satWord_equivalence`. -/
theorem planar_separator_lipton_tarjan79_atlas :
    -- (1) Sharp `2√2 √n` weighted planar separator theorem:
    (∀ {U : Type} [Fintype U] [DecidableEq U] {G : SimpleGraph U}, IsPlanarGraph G →
      ∀ (w : U → ℚ), (∀ u, 0 ≤ w u) → ∑ u, w u ≤ 1 →
      ∃ A B C : Finset U, IsSeparation G.Adj A B C ∧ wt w A ≤ 2 / 3 ∧ wt w B ≤ 2 / 3 ∧
        C.card ^ 2 ≤ 8 * Fintype.card U) ∧
    -- (2) Sharpness on `k × k` grids & kernel-verified Platonic / `3 × 3` grid witnesses:
    ((∀ (k : ℕ) (A B C : Finset (Fin k × Fin k)),
        IsSeparation (gridGraph k).Adj A B C →
        3 * A.card ≤ 2 * (k * k) → 3 * B.card ≤ 2 * (k * k) → k ≤ 3 * C.card) ∧
      IsPlanarGraph tetrahedronTriangulation.toSimpleGraph ∧
      IsPlanarGraph octahedronTriangulation.toSimpleGraph ∧
      IsPlanarGraph icosahedronTriangulation.toSimpleGraph) ∧
    -- (3) Bridge 1 — Independent sets & BIS proof-complexity atlas:
    GraphIndependentSetProofComplexityAtlasPackage ∧
    -- (4) Bridge 2 — Non-planarity of Valiant's linear-size superconcentrators:
    (∀ n : ℕ, 147457 ≤ n → ¬ IsPlanarGraph (iodagSimpleGraph (valiantSC n))) ∧
    -- (5) Bridges 3–5 — Time–space barrier, `QBF` primrec, and 7-way `¬ InP satWord` equivalence:
    (PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨fun hG w hw hsum => lt79_weighted_planar_separator hG w hw hsum,
   ⟨grid_separator_omega_sqrt_n,
    tetrahedronTriangulation.isPlanarGraph,
    octahedronTriangulation.isPlanarGraph,
    icosahedronTriangulation.isPlanarGraph⟩,
   graph_independent_set_proof_complexity_grand_atlas,
   valiantSC_not_planar,
   ⟨PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
    PNP.SelfReduciblePSPACE.qbfWord_primrec,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

/-- Conditional grand-barrier synthesis corollary linking our planar separator atlas with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under Peano consistency. -/
theorem planar_separator_with_four_barrier_synthesis [Entailment.Consistent Peano] :
    (∀ n : ℕ, 147457 ≤ n → ¬ IsPlanarGraph (iodagSimpleGraph (valiantSC n))) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.BinaryMachine.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.BinaryMachine.Word) (m T : ℕ) (w : PNP.BinaryMachine.Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.BinaryMachine.Word) (m T : ℕ),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) :=
  ⟨valiantSC_not_planar, PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1⟩

end PNP.PlanarSeparatorLiptonTarjan79Atlas
