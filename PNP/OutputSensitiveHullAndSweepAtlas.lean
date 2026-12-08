/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS86Chan96OutputSensitiveHullCore
import PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore
import PNP.Chazelle91PolygonTriangSweepLineTheorem
import PNP.BFPRT73SelectionLowerBoundsTheorem
import PNP.BFPRT73MedianOfMediansCore
import PNP.BenOr83ElementDistinctnessLBTheorem
import PNP.AlgebraicCompTreeBenOr83Atlas
import PNP.Arora98StructureAndPTASTheorem
import PNP.LT79PlanarSeparatorTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Output-Sensitive Convex Hull, Triangulation, Voronoi/Sweep-Line, and Complexity Atlas

This capstone atlas module integrates the full planar and 3D computational-geometry formalization
with selection lower bounds, algebraic decision-tree topology, planar graph separators, Euclidean
TSP approximation, and computational-complexity barrier theorems across zero direct `Mathlib` imports:

1. **Output-Sensitive Convex Hulls and Selection (`PNP.KS86Chan96OutputSensitiveHullCore`,
   `PNP.BFPRT73MedianOfMediansCore`, `PNP.BFPRT73SelectionLowerBoundsTheorem`):**
   - Wires linear worst-case median selection (`≤ 22 * n` comparisons) to Kirkpatrick–Seidel
     (1986) Marriage-Before-Conquest (`O(n log h)` 2D upper bound + fixed-`h` `Ω(n log h)`
     comparison lower bound + topological parabolic hull separation) and Chan (1996) repeated
     squaring (`m_t = min n (2 ^ (2 ^ t))` in `O(n log h)` for 2D/3D, `O(log m)` convex-polygon
     external tangents with `C = 12`, strictly beating naive doubling `Ω(n log² h)` and
     Edelsbrunner–Shi `O(n log² h)`), plus divide-and-conquer closest-pair packing (`≤ 8` points
     in a `2δ × δ` strip, `≤ 30 * n * (n.log2 + 1)` time).
2. **Geometric Decision-Tree Lower Bounds (`PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore`,
   `PNP.BenOr83ElementDistinctnessLBTheorem`, `PNP.AlgebraicCompTreeBenOr83Atlas`):**
   - Bridges Yao (1981) unconditional linear-tree impossibility (`n ≥ 3`) and `Ω(n log n)`
     quadratic (`deg ≤ 2`) convex-hull lower bounds with Lubiw–Rácz (1991) `Ω(n log n)` integer
     element-distinctness and alignment-filter lower bounds (unconditional at `d = 1` and
     parameterized by `MilnorThomRealBound d` / `RealMorseBezoutInterface`) and Ben-Or (1983)
     `ED_n` / `KNAPSACK_n` / single-tape SAT crossing-sequence lower bounds.
3. **Polygon Triangulation, Voronoi–Delaunay Duality, Plane Sweeps, Planar Separators, and
   Euclidean TSP (`PNP.Chazelle91PolygonTriangSweepLineTheorem`, `PNP.LT79PlanarSeparatorTheorem`,
   `PNP.Arora98StructureAndPTASTheorem`):**
   - Unifies Meisters (1975) genus/two-ears theorems, Fisk (1978) `⌊n / 3⌋` art-gallery guards
     and comb tightness, Chazelle (1991) `O(n)` visibility-map triangulation (`≤ 16 * n`), Seidel
     (1991) trapezoidal map size, Voronoi–Delaunay empty-circumball duality and `E ≤ 3n - 6`
     planarity, Fortune (1987) `O(n log n)` DS(n, 2) beach-line sweep, Guibas–Stolfi / Lawson
     flips, and Bentley–Ottmann / Chazelle–Edelsbrunner / Balaban (`O(n log n + k)` time in
     `O(n)` space), alongside Lipton–Tarjan `O(√n)` planar separators (`2^{O(√n)}` / `3^{O(√n)}`
     subexponential algorithms, `O(√n)` pathwidth/pebbling, grid & expander sharpness) and Arora
     (1998) `(1 + ε)` Euclidean TSP PTAS in `n^{O(1 / ε)}` time.
4. **Peano-Free Four-Barrier Unconditional Core and Isolated `Peano`-Consistency Capstone:**
   - Packages all four Peano-free barriers (`GrandBarrierSynthesis`, `AlgebrizationBarrier`,
     `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`) with zero `Peano` consistency
     assumptions in Section 3, and isolates `[FFL.Entailment.Consistent Peano]` strictly to the
     single capstone `compgeom_four_barrier_and_peano_capstone` wrapping
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

namespace PNP.OutputSensitiveHullAndSweepAtlas

open PNP.KS86Chan96OutputSensitiveHullCore
open PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore
open PNP.Chazelle91PolygonTriangSweepLineTheorem
open PNP.BFPRT73SelectionLowerBoundsTheorem
open PNP.BFPRT73MedianOfMediansCore
open PNP.BenOr83ElementDistinctnessLBTheorem
open PNP.AlgebraicCompTreeBenOr83Atlas
open PNP.Arora98StructureAndPTASTheorem
open PNP.Arora98MetricPerturbationCore (Pt Tour tourLen optTourLen diam IsGridInstance)
open PNP.Arora98ShiftedQuadtreeAndPatchingCore (ShiftedQuadtree)
open PNP.BFPRT73ComparisonModelCore (sortedList)
open PNP.GabrielovVorobjovSubPfaffianBettiCore (RealMorseBezoutInterface)
open PNP.LT79

/-! ## Section 1: Output-Sensitive Convex Hulls, Selection, and Algebraic Lower Bounds -/

/-- **Bridge 1 (`bfprt_ks86_chan96_upper_bound_synthesis`):**
Combines `BFPRT73` deterministic linear-time median selection (`≤ 22 * n` comparisons) with
Kirkpatrick–Seidel (1986) Marriage-Before-Conquest (`O(n log h)`), Chan (1996) `O(log m)` convex
external tangents (`C = 12`), Chan (1996) 2D & 3D repeated-squaring bounds strictly improving
naive doubling (`Ω(n log² h)`) and Edelsbrunner–Shi (`8 * n * (log₂ h + 1)²`), and the
`O(n log n)` closest-pair 8-point strip-packing deduction. -/
theorem bfprt_ks86_chan96_upper_bound_synthesis :
    (∀ (n k : ℕ) (hk : k < n),
      (∀ (α : Type) [LinearOrder α] (xs : List α) (_hlen : xs.length = n),
        let hk' : k < xs.length := _hlen ▸ hk;
        (bfprtSelect xs k hk').val = GetElem.getElem (sortedList xs) k (by simp [hk']) ∧
        (bfprtSelect xs k hk').comps ≤ 22 * n) ∧
      (∃ T : PNP.BFPRT73ComparisonModelCore.CompTree n,
        PNP.BFPRT73ComparisonModelCore.SelectsKth T k hk ∧ T.depth ≤ 22 * n)) ∧
    (∀ (α : Type) [LinearOrder α] (xs : List α) (hne : xs ≠ []),
      let m := xs.length
      let hk : m / 2 < xs.length := Nat.div_lt_self (List.length_pos_of_ne_nil hne) (by omega)
      let r := bfprtSelect xs (m / 2) hk
      r.comps ≤ 22 * m ∧ m / 2 + 1 ≤ (xs.filter (fun x => decide (x ≤ r.val))).length ∧
      m - m / 2 ≤ (xs.filter (fun x => decide (r.val ≤ x))).length) ∧
    (∀ (C h : ℕ), 1 ≤ h → ∀ (T : KSRecTree), T.Valid → T.internalNodes ≤ h →
      T.work C ≤ C * T.rootPts * (h.log2 + 5)) ∧
    (∃ C : Nat, ∃ searches : (m : Nat) → 3 ≤ m → Search m 0 m × Search m 0 m,
      ∀ (v : Array (ℝ × ℝ)) (hm : 3 ≤ v.size) (p : ℝ × ℝ),
        CyclicConvex v → p ∉ carrier v →
        let first := run (answer v p) (searches v.size hm).1
        let second := run (answer v p) (searches v.size hm).2
        Supports v p first.1 ∧ Supports v p second.1 ∧
          contactLine v p first.1 ≠ contactLine v p second.1 ∧
          (∀ i : Fin v.size, Supports v p i →
            contactLine v p i = contactLine v p first.1 ∨
              contactLine v p i = contactLine v p second.1) ∧
          first.2 + second.2 ≤ C * (1 + v.size.log2)) ∧
    (∀ n h : ℕ, 1 ≤ h → 1 ≤ n →
      h ≤ 2 ^ (2 ^ chanStopLevel h) ∧ chan96TotalCost n h ≤ 204 * n * (h.log2 + 1)) ∧
    (∀ n h : ℕ, 1 ≤ n → 2 ^ 40 ≤ h → chan96TotalCost n h < naiveDoublingTotalCost n h) ∧
    (∀ n h : ℕ, 1 ≤ h → 1 ≤ n →
      chan3DTotalCost n h ≤ 168 * n * (h.log2 + 1) ∧
      (2 ^ 21 ≤ h → chan3DTotalCost n h < edelsbrunnerShi91Cost n h)) ∧
    (∀ (x₀ y₀ δ : ℝ) (_hδ : 0 < δ) (P : Finset (ℝ × ℝ)),
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → δ ^ 2 ≤ euclidDistSq a b) →
      (∀ p ∈ P, x₀ - δ ≤ p.1 ∧ p.1 ≤ x₀ + δ ∧ y₀ ≤ p.2 ∧ p.2 ≤ y₀ + δ) → P.card ≤ 8) ∧
    (∀ (T : ℕ → ℕ), T 0 = 0 → T 1 = 0 →
      (∀ n, 2 ≤ n → T n ≤ 15 * n + T (n / 2) + T ((n + 1) / 2)) →
      ∀ n, T n ≤ 30 * n * (n.log2 + 1)) := by
  refine ⟨bfprt73_linear_worst_case_selection, fun _ _ xs hne => ?_,
    fun C h hh T hV hhbd => ks86_mbc_work_le C h hh T hV hhbd,
    chan96_tangents_logarithmic_orientation_tests,
    fun n h hh hn => chan96_repeated_squaring_work_le n h hh hn,
    fun n h hn hh => (chan96_naive_doubling_cost_ge n h).2 hn hh,
    fun n h hh hn => chan96_3d_dobkin_kirkpatrick_work_le n h hh hn,
    closestPairTime_deduction.1, closestPairTime_deduction.2⟩
  have hk := ks86_median_via_bfprt xs hne
  exact ⟨hk.2.1, hk.2.2.1, hk.2.2.2⟩

/-- **Bridge 2 (`ks86_bfprt_bridge_elimination_vs_sorting`):**
Every Marriage-Before-Conquest bridge-finding recurrence paying `BFPRT` linear median selection plus
linear slope pairing/pruning (`c * n` work eliminating `≥ n / 4` points per round) executes each
bridge step in `≤ max (10 * c) M₀ * n` (`O(n)`) work, while `BFPRT` selection strictly beats every
comparison sorting tree for `n ≥ 2 ^ 46`. -/
theorem ks86_bfprt_bridge_elimination_vs_sorting :
    (∀ (T : ℕ → ℕ) (c M₀ : ℕ),
      (∀ n < 4, T n ≤ M₀ * n) →
      (∀ n ≥ 4, ∃ d : ℕ, n / 4 ≤ d ∧ d ≤ n ∧ T n ≤ c * n + T (n - d)) →
      ∀ n : ℕ, T n ≤ max (10 * c) M₀ * n) ∧
    (∀ (C n h : ℕ), 1 ≤ h → h ≤ n → ∀ (T : KSRecTree), T.Valid →
      T.rootPts = n → T.internalNodes ≤ h →
      T.work C ≤ C * n * (n.log2 + 5) ∧ chan96TotalCost n h ≤ 204 * n * (n.log2 + 1)) ∧
    (∀ (n k : ℕ) (hk : k < n), 2 ^ 46 ≤ n →
      ∀ (S : PNP.BFPRT73ComparisonModelCore.DecisionTree n (Equiv.Perm (Fin n))),
      PNP.BFPRT73ComparisonModelCore.SortsAll S → (bfprtTree n k hk).depth < S.depth) := by
  refine ⟨fun T c M₀ hbase hstep => ks86_bridge_steps_le T c M₀ hbase hstep,
    fun C n h hh hn T hV hroot hbd => ?_, bfprt73_selection_vs_sorting_separation.2.2.2⟩
  have hp := planarConvexHull_of_ks86_and_chan96 C n h hh hn T hV hroot hbd
  exact ⟨hp.1, hp.2.1⟩

/-- **Bridge 3 (`ks86_yao81_lubiwRacz91_benOr83_lb_synthesis`):**
Unifies all computational-geometry decision-tree and algebraic lower bounds:
1. Kirkpatrick–Seidel fixed-`h` `Ω(n log h)` comparison-tree bound + parabolic hull component
   isolation (`ks86_fixed_h_compTree_lb`, `ks86_parabola_hull_components`);
2. Yao (1981) unconditional linear-tree impossibility (`n ≥ 3`), `#β₀(CH_n) ≥ (n - 1)!`, and
   `Ω(n log n)` quadratic (`deg ≤ 2`) convex-hull lower bounds under `MilnorThomRealBound 2` or
   `RealMorseBezoutInterface`;
3. Lubiw–Rácz (1991) `ℤ^n` integer element-distinctness and alignment-filter `Ω(n log n)` lower
   bounds (unconditional at `d = 1`, general order `d` under `MilnorThomRealBound d` /
   `RealMorseBezoutInterface`);
4. Ben-Or (1983) `ED_n` / `KNAPSACK_n` bounds, `edUpperBoundACT n` tightness, single-tape SAT
   crossing-sequence lower bound (`not_nlogn_time_satWord`), and `¬ InPPoly diagonalHardLang`. -/
theorem ks86_yao81_lubiwRacz91_benOr83_lb_synthesis :
    (∀ {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n)
        (T : PNP.BFPRT73ComparisonModelCore.DecisionTree n (Fin n → Fin h)),
      (∀ τ : Fin (n / h - 1) → Equiv.Perm (Fin h), ∀ i j : Fin n,
        (ksBlockVec hh hn τ i = ksBlockVec hh hn τ j →
          T.eval (ksBlockVec hh hn τ) i = T.eval (ksBlockVec hh hn τ) j) ∧
        (∀ r : Fin h, T.eval (ksBlockVec hh hn τ) ⟨r.val, lt_of_lt_of_le r.isLt hn⟩ = r)) →
      (Nat.factorial h) ^ (n / h - 1) ≤ 2 ^ T.depth ∧
      Nat.log 2 ((Nat.factorial h) ^ (n / h - 1)) ≤ T.depth) ∧
    (∀ {n h : ℕ}, 1 ≤ h → ∀ (γ : ℝ → Fin n → ℝ), Continuous γ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ fixedHullSizeSet n h) →
      ∀ i j : Fin n, γ 0 i = γ 0 j ↔ γ 1 i = γ 1 j) ∧
    (∀ {n : ℕ} [NeZero n], 3 ≤ n →
      PNP.BenOr83AlgebraicCompTreeCore.HasAtLeastComponents
        (convexHullInputSet n) (Nat.factorial (n - 1)) ∧
      (∀ (T : AlgebraicDecisionTree (2 * n) 1),
        T.acceptSet = convexHullInputSet n → False)) ∧
    (PNP.BenOr83MilnorThomBettiCore.MilnorThomRealBound 2 →
      ∀ {n : ℕ} [NeZero n] (_hn : 3 ≤ n) (T : AlgebraicDecisionTree (2 * n) 2),
        T.acceptSet = convexHullInputSet n →
        (((n - 1) / 2 : ℕ) : ℝ) * Real.logb 3 (((n - 1) / 2 : ℕ) : ℝ) -
          (2 * n : ℝ) - 1 ≤ 2 * (T.height : ℝ)) ∧
    (RealMorseBezoutInterface →
      ∀ {n : ℕ} [NeZero n] (_hn : 3 ≤ n) (T : AlgebraicDecisionTree (2 * n) 2),
        T.acceptSet = convexHullInputSet n →
        (((n - 1) / 2 : ℕ) : ℝ) * Real.logb 3 (((n - 1) / 2 : ℕ) : ℝ) -
          (2 * n : ℝ) - 1 ≤ 2 * (T.height : ℝ)) ∧
    ((∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree n 1),
        DecidesIntegerDistinctness T → c * n * Real.log n ≤ T.height) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree (3 * n) 1),
        DecidesAllGood T → c * n * Real.log n ≤ T.height) ∧
      (∀ (d : ℕ) [NeZero d], PNP.BenOr83MilnorThomBettiCore.MilnorThomRealBound d →
        (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree n d),
          DecidesIntegerDistinctness T → c * n * Real.log n ≤ T.height) ∧
        (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree (3 * n) d),
          DecidesAllGood T → c * n * Real.log n ≤ T.height)) ∧
      (∀ (d : ℕ) [NeZero d], RealMorseBezoutInterface →
        ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree n d),
          DecidesIntegerDistinctness T → c * n * Real.log n ≤ T.height)) ∧
    ((∀ n : ℕ, 2 ≤ n → ∀ T : PNP.BenOr83AlgebraicCompTreeCore.ADT ℝ n, T.IsLinear →
        T.acceptSet = PNP.BenOr83ElementDistinctnessLBTheorem.elementDistinctnessSet n →
        ((n / 2 : ℕ) : ℝ) * Real.logb 3 ((n / 2 : ℕ) : ℝ) ≤ (T.depth : ℝ)) ∧
      (¬∃ (p : PNP.BinaryMachine.Program) (c : Nat),
        ∀ x : PNP.BinaryCrossingLowerBound.Word,
          PNP.BinaryMachine.evaluate p x (c * (x.length + 1) * Nat.log2 (x.length + 2)) =
            some (PNP.SATCertificate.satWord x)) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) := by
  refine ⟨fun hh hn T hspec => let h := ks86_fixed_h_compTree_lb hh hn T hspec; ⟨h.1, h.2.1⟩,
    fun hh γ hcont hin => ks86_parabola_hull_components hh γ hcont hin,
    fun {_} _ hn => ⟨yao81_hasAtLeastComponents_convexHull hn,
      fun T hdec => yao81_linear_tree_impossibility hn T hdec⟩,
    fun hMT {_} _ hn T hdec => yao81_quadratic_hull_lb_of_milnorThom hMT hn T hdec,
    fun hInt {_} _ hn T hdec => yao81_quadratic_hull_lb_of_interface hInt hn T hdec,
    ⟨lubiw_racz91_unconditional_linear_lb,
      lubiw_racz91_unconditional_linear_alignment_filter_lb,
      fun d _ hMT => ⟨lubiw_racz91_integer_distinctness_lb_of_milnorThom d hMT,
        lubiw_racz91_alignment_filter_lb_of_milnorThom d hMT⟩,
      fun d _ hInt => lubiw_racz91_integer_distinctness_lb_of_interface d hInt⟩,
    ⟨benOr83_grand_lower_bound_synthesis.1.1,
      benOr83_grand_lower_bound_synthesis.2.2.1,
      benOr83_grand_lower_bound_synthesis.2.2.2⟩⟩

/-! ## Section 2: Triangulation, Voronoi/Sweep-Line, Planar Separators, and Euclidean TSP -/

/-- **Bridge 4 (`polygon_triangulation_voronoi_sweep_synthesis`):**
Unifies all planar-subdivision and sweep-line theorems in
`PNP.Chazelle91PolygonTriangSweepLineTheorem`:
1. Meisters (1975) genus & simple-polygon Euler counts, inductive chord splits, and two-ears
   dual-tree theorem;
2. Fisk (1978) `⌊n / 3⌋` art-gallery guard bound and `3 * k`-comb lower bound;
3. Chazelle (1991) linear-time `O(n)` triangulation (`≤ 16 * n`, strictly below GJPT '78 and
   Tarjan–Van Wyk '88) and Seidel (1991) trapezoidal map Euler bounds (`F ≤ 3n + 1`);
4. Voronoi–Delaunay empty-circumball duality (`VoronoiTessellation`), convex Voronoi cells on
   `ℝ²`, Euler `V ≤ 2n - 5` / `E ≤ 3n - 6` bounds, Fortune (1987) `DS(n, 2)` `O(n log n)` sweep,
   and Guibas–Stolfi / Lawson `choose n 2` edge-flip termination;
5. Bentley–Ottmann (1979) reference sweep (`≤ 4 * n` slots, `2 * n + k` sorted events),
   Chazelle–Edelsbrunner (1992) `O(n log n + k)` time / `O(n + k)` space, and Balaban (1995)
   optimal `O(n log n + k)` time in strictly linear `O(n)` working space. -/
theorem polygon_triangulation_voronoi_sweep_synthesis :
    (∀ {n : ℕ} (v : Fin n → ℝ × ℝ) (P : Set (ℝ × ℝ)), IsPolygonRegion v P →
      Nonempty (DiagonalAndTriangulationDefinitions v P)) ∧
    (∀ n g D T : ℕ, 3 ≤ n → 2 * D + n = 3 * T → T + g = D + 1 →
      D = n + 3 * g - 3 ∧ T = n + 2 * g - 2) ∧
    (∀ {n : ℕ} (t : PolygonTriangDecomp n), t.numDiagonals = n - 3 ∧ t.numTriangles = n - 2) ∧
    (∀ {m : ℕ}, 2 ≤ m → ∀ T : TriangDualTree m,
      2 ≤ (Finset.univ.filter fun v : Fin m => T.deg v = 1).card) ∧
    (∀ {n : ℕ} (T : EarOps n), T.IsValid →
      ∃ G : Finset (Fin n), G.card ≤ n / 3 ∧
        ∀ t ∈ T.triangles, t.1 ∈ G ∨ t.2.1 ∈ G ∨ t.2.2 ∈ G) ∧
    (∀ {k : ℕ} (G : Finset (Fin (3 * k))),
      (∀ i : Fin k,
        (⟨3 * i.val, by omega⟩ : Fin (3 * k)) ∈ G ∨
        (⟨3 * i.val + 1, by omega⟩ : Fin (3 * k)) ∈ G ∨
        (⟨3 * i.val + 2, by omega⟩ : Fin (3 * k)) ∈ G) →
      k ≤ G.card) ∧
    ((∀ n : ℕ, chazelle91TriangCost n ≤ 16 * n) ∧
      (∀ n : ℕ, 4 ≤ n → chazelle91TriangCost n < gjpt78SweepCost n) ∧
      (∀ n : ℕ, 1024 ≤ n → chazelle91TriangCost n < tarjanVanWyk88Cost n)) ∧
    (∀ n V E F : ℕ, V ≤ 4 * n + 4 → V + F + 1 = E + 2 → F ≤ 3 * n + 1 →
      F ≤ 3 * n + 1 ∧ E ≤ 7 * n + 4) ∧
    (∀ (S : Set (EuclideanSpace ℝ (Fin 2))) (x z : EuclideanSpace ℝ (Fin 2)),
      (Voronoi.IsDelaunayPair S x z ↔
        x ∈ S ∧ z ∈ S ∧ x ≠ z ∧
          ∃ c : EuclideanSpace ℝ (Fin 2),
            dist c x = dist c z ∧ Disjoint S (Metric.ball c (dist c x))) ∧
      Convex ℝ (Voronoi.voronoiCell S x)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ (beachLine : List (Fin n)),
      NoImmediateRep beachLine → ¬ HasAlternatingFour beachLine →
      beachLine.length ≤ 2 * n - 1 ∧ n + beachLine.length ≤ 3 * n - 1 ∧
        fortune87SweepCost n ≤ 12 * n * (n.log2 + 1)) ∧
    (∀ (n : ℕ) (stepScore : ℕ → ℕ), (∀ k, stepScore k ≤ Nat.choose n 2) →
      ∀ K : ℕ, (∀ k < K, stepScore k < stepScore (k + 1)) → K ≤ Nat.choose n 2) ∧
    (∀ {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)), BentleyOttmann.GeneralPosition S →
      (∀ s : BentleyOttmann.State ℝ n, BentleyOttmann.Reachable S s →
        s.status.length + s.queue.length ≤ 4 * n) ∧
      ∃ (events : List (BentleyOttmann.Event ℝ n)) (edits : ℕ) (points : List (ℝ × ℝ)),
        BentleyOttmann.Execution S BentleyOttmann.initial events edits ∧
        BentleyOttmann.reports S = some points ∧
        events.length = 2 * n + points.length ∧ points.Pairwise (fun p q => p.1 < q.1)) ∧
    (∀ n k : ℕ,
      ce92TimeCost n k ≤ bentleyOttmannWorkCost n k ∧
      (2 ≤ n → 1 ≤ k → ce92TimeCost n k < bentleyOttmannWorkCost n k) ∧
      balaban95TimeCost n k = ce92TimeCost n k ∧
      (1 ≤ n → 2 * n ≤ k → balaban95SpaceCost n < ce92SpaceCost n k)) := by
  refine ⟨fun v P hP => ⟨diagonalAndTriangulationDefinitions v P hP⟩,
    meisters75_euler_genus_triangulation_counts,
    fun t => meisters75_chord_split_triangulation_counts t,
    fun hm T => meisters75_two_ears_dual_tree hm T,
    fun T hval => fisk78_triangulation_three_coloring T hval,
    fun G hcov => fisk78_comb_tightness G hcov,
    chazelle91_linear_visibility_triangulation_bound,
    trapezoidalMapSize_deduction,
    fun S x z => ⟨Voronoi.isDelaunayPair_iff_exists_disjoint_ball,
      Voronoi.convex_voronoiCell_euclid2 S x⟩,
    fun hn beach hrep hno4 => fortune87_voronoi_nlogn_work_le hn beach hrep hno4,
    lawson_flip_terminates_choose2,
    fun S h =>
      let ⟨h1, ev, ed, pts, h2, h3, _, h4, h5, _⟩ :=
        BentleyOttmann.bentleyOttmann_referenceSweep S h
      ⟨h1, ev, ed, pts, h2, h3, h4, h5⟩,
    fun n k => ⟨(chazelle_edelsbrunner92_work_and_space n k).1,
      (chazelle_edelsbrunner92_work_and_space n k).2.1,
      (balaban95_optimal_time_linear_space n k).1,
      (balaban95_optimal_time_linear_space n k).2.2⟩⟩

/-- **Cross-Module Deduction (`voronoi_delaunay_to_closest_pair_bridge`):**
Connects planar Voronoi–Delaunay empty-circumball duality (`Chazelle91`) with divide-and-conquer
closest-pair computation (`KS86Chan96`): any `n ≥ 3` planar Voronoi diagram with Euler relation
`V + 1 + n = E + 2` and vertex degrees `≥ 3` satisfies `V ≤ 2 * n - 5` and `E ≤ 3 * n - 6`
(yielding a linear-size candidate edge list for minimum-distance scan), built in `O(n log n)` via
Fortune's sweep (`≤ 3 * n - 1` events), while direct 2D strip packing bounds candidate comparisons
in each `2δ × δ` box at `≤ 8` and total work at `≤ 30 * n * (n.log2 + 1)`. -/
theorem voronoi_delaunay_to_closest_pair_bridge :
    (∀ n V E : ℕ, 3 ≤ n → V + 1 + n = E + 2 → 3 * (V + 1) ≤ 2 * E →
      V ≤ 2 * n - 5 ∧ E ≤ 3 * n - 6 ∧
      (∀ (T : ℕ → ℕ), T 0 = 0 → T 1 = 0 →
        (∀ m, 2 ≤ m → T m ≤ 15 * m + T (m / 2) + T ((m + 1) / 2)) →
        T n + E ≤ 30 * n * (n.log2 + 1) + (3 * n - 6))) ∧
    (∀ (x₀ y₀ δ : ℝ) (_hδ : 0 < δ) (P : Finset (ℝ × ℝ)),
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → δ ^ 2 ≤ euclidDistSq a b) →
      (∀ p ∈ P, x₀ - δ ≤ p.1 ∧ p.1 ≤ x₀ + δ ∧ y₀ ≤ p.2 ∧ p.2 ≤ y₀ + δ) → P.card ≤ 8) := by
  refine ⟨fun n V E hn heu hdeg => ?_, closestPairTime_deduction.1⟩
  obtain ⟨hV, hE⟩ := voronoiDiagram_deduction n V E hn heu hdeg
  exact ⟨hV, hE, fun T hT0 hT1 hrec =>
    Nat.add_le_add (closestPairTime_deduction.2 T hT0 hT1 hrec n) hE⟩

/-- **Cross-Module Bridge 5 (`planar_triangulation_separator_and_arora98_ptas_bridge`):**
Unites planar polygon triangulations (`Meisters`, `Chazelle91`) with Lipton–Tarjan (1979)
combinatorial planar separators (`lt79_triangulation_separator`, `lt79_unweighted_planar_separator`,
`2^{O(√n)}` MIS and `3^{O(√n)}` 3-coloring, `O(√n)` pathwidth & DAG black pebbling, grid `Ω(√n)`
and expander `Ω(n)` sharpness bounds) and Arora (1998) Euclidean TSP `(1 + ε)`-PTAS (`n^{O(1 / ε)}`
DP table size) contrasted with `HAM-CYCLE` non-metric hardness and concrete TSP witnesses. -/
theorem planar_triangulation_separator_and_arora98_ptas_bridge :
    (∀ {V F D : Type} [Fintype V] [Fintype F] [Fintype D] [DecidableEq V] [DecidableEq F]
        [DecidableEq D] (M : PlanarTriangulation V F D) (w : V → ℚ),
      (∀ v, 0 ≤ w v) → (∑ v, w v ≤ 1) → ∀ S : Finset V,
      ∃ A B C : Finset V, IsSeparation M.Adj A B C ∧ wt w A ≤ 2 / 3 ∧ wt w B ≤ 2 / 3 ∧
        (C ∩ S).card ^ 2 ≤ 8 * S.card) ∧
    (∀ {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U) [DecidableRel G.Adj],
      IsPlanarGraph G →
      (∃ A B C : Finset U, IsSeparation G.Adj A B C ∧
        3 * A.card ≤ 2 * Fintype.card U ∧ 3 * B.card ≤ 2 * Fintype.card U ∧
        C.card ^ 2 ≤ 8 * Fintype.card U) ∧
      (∃ t : SepTree G Finset.univ, IsIndSet G (solveIS t Finset.univ) ∧
        isWork t ≤ 2 ^ t.branchRank ∧ t.branchRank ^ 2 ≤ 576 * Fintype.card U) ∧
      (∃ t : SepTree G Finset.univ,
        (solve3Color t (fun _ => Finset.univ) = true ↔ Is3Colorable G) ∧
        color3Work t ≤ 3 ^ t.branchRank ∧ t.branchRank ^ 2 ≤ 576 * Fintype.card U) ∧
      (∃ (bags : List (Finset U)) (w : ℕ), IsPathDecomp G bags ∧
        (∀ B ∈ bags, B.card ≤ w + 1) ∧ w ^ 2 ≤ 576 * Fintype.card U)) ∧
    ((∀ (k : ℕ) (A B C : Finset (Fin k × Fin k)),
        IsSeparation (gridGraph k).Adj A B C →
        3 * A.card ≤ 2 * (k * k) → 3 * B.card ≤ 2 * (k * k) → k ≤ 3 * C.card) ∧
      (∀ {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U) [DecidableRel G.Adj]
          (p q : ℕ),
        (∀ S : Finset U, 2 * S.card ≤ Fintype.card U →
          p * S.card ≤ q * (extBoundary G S).card) →
        ∀ A B C : Finset U, IsSeparation G.Adj A B C →
        3 * A.card ≤ 2 * Fintype.card U → 3 * B.card ≤ 2 * Fintype.card U →
        p * Fintype.card U ≤ 3 * (p + q) * C.card)) ∧
    (∀ {ε : ℝ}, 0 < ε →
      let ε' : ℝ := min (ε / 4) 1
      ∃ (C d : ℕ), d = 4 * aroraR ε' + 4 ∧
        ∀ {n : ℕ} (_hn : 2 ≤ n) (P : Fin n → Pt),
          (∃ σ : Tour n, tourLen P σ ≤ (1 + ε) * optTourLen P) ∧
          (∀ hpos : 0 < diam (by omega : 0 < n) P,
            ∃ (k : ℕ) (P_grid : Fin n → Pt) (qt : ShiftedQuadtree k)
              (_Tp : PortalRespectingTour qt (aroraM0 k ε') (aroraR ε') P_grid) (σ : Tour n),
              1 ≤ k ∧ IsGridInstance (2 ^ k) P_grid ∧
              aroraDPTableSize k (aroraM0 k ε') (aroraR ε') ≤ C * (n + 1) ^ d ∧
              tourLen P σ ≤ (1 + ε) * optTourLen P)) ∧
    ((∀ {n : ℕ} (_hn : 3 ≤ n) (adj : Fin n → Fin n → Prop) [DecidableRel adj] {c : ℝ}
        (_hc : 1 ≤ c),
        (HasHamCycle adj → optWeightedTourLen (hamGapWeight adj c) ≤ (n : ℝ)) ∧
        (¬ HasHamCycle adj → c * (n : ℝ) < optWeightedTourLen (hamGapWeight adj c))) ∧
      optTourLen unitSquarePts = 4 ∧ optTourLen rightTriPts = 12) := by
  refine ⟨fun M w hw hsum S => lt79_triangulation_separator M w hw hsum S,
    fun G _ hG => ?_,
    ⟨fun k A B C hsep hA hB => (lt79_sqrt_n_sharpness_grid_lb k A B C hsep hA hB).1,
      fun G _ p q hexp A B C hsep hA hB => expander_no_sublinear_separator G p q hexp A B C hsep hA hB⟩,
    fun hε => arora98_euclidean_tsp_ptas hε,
    ⟨arora98_sharpness_and_concrete_witnesses.1,
      arora98_sharpness_and_concrete_witnesses.2.2.1,
      arora98_sharpness_and_concrete_witnesses.2.2.2.1⟩⟩
  obtain ⟨A, B, C, hsep⟩ := lt79_unweighted_planar_separator hG
  obtain ⟨t1, hI, _, hwk1, hsq1, _⟩ := planarIS_subexp_time G hG
  obtain ⟨t2, hcol, hwk2, hsq2, _⟩ := planar3Color_subexp_time G hG
  obtain ⟨bags, w, hpd, hbg, hsq3, _⟩ := planar_pathwidth_sqrt_n G hG
  exact ⟨⟨A, B, C, hsep⟩, ⟨t1, hI, hwk1, hsq1⟩, ⟨t2, hcol, hwk2, hsq2⟩, ⟨bags, w, hpd, hbg, hsq3⟩⟩

/-! ## Section 3: Four Peano-Free Barriers and Single Isolated `Peano` Capstone -/

/-- **Bridge 6 (`compgeom_unconditional_four_barriers_peano_free`):**
Pairs the unconditional computational-geometry separations (logarithmic convex tangents,
linear triangulation vs `O(n log n)` / `O(n log log n)` sweeps, linear `BFPRT` vs `Ω(n log n)`
sorting, linear `ACT` / `ADT` impossibility for planar hulls and integer element distinctness)
with all **four Peano-free** complexity and proof-complexity barrier suites (`[Entailment.Consistent Peano]`
absent throughout):
1. Choice-free constructive separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`);
2. Relativization & Algebrization (`AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
   `algebrization_prevents_p_eq_np_and_p_neq_np`);
3. Razborov–Rudich Natural Proofs & non-extensional tableau evasion (`NaturalProofsBarrier`);
4. Bounded-arithmetic `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing barriers (`PichVTC0AndVNC1Unprovability`). -/
theorem compgeom_unconditional_four_barriers_peano_free :
    -- (A) Choice-free constructive complexity separations (`propext` + `Quot.sound` only):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k n : Nat, n ≥ 2 ^ (c + k + 5) →
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) ∧
    -- (B) Baker–Gill–Solovay Relativization & Aaronson–Wigderson Algebrization:
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ {p n d : Nat}, 1 ≤ p →
        ∀ T : PNP.AlgebrizationBarrier.AlgQueryTree (n + 1) p, T.depth ≤ d →
        (∀ X Y, T.eval (PNP.AlgebrizationBarrier.mleExt p
            (PNP.AlgebrizationBarrier.pairOracle X Y)) =
          PNP.AlgebrizationBarrier.disjPred X Y) → 2 ^ (2 ^ n) ≤ p ^ (2 * d))) ∧
    -- (C) Razborov–Rudich Natural Proofs & non-extensional evasion:
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
            PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : List Bool) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
    -- (D) Pich Bounded-Arithmetic Witnessing Unprovability (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`):
    (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1);
          n + (5 * n + 1) ≤ PNP.ParisWilkieAC0FregeIndependence.NumTerm.evalLen
            (fun _ => 0) (PNP.ParisWilkieAC0FregeIndependence.singleLen N) lenTerm) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) ∧
    -- (E) Unconditional Geometric & Output-Sensitive Core Highlights:
    ((∀ n : ℕ, chazelle91TriangCost n ≤ 16 * n) ∧
      (∀ n h : ℕ, 1 ≤ h → 1 ≤ n → chan96TotalCost n h ≤ 204 * n * (h.log2 + 1)) ∧
      (∀ {n : ℕ} [NeZero n], 3 ≤ n → ∀ T : AlgebraicDecisionTree (2 * n) 1,
        T.acceptSet = convexHullInputSet n → False) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree n 1),
        DecidesIntegerDistinctness T → c * n * Real.log n ≤ T.height)) := by
  have hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have ha := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have halg := PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨⟨hc.1, hc.2.1, fun c k => (hc.2.2.1 c k).2⟩,
    ⟨ha.1.1, ha.2.2.2.2.2, halg.2.2.1⟩,
    ⟨ha.2.1.1, ha.2.1.2.1, ha.2.1.2.2⟩,
    ⟨hpich.1.2.2.2.2.2, hpich.1.2.2.2.1, hpich.2.1⟩,
    ⟨chazelle91_linear_visibility_triangulation_bound.1,
      fun n h hh hn => (chan96_repeated_squaring_work_le n h hh hn).2,
      fun hn T hdec => yao81_linear_tree_impossibility hn T hdec,
      lubiw_racz91_unconditional_linear_lb⟩⟩

/-- **Single Isolated `Peano`-Consistency Capstone (`compgeom_four_barrier_and_peano_capstone`):**
The sole theorem in this atlas invoking `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
pairing `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization,
Natural Proofs, indirect diagonalization `Θ(T⁴)` / `c* < 2`, Williams `n + G` frontier & `Kt`
polarity) with the full computational-geometry upper-bound, lower-bound, planar-separator, and
Euclidean TSP panorama. -/
theorem compgeom_four_barrier_and_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : List Bool, PNP.OracleCounterexample.counterexampleOracle q =
        PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) ∧
    ((∀ n h : ℕ, 1 ≤ h → 1 ≤ n →
        chan96TotalCost n h ≤ 204 * n * (h.log2 + 1) ∧
        chan3DTotalCost n h ≤ 168 * n * (h.log2 + 1)) ∧
      (∀ {n : ℕ} [NeZero n], 3 ≤ n → ∀ T : AlgebraicDecisionTree (2 * n) 1,
        T.acceptSet = convexHullInputSet n → False) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree n 1),
        DecidesIntegerDistinctness T → c * n * Real.log n ≤ T.height) ∧
      (∀ n k : ℕ, balaban95TimeCost n k = ce92TimeCost n k ∧
        (1 ≤ n → 2 * n ≤ k → balaban95SpaceCost n < ce92SpaceCost n k)) ∧
      (∀ n : ℕ, chazelle91TriangCost n ≤ 16 * n)) := by
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨h4.1.1, h4.2.1.1, h4.2.2.1.2.1, h4.2.2.2.1⟩,
    ⟨fun n h hh hn => ⟨(chan96_repeated_squaring_work_le n h hh hn).2,
      (chan96_3d_dobkin_kirkpatrick_work_le n h hh hn).1⟩,
     fun hn T hdec => yao81_linear_tree_impossibility hn T hdec,
     lubiw_racz91_unconditional_linear_lb,
     fun n k => ⟨(balaban95_optimal_time_linear_space n k).1,
       (balaban95_optimal_time_linear_space n k).2.2⟩,
     chazelle91_linear_visibility_triangulation_bound.1⟩⟩

end PNP.OutputSensitiveHullAndSweepAtlas
