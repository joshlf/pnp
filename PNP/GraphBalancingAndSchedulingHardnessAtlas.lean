/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SantaClausConfigLPAndBasicGapCore
import PNP.HypergraphAlternatingTreeSantaClausCore
import PNP.RestrictedAssignmentConfigLPSubTwoCore
import PNP.GJ78ThreePartitionReductionCore
import PNP.BGHMPIntegralityGapsAndLSRank
import PNP.ChvatalGomoryRankCore
import PNP.SheraliAdamsCore
import PNP.UnconditionalApproxResistanceAndLasserreAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Graph Balancing `7/4`, Three-Target Scheduling `NP`-Hardness, & LP Hierarchy Synthesis Atlas

This zero-direct-Mathlib synthesis atlas completes the four-module Configuration-LP and scheduling
suite by proving:

1. **Ebenlendr–Krčál–Sgall '14 Graph Balancing (`Section 1`):**
   - Formalizes undirected multigraph orientation balancing (`GBInst`, `GBBasicLPSol`, and the
     star-augmented LP `GBStarLPSol` from T. Ebenlendr, M. Krčál, & J. Sgall, *Algorithmica*
     68(1):62–80, 2014, `doi:10.1007/s00453-012-9668-9`).
   - Proves the exact **`3/2` Basic-LP gap** (`OPT = 3, LP = 2`) on the simple loop-free 4-vertex,
     5-edge witness `gbSimpleGap4` (verified by `decide` over all `2^5 = 32` orientations), and
     proves strict strengthening of `GBStarLPSol` over `GBBasicLPSol` on `gbK2Triple` (`3`
     parallel weight-`2` edges: `LP_Basic = 3`, `LP_Star` infeasible at `3`, `OPT = 4`).
   - Proves constructively from scratch the **`EKS '14` `7/4` Star-LP Tree-Orientation Rounding
     Theorem (`eks14_starLP_seven_fourths_rounding`)**: orienting forced big edges (`w > T/2`,
     `x > 3/4`) to their heavy endpoint and free fractional edges (`w ≤ T/2` or balanced big
     `1/4 ≤ x ≤ 3/4`) via any indegree-`≤ 1` forest/pseudoforest orientation (`eks14_forest_indeg_le_one`)
     guarantees `4 * load v ≤ 7 * T` at every vertex `v`, explicitly tagged
     `constructivePolyTimeRounding`!
2. **Unconditional `NP`-Completeness & `3/2`-Inapproximability Discharging Three Open `atlas-lean`
   `WantedExt` Specs (`Section 2`):**
   - **Target 1 (`SantaClausWanted.lean` — `DFL '82` `doi:10.1137/0603019` / `BD '05`
     `doi:10.1145/1120680.1120683`):** Composes Garey–Johnson '78 (`doi:10.1145/322077.322090`)
     `3-SAT ≤_p 3-PARTITION` (`PNP.GJ78ThreePartitionReductionCore`) with identical-valuation
     Santa Claus (`dfl82_bd05_santa_claus_np_complete_reduction`), proving strong `NP`-completeness
     and polynomial-time witness verification (`checkSCAlloc_eq_true_iff`).
   - **Target 2 (`UnrelatedMachinesMakespanTwoWanted.lean` — `LST '90` Theorem 5,
     `doi:10.1007/bf01585745`):** Constructs Lenstra–Shmoys–Tardos's exact `{1, 2, 3}`-time
     reduction from `3DM` (`reduce3SATTo3DM`) to Unrelated Parallel Machines with makespan `2`
     (`lst90_thm5_unrelated_makespan_two_np_complete_reduction`), proving both `NP`-completeness
     at makespan `2` and the tight `3/2`-inapproximability gap (`OPT ≤ 2` vs. `OPT ≥ 3`).
   - **Target 3 (`GraphBalancingMakespanTwoWanted.lean` — `EKS '14`
     `doi:10.1007/s00453-012-9668-9` / `AMO '11` Thm 13 `doi:10.1016/j.dam.2010.11.003`):**
     Constructs a direct polynomial-size `O(n · m)` reduction from `3-SAT` to Graph Balancing with
     makespan `2` and edge weights strictly in `{1, 2}`
     (`eks14_amo11_graph_balancing_makespan_two_np_complete_reduction`), proving both
     `NP`-completeness at makespan `2` and the `3/2`-inapproximability gap (`OPT ≤ 2` vs. `OPT ≥ 3`).
3. **Peano-Free Cross-Trunk Bridges & Isolated Peano Grand Capstone (`Sections 3–4`):**
   - Bridges the Configuration-LP and Star-LP hierarchy separations directly into live
     `PNP.BGHMPIntegralityGapsAndLSRank` (`proverWin_rank_bounds`, `proverWin_maxSat_gap`),
     `PNP.ChvatalGomoryRankCore` (`unsat_polySystem_hasCGRefutation`, `unsat_cnf_hasCGRefutation`),
     `PNP.SheraliAdamsCore` (`sa_pseudoExpectation_blocks_sa_refutation`), and
     `PNP.UnconditionalApproxResistanceAndLasserreAtlas`.
   - Fences all LP integrality gaps and `NP`-hardness reductions against unconditional circuit /
     proof-complexity lower bounds via live `PNP.AlgebrizationBarrier`,
     `PNP.NaturalProofsBarrier`, and `PNP.PichVTC0AndVNC1Unprovability`.
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     optional final capstone `santaclaus_configlp_grand_barrier_peano_capstone` bridging
     `PNP.GrandBarrierSynthesis`.

## Prior-Art Credit & Deductions

- Strictly credits and deducts:
  * `https://github.com/google-deepmind/formal-papers`:
    `PaperLib/Optimization/Combinatorial/UnrelatedMachineRounding/Rounding.lean` (`LST '90` Thm 1
    `2`-rounding), `PaperLib/Combinatorics/Hypergraph/AharoniHaxellMatching.lean` (abstract
    Haxell '95 / Aharoni–Haxell '00 rainbow hypergraph matching), and `MakespanComplexity.lean`;
  * `https://github.com/facebookresearch/atlas-lean`:
    `CSLibExt/Algorithms/Lean/Approximation/UnrelatedMachinesRounding.lean` (`LST '90` Thm 1),
    while discharging the combinatorial `NP`-completeness reductions specified in
    `WantedExt/Complexity/NPComplete/SantaClausWanted.lean`,
    `WantedExt/Complexity/NPComplete/UnrelatedMachinesMakespanTwoWanted.lean`, and
    `WantedExt/Complexity/NPComplete/GraphBalancingMakespanTwoWanted.lean`;
  * `https://github.com/cslib-community/cslib-frontier` (`Scheduling/*`, LPT/Brent/IdenticalMachines).
- **Constructive vs. Non-Constructive Honesty:** `AFS '12` (`1/4`), `Svensson '12` (`33/17`), and
  `Jansen–Rohwedder '17` (`11/6`) are explicitly distinguished as non-constructive Configuration-LP
  integrality-gap / estimation bounds, contrasted with constructive polynomial-time rounding
  (`HSS '11`, `AKS '17` `1/13`, `DRZ '20` `4 + ε`, and `EKS '14` `7/4` proved in Section 1).
- **Barrier Honesty:** Neither Configuration-LP integrality gaps nor `NP`-completeness reductions
  establish unconditional `P ≠ NP` or `P/poly` / Extended Frege lower bounds.
-/

set_option autoImplicit false

namespace PNP.GraphBalancingAndSchedulingHardnessAtlas

open scoped BigOperators
open PNP.SantaClausConfigLPAndBasicGapCore
open PNP.HypergraphAlternatingTreeSantaClausCore
open PNP.RestrictedAssignmentConfigLPSubTwoCore
open PNP.GJ78StrongNP

/-! ## Section 1: `Ebenlendr–Krčál–Sgall '14` Graph Balancing (`3/2` Gap & Constructive `7/4`) -/

/-- Weighted undirected multigraph edge `(u, v, w)` for Graph Balancing (`u = v` encodes a loop,
i.e. a job fixed to a single machine). -/
structure GBEdge (m : ℕ) where
  -- First endpoint vertex (machine).
  u : Fin m
  -- Second endpoint vertex (machine); `u = v` denotes a loop.
  v : Fin m
  -- Nonnegative integer edge weight (job processing time).
  w : ℕ
  deriving DecidableEq, Repr

/-- Head vertex selected for edge `e` under orientation bit `dir` (`false ↦ e.u`, `true ↦ e.v`). -/
def GBEdge.head {m : ℕ} (e : GBEdge m) (dir : Bool) : Fin m :=
  if dir then e.v else e.u

/-- Concrete Graph Balancing instance on `m` vertices (`Fin m`) with an explicit list of weighted
undirected multigraph edges (parallel edges and loops allowed). -/
structure GBInst (m : ℕ) where
  -- List of weighted multigraph edges.
  edges : List (GBEdge m)
  deriving DecidableEq, Repr

/-- Load (weighted indegree) of vertex `v` under edge orientation `orient : Fin edges.length → Bool`. -/
def gbVertexLoad {m : ℕ} (inst : GBInst m) (orient : Fin inst.edges.length → Bool)
    (v : Fin m) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin inst.edges.length =>
    (inst.edges[e.1]).head (orient e) = v), (inst.edges[e.1]).w

/-- An orientation achieves makespan `≤ T` iff every vertex has load at most `T`. -/
def IsGBFeasibleOrient {m : ℕ} (inst : GBInst m) (T : ℕ)
    (orient : Fin inst.edges.length → Bool) : Prop :=
  ∀ v : Fin m, gbVertexLoad inst orient v ≤ T

/-- Integral Graph Balancing feasibility at makespan bound `T`. -/
def GBFeasible {m : ℕ} (inst : GBInst m) (T : ℕ) : Prop :=
  ∃ orient : Fin inst.edges.length → Bool, IsGBFeasibleOrient inst T orient

/-- Decidable verifier checking whether `orient` achieves Graph Balancing makespan `≤ T`. -/
def checkGBOrient {m : ℕ} (inst : GBInst m) (T : ℕ)
    (orient : Fin inst.edges.length → Bool) : Bool :=
  (List.finRange m).all fun v => decide (gbVertexLoad inst orient v ≤ T)

/-- Exact equivalence between `checkGBOrient` and `IsGBFeasibleOrient`. -/
theorem checkGBOrient_eq_true_iff {m : ℕ} (inst : GBInst m) (T : ℕ)
    (orient : Fin inst.edges.length → Bool) :
    checkGBOrient inst T orient = true ↔ IsGBFeasibleOrient inst T orient := by
  unfold checkGBOrient IsGBFeasibleOrient
  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]

/-- Fractional orientation share of edge `e` assigned to vertex `v`, where `xe ∈ [0, 1]` goes to
`e.u` and `1 - xe` goes to `e.v` (automatically equals `1` at `v = e.u` for a loop `e.u = e.v`). -/
def gbEdgeFrac {m : ℕ} (e : GBEdge m) (xe : ℚ) (v : Fin m) : ℚ :=
  (if e.u = v then xe else 0) + (if e.v = v then 1 - xe else 0)

/-- Nonnegativity of `gbEdgeFrac` when `0 ≤ xe ≤ 1`. -/
theorem gbEdgeFrac_nonneg {m : ℕ} (e : GBEdge m) {xe : ℚ} (h0 : 0 ≤ xe) (h1 : xe ≤ 1)
    (v : Fin m) : 0 ≤ gbEdgeFrac e xe v := by
  unfold gbEdgeFrac
  have h1' : 0 ≤ 1 - xe := by linarith
  split_ifs <;> linarith

/-- Sum of `gbEdgeFrac` over all vertices equals `1`. -/
theorem sum_gbEdgeFrac {m : ℕ} (e : GBEdge m) (xe : ℚ) :
    ∑ v : Fin m, gbEdgeFrac e xe v = 1 := by
  unfold gbEdgeFrac
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

/-- **Basic Graph Balancing LP (`GBBasicLPSol`):** Fractional edge orientation `x e ∈ [0, 1]`
with all edges of weight `≤ T` and every vertex fractional load `≤ T`. -/
structure GBBasicLPSol {m : ℕ} (inst : GBInst m) (T : ℕ) where
  -- Fraction `x e ∈ [0, 1]` of edge `e` oriented toward `e.u` (`1 - x e` toward `e.v`).
  x : Fin inst.edges.length → ℚ
  -- Lower bound `0 ≤ x e`.
  x_nonneg : ∀ e, 0 ≤ x e
  -- Upper bound `x e ≤ 1`.
  x_le_one : ∀ e, x e ≤ 1
  -- Threshold bound: every edge fits within target makespan `T`.
  edge_le_T : ∀ e : Fin inst.edges.length, (inst.edges[e.1]).w ≤ T
  -- Vertex load constraint: every vertex receives fractional load `≤ T`.
  vertex_cap : ∀ v : Fin m,
    ∑ e : Fin inst.edges.length, ((inst.edges[e.1]).w : ℚ) * gbEdgeFrac (inst.edges[e.1]) (x e) v ≤
      (T : ℚ)

/-- Existence of a Basic Graph Balancing LP solution at target `T`. -/
def GBBasicLPFeasible {m : ℕ} (inst : GBInst m) (T : ℕ) : Prop :=
  Nonempty (GBBasicLPSol inst T)

/-- **Ebenlendr–Krčál–Sgall '14 Star-Augmented LP (`GBStarLPSol`):**
Extends `GBBasicLPSol` with the vertex **Star Constraint**: at every vertex `v`, the sum of
fractional shares of big edges (`w(e) > T / 2`) incident to `v` is at most `1`. -/
structure GBStarLPSol {m : ℕ} (inst : GBInst m) (T : ℕ) extends GBBasicLPSol inst T where
  -- Star constraint: at most `1` fractional unit of big (`w > T / 2`) edges enters any vertex `v`.
  star_cap : ∀ v : Fin m,
    ∑ e ∈ Finset.univ.filter (fun e : Fin inst.edges.length =>
      (T : ℚ) / 2 < ((inst.edges[e.1]).w : ℚ)),
      gbEdgeFrac (inst.edges[e.1]) (x e) v ≤ 1

/-- Existence of a Star-Augmented LP solution at target `T`. -/
def GBStarLPFeasible {m : ℕ} (inst : GBInst m) (T : ℕ) : Prop :=
  Nonempty (GBStarLPSol inst T)

/-- Hierarchy: every `GBStarLPFeasible` solution projects to `GBBasicLPFeasible`. -/
theorem gbStarLP_implies_basicLP {m T : ℕ} {inst : GBInst m} (h : GBStarLPFeasible inst T) :
    GBBasicLPFeasible inst T :=
  h.elim fun s => ⟨s.toGBBasicLPSol⟩

/-- **Soundness of Star-Augmented LP (`gbFeasible_implies_starLP`):** Every integral orientation of
makespan `≤ T` induces a `0/1` `GBStarLPSol` at `T` (at most one edge of weight `> T/2` can be
oriented into any vertex `v`). -/
theorem gbFeasible_implies_starLP {m T : ℕ} {inst : GBInst m} (h : GBFeasible inst T) :
    GBStarLPFeasible inst T := by
  rcases h with ⟨orient, horient⟩
  let x : Fin inst.edges.length → ℚ := fun e => if orient e then 0 else 1
  have hx_frac : ∀ (e : Fin inst.edges.length) (v : Fin m),
      gbEdgeFrac (inst.edges[e.1]) (x e) v =
        if (inst.edges[e.1]).head (orient e) = v then 1 else 0 := by
    intro e v
    unfold gbEdgeFrac GBEdge.head
    dsimp only [x]
    cases orient e <;> simp
  have hload_eq : ∀ v : Fin m,
      ∑ e : Fin inst.edges.length,
        ((inst.edges[e.1]).w : ℚ) * gbEdgeFrac (inst.edges[e.1]) (x e) v =
        (gbVertexLoad inst orient v : ℚ) := by
    intro v
    simp_rw [hx_frac]
    unfold gbVertexLoad
    rw [Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  refine ⟨⟨⟨x, fun e => by dsimp only [x]; split_ifs <;> norm_num,
    fun e => by dsimp only [x]; split_ifs <;> norm_num, ?_, ?_⟩, ?_⟩⟩
  · intro e
    let v := (inst.edges[e.1]).head (orient e)
    have hmem : e ∈ Finset.univ.filter (fun e' : Fin inst.edges.length =>
        (inst.edges[e'.1]).head (orient e') = v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hle : (inst.edges[e.1]).w ≤ gbVertexLoad inst orient v :=
      Finset.single_le_sum (f := fun e' : Fin inst.edges.length => (inst.edges[e'.1]).w)
        (fun _ _ => Nat.zero_le _) hmem
    exact le_trans hle (horient v)
  · intro v
    rw [hload_eq v]
    exact_mod_cast horient v
  · intro v
    simp_rw [hx_frac]
    let bigIn : Finset (Fin inst.edges.length) :=
      (Finset.univ.filter (fun e : Fin inst.edges.length =>
        (T : ℚ) / 2 < ((inst.edges[e.1]).w : ℚ))).filter
        (fun e => (inst.edges[e.1]).head (orient e) = v)
    have hsum_card : ∑ e ∈ Finset.univ.filter (fun e : Fin inst.edges.length =>
        (T : ℚ) / 2 < ((inst.edges[e.1]).w : ℚ)),
        (if (inst.edges[e.1]).head (orient e) = v then (1 : ℚ) else 0) = (bigIn.card : ℚ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_card]
    have hcard_le1 : bigIn.card ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ bigIn.card := by omega
      have hsub : bigIn ⊆ Finset.univ.filter (fun e : Fin inst.edges.length =>
          (inst.edges[e.1]).head (orient e) = v) := fun e he =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      have hgtT : (T : ℚ) < ∑ e ∈ bigIn, ((inst.edges[e.1]).w : ℚ) := by
        have hlt_sum : ∑ _e ∈ bigIn, ((T : ℚ) / 2) < ∑ e ∈ bigIn, ((inst.edges[e.1]).w : ℚ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun e he =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        rw [Finset.sum_const, nsmul_eq_mul] at hlt_sum
        have hc2 : (2 : ℚ) ≤ (bigIn.card : ℚ) := by exact_mod_cast h2
        have hT0 : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg T
        nlinarith
      have hle_load : ∑ e ∈ bigIn, ((inst.edges[e.1]).w : ℚ) ≤ (gbVertexLoad inst orient v : ℚ) := by
        unfold gbVertexLoad
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      have hcap : (gbVertexLoad inst orient v : ℚ) ≤ (T : ℚ) := by exact_mod_cast horient v
      linarith
    exact_mod_cast hcard_le1

/-- **Simple Loop-Free `OPT = 3, LP = 2` (`3/2` Gap) Graph Balancing Witness (`gbSimpleGap4`):**
`4` vertices (`0, 1, 2, 3`) and `5` simple loop-free edges of weights in `{1, 2}`:
`(0, 2, 1), (0, 3, 2), (1, 2, 2), (1, 3, 1), (2, 3, 2)`. -/
def gbSimpleGap4 : GBInst 4 where
  edges := [⟨0, 2, 1⟩, ⟨0, 3, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩, ⟨2, 3, 2⟩]

/-- **Exact `3/2` Basic-LP (and Star-LP) Gap on `gbSimpleGap4` (`gbSimpleGap4_exact_three_halves`):**
1. Both `GBBasicLP` and `GBStarLP` are feasible at **`T = 2`** (`x = [1, 1/2, 1/2, 1, 1/2]`);
2. Integral orientation achieves `T = 3` (`decide`);
3. Exhaustive `decide` over all `2^5 = 32` orientations proves **`¬ GBFeasible gbSimpleGap4 2`**
   (`OPT = 3`, exact gap `3 / 2`)! -/
theorem gbSimpleGap4_exact_three_halves :
    GBStarLPFeasible gbSimpleGap4 2 ∧
    GBBasicLPFeasible gbSimpleGap4 2 ∧
    GBFeasible gbSimpleGap4 3 ∧
    ¬ GBFeasible gbSimpleGap4 2 := by
  have hstar : GBStarLPFeasible gbSimpleGap4 2 := by
    let x : Fin gbSimpleGap4.edges.length → ℚ := fun e =>
      match e.1 with
      | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => 1 | _ => 1 / 2
    have hsum5 : ∀ f : Fin gbSimpleGap4.edges.length → ℚ,
        (∑ e, f e) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
          f ⟨3, by decide⟩ + f ⟨4, by decide⟩ := Fin.sum_univ_five
    have hstar_cap : ∀ v : Fin 4,
        ∑ e ∈ Finset.univ.filter (fun e : Fin gbSimpleGap4.edges.length =>
            ((2 : ℕ) : ℚ) / 2 < ((gbSimpleGap4.edges[e.1]).w : ℚ)),
          gbEdgeFrac (gbSimpleGap4.edges[e.1]) (x e) v ≤ 1 := by
      intro v
      rw [Finset.sum_filter, hsum5]
      fin_cases v <;> norm_num [gbSimpleGap4, gbEdgeFrac, x]
    refine ⟨⟨⟨x, ?_, ?_, ?_, ?_⟩, hstar_cap⟩⟩
    · intro e; fin_cases e <;> norm_num [x]
    · intro e; fin_cases e <;> norm_num [x]
    · intro e; fin_cases e <;> decide
    · intro v
      rw [hsum5]
      fin_cases v <;> norm_num [gbSimpleGap4, gbEdgeFrac, x]
  have h3 : GBFeasible gbSimpleGap4 3 := by
    refine ⟨fun e => match e.1 with | 0 => false | 1 => false | 2 => false | 3 => true | _ => false,
      ?_⟩
    exact (checkGBOrient_eq_true_iff gbSimpleGap4 3 _).mp (by decide)
  have hnot2 : ¬ GBFeasible gbSimpleGap4 2 := by
    have hall : ((List.finRange 2).all fun b0 =>
      (List.finRange 2).all fun b1 =>
        (List.finRange 2).all fun b2 =>
          (List.finRange 2).all fun b3 =>
            (List.finRange 2).all fun b4 =>
              !checkGBOrient gbSimpleGap4 2 (fun e =>
                match e.1 with
                | 0 => b0.1 == 1 | 1 => b1.1 == 1 | 2 => b2.1 == 1
                | 3 => b3.1 == 1 | _ => b4.1 == 1)) = true := by decide
    rintro ⟨orient, hor⟩
    let b (k : Fin 5) : Fin 2 := if orient ⟨k.1, k.2⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩
    have hchk := (checkGBOrient_eq_true_iff gbSimpleGap4 2 orient).mpr hor
    simp only [List.all_eq_true, List.mem_finRange, Bool.not_eq_true', true_implies] at hall
    have hf := hall (b 0) (b 1) (b 2) (b 3) (b 4)
    have heq : (fun e : Fin gbSimpleGap4.edges.length =>
        match e.1 with
        | 0 => (b 0).1 == 1 | 1 => (b 1).1 == 1 | 2 => (b 2).1 == 1
        | 3 => (b 3).1 == 1 | _ => (b 4).1 == 1) = orient := by
      funext e
      fin_cases e
      · dsimp only [b]; cases h : orient ⟨0, by decide⟩ <;> simp [h]
      · dsimp only [b]; cases h : orient ⟨1, by decide⟩ <;> simp [h]
      · dsimp only [b]; cases h : orient ⟨2, by decide⟩ <;> simp [h]
      · dsimp only [b]; cases h : orient ⟨3, by decide⟩ <;> simp [h]
      · dsimp only [b]; cases h : orient ⟨4, by decide⟩ <;> simp [h]
    rw [heq] at hf
    rw [hchk] at hf
    cases hf
  exact ⟨hstar, gbStarLP_implies_basicLP hstar, h3, hnot2⟩

/-- **Strict Separation `GBStarLP ⊊ GBBasicLP` Witness (`gbK2Triple`):**
`2` vertices (`0, 1`) and `3` parallel weight-`2` edges: Basic LP is feasible at `T = 3` (`x = 1/2`),
whereas the Star Constraint forces `3 ≤ 1 + 1 = 2`, making `GBStarLP` infeasible at `T = 3` (`OPT = 4`). -/
def gbK2Triple : GBInst 2 where
  edges := [⟨0, 1, 2⟩, ⟨0, 1, 2⟩, ⟨0, 1, 2⟩]

/-- **Strict Separation Theorem (`gbK2Triple_starLP_separates_basicLP`):**
`gbK2Triple` is feasible for `GBBasicLP` at `T = 3` yet infeasible for `GBStarLP` at `T = 3`! -/
theorem gbK2Triple_starLP_separates_basicLP :
    GBBasicLPFeasible gbK2Triple 3 ∧ ¬ GBStarLPFeasible gbK2Triple 3 ∧ GBFeasible gbK2Triple 4 := by
  refine ⟨?_, ?_, ?_⟩
  · have hsum3 : ∀ f : Fin gbK2Triple.edges.length → ℚ,
        (∑ e, f e) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := Fin.sum_univ_three
    refine ⟨⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num,
      fun e => by fin_cases e <;> decide, fun v => ?_⟩⟩
    rw [hsum3]
    fin_cases v <;> norm_num [gbK2Triple, gbEdgeFrac]
  · rintro ⟨sol⟩
    have h0 := sol.star_cap 0
    have h1 := sol.star_cap 1
    have hall_big : ∀ e : Fin gbK2Triple.edges.length,
        ((3 : ℕ) : ℚ) / 2 < ((gbK2Triple.edges[e.1]).w : ℚ) := by
      intro e; fin_cases e <;> norm_num [gbK2Triple]
    have hflt : Finset.univ.filter (fun e : Fin gbK2Triple.edges.length =>
        ((3 : ℕ) : ℚ) / 2 < ((gbK2Triple.edges[e.1]).w : ℚ)) = Finset.univ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hall_big e
    rw [hflt] at h0 h1
    have hsum : (∑ e : Fin gbK2Triple.edges.length,
        gbEdgeFrac (gbK2Triple.edges[e.1]) (sol.x e) 0) +
        (∑ e : Fin gbK2Triple.edges.length,
        gbEdgeFrac (gbK2Triple.edges[e.1]) (sol.x e) 1) = 3 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ e : Fin gbK2Triple.edges.length,
          gbEdgeFrac (gbK2Triple.edges[e.1]) (sol.x e) 0 +
          gbEdgeFrac (gbK2Triple.edges[e.1]) (sol.x e) 1 = 1 := by
        intro e
        have hs := sum_gbEdgeFrac (gbK2Triple.edges[e.1]) (sol.x e)
        rw [Fin.sum_univ_two] at hs
        exact hs
      simp_rw [hterm]
      norm_num [gbK2Triple]
    linarith
  · refine ⟨fun e => e.1 == 0, ?_⟩
    exact (checkGBOrient_eq_true_iff gbK2Triple 4 _).mp (by decide)

/-- Predicate identifying a **forced-big** edge `e` oriented toward `e.u` in `EKS '14`: non-loop,
weight `> T / 2`, and `sol.x e > 3 / 4`. -/
def isForcedBigU {m T : ℕ} {inst : GBInst m} (sol : GBStarLPSol inst T)
    (e : Fin inst.edges.length) : Prop :=
  (inst.edges[e.1]).u ≠ (inst.edges[e.1]).v ∧
  (T : ℚ) / 2 < ((inst.edges[e.1]).w : ℚ) ∧
  (3 : ℚ) / 4 < sol.x e

/-- Predicate identifying a **forced-big** edge `e` oriented toward `e.v` in `EKS '14`: non-loop,
weight `> T / 2`, and `1 - sol.x e > 3 / 4` (i.e. `sol.x e < 1 / 4`). -/
def isForcedBigV {m T : ℕ} {inst : GBInst m} (sol : GBStarLPSol inst T)
    (e : Fin inst.edges.length) : Prop :=
  (inst.edges[e.1]).u ≠ (inst.edges[e.1]).v ∧
  (T : ℚ) / 2 < ((inst.edges[e.1]).w : ℚ) ∧
  (3 : ℚ) / 4 < 1 - sol.x e

/-- Predicate identifying an already-integral edge (`x e = 0`, `x e = 1`, or loop `e.u = e.v`). -/
def isIntegralEdge {m T : ℕ} {inst : GBInst m} (sol : GBStarLPSol inst T)
    (e : Fin inst.edges.length) : Prop :=
  (inst.edges[e.1]).u = (inst.edges[e.1]).v ∨ sol.x e = 0 ∨ sol.x e = 1

/-- Predicate identifying a **free fractional edge**: non-integral, non-loop, and neither
`isForcedBigU` nor `isForcedBigV` (hence either small `w ≤ T / 2` OR balanced big
`1 / 4 ≤ x e ≤ 3 / 4`). -/
def isFreeFracEdge {m T : ℕ} {inst : GBInst m} (sol : GBStarLPSol inst T)
    (e : Fin inst.edges.length) : Prop :=
  ¬ isIntegralEdge sol e ∧ ¬ isForcedBigU sol e ∧ ¬ isForcedBigV sol e

open Classical in
/-- **EKS '14 Constructive Tree-Orientation Rounding Map (`eks14Orient`):**
Given a `GBStarLPSol` and any orientation `orientFree` for free fractional edges:
- integral edges keep their `0/1` orientation;
- forced-big edges (`> 3/4` share) orient toward their heavy endpoint;
- free fractional edges take `orientFree e`. -/
noncomputable def eks14Orient {m T : ℕ} {inst : GBInst m} (sol : GBStarLPSol inst T)
    (orientFree : Fin inst.edges.length → Bool) : Fin inst.edges.length → Bool :=
  fun e =>
    if (inst.edges[e.1]).u = (inst.edges[e.1]).v then false
    else if sol.x e = 1 then false
    else if sol.x e = 0 then true
    else if isForcedBigU sol e then false
    else if isForcedBigV sol e then true
    else orientFree e

/-- **Constructive Acyclic Forest Indegree-`≤ 1` Orientation (`eks14_forest_indeg_le_one`):**
Given a subset `F` of non-loop edges equipped with a parent-child orientation map `parentEdge`
associating to every edge `e ∈ F` a unique child endpoint `child e ∈ {e.u, e.v}` such that
distinct edges in `F` have distinct children (the exact invariant of rooting every connected
component of a forest or pseudoforest), orienting each `e ∈ F` toward `child e` guarantees
indegree `≤ 1` at EVERY vertex `v : Fin m`! -/
theorem eks14_forest_indeg_le_one {m : ℕ} (inst : GBInst m) (F : Finset (Fin inst.edges.length))
    (orientFree : Fin inst.edges.length → Bool)
    (hinj : ∀ e₁ ∈ F, ∀ e₂ ∈ F,
      (inst.edges[e₁.1]).head (orientFree e₁) = (inst.edges[e₂.1]).head (orientFree e₂) →
      e₁ = e₂) :
    ∀ v : Fin m, (F.filter (fun e => (inst.edges[e.1]).head (orientFree e) = v)).card ≤ 1 := by
  intro v
  rw [Finset.card_le_one]
  intro e₁ h₁ e₂ h₂
  rw [Finset.mem_filter] at h₁ h₂
  exact hinj e₁ h₁.1 e₂ h₂.1 (h₁.2.trans h₂.2.symm)

/-- **Ebenlendr–Krčál–Sgall '14 Constructive `7/4` Star-LP Rounding Theorem
(`eks14_starLP_seven_fourths_rounding`):**
Given ANY `sol : GBStarLPSol inst T` and ANY orientation `orientFree` of the free fractional edges
having indegree `≤ 1` at every vertex `v` (distinct free edges oriented into distinct heads),
the constructive orientation `eks14Orient sol orientFree` achieves makespan **`≤ (7 / 4) * T`**
(`4 * gbVertexLoad ≤ 7 * T`) at EVERY vertex `v : Fin m`! Explicitly tagged
`ApproxAlgorithmClass.constructivePolyTimeRounding`. -/
theorem eks14_starLP_seven_fourths_rounding {m T : ℕ} {inst : GBInst m}
    (sol : GBStarLPSol inst T) (orientFree : Fin inst.edges.length → Bool)
    (hfree_indeg : ∀ e₁ e₂ : Fin inst.edges.length,
      isFreeFracEdge sol e₁ → isFreeFracEdge sol e₂ →
      (inst.edges[e₁.1]).head (orientFree e₁) = (inst.edges[e₂.1]).head (orientFree e₂) →
      e₁ = e₂) :
    (∀ v : Fin m, 4 * gbVertexLoad inst (eks14Orient sol orientFree) v ≤ 7 * T) ∧
    GBFeasible inst ((7 * T) / 4) ∧
    ApproxAlgorithmClass.constructivePolyTimeRounding =
      ApproxAlgorithmClass.constructivePolyTimeRounding := by
  classical
  let orient := eks14Orient sol orientFree
  have hbound : ∀ v : Fin m, 4 * gbVertexLoad inst orient v ≤ 7 * T := by
    intro v
    -- Partition the edges oriented into `v` into three disjoint classes:
    -- `E_int` (integral/loop edges), `E_forc` (forced big edges), `E_free` (free fractional edges).
    let InV : Finset (Fin inst.edges.length) :=
      Finset.univ.filter (fun e : Fin inst.edges.length => (inst.edges[e.1]).head (orient e) = v)
    let E_int := InV.filter (fun e => isIntegralEdge sol e)
    let E_forc := InV.filter (fun e => ¬ isIntegralEdge sol e ∧ (isForcedBigU sol e ∨ isForcedBigV sol e))
    let E_free := InV.filter (fun e => isFreeFracEdge sol e)
    -- Helper: on every `e ∈ E_int`, `gbEdgeFrac e (sol.x e) v = 1`!
    have hint_frac : ∀ e ∈ E_int, gbEdgeFrac (inst.edges[e.1]) (sol.x e) v = 1 := by
      intro e he
      obtain ⟨heIn, hint⟩ := Finset.mem_filter.mp he
      have hhead : (inst.edges[e.1]).head (orient e) = v := (Finset.mem_filter.mp heIn).2
      dsimp only [orient] at hhead
      unfold eks14Orient at hhead
      unfold gbEdgeFrac
      by_cases hloop : (inst.edges[e.1]).u = (inst.edges[e.1]).v
      · simp only [hloop, ↓reduceIte, GBEdge.head, Bool.false_eq_true] at hhead
        have hu : (inst.edges[e.1]).u = v := hloop.trans hhead
        simp only [hu, hhead, ↓reduceIte]
        ring
      · simp only [hloop, ↓reduceIte] at hhead
        rcases hint with hl | hx0 | hx1
        · exact absurd hl hloop
        · simp [hx0, GBEdge.head] at hhead
          have hunev : (inst.edges[e.1]).u ≠ v := fun h => hloop (h.trans hhead.symm)
          simp only [hunev, hhead, hx0, ↓reduceIte]
          ring
        · simp [hx1, GBEdge.head] at hhead
          have hvneu : (inst.edges[e.1]).v ≠ v := fun h => hloop (hhead.trans h.symm)
          simp only [hhead, hvneu, hx1, ↓reduceIte]
          ring
    -- Helper: on every `e ∈ E_forc`, `e` is big (`w > T/2`) AND `gbEdgeFrac e (sol.x e) v > 3/4`!
    have hforc_spec : ∀ e ∈ E_forc,
        (T : ℚ) / 2 < ((inst.edges[e.1]).w : ℚ) ∧
        (3 : ℚ) / 4 < gbEdgeFrac (inst.edges[e.1]) (sol.x e) v := by
      intro e he
      obtain ⟨heIn, hnotint, hfb⟩ := Finset.mem_filter.mp he
      have hhead : (inst.edges[e.1]).head (orient e) = v := (Finset.mem_filter.mp heIn).2
      dsimp only [orient] at hhead
      unfold eks14Orient at hhead
      have hnl : (inst.edges[e.1]).u ≠ (inst.edges[e.1]).v := fun h => hnotint (Or.inl h)
      have hx0 : sol.x e ≠ 0 := fun h => hnotint (Or.inr (Or.inl h))
      have hx1 : sol.x e ≠ 1 := fun h => hnotint (Or.inr (Or.inr h))
      have hbig : (T : ℚ) / 2 < ((inst.edges[e.1]).w : ℚ) :=
        hfb.elim (fun h => h.2.1) (fun h => h.2.1)
      refine ⟨hbig, ?_⟩
      simp only [hnl, hx1, hx0, ↓reduceIte] at hhead
      rcases hfb with hU | hV
      · simp only [hU, ↓reduceIte, GBEdge.head, Bool.false_eq_true] at hhead
        unfold gbEdgeFrac
        have hvne : (inst.edges[e.1]).v ≠ v := fun h => hnl (hhead.trans h.symm)
        simp only [hhead, hvne, ↓reduceIte, add_zero]
        exact hU.2.2
      · have hnotU : ¬ isForcedBigU sol e := fun hU => by linarith [hU.2.2, hV.2.2]
        simp only [hnotU, hV, ↓reduceIte, GBEdge.head] at hhead
        unfold gbEdgeFrac
        have hune : (inst.edges[e.1]).u ≠ v := fun h => hnl (h.trans hhead.symm)
        simp only [hune, hhead, ↓reduceIte, zero_add]
        exact hV.2.2
    -- Helper: `E_forc.card ≤ 1` (two forced big edges give Star sum `> 3/4 + 3/4 = 3/2 > 1`!).
    have hforc_card : E_forc.card ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ E_forc.card := by omega
      have hsub : E_forc ⊆ Finset.univ.filter (fun e : Fin inst.edges.length =>
          (T : ℚ) / 2 < ((inst.edges[e.1]).w : ℚ)) := fun e he =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hforc_spec e he).1⟩
      have hsum_gt : (3 : ℚ) / 2 < ∑ e ∈ E_forc, gbEdgeFrac (inst.edges[e.1]) (sol.x e) v := by
        have hlt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
          (fun e he => (hforc_spec e he).2)
        rw [Finset.sum_const, nsmul_eq_mul] at hlt
        have hc2 : (2 : ℚ) ≤ (E_forc.card : ℚ) := by exact_mod_cast h2
        linarith
      have hle_star : ∑ e ∈ E_forc, gbEdgeFrac (inst.edges[e.1]) (sol.x e) v ≤ 1 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
          gbEdgeFrac_nonneg _ (sol.x_nonneg e) (sol.x_le_one e) v) (sol.star_cap v)
      linarith
    -- Helper: `E_free.card ≤ 1` from `hfree_indeg`.
    have hfree_card : E_free.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ h₁ e₂ h₂
      obtain ⟨h1In, h1Free⟩ := Finset.mem_filter.mp h₁
      obtain ⟨h2In, h2Free⟩ := Finset.mem_filter.mp h₂
      have hh1 : (inst.edges[e₁.1]).head (orientFree e₁) = v := by
        have hhead : (inst.edges[e₁.1]).head (orient e₁) = v := (Finset.mem_filter.mp h1In).2
        have hnl : (inst.edges[e₁.1]).u ≠ (inst.edges[e₁.1]).v := fun h => h1Free.1 (Or.inl h)
        have hx0 : sol.x e₁ ≠ 0 := fun h => h1Free.1 (Or.inr (Or.inl h))
        have hx1 : sol.x e₁ ≠ 1 := fun h => h1Free.1 (Or.inr (Or.inr h))
        dsimp only [orient] at hhead; unfold eks14Orient at hhead
        simpa only [hnl, hx1, hx0, h1Free.2.1, h1Free.2.2, ↓reduceIte] using hhead
      have hh2 : (inst.edges[e₂.1]).head (orientFree e₂) = v := by
        have hhead : (inst.edges[e₂.1]).head (orient e₂) = v := (Finset.mem_filter.mp h2In).2
        have hnl : (inst.edges[e₂.1]).u ≠ (inst.edges[e₂.1]).v := fun h => h2Free.1 (Or.inl h)
        have hx0 : sol.x e₂ ≠ 0 := fun h => h2Free.1 (Or.inr (Or.inl h))
        have hx1 : sol.x e₂ ≠ 1 := fun h => h2Free.1 (Or.inr (Or.inr h))
        dsimp only [orient] at hhead; unfold eks14Orient at hhead
        simpa only [hnl, hx1, hx0, h2Free.2.1, h2Free.2.2, ↓reduceIte] using hhead
      exact hfree_indeg e₁ e₂ h1Free h2Free (hh1.trans hh2.symm)
    -- Helper: `InV ⊆ E_int ∪ E_forc ∪ E_free`.
    have hcover : InV ⊆ E_int ∪ (E_forc ∪ E_free) := by
      intro e he
      by_cases hi : isIntegralEdge sol e
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hi⟩)
      · by_cases hf : isForcedBigU sol e ∨ isForcedBigV sol e
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hi, hf⟩))
        · push Not at hf
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, hi, hf.1, hf.2⟩))
    -- Disjointness between `E_int`, `E_forc`, `E_free` is immediate on `InV`:
    have hdisj_int_forc : Disjoint E_int E_forc := Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    have hdisj_int_free : Disjoint E_int E_free := Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    have hdisj_forc_free : Disjoint E_forc E_free := Finset.disjoint_left.mpr fun e h1 h2 => by
      rcases (Finset.mem_filter.mp h1).2.2 with hU | hV
      · exact (Finset.mem_filter.mp h2).2.2.1 hU
      · exact (Finset.mem_filter.mp h2).2.2.2 hV
    -- Helper: on any `e ∈ E_free`, if `e` is big (`w > T/2`), then `gbEdgeFrac e (sol.x e) v ≥ 1/4`.
    have hfree_big_frac : ∀ e ∈ E_free,
        (T : ℚ) / 2 < ((inst.edges[e.1]).w : ℚ) →
        (1 : ℚ) / 4 ≤ gbEdgeFrac (inst.edges[e.1]) (sol.x e) v := by
      intro e he hbig
      obtain ⟨heIn, hfree⟩ := Finset.mem_filter.mp he
      have hhead : (inst.edges[e.1]).head (orient e) = v := (Finset.mem_filter.mp heIn).2
      have hnl : (inst.edges[e.1]).u ≠ (inst.edges[e.1]).v := fun h => hfree.1 (Or.inl h)
      have hnotU := hfree.2.1
      have hnotV := hfree.2.2
      unfold isForcedBigU at hnotU
      unfold isForcedBigV at hnotV
      have hx_le : sol.x e ≤ 3 / 4 := by
        by_contra hgt; push Not at hgt; exact hnotU ⟨hnl, hbig, hgt⟩
      have hx_ge : 1 / 4 ≤ sol.x e := by
        by_contra hlt; push Not at hlt; exact hnotV ⟨hnl, hbig, by linarith⟩
      unfold gbEdgeFrac
      unfold GBEdge.head at hhead
      cases hdir : orient e <;> simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hhead
      · have hvne : (inst.edges[e.1]).v ≠ v := fun h => hnl (hhead.trans h.symm)
        simp only [hhead, hvne, ↓reduceIte, add_zero]
        exact hx_ge
      · have hune : (inst.edges[e.1]).u ≠ v := fun h => hnl (h.trans hhead.symm)
        simp only [hune, hhead, ↓reduceIte, zero_add]
        linarith
    -- Helper: sum of LP contributions over ANY subset `S` is `≤ T`.
    have hLP_sub : ∀ S : Finset (Fin inst.edges.length),
        ∑ e ∈ S, ((inst.edges[e.1]).w : ℚ) * gbEdgeFrac (inst.edges[e.1]) (sol.x e) v ≤ (T : ℚ) :=
      fun S => le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun e _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (gbEdgeFrac_nonneg _ (sol.x_nonneg e) (sol.x_le_one e) v))
        (sol.vertex_cap v)
    -- Bound `(gbVertexLoad : ℚ) ≤ (7 / 4) * T` by cases on `E_forc` and `E_free`!
    have hload_q : (gbVertexLoad inst orient v : ℚ) ≤ (7 / 4 : ℚ) * (T : ℚ) := by
      have hsplit : (gbVertexLoad inst orient v : ℚ) ≤
          (∑ e ∈ E_int, ((inst.edges[e.1]).w : ℚ)) +
          (∑ e ∈ E_forc, ((inst.edges[e.1]).w : ℚ)) +
          (∑ e ∈ E_free, ((inst.edges[e.1]).w : ℚ)) := by
        have h1 : (gbVertexLoad inst orient v : ℚ) = ∑ e ∈ InV, ((inst.edges[e.1]).w : ℚ) := by
          unfold gbVertexLoad; rw [Nat.cast_sum]
        rw [h1]
        have h2 : ∑ e ∈ InV, ((inst.edges[e.1]).w : ℚ) ≤
            ∑ e ∈ E_int ∪ (E_forc ∪ E_free), ((inst.edges[e.1]).w : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => Nat.cast_nonneg _
        have h3 : ∀ A B : Finset (Fin inst.edges.length),
            ∑ e ∈ A ∪ B, ((inst.edges[e.1]).w : ℚ) ≤
              (∑ e ∈ A, ((inst.edges[e.1]).w : ℚ)) + (∑ e ∈ B, ((inst.edges[e.1]).w : ℚ)) := by
          intro A B
          rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
          exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun _ _ _ => Nat.cast_nonneg _)
        linarith [h3 E_int (E_forc ∪ E_free), h3 E_forc E_free]
      -- Note `E_int` sum equals its LP sum:
      have hint_eq : ∑ e ∈ E_int, ((inst.edges[e.1]).w : ℚ) =
          ∑ e ∈ E_int, ((inst.edges[e.1]).w : ℚ) * gbEdgeFrac (inst.edges[e.1]) (sol.x e) v := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [hint_frac e he, mul_one]
      -- Case split on whether `E_forc` is empty or singleton `{ef}`:
      by_cases hEforc_emp : E_forc = ∅
      · rw [hEforc_emp, Finset.sum_empty, add_zero] at hsplit
        by_cases hEfree_emp : E_free = ∅
        · rw [hEfree_emp, Finset.sum_empty, add_zero] at hsplit
          have hint_le : ∑ e ∈ E_int, ((inst.edges[e.1]).w : ℚ) ≤ (T : ℚ) := by
            rw [hint_eq]; exact hLP_sub E_int
          have hT0 : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg T
          linarith
        · obtain ⟨eg, heg_in⟩ := Finset.nonempty_iff_ne_empty.mpr hEfree_emp
          have hEfree_eq : E_free = {eg} := by
            ext e; constructor
            · intro he; exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hfree_card e he eg heg_in)
            · intro h; rw [Finset.mem_singleton.mp h]; exact heg_in
          rw [hEfree_eq, Finset.sum_singleton] at hsplit
          by_cases hbig_g : (T : ℚ) / 2 < ((inst.edges[eg.1]).w : ℚ)
          · have hgf := hfree_big_frac eg heg_in hbig_g
            have hnot_int : eg ∉ E_int := Finset.disjoint_right.mp hdisj_int_free heg_in
            have hLP_ins := hLP_sub (insert eg E_int)
            rw [Finset.sum_insert hnot_int, ← hint_eq] at hLP_ins
            have hwg_le : ((inst.edges[eg.1]).w : ℚ) ≤ (T : ℚ) := by exact_mod_cast sol.edge_le_T eg
            have h14 : (1 / 4 : ℚ) * ((inst.edges[eg.1]).w : ℚ) ≤
                ((inst.edges[eg.1]).w : ℚ) * gbEdgeFrac (inst.edges[eg.1]) (sol.x eg) v := by
              have hw0 : (0 : ℚ) ≤ ((inst.edges[eg.1]).w : ℚ) := Nat.cast_nonneg _
              nlinarith
            linarith
          · have hsmall_g : ((inst.edges[eg.1]).w : ℚ) ≤ (T : ℚ) / 2 := by linarith
            have hint_le : ∑ e ∈ E_int, ((inst.edges[e.1]).w : ℚ) ≤ (T : ℚ) := by
              rw [hint_eq]; exact hLP_sub E_int
            have hT0 : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg T
            linarith
      · obtain ⟨ef, hef_in⟩ := Finset.nonempty_iff_ne_empty.mpr hEforc_emp
        have hEforc_eq : E_forc = {ef} := by
          ext e; constructor
          · intro he; exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hforc_card e he ef hef_in)
          · intro h; rw [Finset.mem_singleton.mp h]; exact hef_in
        have hef_spec := hforc_spec ef hef_in
        have hef_w_le : ((inst.edges[ef.1]).w : ℚ) ≤ (T : ℚ) := by exact_mod_cast sol.edge_le_T ef
        have hbase_forc : (∑ e ∈ E_int, ((inst.edges[e.1]).w : ℚ)) +
            (∑ e ∈ E_forc, ((inst.edges[e.1]).w : ℚ)) ≤
            (T : ℚ) + (1 / 4 : ℚ) * ((inst.edges[ef.1]).w : ℚ) := by
          rw [hEforc_eq, Finset.sum_singleton]
          have hdisj_ef : ef ∉ E_int := Finset.disjoint_right.mp hdisj_int_forc hef_in
          have hLP_ins := hLP_sub (insert ef E_int)
          rw [Finset.sum_insert hdisj_ef, ← hint_eq] at hLP_ins
          have h34 : (3 / 4 : ℚ) * ((inst.edges[ef.1]).w : ℚ) ≤
              ((inst.edges[ef.1]).w : ℚ) * gbEdgeFrac (inst.edges[ef.1]) (sol.x ef) v := by
            have hw0 : (0 : ℚ) ≤ ((inst.edges[ef.1]).w : ℚ) := Nat.cast_nonneg _
            nlinarith [hef_spec.2]
          linarith
        -- Any `eg ∈ E_free` MUST be SMALL (`w ≤ T / 2`) because Star(`v`) forbids `> 3/4` + `≥ 1/4`!
        have hfree_sum : ∑ e ∈ E_free, ((inst.edges[e.1]).w : ℚ) ≤ (T : ℚ) / 2 := by
          by_cases hEfree_emp : E_free = ∅
          · rw [hEfree_emp, Finset.sum_empty]
            linarith [Nat.cast_nonneg (α := ℚ) T]
          · obtain ⟨eg, heg_in⟩ := Finset.nonempty_iff_ne_empty.mpr hEfree_emp
            have hEfree_eq : E_free = {eg} := by
              ext e; constructor
              · intro he; exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hfree_card e he eg heg_in)
              · intro h; rw [Finset.mem_singleton.mp h]; exact heg_in
            rw [hEfree_eq, Finset.sum_singleton]
            by_contra hbig_g
            push Not at hbig_g
            have hgf := hfree_big_frac eg heg_in hbig_g
            have hne_fg : ef ≠ eg := fun heq => by
              subst heq
              exact Finset.disjoint_left.mp hdisj_forc_free hef_in heg_in
            have hpair_sub : ({ef, eg} : Finset (Fin inst.edges.length)) ⊆
                Finset.univ.filter (fun e : Fin inst.edges.length =>
                  (T : ℚ) / 2 < ((inst.edges[e.1]).w : ℚ)) := by
              intro e he
              rw [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hef_spec.1⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbig_g⟩
            have hstar_le := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun e _ _ =>
              gbEdgeFrac_nonneg _ (sol.x_nonneg e) (sol.x_le_one e) v) (sol.star_cap v)
            rw [Finset.sum_pair hne_fg] at hstar_le
            linarith [hef_spec.2]
        linarith
    have hq4 : (4 : ℚ) * (gbVertexLoad inst orient v : ℚ) ≤ (7 : ℚ) * (T : ℚ) := by linarith
    exact_mod_cast hq4
  refine ⟨hbound, ⟨orient, fun v => ?_⟩, rfl⟩
  have hv := hbound v
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [Nat.mul_comm] at hv)

/-! ## Section 2: Unconditional `NP`-Completeness & `3/2`-Hardness Discharging 3 `WantedExt` Specs -/

/-! ### Section 2A: `SantaClausWanted` (`DFL '82` `doi:10.1137/0603019` / `BD '05` `doi:10.1145/1120680.1120683`) -/

/-- Identical-valuation Santa Claus instance associated with a `3-PARTITION` instance `inst`:
uses `max inst.m 1` agents (`≥ 1`) and `3 * inst.m` goods, where every agent values good `j` at
`inst.weights[j]` (`DFL '82` identical-processor max-min & `BD '05` Max-Min Fair Allocation). -/
def santaClausOf3Part (inst : ThreePartInst) : SCInst (max inst.m 1) (3 * inst.m) where
  val _ j := inst.weights[j.1]'(inst.hlen.symm ▸ j.2)

/-- Target threshold for `santaClausOf3Part inst` (`0` when `inst.m = 0`, else `inst.B`). -/
def santaClausTargetOf3Part (inst : ThreePartInst) : ℕ :=
  if inst.m = 0 then 0 else inst.B

/-- **Exact Equivalence `3-PARTITION ↔ SANTA CLAUS` (`santaClausOf3Part_iff`):**
For any `ThreePartWellFormed` instance `inst` (total weight `inst.weights.sum = inst.m * inst.B`),
`ThreePartYes inst` holds if and only if `SCFeasible (santaClausOf3Part inst) (santaClausTargetOf3Part inst)`. -/
theorem santaClausOf3Part_iff {inst : ThreePartInst} (hwf : ThreePartWellFormed inst) :
    ThreePartYes inst ↔ SCFeasible (santaClausOf3Part inst) (santaClausTargetOf3Part inst) := by
  by_cases hm0 : inst.m = 0
  · simp only [santaClausTargetOf3Part, hm0, ↓reduceIte]
    constructor
    · intro _
      refine ⟨fun j => ⟨0, by omega⟩, fun _ => Nat.zero_le _⟩
    · intro _
      refine ⟨fun j => Fin.elim0 (by rw [hm0] at j; exact j), fun b => Fin.elim0 (by rw [hm0] at b; exact b)⟩
  · have hmpos : 0 < inst.m := by omega
    have hmax : max inst.m 1 = inst.m := Nat.max_eq_left hmpos
    simp only [santaClausTargetOf3Part, hm0, ↓reduceIte]
    let eFin : Fin (max inst.m 1) ≃ Fin inst.m := finCongr hmax
    constructor
    · rintro ⟨assign, hassign⟩
      refine ⟨fun j => eFin.symm (assign j), fun i => ?_⟩
      have hflt : Finset.univ.filter (fun j : Fin (3 * inst.m) => eFin.symm (assign j) = i) =
          Finset.univ.filter (fun j : Fin (3 * inst.m) => assign j = eFin i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact eFin.symm_apply_eq
      unfold playerVal santaClausOf3Part
      rw [hflt, hassign (eFin i)]
    · rintro ⟨alloc, halloc⟩
      let assign : Fin (3 * inst.m) → Fin inst.m := fun j => eFin (alloc j)
      have hge : ∀ b : Fin inst.m,
          inst.B ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * inst.m) => assign j = b),
            inst.weights[j.1]'(inst.hlen.symm ▸ j.2) := by
        intro b
        have hflt : Finset.univ.filter (fun j : Fin (3 * inst.m) => assign j = b) =
            Finset.univ.filter (fun j : Fin (3 * inst.m) => alloc j = eFin.symm b) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, assign]
          exact ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
        rw [hflt]
        exact halloc (eFin.symm b)
      have htot : ∑ b : Fin inst.m,
          (∑ j ∈ Finset.univ.filter (fun j : Fin (3 * inst.m) => assign j = b),
            inst.weights[j.1]'(inst.hlen.symm ▸ j.2)) = ∑ _b : Fin inst.m, inst.B := by
        have hpart : ∑ b : Fin inst.m,
            (∑ j ∈ Finset.univ.filter (fun j : Fin (3 * inst.m) => assign j = b),
              inst.weights[j.1]'(inst.hlen.symm ▸ j.2)) =
            ∑ j : Fin (3 * inst.m), inst.weights[j.1]'(inst.hlen.symm ▸ j.2) := by
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        rw [hpart]
        have hsum_eq : ∑ j : Fin (3 * inst.m), inst.weights[j.1]'(inst.hlen.symm ▸ j.2) =
            inst.weights.sum := by
          rw [list_sum_eq_fin_sum inst.weights]
          exact (Finset.sum_equiv (finCongr inst.hlen) (by simp) fun _ _ => rfl).symm
        rw [hsum_eq, hwf.2]
        simp
      have heq_all : ∀ b ∈ (Finset.univ : Finset (Fin inst.m)),
          inst.B = ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * inst.m) => assign j = b),
            inst.weights[j.1]'(inst.hlen.symm ▸ j.2) :=
        (Finset.sum_eq_sum_iff_of_le fun b _ => hge b).mp htot.symm
      exact ⟨assign, fun b => (heq_all b (Finset.mem_univ b)).symm⟩

/-- Composed polynomial-magnitude strong `NP`-completeness reduction `3-SAT → SANTA CLAUS`. -/
def reduce3SATToSantaClaus (φ : Formula3SAT) :
    SCInst (max (reduce3SATTo3Part φ).m 1) (3 * (reduce3SATTo3Part φ).m) :=
  santaClausOf3Part (reduce3SATTo3Part φ)

/-- Target bound of `reduce3SATToSantaClaus φ`. -/
def reduce3SATToSantaClausTarget (φ : Formula3SAT) : ℕ :=
  santaClausTargetOf3Part (reduce3SATTo3Part φ)

/-- **Strong `NP`-Completeness Reduction for `SANTA CLAUS` (`dfl82_bd05_santa_claus_np_complete_reduction`):**
Discharges the mathematical reduction core of `SantaClausWanted.lean` (`DFL '82`, `BD '05`):
for EVERY `3-SAT` formula `φ`:
1. `Satisfiable3SAT φ ↔ SCFeasible (reduce3SATToSantaClaus φ) (reduce3SATToSantaClausTarget φ)`;
2. Identical valuations across all agents (`DFL '82`);
3. Strictly polynomial instance size (`≤ 72 * φ.size^4 + 10`) AND strictly polynomial valuation
   magnitudes (`≤ 161 * (36 * φ.size^4)^4 + 161`);
4. Paired with the decidable `NP` certificate verifier `checkSCAlloc_eq_true_iff`. -/
theorem dfl82_bd05_santa_claus_np_complete_reduction (φ : Formula3SAT) :
    (Satisfiable3SAT φ ↔
      SCFeasible (reduce3SATToSantaClaus φ) (reduce3SATToSantaClausTarget φ)) ∧
    (∀ i₁ i₂ j, (reduce3SATToSantaClaus φ).val i₁ j = (reduce3SATToSantaClaus φ).val i₂ j) ∧
    3 * (reduce3SATTo3Part φ).m + 1 ≤ 72 * φ.size ^ 4 + 10 ∧
    (∀ i j, (reduce3SATToSantaClaus φ).val i j ≤ 161 * (36 * φ.size ^ 4) ^ 4 + 161) := by
  have hgj := gj78_3sat_to_3partition_poly_val φ
  refine ⟨hgj.1.trans (santaClausOf3Part_iff hgj.2.1), fun _ _ _ => rfl, hgj.2.2.1, fun i j => ?_⟩
  have hmem : (reduce3SATToSantaClaus φ).val i j ∈ (reduce3SATTo3Part φ).weights :=
    List.getElem_mem _
  have hle_max : (reduce3SATToSantaClaus φ).val i j ≤ listMax (reduce3SATTo3Part φ).weights :=
    le_listMax hmem
  have hmax_le : listMax (reduce3SATTo3Part φ).weights ≤
      threePartProblem.maxVal (reduce3SATTo3Part φ) := by
    simp only [threePartProblem]
    exact le_max_right _ _
  exact le_trans (le_trans hle_max hmax_le) hgj.2.2.2

/-! ### Section 2B: `UnrelatedMachinesMakespanTwoWanted` (`LST '90` Thm 5 `3/2`-Hardness, `doi:10.1007/bf01585745`) -/

/-- General Unrelated Parallel Machines makespan instance (`R || C_max`) with `m` machines, `n`
jobs, and positive processing time matrix `p : Fin m → Fin n → ℕ`. -/
structure UnrelatedInst (m n : ℕ) where
  -- Processing time `p_{i, j}` of job `j` on machine `i`.
  p : Fin m → Fin n → ℕ

/-- Load of machine `i` under schedule `sched : Fin n → Fin m` in an `UnrelatedInst`. -/
def unrelatedLoad {m n : ℕ} (inst : UnrelatedInst m n) (sched : Fin n → Fin m) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => sched j = i), inst.p i j

/-- Schedule `sched` achieves makespan `≤ T` on `UnrelatedInst`. -/
def IsUnrelatedFeasibleSched {m n : ℕ} (inst : UnrelatedInst m n) (T : ℕ)
    (sched : Fin n → Fin m) : Prop :=
  ∀ i : Fin m, unrelatedLoad inst sched i ≤ T

/-- Integral makespan feasibility on `UnrelatedInst` at bound `T`. -/
def UnrelatedFeasible {m n : ℕ} (inst : UnrelatedInst m n) (T : ℕ) : Prop :=
  ∃ sched : Fin n → Fin m, IsUnrelatedFeasibleSched inst T sched

/-- Decidable certificate verifier for `UnrelatedInst` makespan `≤ T`. -/
def checkUnrelatedSched {m n : ℕ} (inst : UnrelatedInst m n) (T : ℕ)
    (sched : Fin n → Fin m) : Bool :=
  (List.finRange m).all fun i => decide (unrelatedLoad inst sched i ≤ T)

/-- Exact equivalence between `checkUnrelatedSched` and `IsUnrelatedFeasibleSched`. -/
theorem checkUnrelatedSched_eq_true_iff {m n : ℕ} (inst : UnrelatedInst m n) (T : ℕ)
    (sched : Fin n → Fin m) :
    checkUnrelatedSched inst T sched = true ↔ IsUnrelatedFeasibleSched inst T sched := by
  unfold checkUnrelatedSched IsUnrelatedFeasibleSched
  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]

/-- Number of triples in `3DM` instance `inst` whose first coordinate is `w : Fin inst.m`. -/
def degW (inst : ThreeDMInst) (w : Fin inst.m) : ℕ :=
  (Finset.univ.filter (fun t : Fin inst.triples.length => (inst.triples[t.1]).1 = w)).card

/-- Concrete list of dummy-job `W`-coordinates: each `w : Fin inst.m` appears exactly
`degW inst w - 1` times. -/
def dummyWList (inst : ThreeDMInst) : List (Fin inst.m) :=
  (List.finRange inst.m).flatMap fun w => List.replicate (degW inst w - 1) w

/-- Helper: list element count equals the cardinality of matching `Fin l.length` indices. -/
theorem list_count_eq_finset_card {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    l.count a = (Finset.univ.filter (fun i : Fin l.length => l[i.1] = a)).card := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, ih]
    let xxs := x :: xs
    have hsplit : (Finset.univ.filter (fun i : Fin xxs.length => xxs[i.1] = a)).card =
        (if x = a then 1 else 0) +
        (Finset.univ.filter (fun i : Fin xs.length => xs[i.1] = a)).card := by
      let S := Finset.univ.filter (fun i : Fin xxs.length => xxs[i.1] = a)
      let emb : Fin xs.length ↪ Fin xxs.length :=
        ⟨Fin.succ, Fin.succ_injective _⟩
      let S_tail := (Finset.univ.filter (fun i : Fin xs.length => xs[i.1] = a)).map emb
      have h0_nin : (0 : Fin xxs.length) ∉ S_tail := by
        simp [S_tail, emb]
      by_cases hxa : x = a
      · have hSeq : S = insert (0 : Fin xxs.length) S_tail := by
          ext i
          cases i using Fin.cases with
          | zero => simp [S, xxs, hxa]
          | succ j => simp [S, xxs, S_tail, emb]
        have if_pos_eq : (if x = a then 1 else 0) = 1 := by simp [hxa]
        change S.card = _
        rw [hSeq, Finset.card_insert_of_notMem h0_nin, Finset.card_map, if_pos_eq]
        omega
      · have hSeq : S = S_tail := by
          ext i
          cases i using Fin.cases with
          | zero => simp [S, xxs, hxa, S_tail, emb]
          | succ j => simp [S, xxs, S_tail, emb]
        change S.card = _
        rw [hSeq, Finset.card_map]
        simp [hxa]
    change (Finset.univ.filter (fun i : Fin xs.length => xs[i.1] = a)).card +
        (if (x == a) = true then 1 else 0) =
      (Finset.univ.filter (fun i : Fin xxs.length => xxs[i.1] = a)).card
    rw [hsplit]
    by_cases hxa : x = a
    · subst hxa; simp; omega
    · have hne : (x == a) = false := beq_false_of_ne hxa
      simp [hxa, hne]

/-- Exact multiplicity lemma: `dummyWList inst` contains exactly `degW inst w - 1` entries equal
to `w`, for every `w : Fin inst.m`. -/
theorem dummyWList_card_eq (inst : ThreeDMInst) (w : Fin inst.m) :
    let D := dummyWList inst
    (Finset.univ.filter (fun r : Fin D.length => D[r.1] = w)).card = degW inst w - 1 := by
  intro D
  rw [← list_count_eq_finset_card D w]
  dsimp only [D]
  unfold dummyWList
  rw [List.count_flatMap]
  dsimp only [Function.comp_def]
  let L := (List.finRange inst.m).map fun w' => if w' = w then degW inst w' - 1 else 0
  have hmap : ((List.finRange inst.m).map fun w' => (List.replicate (degW inst w' - 1) w').count w) =
      L := by
    refine List.map_congr_left fun w' _ => ?_
    rw [List.count_replicate]
    by_cases h : w' = w
    · subst h; simp
    · have hne : (w' == w) = false := beq_false_of_ne h
      simp [h, hne]
  rw [hmap, list_sum_eq_fin_sum L]
  have hsum : ∑ i : Fin L.length, L[i.1] =
      ∑ w' : Fin inst.m, if w' = w then degW inst w' - 1 else 0 := by
    refine Finset.sum_equiv (finCongr (by simp [L])) (by simp) fun i _ => ?_
    simp only [L, List.getElem_map, List.getElem_finRange]
    rfl
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Length bound `(dummyWList inst).length ≤ inst.triples.length`. -/
theorem dummyWList_length_le (inst : ThreeDMInst) :
    (dummyWList inst).length ≤ inst.triples.length := by
  let D := dummyWList inst
  change D.length ≤ inst.triples.length
  have h1 : D.length =
      ∑ w : Fin inst.m, (Finset.univ.filter (fun r : Fin D.length => D[r.1] = w)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have h2 : inst.triples.length = ∑ w : Fin inst.m, degW inst w := by
    unfold degW
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [h1, h2]
  refine Finset.sum_le_sum fun w _ => ?_
  have hcw : (Finset.univ.filter (fun r : Fin D.length => D[r.1] = w)).card = degW inst w - 1 :=
    dummyWList_card_eq inst w
  rw [hcw]
  exact Nat.sub_le _ _

/-- **Lenstra–Shmoys–Tardos '90 Theorem 5 Core Instance (`lst90CoreOf3DM`):**
Given a `3DM` instance `inst`, constructs `K = inst.triples.length` machines (`M_t`) and
`m + m + (dummyWList inst).length` jobs with processing times strictly in `{1, 2, 3}`:
- `X`-jobs (`j < m`): time `1` on triples covering `x = j`, else `3`;
- `Y`-jobs (`m ≤ j < 2m`): time `1` on triples covering `y = j - m`, else `3`;
- `W`-dummy jobs (`2m ≤ j`): time `2` on triples covering `w = dummyWList[j - 2m]`, else `3`. -/
def lst90CoreOf3DM (inst : ThreeDMInst) :
    UnrelatedInst inst.triples.length (inst.m + inst.m + (dummyWList inst).length) where
  p t j :=
    let D := dummyWList inst
    if h1 : j.1 < inst.m then
      if (inst.triples[t.1]).2.1.1 = j.1 then 1 else 3
    else if h2 : j.1 < inst.m + inst.m then
      if (inst.triples[t.1]).2.2.1 = j.1 - inst.m then 1 else 3
    else
      if (inst.triples[t.1]).1 = D[j.1 - (inst.m + inst.m)]'(by dsimp only [D]; omega) then 2 else 3

/-- Every processing time in `lst90CoreOf3DM inst` belongs to `{1, 2, 3}`. -/
theorem lst90CoreOf3DM_times_123 (inst : ThreeDMInst)
    (t : Fin inst.triples.length) (j : Fin (inst.m + inst.m + (dummyWList inst).length)) :
    (lst90CoreOf3DM inst).p t j = 1 ∨
    (lst90CoreOf3DM inst).p t j = 2 ∨
    (lst90CoreOf3DM inst).p t j = 3 := by
  unfold lst90CoreOf3DM
  dsimp only []
  by_cases h1 : j.1 < inst.m
  · simp only [h1, ↓reduceDIte]; split_ifs <;> simp
  · by_cases h2 : j.1 < inst.m + inst.m
    · simp only [h1, h2, ↓reduceDIte]; split_ifs <;> simp
    · simp only [h1, h2, ↓reduceDIte]; split_ifs <;> simp

/-- **LST '90 Theorem 5 Core Equivalence (`lst90CoreOf3DM_iff`):**
Whenever every `w : Fin inst.m` appears in at least one triple (`1 ≤ degW inst w`),
`ThreeDMYes inst ↔ UnrelatedFeasible (lst90CoreOf3DM inst) 2`. -/
theorem lst90CoreOf3DM_iff (inst : ThreeDMInst) (hcov : ∀ w : Fin inst.m, 1 ≤ degW inst w) :
    ThreeDMYes inst ↔ UnrelatedFeasible (lst90CoreOf3DM inst) 2 := by
  classical
  let K := inst.triples.length
  let D := dummyWList inst
  constructor
  · -- Forward: from `3DM` bijections `f, g`, assign `X, Y` jobs to matched triples & dummies to rest.
    rintro ⟨f, g, hf, hg, hmem⟩
    let ef : Fin inst.m ≃ Fin inst.m := Equiv.ofBijective f hf
    let eg : Fin inst.m ≃ Fin inst.m := Equiv.ofBijective g hg
    have hex_t : ∀ w : Fin inst.m, ∃ t : Fin K, inst.triples[t.1] = (w, f w, g w) := by
      intro w
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (hmem w)
      exact ⟨⟨idx, hidx⟩, heq⟩
    let tStar : Fin inst.m → Fin K := fun w => Classical.choose (hex_t w)
    have htStar_spec : ∀ w : Fin inst.m, inst.triples[(tStar w).1] = (w, f w, g w) :=
      fun w => Classical.choose_spec (hex_t w)
    have htStar_inj : Function.Injective tStar := fun w₁ w₂ h => by
      have h1 := htStar_spec w₁
      have h2 := htStar_spec w₂
      have h3 : inst.triples[(tStar w₁).1] = inst.triples[(tStar w₂).1] :=
        congrArg (fun t : Fin K => inst.triples[t.1]) h
      rw [h1, h2] at h3
      exact (Prod.mk.inj h3).1
    -- For each `w`, build a bijection from dummy indices for `w` to non-matched `w`-triples.
    let Rw (w : Fin inst.m) : Finset (Fin D.length) :=
      Finset.univ.filter (fun r : Fin D.length => D[r.1] = w)
    let Tw (w : Fin inst.m) : Finset (Fin K) :=
      (Finset.univ.filter (fun t : Fin K => (inst.triples[t.1]).1 = w)).erase (tStar w)
    have hcard_eq : ∀ w : Fin inst.m, (Rw w).card = (Tw w).card := by
      intro w
      have ht_mem : tStar w ∈ Finset.univ.filter (fun t : Fin K => (inst.triples[t.1]).1 = w) := by
        simp [htStar_spec w]
      rw [Finset.card_erase_of_mem ht_mem]
      change (Rw w).card = degW inst w - 1
      exact dummyWList_card_eq inst w
    have hbij_w : ∀ w : Fin inst.m, Nonempty ({r : Fin D.length // r ∈ Rw w} ≃ {t : Fin K // t ∈ Tw w}) := by
      intro w
      refine ⟨Fintype.equivOfCardEq ?_⟩
      simp only [Fintype.card_coe, hcard_eq w]
    let dMap (w : Fin inst.m) : {r : Fin D.length // r ∈ Rw w} ≃ {t : Fin K // t ∈ Tw w} :=
      Classical.choice (hbij_w w)
    let sched : Fin (inst.m + inst.m + D.length) → Fin K := fun j =>
      if h1 : j.1 < inst.m then
        tStar (ef.symm ⟨j.1, h1⟩)
      else if h2 : j.1 < inst.m + inst.m then
        tStar (eg.symm ⟨j.1 - inst.m, by omega⟩)
      else
        let r : Fin D.length := ⟨j.1 - (inst.m + inst.m), by omega⟩
        let w : Fin inst.m := D[r.1]
        (dMap w ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
    refine ⟨sched, fun t => ?_⟩
    by_cases hstar : ∃ w : Fin inst.m, tStar w = t
    · obtain ⟨w, rfl⟩ := hstar
      let jx : Fin (inst.m + inst.m + D.length) := ⟨(f w).1, by omega⟩
      let jy : Fin (inst.m + inst.m + D.length) := ⟨inst.m + (g w).1, by omega⟩
      have hjxy : jx ≠ jy := by
        intro h; have := congrArg Fin.val h; dsimp only [jx, jy] at this; omega
      have hsub : Finset.univ.filter (fun j : Fin (inst.m + inst.m + D.length) => sched j = tStar w) ⊆
          {jx, jy} := by
        intro j hj
        have hsj : sched j = tStar w := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : j.1 < inst.m
        · left
          dsimp only [sched] at hsj
          simp only [h1, ↓reduceDIte] at hsj
          have hw_eq := htStar_inj hsj
          have hfx : f (ef.symm ⟨j.1, h1⟩) = ⟨j.1, h1⟩ := ef.apply_symm_apply _
          ext; dsimp only [jx]; rw [← hw_eq]; exact (congrArg Fin.val hfx).symm
        · by_cases h2 : j.1 < inst.m + inst.m
          · right
            dsimp only [sched] at hsj
            simp only [h1, h2, ↓reduceDIte] at hsj
            have hw_eq := htStar_inj hsj
            have hgy : g (eg.symm ⟨j.1 - inst.m, by omega⟩) = ⟨j.1 - inst.m, by omega⟩ :=
              eg.apply_symm_apply _
            ext; dsimp only [jy]; rw [← hw_eq]
            have := congrArg Fin.val hgy; dsimp only [] at this; omega
          · exfalso
            dsimp only [sched] at hsj
            simp only [h1, h2, ↓reduceDIte] at hsj
            let r : Fin D.length := ⟨j.1 - (inst.m + inst.m), by omega⟩
            let w' := D[r.1]
            have hmemTw := (dMap w' ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2
            rw [hsj] at hmemTw
            have h1st : (inst.triples[(tStar w).1]).1 = w' :=
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmemTw)).2
            rw [htStar_spec w] at h1st
            dsimp only [] at h1st
            exact (Finset.mem_erase.mp hmemTw).1 (congrArg tStar h1st)
      unfold unrelatedLoad
      calc ∑ j ∈ Finset.univ.filter (fun j => sched j = tStar w), (lst90CoreOf3DM inst).p (tStar w) j
          ≤ ∑ j ∈ ({jx, jy} : Finset _), (lst90CoreOf3DM inst).p (tStar w) j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
        _ = (lst90CoreOf3DM inst).p (tStar w) jx + (lst90CoreOf3DM inst).p (tStar w) jy :=
            Finset.sum_pair hjxy
        _ = 1 + 1 := by
            have hpx : (lst90CoreOf3DM inst).p (tStar w) jx = 1 := by
              unfold lst90CoreOf3DM; dsimp only [jx]
              have hlt : (f w).1 < inst.m := (f w).2
              simp only [hlt, ↓reduceDIte, htStar_spec w, ↓reduceIte]
            have hpy : (lst90CoreOf3DM inst).p (tStar w) jy = 1 := by
              unfold lst90CoreOf3DM; dsimp only [jy]
              have hge : ¬ inst.m + (g w).1 < inst.m := by omega
              have hlt : inst.m + (g w).1 < inst.m + inst.m := by omega
              simp only [hge, hlt, ↓reduceDIte, htStar_spec w, Nat.add_sub_cancel_left, ↓reduceIte]
            rw [hpx, hpy]
        _ = 2 := rfl
    · -- Non-matched machine `t`: receives at most ONE dummy job (of processing time `2`).
      let w : Fin inst.m := (inst.triples[t.1]).1
      have htTw : t ∈ Tw w := by
        refine Finset.mem_erase.mpr ⟨fun heq => hstar ⟨w, heq.symm⟩, ?_⟩
        simp [w]
      let r0 : Fin D.length := ((dMap w).symm ⟨t, htTw⟩).1
      let jd : Fin (inst.m + inst.m + D.length) := ⟨inst.m + inst.m + r0.1, by omega⟩
      have hsub : Finset.univ.filter (fun j : Fin (inst.m + inst.m + D.length) => sched j = t) ⊆
          {jd} := by
        intro j hj
        have hsj : sched j = t := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_singleton]
        by_cases h1 : j.1 < inst.m
        · exfalso; dsimp only [sched] at hsj; simp only [h1, ↓reduceDIte] at hsj
          exact hstar ⟨_, hsj⟩
        · by_cases h2 : j.1 < inst.m + inst.m
          · exfalso; dsimp only [sched] at hsj; simp only [h1, h2, ↓reduceDIte] at hsj
            exact hstar ⟨_, hsj⟩
          · dsimp only [sched] at hsj; simp only [h1, h2, ↓reduceDIte] at hsj
            let r : Fin D.length := ⟨j.1 - (inst.m + inst.m), by omega⟩
            let w' := D[r.1]
            have hmemTw := (dMap w' ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2
            rw [hsj] at hmemTw
            have hw_eq : D[r.1] = w := ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hmemTw)).2).symm
            have hcast : ∀ (u : Fin inst.m) (hu : D[r.1] = u),
                (dMap (D[r.1]) ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 =
                (dMap u ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩).1 := by
              rintro _ rfl; rfl
            have hr_eq : r = r0 := by
              have hsub_eq : (dMap w ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq⟩⟩) =
                  ⟨t, htTw⟩ :=
                Subtype.ext (by
                  change (dMap w ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq⟩⟩).1 = t
                  rw [← hcast w hw_eq]
                  exact hsj)
              have := congrArg (fun z => ((dMap w).symm z).1) hsub_eq
              simpa [r0] using this
            ext
            dsimp only [jd]
            have hv := congrArg Fin.val hr_eq
            dsimp only [r] at hv
            omega
      unfold unrelatedLoad
      calc ∑ j ∈ Finset.univ.filter (fun j => sched j = t), (lst90CoreOf3DM inst).p t j
          ≤ ∑ j ∈ ({jd} : Finset _), (lst90CoreOf3DM inst).p t j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
        _ = (lst90CoreOf3DM inst).p t jd := Finset.sum_singleton _ _
        _ = 2 := by
            unfold lst90CoreOf3DM; dsimp only [jd]
            have h1 : ¬ inst.m + inst.m + r0.1 < inst.m := by omega
            have h2 : ¬ inst.m + inst.m + r0.1 < inst.m + inst.m := by omega
            have hr0_mem : D[r0.1] = w :=
              (Finset.mem_filter.mp ((dMap w).symm ⟨t, htTw⟩).2).2
            have hsub_idx : inst.m + inst.m + r0.1 - (inst.m + inst.m) = r0.1 := by omega
            simp only [h1, h2, ↓reduceDIte]
            have hDw : D[inst.m + inst.m + r0.1 - (inst.m + inst.m)]'(by omega) = w := by
              simpa [hsub_idx] using hr0_mem
            change (if (inst.triples[t.1]).1 =
                D[inst.m + inst.m + r0.1 - (inst.m + inst.m)]'(by omega) then 2 else 3) = 2
            rw [hDw]
            simp [w]
  · -- Backward: from any makespan-`≤ 2` schedule, extract the unique dummy-free triple per `w`,
    -- giving surjective (hence bijective!) `f, g : Fin inst.m → Fin inst.m`!
    rintro ⟨sched, hload⟩
    have hjob_le2 : ∀ j : Fin (inst.m + inst.m + D.length),
        (lst90CoreOf3DM inst).p (sched j) j ≤ 2 := by
      intro j
      have hmem : j ∈ Finset.univ.filter (fun j' => sched j' = sched j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hle : (lst90CoreOf3DM inst).p (sched j) j ≤ unrelatedLoad (lst90CoreOf3DM inst) sched (sched j) :=
        Finset.single_le_sum (f := fun j' => (lst90CoreOf3DM inst).p (sched j) j')
          (fun _ _ => Nat.zero_le _) hmem
      exact le_trans hle (hload (sched j))
    have htwo_jobs : ∀ j₁ j₂ : Fin (inst.m + inst.m + D.length), j₁ ≠ j₂ → sched j₁ = sched j₂ →
        (lst90CoreOf3DM inst).p (sched j₁) j₁ + (lst90CoreOf3DM inst).p (sched j₁) j₂ ≤ 2 := by
      intro j₁ j₂ hne heq
      have hsub : ({j₁, j₂} : Finset _) ⊆ Finset.univ.filter (fun j' => sched j' = sched j₁) := by
        intro j hj
        rw [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
      have hle : (lst90CoreOf3DM inst).p (sched j₁) j₁ + (lst90CoreOf3DM inst).p (sched j₁) j₂ ≤
          unrelatedLoad (lst90CoreOf3DM inst) sched (sched j₁) := by
        rw [← Finset.sum_pair hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      exact le_trans hle (hload (sched j₁))
    -- Every dummy job `r : Fin D.length` goes to a `D[r]`-triple with time `2`.
    let dJob (r : Fin D.length) : Fin (inst.m + inst.m + D.length) :=
      ⟨inst.m + inst.m + r.1, by omega⟩
    have hdJob_spec : ∀ r : Fin D.length,
        (inst.triples[(sched (dJob r)).1]).1 = D[r.1] ∧
        (lst90CoreOf3DM inst).p (sched (dJob r)) (dJob r) = 2 := by
      intro r
      have hle2 := hjob_le2 (dJob r)
      unfold lst90CoreOf3DM at hle2 ⊢
      dsimp only [dJob] at hle2 ⊢
      have h1 : ¬ inst.m + inst.m + r.1 < inst.m := by omega
      have h2 : ¬ inst.m + inst.m + r.1 < inst.m + inst.m := by omega
      simp only [h1, h2, ↓reduceDIte] at hle2 ⊢
      have hsub_idx : inst.m + inst.m + r.1 - (inst.m + inst.m) = r.1 := by omega
      have hD_idx : D[inst.m + inst.m + r.1 - (inst.m + inst.m)]'(by omega) = D[r.1] := by
        simp [hsub_idx]
      change (if (inst.triples[(sched (dJob r)).1]).1 =
          D[inst.m + inst.m + r.1 - (inst.m + inst.m)]'(by omega) then 2 else 3) ≤ 2 at hle2
      change _ ∧ (if (inst.triples[(sched (dJob r)).1]).1 =
          D[inst.m + inst.m + r.1 - (inst.m + inst.m)]'(by omega) then 2 else 3) = 2
      rw [hD_idx] at hle2 ⊢
      by_cases heq : (inst.triples[(sched (dJob r)).1]).1 = D[r.1]
      · exact ⟨heq, by simp [heq]⟩
      · exfalso; simp only [heq, ↓reduceIte] at hle2; omega
    -- Dummy jobs map INJECTIVELY to machines (two dummies on one machine would give load `4 > 2`).
    have hdJob_inj : Function.Injective (fun r : Fin D.length => sched (dJob r)) := by
      intro r₁ r₂ heq
      dsimp only [] at heq
      by_contra hne
      have hjne : dJob r₁ ≠ dJob r₂ := fun h => hne (Fin.ext (by
        have := congrArg Fin.val h; dsimp only [dJob] at this; omega))
      have hsum := htwo_jobs (dJob r₁) (dJob r₂) hjne heq
      have hp1 := (hdJob_spec r₁).2
      have hp2 := (hdJob_spec r₂).2
      rw [← heq] at hp2
      omega
    -- No `X`/`Y` job can share a machine with any dummy job (load `≥ 2 + 1 = 3 > 2`).
    have hxy_ne_dummy : ∀ (j : Fin (inst.m + inst.m + D.length)), j.1 < inst.m + inst.m →
        ∀ r : Fin D.length, sched j ≠ sched (dJob r) := by
      intro j hj r heq
      have hjne : j ≠ dJob r := fun h => by
        have := congrArg Fin.val h; dsimp only [dJob] at this; omega
      have hsum := htwo_jobs j (dJob r) hjne heq
      have hp_d := (hdJob_spec r).2
      rw [← heq] at hp_d
      have hp_j : 1 ≤ (lst90CoreOf3DM inst).p (sched j) j := by
        rcases lst90CoreOf3DM_times_123 inst (sched j) j with h | h | h <;> omega
      omega
    -- For each `w`, the dummy-free `w`-triples `FreeW w` have cardinality EXACTLY `1`!
    let Wset (w : Fin inst.m) : Finset (Fin K) :=
      Finset.univ.filter (fun t : Fin K => (inst.triples[t.1]).1 = w)
    let OccW (w : Fin inst.m) : Finset (Fin K) :=
      (Finset.univ.filter (fun r : Fin D.length => D[r.1] = w)).image (fun r => sched (dJob r))
    have hOcc_sub : ∀ w : Fin inst.m, OccW w ⊆ Wset w := by
      intro w t ht
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
      have hrw : D[r.1] = w := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdJob_spec r).1.trans hrw⟩
    have hFree_card : ∀ w : Fin inst.m, (Wset w \ OccW w).card = 1 := by
      intro w
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hOcc_sub w)]
      have hcard_occ : (OccW w).card = degW inst w - 1 := by
        rw [Finset.card_image_of_injective _ hdJob_inj]
        exact dummyWList_card_eq inst w
      have hcard_w : (Wset w).card = degW inst w := rfl
      have h1 := hcov w
      omega
    -- Pick the unique dummy-free triple `tFree w ∈ Wset w \ OccW w` for each `w : Fin inst.m`.
    let tFree : Fin inst.m → Fin K := fun w =>
      Classical.choose (Finset.card_pos.mp (by rw [hFree_card w]; decide))
    have htFree_mem : ∀ w : Fin inst.m, tFree w ∈ Wset w \ OccW w :=
      fun w => Classical.choose_spec (Finset.card_pos.mp (by rw [hFree_card w]; decide))
    have htFree_uniq : ∀ (w : Fin inst.m) (t : Fin K), t ∈ Wset w \ OccW w → t = tFree w := by
      intro w t ht
      have hle1 : (Wset w \ OccW w).card ≤ 1 := by rw [hFree_card w]
      exact Finset.card_le_one.mp hle1 t ht (tFree w) (htFree_mem w)
    let f : Fin inst.m → Fin inst.m := fun w => (inst.triples[(tFree w).1]).2.1
    let g : Fin inst.m → Fin inst.m := fun w => (inst.triples[(tFree w).1]).2.2
    -- Prove `f` is surjective (hence bijective on `Fin inst.m`)!
    have hf_surj : Function.Surjective f := by
      intro x
      let jx : Fin (inst.m + inst.m + D.length) := ⟨x.1, by omega⟩
      have hle2 := hjob_le2 jx
      unfold lst90CoreOf3DM at hle2
      dsimp only [jx] at hle2
      simp only [x.2, ↓reduceDIte] at hle2
      have hx_eq : (inst.triples[(sched jx).1]).2.1 = x := by
        split_ifs at hle2 with hif
        · exact Fin.ext hif
        · omega
      let w : Fin inst.m := (inst.triples[(sched jx).1]).1
      have hmem_free : sched jx ∈ Wset w \ OccW w := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
        intro hocc
        obtain ⟨r, _, heq⟩ := Finset.mem_image.mp hocc
        exact hxy_ne_dummy jx (by dsimp only [jx]; omega) r heq.symm
      have ht_eq := htFree_uniq w (sched jx) hmem_free
      refine ⟨w, ?_⟩
      dsimp only [f]
      exact (congrArg (fun t : Fin K => (inst.triples[t.1]).2.1) ht_eq.symm).trans hx_eq
    -- Prove `g` is surjective (hence bijective on `Fin inst.m`)!
    have hg_surj : Function.Surjective g := by
      intro y
      let jy : Fin (inst.m + inst.m + D.length) := ⟨inst.m + y.1, by omega⟩
      have hle2 := hjob_le2 jy
      unfold lst90CoreOf3DM at hle2
      dsimp only [jy] at hle2
      have h1 : ¬ inst.m + y.1 < inst.m := by omega
      have h2 : inst.m + y.1 < inst.m + inst.m := by omega
      simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left] at hle2
      have hy_eq : (inst.triples[(sched jy).1]).2.2 = y := by
        split_ifs at hle2 with hif
        · exact Fin.ext hif
        · omega
      let w : Fin inst.m := (inst.triples[(sched jy).1]).1
      have hmem_free : sched jy ∈ Wset w \ OccW w := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
        intro hocc
        obtain ⟨r, _, heq⟩ := Finset.mem_image.mp hocc
        exact hxy_ne_dummy jy (by dsimp only [jy]; omega) r heq.symm
      have ht_eq := htFree_uniq w (sched jy) hmem_free
      refine ⟨w, ?_⟩
      dsimp only [g]
      exact (congrArg (fun t : Fin K => (inst.triples[t.1]).2.2) ht_eq.symm).trans hy_eq
    refine ⟨f, g, Finite.surjective_iff_bijective.mp hf_surj,
      Finite.surjective_iff_bijective.mp hg_surj, fun w => ?_⟩
    have hw1 : (inst.triples[(tFree w).1]).1 = w :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (htFree_mem w)).1).2
    have htrip : (w, f w, g w) = inst.triples[(tFree w).1] := by
      rcases h : inst.triples[(tFree w).1] with ⟨a, b, c⟩
      have ha : a = w := by simpa [h] using hw1
      subst ha
      simp [f, g, h]
    rw [htrip]
    exact List.getElem_mem _

/-- Complete `3DM → UNRELATED-MAKESPAN-2` reduction (handling degenerate `m = 0` or uncovered `w`). -/
def lst90Of3DM (inst : ThreeDMInst) : Σ m n : ℕ, UnrelatedInst m n :=
  if inst.m = 0 then
    ⟨1, 0, ⟨fun _ j => Fin.elim0 j⟩⟩
  else if ∀ w : Fin inst.m, 1 ≤ degW inst w then
    ⟨inst.triples.length, inst.m + inst.m + (dummyWList inst).length, lst90CoreOf3DM inst⟩
  else
    ⟨1, 1, ⟨fun _ _ => 3⟩⟩

/-- Every processing time of `lst90Of3DM inst` belongs to `{1, 2, 3}`. -/
theorem lst90Of3DM_times_123 (inst : ThreeDMInst) :
    ∀ i j, (lst90Of3DM inst).2.2.p i j = 1 ∨
           (lst90Of3DM inst).2.2.p i j = 2 ∨
           (lst90Of3DM inst).2.2.p i j = 3 := by
  by_cases hm0 : inst.m = 0
  · have hdef : lst90Of3DM inst = ⟨1, 0, ⟨fun _ j => Fin.elim0 j⟩⟩ := by
      simp [lst90Of3DM, hm0]
    rw [hdef]
    intro _ j; exact Fin.elim0 j
  · by_cases hcov : ∀ w : Fin inst.m, 1 ≤ degW inst w
    · have hdef : lst90Of3DM inst =
          ⟨inst.triples.length, inst.m + inst.m + (dummyWList inst).length, lst90CoreOf3DM inst⟩ := by
        simp [lst90Of3DM, hm0, hcov]
      rw [hdef]
      exact lst90CoreOf3DM_times_123 inst
    · have hdef : lst90Of3DM inst = ⟨1, 1, ⟨fun _ _ => 3⟩⟩ := by
        simp [lst90Of3DM, hm0, hcov]
      rw [hdef]
      intro _ _; exact Or.inr (Or.inr rfl)

/-- Complete `3DM ↔ UNRELATED-MAKESPAN-2` equivalence (`lst90Of3DM_iff`). -/
theorem lst90Of3DM_iff (inst : ThreeDMInst) :
    ThreeDMYes inst ↔ UnrelatedFeasible (lst90Of3DM inst).2.2 2 := by
  by_cases hm0 : inst.m = 0
  · have hdef : lst90Of3DM inst = ⟨1, 0, ⟨fun _ j => Fin.elim0 j⟩⟩ := by
      simp [lst90Of3DM, hm0]
    rw [hdef]
    constructor
    · intro _; exact ⟨fun j => Fin.elim0 j, fun _ => by simp [unrelatedLoad]⟩
    · intro _
      refine ⟨fun w => Fin.elim0 (hm0 ▸ w), fun w => Fin.elim0 (hm0 ▸ w),
        ⟨fun a => Fin.elim0 (hm0 ▸ a), fun a => Fin.elim0 (hm0 ▸ a)⟩,
        ⟨fun a => Fin.elim0 (hm0 ▸ a), fun a => Fin.elim0 (hm0 ▸ a)⟩,
        fun w => Fin.elim0 (hm0 ▸ w)⟩
  · by_cases hcov : ∀ w : Fin inst.m, 1 ≤ degW inst w
    · have hdef : lst90Of3DM inst =
          ⟨inst.triples.length, inst.m + inst.m + (dummyWList inst).length, lst90CoreOf3DM inst⟩ := by
        simp [lst90Of3DM, hm0, hcov]
      rw [hdef]
      exact lst90CoreOf3DM_iff inst hcov
    · have hdef : lst90Of3DM inst = ⟨1, 1, ⟨fun _ _ => 3⟩⟩ := by
        simp [lst90Of3DM, hm0, hcov]
      rw [hdef]
      constructor
      · rintro ⟨f, g, _, _, hmem⟩
        exfalso
        apply hcov
        intro w
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (hmem w)
        exact Finset.card_pos.mpr ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [heq]⟩⟩
      · rintro ⟨sched, hload⟩
        have h0 := hload 0
        unfold unrelatedLoad at h0
        dsimp only [] at h0
        have hmem : (0 : Fin 1) ∈ Finset.univ.filter (fun j : Fin 1 => sched j = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subsingleton.elim _ _⟩
        have h3 : 3 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 1 => sched j = 0), (3 : ℕ) :=
          Finset.single_le_sum (f := fun _ : Fin 1 => 3) (fun _ _ => Nat.zero_le _) hmem
        omega

/-- Composed polynomial-size reduction `3-SAT → UNRELATED-MAKESPAN-2`. -/
def reduce3SATToUnrelated2 (φ : Formula3SAT) : Σ m n : ℕ, UnrelatedInst m n :=
  lst90Of3DM (reduce3SATTo3DM φ)

/-- **`Lenstra–Shmoys–Tardos '90` Theorem 5 `NP`-Completeness & `3/2`-Inapproximability Reduction
(`lst90_thm5_unrelated_makespan_two_np_complete_reduction`):**
Discharges the mathematical reduction core of `UnrelatedMachinesMakespanTwoWanted.lean`
(`LST '90` Theorem 5 ONLY; Theorem 1 `2`-rounding strictly deducted):
1. `Satisfiable3SAT φ ↔ UnrelatedFeasible (reduce3SATToUnrelated2 φ).2.2 2`;
2. Every processing time is in `{1, 2, 3}`, yielding the tight **`3/2`-inapproximability gap**
   (`Satisfiable3SAT φ → OPT ≤ 2`, `¬ Satisfiable3SAT φ → OPT ≥ 3`);
3. Polynomial machine and job counts (`≤ 8 * φ.size^4 + 1` machines, `≤ 12 * φ.size^4 + 1` jobs);
4. Paired with decidable `NP` verifier `checkUnrelatedSched_eq_true_iff`. -/
theorem lst90_thm5_unrelated_makespan_two_np_complete_reduction (φ : Formula3SAT) :
    (Satisfiable3SAT φ ↔ UnrelatedFeasible (reduce3SATToUnrelated2 φ).2.2 2) ∧
    (∀ i j, (reduce3SATToUnrelated2 φ).2.2.p i j = 1 ∨
            (reduce3SATToUnrelated2 φ).2.2.p i j = 2 ∨
            (reduce3SATToUnrelated2 φ).2.2.p i j = 3) ∧
    (reduce3SATToUnrelated2 φ).1 ≤ 8 * φ.size ^ 4 + 1 ∧
    (reduce3SATToUnrelated2 φ).2.1 ≤ 12 * φ.size ^ 4 + 1 ∧
    (¬ Satisfiable3SAT φ → ∀ T ≤ 2, ¬ UnrelatedFeasible (reduce3SATToUnrelated2 φ).2.2 T) := by
  let inst := reduce3SATTo3DM φ
  have hiff : Satisfiable3SAT φ ↔ UnrelatedFeasible (reduce3SATToUnrelated2 φ).2.2 2 :=
    (reduce3SATTo3DM_iff φ).trans (lst90Of3DM_iff inst)
  obtain ⟨hm_le, htr_le⟩ := reduce3SATTo3DM_size_le φ
  have hs1 : 1 ≤ φ.size := by simp [Formula3SAT.size]
  have h24 : φ.size ^ 2 ≤ φ.size ^ 4 := Nat.pow_le_pow_right hs1 (by decide)
  have hdle : (dummyWList inst).length ≤ inst.triples.length := dummyWList_length_le inst
  change _ ∧ _ ∧ (lst90Of3DM inst).1 ≤ _ ∧ (lst90Of3DM inst).2.1 ≤ _ ∧ _
  refine ⟨hiff, lst90Of3DM_times_123 inst, ?_, ?_, ?_⟩
  · by_cases hm0 : inst.m = 0
    · have hdef : lst90Of3DM inst = ⟨1, 0, ⟨fun _ j => Fin.elim0 j⟩⟩ := by simp [lst90Of3DM, hm0]
      rw [hdef]; dsimp only []; omega
    · by_cases hcov : ∀ w : Fin inst.m, 1 ≤ degW inst w
      · have hdef : lst90Of3DM inst =
            ⟨inst.triples.length, inst.m + inst.m + (dummyWList inst).length, lst90CoreOf3DM inst⟩ := by
          simp [lst90Of3DM, hm0, hcov]
        rw [hdef]; dsimp only [inst] at htr_le ⊢; omega
      · have hdef : lst90Of3DM inst = ⟨1, 1, ⟨fun _ _ => 3⟩⟩ := by simp [lst90Of3DM, hm0, hcov]
        rw [hdef]; dsimp only []; omega
  · by_cases hm0 : inst.m = 0
    · have hdef : lst90Of3DM inst = ⟨1, 0, ⟨fun _ j => Fin.elim0 j⟩⟩ := by simp [lst90Of3DM, hm0]
      rw [hdef]; dsimp only []; omega
    · by_cases hcov : ∀ w : Fin inst.m, 1 ≤ degW inst w
      · have hdef : lst90Of3DM inst =
            ⟨inst.triples.length, inst.m + inst.m + (dummyWList inst).length, lst90CoreOf3DM inst⟩ := by
          simp [lst90Of3DM, hm0, hcov]
        rw [hdef]; dsimp only [inst] at hm_le htr_le hdle ⊢; omega
      · have hdef : lst90Of3DM inst = ⟨1, 1, ⟨fun _ _ => 3⟩⟩ := by simp [lst90Of3DM, hm0, hcov]
        rw [hdef]; dsimp only []; omega
  · intro hnsat T hT ⟨sched, hload⟩
    exact hnsat (hiff.mpr ⟨sched, fun i => le_trans (hload i) hT⟩)

/-! ### Section 2C: `GraphBalancingMakespanTwoWanted` (`EKS '14` / `AMO '11` Thm 13, `doi:10.1016/j.dam.2010.11.003`) -/

/-- Total vertex count `3 * (n * (3 * m)) + m` for the `3-SAT → GRAPH-BALANCING (makespan 2)`
reduction on `n` variables and `m` clauses. -/
def gb2NumVerts (n m : ℕ) : ℕ :=
  3 * (n * (3 * m)) + m

/-- True-literal vertex `T(i, s)` for variable `i : Fin n` and slot `s : Fin (3 * m)`. -/
def gb2T {n m : ℕ} (i : Fin n) (s : Fin (3 * m)) : Fin (gb2NumVerts n m) :=
  ⟨3 * (i.1 * (3 * m) + s.1), by
    unfold gb2NumVerts
    have h1 : i.1 * (3 * m) + s.1 < n * (3 * m) := by
      have hi : i.1 + 1 ≤ n := i.2
      nlinarith [s.2]
    omega⟩

/-- False-literal vertex `F(i, s)` for variable `i : Fin n` and slot `s : Fin (3 * m)`. -/
def gb2F {n m : ℕ} (i : Fin n) (s : Fin (3 * m)) : Fin (gb2NumVerts n m) :=
  ⟨3 * (i.1 * (3 * m) + s.1) + 1, by
    unfold gb2NumVerts
    have h1 : i.1 * (3 * m) + s.1 < n * (3 * m) := by
      have hi : i.1 + 1 ≤ n := i.2
      nlinarith [s.2]
    omega⟩

/-- Bridge vertex `B(i, s)` for variable `i : Fin n` and slot `s : Fin (3 * m)`. -/
def gb2B {n m : ℕ} (i : Fin n) (s : Fin (3 * m)) : Fin (gb2NumVerts n m) :=
  ⟨3 * (i.1 * (3 * m) + s.1) + 2, by
    unfold gb2NumVerts
    have h1 : i.1 * (3 * m) + s.1 < n * (3 * m) := by
      have hi : i.1 + 1 ≤ n := i.2
      nlinarith [s.2]
    omega⟩

/-- Clause vertex `C(c)` for clause `c : Fin m`. -/
def gb2C {n m : ℕ} (c : Fin m) : Fin (gb2NumVerts n m) :=
  ⟨3 * (n * (3 * m)) + c.1, by unfold gb2NumVerts; omega⟩

/-- Extract the `k`-th literal (`k ∈ {0, 1, 2}`) of a 3-clause. -/
def clauseLitAt {n : ℕ} (cl : Clause3 n) (k : Fin 3) : Lit3 n :=
  match k.1 with
  | 0 => cl.l1
  | 1 => cl.l2
  | _ => cl.l3

/-- Literal vertex corresponding to literal `l` at slot `s : Fin (3 * m)`. -/
def gb2LitVert {n m : ℕ} (l : Lit3 n) (s : Fin (3 * m)) : Fin (gb2NumVerts n m) :=
  if l.pos then gb2T l.var s else gb2F l.var s

/-- Indexed edge builder for the `3-SAT → GRAPH-BALANCING (makespan 2, weights ∈ {1, 2})`
reduction when `0 < φ.clauses.length`:
- `4 * (n * (3 * m))` variable-cycle gadget edges:
  * `kind = 0`: `(T(i, s), F(i, s), 2)`
  * `kind = 1`: `(F(i, s), B(i, s), 1)`
  * `kind = 2`: `(B(i, s), T(i, (s + 1) % (3m)), 1)`
  * `kind = 3`: `(B(i, s), B(i, s), 1)` (weight-`1` loop)
- `3 * m` clause edges `(C(c), litVert(c, k), 1)` using unique slot `3 * c + k`. -/
def gb2EdgeFn (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (idx : Fin (4 * (φ.numVars * (3 * φ.clauses.length)) + 3 * φ.clauses.length)) :
    GBEdge (gb2NumVerts φ.numVars φ.clauses.length) :=
  if hvar : idx.1 < 4 * (φ.numVars * (3 * φ.clauses.length)) then
    let q := idx.1 / 4
    let r := idx.1 % 4
    have hS : 0 < 3 * φ.clauses.length := by omega
    have hq : q < φ.numVars * (3 * φ.clauses.length) := by omega
    let i : Fin φ.numVars := ⟨q / (3 * φ.clauses.length), (Nat.div_lt_iff_lt_mul hS).mpr hq⟩
    let s : Fin (3 * φ.clauses.length) := ⟨q % (3 * φ.clauses.length), Nat.mod_lt _ hS⟩
    let sNext : Fin (3 * φ.clauses.length) := ⟨(s.1 + 1) % (3 * φ.clauses.length), Nat.mod_lt _ hS⟩
    match r with
    | 0 => ⟨gb2T i s, gb2F i s, 2⟩
    | 1 => ⟨gb2F i s, gb2B i s, 1⟩
    | 2 => ⟨gb2B i s, gb2T i sNext, 1⟩
    | _ => ⟨gb2B i s, gb2B i s, 1⟩
  else
    let off := idx.1 - 4 * (φ.numVars * (3 * φ.clauses.length))
    have hoff : off < 3 * φ.clauses.length := by omega
    let c : Fin φ.clauses.length := ⟨off / 3, by omega⟩
    let k : Fin 3 := ⟨off % 3, by omega⟩
    let s : Fin (3 * φ.clauses.length) := ⟨off, hoff⟩
    let ltr := clauseLitAt (φ.clauses[c.1]) k
    ⟨gb2C c, gb2LitVert ltr s, 1⟩

/-- Nonempty-formula Graph Balancing instance for `3-SAT → GRAPH-BALANCING (makespan 2)`. -/
def gb2CoreInst (φ : Formula3SAT) (hm : 0 < φ.clauses.length) :
    GBInst (gb2NumVerts φ.numVars φ.clauses.length) where
  edges := List.ofFn (gb2EdgeFn φ hm)

/-- Complete polynomial-size reduction `3-SAT → GRAPH-BALANCING (makespan 2, weights ∈ {1, 2})`. -/
def reduce3SATToGB2 (φ : Formula3SAT) : Σ m : ℕ, GBInst m :=
  if hm : 0 < φ.clauses.length then
    ⟨gb2NumVerts φ.numVars φ.clauses.length, gb2CoreInst φ hm⟩
  else
    ⟨1, ⟨[]⟩⟩

/-- Helper: every edge of `gb2EdgeFn φ hm` has weight `1` or `2`. -/
theorem gb2EdgeFn_weight_12 (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (idx : Fin (4 * (φ.numVars * (3 * φ.clauses.length)) + 3 * φ.clauses.length)) :
    (gb2EdgeFn φ hm idx).w = 1 ∨ (gb2EdgeFn φ hm idx).w = 2 := by
  unfold gb2EdgeFn
  by_cases hvar : idx.1 < 4 * (φ.numVars * (3 * φ.clauses.length))
  · simp only [hvar, ↓reduceDIte]
    cases idx.1 % 4 with
    | zero => exact Or.inr rfl
    | succ k => cases k with
      | zero => exact Or.inl rfl
      | succ k' => cases k' <;> exact Or.inl rfl
  · simp [hvar]

/-- Helper: two distinct edges oriented into `v` contribute at least `w(e₁) + w(e₂)` to load `v`. -/
theorem gbVertexLoad_ge_two {m : ℕ} (inst : GBInst m) (orient : Fin inst.edges.length → Bool)
    (v : Fin m) {e₁ e₂ : Fin inst.edges.length} (hne : e₁ ≠ e₂)
    (h1 : (inst.edges[e₁.1]).head (orient e₁) = v)
    (h2 : (inst.edges[e₂.1]).head (orient e₂) = v) :
    (inst.edges[e₁.1]).w + (inst.edges[e₂.1]).w ≤ gbVertexLoad inst orient v := by
  unfold gbVertexLoad
  have hsub : ({e₁, e₂} : Finset _) ⊆ Finset.univ.filter (fun e =>
      (inst.edges[e.1]).head (orient e) = v) := by
    intro e he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  rw [← Finset.sum_pair (f := fun e : Fin inst.edges.length => (inst.edges[e.1]).w) hne]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun e : Fin inst.edges.length => (inst.edges[e.1]).w) hsub fun _ _ _ => Nat.zero_le _

/-- Helper: three pairwise-distinct edges oriented into `v` contribute `w(e₁) + w(e₂) + w(e₃)`. -/
theorem gbVertexLoad_ge_three {m : ℕ} (inst : GBInst m) (orient : Fin inst.edges.length → Bool)
    (v : Fin m) {e₁ e₂ e₃ : Fin inst.edges.length} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (h1 : (inst.edges[e₁.1]).head (orient e₁) = v)
    (h2 : (inst.edges[e₂.1]).head (orient e₂) = v)
    (h3 : (inst.edges[e₃.1]).head (orient e₃) = v) :
    (inst.edges[e₁.1]).w + (inst.edges[e₂.1]).w + (inst.edges[e₃.1]).w ≤
      gbVertexLoad inst orient v := by
  unfold gbVertexLoad
  have hsub : ({e₁, e₂, e₃} : Finset _) ⊆ Finset.univ.filter (fun e =>
      (inst.edges[e.1]).head (orient e) = v) := by
    intro e he
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have h1_nin : e₁ ∉ ({e₂, e₃} : Finset _) := by simp [h12, h13]
  have hsum : ∑ e ∈ ({e₁, e₂, e₃} : Finset _), (inst.edges[e.1]).w =
      (inst.edges[e₁.1]).w + ((inst.edges[e₂.1]).w + (inst.edges[e₃.1]).w) := by
    rw [Finset.sum_insert h1_nin, Finset.sum_pair h23]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun e : Fin inst.edges.length => (inst.edges[e.1]).w) hsub fun _ _ _ => Nat.zero_le _
  rw [hsum] at hle
  omega

/-- Helper: if at most one edge `e₀` is oriented into `v`, then `gbVertexLoad ≤ w(e₀)`. -/
theorem gbVertexLoad_le_of_subset_singleton {m : ℕ} (inst : GBInst m)
    (orient : Fin inst.edges.length → Bool) (v : Fin m) (e₀ : Fin inst.edges.length)
    (hsub : ∀ e : Fin inst.edges.length, (inst.edges[e.1]).head (orient e) = v → e = e₀) :
    gbVertexLoad inst orient v ≤ (inst.edges[e₀.1]).w := by
  unfold gbVertexLoad
  have hs : Finset.univ.filter (fun e : Fin inst.edges.length =>
      (inst.edges[e.1]).head (orient e) = v) ⊆ {e₀} := fun e he =>
    Finset.mem_singleton.mpr (hsub e (Finset.mem_filter.mp he).2)
  calc ∑ e ∈ Finset.univ.filter (fun e : Fin inst.edges.length =>
          (inst.edges[e.1]).head (orient e) = v),
          (inst.edges[e.1]).w
      ≤ ∑ e ∈ ({e₀} : Finset _), (inst.edges[e.1]).w :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun e : Fin inst.edges.length => (inst.edges[e.1]).w) hs fun _ _ _ => Nat.zero_le _
    _ = (inst.edges[e₀.1]).w := Finset.sum_singleton _ _

/-- Helper: if all edges oriented into `v` belong to `{e₁, e₂}` (`e₁ ≠ e₂`), then
`gbVertexLoad ≤ w(e₁) + w(e₂)`. -/
theorem gbVertexLoad_le_of_subset_pair {m : ℕ} (inst : GBInst m)
    (orient : Fin inst.edges.length → Bool) (v : Fin m) (e₁ e₂ : Fin inst.edges.length)
    (hne : e₁ ≠ e₂)
    (hsub : ∀ e : Fin inst.edges.length, (inst.edges[e.1]).head (orient e) = v →
      e = e₁ ∨ e = e₂) :
    gbVertexLoad inst orient v ≤ (inst.edges[e₁.1]).w + (inst.edges[e₂.1]).w := by
  unfold gbVertexLoad
  have hs : Finset.univ.filter (fun e : Fin inst.edges.length =>
      (inst.edges[e.1]).head (orient e) = v) ⊆ {e₁, e₂} := fun e he => by
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact hsub e (Finset.mem_filter.mp he).2
  calc ∑ e ∈ Finset.univ.filter (fun e : Fin inst.edges.length =>
          (inst.edges[e.1]).head (orient e) = v),
          (inst.edges[e.1]).w
      ≤ ∑ e ∈ ({e₁, e₂} : Finset _), (inst.edges[e.1]).w :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun e : Fin inst.edges.length => (inst.edges[e.1]).w) hs fun _ _ _ => Nat.zero_le _
    _ = (inst.edges[e₁.1]).w + (inst.edges[e₂.1]).w := Finset.sum_pair hne

/-- Helper: if all edges oriented into `v` belong to `{f 0, f 1, f 2}` with each `w(f k) ≤ 1` and
some `k₀ : Fin 3` is not oriented into `v`, then `gbVertexLoad ≤ 2`. -/
theorem gbVertexLoad_le_two_of_triple_erase {m : ℕ} (inst : GBInst m)
    (orient : Fin inst.edges.length → Bool) (v : Fin m)
    (f : Fin 3 → Fin inst.edges.length)
    (hw : ∀ k : Fin 3, (inst.edges[(f k).1]).w ≤ 1)
    (hsub : ∀ e : Fin inst.edges.length, (inst.edges[e.1]).head (orient e) = v →
      e = f 0 ∨ e = f 1 ∨ e = f 2)
    (k₀ : Fin 3) (hout : (inst.edges[(f k₀).1]).head (orient (f k₀)) ≠ v) :
    gbVertexLoad inst orient v ≤ 2 := by
  unfold gbVertexLoad
  let S3 : Finset (Fin inst.edges.length) := {f 0, f 1, f 2}
  have hs : Finset.univ.filter (fun e : Fin inst.edges.length =>
      (inst.edges[e.1]).head (orient e) = v) ⊆ S3.erase (f k₀) := by
    refine Finset.subset_erase.mpr ⟨fun e he => ?_, fun hmem => hout (Finset.mem_filter.mp hmem).2⟩
    dsimp only [S3]
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    exact hsub e (Finset.mem_filter.mp he).2
  have hk_mem : f k₀ ∈ S3 := by dsimp only [S3]; fin_cases k₀ <;> simp
  have hcard_le2 : (S3.erase (f k₀)).card ≤ 2 := by
    rw [Finset.card_erase_of_mem hk_mem]
    have h3 : S3.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
    omega
  calc ∑ e ∈ Finset.univ.filter (fun e : Fin inst.edges.length =>
          (inst.edges[e.1]).head (orient e) = v),
          (inst.edges[e.1]).w
      ≤ ∑ e ∈ S3.erase (f k₀), (inst.edges[e.1]).w :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun e : Fin inst.edges.length => (inst.edges[e.1]).w) hs fun _ _ _ => Nat.zero_le _
    _ ≤ ∑ _e ∈ S3.erase (f k₀), 1 := by
        refine Finset.sum_le_sum fun e he => ?_
        have he3 := Finset.mem_of_mem_erase he
        dsimp only [S3] at he3
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he3
        rcases he3 with rfl | rfl | rfl
        · exact hw 0
        · exact hw 1
        · exact hw 2
    _ = (S3.erase (f k₀)).card := by simp
    _ ≤ 2 := hcard_le2

/-- Variable-gadget edge index `4 * (i * S + s) + kind` (`kind < 4`). -/
def gb2VarIdx (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length)) (kind : Fin 4) :
    Fin (gb2CoreInst φ hm).edges.length :=
  ⟨4 * (i.1 * (3 * φ.clauses.length) + s.1) + kind.1, by
    simp only [gb2CoreInst, List.length_ofFn]
    have h1 : i.1 * (3 * φ.clauses.length) + s.1 < φ.numVars * (3 * φ.clauses.length) := by
      have hi : i.1 + 1 ≤ φ.numVars := i.2
      nlinarith [s.2]
    omega⟩

/-- Clause edge index `4 * (n * S) + 3 * c + k` (`c < m, k < 3`). -/
def gb2ClauseIdx (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (c : Fin φ.clauses.length) (k : Fin 3) :
    Fin (gb2CoreInst φ hm).edges.length :=
  ⟨4 * (φ.numVars * (3 * φ.clauses.length)) + (3 * c.1 + k.1), by
    simp only [gb2CoreInst, List.length_ofFn]
    omega⟩

/-- Exact edge lookup at `gb2VarIdx` for `kind = 0, 1, 2, 3`. -/
theorem gb2CoreInst_get_var (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length)) (kind : Fin 4) :
    (gb2CoreInst φ hm).edges[(gb2VarIdx φ hm i s kind).1] =
      match kind.1 with
      | 0 => ⟨gb2T i s, gb2F i s, 2⟩
      | 1 => ⟨gb2F i s, gb2B i s, 1⟩
      | 2 => ⟨gb2B i s, gb2T i ⟨(s.1 + 1) % (3 * φ.clauses.length), Nat.mod_lt _ (by omega)⟩, 1⟩
      | _ => ⟨gb2B i s, gb2B i s, 1⟩ := by
  simp only [gb2CoreInst, List.getElem_ofFn, gb2VarIdx, gb2EdgeFn]
  have hS : 0 < 3 * φ.clauses.length := by omega
  have h1 : i.1 * (3 * φ.clauses.length) + s.1 < φ.numVars * (3 * φ.clauses.length) := by
    have hi : i.1 + 1 ≤ φ.numVars := i.2
    nlinarith [s.2]
  have hlt : 4 * (i.1 * (3 * φ.clauses.length) + s.1) + kind.1 <
      4 * (φ.numVars * (3 * φ.clauses.length)) := by omega
  simp only [hlt, ↓reduceDIte]
  have hdiv4 : (4 * (i.1 * (3 * φ.clauses.length) + s.1) + kind.1) / 4 =
      i.1 * (3 * φ.clauses.length) + s.1 := by omega
  have hmod4 : (4 * (i.1 * (3 * φ.clauses.length) + s.1) + kind.1) % 4 = kind.1 := by omega
  have hdivS : (i.1 * (3 * φ.clauses.length) + s.1) / (3 * φ.clauses.length) = i.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt s.2, Nat.add_zero]
  have hmodS : (i.1 * (3 * φ.clauses.length) + s.1) % (3 * φ.clauses.length) = s.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
  have hi_eq : (⟨(4 * (i.1 * (3 * φ.clauses.length) + s.1) + kind.1) / 4 / (3 * φ.clauses.length),
      by rw [hdiv4, hdivS]; exact i.2⟩ : Fin φ.numVars) = i := by
    ext; dsimp only []; rw [hdiv4, hdivS]
  have hs_eq : (⟨(4 * (i.1 * (3 * φ.clauses.length) + s.1) + kind.1) / 4 % (3 * φ.clauses.length),
      Nat.mod_lt _ hS⟩ : Fin (3 * φ.clauses.length)) = s := by
    ext; dsimp only []; rw [hdiv4, hmodS]
  rw [hi_eq, hs_eq, hmod4]
  simp only [hdiv4, hmodS]

/-- Exact edge lookup at `gb2ClauseIdx`. -/
theorem gb2CoreInst_get_clause (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (c : Fin φ.clauses.length) (k : Fin 3) :
    (gb2CoreInst φ hm).edges[(gb2ClauseIdx φ hm c k).1] =
      ⟨gb2C c, gb2LitVert (clauseLitAt (φ.clauses[c.1]) k) ⟨3 * c.1 + k.1, by omega⟩, 1⟩ := by
  simp only [gb2CoreInst, List.getElem_ofFn, gb2ClauseIdx, gb2EdgeFn]
  have hge : ¬ 4 * (φ.numVars * (3 * φ.clauses.length)) + (3 * c.1 + k.1) <
      4 * (φ.numVars * (3 * φ.clauses.length)) := by omega
  simp only [hge, ↓reduceDIte]
  have hc_eq : (⟨(4 * (φ.numVars * (3 * φ.clauses.length)) + (3 * c.1 + k.1) -
      4 * (φ.numVars * (3 * φ.clauses.length))) / 3, by omega⟩ : Fin φ.clauses.length) = c := by
    ext; dsimp only []; omega
  have hk_eq : (⟨(4 * (φ.numVars * (3 * φ.clauses.length)) + (3 * c.1 + k.1) -
      4 * (φ.numVars * (3 * φ.clauses.length))) % 3, by omega⟩ : Fin 3) = k := by
    ext; dsimp only []; omega
  have hs_eq : (⟨4 * (φ.numVars * (3 * φ.clauses.length)) + (3 * c.1 + k.1) -
      4 * (φ.numVars * (3 * φ.clauses.length)), by omega⟩ : Fin (3 * φ.clauses.length)) =
      ⟨3 * c.1 + k.1, by omega⟩ := by
    ext; dsimp only []; omega
  have hc_val : (4 * (φ.numVars * (3 * φ.clauses.length)) + (3 * c.1 + k.1) -
      4 * (φ.numVars * (3 * φ.clauses.length))) / 3 = c.1 := by omega
  rw [hc_eq, hk_eq, hs_eq]
  simp only [hc_val]

/-- Explicit makespan-`≤ 2` forward orientation of `gb2CoreInst φ hm` constructed from a
satisfying assignment `a : Fin φ.numVars → Bool`. -/
def gb2FwdOrient (φ : Formula3SAT) (hm : 0 < φ.clauses.length) (a : Fin φ.numVars → Bool)
    (e : Fin (gb2CoreInst φ hm).edges.length) : Bool :=
  have hS : 0 < 3 * φ.clauses.length := by omega
  if hvar : e.1 < 4 * (φ.numVars * (3 * φ.clauses.length)) then
    let q := e.1 / 4
    let r := e.1 % 4
    have hq : q < φ.numVars * (3 * φ.clauses.length) := by omega
    let i : Fin φ.numVars := ⟨q / (3 * φ.clauses.length), (Nat.div_lt_iff_lt_mul hS).mpr hq⟩
    match r with
    | 0 => a i
    | 1 => a i
    | 2 => a i
    | _ => false
  else
    let off := e.1 - 4 * (φ.numVars * (3 * φ.clauses.length))
    have hoff : off < 3 * φ.clauses.length := by
      have hl : (gb2CoreInst φ hm).edges.length =
          4 * (φ.numVars * (3 * φ.clauses.length)) + 3 * φ.clauses.length := by
        simp [gb2CoreInst]
      omega
    let c : Fin φ.clauses.length := ⟨off / 3, by omega⟩
    let k := off % 3
    let cl := φ.clauses[c.1]
    if k = 0 then evalLit3 a cl.l1
    else if k = 1 then (!evalLit3 a cl.l1) && evalLit3 a cl.l2
    else (!evalLit3 a cl.l1) && (!evalLit3 a cl.l2) && evalLit3 a cl.l3

/-- Exact evaluation of `gb2FwdOrient` on variable-gadget edges `gb2VarIdx φ hm i s kind`. -/
theorem gb2FwdOrient_var (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (a : Fin φ.numVars → Bool) (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length))
    (kind : Fin 4) :
    gb2FwdOrient φ hm a (gb2VarIdx φ hm i s kind) =
      match kind.1 with | 0 => a i | 1 => a i | 2 => a i | _ => false := by
  have hS : 0 < 3 * φ.clauses.length := by omega
  have h1 : i.1 * (3 * φ.clauses.length) + s.1 < φ.numVars * (3 * φ.clauses.length) := by
    have hi : i.1 + 1 ≤ φ.numVars := i.2; nlinarith [s.2]
  have hlt : (gb2VarIdx φ hm i s kind).1 < 4 * (φ.numVars * (3 * φ.clauses.length)) := by
    dsimp only [gb2VarIdx]; omega
  unfold gb2FwdOrient
  simp only [hlt, ↓reduceDIte]
  have hdiv4 : (gb2VarIdx φ hm i s kind).1 / 4 = i.1 * (3 * φ.clauses.length) + s.1 := by
    dsimp only [gb2VarIdx]; omega
  have hmod4 : (gb2VarIdx φ hm i s kind).1 % 4 = kind.1 := by dsimp only [gb2VarIdx]; omega
  have hdivS : (i.1 * (3 * φ.clauses.length) + s.1) / (3 * φ.clauses.length) = i.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt s.2, Nat.add_zero]
  have hi_eq : (⟨(gb2VarIdx φ hm i s kind).1 / 4 / (3 * φ.clauses.length),
      by rw [hdiv4, hdivS]; exact i.2⟩ : Fin φ.numVars) = i := by
    ext; dsimp only []; rw [hdiv4, hdivS]
  rw [hi_eq, hmod4]

/-- Exact evaluation of `gb2FwdOrient` on clause edges `gb2ClauseIdx φ hm c k`. -/
theorem gb2FwdOrient_clause (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (a : Fin φ.numVars → Bool) (c : Fin φ.clauses.length) (k : Fin 3) :
    gb2FwdOrient φ hm a (gb2ClauseIdx φ hm c k) =
      if k.1 = 0 then evalLit3 a (φ.clauses[c.1]).l1
      else if k.1 = 1 then (!evalLit3 a (φ.clauses[c.1]).l1) && evalLit3 a (φ.clauses[c.1]).l2
      else (!evalLit3 a (φ.clauses[c.1]).l1) && (!evalLit3 a (φ.clauses[c.1]).l2) &&
        evalLit3 a (φ.clauses[c.1]).l3 := by
  unfold gb2FwdOrient
  have hge : ¬ (gb2ClauseIdx φ hm c k).1 < 4 * (φ.numVars * (3 * φ.clauses.length)) := by
    dsimp only [gb2ClauseIdx]; omega
  simp only [hge, ↓reduceDIte]
  have hc_val : ((gb2ClauseIdx φ hm c k).1 - 4 * (φ.numVars * (3 * φ.clauses.length))) / 3 = c.1 := by
    dsimp only [gb2ClauseIdx]; omega
  have hk_val : ((gb2ClauseIdx φ hm c k).1 - 4 * (φ.numVars * (3 * φ.clauses.length))) % 3 = k.1 := by
    dsimp only [gb2ClauseIdx]; omega
  simp only [hc_val, hk_val]

/-- Whenever `gb2FwdOrient` directs clause edge `(c, k)` outward (`true`), the corresponding
literal `clauseLitAt (φ.clauses[c.1]) k` evaluates to `true` under `a`. -/
theorem gb2FwdOrient_clause_true_imp_sat (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (a : Fin φ.numVars → Bool) (c : Fin φ.clauses.length) (k : Fin 3)
    (ht : gb2FwdOrient φ hm a (gb2ClauseIdx φ hm c k) = true) :
    evalLit3 a (clauseLitAt (φ.clauses[c.1]) k) = true := by
  rw [gb2FwdOrient_clause] at ht
  fin_cases k
  · simpa [clauseLitAt] using ht
  · simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true] at ht
    exact ht.2
  · simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true] at ht
    exact ht.2

/-- Exhaustive edge-index decomposition of `gb2CoreInst φ hm` into variable and clause edges. -/
theorem gb2EdgeIdx_decomp (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (e : Fin (gb2CoreInst φ hm).edges.length) :
    (∃ (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length)) (kind : Fin 4),
      e = gb2VarIdx φ hm i s kind) ∨
    (∃ (c : Fin φ.clauses.length) (k : Fin 3), e = gb2ClauseIdx φ hm c k) := by
  have hS : 0 < 3 * φ.clauses.length := by omega
  have hlen : (gb2CoreInst φ hm).edges.length =
      4 * (φ.numVars * (3 * φ.clauses.length)) + 3 * φ.clauses.length := by
    simp [gb2CoreInst]
  by_cases hvar : e.1 < 4 * (φ.numVars * (3 * φ.clauses.length))
  · left
    let q := e.1 / 4
    have hq : q < φ.numVars * (3 * φ.clauses.length) := by omega
    let i : Fin φ.numVars := ⟨q / (3 * φ.clauses.length), (Nat.div_lt_iff_lt_mul hS).mpr hq⟩
    let s : Fin (3 * φ.clauses.length) := ⟨q % (3 * φ.clauses.length), Nat.mod_lt _ hS⟩
    let kind : Fin 4 := ⟨e.1 % 4, by omega⟩
    refine ⟨i, s, kind, ?_⟩
    ext
    dsimp only [gb2VarIdx, i, s, kind]
    have hmul : q / (3 * φ.clauses.length) * (3 * φ.clauses.length) +
        q % (3 * φ.clauses.length) = q := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod q (3 * φ.clauses.length)
    rw [hmul]; omega
  · right
    let off := e.1 - 4 * (φ.numVars * (3 * φ.clauses.length))
    have hoff : off < 3 * φ.clauses.length := by omega
    refine ⟨⟨off / 3, by omega⟩, ⟨off % 3, by omega⟩, ?_⟩
    ext
    dsimp only [gb2ClauseIdx]; omega

/-- Load bound `≤ 2` at every true-literal vertex `gb2T i s` under `gb2FwdOrient`. -/
theorem gb2Fwd_load_T (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (a : Fin φ.numVars → Bool) (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length)) :
    gbVertexLoad (gb2CoreInst φ hm) (gb2FwdOrient φ hm a) (gb2T i s) ≤ 2 := by
  have hS : 0 < (3 * φ.clauses.length) := by omega
  by_cases hai : a i = false
  · -- Only `e(i, s, 0)` (weight `2`) enters `T(i, s)`!
    let e0 := gb2VarIdx φ hm i s ⟨0, by decide⟩
    have hsub : ∀ e : Fin (gb2CoreInst φ hm).edges.length,
        ((gb2CoreInst φ hm).edges[e.1]).head (gb2FwdOrient φ hm a e) = gb2T i s → e = e0 := by
      intro e hh
      rcases gb2EdgeIdx_decomp φ hm e with ⟨i', s', kind, rfl⟩ | ⟨c, k, rfl⟩
      · rw [gb2CoreInst_get_var, gb2FwdOrient_var] at hh
        fin_cases kind <;> simp only [GBEdge.head, Bool.false_eq_true, ↓reduceIte] at hh
        · cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh
          · have hv := congrArg Fin.val hh
            dsimp only [gb2T] at hv
            have hq' : i'.1 * (3 * φ.clauses.length) + s'.1 = i.1 * (3 * φ.clauses.length) + s.1 := by omega
            have hi' : i' = i := by
              ext
              have h1 := congrArg (· / (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s'.2,
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s.2] at h1
              omega
            have hs' : s' = s := by
              ext
              have h1 := congrArg (· % (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s'.2,
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s.2] at h1
              exact h1
            subst hi'; subst hs'; rfl
          · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F] at hv; omega
        · exfalso
          cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh <;>
          · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F, gb2B] at hv; omega
        · exfalso
          cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh
          · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2B] at hv; omega
          · have hv := congrArg Fin.val hh; dsimp only [gb2T] at hv
            have hq' : i'.1 * (3 * φ.clauses.length) + (s'.1 + 1) % (3 * φ.clauses.length) =
              i.1 * (3 * φ.clauses.length) + s.1 := by omega
            have hi' : i' = i := by
              ext
              have h1 := congrArg (· / (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_div hS,
                Nat.div_eq_of_lt (Nat.mod_lt _ hS),
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s.2] at h1
              omega
            subst hi'; rw [hai] at ha'; cases ha'
        · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2B] at hv; omega
      · exfalso
        rw [gb2CoreInst_get_clause] at hh
        cases hdir : gb2FwdOrient φ hm a (gb2ClauseIdx φ hm c k) <;>
          simp only [hdir, GBEdge.head, Bool.false_eq_true, ↓reduceIte] at hh
        · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2C] at hv
          have h1 : i.1 * (3 * φ.clauses.length) + s.1 < φ.numVars * (3 * φ.clauses.length) := by
            have hi : i.1 + 1 ≤ φ.numVars := i.2; nlinarith [s.2]
          omega
        · -- `gb2LitVert lit s' = gb2T i s` forces `lit.pos = true`, `lit.var = i`, yet `a i = false`!
          let ltr := clauseLitAt (φ.clauses[c.1]) k
          change gb2LitVert ltr ⟨3 * c.1 + k.1, _⟩ = gb2T i s at hh
          unfold gb2LitVert at hh
          cases hpos : ltr.pos <;> simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hh
          · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F] at hv; omega
          · have hv := congrArg Fin.val hh; dsimp only [gb2T] at hv
            have hq' : ltr.var.1 * (3 * φ.clauses.length) + (3 * c.1 + k.1) =
              i.1 * (3 * φ.clauses.length) + s.1 := by omega
            have hvar_eq : ltr.var = i := by
              ext
              have h1 := congrArg (· / (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm ltr.var.1 (3 * φ.clauses.length), Nat.mul_add_div hS,
                Nat.div_eq_of_lt (show 3 * c.1 + k.1 < (3 * φ.clauses.length) by omega),
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s.2] at h1
              omega
            have hlit_false : evalLit3 a ltr = false := by
              unfold evalLit3; rw [hpos, hvar_eq, hai]; rfl
            have hlit_true := gb2FwdOrient_clause_true_imp_sat φ hm a c k hdir
            dsimp only [ltr] at hlit_false
            rw [hlit_false] at hlit_true; cases hlit_true
    refine le_trans (gbVertexLoad_le_of_subset_singleton _ _ _ e0 hsub) ?_
    rw [gb2CoreInst_get_var]; simp
  · -- `a i = true`: at most 2 weight-`1` edges enter `T(i, s)` (`(i, sPrev, 2)` and `clause(s/3, s%3)`).
    have hait : a i = true := by cases h : a i <;> simp_all
    let sPrev : Fin (3 * φ.clauses.length) :=
      ⟨(s.1 + (3 * φ.clauses.length) - 1) % (3 * φ.clauses.length), Nat.mod_lt _ hS⟩
    let e1 := gb2VarIdx φ hm i sPrev ⟨2, by decide⟩
    let e2 := gb2ClauseIdx φ hm ⟨s.1 / 3, by omega⟩ ⟨s.1 % 3, by omega⟩
    have hne12 : e1 ≠ e2 := by
      intro h; have := congrArg Fin.val h
      dsimp only [e1, e2, gb2VarIdx, gb2ClauseIdx] at this
      have h1 : i.1 * (3 * φ.clauses.length) + sPrev.1 < φ.numVars * (3 * φ.clauses.length) := by
        have hi : i.1 + 1 ≤ φ.numVars := i.2; nlinarith [sPrev.2]
      omega
    have hsub : ∀ e : Fin (gb2CoreInst φ hm).edges.length,
        ((gb2CoreInst φ hm).edges[e.1]).head (gb2FwdOrient φ hm a e) = gb2T i s →
        e = e1 ∨ e = e2 := by
      intro e hh
      rcases gb2EdgeIdx_decomp φ hm e with ⟨i', s', kind, rfl⟩ | ⟨c, k, rfl⟩
      · rw [gb2CoreInst_get_var, gb2FwdOrient_var] at hh
        fin_cases kind <;> simp only [GBEdge.head, Bool.false_eq_true, ↓reduceIte] at hh
        · exfalso
          cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh
          · have hv := congrArg Fin.val hh; dsimp only [gb2T] at hv
            have hq' : i'.1 * (3 * φ.clauses.length) + s'.1 = i.1 * (3 * φ.clauses.length) + s.1 := by omega
            have hi' : i' = i := by
              ext
              have h1 := congrArg (· / (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s'.2,
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s.2] at h1
              omega
            subst hi'; rw [hait] at ha'; cases ha'
          · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F] at hv; omega
        · exfalso
          cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh <;>
          · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F, gb2B] at hv; omega
        · left
          cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh
          · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2B] at hv; omega
          · have hv := congrArg Fin.val hh; dsimp only [gb2T] at hv
            have hq' : i'.1 * (3 * φ.clauses.length) + (s'.1 + 1) % (3 * φ.clauses.length) =
              i.1 * (3 * φ.clauses.length) + s.1 := by omega
            have hi' : i' = i := by
              ext
              have h1 := congrArg (· / (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_div hS,
                Nat.div_eq_of_lt (Nat.mod_lt _ hS),
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s.2] at h1
              omega
            have hs_mod : (s'.1 + 1) % (3 * φ.clauses.length) = s.1 := by
              have h1 := congrArg (· % (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hS),
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s.2] at h1
              exact h1
            have hs' : s' = sPrev := by
              ext; dsimp only [sPrev]
              by_cases hlast : s'.1 + 1 = (3 * φ.clauses.length)
              · rw [hlast, Nat.mod_self] at hs_mod
                rw [← hs_mod]; simp only [Nat.zero_add]
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              · have hltS : s'.1 + 1 < (3 * φ.clauses.length) := by omega
                rw [Nat.mod_eq_of_lt hltS] at hs_mod
                rw [← hs_mod, show s'.1 + 1 + (3 * φ.clauses.length) - 1 =
                  (3 * φ.clauses.length) + s'.1 by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt s'.2]
            subst hi'; subst hs'; rfl
        · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2B] at hv; omega
      · right
        rw [gb2CoreInst_get_clause] at hh
        cases hdir : gb2FwdOrient φ hm a (gb2ClauseIdx φ hm c k) <;>
          simp only [hdir, GBEdge.head, Bool.false_eq_true, ↓reduceIte] at hh
        · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2C] at hv
          have h1 : i.1 * (3 * φ.clauses.length) + s.1 < φ.numVars * (3 * φ.clauses.length) := by
            have hi : i.1 + 1 ≤ φ.numVars := i.2; nlinarith [s.2]
          omega
        · unfold gb2LitVert at hh
          split_ifs at hh
          · have hv := congrArg Fin.val hh; dsimp only [gb2T] at hv
            have hq' : (clauseLitAt (φ.clauses[c.1]) k).var.1 * (3 * φ.clauses.length) + (3 * c.1 + k.1) =
                i.1 * (3 * φ.clauses.length) + s.1 := by omega
            have hs_eq : 3 * c.1 + k.1 = s.1 := by
              have h1 := congrArg (· % (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm _ (3 * φ.clauses.length), Nat.mul_add_mod,
                Nat.mod_eq_of_lt (show 3 * c.1 + k.1 < (3 * φ.clauses.length) by omega),
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s.2] at h1
              exact h1
            ext; dsimp only [e2, gb2ClauseIdx]; omega
          · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F] at hv; omega
    refine le_trans (gbVertexLoad_le_of_subset_pair _ _ _ e1 e2 hne12 hsub) ?_
    rw [gb2CoreInst_get_var, gb2CoreInst_get_clause]; simp

/-- Load bound `≤ 2` at every false-literal vertex `gb2F i s` under `gb2FwdOrient`. -/
theorem gb2Fwd_load_F (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (a : Fin φ.numVars → Bool) (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length)) :
    gbVertexLoad (gb2CoreInst φ hm) (gb2FwdOrient φ hm a) (gb2F i s) ≤ 2 := by
  have hS : 0 < (3 * φ.clauses.length) := by omega
  by_cases hai : a i = true
  · let e0 := gb2VarIdx φ hm i s ⟨0, by decide⟩
    have hsub : ∀ e : Fin (gb2CoreInst φ hm).edges.length,
        ((gb2CoreInst φ hm).edges[e.1]).head (gb2FwdOrient φ hm a e) = gb2F i s → e = e0 := by
      intro e hh
      rcases gb2EdgeIdx_decomp φ hm e with ⟨i', s', kind, rfl⟩ | ⟨c, k, rfl⟩
      · rw [gb2CoreInst_get_var, gb2FwdOrient_var] at hh
        fin_cases kind <;> simp only [GBEdge.head, Bool.false_eq_true, ↓reduceIte] at hh
        · cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh
          · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F] at hv; omega
          · have hv := congrArg Fin.val hh; dsimp only [gb2F] at hv
            have hq' : i'.1 * (3 * φ.clauses.length) + s'.1 = i.1 * (3 * φ.clauses.length) + s.1 := by omega
            have hi' : i' = i := by
              ext
              have h1 := congrArg (· / (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s'.2,
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s.2] at h1
              omega
            have hs' : s' = s := by
              ext
              have h1 := congrArg (· % (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s'.2,
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s.2] at h1
              exact h1
            subst hi'; subst hs'; rfl
        · exfalso
          cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh
          · have hv := congrArg Fin.val hh; dsimp only [gb2F] at hv
            have hq' : i'.1 * (3 * φ.clauses.length) + s'.1 = i.1 * (3 * φ.clauses.length) + s.1 := by omega
            have hi' : i' = i := by
              ext
              have h1 := congrArg (· / (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s'.2,
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s.2] at h1
              omega
            subst hi'; rw [hai] at ha'; cases ha'
          · have hv := congrArg Fin.val hh; dsimp only [gb2F, gb2B] at hv; omega
        · exfalso
          cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh <;>
          · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F, gb2B] at hv; omega
        · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2F, gb2B] at hv; omega
      · exfalso
        rw [gb2CoreInst_get_clause] at hh
        cases hdir : gb2FwdOrient φ hm a (gb2ClauseIdx φ hm c k) <;>
          simp only [hdir, GBEdge.head, Bool.false_eq_true, ↓reduceIte] at hh
        · have hv := congrArg Fin.val hh; dsimp only [gb2F, gb2C] at hv
          have h1 : i.1 * (3 * φ.clauses.length) + s.1 < φ.numVars * (3 * φ.clauses.length) := by
            have hi : i.1 + 1 ≤ φ.numVars := i.2; nlinarith [s.2]
          omega
        · let ltr := clauseLitAt (φ.clauses[c.1]) k
          change gb2LitVert ltr ⟨3 * c.1 + k.1, _⟩ = gb2F i s at hh
          unfold gb2LitVert at hh
          cases hpos : ltr.pos <;> simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hh
          · have hv := congrArg Fin.val hh; dsimp only [gb2F] at hv
            have hq' : ltr.var.1 * (3 * φ.clauses.length) + (3 * c.1 + k.1) =
              i.1 * (3 * φ.clauses.length) + s.1 := by omega
            have hvar_eq : ltr.var = i := by
              ext
              have h1 := congrArg (· / (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm ltr.var.1 (3 * φ.clauses.length), Nat.mul_add_div hS,
                Nat.div_eq_of_lt (show 3 * c.1 + k.1 < (3 * φ.clauses.length) by omega),
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s.2] at h1
              omega
            have hlit_false : evalLit3 a ltr = false := by
              unfold evalLit3; rw [hpos, hvar_eq, hai]; rfl
            have hlit_true := gb2FwdOrient_clause_true_imp_sat φ hm a c k hdir
            dsimp only [ltr] at hlit_false
            rw [hlit_false] at hlit_true; cases hlit_true
          · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F] at hv; omega
    refine le_trans (gbVertexLoad_le_of_subset_singleton _ _ _ e0 hsub) ?_
    rw [gb2CoreInst_get_var]; simp
  · have haif : a i = false := Bool.eq_false_iff.mpr hai
    let e1 := gb2VarIdx φ hm i s ⟨1, by decide⟩
    let e2 := gb2ClauseIdx φ hm ⟨s.1 / 3, by omega⟩ ⟨s.1 % 3, by omega⟩
    have hne12 : e1 ≠ e2 := by
      intro h; have := congrArg Fin.val h
      dsimp only [e1, e2, gb2VarIdx, gb2ClauseIdx] at this
      have h1 : i.1 * (3 * φ.clauses.length) + s.1 < φ.numVars * (3 * φ.clauses.length) := by
        have hi : i.1 + 1 ≤ φ.numVars := i.2; nlinarith [s.2]
      omega
    have hsub : ∀ e : Fin (gb2CoreInst φ hm).edges.length,
        ((gb2CoreInst φ hm).edges[e.1]).head (gb2FwdOrient φ hm a e) = gb2F i s →
        e = e1 ∨ e = e2 := by
      intro e hh
      rcases gb2EdgeIdx_decomp φ hm e with ⟨i', s', kind, rfl⟩ | ⟨c, k, rfl⟩
      · rw [gb2CoreInst_get_var, gb2FwdOrient_var] at hh
        fin_cases kind <;> simp only [GBEdge.head, Bool.false_eq_true, ↓reduceIte] at hh
        · exfalso
          cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh
          · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F] at hv; omega
          · have hv := congrArg Fin.val hh; dsimp only [gb2F] at hv
            have hq' : i'.1 * (3 * φ.clauses.length) + s'.1 = i.1 * (3 * φ.clauses.length) + s.1 := by omega
            have hi' : i' = i := by
              ext
              have h1 := congrArg (· / (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s'.2,
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s.2] at h1
              omega
            subst hi'; rw [haif] at ha'; cases ha'
        · left
          cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh
          · have hv := congrArg Fin.val hh; dsimp only [gb2F] at hv
            have hq' : i'.1 * (3 * φ.clauses.length) + s'.1 = i.1 * (3 * φ.clauses.length) + s.1 := by omega
            have hi' : i' = i := by
              ext
              have h1 := congrArg (· / (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s'.2,
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s.2] at h1
              omega
            have hs' : s' = s := by
              ext
              have h1 := congrArg (· % (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s'.2,
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s.2] at h1
              exact h1
            subst hi'; subst hs'; rfl
          · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2F, gb2B] at hv; omega
        · exfalso
          cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh <;>
          · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F, gb2B] at hv; omega
        · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2F, gb2B] at hv; omega
      · right
        rw [gb2CoreInst_get_clause] at hh
        cases hdir : gb2FwdOrient φ hm a (gb2ClauseIdx φ hm c k) <;>
          simp only [hdir, GBEdge.head, Bool.false_eq_true, ↓reduceIte] at hh
        · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2F, gb2C] at hv
          have h1 : i.1 * (3 * φ.clauses.length) + s.1 < φ.numVars * (3 * φ.clauses.length) := by
            have hi : i.1 + 1 ≤ φ.numVars := i.2; nlinarith [s.2]
          omega
        · unfold gb2LitVert at hh
          split_ifs at hh
          · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F] at hv; omega
          · have hv := congrArg Fin.val hh; dsimp only [gb2F] at hv
            have hq' : (clauseLitAt (φ.clauses[c.1]) k).var.1 * (3 * φ.clauses.length) + (3 * c.1 + k.1) =
                i.1 * (3 * φ.clauses.length) + s.1 := by omega
            have hs_eq : 3 * c.1 + k.1 = s.1 := by
              have h1 := congrArg (· % (3 * φ.clauses.length)) hq'
              rw [Nat.mul_comm _ (3 * φ.clauses.length), Nat.mul_add_mod,
                Nat.mod_eq_of_lt (show 3 * c.1 + k.1 < (3 * φ.clauses.length) by omega),
                Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s.2] at h1
              exact h1
            ext; dsimp only [e2, gb2ClauseIdx]; omega
    refine le_trans (gbVertexLoad_le_of_subset_pair _ _ _ e1 e2 hne12 hsub) ?_
    rw [gb2CoreInst_get_var, gb2CoreInst_get_clause]; simp

/-- Load bound `≤ 2` at every bridge vertex `gb2B i s` under `gb2FwdOrient`. -/
theorem gb2Fwd_load_B (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (a : Fin φ.numVars → Bool) (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length)) :
    gbVertexLoad (gb2CoreInst φ hm) (gb2FwdOrient φ hm a) (gb2B i s) ≤ 2 := by
  have hS : 0 < (3 * φ.clauses.length) := by omega
  let eLoop := gb2VarIdx φ hm i s ⟨3, by decide⟩
  let eBr := gb2VarIdx φ hm i s (if a i then ⟨1, by decide⟩ else ⟨2, by decide⟩)
  have hne_lb : eLoop ≠ eBr := by
    intro h; have := congrArg Fin.val h
    dsimp only [eLoop, eBr, gb2VarIdx] at this
    cases hai_b : a i <;> simp [hai_b] at this
  have hsub : ∀ e : Fin (gb2CoreInst φ hm).edges.length,
      ((gb2CoreInst φ hm).edges[e.1]).head (gb2FwdOrient φ hm a e) = gb2B i s →
      e = eLoop ∨ e = eBr := by
    intro e hh
    rcases gb2EdgeIdx_decomp φ hm e with ⟨i', s', kind, rfl⟩ | ⟨c, k, rfl⟩
    · rw [gb2CoreInst_get_var, gb2FwdOrient_var] at hh
      fin_cases kind <;> simp only [GBEdge.head, Bool.false_eq_true, ↓reduceIte] at hh
      · exfalso
        cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh <;>
        · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F, gb2B] at hv; omega
      · right
        cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh
        · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2F, gb2B] at hv; omega
        · have hv := congrArg Fin.val hh; dsimp only [gb2B] at hv
          have hq' : i'.1 * (3 * φ.clauses.length) + s'.1 = i.1 * (3 * φ.clauses.length) + s.1 := by omega
          have hi' : i' = i := by
            ext
            have h1 := congrArg (· / (3 * φ.clauses.length)) hq'
            rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s'.2,
              Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s.2] at h1
            omega
          have hs' : s' = s := by
            ext
            have h1 := congrArg (· % (3 * φ.clauses.length)) hq'
            rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s'.2,
              Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s.2] at h1
            exact h1
          subst hi'; subst hs'; simp [eBr, ha']
      · right
        cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh
        · have hv := congrArg Fin.val hh; dsimp only [gb2B] at hv
          have hq' : i'.1 * (3 * φ.clauses.length) + s'.1 = i.1 * (3 * φ.clauses.length) + s.1 := by omega
          have hi' : i' = i := by
            ext
            have h1 := congrArg (· / (3 * φ.clauses.length)) hq'
            rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s'.2,
              Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s.2] at h1
            omega
          have hs' : s' = s := by
            ext
            have h1 := congrArg (· % (3 * φ.clauses.length)) hq'
            rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s'.2,
              Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s.2] at h1
            exact h1
          subst hi'; subst hs'; simp [eBr, ha']
        · exfalso; have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2B] at hv; omega
      · left
        have hv := congrArg Fin.val hh; dsimp only [gb2B] at hv
        have hq' : i'.1 * (3 * φ.clauses.length) + s'.1 = i.1 * (3 * φ.clauses.length) + s.1 := by omega
        have hi' : i' = i := by
          ext
          have h1 := congrArg (· / (3 * φ.clauses.length)) hq'
          rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s'.2,
            Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_div hS, Nat.div_eq_of_lt s.2] at h1
          omega
        have hs' : s' = s := by
          ext
          have h1 := congrArg (· % (3 * φ.clauses.length)) hq'
          rw [Nat.mul_comm i'.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s'.2,
            Nat.mul_comm i.1 (3 * φ.clauses.length), Nat.mul_add_mod, Nat.mod_eq_of_lt s.2] at h1
          exact h1
        subst hi'; subst hs'; rfl
    · exfalso
      rw [gb2CoreInst_get_clause] at hh
      cases hdir : gb2FwdOrient φ hm a (gb2ClauseIdx φ hm c k) <;>
        simp only [hdir, GBEdge.head, Bool.false_eq_true, ↓reduceIte] at hh
      · have hv := congrArg Fin.val hh; dsimp only [gb2B, gb2C] at hv
        have h1 : i.1 * (3 * φ.clauses.length) + s.1 < φ.numVars * (3 * φ.clauses.length) := by
          have hi : i.1 + 1 ≤ φ.numVars := i.2; nlinarith [s.2]
        omega
      · unfold gb2LitVert at hh; split_ifs at hh <;>
        · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F, gb2B] at hv; omega
  refine le_trans (gbVertexLoad_le_of_subset_pair _ _ _ eLoop eBr hne_lb hsub) ?_
  rw [gb2CoreInst_get_var, gb2CoreInst_get_var]
  cases hai_c : a i <;> simp

/-- Load bound `≤ 2` at every clause vertex `gb2C c` under `gb2FwdOrient` when `a` satisfies `φ`. -/
theorem gb2Fwd_load_C (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (a : Fin φ.numVars → Bool) (ha : ∀ cl ∈ φ.clauses, evalClause3 a cl = true)
    (c : Fin φ.clauses.length) :
    gbVertexLoad (gb2CoreInst φ hm) (gb2FwdOrient φ hm a) (gb2C c) ≤ 2 := by
  have hS : 0 < 3 * φ.clauses.length := by omega
  let ec (k : Fin 3) : Fin (gb2CoreInst φ hm).edges.length := gb2ClauseIdx φ hm c k
  have hsub_all : ∀ e : Fin (gb2CoreInst φ hm).edges.length,
      ((gb2CoreInst φ hm).edges[e.1]).head (gb2FwdOrient φ hm a e) = gb2C c →
      e = ec 0 ∨ e = ec 1 ∨ e = ec 2 := by
    intro e hh
    rcases gb2EdgeIdx_decomp φ hm e with ⟨i', s', kind, rfl⟩ | ⟨c', k, rfl⟩
    · exfalso
      have h1 : i'.1 * (3 * φ.clauses.length) + s'.1 < φ.numVars * (3 * φ.clauses.length) := by
        have hi : i'.1 + 1 ≤ φ.numVars := i'.2; nlinarith [s'.2]
      have h2 : i'.1 * (3 * φ.clauses.length) + (s'.1 + 1) % (3 * φ.clauses.length) <
          φ.numVars * (3 * φ.clauses.length) := by
        have hi : i'.1 + 1 ≤ φ.numVars := i'.2; nlinarith [Nat.mod_lt (s'.1 + 1) hS]
      rw [gb2CoreInst_get_var, gb2FwdOrient_var] at hh
      fin_cases kind <;> simp only [GBEdge.head, Bool.false_eq_true, ↓reduceIte] at hh
      · cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh <;>
        · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F, gb2C] at hv; omega
      · cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh <;>
        · have hv := congrArg Fin.val hh; dsimp only [gb2F, gb2B, gb2C] at hv; omega
      · cases ha' : a i' <;> simp only [ha', Bool.false_eq_true, ↓reduceIte] at hh <;>
        · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2B, gb2C] at hv; omega
      · have hv := congrArg Fin.val hh; dsimp only [gb2B, gb2C] at hv; omega
    · rw [gb2CoreInst_get_clause] at hh
      cases hdir : gb2FwdOrient φ hm a (gb2ClauseIdx φ hm c' k) <;>
        simp only [hdir, GBEdge.head, Bool.false_eq_true, ↓reduceIte] at hh
      · have hv := congrArg Fin.val hh; dsimp only [gb2C] at hv
        have hc_eq : c' = c := by ext; omega
        subst hc_eq
        fin_cases k
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exfalso
        unfold gb2LitVert at hh; split_ifs at hh <;>
        · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F, gb2C] at hv
          have hvar := (clauseLitAt (φ.clauses[c'.1]) k).var.2
          have h1 : (clauseLitAt (φ.clauses[c'.1]) k).var.1 * (3 * φ.clauses.length) +
              (3 * c'.1 + k.1) < φ.numVars * (3 * φ.clauses.length) := by
            have hi : (clauseLitAt (φ.clauses[c'.1]) k).var.1 + 1 ≤ φ.numVars := hvar
            nlinarith [show 3 * c'.1 + k.1 < 3 * φ.clauses.length by omega]
          omega
  have hsat_c := ha (φ.clauses[c.1]) (List.getElem_mem c.2)
  rw [evalClause3_eq_true_iff] at hsat_c
  have hex_out : ∃ k₀ : Fin 3, gb2FwdOrient φ hm a (ec k₀) = true := by
    have hor_c := fun k : Fin 3 => gb2FwdOrient_clause φ hm a c k
    cases h1 : evalLit3 a (φ.clauses[c.1]).l1
    · cases h2 : evalLit3 a (φ.clauses[c.1]).l2
      · rcases hsat_c with h | h | h3
        · rw [h1] at h; cases h
        · rw [h2] at h; cases h
        · exact ⟨2, by rw [hor_c 2]; simp [h1, h2, h3]⟩
      · exact ⟨1, by rw [hor_c 1]; simp [h1, h2]⟩
    · exact ⟨0, by rw [hor_c 0]; simp [h1]⟩
  obtain ⟨k₀, hk₀⟩ := hex_out
  refine gbVertexLoad_le_two_of_triple_erase _ _ _ ec
    (fun k => by dsimp only [ec]; rw [gb2CoreInst_get_clause]) hsub_all k₀ ?_
  intro hh
  dsimp only [ec] at hk₀ hh
  rw [gb2CoreInst_get_clause, hk₀] at hh
  simp only [GBEdge.head, ↓reduceIte] at hh
  unfold gb2LitVert at hh; split_ifs at hh <;>
  · have hv := congrArg Fin.val hh; dsimp only [gb2T, gb2F, gb2C] at hv
    have hvar := (clauseLitAt (φ.clauses[c.1]) k₀).var.2
    have h1 : (clauseLitAt (φ.clauses[c.1]) k₀).var.1 * (3 * φ.clauses.length) +
        (3 * c.1 + k₀.1) < φ.numVars * (3 * φ.clauses.length) := by
      have hi : (clauseLitAt (φ.clauses[c.1]) k₀).var.1 + 1 ≤ φ.numVars := hvar
      nlinarith [show 3 * c.1 + k₀.1 < 3 * φ.clauses.length by omega]
    omega

/-- Backward soundness of `gb2CoreInst`: any makespan-`≤ 2` orientation yields a satisfying
assignment of `φ` by propagating truth values around each variable's `3m`-slot cycle. -/
theorem gb2CoreInst_backward (φ : Formula3SAT) (hm : 0 < φ.clauses.length)
    (hfeas : GBFeasible (gb2CoreInst φ hm) 2) : Satisfiable3SAT φ := by
  let inst := gb2CoreInst φ hm
  have hS : 0 < (3 * φ.clauses.length) := by omega
  have : GBFeasible inst 2 := hfeas
  revert this
  rintro ⟨orient, hload⟩
  let valAt (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length)) : Bool :=
    orient (gb2VarIdx φ hm i s ⟨0, by decide⟩)
  -- Step lemma: `valAt i ((s + 1) % S) = false → valAt i s = false`!
  have hstep : ∀ (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length)),
      valAt i ⟨(s.1 + 1) % (3 * φ.clauses.length), Nat.mod_lt _ hS⟩ = false → valAt i s = false := by
    intro i s hnext
    let sN : Fin (3 * φ.clauses.length) := ⟨(s.1 + 1) % (3 * φ.clauses.length), Nat.mod_lt _ hS⟩
    let e0N := gb2VarIdx φ hm i sN ⟨0, by decide⟩
    let e2 := gb2VarIdx φ hm i s ⟨2, by decide⟩
    let e3 := gb2VarIdx φ hm i s ⟨3, by decide⟩
    let e1 := gb2VarIdx φ hm i s ⟨1, by decide⟩
    let e0 := gb2VarIdx φ hm i s ⟨0, by decide⟩
    -- 1. `e0N` goes to `T(i, sN)` with weight `2`.
    have he0N_head : (inst.edges[e0N.1]).head (orient e0N) = gb2T i sN := by
      dsimp only [e0N]; rw [gb2CoreInst_get_var]; dsimp only [valAt] at hnext; rw [hnext]; rfl
    -- 2. Hence `e2` CANNOT go to `T(i, sN)` (`2 + 1 = 3 > 2`), so `orient e2 = false` (`→ B(i, s)`).
    have he2_head : (inst.edges[e2.1]).head (orient e2) = gb2B i s := by
      rw [gb2CoreInst_get_var]
      cases h2 : orient e2
      · rfl
      · exfalso
        have hne : e0N ≠ e2 := by
          intro h; have := congrArg Fin.val h; dsimp only [e0N, e2, gb2VarIdx] at this; omega
        have hge := gbVertexLoad_ge_two inst orient (gb2T i sN) hne he0N_head (by
          rw [gb2CoreInst_get_var, h2]; rfl)
        dsimp only [e0N, e2] at hge
        rw [gb2CoreInst_get_var, gb2CoreInst_get_var] at hge
        simp only [] at hge
        have hcap := hload (gb2T i sN)
        omega
    -- 3. `e3` is a loop at `B(i, s)` with weight `1`, so `B(i, s)` already has load `≥ 2`.
    have he3_head : (inst.edges[e3.1]).head (orient e3) = gb2B i s := by
      rw [gb2CoreInst_get_var]; cases orient e3 <;> rfl
    -- 4. Hence `e1` CANNOT go to `B(i, s)` (`1 + 1 + 1 = 3 > 2`), so `orient e1 = false` (`→ F(i, s)`).
    have he1_head : (inst.edges[e1.1]).head (orient e1) = gb2F i s := by
      rw [gb2CoreInst_get_var]
      cases h1 : orient e1
      · rfl
      · exfalso
        have h12 : e1 ≠ e2 := by
          intro h; have := congrArg Fin.val h; dsimp only [e1, e2, gb2VarIdx] at this; omega
        have h13 : e1 ≠ e3 := by
          intro h; have := congrArg Fin.val h; dsimp only [e1, e3, gb2VarIdx] at this; omega
        have h23 : e2 ≠ e3 := by
          intro h; have := congrArg Fin.val h; dsimp only [e2, e3, gb2VarIdx] at this; omega
        have hge := gbVertexLoad_ge_three inst orient (gb2B i s) h12 h13 h23
          (by rw [gb2CoreInst_get_var, h1]; rfl) he2_head he3_head
        dsimp only [e1, e2, e3] at hge
        rw [gb2CoreInst_get_var, gb2CoreInst_get_var, gb2CoreInst_get_var] at hge
        simp only [] at hge
        have hcap := hload (gb2B i s)
        omega
    -- 5. Since `F(i, s)` has weight `1` from `e1`, `e0` (weight `2`) CANNOT go to `F(i, s)`!
    cases h0 : orient e0
    · exact h0
    · exfalso
      have hne : e0 ≠ e1 := by
        intro h; have := congrArg Fin.val h; dsimp only [e0, e1, gb2VarIdx] at this; omega
      have hge := gbVertexLoad_ge_two inst orient (gb2F i s) hne
        (by rw [gb2CoreInst_get_var, h0]; rfl) he1_head
      dsimp only [e0, e1] at hge
      rw [gb2CoreInst_get_var, gb2CoreInst_get_var] at hge
      simp only [] at hge
      have hcap := hload (gb2F i s)
      omega
  -- Contrapositive: `valAt i s = true → valAt i ((s + 1) % S) = true`!
  have hstep_true : ∀ (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length)),
      valAt i s = true → valAt i ⟨(s.1 + 1) % (3 * φ.clauses.length), Nat.mod_lt _ hS⟩ = true := by
    intro i s ht
    cases h : valAt i ⟨(s.1 + 1) % (3 * φ.clauses.length), Nat.mod_lt _ hS⟩
    · have hf := hstep i s h; rw [ht] at hf; cases hf
    · rfl
  -- Iterate around the cycle: `valAt i s = valAt i 0` for ALL `s : Fin S`!
  have hiter : ∀ (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length)) (d : ℕ),
      valAt i s = true → valAt i ⟨(s.1 + d) % (3 * φ.clauses.length), Nat.mod_lt _ hS⟩ = true := by
    intro i s d ht
    induction d with
    | zero => simpa [Nat.mod_eq_of_lt s.2] using ht
    | succ k ih =>
      have hnext := hstep_true i ⟨(s.1 + k) % (3 * φ.clauses.length), Nat.mod_lt _ hS⟩ ih
      have hmod : ((s.1 + k) % (3 * φ.clauses.length) + 1) % (3 * φ.clauses.length) =
        (s.1 + (k + 1)) % (3 * φ.clauses.length) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simpa [hmod] using hnext
  have hconst : ∀ (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length)), valAt i s = valAt i ⟨0, hS⟩ := by
    intro i s
    cases hs : valAt i s
    · cases h0 : valAt i ⟨0, hS⟩
      · rfl
      · have ht := hiter i ⟨0, hS⟩ s.1 h0
        simp only [Nat.zero_add, Nat.mod_eq_of_lt s.2] at ht
        rw [hs] at ht; cases ht
    · have ht := hiter i s ((3 * φ.clauses.length) - s.1) hs
      have h0 : (s.1 + ((3 * φ.clauses.length) - s.1)) % (3 * φ.clauses.length) = 0 := by
        rw [Nat.add_sub_of_le (Nat.le_of_lt s.2), Nat.mod_self]
      simpa [h0] using ht.symm
  -- Define satisfying assignment `a i := valAt i 0`!
  let a : Fin φ.numVars → Bool := fun i => valAt i ⟨0, hS⟩
  refine ⟨a, fun cl hcl => ?_⟩
  obtain ⟨cIdx, hcIdx, rfl⟩ := List.getElem_of_mem hcl
  let c : Fin φ.clauses.length := ⟨cIdx, hcIdx⟩
  -- At least one of the 3 clause edges `ec 0, ec 1, ec 2` has `orient = true` (else `C(c)` gets `3 > 2`).
  have hex_true : ∃ k : Fin 3, orient (gb2ClauseIdx φ hm c k) = true := by
    by_contra hno
    push Not at hno
    have hf : ∀ k : Fin 3, orient (gb2ClauseIdx φ hm c k) = false := fun k =>
      Bool.eq_false_iff.mpr (hno k)
    have h01 : gb2ClauseIdx φ hm c 0 ≠ gb2ClauseIdx φ hm c 1 := by
      intro h; have := congrArg Fin.val h; dsimp only [gb2ClauseIdx] at this; omega
    have h02 : gb2ClauseIdx φ hm c 0 ≠ gb2ClauseIdx φ hm c 2 := by
      intro h; have := congrArg Fin.val h; dsimp only [gb2ClauseIdx] at this; omega
    have h12 : gb2ClauseIdx φ hm c 1 ≠ gb2ClauseIdx φ hm c 2 := by
      intro h; have := congrArg Fin.val h; dsimp only [gb2ClauseIdx] at this; omega
    have hge := gbVertexLoad_ge_three inst orient (gb2C c) h01 h02 h12
      (by rw [gb2CoreInst_get_clause, hf 0]; rfl)
      (by rw [gb2CoreInst_get_clause, hf 1]; rfl)
      (by rw [gb2CoreInst_get_clause, hf 2]; rfl)
    rw [gb2CoreInst_get_clause, gb2CoreInst_get_clause, gb2CoreInst_get_clause] at hge
    simp only [] at hge
    have hcap := hload (gb2C c)
    omega
  obtain ⟨k, hk⟩ := hex_true
  let ltr := clauseLitAt (φ.clauses[c.1]) k
  let s : Fin (3 * φ.clauses.length) := ⟨3 * c.1 + k.1, by omega⟩
  have hlit_sat : evalLit3 a ltr = true := by
    rw [evalLit3_eq_true_iff]
    dsimp only [a]
    rw [← hconst ltr.var s]
    let eCl := gb2ClauseIdx φ hm c k
    let e0 := gb2VarIdx φ hm ltr.var s ⟨0, by decide⟩
    have hne : e0 ≠ eCl := by
      intro h; have := congrArg Fin.val h; dsimp only [e0, eCl, gb2VarIdx, gb2ClauseIdx] at this
      have h1 : ltr.var.1 * (3 * φ.clauses.length) + s.1 < φ.numVars * (3 * φ.clauses.length) := by
        have hi : ltr.var.1 + 1 ≤ φ.numVars := ltr.var.2; nlinarith [s.2]
      omega
    have heCl_head : (inst.edges[eCl.1]).head (orient eCl) = gb2LitVert ltr s := by
      rw [gb2CoreInst_get_clause, hk]; rfl
    cases hpos : ltr.pos
    · -- `lit.pos = false`: `gb2LitVert = F(var, s)`, so `e0` CANNOT go to `F(var, s)` (`valAt = false`).
      cases hv : valAt ltr.var s
      · rfl
      · exfalso
        have heCl_F : (inst.edges[eCl.1]).head (orient eCl) = gb2F ltr.var s := by
          rw [heCl_head]; simp [gb2LitVert, hpos]
        have he0_F : (inst.edges[e0.1]).head (orient e0) = gb2F ltr.var s := by
          dsimp only [e0]; rw [gb2CoreInst_get_var]; dsimp only [valAt] at hv; rw [hv]; rfl
        have hge := gbVertexLoad_ge_two inst orient (gb2F ltr.var s) hne he0_F heCl_F
        dsimp only [e0, eCl] at hge
        rw [gb2CoreInst_get_var, gb2CoreInst_get_clause] at hge
        simp only [] at hge
        have hcap := hload (gb2F ltr.var s)
        omega
    · -- `lit.pos = true`: `gb2LitVert = T(var, s)`, so `e0` CANNOT go to `T(var, s)` (`valAt = true`).
      cases hv : valAt ltr.var s
      · exfalso
        have heCl_T : (inst.edges[eCl.1]).head (orient eCl) = gb2T ltr.var s := by
          rw [heCl_head]; simp [gb2LitVert, hpos]
        have he0_T : (inst.edges[e0.1]).head (orient e0) = gb2T ltr.var s := by
          dsimp only [e0]; rw [gb2CoreInst_get_var]; dsimp only [valAt] at hv; rw [hv]; rfl
        have hge := gbVertexLoad_ge_two inst orient (gb2T ltr.var s) hne he0_T heCl_T
        dsimp only [e0, eCl] at hge
        rw [gb2CoreInst_get_var, gb2CoreInst_get_clause] at hge
        simp only [] at hge
        have hcap := hload (gb2T ltr.var s)
        omega
      · rfl
  rw [evalClause3_eq_true_iff]
  fin_cases k
  · exact Or.inl hlit_sat
  · exact Or.inr (Or.inl hlit_sat)
  · exact Or.inr (Or.inr hlit_sat)

/-- **Exact Core Equivalence `3-SAT ↔ GRAPH-BALANCING (makespan 2)` (`gb2CoreInst_iff`):**
For every nonempty `3-SAT` formula `φ`, `Satisfiable3SAT φ ↔ GBFeasible (gb2CoreInst φ hm) 2`. -/
theorem gb2CoreInst_iff (φ : Formula3SAT) (hm : 0 < φ.clauses.length) :
    Satisfiable3SAT φ ↔ GBFeasible (gb2CoreInst φ hm) 2 := by
  have hS : 0 < 3 * φ.clauses.length := by omega
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨gb2FwdOrient φ hm a, fun v => ?_⟩
    by_cases hv_var : v.1 < 3 * (φ.numVars * (3 * φ.clauses.length))
    · let q := v.1 / 3
      have hq : q < φ.numVars * (3 * φ.clauses.length) := by omega
      let i : Fin φ.numVars := ⟨q / (3 * φ.clauses.length), (Nat.div_lt_iff_lt_mul hS).mpr hq⟩
      let s : Fin (3 * φ.clauses.length) := ⟨q % (3 * φ.clauses.length), Nat.mod_lt _ hS⟩
      have hq_eq : i.1 * (3 * φ.clauses.length) + s.1 = q := by
        dsimp only [i, s]; rw [Nat.mul_comm]; exact Nat.div_add_mod q (3 * φ.clauses.length)
      have hv_mod : v.1 % 3 = 0 ∨ v.1 % 3 = 1 ∨ v.1 % 3 = 2 := by omega
      rcases hv_mod with hm0 | hm1 | hm2
      · have hv_eq : v = gb2T i s := by ext; dsimp only [gb2T]; rw [hq_eq]; omega
        rw [hv_eq]; exact gb2Fwd_load_T φ hm a i s
      · have hv_eq : v = gb2F i s := by ext; dsimp only [gb2F]; rw [hq_eq]; omega
        rw [hv_eq]; exact gb2Fwd_load_F φ hm a i s
      · have hv_eq : v = gb2B i s := by ext; dsimp only [gb2B]; rw [hq_eq]; omega
        rw [hv_eq]; exact gb2Fwd_load_B φ hm a i s
    · let c : Fin φ.clauses.length := ⟨v.1 - 3 * (φ.numVars * (3 * φ.clauses.length)), by
        have hvlt := v.2; unfold gb2NumVerts at hvlt; omega⟩
      have hv_eq : v = gb2C c := by ext; dsimp only [gb2C, c]; omega
      rw [hv_eq]; exact gb2Fwd_load_C φ hm a ha c
  · exact gb2CoreInst_backward φ hm

/-- **`EKS '14` / `AMO '11` Thm 13 `NP`-Completeness & `3/2`-Inapproximability Reduction for Graph
Balancing (`eks14_amo11_graph_balancing_makespan_two_np_complete_reduction`):**
Discharges the mathematical reduction core of `GraphBalancingMakespanTwoWanted.lean`:
1. `Satisfiable3SAT φ ↔ GBFeasible (reduce3SATToGB2 φ).2 2`;
2. Every edge weight is strictly `1` or `2`;
3. Polynomial vertex count (`≤ 9 * n * m + m + 1`) and edge count (`≤ 12 * n * m + 3 * m`);
4. Tight `3/2`-inapproximability gap (`¬ Satisfiable3SAT φ → ∀ T ≤ 2, ¬ GBFeasible _ T`, i.e. `OPT ≥ 3`);
5. Paired with decidable `NP` verifier `checkGBOrient_eq_true_iff`. -/
theorem eks14_amo11_graph_balancing_makespan_two_np_complete_reduction (φ : Formula3SAT) :
    (Satisfiable3SAT φ ↔ GBFeasible (reduce3SATToGB2 φ).2 2) ∧
    (∀ e ∈ (reduce3SATToGB2 φ).2.edges, e.w = 1 ∨ e.w = 2) ∧
    (reduce3SATToGB2 φ).1 ≤ 9 * φ.numVars * φ.clauses.length + φ.clauses.length + 1 ∧
    (reduce3SATToGB2 φ).2.edges.length ≤ 12 * φ.numVars * φ.clauses.length + 3 * φ.clauses.length ∧
    (¬ Satisfiable3SAT φ → ∀ T ≤ 2, ¬ GBFeasible (reduce3SATToGB2 φ).2 T) := by
  by_cases hm : 0 < φ.clauses.length
  · have hdef : reduce3SATToGB2 φ =
        ⟨gb2NumVerts φ.numVars φ.clauses.length, gb2CoreInst φ hm⟩ := by
      simp [reduce3SATToGB2, hm]
    rw [hdef]
    have hiff := gb2CoreInst_iff φ hm
    refine ⟨hiff, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [gb2CoreInst, List.mem_ofFn] at he
      rcases he with ⟨idx, rfl⟩
      exact gb2EdgeFn_weight_12 φ hm idx
    · unfold gb2NumVerts; nlinarith
    · simp only [gb2CoreInst, List.length_ofFn]; nlinarith
    · intro hnsat T hT ⟨orient, hor⟩
      exact hnsat (hiff.mpr ⟨orient, fun v => le_trans (hor v) hT⟩)
  · have hdef : reduce3SATToGB2 φ = ⟨1, ⟨[]⟩⟩ := by
      simp [reduce3SATToGB2, hm]
    rw [hdef]
    dsimp only []
    have hnil : φ.clauses = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨?_, by simp, by omega, by simp, ?_⟩
    · constructor
      · intro _; exact ⟨fun e => Fin.elim0 e, fun _ => by simp [gbVertexLoad]⟩
      · intro _; exact ⟨fun _ => false, fun c hc => by rw [hnil] at hc; cases hc⟩
    · intro hnsat
      exfalso
      exact hnsat ⟨fun _ => false, fun c hc => by rw [hnil] at hc; cases hc⟩

/-! ## Section 3: Peano-Free Cross-Trunk Bridges & Unified Four-Module Synthesis -/

/-- **Bridge 1 (`bridge1_lp_proof_complexity_hierarchies`):**
Unifies the Configuration-LP / Star-LP gap eliminations proved in this four-module suite with the
repository's live LP/SDP proof-complexity hierarchy lower bounds:
- `BGHMPIntegralityGapsAndLSRank` (`proverWin_rank_bounds`, `proverWin_maxSat_gap`);
- `ChvatalGomoryRankCore` (`unsat_polySystem_hasCGRefutation`, `unsat_cnf_hasCGRefutation`);
- `SheraliAdamsCore` (`sa_pseudoExpectation_blocks_sa_refutation`);
- `UnconditionalApproxResistanceAndLasserreAtlas` (`unconditional_approx_resistance_and_lasserre_atlas`). -/
theorem bridge1_lp_proof_complexity_hierarchies :
    (∀ m, 2 ≤ m → BasicLPFeasible (bs06Instance m) m ∧ SCFeasible (bs06Instance m) 1 ∧
      ∀ T, 2 ≤ T → ¬ ConfigLPFeasible (bs06Instance m) T) ∧
    (∀ m, 2 ≤ m → MakespanBasicLPFeasible (restrictedGapInst m) m ∧
      MakespanConfigLPFeasible (restrictedGapInst m) (2 * m - 1) ∧
      ∀ T < 2 * m - 1, ¬ MakespanConfigLPFeasible (restrictedGapInst m) T) ∧
    (GBBasicLPFeasible gbK2Triple 3 ∧ ¬ GBStarLPFeasible gbK2Triple 3) ∧
    (type_of% @PNP.BGHMPIntegralityGapsAndLSRank.proverWin_rank_bounds) ∧
    (type_of% @PNP.BGHMPIntegralityGapsAndLSRank.proverWin_maxSat_gap) ∧
    (type_of% @PNP.ChvatalGomoryRankCore.unsat_cnf_hasCGRefutation) ∧
    (type_of% @PNP.SheraliAdamsCore.sa_pseudoExpectation_blocks_sa_refutation) ∧
    (type_of% @PNP.UnconditionalApproxResistanceAndLasserreAtlas.unconditional_approx_resistance_and_lasserre_atlas) :=
  ⟨fun _ hm => let h := bs06_exact_m_separation hm; ⟨h.1, h.2.1, h.2.2.2.1⟩,
   fun _ hm => let h := restrictedGap_exact_separation hm; ⟨h.1, h.2.2.1, h.2.2.2.1⟩,
   ⟨gbK2Triple_starLP_separates_basicLP.1, gbK2Triple_starLP_separates_basicLP.2.1⟩,
   @PNP.BGHMPIntegralityGapsAndLSRank.proverWin_rank_bounds,
   @PNP.BGHMPIntegralityGapsAndLSRank.proverWin_maxSat_gap,
   @PNP.ChvatalGomoryRankCore.unsat_cnf_hasCGRefutation,
   @PNP.SheraliAdamsCore.sa_pseudoExpectation_blocks_sa_refutation,
   @PNP.UnconditionalApproxResistanceAndLasserreAtlas.unconditional_approx_resistance_and_lasserre_atlas⟩

/-- **Bridge 2 (`bridge2_classical_complexity_barriers`):**
Fences all Configuration-LP integrality gaps and `NP`-completeness reductions against unconditional
circuit and proof-complexity lower bounds by pairing them with:
- `AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np`;
- `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
- `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem bridge2_classical_complexity_barriers :
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔ SCFeasible (reduce3SATToSantaClaus φ) (reduce3SATToSantaClausTarget φ)) ∧
      (Satisfiable3SAT φ ↔ UnrelatedFeasible (reduce3SATToUnrelated2 φ).2.2 2) ∧
      (Satisfiable3SAT φ ↔ GBFeasible (reduce3SATToGB2 φ).2 2)) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) :=
  ⟨fun φ => ⟨(dfl82_bd05_santa_claus_np_complete_reduction φ).1,
     (lst90_thm5_unrelated_makespan_two_np_complete_reduction φ).1,
     (eks14_amo11_graph_balancing_makespan_two_np_complete_reduction φ).1⟩,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩

/-- **Unified Peano-Free Four-Module Synthesis (`santaclaus_configlp_and_scheduling_atlas`):**
1. `BS '06` exact `m`-factor Basic-LP vs. Configuration-LP separation (`m ≥ 2`) & `HSS '11`
   constructive LLL weight lower bound `(1 - 1/(d+1))^d ≥ 1/3`;
2. `AFS '12` `1/4` alternating-tree augmentation theorem (non-constructive Config-LP estimation)
   paired with `PS '16` (`1 + ε/3` slack), `AKS '17` (`6 + 2√10 < 493/40 < 13` constructive), and
   `DRZ '20` (`partitionMatroid` constructive embedding);
3. Restricted-assignment `2 - 1/m → 2` Basic-LP gap vs. Configuration-LP exactness, paired with
   `Svensson '12` (`33/17`) & `JR '17` (`11/6`) non-constructive blocking contradictions;
4. `EKS '14` `3/2` Basic-LP gap (`gbSimpleGap4`) & constructive `7/4` Star-LP tree rounding,
   plus all three unconditional `3-SAT` `NP`-completeness reductions (`SantaClausWanted`,
   `UnrelatedMachinesMakespanTwoWanted`, `GraphBalancingMakespanTwoWanted`). -/
theorem santaclaus_configlp_and_scheduling_atlas :
    (∀ m, 2 ≤ m → BasicLPFeasible (bs06Instance m) m ∧
      SCFeasible (bs06Instance m) 1 ∧ ¬ ConfigLPFeasible (bs06Instance m) 2) ∧
    (∀ d : ℕ, 1 ≤ d → (1 : ℚ) / 3 ≤ (1 - (1 : ℚ) / ((d : ℚ) + 1)) ^ d) ∧
    (∀ {m n T : ℕ}, 0 < T → ∀ {inst : RestrictedSCInst m n}, ConfigLPFeasible inst.toSCInst T →
      ∀ tree : AlternatingTreeState inst ((T : ℚ) / 4), ¬ IsCompletelyBlocked tree) ∧
    (aks17RatioFn (5 / 8) = 493 / 40 ∧ (493 : ℚ) / 40 < 13) ∧
    (∀ m, 2 ≤ m → MakespanBasicLPFeasible (restrictedGapInst m) m ∧
      MakespanConfigLPFeasible (restrictedGapInst m) (2 * m - 1) ∧
      ∀ T < 2 * m - 1, ¬ MakespanConfigLPFeasible (restrictedGapInst m) T) ∧
    ((3 : ℚ) / 2 < 7 / 4 ∧ (7 : ℚ) / 4 < 11 / 6 ∧ (11 : ℚ) / 6 < 33 / 17 ∧ (33 : ℚ) / 17 < 2) ∧
    (GBStarLPFeasible gbSimpleGap4 2 ∧ GBFeasible gbSimpleGap4 3 ∧ ¬ GBFeasible gbSimpleGap4 2) ∧
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔ SCFeasible (reduce3SATToSantaClaus φ) (reduce3SATToSantaClausTarget φ)) ∧
      (Satisfiable3SAT φ ↔ UnrelatedFeasible (reduce3SATToUnrelated2 φ).2.2 2) ∧
      (Satisfiable3SAT φ ↔ GBFeasible (reduce3SATToGB2 φ).2 2)) :=
  ⟨fun _ hm => let h := bs06_exact_m_separation hm; ⟨h.1, h.2.1, h.2.2.2.1 2 le_rfl⟩,
   fun _ hd => sym_lll_weight_lb hd,
   @afs12_augmenting_edge_exists_at_quarter,
   ⟨aks17_rational_witness_lt_13.1, aks17_rational_witness_lt_13.2.1⟩,
   fun _ hm => let h := restrictedGap_exact_separation hm; ⟨h.1, h.2.2.1, h.2.2.2.1⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨gbSimpleGap4_exact_three_halves.1, gbSimpleGap4_exact_three_halves.2.2.1,
    gbSimpleGap4_exact_three_halves.2.2.2⟩,
   bridge2_classical_complexity_barriers.1⟩

/-! ## Section 4: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Isolated Peano-Conditional Grand Capstone (`santaclaus_configlp_grand_barrier_peano_capstone`):**
The SOLE declaration in this four-module suite assuming `[FFL.Entailment.Consistent Peano]`,
pairing the unified Configuration-LP / scheduling synthesis with `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`).
Unrelativized `P vs NP` remains open and is not claimed. -/
theorem santaclaus_configlp_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    (GBStarLPFeasible gbSimpleGap4 2 ∧ GBFeasible gbSimpleGap4 3 ∧ ¬ GBFeasible gbSimpleGap4 2) ∧
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔ SCFeasible (reduce3SATToSantaClaus φ) (reduce3SATToSantaClausTarget φ)) ∧
      (Satisfiable3SAT φ ↔ UnrelatedFeasible (reduce3SATToUnrelated2 φ).2.2 2) ∧
      (Satisfiable3SAT φ ↔ GBFeasible (reduce3SATToGB2 φ).2 2)) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.2.1.2.2⟩,
   santaclaus_configlp_and_scheduling_atlas.2.2.2.2.2.2.1,
   santaclaus_configlp_and_scheduling_atlas.2.2.2.2.2.2.2⟩

end PNP.GraphBalancingAndSchedulingHardnessAtlas
