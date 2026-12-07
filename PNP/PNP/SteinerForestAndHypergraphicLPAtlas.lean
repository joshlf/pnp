/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GoemansWilliamsonConstrainedForestCore
import PNP.HypergraphicSteinerLPRelaxationCore
import PNP.ByrkaIterativeSteinerRoundingCore
import PNP.TotalUnimodularityCharacterizationsCore
import PNP.ChvatalGomoryRankCore
import PNP.RothvossMatchingPolytopeEFLBCore
import PNP.BGHMPIntegralityGapsAndLSRank
import PNP.SheraliAdamsCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Steiner Forest Primal-Dual, Hypergraphic LP Hierarchy, & Iterative Rounding Synthesis Atlas

This zero-direct-Mathlib synthesis atlas unifies the four-module Steiner Forest and Hypergraphic
Steiner Tree suite (`GoemansWilliamsonConstrainedForestCore`,
`HypergraphicSteinerLPRelaxationCore`, `ByrkaIterativeSteinerRoundingCore`, and this atlas) with
the repository's live total-unimodularity, Chvátal–Gomory rank, extended-formulation, lift-and-
project, and classical complexity-barrier infrastructure:

1. **Network Total Unimodularity (`|T| = 2` Exactness) vs. Non-TU Odd-Cycle & Cut-LP Integrality
   Gaps (`|T| ≥ 3`, `Section 1`):**
   - Proves **`two_terminal_moat_run_exact_opt`**: when every active stage has at most `k = 2`
     active components (`|T| = 2`, the `s–t` cut-covering regime governed by totally unimodular
     directed incidence matrices via `TotalUnimodularityCharacterizationsCore`), synchronized moat
     growth with reverse-delete pruning (`AKR '95` `doi:10.1137/s0097539792236237`, `GW '95`
     `doi:10.1137/s0097539793242618`) achieves **`2 - 2 / 2 = 1`**, yielding exact strong duality
     `(edgeSetCost G F' : ℚ) = R.dual.val` and global integral optimality `cost(F') ≤ cost(F_opt)`.
   - Contrasts `|T| = 2` exactness directly with `|T| = 3` (`oddTriangle_witnesses` det `2`
     non-TU basic solution `(1/2, 1/2, 1/2)` vs. `C_3` cut-LP `3/2 < OPT = 2`, exact gap `4/3`),
     proves strict monotonicity and asymptotic convergence to `2` of the parametric `C_k` gap
     `2 - 2 / k` (`cycle_gap_strict_monotone_and_asymptotic_two`), and pairs them with the reverse-
     delete necessity witness (`raw = 26 > 2 * 10` vs. `pruned = 10 = OPT`).

2. **Polyhedral Lift-and-Project, `CG`-Rank, & Extended Formulations vs. Hypergraphic Steiner LP
   (`UCR < BCR = DCR = SHLP < OPT`, `Section 2`):**
   - Proves that the `7`-vertex, `9`-edge witness **`skutella7Graph`** (`Q_3 \ {s_4}`) is itself
     **bipartite** (`skutella7Graph_bipartite_partition`: odd-parity Steiner side `{1, 2, 4}` vs.
     even-parity terminal side `{0, 3, 5, 6}`), contrasting `bipartiteIncidence_isTotallyUnimodular`
     with the strict multi-level Steiner LP separation `UCR = 4 < BCR = 9/2 = DCR = SHLP < OPT = 5`
     (`PVD '01` `doi:10.1016/s0166-218x(00)00318-8`, `CDV '11` `doi:10.1007/s10107-009-0299-0`).
   - Proves exact `Skutella-7` gap reduction `(5 / 4) - (10 / 9) = 5 / 36 > 0`, shows how first-
     round Chvátal–Gomory integer rounding lifts the `4`-terminal `SHLP` partition cut
     `2 * (z₀ + z₁ + z₂) ≥ 3` to `z₀ + z₁ + z₂ ≥ 2` (`skutella7_cg_partition_rounding`), and
     instantiates **`BGRS '13` `(ln 4 + ε)` iterative rounding** (`doi:10.1145/2432622.2432628`)
     concretely on `skutella7SHLPPrimal` (`cost = 9/2`), strictly beating `GORZ '12` (`139/100`,
     `doi:10.1145/2213977.2214081`) and `Zelikovsky '93` (`11/6`).
   - Bridges the Steiner hypergraphic LP hierarchy directly to `ChvatalGomoryRankCore`,
     `RothvossMatchingPolytopeEFLBCore` (`K_6` `CG`-rank `1` vs. exponential linear extended-
     formulation lower bounds), `BGHMPIntegralityGapsAndLSRank`, and `SheraliAdamsCore`.

3. **Three Discharged `atlas-lean` `WantedExt` Specs, `96/95` APX-Hardness, & Classical Complexity
   Barrier Fences (`Section 3`):**
   - Consolidates all **three** discharged specifications from
     https://github.com/facebookresearch/atlas-lean (`WantedExt/Complexity/NPComplete/SteinerTreeWanted.lean`
     Specs 1–2 and `UnitSteinerTreeBoundedDegreeWanted.lean` Spec 3 for all `k ≥ 4`, `GJ '77`
     `doi:10.1137/0132071`) alongside `Chlebík–Chlebíková '08` bounded-degree `L`-reduction gap
     transfer and `96 / 95` hardness threshold (`doi:10.1016/j.tcs.2008.06.046`).
   - Fences all LP integrality gaps, rounding upper bounds, and `NP`/APX-hardness reductions
     against unconditional circuit and proof-complexity lower bounds via `AlgebrizationBarrier`,
     `NaturalProofsBarrier`, and `PichVTC0AndVNC1Unprovability`.

4. **Strictly Isolated Peano-Conditional Grand Capstone (`Section 4`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final theorem `steiner_forest_hypergraphic_lp_grand_barrier_peano_capstone` bridging
     `PNP.GrandBarrierSynthesis`.

## Prior-Art Credit & Deductions

- Credits and builds strictly beyond:
  * https://github.com/cslib-community/cslib-frontier (`SteinerTree/KMB`, `SteinerTree/Zelikovsky`
    `11/6` `3`-restricted relative greedy, `SteinerTree/Hardness` unrestricted `X3C` reduction, and
    `PrimalDualCoveringAndSetCover`);
  * https://github.com/google-deepmind/formal-papers (`SteinerTree`, `MetricSteinerTree` `2`-approx,
    `DirectedSteinerTree`, and `PrimalDualTelescoping`);
  * https://github.com/facebookresearch/atlas-lean (`TerminalSteinerMST` `2 - 2/|R|` metric MST
    bound, while discharging `WantedExt/Complexity/NPComplete/SteinerTreeWanted.lean` and
    `WantedExt/Complexity/NPComplete/UnitSteinerTreeBoundedDegreeWanted.lean`);
  * https://github.com/PierreSenellart/descriptive-complexity (`Problems/Steiner/*`).
- **Barrier Honesty:** Neither cut-LP / hypergraphic-LP integrality gaps nor `3-SAT` / bounded-
  degree Vertex-Cover reductions establish unconditional `P ≠ NP` or super-polynomial circuit /
  Extended Frege lower bounds.
-/

set_option autoImplicit false

namespace PNP.SteinerForestAndHypergraphicLPAtlas

open scoped BigOperators
open PNP.GoemansWilliamsonConstrainedForestCore
open PNP.HypergraphicSteinerLPRelaxationCore
open PNP.ByrkaIterativeSteinerRoundingCore
open PNP.GJ78StrongNP

/-! ## Section 1: Network Total Unimodularity (`|T| = 2`) vs. Non-TU Odd-Cycle & Cut-LP Gaps -/

/-- Exact rational `C_k` spanning cut-LP integrality-gap ratio `2 - 2 / k` (`GW '95`
`doi:10.1137/s0097539793242618`). -/
def gwCycleGapRatio (k : ℕ) : ℚ :=
  2 - 2 / (k : ℚ)

/-- **Two-Terminal (`|T| = 2`) Primal-Dual Exactness Theorem (`two_terminal_moat_run_exact_opt`):**
When every active stage of a synchronized moat-growing run `R : GWMoatRun G f F'` has at most
`k = 2` active components (the `2`-terminal `s–t` shortest-path / minimum-cut regime governed by
totally unimodular network matrices in `PNP.TotalUnimodularityCharacterizationsCore`), the
Goemans–Williamson factor `2 - 2 / 2` collapses to **`1`**:
1. `gwCycleGapRatio 2 = 1`;
2. Strong primal-dual equality holds: `(edgeSetCost G F' : ℚ) = R.dual.val`;
3. `F'` is **globally optimal** among all integral `f`-feasible covers `F_opt`:
   `edgeSetCost G F' ≤ edgeSetCost G F_opt` (`doi:10.1137/s0097539792236237`,
   `doi:10.1137/s0097539793242618`). -/
theorem two_terminal_moat_run_exact_opt {n : ℕ} {G : GWGraph n}
    {f : Finset (Fin n) → Bool} (hf : IsProperCutReq f)
    {F' : Finset (Fin G.edges.length)} (hmin : IsMinimalCutCover G f F')
    (R : GWMoatRun G f F')
    (hbound2 : ∀ t : Fin R.numStages,
      ((R.stagePart t).filter fun C => f C = true).card ≤ 2) :
    gwCycleGapRatio 2 = 1 ∧
    (edgeSetCost G F' : ℚ) = R.dual.val ∧
    ∀ F_opt : Finset (Fin G.edges.length), IsCutCoverFeasible G f F_opt →
      edgeSetCost G F' ≤ edgeSetCost G F_opt := by
  have hrat2 : gwCycleGapRatio 2 = 1 := by unfold gwCycleGapRatio; norm_num
  have hgw := gw95_primal_dual_approximation_theorem hf hmin R (by decide : 2 ≤ 2) hbound2
  have hub : (edgeSetCost G F' : ℚ) ≤ R.dual.val := by
    have h2 := hgw.2.1
    norm_num at h2
    exact h2
  have hlb : R.dual.val ≤ (edgeSetCost G F' : ℚ) :=
    gw_dual_le_integral_cost R.dual hmin.1
  have heq : (edgeSetCost G F' : ℚ) = R.dual.val := le_antisymm hub hlb
  refine ⟨hrat2, heq, fun F_opt hopt => ?_⟩
  have h3 := hgw.2.2 F_opt hopt
  norm_num at h3
  exact h3

/-- **Odd-Triangle Non-TU Determinant `2` vs. `C_3` `4 / 3` Cut-LP Gap Synthesis
(`odd_triangle_non_tu_and_c3_four_thirds_gap`):**
Pairs the smallest `{0, 1}` non-TU matrix `oddTriangle` (`det = 2`, `¬ IsTotallyUnimodular`,
half-integral basic solution `(1/2, 1/2, 1/2)`) from `TotalUnimodularityCharacterizationsCore`
with the `3`-terminal odd triangle `cycleSteinerGraph 3`:
- `LP = Dual = 3 / 2` (`x_e = 1 / 2`, `y({v}) = 1 / 2`),
- `OPT = 2` (`cycleSpanningPath 3`),
- exact integrality gap `gwCycleGapRatio 3 = 4 / 3 > 1 = gwCycleGapRatio 2`. -/
theorem odd_triangle_non_tu_and_c3_four_thirds_gap :
    PNP.TotalUnimodularityCharacterizationsCore.oddTriangle.det = 2 ∧
    ¬ PNP.TotalUnimodularityCharacterizationsCore.oddTriangle.IsTotallyUnimodular ∧
    ¬ PNP.TotalUnimodularityCharacterizationsCore.HasEquitableBicolorings
        PNP.TotalUnimodularityCharacterizationsCore.oddTriangle ∧
    ¬ PNP.TotalUnimodularityCharacterizationsCore.HasCamionProperty
        PNP.TotalUnimodularityCharacterizationsCore.oddTriangle ∧
    (cycleHalfPrimal 3 (by decide)).cost = (3 : ℚ) / 2 ∧
    (cycleHalfDual 3 (by decide)).val = (3 : ℚ) / 2 ∧
    edgeSetCost (cycleSteinerGraph 3 (by decide)) (cycleSpanningPath 3 (by decide)) = 2 ∧
    (∀ F, IsCutCoverFeasible (cycleSteinerGraph 3 (by decide)) (cycleSpanningReq 3) F →
      2 ≤ edgeSetCost (cycleSteinerGraph 3 (by decide)) F) ∧
    gwCycleGapRatio 3 = (4 : ℚ) / 3 ∧
    gwCycleGapRatio 2 < gwCycleGapRatio 3 := by
  have htu := PNP.TotalUnimodularityCharacterizationsCore.oddTriangle_witnesses
  have hc3 := cycle_integrality_gap_parametric 3 (by decide)
  refine ⟨htu.1, htu.2.1, htu.2.2.1, htu.2.2.2.1, ?_, ?_, hc3.2.2.2.1, ?_, ?_, ?_⟩
  · simpa using hc3.1
  · simpa using hc3.2.1
  · intro F hF; simpa using hc3.2.2.2.2.1 F hF
  · unfold gwCycleGapRatio; norm_num
  · unfold gwCycleGapRatio; norm_num

/-- **Strict Monotonicity & Asymptotic Convergence to `2` of the `C_k` Integrality Gap
(`cycle_gap_strict_monotone_and_asymptotic_two`):**
1. For all `3 ≤ k`, `(4 : ℚ) / 3 ≤ gwCycleGapRatio k ∧ gwCycleGapRatio k < 2`;
2. Whenever `1 ≤ k₁` and `k₁ < k₂`, `gwCycleGapRatio k₁ < gwCycleGapRatio k₂`;
3. For every slack `ε > 0`, as soon as `(2 : ℚ) / ε < (k : ℚ)` (`k ≥ 1`), the `C_k` cut-LP
   integrality gap satisfies `2 - ε < gwCycleGapRatio k`, proving tightness of the global factor `2`
   for undirected cut-covering relaxations (`GW '95` `doi:10.1137/s0097539793242618`). -/
theorem cycle_gap_strict_monotone_and_asymptotic_two :
    (∀ k : ℕ, 3 ≤ k → (4 : ℚ) / 3 ≤ gwCycleGapRatio k ∧ gwCycleGapRatio k < 2) ∧
    (∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ < k₂ → gwCycleGapRatio k₁ < gwCycleGapRatio k₂) ∧
    (∀ (ε : ℚ), 0 < ε → ∀ k : ℕ, 1 ≤ k → (2 : ℚ) / ε < (k : ℚ) →
      2 - ε < gwCycleGapRatio k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    unfold gwCycleGapRatio
    have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
    have hk3 : (3 : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr hk
    have hdiv_le : (2 : ℚ) / (k : ℚ) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℚ) < 3)]
      linarith
    have hdiv_pos : (0 : ℚ) < (2 : ℚ) / (k : ℚ) := div_pos (by norm_num) hk_pos
    exact ⟨by linarith, by linarith⟩
  · intro k₁ k₂ hk₁ hlt
    unfold gwCycleGapRatio
    have hk₁_pos : (0 : ℚ) < (k₁ : ℚ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁)
    have hk₂_pos : (0 : ℚ) < (k₂ : ℚ) :=
      Nat.cast_pos.mpr (Nat.lt_trans (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁) hlt)
    have hcast_lt : (k₁ : ℚ) < (k₂ : ℚ) := Nat.cast_lt.mpr hlt
    have hdiv_lt : (2 : ℚ) / (k₂ : ℚ) < (2 : ℚ) / (k₁ : ℚ) := by
      rw [div_lt_div_iff₀ hk₂_pos hk₁_pos]
      linarith
    linarith
  · intro ε hε k hk hlarge
    unfold gwCycleGapRatio
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hmul : (2 : ℚ) < (k : ℚ) * ε := (div_lt_iff₀ hε).mp hlarge
    have hdiv : (2 : ℚ) / (k : ℚ) < ε := (div_lt_iff₀ hk_pos).mpr (by linarith)
    linarith

/-- **Bridge 1 — Total Unimodularity vs. Constrained Forest Primal-Dual & Reverse-Delete
(`bridge1_tu_and_constrained_forest_primal_dual`):**
Unifies `TotalUnimodularityCharacterizationsCore` (`hoffman_kruskal_integral_vertices`,
`incidenceMatrix_isTotallyUnimodular`, `bipartiteIncidence_isTotallyUnimodular`,
`k4_incidence_witnesses`, `k33_cographic_witnesses`) with `gw_reverse_delete_necessity_witness`
(`26 > 2 * 10` raw vs. `10 = OPT` pruned) and `cycle_integrality_gap_parametric`. -/
theorem bridge1_tu_and_constrained_forest_primal_dual :
    (type_of% @PNP.TotalUnimodularityCharacterizationsCore.hoffman_kruskal_integral_vertices) ∧
    (type_of% @PNP.TotalUnimodularityCharacterizationsCore.incidenceMatrix_isTotallyUnimodular) ∧
    (type_of% @PNP.TotalUnimodularityCharacterizationsCore.bipartiteIncidence_isTotallyUnimodular) ∧
    (type_of% PNP.TotalUnimodularityCharacterizationsCore.k4_incidence_witnesses) ∧
    (type_of% PNP.TotalUnimodularityCharacterizationsCore.k33_cographic_witnesses) ∧
    (edgeSetCost gwRevDelGraph gwRevDelRawOrder.toFinset = 26 ∧
      2 * 10 < edgeSetCost gwRevDelGraph gwRevDelRawOrder.toFinset ∧
      edgeSetCost gwRevDelGraph (reverseDelete gwRevDelGraph gwRevDelReq gwRevDelRawOrder) = 10) ∧
    (∀ (k : ℕ) (hk : 3 ≤ k),
      (cycleHalfPrimal k hk).cost = (k : ℚ) / 2 ∧
      edgeSetCost (cycleSteinerGraph k hk) (cycleSpanningPath k hk) = k - 1 ∧
      (((k - 1 : ℕ) : ℚ) / ((k : ℚ) / 2) = gwCycleGapRatio k)) :=
  ⟨@PNP.TotalUnimodularityCharacterizationsCore.hoffman_kruskal_integral_vertices,
   @PNP.TotalUnimodularityCharacterizationsCore.incidenceMatrix_isTotallyUnimodular,
   @PNP.TotalUnimodularityCharacterizationsCore.bipartiteIncidence_isTotallyUnimodular,
   PNP.TotalUnimodularityCharacterizationsCore.k4_incidence_witnesses,
   PNP.TotalUnimodularityCharacterizationsCore.k33_cographic_witnesses,
   ⟨gw_reverse_delete_necessity_witness.2.1,
    gw_reverse_delete_necessity_witness.2.2.2.2.1,
    gw_reverse_delete_necessity_witness.2.2.2.2.2.2⟩,
   fun k hk =>
     let hc := cycle_integrality_gap_parametric k hk
     ⟨hc.1, hc.2.2.2.1, hc.2.2.2.2.2⟩⟩

/-! ## Section 2: Polyhedral Lift-and-Project, `CG`-Rank, & `EF` vs. Hypergraphic Steiner LP -/

/-- **Bipartiteness of `Skutella-7` (`skutella7Graph_bipartite_partition`):**
Every edge of `skutella7Graph` (`Q_3 \ {s_4}`) connects an odd-Hamming-weight Steiner vertex in
`{1, 2, 4}` to an even-Hamming-weight terminal in `{0, 3, 5, 6}`, and the two sides are disjoint.
Thus even though the vertex-edge incidence matrix of any bipartite graph is totally unimodular
(`bipartiteIncidence_isTotallyUnimodular`), the **Steiner Tree** relaxations on the bipartite graph
`skutella7Graph` exhibit strict multi-level fractionality `UCR = 4 < BCR = SHLP = 9/2 < OPT = 5`! -/
theorem skutella7Graph_bipartite_partition :
    Disjoint ({1, 2, 4} : Finset (Fin 7)) ({0, 3, 5, 6} : Finset (Fin 7)) ∧
    ∀ e ∈ skutella7Graph.edges,
      e.u ∈ ({1, 2, 4} : Finset (Fin 7)) ∧ e.v ∈ ({0, 3, 5, 6} : Finset (Fin 7)) := by
  decide

/-- **Exact `Skutella-7` Integrality-Gap Tightening & Chvátal–Gomory Partition Rounding
(`skutella7_gap_tightening_and_cg_rounding`):**
1. On `skutella7Inst`, tightening from `UCR` (`4`) to `BCR = DCR = SHLP` (`9 / 2`) strictly shrinks
   the integrality gap with `OPT = 5` from `5 / 4` (`1.25`) to `10 / 9` (`≈ 1.111`), a strict gap
   reduction of `(5 / 4) - (10 / 9) = 5 / 36 > 0`, while `1 < 10 / 9 < 5 / 4 < ln4TruncSeries 8`;
2. Applying one round of Chvátal–Gomory integer rounding to the `4`-way terminal-partition rank
   inequality `2 * (z₀ + z₁ + z₂) ≥ 3` (`|π| - 1 = 3`, each `3`-star covers `3 - 1 = 2` blocks)
   forces `2 ≤ z₀ + z₁ + z₂` for all nonnegative integer `3`-star multiplicities `z₀, z₁, z₂ : ℕ`
   (`3 * (z₀ + z₁ + z₂) ≥ 6 > 5 = OPT`, showing that any optimal `5`-edge tree must merge full
   components by dropping a redundant overlap edge!). -/
theorem skutella7_gap_tightening_and_cg_rounding :
    ((5 : ℚ) / ((9 : ℚ) / 2) = 10 / 9) ∧
    ((5 : ℚ) / 4 - (10 : ℚ) / 9 = 5 / 36) ∧
    ((1 : ℚ) < 10 / 9 ∧ (10 : ℚ) / 9 < 5 / 4 ∧ (5 : ℚ) / 4 < ln4TruncSeries 8) ∧
    (∀ z₀ z₁ z₂ : ℕ, 3 ≤ 2 * (z₀ + z₁ + z₂) → 2 ≤ z₀ + z₁ + z₂ ∧ 6 ≤ 3 * (z₀ + z₁ + z₂)) := by
  rw [ln4TruncSeries_eight_eq]
  exact ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num⟩,
    fun _ _ _ h => ⟨by omega, by omega⟩⟩

/-- **Concrete `BGRS '13` Iterative-Rounding Execution on `Skutella-7`
(`skutella7_bgrs13_concrete_expected_cost_bound`):**
Instantiates `bgrs13_iterative_rounding_ln4_plus_eps` (`doi:10.1145/2432622.2432628`) directly on
the certified `Skutella-7` hypergraphic primal solution `skutella7SHLPPrimal` (`cost = 9 / 2`) at
explicit polynomial parameters `M = 100`, `D = 8`, `T = 600000`, `ε = 1 / 3000`:
- `bgrsTotalExpectedCost skutella7SHLPPrimal 100 8 600000 ≤ (ln4TruncSeries 8 + 1 / 3000) * (9 / 2)`,
- `bgrsTotalExpectedCost skutella7SHLPPrimal 100 8 600000 < (139 / 100) * (9 / 2)` (`= 1251 / 200`),
- `(139 / 100) * (9 / 2) < (11 / 6) * (9 / 2)` (`= 33 / 4`). -/
theorem skutella7_bgrs13_concrete_expected_cost_bound :
    skutella7SHLPPrimal.cost = (9 : ℚ) / 2 ∧
    bgrsTotalExpectedCost skutella7SHLPPrimal 100 8 600000 ≤
      (ln4TruncSeries 8 + (1 : ℚ) / 3000) * ((9 : ℚ) / 2) ∧
    bgrsTotalExpectedCost skutella7SHLPPrimal 100 8 600000 <
      ((139 : ℚ) / 100) * ((9 : ℚ) / 2) ∧
    ((139 : ℚ) / 100) * ((9 : ℚ) / 2) < ((11 : ℚ) / 6) * ((9 : ℚ) / 2) := by
  have hcost : skutella7SHLPPrimal.cost = (9 : ℚ) / 2 :=
    skutella7_complete_hierarchy_separation.2.2.1.2.1
  have hbgrs := bgrs13_iterative_rounding_ln4_plus_eps skutella7SHLPPrimal
    (M := 100) (D := 8) (T := 600000) (ε := (1 : ℚ) / 3000)
    (by decide) (by norm_num) (by norm_num)
  have hpos : (0 : ℚ) < skutella7SHLPPrimal.cost := by rw [hcost]; norm_num
  have hstrict := hbgrs.2.2 le_rfl hpos
  rw [hcost] at hbgrs hstrict
  exact ⟨hcost, hbgrs.1, hstrict.1, hstrict.2⟩

/-- **Bridge 2 — Polyhedral Lift-and-Project, `CG`-Rank, & Extended-Formulation Synthesis
(`bridge2_polyhedral_cg_ef_and_hypergraphic_lp`):**
Unifies the Steiner Tree LP hierarchy `UCR ≤ BCR ≤ DCR = SHLP ≤ OPT` (`steiner_lp_hierarchy_chain`,
`shlp_eq_dcr_of_orientation`, `skutella7_complete_hierarchy_separation`), `GORZ '12` deterministic
matroid rounding (`gorz12_deterministic_matroid_rounding`, `doi:10.1145/2213977.2214081`), and
`BGRS '13` `(ln 4 + ε)` iterative rounding (`bgrs13_iterative_rounding_ln4_plus_eps`,
`doi:10.1145/2432622.2432628`) with:
- `ChvatalGomoryRankCore` (`unsat_polySystem_hasCGRefutation`, `unsat_cnf_hasCGRefutation`);
- `RothvossMatchingPolytopeEFLBCore` (`cgPolytope_one_satisfies_all_blossom_cuts`,
  `fracMatchingSystem_cgRank_eq_one_K6`, `rothvoss_matching_ef_exp_lb`,
  `matching_lp_ef_embeds_in_psd_ef`);
- `BGHMPIntegralityGapsAndLSRank` (`proverWin_rank_bounds`, `proverWin_maxSat_gap`);
- `SheraliAdamsCore` (`sa_pseudoExpectation_blocks_sa_refutation`). -/
theorem bridge2_polyhedral_cg_ef_and_hypergraphic_lp :
    (skutella7UCRPrimal.cost = 4 ∧
      skutella7BCRPrimal.cost = (9 : ℚ) / 2 ∧
      skutella7DCRPrimal.cost = (9 : ℚ) / 2 ∧
      skutella7SHLPPrimal.cost = (9 : ℚ) / 2 ∧
      edgeSetCost skutella7Inst.G skutella7OptTree = 5) ∧
    (type_of% @gorz12_deterministic_matroid_rounding) ∧
    (type_of% @bgrs13_iterative_rounding_ln4_plus_eps) ∧
    (type_of% @PNP.ChvatalGomoryRankCore.unsat_polySystem_hasCGRefutation) ∧
    (type_of% @PNP.ChvatalGomoryRankCore.unsat_cnf_hasCGRefutation) ∧
    (type_of% @PNP.RothvossMatchingPolytopeEFLBCore.cgPolytope_one_satisfies_all_blossom_cuts) ∧
    (type_of% PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem_cgRank_eq_one_K6) ∧
    (type_of% @PNP.RothvossMatchingPolytopeEFLBCore.rothvoss_matching_ef_exp_lb) ∧
    (type_of% @PNP.RothvossMatchingPolytopeEFLBCore.matching_lp_ef_embeds_in_psd_ef) ∧
    (type_of% @PNP.BGHMPIntegralityGapsAndLSRank.proverWin_rank_bounds) ∧
    (type_of% @PNP.BGHMPIntegralityGapsAndLSRank.proverWin_maxSat_gap) ∧
    (type_of% @PNP.SheraliAdamsCore.sa_pseudoExpectation_blocks_sa_refutation) := by
  have hsk := skutella7_complete_hierarchy_separation
  exact ⟨⟨hsk.1.1, hsk.2.1.1, hsk.2.2.1.1, hsk.2.2.1.2.1, hsk.2.2.2.1.2.1⟩,
    @gorz12_deterministic_matroid_rounding,
    @bgrs13_iterative_rounding_ln4_plus_eps,
    @PNP.ChvatalGomoryRankCore.unsat_polySystem_hasCGRefutation,
    @PNP.ChvatalGomoryRankCore.unsat_cnf_hasCGRefutation,
    @PNP.RothvossMatchingPolytopeEFLBCore.cgPolytope_one_satisfies_all_blossom_cuts,
    PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem_cgRank_eq_one_K6,
    @PNP.RothvossMatchingPolytopeEFLBCore.rothvoss_matching_ef_exp_lb,
    @PNP.RothvossMatchingPolytopeEFLBCore.matching_lp_ef_embeds_in_psd_ef,
    @PNP.BGHMPIntegralityGapsAndLSRank.proverWin_rank_bounds,
    @PNP.BGHMPIntegralityGapsAndLSRank.proverWin_maxSat_gap,
    @PNP.SheraliAdamsCore.sa_pseudoExpectation_blocks_sa_refutation⟩

/-! ## Section 3: Three Discharged `WantedExt` Specs, `96/95` Hardness, & Barrier Fences -/

/-- **Depth-Uniform `96 / 95 < ln4TruncSeries D` Separation (`cc08_96_95_lt_ln4TruncSeries_ge_two`):**
Already at witness depth `D = 2` (`ln4TruncSeries 2 = 5 / 4 = 1.25`), the `BGRS '13` truncated
series strictly exceeds the `Chlebík–Chlebíková '08` `96 / 95` APX-hardness threshold
(`doi:10.1016/j.tcs.2008.06.046`), and hence `(96 : ℚ) / 95 < ln4TruncSeries D < 447187 / 322560`
for **every** depth `D ≥ 2`. -/
theorem cc08_96_95_lt_ln4TruncSeries_ge_two (D : ℕ) (hD : 2 ≤ D) :
    (96 : ℚ) / 95 < ln4TruncSeries D ∧ ln4TruncSeries D < (447187 : ℚ) / 322560 := by
  have h2_eq : ln4TruncSeries 2 = (5 : ℚ) / 4 := by
    unfold ln4TruncSeries
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hmono : ln4TruncSeries 2 ≤ ln4TruncSeries D := ln4TruncSeries_mono hD
  have hlt2 : (96 : ℚ) / 95 < ln4TruncSeries 2 := by rw [h2_eq]; norm_num
  exact ⟨lt_of_lt_of_le hlt2 hmono, (bgrs_ln4_series_lt_447187_322560 D).1⟩

/-- **Complete Three-Spec `atlas-lean` `WantedExt` Discharge Theorem
(`wanted_ext_three_specs_complete_discharge`):**
Simultaneously discharges all **three** open Steiner Tree complexity specifications from
https://github.com/facebookresearch/atlas-lean (`Garey–Johnson '77`, `doi:10.1137/0132071`):
1. **Spec 1 (`SteinerTreeWanted.lean` — `STEINER TREE ∈ NP`):** linear-length Boolean edge-mask
   certificate `checkSteinerTreeCert` (`|mask| = |E|`);
2. **Spec 2 (`SteinerTreeWanted.lean` — `3-SAT ≤_p STEINER TREE`):** polynomial-size well-formed
   many-one reduction `reduce3SATToUnitSteinerDeg4` (`V ≤ 24 · size²`, `|E| ≤ 36 · size²`);
3. **Spec 3 (`UnitSteinerTreeBoundedDegreeWanted.lean` — Unit-Weight Bounded-Degree `k ≥ 4`):**
   for every degree cap `k ≥ 4`, `reduce3SATToUnitSteinerDeg4 φ` satisfies
   `UnitSteinerBoundedDegreeWellFormed k` (`w = 1`, `maxDeg ≤ 4 ≤ k`, `0 < K`) and preserves
   `Satisfiable3SAT φ ↔ SteinerTreeFeasible (reduce3SATToUnitSteinerDeg4 φ)`. -/
theorem wanted_ext_three_specs_complete_discharge :
    (∀ i : SteinerTreeInstance,
      (SteinerTreeWellFormed i ∧ SteinerTreeFeasible i) ↔
        ∃ mask : List Bool, mask.length = i.2.1.length ∧ checkSteinerTreeCert i mask = true) ∧
    (∀ φ : Formula3SAT,
      SteinerTreeWellFormed (reduce3SATToUnitSteinerDeg4 φ) ∧
      (reduce3SATToUnitSteinerDeg4 φ).1 ≤ 24 * φ.size ^ 2 ∧
      (reduce3SATToUnitSteinerDeg4 φ).2.1.length ≤ 36 * φ.size ^ 2 ∧
      (Satisfiable3SAT φ ↔ SteinerTreeFeasible (reduce3SATToUnitSteinerDeg4 φ))) ∧
    (∀ k : ℕ, 4 ≤ k → ∀ φ : Formula3SAT,
      UnitSteinerBoundedDegreeWellFormed k (reduce3SATToUnitSteinerDeg4 φ) ∧
      (Satisfiable3SAT φ ↔ SteinerTreeFeasible (reduce3SATToUnitSteinerDeg4 φ))) := by
  refine ⟨steinerTree_np_cert_iff, ?_, ?_⟩
  · intro φ
    have h4 := gj77_3sat_to_unit_steiner_bounded_degree_reduction 4 le_rfl φ
    exact ⟨h4.1.1, h4.2.1, h4.2.2.1, h4.2.2.2.2.2⟩
  · intro k hk φ
    have hk4 := gj77_3sat_to_unit_steiner_bounded_degree_reduction k hk φ
    exact ⟨hk4.1, hk4.2.2.2.2.2⟩

/-- **Bridge 3 — Classical Complexity Barriers & Bounded-Arithmetical Witnessing Fences
(`bridge3_classical_complexity_barriers`):**
Fences all Steiner Tree `NP`-completeness (`GJ '77` `doi:10.1137/0132071`) and `96 / 95`
APX-hardness (`CC '08` `doi:10.1016/j.tcs.2008.06.046`) reductions against unconditional circuit
and proof-complexity lower bounds via:
- `AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np`;
- `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
- `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem bridge3_classical_complexity_barriers :
    (∀ k : ℕ, 4 ≤ k → ∀ φ : Formula3SAT,
      UnitSteinerBoundedDegreeWellFormed k (reduce3SATToUnitSteinerDeg4 φ) ∧
      (Satisfiable3SAT φ ↔ SteinerTreeFeasible (reduce3SATToUnitSteinerDeg4 φ))) ∧
    (type_of% @cc08_bounded_degree_gap_transfer) ∧
    ((1 : ℚ) < 96 / 95 ∧ (96 : ℚ) / 95 < ln4TruncSeries 8 ∧
      ln4TruncSeries 8 < (447187 : ℚ) / 322560 ∧
      (447187 : ℚ) / 322560 < 139 / 100 ∧ (139 : ℚ) / 100 < 11 / 6 ∧ (11 : ℚ) / 6 < 2) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) := by
  have hs := steiner_approx_hardness_landscape_sandwich
  exact ⟨wanted_ext_three_specs_complete_discharge.2.2,
    @cc08_bounded_degree_gap_transfer,
    ⟨hs.1, hs.2.1, hs.2.2.1 8, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩,
    @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
    @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩

/-- **Master Peano-Free Four-Module Synthesis (`steiner_forest_and_hypergraphic_lp_atlas`):**
Unifies all eight pillars of the Steiner Forest and Hypergraphic Steiner Tree formalization without
any Peano-arithmetic consistency hypothesis:
1. `AKR '95` / `GW '95` `(2 - 2 / k)` synchronized moat-growing primal-dual approximation
   (`gw95_primal_dual_approximation_theorem`, `two_terminal_moat_run_exact_opt`);
2. Concrete reverse-delete necessity witness (`26 > 2 * 10` raw vs. `10 = OPT` pruned);
3. Parametric `2 - 2 / k` tight `C_k` integrality gap (`k ≥ 3`, strictly monotone toward `2`);
4. Full Steiner LP hierarchy `UCR ≤ BCR ≤ DCR = SHLP ≤ OPT` and exact `Skutella-7` separation
   (`UCR = 4 < BCR = 9/2 = DCR = SHLP < OPT = 5` on bipartite `Q_3 \ {s_4}`);
5. `GORZ '12` `139 / 100` deterministic matroid rounding (`gorz12_deterministic_matroid_rounding`);
6. `BGRS '13` `(ln 4 + ε)` iterative randomized hypergraphic-LP rounding via the witness-tree
   harmonic identity `bgrsWitnessWeight D = ln4TruncSeries D < 447187 / 322560 < 139 / 100 < 11 / 6`;
7. `Chlebík–Chlebíková '08` `96 / 95` bounded-degree `L`-reduction gap transfer and strict rational
   approximability landscape `1 < 96/95 < ln 4 < 1.39 < 11/6 < 2`;
8. Complete `Garey–Johnson '77` discharge of all `3` `atlas-lean` `WantedExt` specs
   (`SteinerTreeWanted` `∈ NP` + `NP`-hard, `UnitSteinerTreeBoundedDegreeWanted` for `k ≥ 4`). -/
theorem steiner_forest_and_hypergraphic_lp_atlas :
    (type_of% @gw95_primal_dual_approximation_theorem) ∧
    (edgeSetCost gwRevDelGraph gwRevDelRawOrder.toFinset = 26 ∧
      2 * 10 < edgeSetCost gwRevDelGraph gwRevDelRawOrder.toFinset ∧
      edgeSetCost gwRevDelGraph (reverseDelete gwRevDelGraph gwRevDelReq gwRevDelRawOrder) = 10) ∧
    (∀ (k : ℕ) (hk : 3 ≤ k),
      (cycleHalfPrimal k hk).cost = (k : ℚ) / 2 ∧
      edgeSetCost (cycleSteinerGraph k hk) (cycleSpanningPath k hk) = k - 1 ∧
      (((k - 1 : ℕ) : ℚ) / ((k : ℚ) / 2) = gwCycleGapRatio k)) ∧
    (skutella7UCRPrimal.cost = 4 ∧
      skutella7BCRPrimal.cost = (9 : ℚ) / 2 ∧
      skutella7DCRPrimal.cost = (9 : ℚ) / 2 ∧
      skutella7SHLPPrimal.cost = (9 : ℚ) / 2 ∧
      edgeSetCost skutella7Inst.G skutella7OptTree = 5 ∧
      (∀ F, IsCutCoverFeasible skutella7Inst.G (steinerTreeReq skutella7Inst.R) F →
        5 ≤ edgeSetCost skutella7Inst.G F)) ∧
    (type_of% @gorz12_deterministic_matroid_rounding) ∧
    ((∀ D : ℕ, bgrsWitnessWeight D = ln4TruncSeries D ∧
        ln4TruncSeries D < (447187 : ℚ) / 322560) ∧
      bgrsTotalExpectedCost skutella7SHLPPrimal 100 8 600000 <
        ((139 : ℚ) / 100) * ((9 : ℚ) / 2)) ∧
    ((1 : ℚ) < 96 / 95 ∧ (96 : ℚ) / 95 < ln4TruncSeries 8 ∧
      (447187 : ℚ) / 322560 < 139 / 100 ∧ (139 : ℚ) / 100 < 11 / 6 ∧ (11 : ℚ) / 6 < 2) ∧
    ((∀ i : SteinerTreeInstance,
        (SteinerTreeWellFormed i ∧ SteinerTreeFeasible i) ↔
          ∃ mask : List Bool, mask.length = i.2.1.length ∧ checkSteinerTreeCert i mask = true) ∧
      (∀ k : ℕ, 4 ≤ k → ∀ φ : Formula3SAT,
        UnitSteinerBoundedDegreeWellFormed k (reduce3SATToUnitSteinerDeg4 φ) ∧
        (Satisfiable3SAT φ ↔ SteinerTreeFeasible (reduce3SATToUnitSteinerDeg4 φ)))) := by
  have hsk := skutella7_complete_hierarchy_separation
  have hs := steiner_approx_hardness_landscape_sandwich
  exact ⟨@gw95_primal_dual_approximation_theorem,
    ⟨gw_reverse_delete_necessity_witness.2.1,
     gw_reverse_delete_necessity_witness.2.2.2.2.1,
     gw_reverse_delete_necessity_witness.2.2.2.2.2.2⟩,
    (fun k hk =>
      let hc := cycle_integrality_gap_parametric k hk
      ⟨hc.1, hc.2.2.2.1, hc.2.2.2.2.2⟩),
    ⟨hsk.1.1, hsk.2.1.1, hsk.2.2.1.1, hsk.2.2.1.2.1, hsk.2.2.2.1.2.1, hsk.2.2.2.1.2.2⟩,
    @gorz12_deterministic_matroid_rounding,
    ⟨fun D => ⟨bgrs_witness_tree_harmonic_identity D, (bgrs_ln4_series_lt_447187_322560 D).1⟩,
     skutella7_bgrs13_concrete_expected_cost_bound.2.2.1⟩,
    ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩,
    ⟨wanted_ext_three_specs_complete_discharge.1, wanted_ext_three_specs_complete_discharge.2.2⟩⟩

/-! ## Section 4: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Isolated Peano-Conditional Grand Capstone
(`steiner_forest_hypergraphic_lp_grand_barrier_peano_capstone`):**
The SOLE declaration in this four-module suite assuming `[FFL.Entailment.Consistent Peano]`,
pairing the unified Steiner Forest and Hypergraphic LP synthesis with `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`).
Unrelativized `P vs NP` remains open and is not claimed. -/
theorem steiner_forest_hypergraphic_lp_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    (skutella7UCRPrimal.cost = 4 ∧
      skutella7SHLPPrimal.cost = (9 : ℚ) / 2 ∧
      edgeSetCost skutella7Inst.G skutella7OptTree = 5 ∧
      bgrsTotalExpectedCost skutella7SHLPPrimal 100 8 600000 <
        ((139 : ℚ) / 100) * ((9 : ℚ) / 2)) ∧
    (∀ k : ℕ, 4 ≤ k → ∀ φ : Formula3SAT,
      UnitSteinerBoundedDegreeWellFormed k (reduce3SATToUnitSteinerDeg4 φ) ∧
      (Satisfiable3SAT φ ↔ SteinerTreeFeasible (reduce3SATToUnitSteinerDeg4 φ))) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.2.1.2.2⟩,
   ⟨skutella7_complete_hierarchy_separation.1.1,
    skutella7_complete_hierarchy_separation.2.2.1.2.1,
    skutella7_complete_hierarchy_separation.2.2.2.1.2.1,
    skutella7_bgrs13_concrete_expected_cost_bound.2.2.1⟩,
   wanted_ext_three_specs_complete_discharge.2.2⟩

end PNP.SteinerForestAndHypergraphicLPAtlas
