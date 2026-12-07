/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jain–Vazirani (2001) `(1, 3)`-LMP Primal-Dual Metric Uncapacitated Facility Location Engine

This module formalizes the Lagrangian-Multiplier-Preserving (`(1, 3)`-LMP) primal-dual `3`-approximation
algorithm for Metric Uncapacitated Facility Location (`UFL`) of Kamal Jain and Vijay V. Vazirani,
*"Approximation algorithms for metric facility location and k-Median problems using the primal-dual
schema and Lagrangian relaxation"*, *Journal of the ACM* 48(2):274–296 (2001),
`doi:10.1145/375827.375845`.

## Main Components

1. **Metric UFL Instances, Bipartite `3`-Hop Triangle Inequality, and LP Weak Duality (`Section 1`):**
   - Formulates finite UFL instances `UFLInstance m n` over `ℚ` with `m` facilities and `n` clients,
     together with the bipartite `3`-hop metric axiom `IsThreeHopMetric`
     (`c(i₀, j) ≤ c(i', j) + c(i', j') + c(i₀, j')`) and its derivation from any symmetric
     pseudometric space embedding (`isThreeHopMetric_of_pseudometric_embedding`).
   - Formalizes both integral facility sets `I : Finset (Fin m)` (`facilityCost`, `optConnCostToOpen`)
     and the standard Balinski UFL linear programming relaxation `FractionalUFLSolution` (`y_i`,
     `x_{ij} ≤ y_i`, `∑_i x_{ij} = 1`) paired with dual client potentials `α : Fin n → ℚ` and edge
     contributions `dualContrib inst α i j = max 0 (α j - c_{ij})`.
   - Proves LP weak duality (`ufl_lp_weak_duality`), `(1, 3)`-LMP primal lifting
     (`ufl_lmp_dual_to_primal_bounds`), and exact Lagrangian `k`-median perturbation invariance
     (`jv_lmp_lagrangian_perturbation_invariance`), showing why `C(I) + 3 F(I) ≤ 3 OPT_{LP}`
     preserves uniform facility-opening penalties `λ ≥ 0` whereas symmetric `3 (C + F) ≤ 3 OPT_{LP}`
     does not.

2. **Continuous Dual Ascent & Chronological Conflict-Graph MIS Cleanup (`Section 2`):**
   - Captures Phase 1 continuous dual-ascent termination states `JVPhase1State`: dual feasibility
     (`∑_j max(0, α_j - c_{ij}) ≤ f_i`), tightness on temporarily open facilities `T`
     (`∑_j β_{ij} = f_i`), special-edge freeze chronology (`0 < β_{ij} → α_j ≤ t(i)`), and client
     connection witnesses `i' ∈ T` (`c(i', j) ≤ α_j` and `t(i') ≤ α_j`).
   - Defines the Phase 2 special-edge conflict graph (`sharesPositiveClient`) and constructs an
     explicit greedy chronological maximal independent set builder `greedyChronologicalMISList` /
     `buildChronologicalMIS`, proving conflict independence and chronological domination
     (`buildChronologicalMIS_isChronologicalMIS`).

3. **Direct Client Tightness, `3`-Hop Indirect Reassignment, & `(1, 3)`-LMP Theorem (`Section 3`):**
   - Proves direct-client `(1, 3)` tightness (`jv_direct_client_tightness`):
     `c(i, j) + 3 β_{ij} = 3 α_j - 2 c(i, j) ≤ 3 α_j`.
   - Proves `3`-hop metric indirect reassignment (`jv_indirect_three_hop_reassignment`): whenever
     client `j` has zero positive contribution to every `i ∈ I` and its Phase 1 witness `i' ∈ T \ I`
     is blocked by `i₀ ∈ I` (`t(i₀) ≤ t(i') ≤ α_j`) via shared special client `j'` (`α_{j'} ≤ t(i₀)`),
     `c(i₀, j) ≤ c(i', j) + c(i', j') + c(i₀, j') ≤ α_j + 2 α_{j'} ≤ 3 α_j`.
   - Sums direct and indirect client charges (`jv_facility_cost_eq_sum_client_contribs`) to prove
     the flagship theorem `jain_vazirani_01_ufl_lmp_three_approx`:
     **`C(I) + 3 F(I) ≤ 3 ∑_j α_j ≤ 3 OPT_{LP}`**.

4. **Non-Metric `3`-Hop Necessity Counterexample (`104 > 12`), Tightness Family, & `decide` Witnesses
   (`Section 4`):**
   - Exhibits a concrete `2 × 2` metric witness (`jvMetric2x2Inst`) achieving `C(I) + 3 F(I) = 7 ≤ 12`
     alongside its non-metric `3`-hop violation (`jvNonMetric2x2Inst`, setting `c(i₀, j₁) = 100 > 3`),
     where every Phase 1 dual-ascent and Phase 2 MIS invariant continues to hold verbatim yet
     **`LHS = C(I) + 3 F(I) = 104 > 12 = 3 ∑_j α_j = RHS`** (and `C(I) + F(I) = 102 > 12`).
   - Proves exact asymptotic/star tightness `C(I) + 3 F(I) = 3 ∑_j α_j` (`jvStarTightInst_lmp_eq`)
     and executable Boolean `decide` witnesses.

## References & External Prior-Art Credits

- Kamal Jain and Vijay V. Vazirani (2001), *"Approximation algorithms for metric facility location
  and k-Median problems using the primal-dual schema and Lagrangian relaxation"*, *Journal of the
  ACM* 48(2):274–296, `doi:10.1145/375827.375845`.
- External Lean 4 formalizations credited (disjoint scope — decision `NP`-completeness, baseline LP
  weak duality, `k`-center, and cooperative cost sharing only):
  - https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886
    (`PaperLib/Computability/Complexity/FacilityLocationHardness.lean`: decision `NP`-completeness
    of `UncapacitatedFacilityLocation` from `DominatingSet`);
  - https://github.com/facebookresearch/atlas-lean/tree/fa4d5f056bd2b77bc77c17525b987f51a42d1cdb
    (`Domains/OperationsResearch/FacilityLocation/FacilityLocationLP.lean`:
    `uncapacitated_facility_location_lp_bounds` LP weak duality);
  - https://github.com/cslib-community/cslib-frontier/tree/e71cb5f5983a2424d42b6959da924362b10a005e
    (`CslibFrontier/Algorithms/Lean/KCenter/Gonzalez.lean` `L_∞` `k`-center `2`-approximation and
    `CslibFrontier/GameTheory/Cooperative/FacilityLocationCostSharing.lean` Pál–Tardos `1/3`
    cross-monotonic cost sharing);
  - https://github.com/zianyan233/euclidean-lp-facility-location and
    https://github.com/zianyan233/circle-facility-location (strategyproof mechanism design).
-/

set_option autoImplicit false

namespace PNP.JainVazirani01UFLPrimalDualLMPCore

open scoped BigOperators
open Finset

/-! ## Section 1: Metric UFL Instances, Bipartite `3`-Hop Geometry, & LP Weak Duality -/

/-- A finite Uncapacitated Facility Location (`UFL`) instance over `ℚ` with `m` candidate
facilities (`Fin m`) and `n` clients (`Fin n`), nonnegative facility opening costs `openCost`, and
nonnegative facility-client connection distances `connCost`. -/
structure UFLInstance (m n : ℕ) where
  -- Nonnegative opening cost `f_i` for each facility `i : Fin m`.
  openCost : Fin m → ℚ
  -- Nonnegative connection cost `c(i, j)` between facility `i` and client `j`.
  connCost : Fin m → Fin n → ℚ
  -- Facility opening costs are nonnegative.
  openCost_nonneg : ∀ i : Fin m, 0 ≤ openCost i
  -- Connection distances are nonnegative.
  connCost_nonneg : ∀ (i : Fin m) (j : Fin n), 0 ≤ connCost i j

/-- Bipartite `3`-hop metric triangle inequality on facility-client connection costs:
for any two facilities `i₀, i'` and any two clients `j, j'`,
`c(i₀, j) ≤ c(i', j) + c(i', j') + c(i₀, j')`. -/
def IsThreeHopMetric {m n : ℕ} (inst : UFLInstance m n) : Prop :=
  ∀ (i₀ i' : Fin m) (j j' : Fin n),
    inst.connCost i₀ j ≤ inst.connCost i' j + inst.connCost i' j' + inst.connCost i₀ j'

/-- Executable Boolean checker for `IsThreeHopMetric` on finite `UFLInstance m n` via
`List.finRange` enumeration. -/
def checkThreeHopMetricBool {m n : ℕ} (inst : UFLInstance m n) : Bool :=
  (List.finRange m).all fun i₀ =>
    (List.finRange m).all fun i' =>
      (List.finRange n).all fun j =>
        (List.finRange n).all fun j' =>
          decide (inst.connCost i₀ j ≤
            inst.connCost i' j + inst.connCost i' j' + inst.connCost i₀ j')

/-- Soundness and completeness of `checkThreeHopMetricBool`. -/
theorem checkThreeHopMetricBool_eq_true_iff {m n : ℕ} (inst : UFLInstance m n) :
    checkThreeHopMetricBool inst = true ↔ IsThreeHopMetric inst := by
  unfold checkThreeHopMetricBool IsThreeHopMetric
  simp [List.all_eq_true]

/-- Any UFL instance whose connection distances arise from a symmetric triangle-inequality
pseudometric `dist : X → X → ℚ` via embeddings `facPos : Fin m → X` and `cliPos : Fin n → X`
automatically satisfies `IsThreeHopMetric`. -/
theorem isThreeHopMetric_of_pseudometric_embedding {m n : ℕ} (inst : UFLInstance m n)
    {X : Type*} (dist : X → X → ℚ)
    (hSymm : ∀ x y : X, dist x y = dist y x)
    (hTri : ∀ x y z : X, dist x z ≤ dist x y + dist y z)
    (facPos : Fin m → X) (cliPos : Fin n → X)
    (hEmbed : ∀ (i : Fin m) (j : Fin n), inst.connCost i j = dist (facPos i) (cliPos j)) :
    IsThreeHopMetric inst := by
  intro i₀ i' j j'
  rw [hEmbed i₀ j, hEmbed i' j, hEmbed i' j', hEmbed i₀ j']
  have h1 : dist (facPos i₀) (cliPos j) ≤ dist (facPos i₀) (cliPos j') + dist (cliPos j') (cliPos j) :=
    hTri (facPos i₀) (cliPos j') (cliPos j)
  have h2 : dist (cliPos j') (cliPos j) ≤ dist (cliPos j') (facPos i') + dist (facPos i') (cliPos j) :=
    hTri (cliPos j') (facPos i') (cliPos j)
  rw [hSymm (cliPos j') (facPos i')] at h2
  linarith

/-- Total facility opening cost `F(I) = ∑_{i ∈ I} f_i` of an open facility set `I`. -/
def facilityCost {m n : ℕ} (inst : UFLInstance m n) (I : Finset (Fin m)) : ℚ :=
  ∑ i ∈ I, inst.openCost i

/-- Nonnegativity of `facilityCost inst I`. -/
theorem facilityCost_nonneg {m n : ℕ} (inst : UFLInstance m n) (I : Finset (Fin m)) :
    0 ≤ facilityCost inst I :=
  Finset.sum_nonneg fun i _ => inst.openCost_nonneg i

/-- Total connection cost of assigning each client `j` to `assign j : Fin m`. -/
def assignConnCost {m n : ℕ} (inst : UFLInstance m n) (assign : Fin n → Fin m) : ℚ :=
  ∑ j : Fin n, inst.connCost (assign j) j

/-- Minimum connection cost `min_{i ∈ I} c(i, j)` for client `j` to a nonempty open facility set `I`. -/
def minClientConn {m n : ℕ} (inst : UFLInstance m n) (I : Finset (Fin m))
    (hI : I.Nonempty) (j : Fin n) : ℚ :=
  I.inf' hI (fun i => inst.connCost i j)

/-- For any `i ∈ I`, `minClientConn inst I hI j ≤ inst.connCost i j`. -/
theorem minClientConn_le {m n : ℕ} (inst : UFLInstance m n) {I : Finset (Fin m)}
    (hI : I.Nonempty) {i : Fin m} (hi : i ∈ I) (j : Fin n) :
    minClientConn inst I hI j ≤ inst.connCost i j :=
  Finset.inf'_le (fun k => inst.connCost k j) hi

/-- Nonnegativity of `minClientConn inst I hI j`. -/
theorem minClientConn_nonneg {m n : ℕ} (inst : UFLInstance m n) {I : Finset (Fin m)}
    (hI : I.Nonempty) (j : Fin n) :
    0 ≤ minClientConn inst I hI j := by
  unfold minClientConn
  rw [Finset.le_inf'_iff]
  intro i _
  exact inst.connCost_nonneg i j

/-- Total optimal connection cost `C(I) = ∑_j min_{i ∈ I} c(i, j)` to a nonempty open set `I`. -/
def optConnCostToOpen {m n : ℕ} (inst : UFLInstance m n) (I : Finset (Fin m))
    (hI : I.Nonempty) : ℚ :=
  ∑ j : Fin n, minClientConn inst I hI j

/-- Any client assignment `assign : Fin n → Fin m` landing inside `I` has total connection cost at
least `optConnCostToOpen inst I hI`. -/
theorem optConnCostToOpen_le_assignConnCost {m n : ℕ} (inst : UFLInstance m n)
    {I : Finset (Fin m)} (hI : I.Nonempty) (assign : Fin n → Fin m)
    (hMem : ∀ j : Fin n, assign j ∈ I) :
    optConnCostToOpen inst I hI ≤ assignConnCost inst assign :=
  Finset.sum_le_sum fun j _ => minClientConn_le inst hI (hMem j) j

/-- A feasible solution `(y, x)` to the standard Balinski UFL linear programming relaxation:
`0 ≤ x_{ij} ≤ y_i` and `∑_i x_{ij} = 1` for every client `j`. -/
structure FractionalUFLSolution {m n : ℕ} (inst : UFLInstance m n) where
  -- Fractional opening variable `y_i` for facility `i`.
  y : Fin m → ℚ
  -- Fractional connection variable `x_{ij}` assigning client `j` to facility `i`.
  x : Fin m → Fin n → ℚ
  -- Nonnegativity of fractional openings (redundant when `n ≥ 1`, explicit when `n = 0`).
  y_nonneg : ∀ i : Fin m, 0 ≤ y i
  -- Nonnegativity of fractional connections.
  x_nonneg : ∀ (i : Fin m) (j : Fin n), 0 ≤ x i j
  -- Balinski facility-capacity coupling `x_{ij} ≤ y_i`.
  x_le_y : ∀ (i : Fin m) (j : Fin n), x i j ≤ y i
  -- Full client demand satisfaction `∑_i x_{ij} = 1`.
  sum_x_eq_one : ∀ j : Fin n, (∑ i : Fin m, x i j) = 1

/-- Fractional LP facility cost `F_{LP}(y) = ∑_i f_i y_i`. -/
def FractionalUFLSolution.lpFacilityCost {m n : ℕ} {inst : UFLInstance m n}
    (sol : FractionalUFLSolution inst) : ℚ :=
  ∑ i : Fin m, inst.openCost i * sol.y i

/-- Fractional LP connection cost `C_{LP}(x) = ∑_j ∑_i c(i, j) x_{ij}`. -/
def FractionalUFLSolution.lpConnCost {m n : ℕ} {inst : UFLInstance m n}
    (sol : FractionalUFLSolution inst) : ℚ :=
  ∑ j : Fin n, ∑ i : Fin m, inst.connCost i j * sol.x i j

/-- Total fractional LP cost `OPT_{LP}(y, x) = F_{LP}(y) + C_{LP}(x)`. -/
def FractionalUFLSolution.lpTotalCost {m n : ℕ} {inst : UFLInstance m n}
    (sol : FractionalUFLSolution inst) : ℚ :=
  sol.lpFacilityCost + sol.lpConnCost

/-- Canonical fractional LP solution induced by an integral open set `I` and assignment `assign`
with `∀ j, assign j ∈ I`. -/
def FractionalUFLSolution.ofIntegral {m n : ℕ} (inst : UFLInstance m n)
    (I : Finset (Fin m)) (assign : Fin n → Fin m) (hMem : ∀ j : Fin n, assign j ∈ I) :
    FractionalUFLSolution inst where
  y i := if i ∈ I then 1 else 0
  x i j := if i = assign j then 1 else 0
  y_nonneg i := by split_ifs <;> norm_num
  x_nonneg i j := by split_ifs <;> norm_num
  x_le_y i j := by
    by_cases h : i = assign j
    · subst h
      simp [hMem j]
    · simp [h]
      split_ifs <;> norm_num
  sum_x_eq_one j := by
    simp

/-- The LP cost of `FractionalUFLSolution.ofIntegral inst I assign hMem` equals the exact integral
cost `facilityCost inst I + assignConnCost inst assign`. -/
theorem FractionalUFLSolution.ofIntegral_lpTotalCost {m n : ℕ} (inst : UFLInstance m n)
    (I : Finset (Fin m)) (assign : Fin n → Fin m) (hMem : ∀ j : Fin n, assign j ∈ I) :
    (FractionalUFLSolution.ofIntegral inst I assign hMem).lpTotalCost =
      facilityCost inst I + assignConnCost inst assign := by
  unfold FractionalUFLSolution.lpTotalCost FractionalUFLSolution.lpFacilityCost
    FractionalUFLSolution.lpConnCost FractionalUFLSolution.ofIntegral
    facilityCost assignConnCost
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp

/-- Implicit dual edge contribution `β_{ij} = max(0, α_j - c(i, j))` from client `j` toward
facility `i` under client potentials `α : Fin n → ℚ`. -/
def dualContrib {m n : ℕ} (inst : UFLInstance m n) (α : Fin n → ℚ)
    (i : Fin m) (j : Fin n) : ℚ :=
  max 0 (α j - inst.connCost i j)

/-- Nonnegativity of `dualContrib inst α i j`. -/
theorem dualContrib_nonneg {m n : ℕ} (inst : UFLInstance m n) (α : Fin n → ℚ)
    (i : Fin m) (j : Fin n) :
    0 ≤ dualContrib inst α i j :=
  le_max_left 0 _

/-- Fundamental dual decomposition bound `α_j ≤ c(i, j) + dualContrib inst α i j` for every
facility-client pair `(i, j)`. -/
theorem alpha_le_conn_add_dualContrib {m n : ℕ} (inst : UFLInstance m n) (α : Fin n → ℚ)
    (i : Fin m) (j : Fin n) :
    α j ≤ inst.connCost i j + dualContrib inst α i j := by
  unfold dualContrib
  have h : α j - inst.connCost i j ≤ max 0 (α j - inst.connCost i j) := le_max_right 0 _
  linarith

/-- Whenever `0 < dualContrib inst α i j`, `dualContrib inst α i j = α j - inst.connCost i j` and
`inst.connCost i j < α j`. -/
theorem dualContrib_eq_sub_of_pos {m n : ℕ} (inst : UFLInstance m n) (α : Fin n → ℚ)
    {i : Fin m} {j : Fin n} (hpos : 0 < dualContrib inst α i j) :
    dualContrib inst α i j = α j - inst.connCost i j ∧ inst.connCost i j < α j := by
  unfold dualContrib at hpos ⊢
  by_cases h : α j - inst.connCost i j ≤ 0
  · rw [max_eq_left h] at hpos
    exact False.elim (lt_irrefl 0 hpos)
  · push Not at h
    exact ⟨max_eq_right (le_of_lt h), by linarith⟩

/-- Dual LP feasibility for client potentials `α : Fin n → ℚ`: nonnegative potentials satisfying
`∑_j max(0, α_j - c(i, j)) ≤ f_i` at every facility `i : Fin m`. -/
def IsDualFeasible {m n : ℕ} (inst : UFLInstance m n) (α : Fin n → ℚ) : Prop :=
  (∀ j : Fin n, 0 ≤ α j) ∧
  (∀ i : Fin m, (∑ j : Fin n, dualContrib inst α i j) ≤ inst.openCost i)

/-- **UFL Linear Programming Weak Duality (`ufl_lp_weak_duality`):**
For every dual-feasible client potential vector `α` and every fractional primal LP solution `sol`,
`∑_j α_j ≤ sol.lpTotalCost` (baseline LP weak duality, compatible with `atlas-lean`
`FacilityLocationLP.lean`). -/
theorem ufl_lp_weak_duality {m n : ℕ} {inst : UFLInstance m n}
    {α : Fin n → ℚ} (hDual : IsDualFeasible inst α)
    (sol : FractionalUFLSolution inst) :
    (∑ j : Fin n, α j) ≤ sol.lpTotalCost := by
  have hClient :
      (∑ j : Fin n, α j) ≤
        (∑ j : Fin n, ∑ i : Fin m, inst.connCost i j * sol.x i j) +
        (∑ j : Fin n, ∑ i : Fin m, dualContrib inst α i j * sol.x i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    calc
      α j = α j * 1 := (mul_one (α j)).symm
      _ = α j * (∑ i : Fin m, sol.x i j) := by rw [sol.sum_x_eq_one j]
      _ = ∑ i : Fin m, α j * sol.x i j := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin m, (inst.connCost i j + dualContrib inst α i j) * sol.x i j := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (alpha_le_conn_add_dualContrib inst α i j) (sol.x_nonneg i j)
      _ = ∑ i : Fin m, (inst.connCost i j * sol.x i j + dualContrib inst α i j * sol.x i j) := by
        refine Finset.sum_congr rfl fun i _ => add_mul _ _ _
  have hFac :
      (∑ j : Fin n, ∑ i : Fin m, dualContrib inst α i j * sol.x i j) ≤ sol.lpFacilityCost := by
    rw [Finset.sum_comm]
    unfold FractionalUFLSolution.lpFacilityCost
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (∑ j : Fin n, dualContrib inst α i j * sol.x i j)
          ≤ ∑ j : Fin n, dualContrib inst α i j * sol.y i := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (sol.x_le_y i j) (dualContrib_nonneg inst α i j)
      _ = (∑ j : Fin n, dualContrib inst α i j) * sol.y i := (Finset.sum_mul _ _ _).symm
      _ ≤ inst.openCost i * sol.y i :=
        mul_le_mul_of_nonneg_right (hDual.2 i) (sol.y_nonneg i)
  unfold FractionalUFLSolution.lpTotalCost FractionalUFLSolution.lpConnCost
  linarith

/-- **`(1, 3)`-LMP Dual-to-Primal Lifting (`ufl_lmp_dual_to_primal_bounds`):**
Any open set `I` and dual-feasible `α` satisfying the Jain–Vazirani `(1, 3)`-LMP inequality
`C(I) + 3 F(I) ≤ 3 ∑_j α_j` automatically satisfies both `C(I) + 3 F(I) ≤ 3 OPT_{LP}` and the
unweighted `3`-approximation guarantee `F(I) + C(I) ≤ 3 OPT_{LP}` against every fractional LP
solution `sol`. -/
theorem ufl_lmp_dual_to_primal_bounds {m n : ℕ} {inst : UFLInstance m n}
    {I : Finset (Fin m)} (hI : I.Nonempty) {α : Fin n → ℚ}
    (hDual : IsDualFeasible inst α)
    (hLMP : optConnCostToOpen inst I hI + 3 * facilityCost inst I ≤ 3 * (∑ j : Fin n, α j))
    (sol : FractionalUFLSolution inst) :
    optConnCostToOpen inst I hI + 3 * facilityCost inst I ≤ 3 * sol.lpTotalCost ∧
    facilityCost inst I + optConnCostToOpen inst I hI ≤ 3 * sol.lpTotalCost := by
  have hWeak := ufl_lp_weak_duality hDual sol
  have hF0 := facilityCost_nonneg inst I
  constructor <;> linarith

/-- **Lagrangian `k`-Median Perturbation Invariance of `(1, 3)`-LMP
(`jv_lmp_lagrangian_perturbation_invariance`):**
Adding a uniform Lagrangian multiplier `lam ≥ 0` to every facility opening cost shifts `F(I)` to
`F(I) + |I| · lam` and `F*` to `F* + |I*| · lam`. Under the `(1, 3)`-LMP inequality
`C(I) + 3 (F(I) + |I| · lam) ≤ 3 (C* + F* + |I*| · lam)`, the `3 · lam` penalty terms cancel
identically whenever `|I| ≥ |I*|` (and in convex bi-point combinations `(1 - a)|I₁| + a|I₂| = k`),
leaving `C(I) ≤ 3 C* + 3 F*` — explaining why `(1, 3)`-LMP powers Lagrangian `k`-median reductions
(`doi:10.1145/375827.375845`, Section 3). -/
theorem jv_lmp_lagrangian_perturbation_invariance
    (C_alg F_alg C_opt F_opt lam : ℚ) (card_alg card_opt : ℕ)
    (hF_alg : 0 ≤ F_alg) (hLam : 0 ≤ lam) (hCard : card_opt ≤ card_alg)
    (hLMP : C_alg + 3 * (F_alg + (card_alg : ℚ) * lam) ≤
      3 * (C_opt + (F_opt + (card_opt : ℚ) * lam))) :
    C_alg + 3 * F_alg ≤ 3 * C_opt + 3 * F_opt := by
  have hCardQ : (card_opt : ℚ) ≤ (card_alg : ℚ) := Nat.cast_le.mpr hCard
  have hMul : (card_opt : ℚ) * lam ≤ (card_alg : ℚ) * lam :=
    mul_le_mul_of_nonneg_right hCardQ hLam
  have _ := hF_alg
  linarith

/-! ## Section 2: Continuous Dual Ascent & Chronological Conflict-Graph MIS Cleanup -/

/-- Termination state of Phase 1 of the Jain–Vazirani continuous dual-ascent engine:
1. `α` is dual-feasible (`∑_j max(0, α_j - c(i, j)) ≤ f_i`);
2. Every facility `i ∈ tempOpen` is dual-tight (`∑_j β_{ij} = f_i`) and opened at time
   `openTime i ≥ 0`;
3. Every positive contribution `0 < β_{ij}` targets a temporarily open facility `i ∈ tempOpen`
   whose opening time satisfies `α_j ≤ openTime i` (since client `j` freezes as soon as `i` goes
   tight, if not earlier);
4. Every client `j` froze upon connecting to a witness facility `witnessFac j ∈ tempOpen` with
   `c(witnessFac j, j) ≤ α_j` and `openTime (witnessFac j) ≤ α_j`. -/
structure JVPhase1State {m n : ℕ} (inst : UFLInstance m n) where
  -- Client dual freeze potentials `α_j`.
  α : Fin n → ℚ
  -- Set `T` of temporarily opened facilities during Phase 1.
  tempOpen : Finset (Fin m)
  -- Time `t(i)` at which each facility `i` opened.
  openTime : Fin m → ℚ
  -- Phase 1 connection witness `i' ∈ T` responsible for freezing client `j`.
  witnessFac : Fin n → Fin m
  -- Dual feasibility of `α`.
  dual_feasible : IsDualFeasible inst α
  -- Tightness of every temporarily open facility `i ∈ T`.
  tempOpen_tight : ∀ i ∈ tempOpen, (∑ j : Fin n, dualContrib inst α i j) = inst.openCost i
  -- Nonnegativity of opening times.
  openTime_nonneg : ∀ i : Fin m, 0 ≤ openTime i
  -- Positive contribution implies `i ∈ T`.
  contrib_pos_mem_tempOpen : ∀ (i : Fin m) (j : Fin n),
    0 < dualContrib inst α i j → i ∈ tempOpen
  -- Client `j` freezes no later than any tight facility `i ∈ T` to which `j` contributes `β_{ij} > 0`.
  contrib_pos_freeze_le_openTime : ∀ (i : Fin m) (j : Fin n),
    i ∈ tempOpen → 0 < dualContrib inst α i j → α j ≤ openTime i
  -- Every client's witness facility belongs to `T`.
  witness_mem_tempOpen : ∀ j : Fin n, witnessFac j ∈ tempOpen
  -- Client `j` has reached distance `c(witnessFac j, j) ≤ α_j`.
  witness_conn_le_alpha : ∀ j : Fin n, inst.connCost (witnessFac j) j ≤ α j
  -- Witness facility `witnessFac j` opened at or before client `j`'s freeze time `α_j`.
  witness_openTime_le_alpha : ∀ j : Fin n, openTime (witnessFac j) ≤ α j

/-- Two facilities `i₁, i₂` conflict in Phase 2 (`sharesPositiveClient`) iff at least one client
`j'` makes a strictly positive dual contribution `β_{i₁, j'} > 0` and `β_{i₂, j'} > 0` to both. -/
def sharesPositiveClient {m n : ℕ} (inst : UFLInstance m n) (α : Fin n → ℚ)
    (i₁ i₂ : Fin m) : Prop :=
  ∃ j' : Fin n, 0 < dualContrib inst α i₁ j' ∧ 0 < dualContrib inst α i₂ j'

/-- Symmetry of `sharesPositiveClient`. -/
theorem sharesPositiveClient_symm {m n : ℕ} (inst : UFLInstance m n) (α : Fin n → ℚ)
    {i₁ i₂ : Fin m} (h : sharesPositiveClient inst α i₁ i₂) :
    sharesPositiveClient inst α i₂ i₁ := by
  rcases h with ⟨j', h1, h2⟩
  exact ⟨j', h2, h1⟩

/-- Decidable instance for `sharesPositiveClient inst α i₁ i₂`. -/
instance decidableSharesPositiveClient {m n : ℕ} (inst : UFLInstance m n) (α : Fin n → ℚ)
    (i₁ i₂ : Fin m) : Decidable (sharesPositiveClient inst α i₁ i₂) := by
  unfold sharesPositiveClient
  infer_instance

/-- Conflict independence of an open subset `I`: no two distinct facilities in `I` share a
positively contributing client `j'`. -/
def IsConflictIndependent {m n : ℕ} (inst : UFLInstance m n) (α : Fin n → ℚ)
    (I : Finset (Fin m)) : Prop :=
  ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬ sharesPositiveClient inst α i₁ i₂

/-- Phase 2 chronological maximal independent set (`MIS`) specification on `S.tempOpen`:
`I ⊆ S.tempOpen` is conflict-independent, and every dropped facility `i' ∈ S.tempOpen \ I`
conflicts with at least one facility `i₀ ∈ I` that opened no later than `i'`
(`S.openTime i₀ ≤ S.openTime i'`). -/
structure IsChronologicalMIS {m n : ℕ} (inst : UFLInstance m n)
    (S : JVPhase1State inst) (I : Finset (Fin m)) : Prop where
  -- `I` is a subset of temporarily open facilities `T`.
  subset_tempOpen : I ⊆ S.tempOpen
  -- No two distinct facilities in `I` share a positively contributing client.
  independent : IsConflictIndependent inst S.α I
  -- Every `i' ∈ T \ I` is dominated by an earlier/simultaneous `i₀ ∈ I` sharing a special client.
  chronological_dom : ∀ i' ∈ S.tempOpen, i' ∉ I →
    ∃ i₀ ∈ I, S.openTime i₀ ≤ S.openTime i' ∧ sharesPositiveClient inst S.α i₀ i'

/-- Constructive accumulator-based greedy MIS pass over a chronologically sorted list of
temporarily open facilities. -/
def greedyChronologicalMISStep {m n : ℕ} (inst : UFLInstance m n) (α : Fin n → ℚ) :
    List (Fin m) → List (Fin m) → List (Fin m)
  | acc, [] => acc
  | acc, i :: rest =>
      if decide (∃ i₀ ∈ acc, i₀ = i ∨ sharesPositiveClient inst α i₀ i) then
        greedyChronologicalMISStep inst α acc rest
      else
        greedyChronologicalMISStep inst α (acc ++ [i]) rest

/-- Monotonicity of the accumulator in `greedyChronologicalMISStep`: every element already in `acc`
remains in the final output list. -/
theorem mem_greedyChronologicalMISStep_of_mem_acc {m n : ℕ} (inst : UFLInstance m n)
    (α : Fin n → ℚ) :
    ∀ (rest acc : List (Fin m)) {x : Fin m},
      x ∈ acc → x ∈ greedyChronologicalMISStep inst α acc rest
  | [], acc, _, hx => hx
  | i :: rest, acc, x, hx => by
      unfold greedyChronologicalMISStep
      split_ifs
      · exact mem_greedyChronologicalMISStep_of_mem_acc inst α rest acc hx
      · exact mem_greedyChronologicalMISStep_of_mem_acc inst α rest (acc ++ [i])
          (List.mem_append_left [i] hx)

/-- Every element in `greedyChronologicalMISStep inst α acc rest` comes from `acc` or `rest`. -/
theorem mem_greedyChronologicalMISStep_subset {m n : ℕ} (inst : UFLInstance m n)
    (α : Fin n → ℚ) :
    ∀ (rest acc : List (Fin m)) {x : Fin m},
      x ∈ greedyChronologicalMISStep inst α acc rest → x ∈ acc ∨ x ∈ rest
  | [], acc, _, hx => Or.inl hx
  | i :: rest, acc, x, hx => by
      unfold greedyChronologicalMISStep at hx
      split_ifs at hx
      · rcases mem_greedyChronologicalMISStep_subset inst α rest acc hx with hA | hR
        · exact Or.inl hA
        · exact Or.inr (List.mem_cons_of_mem i hR)
      · rcases mem_greedyChronologicalMISStep_subset inst α rest (acc ++ [i]) hx with hA | hR
        · rcases List.mem_append.mp hA with hAcc | hSingle
          · exact Or.inl hAcc
          · rw [List.mem_singleton] at hSingle
            subst hSingle
            exact Or.inr (List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem i hR)

/-- Preservation of duplicate-freeness and conflict independence by `greedyChronologicalMISStep`. -/
theorem greedyChronologicalMISStep_nodup_and_indep {m n : ℕ} (inst : UFLInstance m n)
    (α : Fin n → ℚ) :
    ∀ (rest acc : List (Fin m)),
      acc.Nodup →
      (∀ a ∈ acc, ∀ b ∈ acc, a ≠ b → ¬ sharesPositiveClient inst α a b) →
      (greedyChronologicalMISStep inst α acc rest).Nodup ∧
        (∀ a ∈ greedyChronologicalMISStep inst α acc rest,
         ∀ b ∈ greedyChronologicalMISStep inst α acc rest,
           a ≠ b → ¬ sharesPositiveClient inst α a b)
  | [], acc, hNodup, hIndep => ⟨hNodup, hIndep⟩
  | i :: rest, acc, hNodup, hIndep => by
      unfold greedyChronologicalMISStep
      split_ifs with hCond
      · exact greedyChronologicalMISStep_nodup_and_indep inst α rest acc hNodup hIndep
      · rw [decide_eq_true_iff] at hCond
        push Not at hCond
        have hNotMem : i ∉ acc := fun hi => (hCond i hi).1 rfl
        have hNodup' : (acc ++ [i]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hNodup, List.nodup_singleton i, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton] at hb
          subst hb
          exact fun hEq => hNotMem (hEq ▸ ha)
        have hIndep' :
            ∀ a ∈ acc ++ [i], ∀ b ∈ acc ++ [i], a ≠ b → ¬ sharesPositiveClient inst α a b := by
          intro a ha b hb hab
          rcases List.mem_append.mp ha with haAcc | haI <;>
          rcases List.mem_append.mp hb with hbAcc | hbI
          · exact hIndep a haAcc b hbAcc hab
          · rw [List.mem_singleton] at hbI
            subst hbI
            exact (hCond a haAcc).2
          · rw [List.mem_singleton] at haI
            subst haI
            intro hShare
            exact (hCond b hbAcc).2 (sharesPositiveClient_symm inst α hShare)
          · rw [List.mem_singleton] at haI hbI
            exact False.elim (hab (haI.trans hbI.symm))
        exact greedyChronologicalMISStep_nodup_and_indep inst α rest (acc ++ [i]) hNodup' hIndep'

/-- Chronological domination invariant of `greedyChronologicalMISStep`: when `acc ++ rest` is
ordered by non-decreasing `openTime`, every `i' ∈ rest` excluded from the output conflicts with
some `i₀` in the output satisfying `openTime i₀ ≤ openTime i'`. -/
theorem greedyChronologicalMISStep_dom {m n : ℕ} (inst : UFLInstance m n)
    (α : Fin n → ℚ) (openTime : Fin m → ℚ) :
    ∀ (rest acc : List (Fin m)),
      (∀ a ∈ acc, ∀ r ∈ rest, openTime a ≤ openTime r) →
      List.Pairwise (fun a b => openTime a ≤ openTime b) rest →
      ∀ i' ∈ rest, i' ∉ greedyChronologicalMISStep inst α acc rest →
        ∃ i₀ ∈ greedyChronologicalMISStep inst α acc rest,
          openTime i₀ ≤ openTime i' ∧ sharesPositiveClient inst α i₀ i'
  | [], _, _, _, _, hi', _ => False.elim (List.not_mem_nil hi')
  | i :: rest, acc, hAccLe, hPair, i', hi', hNotOut => by
      rcases List.pairwise_cons.mp hPair with ⟨hiLeRest, hPairRest⟩
      unfold greedyChronologicalMISStep at hNotOut ⊢
      split_ifs at hNotOut ⊢ with hCond
      · rcases List.mem_cons.mp hi' with rfl | hInRest
        · rw [decide_eq_true_iff] at hCond
          rcases hCond with ⟨i₀, hi₀Acc, hEq | hShare⟩
          · subst hEq
            exact False.elim (hNotOut (mem_greedyChronologicalMISStep_of_mem_acc inst α rest acc hi₀Acc))
          · exact ⟨i₀, mem_greedyChronologicalMISStep_of_mem_acc inst α rest acc hi₀Acc,
              hAccLe i₀ hi₀Acc i' List.mem_cons_self, hShare⟩
        · have hAccLe' : ∀ a ∈ acc, ∀ r ∈ rest, openTime a ≤ openTime r := fun a ha r hr =>
            hAccLe a ha r (List.mem_cons_of_mem i hr)
          exact greedyChronologicalMISStep_dom inst α openTime rest acc hAccLe' hPairRest
            i' hInRest hNotOut
      · rcases List.mem_cons.mp hi' with rfl | hInRest
        · have hInAcc' : i' ∈ acc ++ [i'] :=
            List.mem_append_right acc (List.mem_singleton.mpr rfl)
          exact False.elim (hNotOut
            (mem_greedyChronologicalMISStep_of_mem_acc inst α rest (acc ++ [i']) hInAcc'))
        · have hAccLe' : ∀ a ∈ acc ++ [i], ∀ r ∈ rest, openTime a ≤ openTime r := by
            intro a ha r hr
            rcases List.mem_append.mp ha with haAcc | haSingle
            · exact hAccLe a haAcc r (List.mem_cons_of_mem i hr)
            · rw [List.mem_singleton] at haSingle
              subst haSingle
              exact hiLeRest r hr
          exact greedyChronologicalMISStep_dom inst α openTime rest (acc ++ [i]) hAccLe' hPairRest
            i' hInRest hNotOut

/-- Constructive Phase 2 chronological MIS `Finset (Fin m)` extracted from a list `order` listing
`S.tempOpen` in non-decreasing order of `S.openTime`. -/
def buildChronologicalMIS {m n : ℕ} (inst : UFLInstance m n) (α : Fin n → ℚ)
    (order : List (Fin m)) : Finset (Fin m) :=
  (greedyChronologicalMISStep inst α [] order).toFinset

/-- Soundness of `buildChronologicalMIS`: given any list `order` of `S.tempOpen` sorted in
non-decreasing order of `S.openTime`, `buildChronologicalMIS inst S.α order` satisfies
`IsChronologicalMIS inst S`. -/
theorem buildChronologicalMIS_isChronologicalMIS {m n : ℕ} (inst : UFLInstance m n)
    (S : JVPhase1State inst) (order : List (Fin m))
    (hMem : ∀ i : Fin m, i ∈ order ↔ i ∈ S.tempOpen)
    (hSorted : List.Pairwise (fun a b => S.openTime a ≤ S.openTime b) order) :
    IsChronologicalMIS inst S (buildChronologicalMIS inst S.α order) := by
  have hNI := greedyChronologicalMISStep_nodup_and_indep inst S.α order []
    List.nodup_nil (fun _ h => False.elim (List.not_mem_nil h))
  refine
    { subset_tempOpen := ?_
      independent := ?_
      chronological_dom := ?_ }
  · intro i hi
    unfold buildChronologicalMIS at hi
    rw [List.mem_toFinset] at hi
    rcases mem_greedyChronologicalMISStep_subset inst S.α order [] hi with hNil | hOrd
    · exact False.elim (List.not_mem_nil hNil)
    · exact (hMem i).mp hOrd
  · intro i₁ hi₁ i₂ hi₂ hne
    unfold buildChronologicalMIS at hi₁ hi₂
    rw [List.mem_toFinset] at hi₁ hi₂
    exact hNI.2 i₁ hi₁ i₂ hi₂ hne
  · intro i' hi' hNotI
    unfold buildChronologicalMIS at hNotI ⊢
    rw [List.mem_toFinset] at hNotI
    have hDom := greedyChronologicalMISStep_dom inst S.α S.openTime order []
      (fun _ h => False.elim (List.not_mem_nil h)) hSorted i' ((hMem i').mpr hi') hNotI
    rcases hDom with ⟨i₀, hi₀, hTime, hShare⟩
    exact ⟨i₀, List.mem_toFinset.mpr hi₀, hTime, hShare⟩

/-- Whenever `S.tempOpen` is nonempty (`n ≥ 1`, or explicit `S.tempOpen.Nonempty`), any
`IsChronologicalMIS inst S I` is automatically nonempty (`I.Nonempty`). -/
theorem IsChronologicalMIS.nonempty_of_tempOpen_nonempty {m n : ℕ} {inst : UFLInstance m n}
    {S : JVPhase1State inst} {I : Finset (Fin m)}
    (hMIS : IsChronologicalMIS inst S I) (hT : S.tempOpen.Nonempty) :
    I.Nonempty := by
  rcases hT with ⟨i', hi'⟩
  by_cases hIn : i' ∈ I
  · exact ⟨i', hIn⟩
  · rcases hMIS.chronological_dom i' hi' hIn with ⟨i₀, hi₀, _, _⟩
    exact ⟨i₀, hi₀⟩

/-! ## Section 3: Direct Tightness, `3`-Hop Indirect Reassignment, & `(1, 3)`-LMP Theorem -/

/-- **Direct-Client `(1, 3)` Tightness (`jv_direct_client_tightness`):**
Whenever client `j` makes a strictly positive dual contribution `0 < β_{ij}` to an open facility
`i ∈ I`, `c(i, j) + 3 β_{ij} = 3 α_j - 2 c(i, j) ≤ 3 α_j`. -/
theorem jv_direct_client_tightness {m n : ℕ} (inst : UFLInstance m n) (α : Fin n → ℚ)
    {i : Fin m} {j : Fin n} (hpos : 0 < dualContrib inst α i j) :
    inst.connCost i j + 3 * dualContrib inst α i j = 3 * α j - 2 * inst.connCost i j ∧
    inst.connCost i j + 3 * dualContrib inst α i j ≤ 3 * α j := by
  have hEq := (dualContrib_eq_sub_of_pos inst α hpos).1
  have hC := inst.connCost_nonneg i j
  constructor
  · rw [hEq]; ring
  · rw [hEq]; linarith

/-- **`3`-Hop Metric Indirect Client Reassignment (`jv_indirect_three_hop_reassignment`):**
Under `IsThreeHopMetric inst`, suppose `I` satisfies `IsChronologicalMIS inst S I` and client `j`
has `∀ i ∈ I, dualContrib inst S.α i j = 0`.
- Either `S.witnessFac j ∈ I`, giving `c(S.witnessFac j, j) ≤ α_j ≤ 3 α_j` directly;
- Or `i' = S.witnessFac j ∈ S.tempOpen \ I` is chronologically dominated by `i₀ ∈ I` via a shared
  special client `j'`, satisfying `α_{j'} ≤ t(i₀) ≤ t(i') ≤ α_j` and
  `c(i₀, j) ≤ c(i', j) + c(i', j') + c(i₀, j') ≤ α_j + 2 α_{j'} ≤ 3 α_j`. -/
theorem jv_indirect_three_hop_reassignment {m n : ℕ} {inst : UFLInstance m n}
    (hMetric : IsThreeHopMetric inst) {S : JVPhase1State inst} {I : Finset (Fin m)}
    (hMIS : IsChronologicalMIS inst S I) (j : Fin n) :
    ∃ i₀ ∈ I, inst.connCost i₀ j ≤ 3 * S.α j := by
  let i' := S.witnessFac j
  have hi'T : i' ∈ S.tempOpen := S.witness_mem_tempOpen j
  have hConn_i' : inst.connCost i' j ≤ S.α j := S.witness_conn_le_alpha j
  have hTime_i' : S.openTime i' ≤ S.α j := S.witness_openTime_le_alpha j
  have hα_nonneg : 0 ≤ S.α j := S.dual_feasible.1 j
  by_cases hi'I : i' ∈ I
  · exact ⟨i', hi'I, by linarith⟩
  · rcases hMIS.chronological_dom i' hi'T hi'I with ⟨i₀, hi₀I, hTime_i₀_i', j', hPos₀, hPos'⟩
    have hi₀T : i₀ ∈ S.tempOpen := hMIS.subset_tempOpen hi₀I
    have hConn_i'_j' : inst.connCost i' j' < S.α j' :=
      (dualContrib_eq_sub_of_pos inst S.α hPos').2
    have hConn_i₀_j' : inst.connCost i₀ j' < S.α j' :=
      (dualContrib_eq_sub_of_pos inst S.α hPos₀).2
    have hFreeze_j' : S.α j' ≤ S.openTime i₀ :=
      S.contrib_pos_freeze_le_openTime i₀ j' hi₀T hPos₀
    have h3Hop :
        inst.connCost i₀ j ≤
          inst.connCost i' j + inst.connCost i' j' + inst.connCost i₀ j' :=
      hMetric i₀ i' j j'
    refine ⟨i₀, hi₀I, ?_⟩
    linarith

/-- Explicit `3`-hop chain exposure lemma recording all intermediate inequalities
`c(i₀, j) ≤ c(i', j) + c(i', j') + c(i₀, j') ≤ α_j + 2 α_{j'} ≤ 3 α_j` and
`α_{j'} ≤ t(i₀) ≤ t(i') ≤ α_j` for a dropped witness facility `i' ∈ T \ I`. -/
theorem jv_three_hop_chain_explicit {m n : ℕ} {inst : UFLInstance m n}
    (hMetric : IsThreeHopMetric inst) {S : JVPhase1State inst} {I : Finset (Fin m)}
    (hMIS : IsChronologicalMIS inst S I) (j : Fin n)
    (hDropped : S.witnessFac j ∉ I) :
    ∃ (i₀ : Fin m) (j' : Fin n),
      i₀ ∈ I ∧
      S.α j' ≤ S.openTime i₀ ∧
      S.openTime i₀ ≤ S.openTime (S.witnessFac j) ∧
      S.openTime (S.witnessFac j) ≤ S.α j ∧
      inst.connCost i₀ j ≤
        inst.connCost (S.witnessFac j) j + inst.connCost (S.witnessFac j) j' +
          inst.connCost i₀ j' ∧
      inst.connCost (S.witnessFac j) j + inst.connCost (S.witnessFac j) j' +
          inst.connCost i₀ j' ≤ S.α j + 2 * S.α j' ∧
      S.α j + 2 * S.α j' ≤ 3 * S.α j := by
  let i' := S.witnessFac j
  rcases hMIS.chronological_dom i' (S.witness_mem_tempOpen j) hDropped with
    ⟨i₀, hi₀I, hTime₀, j', hPos₀, hPos'⟩
  have hFreeze_j' : S.α j' ≤ S.openTime i₀ :=
    S.contrib_pos_freeze_le_openTime i₀ j' (hMIS.subset_tempOpen hi₀I) hPos₀
  have hTime' : S.openTime i' ≤ S.α j := S.witness_openTime_le_alpha j
  have hConn_j : inst.connCost i' j ≤ S.α j := S.witness_conn_le_alpha j
  have hConn_i'_j' : inst.connCost i' j' < S.α j' :=
    (dualContrib_eq_sub_of_pos inst S.α hPos').2
  have hConn_i₀_j' : inst.connCost i₀ j' < S.α j' :=
    (dualContrib_eq_sub_of_pos inst S.α hPos₀).2
  refine ⟨i₀, j', hi₀I, hFreeze_j', hTime₀, hTime', hMetric i₀ i' j j', by linarith, by linarith⟩

/-- Because `I ⊆ S.tempOpen` consists entirely of dual-tight facilities (`f_i = ∑_j β_{ij}`),
`facilityCost inst I` equals the double sum `∑_j ∑_{i ∈ I} β_{ij}`. -/
theorem jv_facility_cost_eq_sum_client_contribs {m n : ℕ} {inst : UFLInstance m n}
    (S : JVPhase1State inst) {I : Finset (Fin m)} (hSub : I ⊆ S.tempOpen) :
    facilityCost inst I = ∑ j : Fin n, ∑ i ∈ I, dualContrib inst S.α i j := by
  unfold facilityCost
  calc
    (∑ i ∈ I, inst.openCost i) = ∑ i ∈ I, ∑ j : Fin n, dualContrib inst S.α i j := by
      refine Finset.sum_congr rfl fun i hi => (S.tempOpen_tight i (hSub hi)).symm
    _ = ∑ j : Fin n, ∑ i ∈ I, dualContrib inst S.α i j := Finset.sum_comm

/-- Per-client `(1, 3)`-LMP charging lemma: under `IsThreeHopMetric inst` and
`IsChronologicalMIS inst S I`, for every client `j : Fin n`,
`minClientConn inst I hI j + 3 * (∑ i ∈ I, dualContrib inst S.α i j) ≤ 3 * S.α j`. -/
theorem jv_per_client_lmp_charge_le {m n : ℕ} {inst : UFLInstance m n}
    (hMetric : IsThreeHopMetric inst) {S : JVPhase1State inst} {I : Finset (Fin m)}
    (hI : I.Nonempty) (hMIS : IsChronologicalMIS inst S I) (j : Fin n) :
    minClientConn inst I hI j + 3 * (∑ i ∈ I, dualContrib inst S.α i j) ≤ 3 * S.α j := by
  by_cases hDirect : ∃ i ∈ I, 0 < dualContrib inst S.α i j
  · rcases hDirect with ⟨i, hiI, hPos⟩
    have hZeroRest : ∀ k ∈ I, k ≠ i → dualContrib inst S.α k j = 0 := by
      intro k hkI hki
      by_contra hNe
      have hNonneg := dualContrib_nonneg inst S.α k j
      have hPosK : 0 < dualContrib inst S.α k j := lt_of_le_of_ne hNonneg (Ne.symm hNe)
      exact hMIS.independent k hkI i hiI hki ⟨j, hPosK, hPos⟩
    have hSumEq : (∑ k ∈ I, dualContrib inst S.α k j) = dualContrib inst S.α i j := by
      rw [← Finset.add_sum_erase I _ hiI]
      have hEraseZero : (∑ k ∈ I.erase i, dualContrib inst S.α k j) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        exact hZeroRest k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
      rw [hEraseZero, add_zero]
    rw [hSumEq]
    have hMinLe : minClientConn inst I hI j ≤ inst.connCost i j :=
      minClientConn_le inst hI hiI j
    have hTight := (jv_direct_client_tightness inst S.α hPos).2
    linarith
  · push Not at hDirect
    have hSumZero : (∑ k ∈ I, dualContrib inst S.α k j) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      exact le_antisymm (hDirect k hk) (dualContrib_nonneg inst S.α k j)
    rw [hSumZero, mul_zero, add_zero]
    rcases jv_indirect_three_hop_reassignment hMetric hMIS j with ⟨i₀, hi₀I, hBound⟩
    exact le_trans (minClientConn_le inst hI hi₀I j) hBound

/-- **Flagship Theorem — `Jain–Vazirani '01` `(1, 3)`-LMP Primal-Dual Metric UFL Approximation
(`jain_vazirani_01_ufl_lmp_three_approx`, `doi:10.1145/375827.375845`, Theorem 4):**
On every finite `3`-hop metric UFL instance `inst`, any Phase 1 continuous dual-ascent execution `S`
and Phase 2 chronological conflict-graph MIS `I` (`hI : I.Nonempty`) satisfy:
1. **`(1, 3)`-LMP Dual Guarantee:** `C(I) + 3 F(I) ≤ 3 ∑_j α_j`;
2. **`(1, 3)`-LMP Fractional LP Guarantee:** `C(I) + 3 F(I) ≤ 3 OPT_{LP}(sol)` for every fractional
   LP solution `sol`;
3. **Unweighted `3`-Approximation Guarantee:** `F(I) + C(I) ≤ 3 OPT_{LP}(sol)`. -/
theorem jain_vazirani_01_ufl_lmp_three_approx {m n : ℕ} {inst : UFLInstance m n}
    (hMetric : IsThreeHopMetric inst) (S : JVPhase1State inst)
    {I : Finset (Fin m)} (hI : I.Nonempty) (hMIS : IsChronologicalMIS inst S I) :
    optConnCostToOpen inst I hI + 3 * facilityCost inst I ≤ 3 * (∑ j : Fin n, S.α j) ∧
    (∀ sol : FractionalUFLSolution inst,
      optConnCostToOpen inst I hI + 3 * facilityCost inst I ≤ 3 * sol.lpTotalCost ∧
      facilityCost inst I + optConnCostToOpen inst I hI ≤ 3 * sol.lpTotalCost) := by
  have hDualLMP :
      optConnCostToOpen inst I hI + 3 * facilityCost inst I ≤ 3 * (∑ j : Fin n, S.α j) := by
    rw [jv_facility_cost_eq_sum_client_contribs S hMIS.subset_tempOpen,
      optConnCostToOpen, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => jv_per_client_lmp_charge_le hMetric hI hMIS j
  exact ⟨hDualLMP, fun sol => ufl_lmp_dual_to_primal_bounds hI S.dual_feasible hDualLMP sol⟩

/-! ## Section 4: Concrete Metric Witness (`7 ≤ 12`), Non-Metric `3`-Hop Counterexample (`104 > 12`),
    Star Tightness Family, & Executable `decide` Verifiers -/

/-- Concrete `2`-facility, `2`-client metric UFL instance (`f = (1, 2)`,
`c(0, 0) = 1`, `c(0, 1) = 3`, `c(1, 0) = 1`, `c(1, 1) = 1`) where `c(0, 1) = 3 = 1 + 1 + 1`
attains the `3`-hop metric bound with equality. -/
def jvMetric2x2Inst : UFLInstance 2 2 where
  openCost i := if i.val = 0 then 1 else 2
  connCost i j :=
    if i.val = 0 then
      if j.val = 0 then 1 else 3
    else
      1
  openCost_nonneg i := by fin_cases i <;> norm_num
  connCost_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- Non-metric `2 × 2` UFL counterexample obtained from `jvMetric2x2Inst` by inflating the single
indirect edge `c(0, 1)` from `3` to `100 > 3`, violating `IsThreeHopMetric` while keeping every
Phase 1 dual-ascent contribution `max(0, 2 - c(0, 1)) = 0` unchanged. -/
def jvNonMetric2x2Inst : UFLInstance 2 2 where
  openCost i := if i.val = 0 then 1 else 2
  connCost i j :=
    if i.val = 0 then
      if j.val = 0 then 1 else 100
    else
      1
  openCost_nonneg i := by fin_cases i <;> norm_num
  connCost_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- Direct verification that `jvMetric2x2Inst` satisfies `IsThreeHopMetric` whereas
`jvNonMetric2x2Inst` violates `IsThreeHopMetric` at `(i₀, i', j, j') = (0, 1, 1, 0)`. -/
theorem jv2x2_metric_vs_nonMetric :
    IsThreeHopMetric jvMetric2x2Inst ∧
    ¬ IsThreeHopMetric jvNonMetric2x2Inst := by
  constructor
  · intro i₀ i' j j'
    fin_cases i₀ <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
      norm_num [jvMetric2x2Inst]
  · intro h
    have hBad := h 0 1 1 0
    norm_num [jvNonMetric2x2Inst] at hBad

/-- Phase 1 continuous dual-ascent execution on `jvMetric2x2Inst`: both clients freeze at
`α = (2, 2)`, both facilities open at `t = (2, 2)` (`T = {0, 1}`), client `0` freezes at `0`, and
client `1` freezes at `1`. -/
def jvMetric2x2Phase1 : JVPhase1State jvMetric2x2Inst where
  α _ := 2
  tempOpen := {0, 1}
  openTime _ := 2
  witnessFac j := if j.val = 0 then 0 else 1
  dual_feasible := by
    constructor
    · intro j; fin_cases j <;> norm_num
    · intro i
      fin_cases i <;>
        · simp [Fin.sum_univ_two, dualContrib, jvMetric2x2Inst]
          norm_num
  tempOpen_tight := by
    intro i _
    fin_cases i <;>
      · simp [Fin.sum_univ_two, dualContrib, jvMetric2x2Inst]
        norm_num
  openTime_nonneg := by intro i; fin_cases i <;> norm_num
  contrib_pos_mem_tempOpen := by
    intro i _ _
    fin_cases i <;> simp
  contrib_pos_freeze_le_openTime := by
    intro i j _ _
    fin_cases i <;> fin_cases j <;> norm_num
  witness_mem_tempOpen := by
    intro j
    fin_cases j <;> simp
  witness_conn_le_alpha := by
    intro j
    fin_cases j <;> norm_num [jvMetric2x2Inst]
  witness_openTime_le_alpha := by
    intro j
    fin_cases j <;> norm_num

/-- Phase 1 continuous dual-ascent execution on `jvNonMetric2x2Inst`: **identical** potentials
`α = (2, 2)`, opening times `t = (2, 2)`, and temporarily open set `T = {0, 1}` remain `100%` valid
because `max(0, 2 - 100) = 0 = max(0, 2 - 3)`. -/
def jvNonMetric2x2Phase1 : JVPhase1State jvNonMetric2x2Inst where
  α _ := 2
  tempOpen := {0, 1}
  openTime _ := 2
  witnessFac j := if j.val = 0 then 0 else 1
  dual_feasible := by
    constructor
    · intro j; fin_cases j <;> norm_num
    · intro i
      fin_cases i <;>
        · simp [Fin.sum_univ_two, dualContrib, jvNonMetric2x2Inst]
          norm_num
  tempOpen_tight := by
    intro i _
    fin_cases i <;>
      · simp [Fin.sum_univ_two, dualContrib, jvNonMetric2x2Inst]
        norm_num
  openTime_nonneg := by intro i; fin_cases i <;> norm_num
  contrib_pos_mem_tempOpen := by
    intro i _ _
    fin_cases i <;> simp
  contrib_pos_freeze_le_openTime := by
    intro i j _ _
    fin_cases i <;> fin_cases j <;> norm_num
  witness_mem_tempOpen := by
    intro j
    fin_cases j <;> simp
  witness_conn_le_alpha := by
    intro j
    fin_cases j <;> norm_num [jvNonMetric2x2Inst]
  witness_openTime_le_alpha := by
    intro j
    fin_cases j <;> norm_num

/-- `I = {0}` is a valid Phase 2 chronological MIS for BOTH `jvMetric2x2Phase1` and
`jvNonMetric2x2Phase1`, because facilities `0` and `1` both receive positive dual contribution
`1 > 0` from shared client `j' = 0`. -/
theorem jv2x2_singleton_zero_isChronologicalMIS :
    IsChronologicalMIS jvMetric2x2Inst jvMetric2x2Phase1 ({0} : Finset (Fin 2)) ∧
    IsChronologicalMIS jvNonMetric2x2Inst jvNonMetric2x2Phase1 ({0} : Finset (Fin 2)) := by
  constructor
  · refine
      { subset_tempOpen := by simp [jvMetric2x2Phase1]
        independent := by
          intro i₁ hi₁ i₂ hi₂ hne
          rw [Finset.mem_singleton] at hi₁ hi₂
          exact False.elim (hne (hi₁.trans hi₂.symm))
        chronological_dom := ?_ }
    intro i' hi' hNotI
    fin_cases i'
    · exact False.elim (hNotI (Finset.mem_singleton_self 0))
    · refine ⟨0, Finset.mem_singleton_self 0, by norm_num [jvMetric2x2Phase1], 0, ?_, ?_⟩ <;>
        norm_num [dualContrib, jvMetric2x2Inst, jvMetric2x2Phase1]
  · refine
      { subset_tempOpen := by simp [jvNonMetric2x2Phase1]
        independent := by
          intro i₁ hi₁ i₂ hi₂ hne
          rw [Finset.mem_singleton] at hi₁ hi₂
          exact False.elim (hne (hi₁.trans hi₂.symm))
        chronological_dom := ?_ }
    intro i' hi' hNotI
    fin_cases i'
    · exact False.elim (hNotI (Finset.mem_singleton_self 0))
    · refine ⟨0, Finset.mem_singleton_self 0, by norm_num [jvNonMetric2x2Phase1], 0, ?_, ?_⟩ <;>
        norm_num [dualContrib, jvNonMetric2x2Inst, jvNonMetric2x2Phase1]

/-- **Metric `7 ≤ 12` Witness vs. Non-Metric `3`-Hop Necessity Counterexample (`104 > 12`):**
On `jvMetric2x2Inst` (`c(0, 1) = 3`), `I = {0}` achieves `C(I) + 3 F(I) = 4 + 3 = 7 ≤ 12 = 3 ∑ α_j`;
on `jvNonMetric2x2Inst` (`c(0, 1) = 100 > 3`), every Phase 1 and Phase 2 primal-dual invariant holds,
yet `LHS = C(I) + 3 F(I) = 101 + 3 = 104 > 12 = 3 ∑ α_j = RHS` (and even unweighted
`C(I) + F(I) = 102 > 12`), proving that `IsThreeHopMetric` is strictly necessary. -/
theorem jv01_metric_witness_vs_nonMetric_104_gt_12_counterexample :
    let hI : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
    IsThreeHopMetric jvMetric2x2Inst ∧
    ¬ IsThreeHopMetric jvNonMetric2x2Inst ∧
    jvNonMetric2x2Inst.connCost 0 1 = 100 ∧
    optConnCostToOpen jvMetric2x2Inst {0} hI + 3 * facilityCost jvMetric2x2Inst {0} = 7 ∧
    3 * (∑ j : Fin 2, jvMetric2x2Phase1.α j) = 12 ∧
    optConnCostToOpen jvNonMetric2x2Inst {0} hI + 3 * facilityCost jvNonMetric2x2Inst {0} = 104 ∧
    facilityCost jvNonMetric2x2Inst {0} + optConnCostToOpen jvNonMetric2x2Inst {0} hI = 102 ∧
    3 * (∑ j : Fin 2, jvNonMetric2x2Phase1.α j) = 12 ∧
    3 * (∑ j : Fin 2, jvNonMetric2x2Phase1.α j) <
      optConnCostToOpen jvNonMetric2x2Inst {0} hI + 3 * facilityCost jvNonMetric2x2Inst {0} := by
  rcases jv2x2_metric_vs_nonMetric with ⟨hM, hNM⟩
  refine ⟨hM, hNM, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp [optConnCostToOpen, minClientConn, facilityCost, Fin.sum_univ_two,
        jvMetric2x2Inst, jvNonMetric2x2Inst, jvMetric2x2Phase1, jvNonMetric2x2Phase1]
      norm_num

/-- Zero-distance `k`-client star UFL family (`f₀ = k`, `c(0, j) = 0`) witnessing exact equality
`C(I) + 3 F(I) = 0 + 3 k = 3 ∑_j α_j = 3 OPT_{LP}` in the `(1, 3)`-LMP bound for every `k ≥ 1`. -/
def jvStarTightInst (k : ℕ) : UFLInstance 1 k where
  openCost _ := k
  connCost _ _ := 0
  openCost_nonneg _ := Nat.cast_nonneg k
  connCost_nonneg _ _ := le_rfl

/-- Exact `(1, 3)`-LMP multiplier-`3` tightness on `jvStarTightInst k`: the facility multiplier `3`
in `C(I) + 3 F(I) ≤ 3 ∑_j α_j` cannot be replaced by any `γ_f < 3` even on `1`-facility metrics. -/
theorem jvStarTightInst_lmp_eq (k : ℕ) :
    let inst := jvStarTightInst k
    let α : Fin k → ℚ := fun _ => 1
    let I : Finset (Fin 1) := {0}
    let hI : I.Nonempty := Finset.singleton_nonempty 0
    IsThreeHopMetric inst ∧
    IsDualFeasible inst α ∧
    optConnCostToOpen inst I hI + 3 * facilityCost inst I = 3 * (∑ j : Fin k, α j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _
    simp [jvStarTightInst]
  · refine ⟨fun _ => by norm_num, fun i => ?_⟩
    fin_cases i
    simp [dualContrib, jvStarTightInst]
  · simp [optConnCostToOpen, minClientConn, facilityCost, jvStarTightInst]

/-- Pure-`ℕ` kernel-reducible `3`-hop metric checker for executable `decide` witnesses. -/
def checkNatThreeHop (m n : ℕ) (c : Fin m → Fin n → ℕ) : Bool :=
  (List.finRange m).all fun i₀ =>
    (List.finRange m).all fun i' =>
      (List.finRange n).all fun j =>
        (List.finRange n).all fun j' =>
          decide (c i₀ j ≤ c i' j + c i' j' + c i₀ j')

/-- Pure-`ℕ` kernel-reducible Jain–Vazirani `(1, 3)`-LMP audit checking dual feasibility,
tightness on `openSet`, conflict independence, and `C(I) + 3 F(I) ≤ 3 ∑_j α_j`. -/
def checkNatJVLMP (m n : ℕ) (f : Fin m → ℕ) (c : Fin m → Fin n → ℕ)
    (α : Fin n → ℕ) (openSet : List (Fin m)) (assign : Fin n → Fin m) : Bool :=
  let dualOk :=
    (List.finRange m).all fun i =>
      decide (((List.finRange n).map fun j => α j - c i j).sum ≤ f i)
  let tightOk :=
    openSet.all fun i =>
      decide (((List.finRange n).map fun j => α j - c i j).sum == f i)
  let indepOk :=
    openSet.all fun i₁ =>
      openSet.all fun i₂ =>
        if i₁ == i₂ then true
        else
          (List.finRange n).all fun j =>
            decide (¬ (c i₁ j < α j ∧ c i₂ j < α j))
  let assignOk := openSet.length > 0 && (List.finRange n).all fun j => openSet.contains (assign j)
  let connSum := ((List.finRange n).map fun j => c (assign j) j).sum
  let facSum := (openSet.map f).sum
  let dualSum := ((List.finRange n).map α).sum
  dualOk && tightOk && indepOk && assignOk && decide (connSum + 3 * facSum ≤ 3 * dualSum)

/-- Concrete `1D` line metric (`3` facilities at `{0, 4, 8}` with opening costs `{3, 2, 3}`,
`4` clients at `{1, 3, 5, 7}` with dual potentials `{2, 2, 2, 2}` and MIS `{1}` opening the center
facility at `4`: `C({1}) = 3 + 1 + 1 + 3 = 8`, `F({1}) = 2`, `C + 3 F = 14 ≤ 24 = 3 · 8`) and
`2 × 2` metric vs. non-metric witnesses — all verified by kernel `decide`. -/
theorem jv01_executable_nat_witnesses_decide :
    let cMetric2x2 : Fin 2 → Fin 2 → ℕ :=
      fun i j => if i.val == 0 then (if j.val == 0 then 1 else 3) else 1
    let cNonMetric2x2 : Fin 2 → Fin 2 → ℕ :=
      fun i j => if i.val == 0 then (if j.val == 0 then 1 else 100) else 1
    let f2 : Fin 2 → ℕ := fun i => if i.val == 0 then 1 else 2
    let α2 : Fin 2 → ℕ := fun _ => 2
    let facPos3 : Fin 3 → ℕ := fun i => 4 * i.val
    let cliPos4 : Fin 4 → ℕ := fun j => 2 * j.val + 1
    let cLine3x4 : Fin 3 → Fin 4 → ℕ :=
      fun i j => max (facPos3 i - cliPos4 j) (cliPos4 j - facPos3 i)
    let f3 : Fin 3 → ℕ := fun i => if i.val == 1 then 2 else 3
    let α4 : Fin 4 → ℕ := fun _ => 2
    checkNatThreeHop 2 2 cMetric2x2 = true ∧
    checkNatThreeHop 2 2 cNonMetric2x2 = false ∧
    checkNatJVLMP 2 2 f2 cMetric2x2 α2 [0] (fun _ => 0) = true ∧
    checkNatJVLMP 2 2 f2 cNonMetric2x2 α2 [0] (fun _ => 0) = false ∧
    checkNatThreeHop 3 4 cLine3x4 = true ∧
    checkNatJVLMP 3 4 f3 cLine3x4 α4 [1] (fun _ => 1) = true := by
  decide

end PNP.JainVazirani01UFLPrimalDualLMPCore
