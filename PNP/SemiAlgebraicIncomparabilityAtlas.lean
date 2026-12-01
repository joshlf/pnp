/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KnapsackCPVsSoSIncomparability
import PNP.LiftAndProjectGrandAtlas
import PNP.SoSAndSheraliAdamsAtlas
import PNP.PudlakCuttingPlanesLowerBound
import PNP.StabbingPlanesTseitinAndPHP
import PNP.ResolutionWidthGameAndSAAtlas

/-!
# Semi-Algebraic Proof Complexity & Mutual Incomparability Grand Atlas

This module is the capstone synthesis uniting our semi-algebraic, polyhedral, lift-and-project,
and resolution proof-complexity formalizations across exact `ℚ` / `Int` certificates:

1. **Resolution Strictly Below Semi-Algebraic & Branching Systems (`Section 1`):**
   - Formalizes `cp_p_simulates_dagRes_sys` (`DAGRes ≤_p CP`) alongside the published
     `DAGRes ≤_p SA ≤_p SoS` chain (`dagRes_le_p_sa_le_p_sos`) and `DAGRes ≤_p CP ≤_p SP`
     (`sp_p_simulates_dagCP`, `sp_p_simulates_dagRes`).
   - Proves `dagRes_cannot_p_simulate_sos` and `treeRes_cannot_p_simulate_sos` unconditionally via
     `bphpCNF n n (2 ^ (2 * n) + 1)` (`bphp_dagRes_exp_lower_bound`), complementing
     `dagRes_strictly_p_dominated_by_sp`, `treeRes_strictly_p_dominated_by_sp`,
     `cutting_planes_exponentially_separates_from_treeRes`, and `gridTseitin_dag_resolution_lower_bound`.

2. **Lift-and-Project Hierarchy Separations (`Section 2`):**
   - Synthesizes `LS ≤_p LS₊` (`lsToLSPlus`), Round-`1` equivalence `LS₊(1) ↔ SoS₂`,
     `LS₊(r) → SoS_{2r + 2}`, and `n`-round completeness for `LS₊` and `CG`/`CP`.
   - Unites `LS ⊊_p LS₊` on `Clique_n` (`1` vs. `n - 2` rounds) and `PHP_n` (`1` round / `N_+(PHP_n) = ∅`
     vs. `n - 1` `LS` rounds), together with `TreeSA ⊊_p {SA, LS₊}` (`2 ^ (n - 1)` `TreeSA` size
     vs. `O(n ^ 4)` `SA` and `O(n ^ 3)` `LS₊`).

3. **Unconditional Mutual Incomparability `CP ⋈_p SoS` & `CP / CG ⋈ LS₊` (`Section 3`):**
   - **`knapsackPolySystem n k`:** `5`-line, `1`-division Cutting Planes refutation
     (`HasCGRefutation 1`) vs. Grigoriev (*Comput. Complex.* 10(2):139–154, 2001) & Laurent
     (*Math. Oper. Res.* 28(4):870–883, 2003) sharp linear `SoS` degree bound
     `min (k + 1) (n - k)` (matched by explicit `min (k + 1) (n - k)` upper bound),
     exponential `2 ^ (n / 256)` `SoS` size lower bound (`n ≥ 256`), and `n / 2 - 1` `LS₊` rounds.
   - **`bphpCNF n n (2 ^ (2 * n) + 1)`:** polynomial `≤ 2 ^ (13 * n)` `SoS` size vs. exponential
     `2 ^ (2 ^ (n / 7) - 1)` `CP` size, yielding `¬ PSimulates cuttingPlanesSystem sosSystem` and
     `PolyPIncomparable polyCPSystem polySoSSystem` (`CP ⋈_p SoS`).
   - **`cliquePolytope n`:** `1`-round `O(n²)` `LS₊` vs. `Θ(log n)` `CG`/`CP` division rank
     (`cp_lsPlus_round_incomparable`).

4. **Universal Hardness Barriers & Master Landscape (`Sections 4–5`):**
   - Collects unconditional hardness across every tier (`CP` `2 ^ Ω(n ^ (1/8))` `Clique–Coloring`
     and `BPHP`; `SoS` / `SA` / `LS₊` `2 ^ Ω(n)` / `Ω(n)` Expander Tseitin, `allCubeCNF`,
     `unsatParityCNF`, `K_n` Tseitin, `2 ^ (n - 1)` `O'Donnell` `SoS` bit-length barrier, and
     Knapsack; `DAGRes` `2 ^ Ω(√N)` `4D`-grid Tseitin and `2 ^ (2 ^ Ω(n))` `BPHP`).
   - Packages the complete landscape in `SemiAlgebraicIncomparabilityAtlasPackage` and
     `semi_algebraic_incomparability_atlas`.

External Lean 4 prior art in related proof-complexity and polynomial optimization libraries
includes `cslib-community/cslib-frontier` (`SumOfSquares/`, `LovaszTheta.lean`, `SubsetSum.lean`)
and `open-goat/pequalnp-proofs` (`Defs/SearchSoS.lean`); this atlas synthesizes the published
`PNP.*` hierarchies (`LiftAndProjectGrandAtlas`, `SoSAndSheraliAdamsAtlas`,
`PudlakCuttingPlanesLowerBound`, `StabbingPlanesTseitinAndPHP`) together with
`PNP.KnapsackSymmetricPseudoExpCore`, `PNP.GrigorievKnapsackSoSLowerBound`, and
`PNP.KnapsackCPVsSoSIncomparability`.

## References

- Dima Grigoriev, *Complexity of Positivstellensatz proofs for the knapsack*,
  Comput. Complex. 10(2):139–154, 2001 (DOI 10.1007/s00037-001-8192-0).
- Monique Laurent, *Lower bounds for the number of iterations in semidefinite hierarchies for the
  cut polytope*, Math. Oper. Res. 28(4):870–883, 2003.
- Pavel Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone computations*,
  J. Symbolic Logic 62(3):981–998, 1997.
- Albert Atserias and Tuomas Hakoniemi, *Size–degree trade-offs for sums-of-squares and
  Positivstellensatz*, SIAM J. Comput. 50(4):1143–1170, 2021.
- Dima Grigoriev, Edward A. Hirsch, and Dmitrii V. Pasechnik, *Complexity of semi-algebraic proofs*,
  Mosc. Math. J. 2(4):647–679, 2002.
- László Lovász and Alexander Schrijver, *Cones of matrices and set-functions and 0–1 optimization*,
  SIAM J. Optim. 1(2):166–190, 1991.
- Paul Beame, Noah Fleming, Russell Impagliazzo, Antonina Kolokolova, Denis Pankratov,
  Toniann Pitassi, and Robert Robere, *Stabbing planes*, ITCS 2018 / J. ACM 69(5), 2022.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SemiAlgebraicIncomparabilityAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.MonotoneKWAndRazborovBarrier (cliqueColoringSplitCNF)
open PNP.PudlakRealMonotoneCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.StabbingPlanes
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2MatVec)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.ChvatalGomoryRankCore
open PNP.ChvatalGomoryRankBounds
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.BinaryRatPolyWordCore
open PNP.SAAndSoSWordVerifiers
open PNP.SoSWordVerifier
open PNP.ODonnellSoSBitComplexity
open PNP.SoSAndSheraliAdamsAtlas
open PNP.LovaszSchrijverPSDCore
open PNP.CliqueCardinalityLSPlusSeparation
open PNP.LSPlusProtectionAndPHPLowerBound
open PNP.LiftAndProjectGrandAtlas
open PNP.BitPigeonholeCPLowerBound
open PNP.MonotoneCircuitFromResolutionLB (phpCNF_dag_width_lower_bound)
open PNP.KnapsackSymmetricPseudoExpCore
open PNP.GrigorievKnapsackSoSLowerBound
open PNP.KnapsackCPVsSoSIncomparability

/-! ## Section 1: Resolution Strictly Below Semi-Algebraic & Branching Proof Systems -/

/-- Cutting Planes polynomially simulates general DAG Resolution (`DAGRes ≤_p CP`) in the
`CNFProofSystem` framework. -/
theorem cp_p_simulates_dagRes_sys : PSimulates cuttingPlanesSystem dagResSystem := by
  refine ⟨6, 2, fun {n cnf} π => ?_⟩
  obtain ⟨ρ, hρ⟩ := cp_p_simulates_dagRes π
  refine ⟨ρ, ?_⟩
  show ρ.size ≤ 6 * (π.size + cnfSize cnf + n + 2) ^ 2
  have h1 : 6 * n + 2 ≤ 6 * (π.size + cnfSize cnf + n + 2) := by omega
  have h2 : π.size + 1 ≤ π.size + cnfSize cnf + n + 2 := by omega
  calc ρ.size ≤ (6 * n + 2) * π.size + 3 := hρ
    _ ≤ (6 * (π.size + cnfSize cnf + n + 2)) * (π.size + 1) := by
        have hmul := Nat.mul_le_mul h1 (Nat.le_refl π.size)
        have hge6 : 6 * n + 2 ≤ 6 * (π.size + cnfSize cnf + n + 2) := h1
        have : 3 ≤ 6 * (π.size + cnfSize cnf + n + 2) := by omega
        linarith
    _ ≤ (6 * (π.size + cnfSize cnf + n + 2)) * (π.size + cnfSize cnf + n + 2) :=
        Nat.mul_le_mul_left _ h2
    _ = 6 * (π.size + cnfSize cnf + n + 2) ^ 2 := by ring

/-- General DAG Resolution `p`-simulates Tree-Like Resolution (`TreeRes ≤_p DAGRes`). -/
theorem dagRes_p_simulates_treeRes_sys : PSimulates dagResSystem treeResSystem := by
  refine ⟨1, 1, fun {n cnf} t => ?_⟩
  obtain ⟨π, hsz, _⟩ := treeRes_embeds_in_dagRes t
  refine ⟨π, ?_⟩
  show π.size ≤ 1 * (t.tree.size + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]
  omega

/-- Explicit `2 ^ (2 ^ Ω(n))` general DAG Resolution lower bound on weak `BPHP_n^M`
(`bphp_dagRes_exp_lower_bound`), obtained by compiling `DAGResProof` into `CPProof`. -/
theorem bphp_dagRes_exp_lower_bound {n : Nat} (hn : 70 ≤ n)
    (π : DAGResProof (bphpCNF n n (2 ^ (2 * n) + 1))) :
    2 ^ (2 ^ (n / 7) - 1) ≤ (6 * ((2 ^ (2 * n) + 1) * n + (2 ^ (2 * n) + 1) * n) + 2) * π.size + 3 := by
  obtain ⟨ρ, hρ⟩ := cp_p_simulates_dagRes π
  exact le_trans (bphp_cp_exponential_lower_bound hn ρ) hρ

/-- **General `DAGRes` cannot `p`-simulate static `SoS` (`dagRes_cannot_p_simulate_sos`):**
follows directly from `cp_cannot_p_simulate_sos` via `DAGRes ≤_p CP`. -/
theorem dagRes_cannot_p_simulate_sos : ¬ PSimulates dagResSystem sosSystem :=
  fun h => cp_cannot_p_simulate_sos (PNP.TC0Frege.PSimulates.trans cp_p_simulates_dagRes_sys h)

/-- **Tree-Like Resolution cannot `p`-simulate static `SoS` (`treeRes_cannot_p_simulate_sos`).** -/
theorem treeRes_cannot_p_simulate_sos : ¬ PSimulates treeResSystem sosSystem :=
  fun h => dagRes_cannot_p_simulate_sos
    (PNP.TC0Frege.PSimulates.trans dagRes_p_simulates_treeRes_sys h)

/-- Bundled theorem package for Resolution vs. Semi-Algebraic and Stabbing Planes proof systems:
`TreeRes ≤_p DAGRes ≤_p {SA ≤_p SoS, CP ≤_p SP}`, `DAGRes ≰_p {SoS, SP, Unary-SP}`,
`TreeRes ≰_p {SoS, SP}`, `CP` vs. `TreeRes` on `PHP_n`, and `2 ^ Ω(√N)` `DAGRes` lower bound on
`4D`-grid Tseitin. -/
structure ResolutionVsSemiAlgebraicPackage : Prop where
  -- `TreeRes ≤_p DAGRes`.
  treeRes_le_dagRes : PSimulates dagResSystem treeResSystem
  -- `DAGRes ≤_p CP`.
  dagRes_le_cp : PSimulates cuttingPlanesSystem dagResSystem
  -- `DAGRes ≤_p SA ≤_p SoS`.
  dagRes_to_sa_and_soS :
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
      (dagResToSA π).denom = 1 ∧ (dagResToSA π).degree ≤ π.width + 1 ∧
      (dagResToSA π).termCount ≤ (4 * n + 3) * π.size ∧
      (dagResToSA π).size ≤
        1 + (4 * n + 3) * π.size * (2 * π.size + 2 * n + maxRawClauseLen cnf + 3)) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : SAProof cnf),
      (saToSoS π).degree ≤ 2 * π.degree ∧
      (saToSoS π).monomialSize ≤ 2 ^ π.degree * π.termCount ∧
      (saToSoS π).termCount ≤ 2 ^ π.degree * π.termCount)
  -- `DAGRes ⊊_p SP` (arbitrary and unary weights).
  dagRes_strict_below_sp :
    PSimulates spSystem dagResSystem ∧
    ¬ PSimulates dagResSystem spSystem ∧
    ¬ PSimulates dagResSystem unarySPSystem
  -- `TreeRes ⊊_p SP`.
  treeRes_strict_below_sp : PSimulates spSystem treeResSystem ∧ ¬ PSimulates treeResSystem spSystem
  -- `DAGRes ≰_p SoS` and `TreeRes ≰_p SoS` via weak `BPHP`.
  res_cannot_sim_sos : ¬ PSimulates dagResSystem sosSystem ∧ ¬ PSimulates treeResSystem sosSystem
  -- `PHP_n`: polynomial `CP` / `SP` vs. `2^n` `TreeRes` and `≥ n` `DAGRes` width.
  php_res_separations :
    ∀ n : Nat,
      (∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
      (∃ π : StabbingPlanesProof (phpCNF n),
        spSize π ≤ 2 * (n + 1) ^ 3 ∧ spProofSize π ≤ 16 * (n + 1) ^ 4) ∧
      (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size) ∧
      (∀ π : DAGResProof (phpCNF n), n ≤ π.width)
  -- Exponential `DAGRes` lower bounds on `gridTseitinCNF` and weak `BPHP`.
  dagRes_exp_lbs :
    (∀ (m : Nat) (hm : 2 ≤ m) (π : DAGResProof (gridTseitinCNF m hm)),
      2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
    (∀ (n : Nat), 70 ≤ n → ∀ π : DAGResProof (bphpCNF n n (2 ^ (2 * n) + 1)),
      2 ^ (2 ^ (n / 7) - 1) ≤
        (6 * ((2 ^ (2 * n) + 1) * n + (2 ^ (2 * n) + 1) * n) + 2) * π.size + 3)

/-- Constructive instantiation of `ResolutionVsSemiAlgebraicPackage`. -/
theorem resolution_vs_semiAlgebraic_package : ResolutionVsSemiAlgebraicPackage where
  treeRes_le_dagRes := dagRes_p_simulates_treeRes_sys
  dagRes_le_cp := cp_p_simulates_dagRes_sys
  dagRes_to_sa_and_soS := ⟨dagRes_le_p_sa_le_p_sos.1, dagRes_le_p_sa_le_p_sos.2.1⟩
  dagRes_strict_below_sp := dagRes_strictly_p_dominated_by_sp
  treeRes_strict_below_sp := treeRes_strictly_p_dominated_by_sp
  res_cannot_sim_sos := ⟨dagRes_cannot_p_simulate_sos, treeRes_cannot_p_simulate_sos⟩
  php_res_separations := fun n =>
    let hsp := sp_refutes_php_poly n
    ⟨cutting_planes_proves_php_poly_size n,
     ⟨hsp.choose, hsp.choose_spec.1, hsp.choose_spec.2.1⟩,
     (cutting_planes_exponentially_separates_from_treeRes n).2.1,
     phpCNF_dag_width_lower_bound n⟩
  dagRes_exp_lbs := ⟨gridTseitin_dag_resolution_lower_bound, fun _ hn π => bphp_dagRes_exp_lower_bound hn π⟩

/-! ## Section 2: Lift-and-Project Hierarchy Separations (`LS ⊊_p LS₊`, `TreeSA ⊊_p {SA, LS₊}`) -/

/-- Bundled theorem package for the polyhedral and semidefinite lift-and-project hierarchy:
`LS ≤_p LS₊`, `LS₊(1) ↔ SoS_2`, `LS₊(r) → SoS_{2r+2}`, `n`-round completeness for `LS₊` and
`CG`/`CP`, strict separation `LS ⊊_p LS₊` on `Clique_n` and `PHP_n`, and strict separation
`TreeSA ⊊_p {SA, LS₊}` on `PHP_n`. -/
structure LiftAndProjectHierarchyPackage : Prop where
  -- Exact simulations and `n`-round completeness across `LS`, `LS₊`, `SoS`, and `CG`/`CP`.
  simulations_and_completeness :
    (∀ {n : Nat} {cnf : CNF n} (π : LSProof cnf),
      (lsToLSPlus π).rounds = π.rounds ∧ (lsToLSPlus π).size = π.size) ∧
    (∀ {n : Nat} (axioms : List (QMLPoly n)),
      (∃ π : LSPlusProof axioms, π.rounds ≤ 1) ↔ Nonempty (Deg2BilinearSoSRefutation axioms)) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : LSPlusCNFProof cnf),
      (lsPlusToSoS π).degree ≤ 2 * π.rounds + 2) ∧
    (∀ {n : Nat} (cnf : CNF n), cnf.Unsatisfiable → ∃ π : LSPlusCNFProof cnf, π.rounds ≤ n) ∧
    (∀ (n : Nat) (P : PolySystem n), (∀ a : Assignment n, ¬ IntSol P a) → HasCGRefutation n P)
  -- Strict separation `LS ⊊_p LS₊` on `Clique_n`: `1` `LS₊` round (`O(n²)`) vs. `n - 2` `LS` rounds.
  ls_vs_lsPlus_clique :
    ∀ n : Nat,
      (∃ D : LSPlusRoundDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 (cliqueIneqQ n),
        D.steps.length ≤ 4 * n * n + 8) ∧
      (∀ r : Nat, r + 2 < n → ¬ HasLSPSRoundDeriv (cliquePolytope n) r (cliqueIneqQ n))
  -- Five-system `PHP_n` hierarchy: `LS₊` (`1` round, `N_+(PHP_n)=∅`), `LS` (`n - 1` rounds),
  -- `SA` (degree `n`, `O(n^4)` size), `TreeSA` (`2^(n-1)` size), `CG`/`CP` (`O(log n)` rank, `O(n^3)`).
  php_five_system_separation :
    ∀ n : Nat,
      ((∀ r : Nat, 1 ≤ r → ∀ y, ¬ LSPlusMatPolytope r (cnfToPolySystem (phpCNF n)) y) ∧
        (∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1 ∧ π.size ≤ 6 * (n + 1) ^ 3 + 20) ∧
        (∃ π : LinearPHPSoSRefutation n, π.degree ≤ 2 ∧ π.termCount ≤ 8 * (n + 1) ^ 3)) ∧
      (∀ π : LSProof (phpCNF n), n - 1 ≤ π.rounds) ∧
      (∀ π : SAProof (phpCNF n), n ≤ π.degree) ∧
      (∃ π : SAProof (phpCNF n),
        π.degree = n ∧ π.denom = 1 ∧ π.termCount ≤ 2 * (n + 1) ^ 3 ∧ π.size ≤ 64 * (n + 1) ^ 4) ∧
      (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) ∧
      (HasCGRefutation (Nat.log 2 n + 1) (cnfToPolySystem (phpCNF n)) ∧
        (1 ≤ n → ∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3))

/-- Constructive instantiation of `LiftAndProjectHierarchyPackage`. -/
theorem lift_and_project_hierarchy_package : LiftAndProjectHierarchyPackage where
  simulations_and_completeness :=
    let h := lsPlus_simulation_and_completeness_chain
    ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1.2⟩
  ls_vs_lsPlus_clique := fun n =>
    let h := clique_lsPlus_vs_ls_and_cg_separation n
    ⟨h.1.1, h.2.1⟩
  php_five_system_separation := fun n =>
    let h := php_five_system_separation_atlas n
    ⟨h.1, fun π => (h.2.1 π).1, h.2.2.1.1, h.2.2.1.2.1, h.2.2.1.2.2, ⟨h.2.2.2.1, h.2.2.2.2.2⟩⟩

/-! ## Section 3: Unconditional Mutual Incomparability `CP ⋈_p SoS` & `CP / CG ⋈ LS₊` -/

/-- Bundled theorem package for the Grigoriev (2001) & Laurent (2003) Knapsack `SoS` lower bound
and unconditional mutual incomparability `CP ⋈_p SoS` / `CP / CG ⋈ LS₊`:
1. Exact symmetric `ℚ` pseudo-expectation `knapsackPE` on `∑ x_i = k + 1/2` (`k < n`), with
   Johnson/Hahn PSD positivity up to `2 * min (k + 1) (min (n - k) (n / 2))`.
2. Sharp linear `SoS` / `Positivstellensatz` degree lower bound `2 * min (k + 1) (n - k)` (and
   matching upper bound `2 * min (k + 1) (n - k) + 2`), plus `n / 2 - 1` `LS₊` round LB and `2 ^ (n / 256)`
   `SoS` monomial/proof size LB at `k = n / 2` (`256 ≤ n`).
3. Contrast with `5`-line, `1`-division `CP` refutation of Knapsack and `≤ 2 ^ (13 * n)` `SoS`
   refutation of weak `BPHP_n^M` (`cp_cannot_p_simulate_sos`, `polyCP_incomparable_polySoS`).
4. Mutual round incomparability `CP / CG ⋈ LS₊` on Knapsack vs. `Clique_n`. -/
structure KnapsackAndIncomparabilityPackage : Prop where
  -- Knapsack pseudo-expectation construction and matching tight `SoS` degree bounds.
  knapsack_tight_sos_degree :
    (∀ {n k : Nat}, k < n → Nonempty (KnapsackSoSPseudoExp n
      (2 * min (k + 1) (min (n - k) (n / 2))) (knapsackHalfInt k))) ∧
    (∀ {n k : Nat}, k < n → ∀ π : PolySoSRefutation (knapsackPolySystem n k),
      2 * min (k + 1) (n - k) ≤ π.degree) ∧
    (∀ {n k : Nat}, k < n → ∃ π : KnapsackSoSRefutation n (knapsackHalfInt k),
      π.degree ≤ 2 * min (k + 1) (n - k) + 2)
  -- Exponential `2 ^ Ω(n)` `SoS` size LB and `Ω(n)` `LS₊` round LB vs. `5`-line `1`-div `CP` UB.
  knapsack_cp_vs_sos_and_lsPlus :
    (∀ n k : Nat, (knapsackCPProof n k).size = 5 ∧ HasCGRefutation 1 (knapsackPolySystem n k)) ∧
    (∀ {n : Nat}, 256 ≤ n → ∀ π : PolySoSRefutation (knapsackPolySystem n (n / 2)),
      n ≤ π.degree ∧ 2 ^ (n / 256) ≤ π.monomialSize ∧ 2 ^ (n / 256) ≤ π.size) ∧
    (∀ {n : Nat}, 1 ≤ n → ∀ π : LSPlusProof (polySystemToQMLAxioms (knapsackPolySystem n (n / 2))),
      n ≤ 2 * π.rounds + 2)
  -- Polynomial `SoS` on weak `BPHP` and unconditional `CP ≰_p SoS` on CNFs.
  bphp_sos_vs_cp :
    (∀ {n : Nat}, 1 ≤ n → (bphpSoSProof n).size ≤ 2 ^ (13 * n)) ∧
    (∀ {n : Nat}, 70 ≤ n → ∀ π : CPProof (bphpCNF n n (2 ^ (2 * n) + 1)),
      2 ^ (2 ^ (n / 7) - 1) ≤ π.size) ∧
    ¬ PSimulates cuttingPlanesSystem sosSystem
  -- Unconditional mutual polynomial incomparability `CP ⋈_p SoS` over `PolySystem`.
  polyCP_incomp_polySoS : PolyPIncomparable polyCPSystem polySoSSystem
  -- Mutual round incomparability `CP / CG ⋈ LS₊` on Knapsack vs. `Clique_n`.
  cp_lsPlus_round_incomp :
    (∀ n : Nat, 1 ≤ n →
      HasCGRefutation 1 (knapsackPolySystem n (n / 2)) ∧
      ∀ π : LSPlusProof (polySystemToQMLAxioms (knapsackPolySystem n (n / 2))),
        n ≤ 2 * π.rounds + 2) ∧
    (∀ n r : Nat,
      (∃ D : LSPlusRoundDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 (cliqueIneqQ n),
        D.steps.length ≤ 4 * n * n + 8) ∧
      (2 ^ (r + 1) < n → ¬ CGClosure r (cliquePolytope n) (cliqueIneq n)))

/-- Constructive instantiation of `KnapsackAndIncomparabilityPackage`. -/
theorem knapsack_and_incomparability_package : KnapsackAndIncomparabilityPackage where
  knapsack_tight_sos_degree :=
    ⟨fun hk => ⟨knapsackPE_is_pseudoExp _ _ hk⟩,
     fun hk π => grigoriev_knapsack_poly_sos_degree_lb hk π,
     fun hk => knapsack_sos_degree_upper_bound hk⟩
  knapsack_cp_vs_sos_and_lsPlus :=
    ⟨knapsack_cp_vs_sos_incomparability_synthesis.1,
     knapsack_cp_vs_sos_incomparability_synthesis.2.1,
     fun hn π => (cp_knapsack_one_division_linear_refutation _ 0).2 hn π⟩
  bphp_sos_vs_cp :=
    ⟨knapsack_cp_vs_sos_incomparability_synthesis.2.2.1,
     fun hn π => bphp_cp_exponential_lower_bound hn π,
     cp_cannot_p_simulate_sos⟩
  polyCP_incomp_polySoS := polyCP_incomparable_polySoS
  cp_lsPlus_round_incomp := knapsack_cp_vs_sos_incomparability_synthesis.2.2.2.2.2

/-! ## Section 4: Universal Hardness Obstructions Across Every Proof-Complexity Tier -/

/-- Bundled theorem package recording unconditional hardness barriers across every tier of the
semi-algebraic lattice (ensuring no system here is polynomially bounded):
`CP` (`Clique–Coloring` and `BPHP`), `SoS` / `SA` / `LS₊` (Expander Tseitin, `allCubeCNF`,
`unsatParityCNF`, `K_n` Tseitin, `O'Donnell` `2 ^ (n - 1)` `SoS` bit-length barrier, and Knapsack),
and `DAGRes` (`gridTseitinCNF` and `BPHP`). -/
structure UniversalHardnessBarriersPackage : Prop where
  -- Pudlák `Clique–Coloring` `2 ^ Ω(n^(1/8))` and superpolynomial `CP` lower bounds.
  cp_clique_coloring_lbs :
    (∀ {t n : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∀ π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF, 2 ^ t ≤ π.size + 1) ∧
    (∀ A d : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧ ∀ π : CPProof (cliqueColoringSplitCNF n k).toCNF, A * n ^ d < π.size)
  -- Expander Tseitin `Ω(n)` degree / `LS₊` rounds and `2 ^ Ω(n)` `SoS` / `SA` size lower bounds.
  expander_tseitin_sos_sa_lsPlus_lbs :
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n → ∀ b : Fin (2 * n) → Bool,
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      (∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size)) ∧
    (∀ (n : Nat), 12080 ≤ n → ∀ b : Fin (2 * n) → Bool,
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (∀ π : LSPlusCNFProof (f2LinearSystemCNF (explicitExpanderMat n) b), n / 1208 - 9 ≤ π.rounds) ∧
      (∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b), n / 604 - 18 < π.degree))
  -- Exact `n - 1` `CG`/`LS₊` rank on `allCubeCNF` & `unsatParityCNF`, and `Ω(n^2)` `CG` on `K_n` Tseitin.
  cube_parity_complete_tseitin_lbs :
    (∀ {n : Nat}, 2 ≤ n →
      CGRankAtLeast (n - 1) (cnfToPolySystem (allCubeCNF n)) ∧
      (∀ π : LSPlusCNFProof (allCubeCNF n), n - 1 ≤ π.rounds) ∧
      CGRankAtLeast (n - 1) (cnfToPolySystem (unsatParityCNF n)) ∧
      (∀ π : LSPlusCNFProof (unsatParityCNF n), n - 1 ≤ π.rounds)) ∧
    (∀ {n : Nat}, 6 ≤ n →
      CGRankAtLeast ((n / 2 - 2) * (n / 2))
        (cnfToPolySystem (tseitinCNF (completeGraph n) (completeOddCharge n))))
  -- O'Donnell's `2 ^ (n - 1)` bit-length obstruction for bounded-degree `RealSoSRefutation`.
  odonnell_bit_complexity_barrier :
    (∀ n : Nat, ∃ P : RealSoSRefutation n,
      P.certConst = -1 ∧ P.degree ≤ 2 ∧ P.sqBall = [] ∧ P.sqBoth = []) ∧
    (∀ {n : Nat}, 1 ≤ n → ∀ (P : RealSoSRefutation n) {ε : ℚ},
      ε ≤ 1 / 2 → P.certConst ≤ -(1 - ε) →
      ∀ (enc : List (List (BinaryRatTerm n))),
        enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth →
        2 ^ (n - 1) ≤ 2 * binaryPolyListBitLen enc + 1)

/-- Constructive instantiation of `UniversalHardnessBarriersPackage`. -/
theorem universal_hardness_barriers_package : UniversalHardnessBarriersPackage where
  cp_clique_coloring_lbs :=
    ⟨fun ht hn π => (pudlak_cutting_planes_synthesis.2.2.1 ht hn π).1,
     pudlak_cutting_planes_synthesis.2.2.2.1⟩
  expander_tseitin_sos_sa_lsPlus_lbs :=
    ⟨sos_sherali_adams_tradeoff_and_bit_complexity_atlas.2.2.1.2.2,
     fun n hn b hunsat => (lsPlus_grand_separation_matrix.2.2.1 n hn b hunsat)⟩
  cube_parity_complete_tseitin_lbs :=
    let hct := cube_parity_and_tseitin_linear_lsPlus_cg_atlas
    ⟨fun hn =>
      ⟨(hct.1 hn).2.2.1, (hct.1 hn).2.2.2.2, (hct.2.1 hn).2.2.1, (hct.2.1 hn).2.2.2.2⟩,
     fun hn => (hct.2.2.1 hn).2.1⟩
  odonnell_bit_complexity_barrier :=
    sos_sherali_adams_tradeoff_and_bit_complexity_atlas.2.2.2.2.1

/-! ## Section 5: Master Semi-Algebraic Incomparability Grand Atlas -/

/-- Master package uniting the entire semi-algebraic, polyhedral, lift-and-project, and resolution
proof-complexity hierarchy in Lean 4:
1. Resolution strictly below Semi-Algebraic & Stabbing Planes (`resolution`),
2. Lift-and-Project Hierarchy separations (`liftAndProject`),
3. Grigoriev–Laurent Knapsack & unconditional `CP ⋈_p SoS` / `CP / CG ⋈ LS₊` incomparability
   (`knapsackIncomparability`),
4. Universal hardness barriers across all tiers (`hardnessBarriers`). -/
structure SemiAlgebraicIncomparabilityAtlasPackage : Prop where
  -- Resolution vs. semi-algebraic and branching systems.
  resolution : ResolutionVsSemiAlgebraicPackage
  -- Lift-and-project hierarchy (`LS ⊊_p LS₊`, `TreeSA ⊊_p {SA, LS₊}`, completeness).
  liftAndProject : LiftAndProjectHierarchyPackage
  -- Knapsack `SoS` degree/size LB vs. `CP` UB and `CP ⋈_p SoS` / `CP / CG ⋈ LS₊`.
  knapsackIncomparability : KnapsackAndIncomparabilityPackage
  -- Universal hardness barriers across `CP`, `SoS`, `SA`, `LS₊`, and `DAGRes`.
  hardnessBarriers : UniversalHardnessBarriersPackage

/-- **Semi-Algebraic Proof Complexity & Incomparability Grand Atlas
(`semi_algebraic_incomparability_atlas`):**
Master constructive theorem instantiating `SemiAlgebraicIncomparabilityAtlasPackage`. -/
theorem semi_algebraic_incomparability_atlas : SemiAlgebraicIncomparabilityAtlasPackage where
  resolution := resolution_vs_semiAlgebraic_package
  liftAndProject := lift_and_project_hierarchy_package
  knapsackIncomparability := knapsack_and_incomparability_package
  hardnessBarriers := universal_hardness_barriers_package

/-- **Headline Semi-Algebraic Separation & Incomparability Tuple
(`semiAlgebraic_hierarchy_and_incomparability_summary`):**
Flat projection of the core hierarchy simulations, strict separations, and mutual
incomparabilities:
1. `TreeRes ≤_p DAGRes ≤_p CP` and `DAGRes ≤_p SA ≤_p SoS`, with `¬ PSimulates dagResSystem sosSystem`
   and `¬ PSimulates dagResSystem spSystem`;
2. `TreeSA ⊊_p SA` and `LS ⊊_p LS₊` on `PHP_n` / `Clique_n`;
3. `knapsackPolySystem`: `5`-line `1`-div `CP` vs. `min (k + 1) (n - k)` `SoS` degree, `2 ^ Ω(n)`
   `SoS` size, and `Ω(n)` `LS₊` rounds;
4. Unconditional `¬ PSimulates cuttingPlanesSystem sosSystem` on CNFs (`bphpCNF`) and
   `PolyPIncomparable polyCPSystem polySoSSystem` (`CP ⋈_p SoS`), plus `CP / CG ⋈ LS₊`. -/
theorem semiAlgebraic_hierarchy_and_incomparability_summary :
    (PSimulates dagResSystem treeResSystem ∧
      PSimulates cuttingPlanesSystem dagResSystem ∧
      ¬ PSimulates dagResSystem sosSystem ∧
      ¬ PSimulates dagResSystem spSystem) ∧
    (∀ n : Nat,
      (∃ π : SAProof (phpCNF n), π.degree = n ∧ π.size ≤ 64 * (n + 1) ^ 4) ∧
      (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.size) ∧
      (∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1 ∧ π.size ≤ 6 * (n + 1) ^ 3 + 20) ∧
      (∀ π : LSProof (phpCNF n), n - 1 ≤ π.rounds)) ∧
    ((∀ n k : Nat, (knapsackCPProof n k).size = 5 ∧ HasCGRefutation 1 (knapsackPolySystem n k)) ∧
      (∀ {n k : Nat}, k < n → ∀ π : PolySoSRefutation (knapsackPolySystem n k),
        2 * min (k + 1) (n - k) ≤ π.degree) ∧
      (∀ {n : Nat}, 256 ≤ n → ∀ π : PolySoSRefutation (knapsackPolySystem n (n / 2)),
        2 ^ (n / 256) ≤ π.size) ∧
      (∀ {n : Nat}, 1 ≤ n → ∀ π : LSPlusProof (polySystemToQMLAxioms (knapsackPolySystem n (n / 2))),
        n ≤ 2 * π.rounds + 2)) ∧
    (¬ PSimulates cuttingPlanesSystem sosSystem ∧
      PolyPIncomparable polyCPSystem polySoSSystem ∧
      (∀ n r : Nat,
        (∃ D : LSPlusRoundDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 (cliqueIneqQ n),
          D.steps.length ≤ 4 * n * n + 8) ∧
        (2 ^ (r + 1) < n → ¬ CGClosure r (cliquePolytope n) (cliqueIneq n)))) := by
  let A := semi_algebraic_incomparability_atlas
  refine ⟨⟨A.resolution.treeRes_le_dagRes, A.resolution.dagRes_le_cp,
      A.resolution.res_cannot_sim_sos.1, A.resolution.dagRes_strict_below_sp.2.1⟩,
    fun n =>
      let hp := A.liftAndProject.php_five_system_separation n
      ⟨⟨hp.2.2.2.1.choose, hp.2.2.2.1.choose_spec.1, hp.2.2.2.1.choose_spec.2.2.2⟩,
       fun T => (hp.2.2.2.2.1 T).2,
       hp.1.2.1,
       hp.2.1⟩,
    ⟨A.knapsackIncomparability.knapsack_cp_vs_sos_and_lsPlus.1,
     A.knapsackIncomparability.knapsack_tight_sos_degree.2.1,
     fun hn π => (A.knapsackIncomparability.knapsack_cp_vs_sos_and_lsPlus.2.1 hn π).2.2,
     A.knapsackIncomparability.knapsack_cp_vs_sos_and_lsPlus.2.2⟩,
    ⟨A.knapsackIncomparability.bphp_sos_vs_cp.2.2,
     A.knapsackIncomparability.polyCP_incomp_polySoS,
     A.knapsackIncomparability.cp_lsPlus_round_incomp.2⟩⟩

end PNP.SemiAlgebraicIncomparabilityAtlas
