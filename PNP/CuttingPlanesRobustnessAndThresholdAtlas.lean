/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CuttingPlanesFixedDivisorCore
import PNP.BussCloteCPDivisorEquiv
import PNP.BussCloteCPConnectivityAndNormForm
import PNP.CuttingPlanesRealInterpolationAtlas
import PNP.DisjunctiveCuttingPlanesAtlas
import PNP.MonotoneDepthConnectivityAtlas
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas

/-!
# Cutting Planes Robustness, Fixed-Divisor Equivalence, Connectivity, & Threshold Logic Atlas

This capstone atlas unites the full Buss–Clote (*Cutting Planes, Connectivity, and Threshold Logic*,
*Archive for Mathematical Logic* **35**(1):33–62, 1996, `doi:10.1007/bf01845704`) and
Cook–Coullard–Turán (*Discrete Applied Mathematics* 18(1):25–38, 1987) formalization across
`PNP.CuttingPlanesFixedDivisorCore`, `PNP.BussCloteCPDivisorEquiv`, and
`PNP.BussCloteCPConnectivityAndNormForm` with the repository's Cutting Planes interpolation,
disjunctive `R(CP)`, monotone connectivity depth, and blackboard proof-space atlases:

1. **Fixed-Divisor Robustness & Coefficient-Size Normal Form
   (`FixedDivisorAndNormFormPackage` / `fixed_divisor_and_norm_form_package`):**
   - Choice-free soundness of fixed-divisor Cutting Planes `CP_q` (`cpFixedDiv_sound`) and exact
     `k`-step power-of-`q` division (`cpFixedDiv_div_pow`);
   - Unconditional coefficient-size normal form (`cp_coeff_normal_form`): every `L`-line `CP`
     refutation compiles into `≤ 4 * (L + cnfSize cnf + n + 2) ^ 2` lines and binary bit-size
     `≤ 200 * (L + cnfSize cnf + n + 2) ^ 6`, establishing `CP ≡_p Bit-CP`;
   - Unconditional Buss–Clote fixed-divisor equivalence `CP_q ≡_p CP` (`∀ q ≥ 2`, including
     `CP_2 ≡_p CP`) and all-divisor collapse `∀ q₁ q₂ ≥ 2, CP_{q₁} ≡_p CP_{q₂}` simultaneously across
     line count, binary bit-size, and unary weight.
2. **Undirected `s-t` Connectivity: Polynomial `CP` / `CP_2` vs. `Θ(log² N)` Monotone Depth
   (`STConnCPVsMonotoneDepthPackage` / `stConn_cp_vs_monotone_depth_package`):**
   - Semantic path–cut characterization (`undirSTConnPathCutCNF_path_sat_of_conn`,
     `undirSTConnPathCutCNF_cut_sat_of_not_conn`, `undirSTConnPathCutCNF_unsat`);
   - Explicit `O((L + 1) * n^2)`-line, `O((L + 1)^2 * n^5)`-bit/unary `CP` refutations
     (`cp_undirected_stconn_poly_ub`) and compiled polynomial-size `CP_q` / `CP_2` refutations
     (`cpFixedDiv_undirected_stconn_poly_ub`, `cp2_undirected_stconn_poly_ub`);
   - Direct contrast with the tight `Θ(log² N)` monotone depth, `N^{Ω(log N)}` monotone formula
     leaf-size lower bound, and `mNC¹ ⊊ mNL ⊆ mNC²` separation in
     `PNP.MonotoneDepthConnectivityAtlas`.
3. **Threshold Logic `PTK`, `CPLE⁺`, & Disjunctive `R(CP)` Simulation Lattice
   (`ThresholdLogicAndExtensionsPackage` / `threshold_logic_and_extensions_package`):**
   - Constructive soundness & completeness of `PTK` (`ptk_sound`, `ptk_complete`);
   - Choice-free soundness & Tseitin gate semantics of `CPLE⁺` (`cplePlus_sound`,
     `cplePlus_gate_{not,and,or}_sound`) and `CP_q ≡_p CP ≤_p CPLE⁺`;
   - Unified simulation hierarchy `CP*_q ≡_p CP* ≤_p TC⁰-Frege_1 ≤_p PTK`,
     `CP*_q ≤_p TC⁰-Frege_d ≤_p Frege`, joined with `PNP.DisjunctiveCuttingPlanesAtlas`
     (`DAGRes ⊊_p CP =_p R_1(CP) ≤_p Tree-R(CP) ≡_p SP ≤_p R(CP)` and
     `Unary-R(CP) ≤_p TC⁰-Frege ≤_p Frege`).
4. **Master Cutting Planes Robustness, Interpolation, & Space Atlas
   (`CuttingPlanesRobustnessAndThresholdAtlasPackage` /
   `cutting_planes_robustness_and_threshold_atlas`):**
   - Unifies all three packages above with the Pudlák / Haken–Cook / Hrubeš–Pudlák exponential
     monotone-real-interpolation lower bounds (`PNP.CuttingPlanesRealInterpolationAtlas`) and
     constant-line-space `CP` vs. `PCR` / `Res` blackboard space separations
     (`PNP.AlgebraicVsSemiAlgebraicSpaceAtlas`).
-/

namespace PNP.CuttingPlanesRobustnessAndThresholdAtlas

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates pkFregeSystem)
open PNP.StabbingPlanes (natBitLen lineqBitSize)
open PNP.DisjunctiveCuttingPlanes
  (bitCuttingPlanesSystem unaryCPWeightSystem cpProofBitSize cpProofUnaryWeightSize
   cplineqUnaryWeight)
open PNP.TC0Frege (tc0PKFregeSystem frege_p_simulates_tc0_frege)
open PNP.STConnMonotoneKWGameCore (stEdgeIdx undirSTConnFn)
open PNP.CuttingPlanesFixedDivisorCore
open PNP.BussCloteCPDivisorEquiv
open PNP.BussCloteCPConnectivityAndNormForm
open PNP.CuttingPlanesRealInterpolationAtlas
  (CuttingPlanesRealInterpolationAtlasPackage
   cutting_planes_real_interpolation_and_random_sat_atlas)
open PNP.DisjunctiveCuttingPlanesAtlas
  (DisjunctiveCuttingPlanesAtlasPackage disjunctive_cutting_planes_atlas)
open PNP.MonotoneDepthConnectivityAtlas
  (STConnTightDepthPackage MonotoneHierarchyWithSTConnPackage
   stConn_tight_depth_package monotone_hierarchy_with_stConn_package)
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
  (blackboard_proof_space_grand_atlas expanderTseitin3CNF pcrSpaceMaxDegree)
open PNP.BlackboardProofSpaceCore
  (ResSpaceProof PCRSpaceProof CPSpaceProof resClauseSpace resTotalSpace pcrMonomialSpace
   cpLineSpace)
open PNP.DAGResolutionWidthSize (DAGResProof cnfWidth)
open PNP.ABSRWGenerator (explicitExpanderMat explicitExpanderMat_exactRowWeight)

/-! ## Section 1: Fixed-Divisor Robustness & Coefficient-Size Normal Form Package -/

/-- Bundled theorem package for Buss–Clote fixed-divisor Cutting Planes robustness (`CP_q ≡_p CP`
for every `q ≥ 2` across line count, binary bit-size, and unary weight), exact `k`-step
power-of-`q` division, and unconditional coefficient-size normal form (`CP ≡_p Bit-CP`). -/
structure FixedDivisorAndNormFormPackage : Prop where
  -- Choice-free semantic soundness of `CP_q` for every divisor `q`.
  cpFixedDiv_soundness : ∀ {q n : Nat} {cnf : CNF n}, CPFixedDivProof q cnf → cnf.Unsatisfiable
  -- Exact `k`-step `q^k`-division derived rule in `CP_q` (`q ≥ 2`).
  div_pow_derived :
    ∀ {q n : Nat} (_hq : 2 ≤ q) (cnf : CNF n) (prev : List (CPLineq n)) {idx : Nat},
      idx < prev.length →
      ∀ k : Nat, 1 ≤ k →
        (∀ v : Fin n, (prev.getD idx (.zero n)).coeffs v % ((q ^ k : Nat) : Int) = 0) →
        let ss := divPowSteps q n prev.length idx k
        let l := prev.getD idx (.zero n)
        cpFixedDivStepsValid q cnf prev ss = true ∧
        (cpFixedDivRun q prev ss).getD (prev.length + k - 1) (.zero n) = l.div (q ^ k) ∧
        cpFixedDivStepsBitSizeAux q prev ss ≤
          k * (Nat.log2 (q + 1) + 2 + 2 * lineqBitSize l) ∧
        cpFixedDivStepsUnarySizeAux q prev ss ≤
          k * (1 + q + 2 * cplineqUnaryWeight l)
  -- Unconditional coefficient-size normal form bounding line count and binary bit-size.
  coeff_normal_form :
    ∀ {n : Nat} {cnf : CNF n} (π : CPProof cnf),
      ∃ π' : CPProof cnf,
        π'.steps.length ≤ 4 * (π.steps.length + cnfSize cnf + n + 2) ^ 2 ∧
        cpProofBitSize π' ≤ 200 * (π.steps.length + cnfSize cnf + n + 2) ^ 6
  -- Unconditional polynomial equivalence `Bit-CP ≡_p CP`.
  cp_equiv_bitCP :
    PSimulates bitCuttingPlanesSystem cuttingPlanesSystem ∧
    PSimulates cuttingPlanesSystem bitCuttingPlanesSystem
  -- Unconditional `CP_q ≡_p CP` for every `q ≥ 2` in line count, binary bit-size, and unary weight.
  cp_equiv_fixedDiv_all_metrics :
    ∀ {q : Nat}, 2 ≤ q →
      (PSimulates (cpFixedDivLineSystem q) cuttingPlanesSystem ∧
       PSimulates cuttingPlanesSystem (cpFixedDivLineSystem q)) ∧
      (PSimulates (cpFixedDivBitSystem q) bitCuttingPlanesSystem ∧
       PSimulates bitCuttingPlanesSystem (cpFixedDivBitSystem q)) ∧
      (PSimulates (cpFixedDivUnarySystem q) unaryCPWeightSystem ∧
       PSimulates unaryCPWeightSystem (cpFixedDivUnarySystem q))
  -- Highlighted binary-division equivalence `CP_2 ≡_p CP` across all three cost metrics.
  cp2_equiv_cp_all_metrics :
    (PSimulates cp2LineSystem cuttingPlanesSystem ∧
     PSimulates cuttingPlanesSystem cp2LineSystem) ∧
    (PSimulates cp2BitSystem bitCuttingPlanesSystem ∧
     PSimulates bitCuttingPlanesSystem cp2BitSystem) ∧
    (PSimulates cp2UnarySystem unaryCPWeightSystem ∧
     PSimulates unaryCPWeightSystem cp2UnarySystem)
  -- All-divisor collapse `CP_{q₁} ≡_p CP_{q₂}` for all `q₁, q₂ ≥ 2` across all three metrics.
  all_divisor_collapse :
    ∀ {q₁ q₂ : Nat}, 2 ≤ q₁ → 2 ≤ q₂ →
      (PSimulates (cpFixedDivLineSystem q₁) (cpFixedDivLineSystem q₂) ∧
       PSimulates (cpFixedDivLineSystem q₂) (cpFixedDivLineSystem q₁)) ∧
      (PSimulates (cpFixedDivBitSystem q₁) (cpFixedDivBitSystem q₂) ∧
       PSimulates (cpFixedDivBitSystem q₂) (cpFixedDivBitSystem q₁)) ∧
      (PSimulates (cpFixedDivUnarySystem q₁) (cpFixedDivUnarySystem q₂) ∧
       PSimulates (cpFixedDivUnarySystem q₂) (cpFixedDivUnarySystem q₁))

/-- Constructive instantiation of `FixedDivisorAndNormFormPackage`. -/
theorem fixed_divisor_and_norm_form_package : FixedDivisorAndNormFormPackage where
  cpFixedDiv_soundness := fun π => cpFixedDiv_sound π
  div_pow_derived := fun {_ _} hq cnf prev {_} hidx k hk hdiv =>
    cpFixedDiv_div_pow hq cnf prev hidx k hk hdiv
  coeff_normal_form := fun π => cp_coeff_normal_form π
  cp_equiv_bitCP := cp_p_equiv_bitCP
  cp_equiv_fixedDiv_all_metrics := fun hq =>
    ⟨cp_p_equiv_cpFixedDiv_line hq, cp_p_equiv_cpFixedDiv_bit hq, cp_p_equiv_cpFixedDiv_unary hq⟩
  cp2_equiv_cp_all_metrics := ⟨cp2_p_equiv_cp_line, cp2_p_equiv_cp_bit, cp2_p_equiv_cp_unary⟩
  all_divisor_collapse := fun hq₁ hq₂ =>
    let hc := cpFixedDiv_all_divisor_collapse hq₁ hq₂
    ⟨cpFixedDivLine_all_divisor_collapse hq₁ hq₂, hc.1, hc.2⟩

/-! ## Section 2: Undirected `s-t` Connectivity (`CP` / `CP_2` Poly UB vs. Monotone Depth LB) -/

/-- Bundled theorem package contrasting Buss–Clote polynomial-size `CP`, `CP_q`, and `CP_2`
refutations of the undirected `s-t` connectivity path–cut family `undirSTConnPathCutCNF` against
the tight `Θ(log² N)` monotone depth, `N^{Ω(log N)}` monotone formula leaf-size lower bound, and
`mNC¹ ⊊ mNL ⊆ mNC²` separation for `undirSTConnFn`. -/
structure STConnCPVsMonotoneDepthPackage : Prop where
  -- Connected graphs satisfy the path half of `undirSTConnPathCutCNF n n hn`.
  path_sat_of_conn :
    ∀ {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n)),
      undirSTConnFn n hn z = true →
      ∃ a : Assignment (stVarCount n n),
        (∀ u v : Fin n, a (stEdgeVar n n u v) = z (stEdgeIdx n u v)) ∧
        CNF.eval (undirSTConnPathClauses n n hn) a = true
  -- Disconnected graphs satisfy the cut half of `undirSTConnPathCutCNF n L hn`.
  cut_sat_of_not_conn :
    ∀ {n L : Nat} (hn : 2 ≤ n) (z : Assignment (n * n)),
      undirSTConnFn n hn z = false →
      ∃ a : Assignment (stVarCount n L),
        (∀ u v : Fin n, a (stEdgeVar n L u v) = z (stEdgeIdx n u v)) ∧
        CNF.eval (undirSTConnCutClauses n L hn) a = true
  -- Unsatisfiability of `undirSTConnPathCutCNF n L hn`.
  pathCut_unsat : ∀ (n L : Nat) (hn : 2 ≤ n), CNF.Unsatisfiable (undirSTConnPathCutCNF n L hn)
  -- Explicit polynomial-size `CP` refutation in line count, binary bit-size, and unary weight.
  cp_stconn_poly_ub :
    ∀ (n L : Nat) (hn : 2 ≤ n),
      ∃ π : CPProof (undirSTConnPathCutCNF n L hn),
        π.steps.length ≤ 18 * (L + 1) * n ^ 2 ∧
        cpProofBitSize π ≤ 1000 * (L + 1) ^ 2 * n ^ 5 ∧
        cpProofUnaryWeightSize π ≤ 3000 * (L + 1) ^ 2 * n ^ 5
  -- Explicit polynomial-size fixed-divisor `CP_q` refutation for every `q ≥ 2`.
  cpFixedDiv_stconn_poly_ub :
    ∀ {q : Nat}, 2 ≤ q → ∀ (n : Nat) (hn : 2 ≤ n),
      ∃ πq : CPFixedDivProof q (undirSTConnPathCutCNF n n hn),
        πq.steps.length ≤ 16 * (1000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 2 ∧
        cpFixedDivBitSize πq ≤
          400 * natBitLen q * (1000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 4 ∧
        cpFixedDivUnarySize πq ≤
          400 * q * (3000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 6
  -- Highlighted binary-division `CP_2` polynomial-size refutation of undirected `s-t` connectivity.
  cp2_stconn_poly_ub :
    ∀ (n : Nat) (hn : 2 ≤ n),
      ∃ π2 : CPFixedDivProof 2 (undirSTConnPathCutCNF n n hn),
        π2.steps.length ≤ 16 * (1000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 2 ∧
        cpFixedDivBitSize π2 ≤
          400 * natBitLen 2 * (1000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 4 ∧
        cpFixedDivUnarySize π2 ≤
          800 * (3000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 6
  -- Monotone depth & `N^{Ω(log N)}` formula-size lower-bound contrast for `STCONN`.
  monotone_stconn_depth_lb : STConnTightDepthPackage
  -- Complete monotone hierarchy with explicit `STCONN` witness separating `mNC¹ ⊊ mNL ⊆ mNC²`.
  monotone_hierarchy_with_stconn : MonotoneHierarchyWithSTConnPackage

/-- Constructive instantiation of `STConnCPVsMonotoneDepthPackage`. -/
theorem stConn_cp_vs_monotone_depth_package : STConnCPVsMonotoneDepthPackage where
  path_sat_of_conn := fun hn z hconn => undirSTConnPathCutCNF_path_sat_of_conn hn z hconn
  cut_sat_of_not_conn := fun hn z hdisc => undirSTConnPathCutCNF_cut_sat_of_not_conn hn z hdisc
  pathCut_unsat := undirSTConnPathCutCNF_unsat
  cp_stconn_poly_ub := cp_undirected_stconn_poly_ub
  cpFixedDiv_stconn_poly_ub := fun hq n hn => cpFixedDiv_undirected_stconn_poly_ub hq n hn
  cp2_stconn_poly_ub := cp2_undirected_stconn_poly_ub
  monotone_stconn_depth_lb := stConn_tight_depth_package
  monotone_hierarchy_with_stconn := monotone_hierarchy_with_stConn_package

/-! ## Section 3: Propositional Threshold Logic `PTK`, `CPLE⁺`, & Disjunctive `R(CP)` Package -/

/-- Bundled theorem package for Buss–Clote Propositional Threshold Logic (`PTK`), Cutting Planes
with Limited Threshold Extension (`CPLE⁺`), and the Krajíček Disjunctive Cutting Planes (`R(CP)`)
simulation lattice up to `TC⁰-Frege` and unrestricted `Frege`. -/
structure ThresholdLogicAndExtensionsPackage : Prop where
  -- Constructive soundness and completeness of `PTK`.
  ptk_sound_and_complete :
    ∀ {n : Nat} (cnf : CNF n), Nonempty (PTKRefutation cnf) ↔ cnf.Unsatisfiable
  -- Choice-free soundness of `CPLE⁺`.
  cplePlus_soundness : ∀ {n : Nat} {cnf : CNF n}, CPLEPlusProof cnf → cnf.Unsatisfiable
  -- Exact Boolean NOT / AND / OR gate semantics for `CPLE⁺` threshold extensions.
  cplePlus_gate_semantics :
    (∀ {m : Nat} (u : Fin m) (a : Assignment m),
      extendAssign a ((extDefNot u).evalBit a) (Fin.last m) = !(a u)) ∧
    (∀ {m : Nat} (u v : Fin m) (a : Assignment m),
      extendAssign a ((extDefAnd u v).evalBit a) (Fin.last m) = (a u && a v)) ∧
    (∀ {m : Nat} (u v : Fin m) (a : Assignment m),
      extendAssign a ((extDefOr u v).evalBit a) (Fin.last m) = (a u || a v))
  -- Complete Buss–Clote simulation chain `CP*_q ≤_p TC⁰-Frege_d ≤_p PTK / Frege` & `CP_q ≤_p CPLE⁺`.
  simulation_chain :
    (∀ {q : Nat}, 2 ≤ q → PSimulates ptkSystem (cpFixedDivUnarySystem q)) ∧
    (∀ {q d : Nat}, 2 ≤ q → 1 ≤ d → PSimulates (tc0PKFregeSystem d) (cpFixedDivUnarySystem q)) ∧
    (∀ {q : Nat}, 2 ≤ q → PSimulates pkFregeSystem (cpFixedDivUnarySystem q)) ∧
    (∀ d : Nat, PSimulates ptkSystem (tc0PKFregeSystem d)) ∧
    (∀ d : Nat, PSimulates pkFregeSystem (tc0PKFregeSystem d)) ∧
    (∀ q : Nat, PSimulates cplePlusLineSystem (cpFixedDivLineSystem q))
  -- Unified Krajíček `R(CP)` lattice, `SP ≡_p Tree-R(CP)`, and `Unary-R(CP) ≤_p TC⁰-Frege ≤_p Frege`.
  disjunctive_cp_atlas : DisjunctiveCuttingPlanesAtlasPackage

/-- Constructive instantiation of `ThresholdLogicAndExtensionsPackage`. -/
theorem threshold_logic_and_extensions_package : ThresholdLogicAndExtensionsPackage where
  ptk_sound_and_complete := fun cnf => ⟨fun ⟨π⟩ => ptk_sound π, ptk_complete cnf⟩
  cplePlus_soundness := fun π => cplePlus_sound π
  cplePlus_gate_semantics :=
    ⟨fun u a => cplePlus_gate_not_sound u a,
     fun u v a => cplePlus_gate_and_sound u v a,
     fun u v a => cplePlus_gate_or_sound u v a⟩
  simulation_chain :=
    ⟨fun hq => ptk_p_simulates_cpFixedDivUnary hq,
     fun hq hd => tc0_frege_p_simulates_cpFixedDivUnary hq hd,
     fun hq => frege_p_simulates_cpFixedDivUnary hq,
     fun d => ptk_p_simulates_tc0_frege d,
     fun d => frege_p_simulates_tc0_frege d,
     fun q => cplePlus_p_simulates_cpFixedDiv q⟩
  disjunctive_cp_atlas := disjunctive_cutting_planes_atlas

/-! ## Section 4: Master Cutting Planes Robustness, Interpolation, & Space Atlas -/

/-- **Master Cutting Planes Robustness, Connectivity, Interpolation, & Space Atlas
(`CuttingPlanesRobustnessAndThresholdAtlasPackage`):**
Unites:
1. Buss–Clote fixed-divisor robustness (`∀ q ≥ 2, CP_q ≡_p CP ≡_p Bit-CP`) and unconditional
   coefficient-size normal form (`FixedDivisorAndNormFormPackage`);
2. Polynomial-size `CP` and `CP_2` refutations of undirected `s-t` connectivity vs. `Θ(log² N)`
   monotone depth and `N^{Ω(log N)}` formula size (`STConnCPVsMonotoneDepthPackage`);
3. `PTK` completeness, `CPLE⁺` threshold extensions, `TC⁰-Frege` / `Frege` upper simulations, and
   the Disjunctive Cutting Planes `R(CP)` atlas (`ThresholdLogicAndExtensionsPackage`);
4. Pudlák / Haken–Cook / Hrubeš–Pudlák exponential monotone-real-interpolation `CP` lower bounds
   (`CuttingPlanesRealInterpolationAtlasPackage`); and
5. Galesi–Pudlák–Thapen constant-line-space `CP` completeness and semi-algebraic vs. algebraic
   blackboard proof-space separations (`blackboard_proof_space_grand_atlas`). -/
structure CuttingPlanesRobustnessAndThresholdAtlasPackage : Prop where
  -- Fixed-divisor equivalence `CP_q ≡_p CP`, all-divisor collapse, and coefficient normal form.
  fixedDivisorAndNormForm : FixedDivisorAndNormFormPackage
  -- Undirected `s-t` connectivity `CP` / `CP_2` polynomial upper bounds vs. monotone depth LBs.
  stConnVsMonotoneDepth : STConnCPVsMonotoneDepthPackage
  -- `PTK`, `CPLE⁺`, `TC⁰-Frege` / `Frege`, and Disjunctive Cutting Planes `R(CP)` simulations.
  thresholdAndExtensions : ThresholdLogicAndExtensionsPackage
  -- Pudlák / Haken–Cook / Hrubeš–Pudlák real interpolation and exponential `CP` lower bounds.
  realInterpolationAndLBs : CuttingPlanesRealInterpolationAtlasPackage
  -- Constant `≤ 5` line-space `CP` completeness vs. `Ω(n)` `PCR` / `Res` blackboard space LBs.
  cp_const_space_completeness :
    ∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ π_cp : CPSpaceProof cnf, cpLineSpace π_cp ≤ 5
  cp_vs_pcr_php_space_sep :
    ∀ n : Nat,
      (∃ π_cp : CPSpaceProof (phpCNF n),
        cpLineSpace π_cp ≤ 4 ∧ π_cp.steps.length ≤ 12 * (n + 1) ^ 3 + 20) ∧
      (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F (phpCNF n)),
        n / 4 < pcrMonomialSpace π_pcr)
  cp_vs_pcr_res_tseitin_space_sep :
    ∀ (m : Nat) (hm : 1208 ≤ m),
      let A := explicitExpanderMat m
      let hwt := explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
        (∃ π_cp : CPSpaceProof (expanderTseitin3CNF A hwt b), cpLineSpace π_cp ≤ 5) ∧
        (∃ π_f2 : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
          π_f2.steps.length ≤ 7512 * m + 1 ∧ pcrSpaceMaxDegree π_f2 ≤ 3) ∧
        (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F (expanderTseitin3CNF A hwt b)),
          m / 4832 < 2 * pcrMonomialSpace π_pcr * (pcrMonomialSpace π_pcr + 1) + 4) ∧
        (∀ π_res : ResSpaceProof (expanderTseitin3CNF A hwt b),
          m / 4832 - 3 ≤ resClauseSpace π_res ∧
          (m / 4832 - 3) ^ 2 / 8 ≤ resTotalSpace π_res)

/-- **Master Cutting Planes Robustness, Connectivity, & Threshold Logic Atlas
(`cutting_planes_robustness_and_threshold_atlas`):**
Constructive instantiation of `CuttingPlanesRobustnessAndThresholdAtlasPackage`. -/
theorem cutting_planes_robustness_and_threshold_atlas :
    CuttingPlanesRobustnessAndThresholdAtlasPackage where
  fixedDivisorAndNormForm := fixed_divisor_and_norm_form_package
  stConnVsMonotoneDepth := stConn_cp_vs_monotone_depth_package
  thresholdAndExtensions := threshold_logic_and_extensions_package
  realInterpolationAndLBs := cutting_planes_real_interpolation_and_random_sat_atlas
  cp_const_space_completeness := blackboard_proof_space_grand_atlas.2.2.2.2.1
  cp_vs_pcr_php_space_sep := blackboard_proof_space_grand_atlas.2.2.2.2.2.2.2.2.1
  cp_vs_pcr_res_tseitin_space_sep := blackboard_proof_space_grand_atlas.2.2.2.2.2.2.2.2.2

/-- **Headline Cutting Planes Robustness & Connectivity Summary
(`cutting_planes_robustness_headline_summary`):**
Flat projection combining the four headline Buss–Clote theorems:
1. Unconditional fixed-divisor equivalence `∀ q ≥ 2, CP_q ≡_p CP ≡_p Bit-CP` in line count, binary
   bit-size, and unary weight, plus all-divisor collapse `∀ q₁ q₂ ≥ 2, CP_{q₁} ≡_p CP_{q₂}`;
2. Explicit polynomial-size `CP` and binary-division `CP_2` refutations of undirected `s-t`
   connectivity `undirSTConnPathCutCNF n n hn`, juxtaposed against the `Ω(log² N)` monotone depth
   and `N^{Ω(log N)}` monotone formula size lower bounds for `undirSTConnFn`;
3. Soundness & completeness of `PTK` and the simulation chain
   `CP*_q ≡_p CP* ≤_p TC⁰-Frege_1 ≤_p PTK`, `TC⁰-Frege_d ≤_p Frege`, and `CP_q ≤_p CPLE⁺`;
4. Unconditional exponential `CP` lower bounds on Broken Mosquito Screen and random `Θ(log n)`-CNFs
   alongside constant `≤ 5` line-space `CP` completeness. -/
theorem cutting_planes_robustness_headline_summary :
    (∀ {q : Nat}, 2 ≤ q →
      (PSimulates (cpFixedDivLineSystem q) cuttingPlanesSystem ∧
       PSimulates cuttingPlanesSystem (cpFixedDivLineSystem q)) ∧
      (PSimulates (cpFixedDivBitSystem q) bitCuttingPlanesSystem ∧
       PSimulates bitCuttingPlanesSystem (cpFixedDivBitSystem q)) ∧
      (PSimulates (cpFixedDivUnarySystem q) unaryCPWeightSystem ∧
       PSimulates unaryCPWeightSystem (cpFixedDivUnarySystem q))) ∧
    (∀ {q₁ q₂ : Nat}, 2 ≤ q₁ → 2 ≤ q₂ →
      PSimulates (cpFixedDivLineSystem q₁) (cpFixedDivLineSystem q₂) ∧
      PSimulates (cpFixedDivLineSystem q₂) (cpFixedDivLineSystem q₁)) ∧
    (∀ (n : Nat) (hn : 2 ≤ n),
      ∃ π2 : CPFixedDivProof 2 (undirSTConnPathCutCNF n n hn),
        π2.steps.length ≤ 16 * (1000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 2 ∧
        cpFixedDivBitSize π2 ≤
          400 * natBitLen 2 * (1000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 4) ∧
    (∀ {n : Nat} (cnf : CNF n), Nonempty (PTKRefutation cnf) ↔ cnf.Unsatisfiable) ∧
    (∀ {q : Nat}, 2 ≤ q →
      PSimulates ptkSystem (cpFixedDivUnarySystem q) ∧
      PSimulates pkFregeSystem (cpFixedDivUnarySystem q) ∧
      PSimulates cplePlusLineSystem (cpFixedDivLineSystem q)) ∧
    (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ π_cp : CPSpaceProof cnf, cpLineSpace π_cp ≤ 5) := by
  let A := cutting_planes_robustness_and_threshold_atlas
  exact ⟨A.fixedDivisorAndNormForm.cp_equiv_fixedDiv_all_metrics,
    fun hq₁ hq₂ => (A.fixedDivisorAndNormForm.all_divisor_collapse hq₁ hq₂).1,
    fun n hn =>
      let ⟨π2, hl, hb, _⟩ := A.stConnVsMonotoneDepth.cp2_stconn_poly_ub n hn
      ⟨π2, hl, hb⟩,
    A.thresholdAndExtensions.ptk_sound_and_complete,
    fun {q} hq =>
      ⟨A.thresholdAndExtensions.simulation_chain.1 hq,
       A.thresholdAndExtensions.simulation_chain.2.2.1 hq,
       A.thresholdAndExtensions.simulation_chain.2.2.2.2.2 q⟩,
    A.cp_const_space_completeness⟩

end PNP.CuttingPlanesRobustnessAndThresholdAtlas
