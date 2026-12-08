/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IPSProcedureAProbabilistic
import PNP.IPSWireEliminationSwitching
import PNP.IPSSuperlinearTC0WireLowerBound
import PNP.TC0WireVsGateFrontierAtlas
import PNP.CT19ThresholdBootstrappingTheorem
import PNP.TC0BootstrappingChenTell19Atlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.AffineRelativizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Unconditional Discharge of `IPSLayerCollapse 2 2` and Complexity Barrier Atlas

This module applies the unconditional theorem `ips_layer_collapse_2_2 : IPSLayerCollapse 2 2`
(`c = 2, e = 2`, giving base `θ = e + 1 = 3`) proved in `PNP.IPSProcedureAProbabilistic` to
discharge every `IPSLayerCollapse`-hypothesized theorem across the threshold-circuit wire
development and bridge the resulting unconditional bounds to the four complexity barriers.

1. **Unconditional Discharges Across All Four Downstream Modules (`Section 1`).**
   - `PNP.IPSWireEliminationSwitching`:
     * `ips_bottom_layer_collapse_restriction_unconditional`: one-step depth drop for `PARITY`
       circuits with `n ^ 3 ≤ m * (2 * (C.wires + n)) ^ 2`.
   - `PNP.IPSSuperlinearTC0WireLowerBound`:
     * `ips_parity_depth_d_superlinear_wire_lb_unconditional`: every depth-`(d + 1)`
       arbitrary-weight threshold circuit for `PARITY_n ⊕ b` (`n ≥ 2`) satisfies
       `n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)`.
     * `ips_parity_wire_lb_root_form_unconditional`: root-free form
       `n * n ^ (3 ^ d - 1) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)`.
   - `PNP.TC0WireVsGateFrontierAtlas`:
     * `s5_word_wire_lb_unconditional`: every depth-`(d + 1)` arbitrary-weight threshold circuit
       on `7 * n` inputs (`n ≥ 2`) computing `wordProblemS5Word` satisfies
       `n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)`.
     * `gates_vs_wires_depth2_dichotomy_unconditional`: unconditional `n + 1`-gate upper bound,
       layered `n ^ 2 ≤ 4 * size * wires` tradeoff, and general depth-2 `n ^ 3 ≤ (2 * (W + n)) ^ 2`
       superlinear wire lower bound.
     * `ips_depth_dependent_wire_lb_unconditional` and
       `ips_vs_allender_koucky_quantifier_chasm_unconditional`: unconditional `∀ d ≥ 1` wire bounds
       for `PARITY` and `S_5` juxtaposed against the divergence of `3 ^ d - 1` and the
       Allender–Koucký `∃ t ∀ d` separation trigger.
   - `PNP.CT19ThresholdBootstrappingTheorem` and `PNP.TC0BootstrappingChenTell19Atlas`:
     * `ct19_sharpness_vs_ips97_and_ak10_unconditional`,
       `ct19_sharpness_frontier_pillar_unconditional`, and
       `tc0_bootstrapping_chen_tell19_atlas_unconditional`: discharge the `IPSLayerCollapse`
       assumption inside Pillar 4 (`CT19SharpnessFrontierPillar`) and the five-pillar Chen–Tell
       bootstrapping atlas.
2. **Assumption-Free Complexity Barrier Bridges (`Section 2`).**
   - `ips_wire_lb_bridge_algebrization_and_natural_proofs`: pairs the unconditional IPS wire
     lower bounds with the Razborov–Rudich natural proofs barrier and the Aaronson–Wigderson
     algebrization barrier (`PNP.NaturalProofsBarrier`, `PNP.AlgebrizationBarrier`).
   - `ips_wire_lb_bridge_affine_relativization`: pairs the unconditional IPS wire lower bounds
     with the symmetric affine relativization barrier (`PNP.AffineRelativizationBarrier`).
   - `ips_wire_lb_bridge_pich_bounded_arith_unprovability`: pairs the unconditional IPS wire
     lower bounds and quantifier chasm with the `V⁰` / `VTC⁰` / `VNC¹` witnessing unprovability
     contrast (`PNP.PichVTC0AndVNC1Unprovability`).
3. **Single Isolated `Peano`-Consistency Capstone (`Section 3`).**
   - `ips_layer_collapse_grand_barrier_capstone` isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` bridge; Sections 1 and 2
     carry zero consistency assumptions.

## Scope

All discharged wire lower bounds (`PARITY` and `wordProblemS5Word`) hold unconditionally in the
arbitrary-integer-weight `Circuit` model of `PNP.ThresholdGateRestrictionCore`. They are not
translated into the polynomial-weight `TC0Circuit` model underlying `InTC0Wires` or `InTC0`, which
remains cleanly separate.

## References
- R. Impagliazzo, R. Paturi, and M. E. Saks (1993), *Size-depth tradeoffs for threshold circuits*,
  *STOC 1993*, pp. 196–204, `doi:10.1145/167088.167233`.
- R. Impagliazzo, R. Paturi, and M. E. Saks (1997), *Size-depth tradeoffs for threshold circuits*,
  *SIAM J. Comput.* 26(3):693–715, `doi:10.1137/S0097539792282965`.
- L. Chen and R. Tell (2019), *Bootstrapping results for threshold circuits "just beyond" known
  lower bounds*, *STOC 2019*, pp. 34–41, `doi:10.1145/3313276.3316333`.

All definitions and proofs in this module rely only on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

set_option autoImplicit false

namespace PNP.IPSLayerCollapseDischarge

open PNP.ThresholdGateRestrictionCore
open PNP.IPSWireEliminationSwitching
open PNP.IPSSuperlinearTC0WireLowerBound
open PNP.IPSProcedureAProbabilistic
open PNP.TC0WireVsGateFrontierAtlas
open PNP.CT19ThresholdBootstrappingTheorem
open PNP.TC0BootstrappingChenTell19Atlas
open PNP.AllenderKouckySelfReducibility (wordProblemS5Word)
open PNP.AlogtimeAndBFVP (bfvpWord)
open PNP.AllenderKouckyTC0Amplification (natCeilRoot InTC0Wires InNearLinearTC0Wires)
open PNP.TC0SizeHierarchyAndBarrierBridge
  (DepthDependentSuperlinearLB DepthIndependentSuperlinearLB ipsExpDecayProfile
    ipsLinearDecayProfile)
open PNP.AC0ParityLowerBound (parityWord)
open PNP.ThresholdAndNaturalProofsFrontier
  (InTC0 InAC0_3 parityTC0Circuit Depth2MAJLTFCircuit ip2)
open PNP.ConstructiveKarpLipton (Word wordsOfLen)
open PNP.ParisWilkieAC0FregeIndependence (NumTerm singleLen isParityPrefixForm)
open PNP.SecondOrderBoundedArith
  (VTC0Proof V0CalcProof VNC1Proof circuitEncLen BoolCircuitDAG InNC1 phpSigmaB0Form)
open PNP.MachineAlgebrizationCore (AlgOracle)
open PNP.MachineAlgebrizationBarrier (lDisjLang lDisjCompLang)
open PNP.AffineRelativizationCore
  (IsAffineOracle extractBoolOracle InSymP InSymNP InSymCoNP InSymPPoly)

/-! ## Section 1: Unconditional Discharge of All Live `IPSLayerCollapse` Theorems -/

section UnconditionalDischarge

/-- **Unconditional one-step IPS wire elimination
(`ips_bottom_layer_collapse_restriction_unconditional`).**
Discharges `IPSLayerCollapse 2 2` in `ips_bottom_layer_collapse_restriction`: every depth-`d`
(`d ≥ 2`) arbitrary-weight threshold circuit for `PARITY_n ⊕ b` with `W` wires yields a circuit
for `PARITY_m ⊕ b'` of depth at most `d - 1` and at most `W` wires with `m ≤ n` and
`n ^ 3 ≤ m * (2 * (W + n)) ^ 2`. -/
theorem ips_bottom_layer_collapse_restriction_unconditional {n : Nat}
    (C : Circuit n) (b : Bool) (hC : ∀ x, C.eval x = xor (parity x) b) (hd : 2 ≤ C.depth) :
    ∃ (m : Nat) (C' : Circuit m) (b' : Bool), m ≤ n ∧
      n ^ 3 ≤ m * (2 * (C.wires + n)) ^ 2 ∧
      C'.depth + 1 ≤ C.depth ∧ C'.wires ≤ C.wires ∧ ∀ y, C'.eval y = xor (parity y) b' :=
  ips_bottom_layer_collapse_restriction ips_layer_collapse_2_2 C b hC hd

/-- **Unconditional IPS superlinear wire lower bound for `PARITY`
(`ips_parity_depth_d_superlinear_wire_lb_unconditional`).**
Discharges `IPSLayerCollapse 2 2` in `ips_parity_depth_d_superlinear_wire_lb`: every
depth-`(d + 1)` arbitrary-weight threshold circuit for `PARITY_n ⊕ b` (`n ≥ 2`) with `W` wires
satisfies `n ^ (3 ^ d) ≤ (2 * (W + n)) ^ (3 ^ d - 1)`. -/
theorem ips_parity_depth_d_superlinear_wire_lb_unconditional (d n : Nat)
    (C : Circuit n) (b : Bool) (hn : 2 ≤ n) (hd : C.depth ≤ d + 1)
    (hC : ∀ x, C.eval x = xor (parity x) b) :
    n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1) :=
  ips_parity_depth_d_superlinear_wire_lb ips_layer_collapse_2_2 (by decide) d n C b hn hd hC

/-- **Unconditional IPS wire lower bound for `PARITY` in root-free form
(`ips_parity_wire_lb_root_form_unconditional`).**
Discharges `IPSLayerCollapse 2 2` in `ips_parity_wire_lb_root_form`: every depth-`(d + 1)`
arbitrary-weight threshold circuit for `PARITY_n ⊕ b` (`n ≥ 2`) satisfies
`n * n ^ (3 ^ d - 1) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)`. -/
theorem ips_parity_wire_lb_root_form_unconditional (d n : Nat)
    (C : Circuit n) (b : Bool) (hn : 2 ≤ n) (hd : C.depth ≤ d + 1)
    (hC : ∀ x, C.eval x = xor (parity x) b) :
    n * n ^ (3 ^ d - 1) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1) :=
  ips_parity_wire_lb_root_form ips_layer_collapse_2_2 (by decide) d n C b hn hd hC

/-- **Unconditional IPS wire lower bound for the `S_5` word problem
(`s5_word_wire_lb_unconditional`).**
Discharges `IPSLayerCollapse 2 2` in `s5_word_wire_lb_of_layer_collapse`: every depth-`(d + 1)`
arbitrary-weight threshold circuit on `7 * n` inputs (`n ≥ 2`) computing `wordProblemS5Word`
satisfies `n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)`. -/
theorem s5_word_wire_lb_unconditional (d n : Nat) (hn : 2 ≤ n)
    (C : Circuit (7 * n)) (hC : ComputesS5Word C) (hd : C.depth ≤ d + 1) :
    n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1) :=
  s5_word_wire_lb_of_layer_collapse ips_layer_collapse_2_2 (by decide) d hn C hC hd

/-- **Unconditional gates-versus-wires dichotomy at depth two
(`gates_vs_wires_depth2_dichotomy_unconditional`).**
Discharges the third conjunct of `gates_vs_wires_depth2_dichotomy` with `c = 2, e = 2`:
`PARITY_n` admits a depth-2 circuit with `n + 1` gates and `n * n + n` wires, every layered
depth-2 circuit obeys `n ^ 2 ≤ 4 * size * wires`, and every general depth-2 arbitrary-weight
threshold circuit for `PARITY_n ⊕ b` (`n ≥ 2`) obeys `n ^ 3 ≤ (2 * (C.wires + n)) ^ 2`. -/
theorem gates_vs_wires_depth2_dichotomy_unconditional (n : Nat) :
    (∃ C : Circuit n, C.depth ≤ 2 ∧ C.size = n + 1 ∧ C.wires = n * n + n ∧
      ∀ x, C.eval x = parity x) ∧
    (∀ (C : Circuit n) (b : Bool), C.depth ≤ 2 → (∀ x, C.eval x = xor (parity x) b) →
      ∀ hout : C.out < C.gates.length, directInputs (C.gates[C.out]'hout) = ∅ →
        n ^ 2 ≤ 4 * C.size * C.wires ∧ n ≤ 4 * C.size * C.size) ∧
    (2 ≤ n → ∀ (C : Circuit n) (b : Bool), C.depth ≤ 2 →
      (∀ x, C.eval x = xor (parity x) b) → n ^ 3 ≤ (2 * (C.wires + n)) ^ 2) :=
  ⟨(gates_vs_wires_depth2_dichotomy n).1,
   (gates_vs_wires_depth2_dichotomy n).2.1,
   (gates_vs_wires_depth2_dichotomy n).2.2 2 2 ips_layer_collapse_2_2 (by decide)⟩

/-- **Unconditional depth-dependent IPS wire lower bounds
(`ips_depth_dependent_wire_lb_unconditional`).**
Discharges `ips_depth_dependent_wire_lb_of_layer_collapse` at `c = 2, e = 2` (`θ = 3`) for every
depth `d ≥ 1`. -/
theorem ips_depth_dependent_wire_lb_unconditional (d : Nat) (hd : 1 ≤ d) :
    1 ≤ 3 ^ d - 1 ∧
    (∀ (n : Nat) (C : Circuit n) (b : Bool), 2 ≤ n → C.depth ≤ d + 1 →
      (∀ x, C.eval x = xor (parity x) b) →
        n * n ^ (3 ^ d - 1) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)) ∧
    (∀ (n : Nat) (C : Circuit (7 * n)), 2 ≤ n → C.depth ≤ d + 1 → ComputesS5Word C →
        n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)) :=
  ips_depth_dependent_wire_lb_of_layer_collapse ips_layer_collapse_2_2 (by decide) (by decide) d hd

/-- **Unconditional IPS versus Allender–Koucký quantifier chasm
(`ips_vs_allender_koucky_quantifier_chasm_unconditional`).**
Discharges the `IPSLayerCollapse` hypothesis in `ips_vs_allender_koucky_quantifier_chasm`, placing
the unconditional `∀ d ≥ 1`, `n * n ^ (3 ^ d - 1) ≤ (2 * (W + n)) ^ (3 ^ d - 1)` bound side by
side with the unboundedness of `3 ^ d - 1`, the Allender–Koucký `∃ t ∀ d` separation trigger for
`InTC0Wires ⊊ InNC1`, and the `ipsExpDecayProfile` quantifier gap. -/
theorem ips_vs_allender_koucky_quantifier_chasm_unconditional :
    (∀ d : Nat, 1 ≤ d →
      1 ≤ 3 ^ d - 1 ∧
      ∀ (n : Nat) (C : Circuit n) (b : Bool), 2 ≤ n → C.depth ≤ d + 1 →
        (∀ x, C.eval x = xor (parity x) b) →
          n * n ^ (3 ^ d - 1) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)) ∧
    (∀ t : Nat, ∃ d : Nat, t < 3 ^ d - 1) ∧
    ((∃ t : Nat, 1 ≤ t ∧
        (¬ InNearLinearTC0Wires t wordProblemS5Word ∨ ¬ InNearLinearTC0Wires t bfvpWord)) →
      ¬ InTC0Wires wordProblemS5Word ∧ ¬ InTC0Wires bfvpWord ∧
        (∃ L : PNP.OracleCircuit.Word → Bool, InNC1 L ∧ ¬ InTC0Wires L)) ∧
    (DepthDependentSuperlinearLB ipsExpDecayProfile ∧
      ¬ DepthIndependentSuperlinearLB ipsExpDecayProfile) :=
  ⟨fun d hd => ips_vs_allender_koucky_quantifier_chasm.1 2 2 ips_layer_collapse_2_2
      (by decide) (by decide) d hd,
   ips_vs_allender_koucky_quantifier_chasm.2.1 2 (by decide),
   ips_vs_allender_koucky_quantifier_chasm.2.2.1,
   ips_vs_allender_koucky_quantifier_chasm.2.2.2⟩

/-- **Unconditional Chen–Tell sharpness versus IPS97 and AK10 contrast
(`ct19_sharpness_vs_ips97_and_ak10_unconditional`).**
Discharges `IPSLayerCollapse 2 2` in `ct19_sharpness_vs_ips97_and_ak10`, retaining all five
contrast components unconditionally. -/
theorem ct19_sharpness_vs_ips97_and_ak10_unconditional :
    (∀ d n : Nat, ∀ (C : Circuit n) (b : Bool),
      2 ≤ n → C.depth ≤ d + 1 → (∀ x, C.eval x = xor (parity x) b) →
      n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)) ∧
    (∀ t : Nat, ∃ d : Nat, t < 3 ^ d - 1) ∧
    (∀ b L : Nat, 2 ≤ b → 1 ≤ L → ∃ d₀ : Nat, ∀ d ≥ d₀, L * d + 1 < b ^ d) ∧
    ((∀ d n : Nat,
        ipsLinearDecayProfile d n ≤ (n + 2) ^ 2 ∧
        ipsExpDecayProfile d n ≤ (n + 2) ^ 2) ∧
      DepthDependentSuperlinearLB ipsLinearDecayProfile ∧
      DepthDependentSuperlinearLB ipsExpDecayProfile ∧
      (∀ (c d t k : Nat), 1 ≤ c → 1 ≤ d → 1 ≤ t → c * t ≤ k → ∀ n : Nat,
        ipsLinearDecayProfile (k * d) n ≤ (n + 2) * natCeilRoot t (n + 2) ∧
        ipsExpDecayProfile (k * d) n ≤ (n + 2) * natCeilRoot t (n + 2))) ∧
    ((SuperReciprocalTC0LB wordProblemS5Word →
        ¬ InTC0 wordProblemS5Word ∧ ¬ InTC0 bfvpWord ∧
          (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0 L)) ∧
      (SuperReciprocalTC0WiresLB wordProblemS5Word →
        ¬ InTC0Wires wordProblemS5Word ∧ ¬ InTC0Wires bfvpWord ∧
          (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0Wires L))) :=
  ⟨ct19_sharpness_vs_ips97_and_ak10.1 ips_layer_collapse_2_2 (by decide),
   ct19_sharpness_vs_ips97_and_ak10.2.1 (by decide),
   ct19_sharpness_vs_ips97_and_ak10.2.2.1,
   ct19_sharpness_vs_ips97_and_ak10.2.2.2.1,
   ct19_sharpness_vs_ips97_and_ak10.2.2.2.2⟩

/-- **Unconditional Pillar 4 of the Chen–Tell bootstrapping atlas
(`CT19SharpnessFrontierPillarUnconditional`).**
Replaces the `IPSLayerCollapse`-parameterized first conjunct of `CT19SharpnessFrontierPillar` with
the unconditional `θ = 3` (`c = 2, e = 2`) IPS97 wire lower bound. -/
def CT19SharpnessFrontierPillarUnconditional : Prop :=
  (∀ d n : Nat, ∀ (C : Circuit n) (b : Bool),
    2 ≤ n → C.depth ≤ d + 1 → (∀ x, C.eval x = xor (parity x) b) →
    n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)) ∧
  (∀ t : Nat, ∃ d : Nat, t < 3 ^ d - 1) ∧
  (∀ b L : Nat, 2 ≤ b → 1 ≤ L → ∃ d₀ : Nat, ∀ d ≥ d₀, L * d + 1 < b ^ d) ∧
  ((∀ d n : Nat,
      ipsLinearDecayProfile d n ≤ (n + 2) ^ 2 ∧
      ipsExpDecayProfile d n ≤ (n + 2) ^ 2) ∧
    DepthDependentSuperlinearLB ipsLinearDecayProfile ∧
    DepthDependentSuperlinearLB ipsExpDecayProfile ∧
    (∀ (c d t k : Nat), 1 ≤ c → 1 ≤ d → 1 ≤ t → c * t ≤ k → ∀ n : Nat,
      ipsLinearDecayProfile (k * d) n ≤ (n + 2) * natCeilRoot t (n + 2) ∧
      ipsExpDecayProfile (k * d) n ≤ (n + 2) * natCeilRoot t (n + 2))) ∧
  (InTC0 parityWord ∧ ¬ InAC0_3 parityWord ∧
    (∀ n, (parityTC0Circuit n).WellFormed ∧ (parityTC0Circuit n).depth = 2 ∧
      (parityTC0Circuit n).gates.length ≤ 2 * n + 3 ∧ (parityTC0Circuit n).maxAbsWeight ≤ 1 ∧
      ∀ x ∈ wordsOfLen n, (parityTC0Circuit n).eval x = parityWord x)) ∧
  (∀ (n W : Nat) (C : Depth2MAJLTFCircuit (2 * n)),
    (∀ g ∈ C.gates, g.weightSum ≤ W) →
    (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = ip2 x y) →
    2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1))

/-- Proof of `CT19SharpnessFrontierPillarUnconditional` discharging `ct19_sharpness_frontier_pillar`. -/
theorem ct19_sharpness_frontier_pillar_unconditional : CT19SharpnessFrontierPillarUnconditional :=
  ⟨ct19_sharpness_frontier_pillar.1 ips_layer_collapse_2_2 (by decide),
   ct19_sharpness_frontier_pillar.2.1 (by decide),
   ct19_sharpness_frontier_pillar.2.2.1,
   ct19_sharpness_frontier_pillar.2.2.2.1,
   ct19_sharpness_frontier_pillar.2.2.2.2.1,
   ct19_sharpness_frontier_pillar.2.2.2.2.2⟩

/-- **Unconditional five-pillar Chen–Tell (2019) threshold-circuit bootstrapping atlas
(`tc0_bootstrapping_chen_tell19_atlas_unconditional`).**
Combines Pillars 1, 2, 3, and 5 of `tc0_bootstrapping_chen_tell19_atlas` with the unconditionally
discharged Pillar 4 (`CT19SharpnessFrontierPillarUnconditional`). -/
theorem tc0_bootstrapping_chen_tell19_atlas_unconditional :
    CT19DepthTrackedBootstrappingPillar ∧
    CT19ContrapositiveSeparationPillar ∧
    CT19NWPRGAndNEXPBridgePillar ∧
    CT19SharpnessFrontierPillarUnconditional ∧
    CT19Depth3AndBarrierSynthesisPillar :=
  ⟨tc0_bootstrapping_chen_tell19_atlas.1,
   tc0_bootstrapping_chen_tell19_atlas.2.1,
   tc0_bootstrapping_chen_tell19_atlas.2.2.1,
   ct19_sharpness_frontier_pillar_unconditional,
   tc0_bootstrapping_chen_tell19_atlas.2.2.2.2⟩

/-- **Master unconditional discharge summary (`ips_layer_collapse_full_discharge_summary`).**
Packages `IPSLayerCollapse 2 2` together with all discharged downstream consequences across
`IPSWireEliminationSwitching`, `IPSSuperlinearTC0WireLowerBound`, `TC0WireVsGateFrontierAtlas`,
`CT19ThresholdBootstrappingTheorem`, and `TC0BootstrappingChenTell19Atlas`. -/
theorem ips_layer_collapse_full_discharge_summary :
    IPSLayerCollapse 2 2 ∧
    (∀ (d n : Nat) (C : Circuit n) (b : Bool), 2 ≤ n → C.depth ≤ d + 1 →
      (∀ x, C.eval x = xor (parity x) b) →
      n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)) ∧
    (∀ (d n : Nat) (C : Circuit (7 * n)), 2 ≤ n → C.depth ≤ d + 1 → ComputesS5Word C →
      n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)) ∧
    (∀ n : Nat, 2 ≤ n → ∀ (C : Circuit n) (b : Bool), C.depth ≤ 2 →
      (∀ x, C.eval x = xor (parity x) b) → n ^ 3 ≤ (2 * (C.wires + n)) ^ 2) ∧
    CT19SharpnessFrontierPillarUnconditional :=
  ⟨ips_layer_collapse_2_2,
   ips_parity_depth_d_superlinear_wire_lb_unconditional,
   fun d n C hn hd hC => s5_word_wire_lb_unconditional d n hn C hC hd,
   fun n => (gates_vs_wires_depth2_dichotomy_unconditional n).2.2,
   ct19_sharpness_frontier_pillar_unconditional⟩

end UnconditionalDischarge

/-! ## Section 2: Assumption-Free Complexity Barrier Bridges -/

section BarrierBridges

/-- **Bridge 1: Unconditional IPS97 Wire Lower Bounds & Razborov–Rudich / Aaronson–Wigderson
Barriers (`ips_wire_lb_bridge_algebrization_and_natural_proofs`).**
Unites the unconditional `n ^ (3 ^ d) ≤ (2 * (W + n)) ^ (3 ^ d - 1)` wire lower bounds for
`PARITY` and `wordProblemS5Word` with the assumption-free Razborov–Rudich natural proofs barrier
and Aaronson–Wigderson algebrization barrier. -/
theorem ips_wire_lb_bridge_algebrization_and_natural_proofs :
    (∀ (d n : Nat) (C : Circuit n) (b : Bool), 2 ≤ n → C.depth ≤ d + 1 →
      (∀ x, C.eval x = xor (parity x) b) →
      n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)) ∧
    (∀ (d n : Nat) (C : Circuit (7 * n)), 2 ≤ n → C.depth ≤ d + 1 → ComputesS5Word C →
      n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S)
      (IsEasy : PNP.NaturalProofsBarrier.TruthTableProperty → Prop),
      (∀ D, IsEasy D → ¬ ∃ n₀ : Nat, ∀ n ≥ n₀,
        PNP.NaturalProofsBarrier.DistinguishesPRFWithInvAdvantage F D invDenom n) →
      ∀ P, ¬ (IsEasy P ∧ PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    ((PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L)) := by
  have h3b := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  exact ⟨ips_parity_depth_d_superlinear_wire_lb_unconditional,
    fun d n C hn hd hC => s5_word_wire_lb_unconditional d n hn C hC hd,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    fun F IsEasy hSec P => PNP.NaturalProofsBarrier.razborov_rudich_barrier F IsEasy hSec P,
    ⟨h3b.2.2.2.2.2, h3b.2.2.2.2.1⟩⟩

/-- **Bridge 2: Unconditional IPS97 Wire Lower Bounds & Symmetric Affine Relativization Barrier
(`ips_wire_lb_bridge_affine_relativization`).**
Pairs the unconditional IPS97 `PARITY` wire lower bound and depth-2 gates-vs-wires dichotomy with
the assumption-free symmetric affine relativization barrier (collapse `NP^A = P^A`, dual
separation `NP^A \ P/poly^A` and `coNP^A \ NP^A`, and non-affine white-box evasion). -/
theorem ips_wire_lb_bridge_affine_relativization :
    (∀ (d n : Nat) (C : Circuit n) (b : Bool), 2 ≤ n → C.depth ≤ d + 1 →
      (∀ x, C.eval x = xor (parity x) b) →
      n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)) ∧
    (∀ n : Nat, 2 ≤ n → ∀ (C : Circuit n) (b : Bool), C.depth ≤ 2 →
      (∀ x, C.eval x = xor (parity x) b) → n ^ 3 ≤ (2 * (C.wires + n)) ^ 2) ∧
    (∃ A : AlgOracle,
      IsAffineOracle A ∧
      (∀ L : List Bool → Bool, InSymNP A L ↔ InSymP A L) ∧
      (∀ L : List Bool → Bool, InSymCoNP A L ↔ InSymP A L) ∧
      (∀ L : List Bool → Bool, InSymNP A L → InSymPPoly A L)) ∧
    (∃ A : AlgOracle,
      IsAffineOracle A ∧
      InSymNP A (lDisjLang (extractBoolOracle A)) ∧
      ¬ InSymPPoly A (lDisjLang (extractBoolOracle A)) ∧
      ¬ InSymP A (lDisjLang (extractBoolOracle A)) ∧
      InSymCoNP A (lDisjCompLang (extractBoolOracle A)) ∧
      ¬ InSymNP A (lDisjCompLang (extractBoolOracle A))) := by
  have haff := PNP.AffineRelativizationBarrier.affine_relativization_six_barriers_synthesis
  exact ⟨ips_parity_depth_d_superlinear_wire_lb_unconditional,
    fun n => (gates_vs_wires_depth2_dichotomy_unconditional n).2.2,
    haff.2.2.2.1,
    haff.2.2.2.2.1⟩

/-- **Bridge 3: Unconditional IPS97 Wire Lower Bounds & Bounded-Arithmetic Witnessing Unprovability
(`ips_wire_lb_bridge_pich_bounded_arith_unprovability`).**
Unites the unconditional IPS97 depth-dependent wire lower bounds and quantifier chasm with the
assumption-free `V⁰` / `VTC⁰` / `VNC¹` witnessing unprovability contrast from
`PNP.PichVTC0AndVNC1Unprovability`. -/
theorem ips_wire_lb_bridge_pich_bounded_arith_unprovability :
    (∀ d : Nat, 1 ≤ d →
      1 ≤ 3 ^ d - 1 ∧
      ∀ (n : Nat) (C : Circuit n) (b : Bool), 2 ≤ n → C.depth ≤ d + 1 →
        (∀ x, C.eval x = xor (parity x) b) →
          n * n ^ (3 ^ d - 1) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)) ∧
    (Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    (∀ (lenTerm : NumTerm) fBit,
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
      IsEmpty (V0CalcProof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) ∧
    (∀ (lenTerm : NumTerm) fBit,
      VNC1Proof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)] →
      ∀ (L : Word → Bool) (P_A P_k : Nat), 1 ≤ P_A →
        ∀ (B : Nat → BoolCircuitDAG),
          (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
          (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
          (∀ n, ∀ x ∈ wordsOfLen n, (B n).eval x = L x) →
          (∀ n, n + (B n).gates.length ≤
            lenTerm.evalLen (fun _ => 0)
              (singleLen (n + (B n).gates.length + 2 +
                circuitEncLen n (B n).gates.length))) →
          InNC1 L) := by
  have hp := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  exact ⟨ips_vs_allender_koucky_quantifier_chasm_unconditional.1,
    ⟨hp.1.2.2.2.2.1, hp.1.2.2.2.2.2⟩,
    hp.2.1,
    hp.2.2.2⟩

end BarrierBridges

/-! ## Section 3: Isolated `Peano`-Consistency `GrandBarrierSynthesis` Capstone -/

section PeanoCapstone

/-- **Capstone (`ips_layer_collapse_grand_barrier_capstone`):**
Unites the unconditional `IPSLayerCollapse 2 2` discharge (`PARITY` and `S_5` arbitrary-weight
wire lower bounds, depth-2 gates-vs-wires dichotomy, and Pillar 4 of the Chen–Tell bootstrapping
atlas) with the four formal complexity barriers and evasion witnesses of
`PNP.GrandBarrierSynthesis`. Note: `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
is isolated strictly to this single capstone theorem; Sections 1 and 2 carry zero consistency
assumptions. -/
theorem ips_layer_collapse_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (IPSLayerCollapse 2 2 ∧
      (∀ (d n : Nat) (C : Circuit n) (b : Bool), 2 ≤ n → C.depth ≤ d + 1 →
        (∀ x, C.eval x = xor (parity x) b) →
        n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)) ∧
      (∀ (d n : Nat) (C : Circuit (7 * n)), 2 ≤ n → C.depth ≤ d + 1 → ComputesS5Word C →
        n ^ (3 ^ d) ≤ (2 * (C.wires + n)) ^ (3 ^ d - 1)) ∧
      CT19SharpnessFrontierPillarUnconditional) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨ips_layer_collapse_2_2,
      ips_parity_depth_d_superlinear_wire_lb_unconditional,
      fun d n C hn hd hC => s5_word_wire_lb_unconditional d n hn C hC hd,
      ct19_sharpness_frontier_pillar_unconditional⟩,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨⟨hfb.1.1.1, hfb.1.1.2.1, hfb.1.1.2.2.1, hfb.1.1.2.2.2.1, hfb.1.1.2.2.2.2.1⟩,
      hfb.2.1.1, hfb.2.2.1.1, hfb.2.2.2.1⟩⟩

end PeanoCapstone

end PNP.IPSLayerCollapseDischarge
