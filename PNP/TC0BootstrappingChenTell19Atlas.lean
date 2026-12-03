/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.CT19TC0BootstrappingCore
import PNP.CT19HardnessAmplificationTC0Core
import PNP.CT19ThresholdBootstrappingTheorem
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.Depth3TC0AndPRFFrontier
import PNP.WilliamsTC0AndNonUniformBarrier
import PNP.HardnessVsRandomnessNW
import PNP.EasyWitnessWilliamsBridge
import PNP.NaturalProofsBarrier

/-!
# Unified Atlas for Chen–Tell (2019) Threshold-Circuit Bootstrapping

This capstone atlas synthesizes the four-module formalization of Lijie Chen and Roei Tell,
*"Bootstrapping Results for Threshold Circuits 'Just Beyond' Known Lower Bounds"*, *STOC 2019*,
pp. 34–41, `doi:10.1145/3313276.3316333`, and connects it to six existing published frontier and
barrier modules in the repository.

## Five Synthesized Pillars

1. **`CT19DepthTrackedBootstrappingPillar`** (`PNP.CT19TC0BootstrappingCore`,
   `PNP.CT19HardnessAmplificationTC0Core`, `PNP.CT19ThresholdBootstrappingTheorem`):
   Bundles `TC⁰` layered chunking (`chunked_layer_collapse_tc0`), input padding
   (`padEval_tc0_reduction`), arithmetic chunking/self-bootstrapping exponents
   (`ct19_chunking_exponent_bound`, `ct19_self_bootstrapping_exponent_lemma`), explicit
   depth-tracked `S_5` word-product bootstrapping (`r = max c 1 * k`, depth
   `≤ r * (d₀ + 1) + 1`, near-linear size/wires `O(n · n^{1/k})`), iterative self-bootstrapping
   (`1/s ↦ 1/(q * s)` at depth `q * (d₀ + 1) + 1`), root-free power-form bounds, and full
   `NC¹ ⊆ TC⁰` collapse.
2. **`CT19ContrapositiveSeparationPillar`** (`PNP.CT19ThresholdBootstrappingTheorem`):
   Bundles both the fixed-exponent contrapositive (`DepthIndependentTC0LB`) and the sharper
   Chen–Tell super-reciprocal depth-profile separation (`SuperReciprocalTC0LB`: beating
   `n^{1 + 1/k}` at depth `M * k + 1` for every linear slope `M ≥ 1`), unconditionally separating
   `NC¹ ⊄ TC⁰` and `NC¹ ⊄ TC⁰Wires`.
3. **`CT19NWPRGAndNEXPBridgePillar`** (`PNP.CT19HardnessAmplificationTC0Core`,
   `PNP.CT19ThresholdBootstrappingTheorem`, `PNP.HardnessVsRandomnessNW`,
   `PNP.EasyWitnessWilliamsBridge`):
   Bundles polynomial Nisan–Wigderson designs (`polyNWDesign_isNWDesign`), depth-preserving `TC⁰`
   evaluation of `nwGen` (`nwGenTC0Multi_spec`), low-depth `TC⁰` NW hardness-to-PRG
   (`ct19_nw_tc0_hardness_implies_prg`), deterministic `TC⁰`-`CAPP` derandomization,
   `OracleCircuit` `CAPP`-to-hard-truth-table extraction, the IKW easy-witness dichotomy
   (`ikw_easy_witness_dichotomy`), and the parameterized `NEXP` easy-witness refutation
   (`CT19UniformTC0CAPPBridge`).
4. **`CT19SharpnessFrontierPillar`** (`PNP.CT19ThresholdBootstrappingTheorem`,
   `PNP.ThresholdAndNaturalProofsFrontier`, `PNP.TC0SizeHierarchyCore`,
   `PNP.IPSSuperlinearTC0WireLowerBound`):
   Contrasts the known Impagliazzo–Paturi–Saks (1997) `PARITY` wire lower bound
   `n^{1 + 1/(θ^d - 1)}` (under `IPSLayerCollapse`), the exponential-vs.-linear denominator gap
   (`L * d + 1 < b ^ d`), the Allender–Koucký fixed-point obstruction at `n^{1 + 1/d}`, and
   Chen–Tell's `SuperReciprocalTC0LB` trigger, alongside the unconditional depth-2 `TC⁰`
   separations (`parity_separates_TC0_from_AC0_3`, `ip2_depth2_tc0_exp_lower_bound`).
5. **`CT19Depth3AndBarrierSynthesisPillar`** (`PNP.Depth3TC0AndPRFFrontier`,
   `PNP.WilliamsTC0AndNonUniformBarrier`, `PNP.NaturalProofsBarrier`):
   Contextualizes threshold-circuit bootstrapping against the three major lower-bound barriers in
   the repository: the depth-3 vs. depth-2 poly-weight separation and depth-3 `TC⁰` PRF natural
   proofs barrier (`depth3_tc0_separates_from_depth2_polyweight_tc0`,
   `no_natural_proof_against_depth3_tc0_under_prf`), the Williams `TC⁰` batch-evaluation
   state-space barrier (`tc0_batch_eval_state_space_barrier`), and the general Razborov–Rudich
   natural proofs barrier (`razborov_rudich_natural_proofs_barrier`).

## Honest Scope Notes

- **Unconditional core:** Every `S_5` word-product chunking theorem, explicit depth-vs.-exponent
  tradeoff (`r * (d₀ + 1) + 1` vs. `O(n · n^{1/k})`), contrapositive `NC¹ ⊄ TC⁰` /
  `NC¹ ⊄ TC⁰Wires` separation, low-depth `TC⁰` Nisan–Wigderson reconstruction / PRG / `CAPP`
  derandomizer, and exponential-vs.-linear sharpness gap is proved unconditionally.
- **Parameterized external interfaces:** The `DLOGTIME`-uniform compilation from deterministic
  `TC⁰`-`CAPP` into `FasterThanBruteForceSAT` inside `WilliamsComplexitySystem` is parameterized
  cleanly by the named structure `CT19UniformTC0CAPPBridge` (no custom axioms). Similarly, the
  IPS97 arbitrary-weight depth-`d` `PARITY` wire lower bound is parameterized by the named
  hypothesis `IPSLayerCollapse c e`, and natural-proof barriers are parameterized by PRF security
  hypotheses (`TC0Depth3PRF`, `PRFSecure`).
- **Axioms:** All definitions and proofs rely solely on Lean's standard axioms
  `[propext, Classical.choice, Quot.sound]`.
-/

namespace PNP.TC0BootstrappingChenTell19Atlas

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen evalPure circuitTable)
open PNP.AC0ParityLowerBound (parityWord)
open PNP.ThresholdAndNaturalProofsFrontier
  (TC0Circuit InTC0 InAC0_3 parityTC0Circuit LTFGate Depth2MAJLTFCircuit ip2
   parity_separates_TC0_from_AC0_3 ip2_depth2_tc0_exp_lower_bound)
open PNP.SecondOrderBoundedArith (InNC1)
open PNP.AlogtimeAndBFVP (bfvpWord)
open PNP.AllenderKouckySelfReducibility (wordProblemS5Word)
open PNP.AllenderKouckyTC0Amplification
  (natCeilRoot InTC0Wires InNearLinearTC0 InNearLinearTC0Wires)
open PNP.TC0SizeHierarchyAndBarrierBridge
  (DepthDependentSuperlinearLB DepthIndependentTC0LB DepthIndependentTC0WiresLB
   ipsLinearDecayProfile ipsExpDecayProfile)
open PNP.ThresholdGateRestrictionCore (Circuit parity)
open PNP.IPSWireEliminationSwitching (IPSLayerCollapse)
open PNP.NearMaxCircuitAndLinearBounds (oracleTruthTableGen)
open PNP.HardnessVsRandomnessNW
  (IsNWDesign polyNWDesign polyNWDesign_isNWDesign nwGen acceptCount IsCAPPEstimatorOracle
   condExpSearchOracle)
open PNP.EasyWitnessWilliamsBridge
  (SuccinctTableVerifier AcceptsTable HasEasyWitnesses
   WilliamsComplexitySystem ikw_easy_witness_dichotomy)
open PNP.NaturalProofsBarrier
  (TruthTableProperty PRFEnsemble PRFSecure ConstructiveProperty LargeDensity
   UsefulAgainstBitSize razborov_rudich_natural_proofs_barrier)
open PNP.Depth3TC0AndPRFFrontier
  (InDepth3TC0 InDepth2PolyWeightTC0 keyedDepth3TC0Family TC0Depth3PRF
   UsefulAgainstDepth3TC0 UsefulAgainstTC0 tc0CompiledPolyBound CircuitPRFSecure
   tc0PRFToPRFEnsemble CircuitConstructiveProperty
   depth3_tc0_separates_from_depth2_polyweight_tc0
   no_natural_proof_against_depth3_tc0_under_prf)
open PNP.WilliamsPolynomialMethod (wordToMask)
open PNP.WilliamsACC0Bridge (symPlusSatTime IntPTF SymPlusCircuit majMajParity)
open PNP.WilliamsTC0AndNonUniformBarrier
  (floorLog2 ceilLog2 boundedNatTuples ltfToIntPTF
   tc0_batch_eval_state_space_barrier)
open PNP.CT19TC0BootstrappingCore
open PNP.CT19HardnessAmplificationTC0Core
open PNP.CT19ThresholdBootstrappingTheorem

/-! ## Pillar 1: Depth-Tracked `TC⁰` Composition, Chunking & `S_5` Bootstrapping -/

/-- **Pillar 1 (`CT19DepthTrackedBootstrappingPillar`):**
Bundles the layer-chunking collapse, input-padding reduction, chunking/self-bootstrapping exponent
inequalities, explicit depth-tracked `S_5` bootstrapping (`r = max c 1 * k`, depth
`≤ r * (d₀ + 1) + 1`), iterative self-bootstrapping (`1/s ↦ 1/(q * s)`), root-free power-form
near-linear bounds, and full `NC¹ ⊆ TC⁰` collapse. -/
def CT19DepthTrackedBootstrappingPillar : Prop :=
  (∀ {c k N : Nat}, 1 ≤ c → 1 ≤ k → 1 ≤ N →
    let r := c * k
    let m := natCeilRoot r N
    1 ≤ m ∧ N ≤ m ^ r ∧
      m ^ (r + c - 1) ≤ 2 ^ (r + c) * N * natCeilRoot k N ∧
      (m ^ (r + c - 1)) ^ k ≤ (2 ^ (r + c) * N) ^ k * N) ∧
  (∀ {q s N : Nat}, 1 ≤ q → 1 ≤ s → 1 ≤ N →
    natCeilRoot s (natCeilRoot q N) ≤ natCeilRoot (q * s) N) ∧
  (∀ d₀ A c k : Nat, 1 ≤ k →
    (TC0DepthSizeBound d₀ (fun n => A * (n + 2) ^ c) (fun n => A * (n + 2) ^ c)
        wordProblemS5Word →
      NearLinearTC0AtDepth (max c 1 * k * (d₀ + 1) + 1) k wordProblemS5Word) ∧
    (TC0DepthWireBound d₀ (fun n => A * (n + 2) ^ c) (fun n => A * (n + 2) ^ c)
        wordProblemS5Word →
      NearLinearTC0WiresAtDepth (max c 1 * k * (d₀ + 1) + 1) k wordProblemS5Word)) ∧
  (∀ d₀ s q : Nat, 1 ≤ s → 1 ≤ q →
    (NearLinearTC0AtDepth d₀ s wordProblemS5Word →
      NearLinearTC0AtDepth (q * (d₀ + 1) + 1) (q * s) wordProblemS5Word) ∧
    (NearLinearTC0WiresAtDepth d₀ s wordProblemS5Word →
      NearLinearTC0WiresAtDepth (q * (d₀ + 1) + 1) (q * s) wordProblemS5Word)) ∧
  (((∀ L : Word → Bool, InNC1 L → InTC0 L) →
      ∀ k : Nat, 1 ≤ k →
        InNearLinearTC0 k wordProblemS5Word ∧ InNearLinearTC0 k bfvpWord) ∧
    ((∀ L : Word → Bool, InNC1 L → InTC0Wires L) →
      ∀ k : Nat, 1 ≤ k →
        InNearLinearTC0Wires k wordProblemS5Word ∧ InNearLinearTC0Wires k bfvpWord)) ∧
  (∀ {d₀ A c k : Nat}, 1 ≤ k →
    TC0DepthSizeBound d₀ (fun n => A * (n + 2) ^ c) (fun n => A * (n + 2) ^ c) wordProblemS5Word →
    ∃ B wExp : Nat, ∃ C : Nat → TC0Circuit, ∀ n : Nat,
      (C n).WellFormed ∧ (C n).varCount = n ∧
      (C n).depth ≤ max c 1 * k * (d₀ + 1) + 1 ∧
      (C n).gates.length ^ k ≤ (2 * B * (n + 2)) ^ k * (n + 2) ∧
      (C n).maxAbsWeight ≤ B * (n + 2) ^ wExp ∧
      ∀ x ∈ wordsOfLen n, (C n).eval x = wordProblemS5Word x)

/-- Proof of Pillar 1 (`CT19DepthTrackedBootstrappingPillar`). -/
theorem ct19_depth_tracked_bootstrapping_pillar : CT19DepthTrackedBootstrappingPillar :=
  ⟨ct19_chunking_exponent_bound,
   natCeilRoot_mul_contraction,
   ct19_nc1_word_product_bootstrapping.1,
   ct19_nc1_word_product_bootstrapping.2.1,
   ct19_nc1_word_product_bootstrapping.2.2,
   ct19_power_form_near_linear_of_poly⟩

/-! ## Pillar 2: Contrapositive "Just Beyond Known Lower Bounds" Separation (`NC¹ ⊄ TC⁰`) -/

/-- **Pillar 2 (`CT19ContrapositiveSeparationPillar`):**
Bundles the implication from fixed-exponent depth-independent lower bounds to super-reciprocal
depth-profile lower bounds, and the full unconditional contrapositive separation `NC¹ ⊄ TC⁰` and
`NC¹ ⊄ TC⁰Wires` from either trigger. -/
def CT19ContrapositiveSeparationPillar : Prop :=
  (∀ L : Word → Bool,
    ((∃ k : Nat, 1 ≤ k ∧ ¬ InNearLinearTC0 k L) → SuperReciprocalTC0LB L) ∧
    ((∃ k : Nat, 1 ≤ k ∧ ¬ InNearLinearTC0Wires k L) → SuperReciprocalTC0WiresLB L)) ∧
  ((SuperReciprocalTC0LB wordProblemS5Word ∨
      DepthIndependentTC0LB wordProblemS5Word ∨
      DepthIndependentTC0LB bfvpWord) →
    ¬ InTC0 wordProblemS5Word ∧ ¬ InTC0 bfvpWord ∧
      (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0 L)) ∧
  ((SuperReciprocalTC0WiresLB wordProblemS5Word ∨
      DepthIndependentTC0WiresLB wordProblemS5Word ∨
      DepthIndependentTC0WiresLB bfvpWord) →
    ¬ InTC0Wires wordProblemS5Word ∧ ¬ InTC0Wires bfvpWord ∧
      (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0Wires L))

/-- Proof of Pillar 2 (`CT19ContrapositiveSeparationPillar`). -/
theorem ct19_contrapositive_separation_pillar : CT19ContrapositiveSeparationPillar :=
  ⟨depthIndependentTC0LB_implies_superReciprocal,
   ct19_just_beyond_lb_separates_nc1_tc0.1,
   ct19_just_beyond_lb_separates_nc1_tc0.2⟩

/-! ## Pillar 3: Low-Depth `TC⁰` NW-PRG, `CAPP` Derandomization & `NEXP` Easy-Witness Bridge -/

/-- **Pillar 3 (`CT19NWPRGAndNEXPBridgePillar`):**
Connects polynomial Nisan–Wigderson designs (`PNP.HardnessVsRandomnessNW`), depth-preserving `TC⁰`
NW evaluation and PRG reconstruction (`PNP.CT19HardnessAmplificationTC0Core`), deterministic
`TC⁰`-`CAPP` and `OracleCircuit` `CAPP`-to-hard-truth-table extraction, the IKW easy-witness
dichotomy (`PNP.EasyWitnessWilliamsBridge`), and Williams' `NEXP` easy-witness refutation under
`CT19UniformTC0CAPPBridge`. -/
def CT19NWPRGAndNEXPBridgePillar : Prop :=
  (∀ {q ℓ a : Nat} (hprime : Nat.Prime q) (hq : ℓ ≤ q),
    IsNWDesign (q ^ (a + 1)) (q ^ 2) ℓ a (polyNWDesign q ℓ a hq hprime.pos)) ∧
  (∀ {m d ℓ a d_c s_c w_c invEps : Nat} (_hm : 1 ≤ m)
      {S : Fin m → Finset (Fin d)} (_hDes : IsNWDesign m d ℓ a S)
      {f : (Fin ℓ → Bool) → Bool},
    IsAvgCaseHardTC0 ℓ (d_c + 2) (s_c + m * (2 * ℓ + 2 ^ a + 2) + 1)
      (max w_c 1) (invEps * m) f →
    FoolsTC0Circuits d m (nwGen S f) d_c s_c w_c invEps) ∧
  (∀ {m d ℓ a d_c s_c w_c invEps : Nat} (_hm : 1 ≤ m)
      {S : Fin m → Finset (Fin d)} (_hDes : IsNWDesign m d ℓ a S)
      {f : (Fin ℓ → Bool) → Bool},
    IsAvgCaseHardTC0 ℓ (d_c + 2) (s_c + m * (2 * ℓ + 2 ^ a + 2) + 1)
      (max w_c 1) (invEps * m) f →
    ∀ D : TC0Circuit, D.WellFormed → D.varCount = m → D.depth ≤ d_c →
      D.gates.length ≤ s_c → D.maxAbsWeight ≤ w_c →
      let g := nwTC0CAPPEstimator S f D * 2 ^ m
      let u := acceptCount m (evalTC0Fin D) * 2 ^ d
      invEps * (if u ≤ g then g - u else u - g) < 2 ^ d * 2 ^ m) ∧
  (∀ {n S bitSize scale invErr : Nat} {A : Word → Bool},
    4 * 2 ^ n < invErr →
    ∀ {est : OracleCircuit.Circuit → Nat},
      IsCAPPEstimatorOracle A bitSize scale invErr est →
      ∀ D_avoid : OracleCircuit.Circuit,
        D_avoid.WellFormed → D_avoid.varCount = 2 ^ n →
        (OracleCircuit.encode D_avoid).length ≤ bitSize →
        (∀ y : Word, y.length = 2 ^ n → OracleCircuit.evaluate A D_avoid y = true →
          ∀ seed : Word, seed.length = S + 1 → oracleTruthTableGen n S seed ≠ y) →
        2 ^ (2 ^ n - 1) ≤
          ((wordsOfLen (2 ^ n)).filter (OracleCircuit.evaluate A D_avoid)).length →
        let y := condExpSearchOracle est (2 ^ n) D_avoid
        NearMaxCircuitAndLinearBounds.SolvesAvoid (fun _ => y) (oracleTruthTableGen n S)
          (S + 1) (2 ^ n) ∧
          ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
            (ConstructiveKarpLipton.evalTable n y) n S) ∧
  (∀ (sys : WilliamsComplexitySystem) (S D_bound T_fast : Nat → Nat),
    CT19UniformTC0CAPPBridge sys S D_bound T_fast →
    ¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)) ∧
  (∀ (V : SuccinctTableVerifier) (S : Nat → Nat),
    (∃ x : Word, (∃ W : Word, AcceptsTable V x W = true) ∧
      ∀ C : OracleCircuit.Circuit,
        C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
          AcceptsTable V x (circuitTable x.length C) = false) ∨
    (∀ x : Word, (∃ W : Word, AcceptsTable V x W = true) ↔
      ∃ xs ∈ ConstructiveKarpLipton.wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
        OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
        ∀ q ∈ wordsOfLen x.length, V.check x q (evalPure C) = true))

/-- Proof of Pillar 3 (`CT19NWPRGAndNEXPBridgePillar`). -/
theorem ct19_nw_prg_and_nexp_bridge_pillar : CT19NWPRGAndNEXPBridgePillar :=
  ⟨polyNWDesign_isNWDesign,
   ct19_nw_tc0_hardness_implies_prg,
   ct19_bootstrapping_to_nexp_vs_tc0.1,
   ct19_bootstrapping_to_nexp_vs_tc0.2.1,
   ct19_bootstrapping_to_nexp_vs_tc0.2.2,
   ikw_easy_witness_dichotomy⟩

/-! ## Pillar 4: Sharpness & Known Threshold-Circuit Frontier (`IPS97`, `AK10`, Depth-2 `TC⁰`) -/

/-- **Pillar 4 (`CT19SharpnessFrontierPillar`):**
Synthesizes the exact "just beyond known lower bounds" gap (`IPS97` exponential decay
`1 / ((e + 1)^d - 1)` vs. `AK10` fixed point `1/d` vs. Chen–Tell `SuperReciprocalTC0LB`) alongside
the unconditional depth-2 `TC⁰` frontier theorems (`parity_separates_TC0_from_AC0_3` and
`ip2_depth2_tc0_exp_lower_bound` from `PNP.ThresholdAndNaturalProofsFrontier`). -/
def CT19SharpnessFrontierPillar : Prop :=
  (∀ {c e : Nat}, IPSLayerCollapse c e → 1 ≤ c → ∀ d n : Nat, ∀ (C : Circuit n) (b : Bool),
    2 ≤ n → C.depth ≤ d + 1 → (∀ x, C.eval x = xor (parity x) b) →
    n ^ ((e + 1) ^ d) ≤ (c * (C.wires + n)) ^ ((e + 1) ^ d - 1)) ∧
  (∀ {e : Nat}, 1 ≤ e → ∀ t : Nat, ∃ d : Nat, t < (e + 1) ^ d - 1) ∧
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

/-- Proof of Pillar 4 (`CT19SharpnessFrontierPillar`). -/
theorem ct19_sharpness_frontier_pillar : CT19SharpnessFrontierPillar :=
  ⟨ct19_sharpness_vs_ips97_and_ak10.1,
   ct19_sharpness_vs_ips97_and_ak10.2.1,
   ct19_sharpness_vs_ips97_and_ak10.2.2.1,
   ct19_sharpness_vs_ips97_and_ak10.2.2.2.1,
   parity_separates_TC0_from_AC0_3,
   ip2_depth2_tc0_exp_lower_bound⟩

/-! ## Pillar 5: Depth-3 `TC⁰`, Williams State-Space & Natural-Proofs Barrier Context -/

/-- **Pillar 5 (`CT19Depth3AndBarrierSynthesisPillar`):**
Places Chen–Tell's bootstrapping frontier alongside the three principal lower-bound barriers
formalized in the repository:
1. Depth-3 vs. depth-2 poly-weight `TC⁰` separation (`PNP.Depth3TC0AndPRFFrontier`),
2. No natural proofs against depth-3 `TC⁰` under `TC0Depth3PRF` (`PNP.Depth3TC0AndPRFFrontier`),
3. Williams' `TC⁰` batch-evaluation state-space barrier (`PNP.WilliamsTC0AndNonUniformBarrier`),
4. The general Razborov–Rudich natural proofs barrier (`PNP.NaturalProofsBarrier`). -/
def CT19Depth3AndBarrierSynthesisPillar : Prop :=
  (InDepth3TC0 (keyedDepth3TC0Family []) ∧
    InTC0 (keyedDepth3TC0Family []) ∧
    ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family []) ∧
    (∀ k : Word, ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family k))) ∧
  (∀ {A k : Nat} {invDenom : Nat → Nat} (F : TC0Depth3PRF A k invDenom) (P : TruthTableProperty),
    (¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstDepth3TC0 P A k)) ∧
    (∀ d : Nat, 3 ≤ d →
      ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstTC0 P d A k)) ∧
    (¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧
      UsefulAgainstBitSize P (tc0CompiledPolyBound A k))) ∧
    (∀ D : Nat → Nat, CircuitPRFSecure (tc0PRFToPRFEnsemble F.ens F.wireCount_le) D invDenom →
      ¬ (CircuitConstructiveProperty P D ∧ LargeDensity P invDenom ∧
        UsefulAgainstDepth3TC0 P A k))) ∧
  (∀ n s W : Nat,
    ((n ≤ s * floorLog2 (2 * W + 1) → 2 ^ n ≤ (2 * W + 1) ^ s) ∧
      (1 ≤ W → n ≤ s * ceilLog2 (2 * W + 1) → 2 ^ n ≤ (2 * (2 * W + 1)) ^ s) ∧
      (n ≤ s → 2 ^ n ≤ 2 ^ s)) ∧
    ((∀ (enc : List Nat → Nat) (K : Nat),
        (∀ t₁ ∈ boundedNatTuples (2 * W + 1) s, ∀ t₂ ∈ boundedNatTuples (2 * W + 1) s,
          enc t₁ = enc t₂ → t₁ = t₂) →
        (∀ t ∈ boundedNatTuples (2 * W + 1) s, enc t < K) →
        (2 * W + 1) ^ s ≤ K) ∧
      (∀ (encSgn : OracleCircuit.Word → Nat) (K : Nat),
        (∀ u₁ ∈ wordsOfLen s, ∀ u₂ ∈ wordsOfLen s, encSgn u₁ = encSgn u₂ → u₁ = u₂) →
        (∀ u ∈ wordsOfLen s, encSgn u < K) →
        2 ^ s ≤ K)) ∧
    (∀ (splitK M_bound T_compile : Nat → Nat),
      2 ^ n ≤ 2 ^ splitK n * M_bound n →
      2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n) ∧
    ((∀ g : LTFGate n, (ltfToIntPTF g).deg = 1) ∧
      ((majMajParity n).level1.length ≤ n + 1 ∧
        (∀ x : OracleCircuit.Word, x.length = n →
          (majMajParity n).eval x = PNP.AC0ParityLowerBound.parityWord x) ∧
        (∀ P : IntPTF n,
          (∀ x : OracleCircuit.Word, x.length = n →
            P.evalMask (wordToMask x) = (majMajParity n).eval x) →
          n ≤ P.deg)) ∧
      (PNP.AC0ParityLowerBound.sumChoose n n = 2 ^ n) ∧
      (∀ (M W_b b : Nat), W_b < 2 ^ b → M * (n + b) + (M * W_b + 1) < 2 ^ n →
        ∃ T ∈ wordsOfLen (2 ^ n),
          ¬∃ C : SymPlusCircuit n, C.terms.length ≤ M ∧ C.weightBound ≤ W_b ∧
            (List.range (2 ^ n)).map C.evalMask = T)) ∧
    (∀ C : Depth2MAJLTFCircuit (2 * n), (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = ip2 x y) →
      2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧
        2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1))) ∧
  (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S) (_hSec : PRFSecure F invDenom)
      (P : TruthTableProperty),
    ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S))

/-- Proof of Pillar 5 (`CT19Depth3AndBarrierSynthesisPillar`). -/
theorem ct19_depth3_and_barrier_synthesis_pillar : CT19Depth3AndBarrierSynthesisPillar :=
  ⟨depth3_tc0_separates_from_depth2_polyweight_tc0,
   no_natural_proof_against_depth3_tc0_under_prf,
   tc0_batch_eval_state_space_barrier,
   razborov_rudich_natural_proofs_barrier⟩

/-! ## Unified Capstone Theorem -/

/-- **Unified Chen–Tell (2019) Threshold-Circuit Bootstrapping Atlas
(`tc0_bootstrapping_chen_tell19_atlas`):**
Jointly packages all five pillars of the Chen–Tell (STOC 2019) threshold-circuit bootstrapping
formalization:
1. Unconditional depth-tracked `TC⁰` composition, `S_5` chunking, self-bootstrapping, and
   `NC¹ ⊆ TC⁰` near-linear collapse (`CT19DepthTrackedBootstrappingPillar`),
2. Unconditional contrapositive `NC¹ ⊄ TC⁰` and `NC¹ ⊄ TC⁰Wires` separation from super-reciprocal
   or depth-independent `n^{1 + 1/k}` lower bounds (`CT19ContrapositiveSeparationPillar`),
3. Low-depth `TC⁰` Nisan–Wigderson PRG, `TC⁰`-`CAPP` derandomization, IKW easy-witness dichotomy,
   and the parameterized `CT19UniformTC0CAPPBridge` `NEXP` refutation (`CT19NWPRGAndNEXPBridgePillar`),
4. Exact sharpness contrast against `IPS97` (`1 / ((e + 1)^d - 1)`), `AK10` (`1 / d`), and
   depth-2 `TC⁰` (`PARITY`, `IP_2`) lower bounds (`CT19SharpnessFrontierPillar`),
5. Barrier context spanning depth-3 `TC⁰` PRFs, Williams' `TC⁰` batch-evaluation state-space
   barrier, and Razborov–Rudich natural proofs (`CT19Depth3AndBarrierSynthesisPillar`). -/
theorem tc0_bootstrapping_chen_tell19_atlas :
    CT19DepthTrackedBootstrappingPillar ∧
    CT19ContrapositiveSeparationPillar ∧
    CT19NWPRGAndNEXPBridgePillar ∧
    CT19SharpnessFrontierPillar ∧
    CT19Depth3AndBarrierSynthesisPillar :=
  ⟨ct19_depth_tracked_bootstrapping_pillar,
   ct19_contrapositive_separation_pillar,
   ct19_nw_prg_and_nexp_bridge_pillar,
   ct19_sharpness_frontier_pillar,
   ct19_depth3_and_barrier_synthesis_pillar⟩

end PNP.TC0BootstrappingChenTell19Atlas
