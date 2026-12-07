/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GW14QuantifiedDerandCore
import PNP.Tell18TC0QuantifiedDerandTheorem
import PNP.Tell19ModularPolyQuantifiedDerand
import PNP.CT19ThresholdBootstrappingTheorem
import PNP.CT19HardnessAmplificationTC0Core
import PNP.ChenTell21TargetedHSGBootstrapCore
import PNP.AC0ParityLowerBound
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.Depth3TC0AndPRFFrontier
import PNP.NaturalProofsBarrier
import PNP.EasyWitnessWilliamsBridge
import PNP.WilliamsACC0Bridge
import PNP.HardnessVsRandomnessNW
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Quantified Derandomization & `NEXP ⊄ TC⁰` Lower-Bound Bridges

This atlas synthesizes the quantified derandomization theory of Goldreich–Wigderson (2014) and
Tell (2018, 2019) developed in `PNP.GW14QuantifiedDerandCore`,
`PNP.Tell18TC0QuantifiedDerandTheorem`, and `PNP.Tell19ModularPolyQuantifiedDerand`, and connects
it directly to the repository's live circuit-lower-bound, hardness-versus-randomness, bootstrapping,
and barrier infrastructure.

## Main Bridges

1. **`GW '14` Quantified Derandomization & `AC⁰` / `TC⁰` Separation Bridge
   (`gw14_ac0_and_parity_separation_bridge`):**
   Unites the strict `B(n) < 2^(n-1)` non-overlap guard, the `PARITY_6` sharpness witness (`32`),
   unconditional depth-1 `AC⁰` quantified derandomization, `gw14_ac0_quantified_derand`, and
   `gw14_ac0_xor_quantified_to_capp` with `AC0ParityLowerBound.{AC0Circuit, AC0Circuit.eval,
   parity_ac0_lower_bound, parity_not_in_AC0}` and `ThresholdAndNaturalProofsFrontier.{TC0Circuit,
   InTC0, InAC0_3, parity_in_TC0, parity_not_in_AC0_3}`.

2. **`Tell '18` Superlinear `TC⁰` Quantified Derandomization & `CT '19` Bootstrapping Bridge
   (`tell18_ct19_tc0_bootstrapping_bridge`):**
   Connects `tell18_tc0_superlinear_quantified_derand`, `maj21_capp_amplification_witness`
   (`0.3333 → 0.0557`), `wire_exponent_lift_poly_to_tell18`, and
   `tell18_tc0_quantified_implies_nexp_not_in_tc0` directly to
   `CT19ThresholdBootstrappingTheorem.{SuperReciprocalTC0LB, CT19UniformTC0CAPPBridge,
   ct19_bootstrapping_to_nexp_vs_tc0, ct19_sharpness_vs_ips97_and_ak10}` and
   `CT19HardnessAmplificationTC0Core.{nwGenTC0Multi, ct19_nw_tc0_hardness_implies_prg,
   ct19_nw_tc0_derandomizes_capp}`.

3. **Williams / `IKW`, `NW`, `SYM⁺`, & `CT '21` Targeted Derandomization Bridge
   (`williams_ikw_nw_and_targeted_derand_bridge`):**
   Unites `EasyWitnessWilliamsBridge.{CAPPAlgorithm, ikw_easy_witness_dichotomy,
   williams_faster_sat_implies_circuit_lower_bound}`, `WilliamsACC0Bridge.AdmitsSymPlusBatchSAT`,
   `HardnessVsRandomnessNW.{nwGen, nw_distinguisher_yields_small_circuit}`, and
   `ChenTell21TargetedHSGBootstrapCore.{TargetedHSG, TargetedPRG,
   ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p}` alongside the unconditional `CAPP`
   to quantified-derandomization reduction (`cappAlgorithm_implies_quantifiedDerand`).

4. **`Tell '19` Modular-Polynomial Threshold & Natural-Proofs Bypass Bridge
   (`tell19_natural_proofs_bypass_bridge`):**
   Combines `gf2Poly_nonzero_acceptCount_ge`, `leadMonomial6_deg2_sharpness` (`16 = 2^4`),
   `tell19_depth4_ac0_xor_quantified_threshold`, and `tell18_bypasses_rr97_via_ikw` with
   `NaturalProofsBarrier.{ConstructiveProperty, razborov_rudich_natural_proofs_barrier}` and
   `Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf`.

5. **Synthesis & Peano-Isolated Capstone (`quantified_derand_core_synthesis`,
   `quantified_derand_grand_barrier_bridge`, `quantified_derand_lower_bound_atlas`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final
   grand-barrier bridge and unified capstone.

## References

- Oded Goldreich and Avi Wigderson, *On derandomizing algorithms that err extremely rarely*,
  STOC 2014, pp. 109–118, `doi:10.1145/2591796.2591808`.
- Roei Tell, *Quantified derandomization of linear threshold circuits*,
  STOC 2018, pp. 855–865, `doi:10.1145/3188745.3188822`.
- Roei Tell, *Improved Bounds for Quantified Derandomization of Constant-Depth Circuits and
  Polynomials*, Computational Complexity 28(2):259–343, 2019, `doi:10.1007/s00037-019-00179-2`.
- Lijie Chen and Roei Tell, *Bootstrapping results for threshold circuits "just beyond" known
  lower bounds*, STOC 2019, pp. 34–41, `doi:10.1145/3313276.3316333`.
- Lijie Chen and Roei Tell, *Hardness vs Randomness, Revised: Uniform, Non-Black-Box, and
  Instance-Wise*, FOCS 2021, `doi:10.1109/FOCS52979.2021.00021`.
- Ryan Williams, *Nonuniform ACC Circuit Lower Bounds*, J. ACM 61(1), 2014,
  `doi:10.1145/2559903`.
- Russell Impagliazzo, Valentine Kabanets, and Avi Wigderson, *In search of an easy witness:
  exponential time vs. probabilistic polynomial time*, J. Comput. Syst. Sci. 65(4):672–694, 2002,
  `doi:10.1016/s0022-0000(02)00024-7`.
- Alexander A. Razborov and Steven Rudich, *Natural Proofs*, J. Comput. Syst. Sci. 55(1):24–35,
  1997, `doi:10.1006/jcss.1997.1494`.
- Russell Impagliazzo, Ramamohan Paturi, and Michael E. Saks, *Size–Depth Tradeoffs for Threshold
  Circuits*, SIAM J. Comput. 26(3):693–707, 1997, `doi:10.1137/S0097539792282965`.

## Honest Scope Boundary

Unconditional `NEXP ⊄ TC⁰`, unconditional `promise-BPP = promise-P`, and quantified derandomization
for arbitrary polynomial-size `TC⁰` circuits remain open problems and are not claimed
unconditionally. Every declaration uses strictly Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace PNP.QuantifiedDerandLowerBoundAtlas

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen evalPure)
open PNP.AC0ParityLowerBound
  (AC0Circuit parityWord parity_ac0_lower_bound parity_not_in_AC0)
open PNP.ThresholdAndNaturalProofsFrontier
  (TC0Circuit InTC0 InAC0_3 parity_in_TC0 parity_not_in_AC0_3)
open PNP.Depth3TC0AndPRFFrontier
  (TC0Depth3PRF UsefulAgainstDepth3TC0 UsefulAgainstTC0
   no_natural_proof_against_depth3_tc0_under_prf)
open PNP.NaturalProofsBarrier
  (ConstructiveProperty LargeDensity UsefulAgainstBitSize TruthTableProperty PRFEnsemble PRFSecure
   razborov_rudich_natural_proofs_barrier)
open PNP.HardnessVsRandomnessNW
  (IsNWDesign nwGen acceptCount DistinguishesWithInvAdv agreeCount evalB2Fin
   nw_distinguisher_yields_small_circuit)
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)
open PNP.EasyWitnessWilliamsBridge
  (SuccinctTableVerifier HasEasyWitnesses CAPPAlgorithm AlgorithmicLowerBoundHypothesis
   WilliamsComplexitySystem ikw_easy_witness_dichotomy williams_faster_sat_implies_circuit_lower_bound
   AcceptsTable)
open PNP.WilliamsACC0Bridge (AdmitsSymPlusBatchSAT)
open PNP.CT19HardnessAmplificationTC0Core
  (nwGenTC0Multi IsAvgCaseHardTC0 FoolsTC0Circuits evalTC0Fin nwTC0CAPPEstimator
   ct19_nw_tc0_hardness_implies_prg ct19_nw_tc0_derandomizes_capp)
open PNP.CT19ThresholdBootstrappingTheorem
  (SuperReciprocalTC0LB CT19UniformTC0CAPPBridge
   ct19_bootstrapping_to_nexp_vs_tc0 ct19_sharpness_vs_ips97_and_ak10
   ct19_super_reciprocal_lb_separates_nc1_tc0)
open PNP.ChenTell21TargetedHSGBootstrapCore
  (PromiseProblem PromiseBPPVerifier TargetedHSG TargetedPRG TPRGFoolsInstance
   CT21UniformBootstrapSystem AlmostAllInputsHard
   ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p)
open PNP.GrandBarrierSynthesis
  (unconditional_constructive_separations_choice_free
   seven_way_not_inP_satWord_equivalence
   four_barrier_and_escape_route_synthesis)
open PNP.GW14QuantifiedDerandCore
open PNP.Tell18TC0QuantifiedDerandTheorem
open PNP.Tell19ModularPolyQuantifiedDerand

/-! ## Section 1: `GW '14` Quantified Derandomization & `AC⁰` / `TC⁰` Separation Bridge -/

/-- **Bridge 1 (`gw14_ac0_and_parity_separation_bridge`):**
Connects Goldreich–Wigderson quantified derandomization (`QuantifiedDerand`, strict `B(n) < 2^{n-1}`
non-overlap, `PARITY_6` sharpness `32 = 2^5`, `gw14_ac0_quantified_derand`, and
`gw14_ac0_xor_quantified_to_capp`) to the live `AC⁰` and `TC⁰` lower-bound/separation anchors
(`AC0Circuit`, `AC0Circuit.eval`, `parity_ac0_lower_bound`, `parity_not_in_AC0`, `TC0Circuit`,
`InTC0`, `InAC0_3`, `parity_in_TC0`, `parity_not_in_AC0_3`). -/
theorem gw14_ac0_and_parity_separation_bridge :
    (∀ {n B : Nat}, 1 ≤ n → B < 2 ^ (n - 1) → ∀ f : Word → Bool,
      ¬ (HasAtMostBRejects n B f ∧ HasAtMostBAccepts n B f)) ∧
    (acceptCountWord 6 parityWord = 32 ∧ rejectCountWord 6 parityWord = 32) ∧
    (HasAtMostBRejects 6 (2 ^ (6 - 1)) parityWord ∧
      HasAtMostBAccepts 6 (2 ^ (6 - 1)) parityWord) ∧
    (∀ {d e : Nat} {s k T : Nat → Nat},
      DeterministicSubcubeFinder (IsPureAC0 d s) AC0Circuit.eval k T →
      (∀ n, 1 ≤ n → subexpExp e n < k n) →
      Nonempty (QuantifiedDerand (IsPureAC0 d s) AC0Circuit.eval (subexpBudget e) T)) ∧
    (∀ (n ℓ : Nat), 1 ≤ ℓ → ∀ C : AC0Circuit, C.WellFormed → C.varCount = n →
      (∀ x ∈ wordsOfLen n, C.eval x = parityWord x) →
      16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 → 3 ^ ℓ ≤ 4 * C.gates.length) ∧
    (∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)) ∧
    (InTC0 parityWord ∧ ¬ InAC0_3 parityWord) :=
  ⟨fun hn hB f => quantified_promise_disjoint hn hB f,
   parity6_acceptCount_eq_32,
   parity6_overlap_at_half_threshold,
   fun F hDim => gw14_ac0_quantified_derand F hDim,
   fun n ℓ hℓ C hwf hvc hcomp hdeg => parity_ac0_lower_bound n ℓ hℓ C hwf hvc hcomp hdeg,
   fun d A k C hwf hvc hd hsz => parity_not_in_AC0 d A k C hwf hvc hd hsz,
   ⟨parity_in_TC0, parity_not_in_AC0_3⟩⟩

/-! ## Section 2: `Tell '18` Superlinear `TC⁰` Quantified Derandomization & `CT '19` Bridge -/

/-- **Bridge 2 (`tell18_ct19_tc0_bootstrapping_bridge`):**
Connects Tell's (2018) superlinear-wire `TC⁰` quantified derandomization, `MAJ_21` amplification
witness (`0.3333 → 0.0557`), wire-exponent lifting (`1 + 2^{-10d} → poly`), and `NEXP ⊄ TC⁰`
bridge directly to `CT19ThresholdBootstrappingTheorem` (`SuperReciprocalTC0LB`,
`CT19UniformTC0CAPPBridge`, `ct19_bootstrapping_to_nexp_vs_tc0`, `ct19_sharpness_vs_ips97_and_ak10`)
and `CT19HardnessAmplificationTC0Core` (`nwGenTC0Multi`, `ct19_nw_tc0_hardness_implies_prg`,
`ct19_nw_tc0_derandomizes_capp`). -/
theorem tell18_ct19_tc0_bootstrapping_bridge :
    (∀ {d c wExp rExp : Nat}, Tell18WireReductionSchedule d c wExp rExp →
      Nonempty (QuantifiedDerand (HasTell18SuperlinearWires d c wExp) TC0Circuit.eval
        (tell18ExceptionalBudget d) (tell18RuntimeBound rExp))) ∧
    (majErrTailNum 21 1 2 = 582881971 ∧
      3 ^ 21 = 10460353203 ∧
      557 * 3 ^ 21 ≤ 10000 * majErrTailNum 21 1 2 ∧
      10000 * majErrTailNum 21 1 2 < 558 * 3 ^ 21) ∧
    (∀ (d' A c m : Nat),
      let t := tell18WireExpDenom d'
      let N := (m + 2) ^ (c * t)
      (m + 2) ^ c ≤ AllenderKouckyTC0Amplification.natCeilRoot t (N + 2) ∧
      A * (m + 2) ^ c * (N + 2) ≤
        A * (N + 2) * AllenderKouckyTC0Amplification.natCeilRoot t (N + 2)) ∧
    (∀ (sys : WilliamsComplexitySystem) (S D_bound T_fast : Nat → Nat),
      CT19UniformTC0CAPPBridge sys S D_bound T_fast →
      ¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)) ∧
    (SuperReciprocalTC0LB AllenderKouckySelfReducibility.wordProblemS5Word →
      ¬ InTC0 AllenderKouckySelfReducibility.wordProblemS5Word) ∧
    (∀ {m d ℓ a d_c s_c w_c invEps : Nat} (_hm : 1 ≤ m)
      {S : Fin m → Finset (Fin d)} (_hDes : IsNWDesign m d ℓ a S)
      {f : (Fin ℓ → Bool) → Bool},
        IsAvgCaseHardTC0 ℓ (d_c + 2) (s_c + m * (2 * ℓ + 2 ^ a + 2) + 1)
          (max w_c 1) (invEps * m) f →
        FoolsTC0Circuits d m (nwGen S f) d_c s_c w_c invEps) ∧
    (∀ {m d : Nat} (S : Fin m → Finset (Fin d)) (C_f : TC0Circuit),
      (nwGenTC0Multi S C_f).varCount = d) ∧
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
    (∀ b L : Nat, 2 ≤ b → 1 ≤ L → ∃ d₀ : Nat, ∀ d ≥ d₀, L * d + 1 < b ^ d) :=
  ⟨fun S => ⟨tell18_tc0_superlinear_quantified_derand S⟩,
   maj21_capp_amplification_witness,
   wire_exponent_lift_poly_to_tell18,
   ct19_bootstrapping_to_nexp_vs_tc0.2.2,
   fun hSR => (ct19_super_reciprocal_lb_separates_nc1_tc0.1 hSR).1,
   ct19_nw_tc0_hardness_implies_prg,
   fun _ _ => rfl,
   ct19_nw_tc0_derandomizes_capp,
   ct19_sharpness_vs_ips97_and_ak10.2.2.1⟩

/-! ## Section 3: Williams / `IKW`, `NW`, `SYM⁺`, & `CT '21` Targeted Derandomization Bridge -/

/-- **Bridge 3 (`williams_ikw_nw_and_targeted_derand_bridge`):**
Connects quantified derandomization to the full algorithmic-method and hardness-versus-randomness
stack:
1. `CAPPAlgorithm` unconditionally implies `QuantifiedDerand` for `3 * B n < 2 ^ n`;
2. `ikw_easy_witness_dichotomy` and `williams_faster_sat_implies_circuit_lower_bound`;
3. `AdmitsSymPlusBatchSAT` (`WilliamsACC0Bridge`) witness-existence interface;
4. `nw_distinguisher_yields_small_circuit` (`HardnessVsRandomnessNW`);
5. `TargetedHSG`, `TargetedPRG`, and `ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p`
   (`ChenTell21TargetedHSGBootstrapCore`). -/
theorem williams_ikw_nw_and_targeted_derand_bridge :
    (∀ (B : Nat → Nat), CAPPAlgorithm → (∀ n, 1 ≤ n → 3 * B n < 2 ^ n) →
      Nonempty (QuantifiedDerand
        (fun n (C : OracleCircuit.Circuit) => C.WellFormed ∧ C.varCount = n)
        evalPure B (fun _ => 1))) ∧
    (∀ (V : SuccinctTableVerifier) (S : Nat → Nat),
      (∃ x : Word, (∃ W : Word, AcceptsTable V x W = true) ∧
        ∀ C : OracleCircuit.Circuit,
          C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
            AcceptsTable V x (ConstructiveKarpLipton.circuitTable x.length C) = false) ∨
      (∀ x : Word, (∃ W : Word, AcceptsTable V x W = true) ↔
        ∃ xs ∈ ConstructiveKarpLipton.wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
          OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
          ∀ q ∈ wordsOfLen x.length, V.check x q (evalPure C) = true)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    (∀ {D_bound splitK M_bound T_compile : Nat → Nat},
      AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile → ∀ n, splitK n ≤ n) ∧
    (∀ {m d ℓ a invEps : Nat} (_hm : 1 ≤ m)
      {S : Fin m → Finset (Fin d)} (_hDes : IsNWDesign m d ℓ a S)
      (f : (Fin ℓ → Bool) → Bool) {D : B2Circuit},
        D.WellFormed → D.varCount = m →
        DistinguishesWithInvAdv d m (nwGen S f) (evalB2Fin D) invEps →
        ∃ C : B2Circuit,
          C.WellFormed ∧ C.varCount = ℓ ∧ C.size ≤ D.size + 3 * m * 2 ^ a ∧
          (invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤
            2 * (invEps * m) * agreeCount ℓ (evalB2Fin C) f) ∧
    (∀ {randLen : Nat → Nat} (H : TargetedHSG randLen),
      ∀ x r, r ∈ H.gen x → r.length = randLen x.length) ∧
    (∀ {randLen : Nat → Nat} (G : TargetedPRG randLen), ∀ x, 1 ≤ (G.gen x).length) ∧
    (∀ {evalM : Nat → Word → Option Bool} {f : Word → Bool}
      (sys : CT21UniformBootstrapSystem evalM f) (_hAA : AlmostAllInputsHard evalM f)
      {P : PromiseProblem} (V : PromiseBPPVerifier P),
        (∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length → TPRGFoolsInstance (sys.genFor V) V.ver x) ∧
        (∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false))) :=
  ⟨fun _ A hB => ⟨cappAlgorithm_implies_quantifiedDerand A hB⟩,
   ikw_easy_witness_dichotomy,
   fun H => williams_faster_sat_implies_circuit_lower_bound H,
   fun h => h.splitK_le,
   nw_distinguisher_yields_small_circuit,
   fun H => H.mem_len,
   fun G => G.nonempty,
   ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p⟩

/-! ## Section 4: `Tell '19` Modular-Polynomial Threshold & Natural-Proofs Bypass Bridge -/

/-- **Bridge 4 (`tell19_natural_proofs_bypass_bridge`):**
Combines Tell's (2019) `𝔽₂`-polynomial `2^(n-d)` threshold, `leadMonomial6_deg2_sharpness`, and
depth-4 `AC⁰[⊕]` quantified derandomization with `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
`Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf`, and
`tell18_bypasses_rr97_via_ikw`. -/
theorem tell19_natural_proofs_bypass_bridge :
    (∀ {n : Nat} (P : GF2Poly n), P.isZero = false →
      2 ^ (n - P.deg) ≤ acceptCountWord n P.eval) ∧
    ((leadMonomial 6 2).deg = 2 ∧
      acceptCountWord 6 (leadMonomial 6 2).eval = 16 ∧
      (leadMonomial 6 2).eval (List.replicate 6 false) = false) ∧
    (∀ {s B k d_p T : Nat → Nat}, Tell19Depth4Reducer s B k d_p T →
      Nonempty (QuantifiedDerand (Depth4AC0XorClass s) AC0XorCircuit.eval B T)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ {A k : Nat} {invDenom : Nat → Nat}, TC0Depth3PRF A k invDenom →
      ∀ P : TruthTableProperty,
        (¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstDepth3TC0 P A k)) ∧
        (∀ d : Nat, 3 ≤ d →
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstTC0 P d A k))) ∧
    (∀ {A_prf k_prf : Nat} {invDenom : Nat → Nat} (_F : TC0Depth3PRF A_prf k_prf invDenom)
      {sys : WilliamsComplexitySystem}
      {d A c wExp d' A' wExp' : Nat} {B N r T_Q S D_bound T_fast : Nat → Nat}
      (_L : Tell18PolyWireToSuperlinearLift d A c wExp d' A' wExp' B N r)
      (_Q : QuantifiedDerand (HasTell18SuperlinearWires d' A' wExp') TC0Circuit.eval B T_Q)
      (_W : Tell18QuantifiedToWilliamsBridge sys d A c wExp (fun m => T_Q (N m)) S D_bound T_fast),
      (∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧
            UsefulAgainstDepth3TC0 P A_prf k_prf) ∧
        ∀ d_t : Nat, 3 ≤ d_t →
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧
              UsefulAgainstTC0 P d_t A_prf k_prf)) ∧
      (¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S))) :=
  ⟨fun P hnz => gf2Poly_nonzero_acceptCount_ge P hnz,
   leadMonomial6_deg2_sharpness,
   fun R => ⟨tell19_depth4_ac0_xor_quantified_derand R⟩,
   razborov_rudich_natural_proofs_barrier,
   fun F P => ⟨(no_natural_proof_against_depth3_tc0_under_prf F P).1,
     (no_natural_proof_against_depth3_tc0_under_prf F P).2.1⟩,
   tell18_bypasses_rr97_via_ikw⟩

/-! ## Section 5: Peano-Free Core Synthesis & Peano-Isolated Grand-Barrier Capstone -/

/-- **Peano-Free Core Synthesis (`quantified_derand_core_synthesis`):**
Packages the unconditional quantified-derandomization witnesses, `MAJ_21` amplification,
`𝔽₂`-polynomial density threshold, `PARITY ∈ TC⁰ \ AC⁰[3]`, `IKW` / Williams lower-bound bridge,
natural-proofs barrier against depth-3 `TC⁰`, and the constructive Karp–Lipton diagonal separation
from `GrandBarrierSynthesis`, with **zero** Peano consistency assumption. -/
theorem quantified_derand_core_synthesis :
    (∀ {n B : Nat}, 1 ≤ n → B < 2 ^ (n - 1) → ∀ f : Word → Bool,
      ¬ (HasAtMostBRejects n B f ∧ HasAtMostBAccepts n B f)) ∧
    (acceptCountWord 6 parityWord = 32 ∧ rejectCountWord 6 parityWord = 32) ∧
    (majErrTailNum 21 1 2 = 582881971 ∧
      3 ^ 21 = 10460353203 ∧
      557 * 3 ^ 21 ≤ 10000 * majErrTailNum 21 1 2 ∧
      10000 * majErrTailNum 21 1 2 < 558 * 3 ^ 21) ∧
    ((leadMonomial 6 2).deg = 2 ∧
      acceptCountWord 6 (leadMonomial 6 2).eval = 16 ∧
      (leadMonomial 6 2).eval (List.replicate 6 false) = false) ∧
    (InTC0 parityWord ∧ ¬ InAC0_3 parityWord) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fun hn hB f => quantified_promise_disjoint hn hB f,
   parity6_acceptCount_eq_32,
   maj21_capp_amplification_witness,
   leadMonomial6_deg2_sharpness,
   ⟨parity_in_TC0, parity_not_in_AC0_3⟩,
   fun H => williams_faster_sat_implies_circuit_lower_bound H,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Peano-Isolated Grand-Barrier Bridge (`quantified_derand_grand_barrier_bridge`):**
Connects the quantified-derandomization and `NEXP ⊄ TC⁰` bridge to `GrandBarrierSynthesis`'s
seven-way `¬InP satWord` equivalence and Peano unprovability conjunct.
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is strictly isolated here and in
`quantified_derand_lower_bound_atlas`. -/
theorem quantified_derand_grand_barrier_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((¬ SATCertificate.InP SATCertificate.satWord) ↔
      (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) :=
  ⟨seven_way_not_inP_satWord_equivalence.1,
   four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩

/-- **Unified Atlas Capstone (`quantified_derand_lower_bound_atlas`):**
Unites the Peano-free quantified-derandomization core synthesis (`quantified_derand_core_synthesis`)
with the Peano-isolated grand-barrier bridge (`quantified_derand_grand_barrier_bridge`).

**Honest scope boundary:** unconditional `NEXP ⊄ TC⁰`, unconditional `promise-BPP = promise-P`, and
polynomial-size `TC⁰` quantified derandomization remain open. -/
theorem quantified_derand_lower_bound_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n B : Nat}, 1 ≤ n → B < 2 ^ (n - 1) → ∀ f : Word → Bool,
        ¬ (HasAtMostBRejects n B f ∧ HasAtMostBAccepts n B f)) ∧
      (acceptCountWord 6 parityWord = 32 ∧ rejectCountWord 6 parityWord = 32) ∧
      (majErrTailNum 21 1 2 = 582881971 ∧
        3 ^ 21 = 10460353203 ∧
        557 * 3 ^ 21 ≤ 10000 * majErrTailNum 21 1 2 ∧
        10000 * majErrTailNum 21 1 2 < 558 * 3 ^ 21) ∧
      ((leadMonomial 6 2).deg = 2 ∧
        acceptCountWord 6 (leadMonomial 6 2).eval = 16 ∧
        (leadMonomial 6 2).eval (List.replicate 6 false) = false) ∧
      (InTC0 parityWord ∧ ¬ InAC0_3 parityWord) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) ∧
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨quantified_derand_core_synthesis, quantified_derand_grand_barrier_bridge⟩

end PNP.QuantifiedDerandLowerBoundAtlas
