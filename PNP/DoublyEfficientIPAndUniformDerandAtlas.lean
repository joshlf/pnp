/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RRRConstantRoundSpaceIPCore
import PNP.KRRNoSignalingPolytopeDelegationCore
import PNP.ChenTell21TargetedHSGBootstrapCore
import PNP.InteractiveAlternationFL93Atlas
import PNP.EasyWitnessWilliamsBridge
import PNP.TC0BootstrappingChenTell19Atlas
import PNP.PichWitnessingAndIEFTransfersCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Doubly-Efficient Constant-Round `IP`, No-Signaling `MIP^{NS}`, & Uniform `THSG` Atlas

This capstone atlas synthesizes the three core formalizations of constant-round doubly-efficient
interactive proofs (`RRR '16` / `CHKX '26`), no-signaling `MIP^{NS} = EXP` polytopes (`KRR '14`),
and uniform non-black-box Targeted Hitting-Set Generators (`CT '21`):
- `PNP.RRRConstantRoundSpaceIPCore` (`O(1)`-round public-coin IP composition for
  `DTIME(T) ∩ DSPACE(S)` with `S ≤ n^σ`, `Õ(n) + poly(S) · T^δ` verifier, and `CHKX '26`
  `DSPACE(poly) ∩ DTIME(n^{O(log n)})` advantage);
- `PNP.KRRNoSignalingPolytopeDelegationCore` (`k`-prover linear-programming no-signaling polytope,
  subset-conditioning closure, Farkas LP duality, `2 × 2` CHSH `3/4 < 17/20 < ω* < 1`
  separation, and `1`-round subexponential-PIR guard);
- `PNP.ChenTell21TargetedHSGBootstrapCore` (`𝔽_{17}` and general Lagrange reconstruction,
  Reed–Solomon line self-correction, uniform `GKR` candidate filtering, `AlmostAllInputsHard`
  → worst-case `promise-BPP = promise-P`, and standard worst-case insufficiency guard);

and connects them across six live published modules in the repository:
`PNP.InteractiveAlternationFL93Atlas`, `PNP.EasyWitnessWilliamsBridge`,
`PNP.TC0BootstrappingChenTell19Atlas`, `PNP.PichWitnessingAndIEFTransfersCore`,
`PNP.NaturalProofsBarrier`, and `PNP.GrandBarrierSynthesis`.

Prior art credited: `https://github.com/cslib-community/cslib-frontier` (`Interactive/GKR/*`,
`SanthanamWilliams.lean`).

## Honest Scope Notes

- All constant-round curve-composition soundness bounds (`rrrCompPred_soundness`), `KRR`
  subset-conditioning (`condStrategy_isNoSignaling`), Farkas LP duality (`noSignalingDual_sound`),
  CHSH classical/Tsirelson/no-signaling polytope separations, `𝔽_p` unique decoding, `GKR`
  uniform layer induction (`ct21_gkr_uniform_layer_induction`), and `CT '21` almost-all-inputs
  derandomization (`ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p`) are proved
  unconditionally under Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`, with
  `decide` witnesses choice-free in `[propext, Quot.sound]`).
- Full Turing-machine-to-arithmetic-circuit compilations and cryptographic subexponential PIR are
  captured cleanly via explicit named interfaces (`RRRCurveSystem`, `CHKX26RegimeSpec`,
  `KRR1RoundPIRProtocol`, `CT21UniformBootstrapSystem`) without custom axioms.
- Strictly preserves the scope guards: `RRR '16` requires `S ≤ n^σ`, `KRR '14` `1`-round
  delegation requires subexponential PIR, and `CT '21` worst-case `promise-BPP = promise-P`
  requires **almost-all-inputs** uniform hardness.
-/

set_option autoImplicit false

namespace PNP.DoublyEfficientIPAndUniformDerandAtlas

open PNP.RRRConstantRoundSpaceIPCore
open PNP.KRRNoSignalingPolytopeDelegationCore
open PNP.ChenTell21TargetedHSGBootstrapCore
open PNP.InteractiveAlternationFL93Atlas
open PNP.EasyWitnessWilliamsBridge
open PNP.TC0BootstrappingChenTell19Atlas
open PNP.PichWitnessingAndIEFTransfersCore
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Bridge 1 (`InteractiveAlternationFL93Atlas`) — Round & Polytope Ladder -/

/-- **Bridge 1 (`bridge_fl93_to_rrr_and_krr_round_ladder`):**
Unifies the interactive-proof round and delegation hierarchy across `FL93`, `RRR '16`, `CHKX '26`,
and `KRR '14`:
1. **`FL93` (`PNP.InteractiveAlternationFL93Atlas`):** `ATISP(T, S)` embeds into `T · (2m + 1)`-round
   public-coin `IP(poly(T, S), O(S + log T))` (`NC^k` in `3c(logLen n)^k` rounds; concrete `ZMod 61`
   witness in `10` rounds with soundness `≤ 20/61 < 1/3`; exponential `2^k` blowup without
   linearization).
2. **`RRR '16` & `CHKX '26` (`PNP.RRRConstantRoundSpaceIPCore`):** `RRRCurveSystem` upgrades the
   same `PublicCoinIP_Perfect` model to **`depth` (`O(1)`) rounds** independent of `(n, S, T)` via
   `curveMap` composition (`rrr_constant_round_ip_perfect`), strictly beating `GKR` `Ω(d log S)`
   rounds (`rrr_beats_gkr_rounds`) under the mandatory `S ≤ n^σ` guard (`rrr_space_threshold_guard`),
   while `CHKX '26` extends `poly(n)` verification to `DSPACE(poly) ∩ DTIME(n^{O(log n)})`
   (`chkx26_beats_fixed_delta_rrr`).
3. **`KRR '14` (`PNP.KRRNoSignalingPolytopeDelegationCore`):** Trades single-prover `IP` for
   `k = polylog(T)`-prover no-signaling `MIP^{NS}` (`nsLPVariables k Q A ≤ 2^{k(bQ + bA)}` in `EXP`),
   governed by Farkas LP duality (`noSignalingDual_sound`), `CHSH` separation
   `3/4 < 17/20 < 1` (`chsh_polytope_strict_hierarchy`), and `1`-round subexponential-PIR scope
   (`krr_one_round_requires_subexp_pir`). -/
theorem bridge_fl93_to_rrr_and_krr_round_ladder :
    -- (1) `FL93` `ATISP ⊆ IP`, concrete `ZMod 61` witness (`10` rounds), & degree-blowup necessity:
    ((∀ {L : FL93PublicCoinInteractiveCore.BoolLang} {T S : Nat → Nat},
        FL93PublicCoinInteractiveCore.InATISP L T S →
        ∃ p : Nat → Nat,
          let b : Nat → Nat := fun n => FL93InteractiveAlternationTheorem.fl93BlockBits (T n)
          let B : Nat → Nat := fun n => 2 ^ b n
          let m : Nat → Nat := fun n => FL93InteractiveAlternationTheorem.fl93BlockDim (T n) (S n)
          (∀ n, Nat.Prime (p n) ∧
            p n ≤ 2 * max 2 (max (B n) (15 * T n * m n * (B n - 1)))) ∧
          FL93PublicCoinInteractiveCore.InPublicCoinIP_Perfect L
            (fun n => FL93IPToAlternatingSimCore.fl93VerifierTime (T n) (m n) (B n) (p n))
            (fun n => FL93IPToAlternatingSimCore.fl93VerifierSpace (T n) (m n) (p n))
            (fun n => T n * (2 * m n + 1))) ∧
      (letI : Fact (Nat.Prime 61) := ⟨FL93InteractiveAlternationTheorem.prime_61⟩;
        (FL93IPToAlternatingSimCore.fl93ArithVerifier
          (FL93InteractiveAlternationTheorem.concreteAltCircuit true) 61).rounds = 10 ∧
        FL93PublicCoinInteractiveCore.optProverProb
          (FL93IPToAlternatingSimCore.fl93ArithVerifier
            (FL93InteractiveAlternationTheorem.concreteAltCircuit true) 61) = 1 ∧
        FL93PublicCoinInteractiveCore.optProverProb
          (FL93IPToAlternatingSimCore.fl93ArithVerifier
            (FL93InteractiveAlternationTheorem.concreteAltCircuit false) 61) ≤ (20 / 61 : ℚ) ∧
        ((20 / 61 : ℚ) < 1 / 3)) ∧
      (∀ (p : Nat) [Fact (Nat.Prime p)],
        (∀ k : Nat, (FL93InteractiveAlternationTheorem.unlinearizedPoly (ZMod p) k).natDegree = 2 ^ k) ∧
        (∃ k : Nat, k = Nat.clog 2 p ∧
          p ≤ (FL93InteractiveAlternationTheorem.unlinearizedPoly (ZMod p) k).natDegree))) ∧
    -- (2) `RRR '16` `O(1)`-round `PublicCoinIP_Perfect`, `GKR` separation, `S ≤ n^σ` & `CHKX '26`:
    ((∀ {L : FL93PublicCoinInteractiveCore.BoolLang} {depth : Nat} (b m B : Nat → Nat)
          (sys : (n : Nat) → (Fin n → Bool) → (p : Nat) → [Fact (Nat.Prime p)] →
            RRRCurveSystem p (B n) (b n) (m n) depth)
          (rootPt : (n : Nat) → (Fin n → Bool) → (p : Nat) → Fin (m n) → ZMod p),
        (∀ (n : Nat) (x : Fin n → Bool) (p : Nat) [Fact (Nat.Prime p)],
          FL93IPToAlternatingSimCore.lde p (B n) ((sys n x p).valAt depth) (rootPt n x p) = 1 ↔ L n x) →
        ∃ (p : Nat → Nat) (T_ip S_ip : Nat → Nat),
          (∀ n, Nat.Prime (p n) ∧
            3 * depth * rrrCurveDeg (b n) (m n) (B n) < p n ∧
            p n ≤ 2 * max 2 (max (max (b n) (B n)) (3 * depth * rrrCurveDeg (b n) (m n) (B n)))) ∧
          FL93PublicCoinInteractiveCore.InPublicCoinIP_Perfect L T_ip S_ip (fun _ => depth)) ∧
      (∀ depth d S : Nat, 2 ≤ S → depth < d → rrrRounds depth < gkrRounds d S) ∧
      (∀ (R : CHKX26RegimeSpec) (δ_num δ_den : Nat), 1 ≤ δ_num → 1 ≤ δ_den →
        ∃ n₀ : Nat, ∀ n ≥ n₀,
          (n + 2) ^ R.verifierExp <
            (n + 2) ^ (R.timeLogCoeff * δ_num * (Nat.clog 2 (n + 2) + 1) / δ_den))) ∧
    -- (3) `KRR '14` LP polytope, conditioning closure, CHSH hierarchy & 1-round PIR guard:
    ((∀ {k Q A : Nat} {G : MIPGame k Q A} {bound : ℚ},
        NoSignalingDualCert G bound →
        ∀ {ν : NonLocalStrategy k Q A}, IsNoSignaling ν → gameValue G ν ≤ bound) ∧
      (IsNoSignaling chshPRBox ∧
        gameValue chshGame chshPRBox = 1 ∧
        ((3 / 4 : ℚ) < gameValue chshGame chshQuantumApprox ∧
          gameValue chshGame chshQuantumApprox < gameValue chshGame chshPRBox) ∧
        (¬ ∃ M : ClassicalMixture 2 2 2, M.toStrategy.probs = chshPRBox.probs)) ∧
      (∀ {L : FL93PublicCoinInteractiveCore.BoolLang} {T : Nat → Nat}
          (P : KRR1RoundPIRProtocol L T),
        (∀ d c : Nat, ∃ sec₀ : Nat, ∀ sec ≥ sec₀, c * (sec + 2) ^ d < P.pir.advDenom sec) ∧
        (∀ (Q A : Nat) (ν : NonLocalStrategy 1 Q A), IsNoSignaling ν →
          ∀ q₁ q₂ : Fin 1 → Fin Q, q₁ 0 = q₂ 0 → ∀ a : Fin 1 → Fin A,
            ν.probs q₁ a = ν.probs q₂ a))) :=
  ⟨⟨fl93_flagship_inclusions_pillar.2.2.1,
    fl93_witness_and_sharpness_pillar.1,
    fl93_witness_and_sharpness_pillar.2.2.2.2⟩,
   ⟨fun b m B sys rootPt hsc => rrr_constant_round_ip_perfect b m B sys rootPt hsc,
    rrr_beats_gkr_rounds,
    chkx26_beats_fixed_delta_rrr⟩,
   ⟨fun cert _ hNS => noSignalingDual_sound cert hNS,
    chsh_polytope_strict_hierarchy,
    fun P => krr_one_round_requires_subexp_pir P⟩⟩

/-! ## Section 2: Bridge 2 (`EasyWitnessWilliamsBridge`) — Non-Uniform `IKW02` vs. Uniform `CT '21` -/

/-- **Bridge 2 (`bridge_ikw_easy_witness_vs_ct21_uniform_thsg`):**
Contrasts global non-uniform easy-witness / `CAPP` derandomization (`IKW02` / `Williams`) in
`PNP.EasyWitnessWilliamsBridge` against instance-wise uniform `CT '21` `THSG` bootstrapping in
`PNP.ChenTell21TargetedHSGBootstrapCore`:
1. **`IKW02` & `Williams` (`EasyWitnessWilliamsBridge`):** `ikw_easy_witness_dichotomy` either gives
   a slice witness outside `S(|x|)`-bit circuits or collapses `2^n`-bit witness search to `P/poly`
   advice; `hard_table_verifier_forces_no_easy_witness` unconditionally refutes `HasEasyWitnesses`;
   and `williams_faster_sat_implies_circuit_lower_bound` + `capp_decides_gap_circuitSAT` extract
   circuit lower bounds via `1/6`-error `CAPP`.
2. **`CT '21` (`ChenTell21TargetedHSGBootstrapCore`):** Instance-wise `TargetedPRG` uses the exact
   same `1/6` additive `CAPP` gap (`tprg_derandomizes_promise_bpp`), but replaces `P/poly` advice
   with uniform `GKR` layer candidate filtering (`ct21_gkr_uniform_layer_induction`), deriving
   worst-case `promise-BPP = promise-P` uniformly from `AlmostAllInputsHard`
   (`ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p`) while strictly enforcing the
   almost-all-inputs guard (`ct21_worst_case_hardness_insufficient`). -/
theorem bridge_ikw_easy_witness_vs_ct21_uniform_thsg :
    -- (1) `IKW02` dichotomy & Williams `CAPP`/faster-SAT diagonal contradiction:
    ((∀ (V : SuccinctTableVerifier) (S : Nat → Nat),
        (∃ x : PNP.OracleCircuit.Word, (∃ W : PNP.OracleCircuit.Word, AcceptsTable V x W = true) ∧
          ∀ C : PNP.OracleCircuit.Circuit,
            C.WellFormed → C.varCount = x.length → (PNP.OracleCircuit.encode C).length ≤ S x.length →
              AcceptsTable V x (PNP.ConstructiveKarpLipton.circuitTable x.length C) = false) ∨
        (∀ x : PNP.OracleCircuit.Word, (∃ W : PNP.OracleCircuit.Word, AcceptsTable V x W = true) ↔
          ∃ xs ∈ PNP.ConstructiveKarpLipton.wordsUpTo (S x.length),
            ∃ C : PNP.OracleCircuit.Circuit,
              PNP.OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
              ∀ q ∈ PNP.ConstructiveKarpLipton.wordsOfLen x.length,
                V.check x q (PNP.ConstructiveKarpLipton.evalPure C) = true)) ∧
      (∀ (S : Nat → Nat), (∃ n : Nat, S n + 1 ≤ 2 ^ n) →
        ¬HasEasyWitnesses (hardTableVerifier S) S) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) ∧
    -- (2) `CT '21` uniform `GKR` advice elimination & `AlmostAllInputsHard → promise-BPP = promise-P`:
    ((∀ {x : PNP.OracleCircuit.Word} {M : LayeredCircuitModel x} (V : GKRLayerVerifier M)
          (cands : (i : Nat) → V.Oracle → List V.Oracle),
        (∀ (i : Nat) (prev : V.Oracle), i < M.depth →
          V.evalOracle prev = M.layerTable i →
          ∃ cand ∈ cands i prev, V.evalOracle cand = M.layerTable (i + 1)) →
        ∃ root : V.Oracle,
          gkrWalkLayers V cands M.depth = some root ∧
          ((V.evalOracle root (fun _ => ⟨0, M.gridBase_pos⟩) = 1) ↔ M.outputVal = true)) ∧
      (∀ {evalM : Nat → PNP.OracleCircuit.Word → Option Bool} {f : PNP.OracleCircuit.Word → Bool}
          (sys : CT21UniformBootstrapSystem evalM f),
        AlmostAllInputsHard evalM f →
        ∀ {P : PromiseProblem} (V : PromiseBPPVerifier P),
          (∃ n₀ : Nat, ∀ x : PNP.OracleCircuit.Word,
            n₀ ≤ x.length → TPRGFoolsInstance (sys.genFor V) V.ver x) ∧
          (∃ D : PNP.OracleCircuit.Word → Bool, ∀ x : PNP.OracleCircuit.Word,
            (P.yes x → D x = true) ∧ (P.no x → D x = false))) ∧
      (WorstCaseHard alwaysFalseSolver oddLenIndicator ∧
        ¬ AlmostAllInputsHard alwaysFalseSolver oddLenIndicator)) :=
  ⟨⟨ikw_easy_witness_dichotomy,
    hard_table_verifier_forces_no_easy_witness,
    williams_faster_sat_implies_circuit_lower_bound⟩,
   ⟨fun V cands hCov => ct21_gkr_uniform_recovers_output V cands hCov,
    fun sys hAA _ V => ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p sys hAA V,
    ⟨ct21_worst_case_hardness_insufficient.1, ct21_worst_case_hardness_insufficient.2.1⟩⟩⟩

/-! ## Section 3: Bridge 3 (`TC0BootstrappingChenTell19Atlas`) — `CT '19` vs. `CT '21` -/

/-- **Bridge 3 (`bridge_ct19_tc0_bootstrapping_vs_ct21_thsg`):**
Unites the two Chen–Tell bootstrapping paradigms built atop `PNP.HardnessVsRandomnessNW.polyNWDesign`:
1. **Chen–Tell (`2019`, `TC0BootstrappingChenTell19Atlas`):** Constant-depth `TC⁰` bootstrapping of
   `wordProblemS5Word` (`NC¹ ⊄ TC⁰` from `SuperReciprocalTC0LB`, `IPS97` vs. `AK10` sharpness) and
   low-depth `TC⁰` `NW`-PRG `CAPP` derandomization (`CT19NWPRGAndNEXPBridgePillar`).
2. **Chen–Tell (`2021`, `ChenTell21TargetedHSGBootstrapCore`):** Polynomial (`n^2`) depth `P`-uniform
   `GKR` arithmetization + `polyNWDesign` distinguisher reconstruction
   (`targeted_nw_distinguisher_reconstructs`), unique `𝔽_p` decoding
   (`unique_decoding_of_error_lt_half_gap`), and uniform worst-case `promise-BPP = promise-P` via
   `TargetedHSG` / `TargetedPRG`. -/
theorem bridge_ct19_tc0_bootstrapping_vs_ct21_thsg :
    -- (1) `CT '19` depth-tracked `TC⁰` bootstrapping, `NC¹ ⊄ TC⁰`, & `NW`-`TC⁰`-`CAPP`:
    (CT19DepthTrackedBootstrappingPillar ∧
      CT19ContrapositiveSeparationPillar ∧
      CT19NWPRGAndNEXPBridgePillar ∧
      CT19SharpnessFrontierPillar) ∧
    -- (2) `CT '21` targeted `polyNWDesign` reconstruction & `𝔽_p` unique line decoding:
    ((∀ {q ℓ a invEps : Nat} (hprime : Nat.Prime q) (hq : ℓ ≤ q)
          (f_x : (Fin ℓ → Bool) → Bool) {D : PNP.NearMaxCircuitAndLinearBounds.B2Circuit},
        D.WellFormed → D.varCount = q ^ (a + 1) →
        PNP.HardnessVsRandomnessNW.DistinguishesWithInvAdv (q ^ 2) (q ^ (a + 1))
          (PNP.HardnessVsRandomnessNW.nwGen
            (PNP.HardnessVsRandomnessNW.polyNWDesign q ℓ a hq hprime.pos) f_x)
          (PNP.HardnessVsRandomnessNW.evalB2Fin D) invEps →
        ∃ C : PNP.NearMaxCircuitAndLinearBounds.B2Circuit,
          C.WellFormed ∧ C.varCount = ℓ ∧ C.size ≤ D.size + 3 * q ^ (a + 1) * 2 ^ a ∧
          (invEps * q ^ (a + 1)) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤
            2 * (invEps * q ^ (a + 1)) *
              PNP.HardnessVsRandomnessNW.agreeCount ℓ
                (PNP.HardnessVsRandomnessNW.evalB2Fin C) f_x) ∧
      (∀ {p d e : Nat} [Fact (Nat.Prime p)] (oracle : ZMod p → ZMod p)
          {P₁ P₂ : Polynomial (ZMod p)},
        P₁.natDegree ≤ d → P₂.natDegree ≤ d →
        (Finset.univ.filter (fun α : ZMod p => oracle α ≠ P₁.eval α)).card ≤ e →
        (Finset.univ.filter (fun α : ZMod p => oracle α ≠ P₂.eval α)).card ≤ e →
        2 * e + d < p → P₁ = P₂) ∧
      (∀ {P : PromiseProblem} (V : PromiseRPVerifier P) (G : TargetedHSG V.randLen),
        (∀ x, P.yes x → THSGHitsDense G V.ver x) →
        ∀ x, (P.yes x → (G.gen x).any (V.ver x) = true) ∧
          (P.no x → (G.gen x).any (V.ver x) = false))) :=
  ⟨⟨ct19_depth_tracked_bootstrapping_pillar,
    ct19_contrapositive_separation_pillar,
    ct19_nw_prg_and_nexp_bridge_pillar,
    ct19_sharpness_frontier_pillar⟩,
   ⟨targeted_nw_distinguisher_reconstructs,
    unique_decoding_of_error_lt_half_gap,
    fun V G hHit => thsg_derandomizes_promise_rp V G hHit⟩⟩

/-! ## Section 4: Bridge 4 (`PichWitnessingAndIEFTransfersCore`) — Sum-Check, `iEF` & Delegation -/

/-- **Bridge 4 (`bridge_pich_akps_ief_sumcheck_and_deip`):**
Connects interactive sum-check arithmetization across proof complexity (`AKPS` `iEF` and Pich's
`wk_n(f)` self-provability in `PNP.PichWitnessingAndIEFTransfersCore`) and doubly-efficient
delegation (`RRR '16` `bAryTreeSumSystem` and `KRR '14` subset conditioning):
1. **`AKPS` & Pich (`PichWitnessingAndIEFTransfersCore`):** Exact modular sum-check completeness
   and tree soundness (`sumCheck_completeness`, `sumCheck_tree_soundness`), `iEF` soundness
   (`iefProof_sound`), and transfers from super-polynomial `iEF` lower bounds to `#P ⊄ FP/poly`
   and `PSPACE ⊄ P/poly` (`pich_akps_ief_sumcheck_transfers`).
2. **`RRR '16` & `KRR '14`:** Constant-depth `B ^ depth`-leaf sum verification via `curveMap`
   (`bAryTreeSumSystem_eval_grid` in `depth` rounds), exact `RRR` composition soundness
   (`rrrCompVerifier_completeness_and_soundness`), and `KRR '14` subset-conditioning preservation
   of no-signaling (`condStrategy_isNoSignaling`). -/
theorem bridge_pich_akps_ief_sumcheck_and_deip :
    -- (1) `AKPS` `iEF` sum-check completeness/soundness & `#P ⊄ FP/poly` / `PSPACE ⊄ P/poly` transfers:
    ((∀ {target : PropForm}, IEFProof target → IsTautology target) ∧
      (∀ (p : Nat) (P : BitWord → Nat) (r : BitWord),
        sumCheckVerify
          { modulus := p, claimedSum := hypercubeSumMod p r.length P,
            rounds := honestSumCheckRounds p P [] r } r (P r) = true) ∧
      (∀ (p n : Nat) (P S : BitWord → Nat),
        (∀ pfx : BitWord, pfx.length < n →
          (S (pfx ++ [false]) + S (pfx ++ [true])) % p = S pfx % p) →
        (∀ r : BitWord, r.length = n → S r % p = P r % p) →
        S [] % p = hypercubeSumMod p n P) ∧
      (IEFSumCheckCompiler → ∀ (F : CountingTautologyFamily),
        (∀ c k : Nat, ∃ x : BitWord, ∀ π : IEFProof (F.encodeClaim x),
          c * (x.length + 2) ^ k < π.implicitSize) →
        ¬ SharpPInFPPoly) ∧
      (∀ (Q : QBFTautologyFamily), IEFQBFCompiler Q →
        (∀ c k : Nat, ∃ φ : QBF 0, evalQBF Fin.elim0 φ = true ∧
          ∀ π : IEFProof (Q.encodeTaut φ), c * (φ.size + 2) ^ k < π.implicitSize) →
        ¬ PSPACEInPPoly Q.encodeWord)) ∧
    -- (2) `RRR '16` `B ^ depth`-leaf constant-round sum-check & `KRR '14` conditioning closure:
    ((∀ {p B depth : Nat} [Fact (Nat.Prime p)] (hB : 0 < B) (hBp : B ≤ p)
          (leafVal : (Fin depth → Fin B) → ZMod p) (u : Fin depth → Fin B),
        FL93PublicCoinInteractiveCore.optProverProb
          (rrrCompVerifier (bAryTreeSumSystem hB hBp leafVal)
            (FL93IPToAlternatingSimCore.gridEmbed u)
            (treeSumValAt leafVal depth u)) = 1 ∧
        ∀ badClaim : ZMod p, badClaim ≠ treeSumValAt leafVal depth u →
          FL93PublicCoinInteractiveCore.optProverProb
            (rrrCompVerifier (bAryTreeSumSystem hB hBp leafVal)
              (FL93IPToAlternatingSimCore.gridEmbed u) badClaim) ≤
            ((depth * rrrCurveDeg B depth B : Nat) : ℚ) / (p : ℚ)) ∧
      (∀ {r k Q A : Nat} (ν : NonLocalStrategy (r + k) Q A) (hNS : IsNoSignaling ν)
          (qS : Fin r → Fin Q) (aS : Fin r → Fin A) (qDef : Fin k → Fin Q) (aDef : Fin k → Fin A)
          (hpS : 0 < marginal ν (prefixFinset r k) (concatFin qS qDef) (concatFin aS aDef)),
        IsNoSignaling (condStrategy ν hNS qS aS qDef aDef hpS))) :=
  ⟨⟨pich_akps_ief_sumcheck_transfers.2.2.1.1,
    pich_akps_ief_sumcheck_transfers.2.2.1.2.1,
    pich_akps_ief_sumcheck_transfers.2.2.1.2.2,
    pich_akps_ief_sumcheck_transfers.2.2.2.1,
    pich_akps_ief_sumcheck_transfers.2.2.2.2⟩,
   ⟨fun hB hBp lv u =>
      ⟨(bAryTreeSumSystem_eval_grid hB hBp lv u).2.1,
       (bAryTreeSumSystem_eval_grid hB hBp lv u).2.2⟩,
    fun ν hNS qS aS qDef aDef hpS => condStrategy_isNoSignaling ν hNS qS aS qDef aDef hpS⟩⟩

/-! ## Section 5: Bridge 5 (`NaturalProofsBarrier` & `GrandBarrierSynthesis`) — Barrier Context -/

/-- **Bridge 5 (`bridge_natural_proofs_and_grand_barriers_peano_free`, Peano-free):**
Situates `CT '21` uniform `THSG` bootstrapping, `RRR '16` constant-round delegation, and `KRR '14`
no-signaling polytopes alongside the Peano-free Razborov–Rudich natural-proofs barrier and
constructive escape routes from `PNP.NaturalProofsBarrier`, `PNP.EasyWitnessWilliamsBridge`, and
`PNP.GrandBarrierSynthesis`:
1. **`NaturalProofsBarrier`:** `razborov_rudich_natural_proofs_barrier` blocks constructive,
   `LargeDensity`, useful properties against `PRFSecure` ensembles, while `CAPPAlgorithm` breaks
   sparse PRFs via `halfOnesProp` (`capp_breaks_sparse_prf_vs_dense`), and
   `firstHardTable_useful_yet_anti_large` + `compileTableauWord_non_extensional` evade natural
   proofs and relativization.
2. **`GrandBarrierSynthesis` (Peano-free core):** `unconditional_constructive_separations_choice_free`
   and `seven_way_not_inP_satWord_equivalence` certify unconditional choice-free circuit lower
   bounds alongside the `RRR` / `KRR` / `CT '21` scope-guarded theorems. -/
theorem bridge_natural_proofs_and_grand_barriers_peano_free :
    -- (1) Razborov–Rudich barrier, CAPP PRF distinguisher, & anti-large / non-extensional escapes:
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ (_A : CAPPAlgorithm) {S : Nat → Nat} (F : PRFEnsemble S),
        (∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Fin (F.seedCount n), acceptanceCount n (F.fn n s) = 0) →
        ConstructiveProperty halfOnesProp → ¬PRFSecure F (fun _ => 2)) ∧
      (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        UsefulAgainstBitSize (isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.OracleCircuit.Word) (m T : Nat) (w : PNP.OracleCircuit.Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.OracleCircuit.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
    -- (2) `GrandBarrierSynthesis` Peano-free constructive separation:
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) `RRR` space guard, `KRR` 3-prover singleton leak, & `CT '21` almost-all-inputs guard:
    ((∀ n S T T_delta k : Nat,
        (S ^ k * T_delta ≤ n + 2 →
          rrrVerifierBudget n S T_delta k ≤ (n + 2) * (Nat.clog 2 (n + 2) + 2)) ∧
        (T ≤ S ^ k → 1 ≤ T_delta → T ≤ rrrVerifierBudget n S T_delta k)) ∧
      (IsSingletonNoSignaling nu3SingletonLeak ∧ ¬ IsNoSignaling nu3SingletonLeak) ∧
      (WorstCaseHard alwaysFalseSolver oddLenIndicator ∧
        ¬ AlmostAllInputsHard alwaysFalseSolver oddLenIndicator)) :=
  ⟨⟨razborov_rudich_natural_proofs_barrier,
    fun A {_} F hSp hCons => (capp_breaks_sparse_prf_vs_dense A F hSp).2.2 hCons,
    fun S hS => ⟨(firstHardTable_useful_yet_anti_large S hS).1,
      (firstHardTable_useful_yet_anti_large S hS).2.1⟩,
    by
      obtain ⟨p₁, p₂, heq, _, hne⟩ := compileTableauWord_non_extensional
      exact ⟨p₁, p₂, heq, hne⟩⟩,
   unconditional_constructive_separations_choice_free.2.1,
   ⟨rrr_space_threshold_guard,
    threeProver_singleton_not_isNoSignaling,
    ⟨ct21_worst_case_hardness_insufficient.1, ct21_worst_case_hardness_insufficient.2.1⟩⟩⟩

/-! ## Section 6: Choice-Free `decide` Witness Suite & Master Atlas -/

/-- **Choice-Free `decide` Witness Suite (`deip_ct21_choice_free_witness_suite`):**
Combines all three choice-free `decide` witnesses across `RRR '16`, `KRR '14`, and `CT '21`
strictly in `[propext, Quot.sound]` without `Classical.choice`:
1. **`RRR '16` (`ZMod 23`):** `rrrRounds 2 = 2 < gkrRounds 10 1024 = 100`, `p = 23 > 12`,
   and `ZMod 23` curve agreement `2 / 23` (`List.finRange 23`).
2. **`KRR '14` (`CHSH` & `k = 3`):** scaled integer counts `120 < 136 < 160` out of `160`
   (`3/4 < 17/20 < 1`), Tsirelson `14^2 ≤ 8 * 5^2 < 20^2`, plus `k = 3` singleton-vs.-pair
   marginal discrepancy (`1 ≠ 0`).
3. **`CT '21` (`𝔽_{17}`):** exact `17/17` Lagrange reconstruction of `3t² + 5t + 7` vs. `2/17`
   cheating quadratic agreement (`4t² + 2t + 9`) over `List.finRange 17`. -/
theorem deip_ct21_choice_free_witness_suite :
    (rrrCurveDeg 2 2 2 = 2 ∧
      rrrRounds 2 < gkrRounds 10 1024 ∧
      3 * 2 * rrrCurveDeg 2 2 2 < 23 ∧
      ((List.finRange 23).filter fun i : Fin 23 =>
        let τ : ZMod 23 := (i.val : ZMod 23)
        decide ((rrrLineZMod23 5 11 τ) ^ 2 + 3 * τ * (τ - 1) = (rrrLineZMod23 5 11 τ) ^ 2)).length =
        2) ∧
    (chshDetWinCount 0 0 0 0 = 3 ∧
      chshSymmNum 17 0 = 136 ∧
      chshSymmNum 20 0 = 160 ∧
      (120 < 136 ∧ 136 < 160) ∧
      nu3MargPairZeroNum 0 = 1 ∧
      nu3MargPairZeroNum 1 = 0) ∧
    (((List.finRange 17).all fun i : Fin 17 =>
        let t : ZMod 17 := (i.val : ZMod 17)
        decide (reconQuad17 (evalQuad17 3 5 7 0) (evalQuad17 3 5 7 1) (evalQuad17 3 5 7 2) t =
          evalQuad17 3 5 7 t)) = true ∧
      ((List.finRange 17).filter fun i : Fin 17 =>
        let t : ZMod 17 := (i.val : ZMod 17)
        decide (evalQuad17 4 2 9 t = evalQuad17 3 5 7 t)).length = 2 ∧
      ((List.finRange 17).filter fun i : Fin 17 =>
        let t : ZMod 17 := (i.val : ZMod 17)
        decide (reconQuad17 (evalQuad17 3 5 7 0) (evalQuad17 3 5 7 1) (evalQuad17 3 5 7 2) t =
          evalQuad17 3 5 7 t)).length = 17) :=
  ⟨⟨rrr_concrete_witness_decide.1,
    rrr_concrete_witness_decide.2.2.2.1,
    rrr_concrete_witness_decide.2.2.2.2.1,
    rrr_concrete_witness_decide.2.2.2.2.2.2.2.2.2.2⟩,
   ⟨krr_chsh_polytope_decide_witness.2.1,
    krr_chsh_polytope_decide_witness.2.2.2.1,
    krr_chsh_polytope_decide_witness.2.2.2.2.1,
    krr_chsh_polytope_decide_witness.2.2.2.2.2.1,
    krr_chsh_polytope_decide_witness.2.2.2.2.2.2.2.2.1,
    krr_chsh_polytope_decide_witness.2.2.2.2.2.2.2.2.2.1⟩,
   f17_line_reconstruction_witness⟩

/-- **Unified Doubly-Efficient `IP`, No-Signaling `MIP^{NS}`, & Uniform `THSG` Atlas
(`doubly_efficient_ip_and_uniform_derand_atlas`, Peano-free):**
Unifies all five Peano-free cross-module bridges and the choice-free `decide` witness suite across
`RRR '16`, `CHKX '26`, `KRR '14`, `CT '21`, `FL93`, `IKW02`, `CT '19`, `Pich`/`AKPS` `iEF`,
`NaturalProofsBarrier`, and `GrandBarrierSynthesis`. -/
theorem doubly_efficient_ip_and_uniform_derand_atlas :
    -- Bridge 1 (`FL93` -> `RRR '16` / `CHKX '26` / `KRR '14`):
    ((∀ {L : FL93PublicCoinInteractiveCore.BoolLang} {depth : Nat} (b m B : Nat → Nat)
          (sys : (n : Nat) → (Fin n → Bool) → (p : Nat) → [Fact (Nat.Prime p)] →
            RRRCurveSystem p (B n) (b n) (m n) depth)
          (rootPt : (n : Nat) → (Fin n → Bool) → (p : Nat) → Fin (m n) → ZMod p),
        (∀ (n : Nat) (x : Fin n → Bool) (p : Nat) [Fact (Nat.Prime p)],
          FL93IPToAlternatingSimCore.lde p (B n) ((sys n x p).valAt depth) (rootPt n x p) = 1 ↔ L n x) →
        ∃ (p : Nat → Nat) (T_ip S_ip : Nat → Nat),
          (∀ n, Nat.Prime (p n) ∧
            3 * depth * rrrCurveDeg (b n) (m n) (B n) < p n ∧
            p n ≤ 2 * max 2 (max (max (b n) (B n)) (3 * depth * rrrCurveDeg (b n) (m n) (B n)))) ∧
          FL93PublicCoinInteractiveCore.InPublicCoinIP_Perfect L T_ip S_ip (fun _ => depth)) ∧
      (∀ depth d S : Nat, 2 ≤ S → depth < d → rrrRounds depth < gkrRounds d S) ∧
      (IsNoSignaling chshPRBox ∧
        gameValue chshGame chshPRBox = 1 ∧
        ((3 / 4 : ℚ) < gameValue chshGame chshQuantumApprox ∧
          gameValue chshGame chshQuantumApprox < gameValue chshGame chshPRBox) ∧
        (¬ ∃ M : ClassicalMixture 2 2 2, M.toStrategy.probs = chshPRBox.probs))) ∧
    -- Bridge 2 (`IKW02` / `Williams` vs. `CT '21` uniform `GKR` + `AlmostAllInputsHard`):
    ((∀ (S : Nat → Nat), (∃ n : Nat, S n + 1 ≤ 2 ^ n) →
        ¬HasEasyWitnesses (hardTableVerifier S) S) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
      (∀ {evalM : Nat → PNP.OracleCircuit.Word → Option Bool} {f : PNP.OracleCircuit.Word → Bool}
          (sys : CT21UniformBootstrapSystem evalM f),
        AlmostAllInputsHard evalM f →
        ∀ {P : PromiseProblem} (V : PromiseBPPVerifier P),
          (∃ n₀ : Nat, ∀ x : PNP.OracleCircuit.Word,
            n₀ ≤ x.length → TPRGFoolsInstance (sys.genFor V) V.ver x) ∧
          (∃ D : PNP.OracleCircuit.Word → Bool, ∀ x : PNP.OracleCircuit.Word,
            (P.yes x → D x = true) ∧ (P.no x → D x = false)))) ∧
    -- Bridge 3 (`CT '19` `TC⁰` bootstrapping vs. `CT '21` uniform `THSG`):
    (CT19DepthTrackedBootstrappingPillar ∧ CT19ContrapositiveSeparationPillar) ∧
    -- Bridge 4 (`Pich`/`AKPS` `iEF` sum-check & `KRR` conditioning):
    ((∀ {target : PropForm}, IEFProof target → IsTautology target) ∧
      (∀ {r k Q A : Nat} (ν : NonLocalStrategy (r + k) Q A) (hNS : IsNoSignaling ν)
          (qS : Fin r → Fin Q) (aS : Fin r → Fin A) (qDef : Fin k → Fin Q) (aDef : Fin k → Fin A)
          (hpS : 0 < marginal ν (prefixFinset r k) (concatFin qS qDef) (concatFin aS aDef)),
        IsNoSignaling (condStrategy ν hNS qS aS qDef aDef hpS))) ∧
    -- Bridge 5 (`NaturalProofsBarrier` & `GrandBarrierSynthesis` + space & hardness guards):
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      (WorstCaseHard alwaysFalseSolver oddLenIndicator ∧
        ¬ AlmostAllInputsHard alwaysFalseSolver oddLenIndicator)) ∧
    -- Choice-free `decide` witnesses:
    (chshSymmNum 20 0 = 160 ∧
      (∀ t : ZMod 17,
        reconQuad17 (evalQuad17 3 5 7 0) (evalQuad17 3 5 7 1) (evalQuad17 3 5 7 2) t =
          evalQuad17 3 5 7 t)) :=
  ⟨⟨bridge_fl93_to_rrr_and_krr_round_ladder.2.1.1,
    bridge_fl93_to_rrr_and_krr_round_ladder.2.1.2.1,
    bridge_fl93_to_rrr_and_krr_round_ladder.2.2.2.1⟩,
   ⟨bridge_ikw_easy_witness_vs_ct21_uniform_thsg.1.2.1,
    bridge_ikw_easy_witness_vs_ct21_uniform_thsg.1.2.2,
    bridge_ikw_easy_witness_vs_ct21_uniform_thsg.2.2.1⟩,
   ⟨bridge_ct19_tc0_bootstrapping_vs_ct21_thsg.1.1,
    bridge_ct19_tc0_bootstrapping_vs_ct21_thsg.1.2.1⟩,
   ⟨bridge_pich_akps_ief_sumcheck_and_deip.1.1,
    bridge_pich_akps_ief_sumcheck_and_deip.2.2⟩,
   ⟨bridge_natural_proofs_and_grand_barriers_peano_free.1.1,
    bridge_natural_proofs_and_grand_barriers_peano_free.2.1,
    bridge_natural_proofs_and_grand_barriers_peano_free.2.2.2.2⟩,
   ⟨deip_ct21_choice_free_witness_suite.2.1.2.2.1,
    f17_line_reconstruction_finset_bridge.1⟩⟩

/-- **Consistency-Indexed `GrandBarrierSynthesis` Companion
(`doubly_efficient_ip_and_grand_barrier_peano_atlas`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this corollary,
joining `doubly_efficient_ip_and_uniform_derand_atlas` with `GrandBarrierSynthesis`'s
`four_barrier_and_escape_route_synthesis` and `NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`. -/
theorem doubly_efficient_ip_and_grand_barrier_peano_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ K : ℕ, FFL.FirstOrder.Arithmetic.Peano ⊢ ∼PNP.FiniteObstruction.boundedProofLE K) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ switchedGuardASTSentence) ∧
    (PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    (∀ t : ZMod 17,
      reconQuad17 (evalQuad17 3 5 7 0) (evalQuad17 3 5 7 1) (evalQuad17 3 5 7 2) t =
        evalQuad17 3 5 7 t) :=
  ⟨pa_cannot_prove_no_contradiction_trigger.1,
   pa_cannot_prove_no_contradiction_trigger.2.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2,
   doubly_efficient_ip_and_uniform_derand_atlas.2.2.2.2.2.2⟩

end PNP.DoublyEfficientIPAndUniformDerandAtlas
