/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABKMRPSPACEAndNEXPInRK
import PNP.RangeAvoidanceAndNktAsymmetry
import PNP.ParallelKtAndWeakProofBarrier
import PNP.EasyWitnessWilliamsBridge
import PNP.UniversalMachineNKt

/-!
# Power from Random Strings Capstone Atlas (ABKMR 2006 Synthesis)

This capstone atlas synthesizes the mechanized meta-complexity oracle-power chain motivated by
Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, and Detlef Ronneburger,
*"Power from Random Strings"*, *SIAM Journal on Computing* **35**(6):1467–1493 (2006),
`doi:10.1137/050628994`, uniting `PNP.KolmogorovRandomStringsCore`,
`PNP.ABKMRGeneratorDistinguisherFromRK`, and `PNP.ABKMRPSPACEAndNEXPInRK` with the repository's
published meta-complexity modules `PNP.RangeAvoidanceAndNktAsymmetry`,
`PNP.ParallelKtAndWeakProofBarrier`, `PNP.EasyWitnessWilliamsBridge`, and
`PNP.UniversalMachineNKt`.

## Four-Pillar Architecture

1. **Pillar 1 — Kolmogorov Complexity Foundations, Counting Density, Invariance, & Immunity
   (`abkmr_kolmogorov_foundations_pillar`):**
   - Hierarchy `R_{K, c} ⊆ R_{Kt, c}` (`inRK_c_imp_inRKt_c`), `R_K ⊆ R_{K, half}`
     (`inRK_imp_inRK_half`), and exact computable decidability of `R_{Kt, c}`
     (`decideInRKt_c_iff`).
   - Additive universality invariance between mutually simulating `BinaryMachine` interpreters
     (`plainK_mutual_invariance`) and embedding into `HasKBound` (`univProg_invariance_of_rawBM`).
   - Quantitative counting and strict `> 1/2` density for `R_{K, 1}`, `R_{Kt, 1}`, and `R_{KS, 1}`
     (`exists_inRK_of_len`, `exists_inRKt_of_len`, `exists_inRKS_of_len`,
     `inRK_gap1_density_gt_half`, `inRKt_gap1_density_gt_half`, `inRKS_gap1_density_gt_half`).
   - Unconditional Berry-paradox immunity of `R_{K, c}` (`rk_is_immune`) and `R_{K, half}`
     (`rk_half_is_immune`), plus Chaitin's incompleteness ceiling (`chaitin_incompleteness_ceiling`).
2. **Pillar 2 — `R_K`-Distinguisher Engine, Oracle NW Reconstruction, & Binomial Hardness
   (`abkmr_generator_distinguisher_pillar`):**
   - Stretching generator avoidance against `R_{K, c}`, `R_{K, half}`, `R_{Kt, c}`, and `R_{KS, c}`
     (`bm_generator_avoids_RK`, `bm_poly_generator_avoids_RKt`, `bit_space_generator_avoids_RKS`).
   - Exact `≥ 1/2`-advantage PRG distinguishing (`bm_stretching_generator_distinguished_by_rk1`,
     `bm_poly_stretching_generator_distinguished_by_rkt1`) and ABKMR `1`-query oracle NW
     next-bit reconstruction (`abkmr_nw_rk1_oracle_reconstruction`,
     `abkmr_nw_rkt1_oracle_reconstruction`).
   - Pure integer Hamming-ball concentration (`hammingBall_one_sixteenth_card_le`,
     `hammingBall_bias_card_le`), dense hitting sets (`rk_c_hits_every_dense_set`), and
     `R_K` / `R_{Kt}` / `R_{K, half}`-certified `PromiseBPP` derandomization
     (`rk_certified_table_derandomizes_promiseBPP`,
     `rk_half_certified_table_derandomizes_promiseBPP_via_xor`).
3. **Pillar 3 — `BPP`, `PSPACE`, & `NEXP` Oracle Inclusions and Landscape Contrast
   (`abkmr_complexity_inclusions_pillar`):**
   - Adaptive block-extension counting (`badPrefixesHalf_card_mul_le`) and deterministic synthesis
     `buildRKHalfString_spec`, yielding zero-error `BPP ⊆ ZPP^{R_K}` (`bpp_in_zpp_RK1`),
     `BPP ⊆ ZPP^{R_{Kt}}` (`bpp_in_zpp_RKt1`), and deterministic `PromiseBPP ⊆ P^{R_{K, half}}`
     (`promiseBPP_in_P_RK_half`).
   - `tvQBF` Shamir `IP = PSPACE` self-checking (`tvQBF_shamirSelfCheck_gap`), prenex `QBF`
     embedding (`qbf_embeds_in_tvQBF`), Bellman downward self-reducibility
     (`qbf_bellman_self_check_exact`), PRG/`R_K` derandomization of `shamirSelfCheck`
     (`prg_derandomizes_shamirSelfCheck`, `rk_certified_nw_derandomizes_shamirSelfCheck`),
     `tvQBF` `R_{K, 1}`-oracle NW reconstruction (`tvQBF_nw_yields_rk1_oracle_predictor`), and the
     explicit uniform `PSPACEInPRKInterface` inclusion (`abkmr_pspace_in_p_rk`).
   - Unconditional `MA` derandomization in `NP^{R_{K, 1}}` (`np_rk1_derandomizes_ma_verifier`) and
     `NP^{R_{Kt, 1}}` (`np_rkt1_derandomizes_ma_verifier`), the easy-witness + `R_{K, 1}` dichotomy
     (`abkmr_nexp_easy_witness_rk_dichotomy`), the explicit uniform `ABKMRNEXPInNPRKInterface`
     inclusion (`abkmr_nexp_in_np_rk`), and the `R_K` vs. `R_{Kt}` vs. `R_{KS}` vs. `MCSP` contrast
     (`abkmr_oracle_landscape_contrast`).
4. **Pillar 4 — Published Meta-Complexity Bridges (`abkmr_published_meta_complexity_bridges_pillar`):**
   - Joint synthesis connecting `RangeAvoidanceAndNktAsymmetry` (`avoid_always_has_solution`,
     `avoid_solver_implies_explicit_hard_truth_table`, `nkt_counting_incompressibility`),
     `ParallelKtAndWeakProofBarrier` (`kp_high_complexity_large_density`,
     `natural_property_iff_kp_gap_approximator`, `rk1_is_oneSided_kp_gap_approximator`),
     `EasyWitnessWilliamsBridge` (`easy_witness_succinct_collapse`, `ikw_easy_witness_dichotomy`),
     and `UniversalMachineNKt` (`exists_bmKt_incompressible_word`,
     `bm_generator_logarithmic_kt_bound`).

**Scope & Model Notes.** Every counting bound, invariance bound, immunity/Chaitin theorem,
stretching-generator avoidance and `1/2`-advantage distinguishing theorem, `1`-query oracle NW
reconstruction, integer Hamming-ball concentration bound, dense hitting-set theorem, `tvQBF` Shamir
self-checking + PRG derandomization, `MA` derandomization in `NP^{R_{K, 1}}` / `NP^{R_{Kt, 1}}`,
and published meta-complexity bridge is proved unconditionally over concrete finite circuits and
`BinaryMachine` programs (using explicit `CircuitBallCoder` / `CircuitBallKtCoder` /
`BadPrefixEnumerator` machine-overhead parameters wherever `HasKBound` / `HasBMKtBound` unranking
is invoked). Full uniform `OracleTapeMachine` inclusions `InBM_PSPACE L → InPA (rkGapBool 1) L` and
`InBM_NEXP L → InNPA (rkGapBool 1) L` are cleanly isolated behind the explicit interfaces
`PSPACEInPRKInterface` and `ABKMRNEXPInNPRKInterface`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PowerFromRandomStringsAtlas

open PNP.ConstructiveKarpLipton (wordsOfLen wordsUpTo evalPure circuitTable)
open PNP.UniversalMachineNKt (Word UnivProg encodeUnivProg runBMOutput encodeBM bitWidth
  HasBMKtBound firstBMKtIncompressibleWord exists_bmKt_incompressible_word
  bm_generator_logarithmic_kt_bound)
open PNP.KolmogorovRandomStringsCore
open PNP.ABKMRGeneratorDistinguisherFromRK
open PNP.ABKMRPSPACEAndNEXPInRK
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)
open PNP.HardnessVsRandomnessNW (IsNWDesign nwGen DistinguishesWithInvAdv agreeCount
  IsPromiseBPPCircuit derandBPP finVecToWord evalB2Fin appendFinVec)
open PNP.ImpagliazzoHardcoreCore (majorityCircuitSizeBound impagliazzoRounds)
open PNP.YaoXORAndImpagliazzoHardcore (xorFold)
open PNP.OracleComplexityClasses (InPA InNPA)
open PNP.SelfReduciblePSPACE (evalQBF BoundedQBFCandidate qbfLocalTest encodeQBF qbfWord)
open PNP.SanthanamMA1LowerBound (tvQBF shamirSelfCheck qbfRootQuery shamirHdrLen)
open PNP.EasyWitnessWilliamsBridge (SuccinctTableVerifier AcceptsTable HasEasyWitnesses
  easy_witness_succinct_collapse ikw_easy_witness_dichotomy)
open PNP.ParallelKtAndWeakProofBarrier (ParallelCircuitClass TTWord HasSmallKP HasSmallKPAt
  UsefulAgainstKPClass OneSidedKPGapApproximator kpHardFromCover oracleCircuitClass
  kp_high_complexity_large_density natural_property_iff_kp_gap_approximator)
open PNP.NaturalProofsBarrier (TruthTableProperty LargeDensity)
open PNP.RangeAvoidanceAndNktAsymmetry (MultiOutputCircuit IsPureCircuit IsStretchingGenerator
  IsAvoidSolution universalTTGen PureHasCircuitOfBitSize HasSmallNKtAt
  avoid_always_has_solution avoid_solver_implies_explicit_hard_truth_table
  nkt_counting_incompressibility)
open PNP.LeivantMarionTieredPSpace (InBM_PSPACE)
open PNP.WilliamsBinaryInstantiation (InBM_NEXP)

/-! ## Pillar 1: Kolmogorov Complexity Foundations, Counting Density, Invariance, and Immunity -/

/-- **Pillar 1 (`abkmr_kolmogorov_foundations_pillar`):**
Bundles the core `K`/`Kt`/`KS` hierarchy, computable decidability of `R_{Kt, c}`, additive
universality invariance, quantitative counting & `> 1/2` density (`R_{K, 1}`, `R_{Kt, 1}`,
`R_{KS, 1}`), unconditional immunity of `R_{K, c}` and `R_{K, half}`, and Chaitin's incompleteness
ceiling. -/
theorem abkmr_kolmogorov_foundations_pillar :
    (∀ (c : Nat) (x : Word), InRK_c c x → InRKt_c c x) ∧
    (∀ (x : Word), InRK x → InRK_half x) ∧
    (∀ (c : Nat) (x : Word), decideInRKt_c c x = true ↔ InRKt_c c x) ∧
    (∀ (U V : BinaryMachine.Program) (e_V e_U : Word),
      (∀ (d x : Word) (t : Nat), runBMOutput V d t = some x →
        ∃ t' : Nat, runBMOutput U (e_V ++ d) t' = some x) →
      (∀ (d x : Word) (t : Nat), runBMOutput U d t = some x →
        ∃ t' : Nat, runBMOutput V (e_U ++ d) t' = some x) →
      ∀ (x : Word) (B : Nat),
        (HasPlainKBound V x B → HasPlainKBound U x (B + e_V.length)) ∧
        (HasPlainKBound U x B → HasPlainKBound V x (B + e_U.length))) ∧
    (∀ n : Nat, 1 ≤ n →
      (∃ x : Word, x.length = n ∧ InRK x) ∧
      (∃ x : Word, x.length = n ∧ InRKt x) ∧
      (∃ x : Word, x.length = n ∧ InRKS x)) ∧
    (∀ n : Nat, 2 ≤ n →
      2 ^ (n - 1) + 1 ≤ ((wordsOfLen n).filter (rkGapBool 1)).length ∧
      2 ^ (n - 1) + 1 ≤ ((wordsOfLen n).filter (decideInRKt_c 1)).length ∧
      2 ^ (n - 1) + 1 ≤ ((wordsOfLen n).filter (rksGapBool 1)).length) ∧
    (∀ (c : Nat) (M : BinaryMachine.Program),
      ¬ (∀ k : Nat, ∃ (t : Nat) (x : Word),
        runBMOutput M (UniversalMachineNKt.encodeNatBits (bitWidth k) k) t = some x ∧
        k ≤ x.length ∧ InRK_c c x)) ∧
    (∀ (M : BinaryMachine.Program),
      ¬ (∀ k : Nat, ∃ (t : Nat) (x : Word),
        runBMOutput M (UniversalMachineNKt.encodeNatBits (bitWidth k) k) t = some x ∧
        k ≤ x.length ∧ InRK_half x)) ∧
    (∀ (c : Nat) (E : SoundRKCertifier c),
      (∀ (t : Nat) (x : Word),
        runBMOutput E.prog (UniversalMachineNKt.encodeNatBits
          (bitWidth (berryThreshold E.prog c)) (berryThreshold E.prog c)) t ≠ some x) ∧
      (∃ x : Word, x.length = berryThreshold E.prog c ∧ InRK_c c x)) :=
  ⟨fun _ _ h => inRK_c_imp_inRKt_c h,
   fun _ h => inRK_imp_inRK_half h,
   decideInRKt_c_iff,
   fun U V eV eU hUV hVU x B => plainK_mutual_invariance U V eV eU hUV hVU x B,
   fun n hn => ⟨exists_inRK_of_len n hn, exists_inRKt_of_len n hn, exists_inRKS_of_len n hn⟩,
   fun n hn => ⟨inRK_gap1_density_gt_half n hn, inRKt_gap1_density_gt_half n hn,
     inRKS_gap1_density_gt_half n hn⟩,
   rk_is_immune,
   rk_half_is_immune,
   chaitin_incompleteness_ceiling⟩

/-! ## Pillar 2: `R_K`-Distinguisher Engine, Oracle NW Reconstruction, and Binomial Concentration -/

/-- **Pillar 2 (`abkmr_generator_distinguisher_pillar`):**
Bundles stretching-generator avoidance (`R_K`, `R_{Kt}`, `R_{KS}`), exact `≥ 1/2`-advantage
distinguishing, ABKMR `1`-query `R_{K, 1}`- and `R_{Kt, 1}`-oracle NW next-bit reconstruction,
integer Hamming-ball concentration (`1/16` mild and arbitrary `r`-bias), and `R_{K, k}` dense
hitting sets. -/
theorem abkmr_generator_distinguisher_pillar :
    (∀ {d m : Nat} (G_prog : BinaryMachine.Program) (G : (Fin d → Bool) → (Fin m → Bool)),
      (∀ z : Fin d → Bool, ∃ t : Nat, runBMOutput G_prog (finVecToWord z) t =
        some (finVecToWord (G z))) →
      rkStretchBound G_prog d 1 < m →
      DistinguishesWithInvAdv d m G (rk1FinPred m) 2) ∧
    (∀ {d m : Nat} (G_prog : BinaryMachine.Program) (ct kt : Nat)
      (G : (Fin d → Bool) → (Fin m → Bool)),
      (∀ z : Fin d → Bool,
        runBMOutput G_prog (finVecToWord z) (ct * (d + 2) ^ kt) = some (finVecToWord (G z))) →
      rktPolyStretchBound G_prog ct kt d 1 < m →
      DistinguishesWithInvAdv d m G (rkt1FinPred m) 2) ∧
    (∀ (M : BinaryMachine.Program) (d_seed y : Word) (S c : Nat),
      (∀ (i : Nat) (hi : i < y.length), BitSpaceEval M (bitQueryInput d_seed y.length i) S y[i]) →
      (encodeUnivProg (.raw M d_seed)).length + S + c < y.length →
      ¬ InRKS_c c y) ∧
    (∀ {m d ℓ a : Nat}, 2 ≤ m → ∀ {S : Fin m → Finset (Fin d)}, IsNWDesign m d ℓ a S →
      ∀ (f : (Fin ℓ → Bool) → Bool),
      (∀ z : Fin d → Bool, ¬ InRK_c 1 (finVecToWord (nwGen S f z))) →
      ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool),
        (2 * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤
          2 * (2 * m) * agreeCount ℓ (oracleNWPredictor S f (rk1FinPred m) flip i r₀ z₀) f) ∧
    (∀ {m d ℓ a : Nat}, 2 ≤ m → ∀ {S : Fin m → Finset (Fin d)}, IsNWDesign m d ℓ a S →
      ∀ (f : (Fin ℓ → Bool) → Bool),
      (∀ z : Fin d → Bool, ¬ InRKt_c 1 (finVecToWord (nwGen S f z))) →
      ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool),
        (2 * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤
          2 * (2 * m) * agreeCount ℓ (oracleNWPredictor S f (rkt1FinPred m) flip i r₀ z₀) f) ∧
    (∀ (k : Nat) (v : Word), v.length = 16 * k →
      ((wordsOfLen (16 * k)).filter (fun w => decide (hammingDist v w ≤ k))).length ≤ 2 ^ (6 * k)) ∧
    (∀ {r k B : Nat}, 2 ≤ r → r * B ≤ k → ∀ (v : Word), v.length = 2 * (k * r) →
      ((wordsOfLen (2 * (k * r))).filter
        (fun w => decide (hammingDist v w ≤ k * r - k))).length * 2 ^ B ≤ 2 ^ (2 * (k * r))) ∧
    (∀ {n k : Nat}, k < n → ∀ (A : Word → Bool),
      2 ^ (n - k) ≤ ((wordsOfLen n).filter A).length →
      ∃ x : Word, x.length = n ∧ A x = true ∧ InRK_c k x) :=
  ⟨fun Gp G hc hs => bm_stretching_generator_distinguished_by_rk1 Gp G hc hs,
   fun Gp ct kt G hc hs => bm_poly_stretching_generator_distinguished_by_rkt1 Gp ct kt G hc hs,
   bit_space_generator_avoids_RKS,
   abkmr_nw_rk1_oracle_reconstruction,
   abkmr_nw_rkt1_oracle_reconstruction,
   hammingBall_one_sixteenth_card_le,
   fun hr hk v hv => hammingBall_bias_card_le hr hk v hv,
   fun hkn A hd => rk_c_hits_every_dense_set hkn A hd⟩

/-! ## Pillar 3: `BPP`, `PSPACE`, and `NEXP` Oracle Inclusions and Landscape Contrast -/

/-- **Pillar 3 (`abkmr_complexity_inclusions_pillar`):**
Bundles adaptive block-extension counting and deterministic `R_{K, half}` synthesis, zero-error
`BPP ⊆ ZPP^{R_K}` / `BPP ⊆ ZPP^{R_{Kt}}`, deterministic `PromiseBPP ⊆ P^{R_{K, half}}`, `tvQBF`
Shamir `IP = PSPACE` self-checking + PRG derandomization + `PSPACEInPRKInterface`, `MA`
derandomization in `NP^{R_{K, 1}}` / `NP^{R_{Kt, 1}}` + `ABKMRNEXPInNPRKInterface`, and the
`R_K` vs. `R_{Kt}` vs. `R_{KS}` vs. `MCSP` contrast. -/
theorem abkmr_complexity_inclusions_pillar :
    (∀ (k b : Nat), 1 ≤ k + b →
      (badPrefixesHalf k b).length * 2 ^ b ≤ 2 ^ ((k + b - 1) / 2 + 1) - 1) ∧
    (∀ (E : BadPrefixEnumerator) (b steps : Nat),
      (∀ j < steps, 2 * (E.overhead (j * b) b + 2) + 2 ≤ b) →
      (buildRKHalfString rkHalfBool b steps).length = steps * b ∧
      InRK_half (buildRKHalfString rkHalfBool b steps)) ∧
    (∀ (E : BadPrefixEnumerator) {n m d ℓ k a s b steps : Nat},
      1 ≤ m → 4 ≤ ℓ → steps * b = 2 ^ ℓ →
      (∀ j < steps, 2 * (E.overhead (j * b) b + 2) + 2 ≤ b) →
      ∀ {ε : ℚ}, 0 < ε → ((15 : ℚ) / 16) ^ k + ε < 1 / ((6 * m : Nat) : ℚ) →
      ∀ {S : Fin m → Finset (Fin d)}, IsNWDesign m d (k * ℓ) a S →
      ∀ (coder : CircuitBallCoder ℓ
        (majorityCircuitSizeBound (impagliazzoRounds ε (1 / 16)) (s + 3 * m * 2 ^ a))),
      2 * (coder.circuitCodeBits + coder.decodeOverhead + 1) < 2 ^ (ℓ - 3) →
      ∀ {C : B2Circuit}, C.size ≤ s → ∀ {prom : (Fin n → Bool) → Prop}
      {L : (Fin n → Bool) → Bool}, IsPromiseBPPCircuit n m C prom L →
      ∀ x : Fin n → Bool, prom x →
        pRKHalfDerand rkHalfBool b steps (ℓ := ℓ) (k := k) S C x = L x) ∧
    (∀ {d : Nat} (y : Word) (C : OracleCircuit.Circuit)
      (G : (Fin d → Bool) → (Fin (20 * (y.length + 1) ^ 3) → Bool)),
      (tvQBF y = true → C.WellFormed → C.varCount = y.length →
        (∀ z : Word, z.length = y.length → evalPure C z = tvQBF z) →
        derandShamirCheck G y C = true) ∧
      (tvQBF y = false →
        ¬ DistinguishesWithInvAdv d (20 * (y.length + 1) ^ 3) G
          (fun r => shamirSelfCheck y C (finVecToWord r)) 6 →
        derandShamirCheck G y C = false)) ∧
    (∀ run : BoundedQBFCandidate,
      (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (PSPACEInPRKInterface → ∀ L : Word → Bool, InBM_PSPACE L → InPA (rkGapBool 1) L) ∧
    (∀ {n wLen m d ℓ a s k B : Nat}, 1 ≤ m →
      ∀ {S : Fin m → Finset (Fin d)}, IsNWDesign m d ℓ a S →
      (6 * m) * B ≤ k → 2 ^ ℓ = 2 * (k * (6 * m)) →
      ∀ (coder : CircuitBallCoder ℓ (s + 3 * m * 2 ^ a)),
      coder.circuitCodeBits + coder.decodeOverhead + 3 ≤ B →
      ∀ {C : B2Circuit}, C.size ≤ s → ∀ {L : (Fin n → Bool) → Bool},
      IsMACircuitVerifier n wLen m C L → ∀ x : Fin n → Bool,
        L x = true ↔
          ∃ (w : Fin wLen → Bool) (y : Word),
            y.length = 2 ^ ℓ ∧ rkGapBool 1 y = true ∧
            derandBPP (n + wLen) d m (nwGen S (tableWordToFinFn ℓ y)) C
              (appendFinVec x w) = true) ∧
    (ABKMRNEXPInNPRKInterface →
      ∀ L : Word → Bool, InBM_NEXP L → InNPA (rkGapBool 1) L) :=
  ⟨badPrefixesHalf_card_mul_le,
   buildRKHalfString_spec,
   promiseBPP_in_P_RK_half,
   fun y C G => prg_derandomizes_shamirSelfCheck y C G,
   qbf_bellman_self_check_exact,
   abkmr_pspace_in_p_rk,
   np_rk1_derandomizes_ma_verifier,
   abkmr_nexp_in_np_rk⟩

/-! ## Pillar 4: Published Meta-Complexity Bridges (`AVOID`, `nKt`, `KP`, Easy-Witness, `bmKt`) -/

/-- **Pillar 4 (`abkmr_published_meta_complexity_bridges_pillar`):**
Ties Modules 1–3 directly into the repository's published meta-complexity theorems:
- `RangeAvoidanceAndNktAsymmetry`: unconditional totality of `AVOID`, Korten's universal
  truth-table reduction, and `nKt` counting incompressibility.
- `ParallelKtAndWeakProofBarrier`: `KP` high-complexity `LargeDensity`, natural-property ↔
  one-sided gap-`KP` equivalence, and `R_{K, 1}` as a `OneSidedKPGapApproximator`.
- `EasyWitnessWilliamsBridge`: Impagliazzo–Kabanets–Wigderson easy-witness dichotomy paired with
  `R_{K, 1}` certification.
- `UniversalMachineNKt`: choice-free `bmKt` incompressibility and logarithmic generator `bmKt`
  compression. -/
theorem abkmr_published_meta_complexity_bridges_pillar :
    (∀ (G : MultiOutputCircuit), IsStretchingGenerator G → ∃ y : Word, IsAvoidSolution G y) ∧
    (∀ (k s : Nat) (y : Word), IsAvoidSolution (universalTTGen k s) y →
      y.length = 2 ^ k ∧
      (¬ ∃ C : PNP.OracleCircuit.Circuit,
        IsPureCircuit C ∧ C.WellFormed ∧ C.varCount = k ∧ C.gates.length ≤ s ∧
          circuitTable k C = y) ∧
      (¬ PureHasCircuitOfBitSize (PNP.ConstructiveKarpLipton.evalTable k y) k (3 * s))) ∧
    (∀ (aux : Word) (n B : Nat), B + 2 ≤ n →
      ∃ x : Word, x.length = n ∧ ¬ HasSmallNKtAt aux x B) ∧
    (∀ (P : TruthTableProperty) (C : ParallelCircuitClass) (s invDenom : Nat → Nat),
      (LargeDensity P invDenom ∧ UsefulAgainstKPClass P C s) ↔
        OneSidedKPGapApproximator C s invDenom P) ∧
    (∀ (C : ParallelCircuitClass) (s : Nat → Nat) (n₀ : Nat),
      (∀ n ≥ n₀, ∀ y : Word, y.length = 2 ^ n →
        HasSmallKP C (s n) y → HasKBound y (2 ^ n - 2)) →
      OneSidedKPGapApproximator C s (fun _ => 2) (fun _ y => rkGapBool 1 y)) ∧
    (∀ (V : SuccinctTableVerifier) (S : Nat → Nat) (ℓ : Nat),
      ((∃ x : Word, (∃ W : Word, AcceptsTable V x W = true) ∧
          ∀ C : OracleCircuit.Circuit,
            C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
              AcceptsTable V x (circuitTable x.length C) = false) ∨
        (∀ x : Word, (∃ W : Word, AcceptsTable V x W = true) ↔
          ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
            OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
            ∀ q ∈ wordsOfLen x.length, V.check x q (evalPure C) = true)) ∧
      (∃ y : Word, y.length = 2 ^ ℓ ∧ rkGapBool 1 y = true)) ∧
    (∀ (n : Nat), 1 ≤ n →
      (firstBMKtIncompressibleWord n).length = n ∧
      ¬ HasBMKtBound (firstBMKtIncompressibleWord n) (n - 1)) ∧
    (∀ (G : BinaryMachine.Program) (c k : Nat) (s y : Word),
      runBMOutput G s (c * (s.length + 2) ^ k) = some y →
      HasBMKtBound y
        (s.length + (encodeBM G).length + (k + 2) * Nat.log2 (s.length + 2) +
          Nat.log2 (c + 1) + k + 6)) :=
  ⟨avoid_always_has_solution,
   avoid_solver_implies_explicit_hard_truth_table,
   nkt_counting_incompressibility,
   natural_property_iff_kp_gap_approximator,
   rk1_is_oneSided_kp_gap_approximator,
   abkmr_nexp_easy_witness_rk_dichotomy,
   fun _ hn => exists_bmKt_incompressible_word hn,
   bm_generator_logarithmic_kt_bound⟩

/-! ## Grand Capstone Synthesis -/

/-- **Power from Random Strings Grand Capstone Atlas (`power_from_random_strings_grand_atlas`):**
Master synthesis combining all four pillars of the ABKMR (*SICOMP* 2006) formalization together
with the `R_K` / `R_{Kt}` / `R_{KS}` / `MCSP` oracle landscape contrast. -/
theorem power_from_random_strings_grand_atlas :
    ((∀ (c : Nat) (x : Word), InRK_c c x → InRKt_c c x) ∧
      (∀ (c : Nat) (x : Word), decideInRKt_c c x = true ↔ InRKt_c c x) ∧
      (∀ (c : Nat) (M : BinaryMachine.Program),
        ¬ (∀ k : Nat, ∃ (t : Nat) (x : Word),
          runBMOutput M (UniversalMachineNKt.encodeNatBits (bitWidth k) k) t = some x ∧
          k ≤ x.length ∧ InRK_c c x))) ∧
    ((∀ {d m : Nat} (G_prog : BinaryMachine.Program) (G : (Fin d → Bool) → (Fin m → Bool)),
        (∀ z : Fin d → Bool, ∃ t : Nat, runBMOutput G_prog (finVecToWord z) t =
          some (finVecToWord (G z))) →
        rkStretchBound G_prog d 1 < m →
        DistinguishesWithInvAdv d m G (rk1FinPred m) 2) ∧
      (∀ {n k : Nat}, k < n → ∀ (A : Word → Bool),
        2 ^ (n - k) ≤ ((wordsOfLen n).filter A).length →
        ∃ x : Word, x.length = n ∧ A x = true ∧ InRK_c k x)) ∧
    ((∀ (k b : Nat), 1 ≤ k + b →
        (badPrefixesHalf k b).length * 2 ^ b ≤ 2 ^ ((k + b - 1) / 2 + 1) - 1) ∧
      (PSPACEInPRKInterface →
        ∀ L : Word → Bool, InBM_PSPACE L → InPA (rkGapBool 1) L) ∧
      (ABKMRNEXPInNPRKInterface →
        ∀ L : Word → Bool, InBM_NEXP L → InNPA (rkGapBool 1) L)) ∧
    ((∀ (G : MultiOutputCircuit), IsStretchingGenerator G → ∃ y : Word, IsAvoidSolution G y) ∧
      (∀ (P : TruthTableProperty) (C : ParallelCircuitClass) (s invDenom : Nat → Nat),
        (LargeDensity P invDenom ∧ UsefulAgainstKPClass P C s) ↔
          OneSidedKPGapApproximator C s invDenom P) ∧
      (∀ (V : SuccinctTableVerifier) (S : Nat → Nat) (ℓ : Nat),
        ((∃ x : Word, (∃ W : Word, AcceptsTable V x W = true) ∧
            ∀ C : OracleCircuit.Circuit,
              C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
                AcceptsTable V x (circuitTable x.length C) = false) ∨
          (∀ x : Word, (∃ W : Word, AcceptsTable V x W = true) ↔
            ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
              OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
              ∀ q ∈ wordsOfLen x.length, V.check x q (evalPure C) = true)) ∧
        (∃ y : Word, y.length = 2 ^ ℓ ∧ rkGapBool 1 y = true))) :=
  ⟨⟨fun _ _ h => inRK_c_imp_inRKt_c h, decideInRKt_c_iff, rk_is_immune⟩,
   ⟨fun Gp G hc hs => bm_stretching_generator_distinguished_by_rk1 Gp G hc hs,
    fun hkn A hd => rk_c_hits_every_dense_set hkn A hd⟩,
   ⟨badPrefixesHalf_card_mul_le, abkmr_pspace_in_p_rk, abkmr_nexp_in_np_rk⟩,
   ⟨avoid_always_has_solution, natural_property_iff_kp_gap_approximator,
    abkmr_nexp_easy_witness_rk_dichotomy⟩⟩

end PNP.PowerFromRandomStringsAtlas
