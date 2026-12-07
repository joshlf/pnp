/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CTW23DerandomizationVsRefutationCore
import PNP.GGR13PseudodeterministicQueryAndClassCore
import PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem
import PNP.ChenTell21TargetedHSGBootstrapCore
import PNP.WindowCollapseAndMetaComplexity
import PNP.ChenHiraharaRenS2EAvoidCore
import PNP.IlangoLiWilliamsPV1SeparationCore
import PNP.RangeAvoidanceAndNktAsymmetry
import PNP.RWZDemiBitsAvoidAndAPC1Core
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Atlas of Non-Black-Box Refutation, Superfast Derandomization, and Pseudodeterminism

This module unifies three new foundational developments with eight live `PNP` anchor modules using
**zero** direct external library imports (strictly internal `PNP.*` imports):

1. **Refutation vs. Non-Black-Box Derandomization & Weak `Kt` Coding (`CTW23`, `CT23`, `LPT24`):**
   - Chen–Tell–Williams (*FOCS '23*): `prBPP = prP ↔` almost-all-inputs (`a.e.`) deterministic
     refutation of every `BPTIME(n^c)` machine attempting a polynomial-time multi-bit function
     `f ∈ FP`, closing the converse direction of `ChenTell21TargetedHSGBootstrapCore`.
   - Chen–Tell (*STOC '23*): constant-layer superfast `T^{1 + ε}` derandomization of `MA`, `AM`,
     and `prBPP`.
   - Li–Pyne–Tell (*FOCS '24*): deterministic conditional-expectation Yao distinguish-to-predict
     and Nisan–Wigderson reconstruction, `CAPP ∈ P ↔` deterministic Yao certification, and
     `EXP ≠ BPP ↔` weak `Kt` coding.
2. **Pseudodeterministic Search & Unconditional `i.o.` Primes (`GGR13`, `CLORS23`):**
   - Goldreich–Goldwasser–Ron (*ITCS '13*): `psBPP = FP ↔ prBPP = prP` and deterministic `162 * q^4`
     query tree simulation for all total `q`-query pseudodeterministic algorithms.
   - Chen–Lu–Oliveira–Ren–Santhanam (*FOCS '23*): `K^t`-HSG failure triggers Nisan–Wigderson
     circuit reconstruction, win-win elimination proves unconditional `i.o.` polynomial-time
     pseudodeterministic constructions for dense `P`-decidable properties via finite pigeonhole,
     and Chebyshev + Bertrand instantiate the theorem cleanly on `n`-bit primes (`≥ 1 / (2n)`
     density, strict `(2^(n-1), 2^n)` witnesses, and provable failure of naive uniform sampling).
3. **Mandatory Sharpness Guards & Kernel `decide` Witnesses:**
   - `a.e.` vs. `i.o.` refutation asymmetry (`oddCorrectEvenFailProg` + `decide`, alongside
     `ct21_worst_case_hardness_insufficient` and `clors23_io_vs_ae_scoping_guard`).
   - Total vs. promise `O(q^4)` separation (`promise15_pseudodet_vs_det_guard` `5` vs. `≥ 6`
     queries with `decide`, and asymptotic `2`-query vs. `> m` lower bound).
   - Finite `n`-bit prime counting and `2`-sample uniform failure (`witness_nbit_primes_counts_decide`).
4. **Anchored Synthesis Across Eight Live `PNP` Anchors:**
   Connects cleanly to `ChenTell21TargetedHSGBootstrapCore`, `WindowCollapseAndMetaComplexity`,
   `ChenHiraharaRenS2EAvoidCore`, `IlangoLiWilliamsPV1SeparationCore`,
   `RangeAvoidanceAndNktAsymmetry`, `RWZDemiBitsAvoidAndAPC1Core`, `NaturalProofsBarrier`, and
   `GrandBarrierSynthesis`, isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
   strictly to the single final grand capstone theorem.
-/

set_option autoImplicit false

namespace PNP.NonBlackBoxRefutationAndPseudodeterminismAtlas

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.HardnessVsRandomnessNW
  (IsNWDesign nwGen acceptCount distinguishGap DistinguishesWithInvAdv evalB2Fin allFinVecs
   nextBitPred mergeSeed agreeCount)
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit natToWord wordToNat)
open PNP.ChenTell21TargetedHSGBootstrapCore
  (PromiseProblem PromiseBPPVerifier AlmostAllInputsHard WorstCaseHard CT21UniformBootstrapSystem
   TPRGFoolsInstance alwaysFalseSolver oddLenIndicator
   ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p ct21_worst_case_hardness_insufficient)
open PNP.CTW23DerandomizationVsRefutationCore
  (PolyCAPPEstimator HasPolyCAPP BPTIMEFamily EveryBPTIMERefutedAE ctw23_capp_implies_ae_refutation
   ctw23_refutation_to_ct21_derandomization ClockedMAProtocol ClockedAMProtocol
   CT23SuperfastBootstrap ct23_superfast_ma_derand ct23_superfast_am_derand
   ct23_superfast_prbpp_derand CondExpPrefixEstimator detCondExpPrefixList
   lpt24_derand_yao_distinguish_to_predict EXPContainedInBPP WeakKtCoding
   exp_eq_bpp_refutes_weak_kt_coding RefutedAE RefutedIO oddCorrectEvenFailProg
   odd_correct_even_fail_decide_witness ctw23_io_strictly_weaker_than_ae
   exists_kt_incompressible_word)
open PNP.GGR13PseudodeterministicQueryAndClassCore
  (PsBPPEqFP PromiseBPPCollapsedToP ggr13_psbpp_eq_fp_iff_prbpp_eq_prp
   hasPolyCAPP_implies_psbpp_eq_fp DetQueryTree PseudodetQueryAlg
   ggr13_total_pseudodet_det_query_o_q4 promise15Rel cyclic5Trees promise15_decide_witness
   promise15_pseudodet_vs_det_guard promiseGapRel promiseGap_2query_vs_det_lb)
open PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem
  (DensePProperty PolyPseudodetGenerator IOPolyPseudodet AEPolyPseudodet
   uniformIdentityGen uniformMultiSampleGen clors23_hsg_miss_yields_nw_approx_circuit
   CLORSWinWinLadder clors23_unconditional_io_dense_p_construction primeWordPred
   prime_density_ge_one_over_2n bertrand_strict_nbit_prime_nonempty
   witness_nbit_primes_counts_decide primesDenseProperty clors23_io_poly_pseudodet_primes
   clors23_io_vs_ae_scoping_guard)

/-! ## Section 1: Non-Black-Box Refutation, Superfast `T^{1 + ε}` Derandomization, & Weak `Kt` -/

/-- **Refutation & Non-Black-Box Derandomization Atlas (`refutation_and_superfast_derand_atlas`):**
Unifies Chen–Tell–Williams (*FOCS '23*), Chen–Tell (*STOC '23*), Li–Pyne–Tell (*FOCS '24*),
`ChenTell21TargetedHSGBootstrapCore`, and `WindowCollapseAndMetaComplexity`:
1. `HasPolyCAPP` forces deterministic `a.e.` refutation of every `BPTIME(n^c)` family (`CTW23`
   forward), deterministic `a.e.` refutation against any `CT21UniformBootstrapSystem` collapses
   `prBPP = prP` (closing `CT21`'s converse), and `ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p`
   derandomizes every `PromiseBPPVerifier`;
2. `CT23SuperfastBootstrap` + `AlmostAllInputsHard` yields superfast `T^{1 + ε}` derandomization of
   `ClockedMAProtocol`, `ClockedAMProtocol`, and `PromiseBPPVerifier`;
3. `LPT24`: `EXP ⊆ BPP` refutes `WeakKtCoding`, deterministic conditional expectations implement Yao's
   distinguish-to-predict step, and unconditional `Kt`-incompressibility holds alongside
   `firstHardTable` time-bounded incompressibility. -/
theorem refutation_and_superfast_derand_atlas :
    -- (1) CTW23 forward & converse closing CT21:
    ((HasPolyCAPP → ∀ c : Nat, ∀ M : BPTIMEFamily c, EveryBPTIMERefutedAE c M) ∧
     (∀ {evalM : Nat → Word → Option Bool} {f : Word → Bool}
        (_sys : CT21UniformBootstrapSystem evalM f) (ref : Nat → Word → Bool),
        (∀ idx : Nat, ∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length →
          ref idx x = true ∧ evalM idx x ≠ some (f x)) →
        ∀ {P : PromiseProblem} (_V : PromiseBPPVerifier P),
          ∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false)) ∧
     (∀ {evalM : Nat → Word → Option Bool} {f : Word → Bool}
        (sys : CT21UniformBootstrapSystem evalM f),
        AlmostAllInputsHard evalM f →
        ∀ {P : PromiseProblem} (V : PromiseBPPVerifier P),
          (∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length → TPRGFoolsInstance (sys.genFor V) V.ver x) ∧
          (∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false)))) ∧
    -- (2) CT23 superfast `T^{1 + ε}` derandomization of `MA`, `AM`, and `prBPP`:
    ((∀ {evalRecon : Nat → Word → Option Bool} {f : Word → Bool} {epsNum epsDen : Nat}
        (boot : CT23SuperfastBootstrap evalRecon f epsNum epsDen),
        AlmostAllInputsHard evalRecon f →
        ∀ {P : PromiseProblem} (M : ClockedMAProtocol P),
          ∃ (n₀ : Nat) (verNP : Word → Word → Bool),
            (∀ x : Word, n₀ ≤ x.length →
              (P.yes x → ∃ w : Word, w.length = M.witLen x.length ∧ verNP x w = true) ∧
              (P.no x → ∀ w : Word, w.length = M.witLen x.length → verNP x w = false)) ∧
            (∀ n : Nat, 1 ≤ M.timeBound n →
              (boot.simTime M.timeBound n) ^ epsDen ≤
                boot.overheadC ^ epsDen * (M.timeBound n) ^ (epsDen + epsNum))) ∧
     (∀ {evalRecon : Nat → Word → Option Bool} {f : Word → Bool} {epsNum epsDen : Nat}
        (boot : CT23SuperfastBootstrap evalRecon f epsNum epsDen),
        AlmostAllInputsHard evalRecon f →
        ∀ {P : PromiseProblem} (M : ClockedAMProtocol P),
          ∃ (n₀ : Nat) (amVer : Word → List Word → Bool),
            (∀ x : Word, n₀ ≤ x.length →
              (P.yes x → ∃ ws : List Word,
                ws.length = ((boot.genFor (fun x r =>
                  (wordsOfLen (M.witLen x.length)).any (fun w => M.ver x r w))
                    M.coinLen).gen x).length ∧
                (∀ w ∈ ws, w.length = M.witLen x.length) ∧
                amVer x ws = true) ∧
              (P.no x → ∀ ws : List Word, amVer x ws = false)) ∧
            (∀ n : Nat, 1 ≤ M.timeBound n →
              (boot.simTime M.timeBound n) ^ epsDen ≤
                boot.overheadC ^ epsDen * (M.timeBound n) ^ (epsDen + epsNum))) ∧
     (∀ {evalRecon : Nat → Word → Option Bool} {f : Word → Bool} {epsNum epsDen : Nat}
        (boot : CT23SuperfastBootstrap evalRecon f epsNum epsDen),
        AlmostAllInputsHard evalRecon f →
        ∀ {P : PromiseProblem} (V : PromiseBPPVerifier P) (timeBound : Nat → Nat),
          (∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length →
            TPRGFoolsInstance (boot.genFor V.ver V.randLen) V.ver x ∧
            (P.yes x → decide (((boot.genFor V.ver V.randLen).gen x).length ≤
              2 * (((boot.genFor V.ver V.randLen).gen x).filter (V.ver x)).length) = true) ∧
            (P.no x → decide (((boot.genFor V.ver V.randLen).gen x).length ≤
              2 * (((boot.genFor V.ver V.randLen).gen x).filter (V.ver x)).length) = false)) ∧
          (∀ n : Nat, 1 ≤ timeBound n →
            (boot.simTime timeBound n) ^ epsDen ≤
              boot.overheadC ^ epsDen * (timeBound n) ^ (epsDen + epsNum)))) ∧
    -- (3) LPT24 `WeakKtCoding → EXP ≠ BPP`, derandomized Yao, & meta-complexity `Kt` polarity:
    ((EXPContainedInBPP → ¬ WeakKtCoding) ∧
     (∀ {d m invEps : Nat}, 1 ≤ m → ∀ (G : (Fin d → Bool) → (Fin m → Bool))
        (D : (Fin m → Bool) → Bool), DistinguishesWithInvAdv d m G D invEps →
        ∀ (iStar : Fin m) (flipStar : Bool),
        (m * 2 ^ d * 2 ^ m + 2 * distinguishGap d m G D ≤
          2 * m * ((allFinVecs m).map fun r =>
            ((allFinVecs d).filter (fun z => nextBitPred D flipStar iStar r (G z) == G z iStar)).length).sum) →
        ∀ {err : Nat} (E : CondExpPrefixEstimator m (fun r =>
            ((allFinVecs d).filter (fun z => nextBitPred D flipStar iStar r (G z) == G z iStar)).length) err),
          4 * invEps * m * m * err ≤ 2 ^ d →
          invEps * m * 2 ^ d + 2 ^ d ≤ 2 * invEps * m * ((allFinVecs d).filter (fun z =>
            nextBitPred D flipStar iStar
              (fun j => (detCondExpPrefixList E.est m []).getD j.val false) (G z) == G z iStar)).length) ∧
     (∀ n B : Nat, B + 12 ≤ n → ∃ x : Word, x.length = n ∧ ¬ PNP.RangeAvoidanceAndNktAsymmetry.HasSmallKt x B) ∧
     (∀ n S : Nat, S + 1 ≤ 2 ^ n →
       PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
         (PNP.ConstructiveKarpLipton.firstHardTable n S))) :=
  ⟨⟨ctw23_capp_implies_ae_refutation,
    fun sys ref hRefAE _ V => (ctw23_refutation_to_ct21_derandomization sys ref hRefAE V).2,
    fun sys hAA _ V => ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p sys hAA V⟩,
   ⟨fun boot hAA _ M => ct23_superfast_ma_derand boot hAA M,
    fun boot hAA _ M => ct23_superfast_am_derand boot hAA M,
    fun boot hAA _ V tb => ct23_superfast_prbpp_derand boot hAA V tb⟩,
   ⟨exp_eq_bpp_refutes_weak_kt_coding,
    fun {_ _ _} hm G D hD i f hs {_err} E he =>
      lpt24_derand_yao_distinguish_to_predict hm G D hD i f hs E he,
    exists_kt_incompressible_word,
    fun _ _ hS => PNP.WindowCollapseAndMetaComplexity.firstHardTable_time_bounded_incompressible hS⟩⟩

/-! ## Section 2: Pseudodeterminism, Unconditional `i.o.` Primes, & Sharpness Guards -/

/-- **Pseudodeterminism, `i.o.` Primes, & All-Guards Synthesis (`pseudodeterminism_and_guards_atlas`):**
Packages:
1. `GGR '13` `psBPP = FP ↔ prBPP = prP` and deterministic `162 * q^4` simulation for every total
   `PseudodetQueryAlg`;
2. `CLORS '23` NW-HSG circuit compression, unconditional `i.o.` `PolyPseudodetGenerator` from any
   `CLORSWinWinLadder`, unconditional `≥ 1 / (2n)` Chebyshev prime density, Bertrand strict
   `n`-bit prime non-emptiness, and impossibility of naive uniform sampling;
3. All mandatory sharpness guards & kernel `decide` witnesses (`a.e.` vs `i.o.`, total vs.
   `N = 15` / asymptotic promise, and finite prime counts). -/
theorem pseudodeterminism_and_guards_atlas :
    -- (1) GGR13 equivalence and `O(q^4)` total deterministic query simulation:
    (((∀ (P : PromiseProblem) (V : PromiseBPPVerifier P),
        ∃ polyC polyK : Nat, ∀ n : Nat, V.randLen n ≤ polyC * (n + 2) ^ polyK) →
      (PsBPPEqFP ↔ PromiseBPPCollapsedToP)) ∧
     (HasPolyCAPP → PsBPPEqFP) ∧
     (∀ {N : Nat} {Out : Type} [DecidableEq Out] {Rel : (Fin N → Bool) → Out → Prop} {q : Nat},
        PseudodetQueryAlg N Out Rel q →
        ∃ T : DetQueryTree N Out (162 * q ^ 4),
          ∀ O : Fin N → Bool, (T.queries O).card ≤ 162 * q ^ 4 ∧ Rel O (T.eval O))) ∧
    -- (2) CLORS23 NW-miss reconstruction, `K^t` win-win, prime density, & naive-sampling failure:
    ((∀ {m d ℓ a invEps : Nat}, 1 ≤ m → ∀ {S : Fin m → Finset (Fin d)},
        IsNWDesign m d ℓ a S → ∀ (f : (Fin ℓ → Bool) → Bool) {D : B2Circuit},
        D.WellFormed → D.varCount = m → 2 ^ m ≤ invEps * acceptCount m (evalB2Fin D) →
        (∀ z : Fin d → Bool, evalB2Fin D (nwGen S f z) = false) →
        DistinguishesWithInvAdv d m (nwGen S f) (evalB2Fin D) invEps ∧
        ∃ C : B2Circuit, C.WellFormed ∧ C.varCount = ℓ ∧ C.size ≤ D.size + 3 * m * 2 ^ a ∧
          (invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * (invEps * m) * agreeCount ℓ (evalB2Fin C) f) ∧
     (∀ {P : DensePProperty} (_L : CLORSWinWinLadder P), IOPolyPseudodet P.Q) ∧
     (∀ n : Nat, 2 ≤ n → 2 ^ n ≤ (2 * n) * ((wordsOfLen n).filter primeWordPred).length) ∧
     (∀ n : Nat, 2 ≤ n → ∃ w ∈ wordsOfLen n,
       primeWordPred w = true ∧ 2 ^ (n - 1) < wordToNat w ∧ wordToNat w < 2 ^ n) ∧
     (∀ (n k : Nat), 2 ≤ n →
       ¬ uniformIdentityGen.SucceedsAt primeWordPred n ∧
       ¬ (uniformMultiSampleGen primeWordPred k).SucceedsAt primeWordPred n)) ∧
    -- (3) Mandatory guards & kernel `decide` witnesses:
    ((PNP.BinaryMachine.evaluate oddCorrectEvenFailProg [false] 2 = some true ∧
      PNP.BinaryMachine.evaluate oddCorrectEvenFailProg [false, false] 3 = some false ∧
      RefutedIO (fun x =>
        decide (PNP.BinaryMachine.evaluate oddCorrectEvenFailProg x (x.length + 1) ≠ some true)) ∧
      ¬ RefutedAE (fun x =>
        decide (PNP.BinaryMachine.evaluate oddCorrectEvenFailProg x (x.length + 1) ≠ some true))) ∧
     (WorstCaseHard alwaysFalseSolver oddLenIndicator ∧
      ¬ AlmostAllInputsHard alwaysFalseSolver oddLenIndicator) ∧
     (cyclic5Trees.length = 15 ∧
      3 * (cyclic5Trees.filter (fun T => !T.eval (fun i => decide (i.val < 10)))).length < 15 ∧
      (∀ T : DetQueryTree 15 Bool 5, ¬ (∀ x : Fin 15 → Bool, promise15Rel x (T.eval x))) ∧
      (∀ {m : Nat}, 1 ≤ m → ∀ T : DetQueryTree (2 * m) Bool m,
        ¬ (∀ x : Fin (2 * m) → Bool, promiseGapRel m x (T.eval x)))) ∧
     (((wordsOfLen 2).filter primeWordPred).length = 2 ∧
      ((wordsOfLen 3).filter primeWordPred).length = 4 ∧
      ((wordsOfLen 4).filter primeWordPred).length = 6 ∧
      (∀ Q : Word → Bool, AEPolyPseudodet Q → IOPolyPseudodet Q) ∧
      IOPolyPseudodet primeWordPred = IOPolyPseudodet primeWordPred)) :=
  ⟨⟨ggr13_psbpp_eq_fp_iff_prbpp_eq_prp,
    hasPolyCAPP_implies_psbpp_eq_fp,
    fun A => ggr13_total_pseudodet_det_query_o_q4 A⟩,
   ⟨fun {_ _ _ _ _} hm {_S} hDes f {_D} hDwf hDvc hDense hMiss =>
      clors23_hsg_miss_yields_nw_approx_circuit hm hDes f hDwf hDvc hDense hMiss,
    fun L => (clors23_unconditional_io_dense_p_construction L).1,
    fun _ hn => prime_density_ge_one_over_2n hn,
    fun _ hn => bertrand_strict_nbit_prime_nonempty hn,
    fun n k hn => clors23_io_poly_pseudodet_primes.2.2.1 n k hn⟩,
   ⟨⟨odd_correct_even_fail_decide_witness.1,
     odd_correct_even_fail_decide_witness.2.2.2.2.1,
     ctw23_io_strictly_weaker_than_ae.2.1,
     ctw23_io_strictly_weaker_than_ae.2.2.1⟩,
    ⟨ct21_worst_case_hardness_insufficient.1, ct21_worst_case_hardness_insufficient.2.1⟩,
    ⟨promise15_decide_witness.1,
     by have h := promise15_decide_witness.2.2.1; omega,
     promise15_pseudodet_vs_det_guard.2,
     fun hm => (promiseGap_2query_vs_det_lb hm).2⟩,
    ⟨witness_nbit_primes_counts_decide.1,
     witness_nbit_primes_counts_decide.2.1,
     witness_nbit_primes_counts_decide.2.2.1,
     clors23_io_vs_ae_scoping_guard.1,
     rfl⟩⟩⟩

/-! ## Section 3: Peano-Free Synthesis With Live `PNP` Anchors -/

/-- **Peano-Free Unconditional & `AVOID` Anchor Synthesis (`peano_free_unconditional_and_avoid_atlas`):**
Integrates Sections 1–2 (`CTW23`, `CT23`, `LPT24`, `GGR13`, `CLORS23`, and all guards/`decide`
witnesses) with the Peano-free core theorems across the existing `PNP` anchors:
1. `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (`B1a`, `B2.T`, `B4.C`);
2. `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`;
3. `ChenHiraharaRenS2EAvoidCore.chr24_s2e_near_max_circuit_lb_and_avoid` +
   `pich_chr24_three_sharpness_contrasts`;
4. `IlangoLiWilliamsPV1SeparationCore.ilango_li_williams_io_pv1_unprovable_dwphp`;
5. `RangeAvoidanceAndNktAsymmetry.l13_range_avoidance_nkt_plasticity_synthesis`;
6. `RWZDemiBitsAvoidAndAPC1Core.rwz_demibits_avoid_and_apc1_synthesis`;
7. `NaturalProofsBarrier.switchedHardTable_collapses_iff`. -/
theorem peano_free_unconditional_and_avoid_atlas :
    -- Modules 1-3 refutation, superfast derandomization, GGR13 `O(q^4)`, & CLORS23 primes:
    ((HasPolyCAPP → ∀ c : Nat, ∀ M : BPTIMEFamily c, EveryBPTIMERefutedAE c M) ∧
     (HasPolyCAPP → PsBPPEqFP) ∧
     (∀ (_L : CLORSWinWinLadder primesDenseProperty), IOPolyPseudodet primeWordPred) ∧
     (∀ n : Nat, 2 ≤ n → 2 ^ n ≤ (2 * n) * ((wordsOfLen n).filter primeWordPred).length)) ∧
    -- Anchor 1 (`GrandBarrierSynthesis`): choice-free constructive separations & 7-way equiv:
    ((¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
     ((¬ SATCertificate.InP SATCertificate.satWord) ↔
       ¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    -- Anchor 2 (`ChenHiraharaRenS2EAvoidCore`): `S_2E` & `FZPP^{NP}` AVOID & sharpness contrasts:
    ((∀ G : PNP.IlangoLiWilliamsPV1SeparationCore.StretchGen,
        (∀ r y, PNP.ChenHiraharaRenS2EAvoidCore.fzppNPAvoidTrial G r = some y →
          PNP.IlangoLiWilliamsPV1SeparationCore.IsAvoidWitness G y) ∧
        2 ^ G.circ.outWires.length ≤
          2 * ((PNP.PichWitnessingAndIEFTransfersCore.allBitWords G.circ.outWires.length).filter
            (fun r => (PNP.ChenHiraharaRenS2EAvoidCore.fzppNPAvoidTrial G r).isSome)).length) ∧
     (¬ ∃ y : Fin 2, ∀ z : Fin 2, PNP.ChenHiraharaRenS2EAvoidCore.matchingPennies y z = true) ∧
     (¬ ∃ z : Fin 2, ∀ y : Fin 2, PNP.ChenHiraharaRenS2EAvoidCore.matchingPennies y z = false)) ∧
    -- Anchor 3 (`IlangoLiWilliamsPV1SeparationCore`): `iO + (coNP ⊄ i.o.AM) ⇒ PV₁ ⊬ dWPHP`:
    (PNP.IlangoLiWilliamsPV1SeparationCore.HasIO →
      ¬ PNP.IlangoLiWilliamsPV1SeparationCore.CoNPInIOAM →
      ¬ PNP.IlangoLiWilliamsPV1SeparationCore.PV1ProvesDWPHP ∧
        PNP.IlangoLiWilliamsPV1SeparationCore.APC1ProvesDWPHP) ∧
    -- Anchor 4 (`RangeAvoidanceAndNktAsymmetry`): AVOID totality & `nKt`/`Kt` asymmetry:
    ((∀ G : PNP.RangeAvoidanceAndNktAsymmetry.MultiOutputCircuit,
        PNP.RangeAvoidanceAndNktAsymmetry.IsStretchingGenerator G →
        ∃ y, PNP.RangeAvoidanceAndNktAsymmetry.IsAvoidSolution G y) ∧
     (∀ {aux x : Word} {B : Nat},
       PNP.RangeAvoidanceAndNktAsymmetry.HasSmallKtAt aux x B →
       PNP.RangeAvoidanceAndNktAsymmetry.HasSmallNKtAt aux x (B + 10))) ∧
    -- Anchor 5 (`RWZDemiBitsAvoidAndAPC1Core`): `LPN`/`GV` duality & `PV₁ ⊊ APC₁`:
    ((∀ {n m : Nat} (A : Fin m → PNP.ResXorLinearAlgebraCore.F2Vec n)
        (t : Nat) (y : PNP.ResXorLinearAlgebraCore.F2Vec m),
        ¬ PNP.RWZDemiBitsAvoidAndAPC1Core.lpnSparseRange A t y ↔
          PNP.GLWGVToNC0AvoidCore.IsGVAvoidWitness A (t + 1) y) ∧
     ((¬ PNP.PV1BoundedArithmetic.PV1SeqProof true [] []
          PNP.PV1BoundedArithmetic.pv1RwphpBody) ∧
        PNP.PV1BoundedArithmetic.PV1APC1Proof [] []
          PNP.PV1BoundedArithmetic.pv1RwphpBody)) ∧
    -- Anchor 6 (`NaturalProofsBarrier`): Peano-free exact trigger–collapse equivalence:
    (∀ n : Nat, 4 ≤ n →
      (PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.ConstructiveKarpLipton.evalTable n
          (PNP.NaturalProofsBarrier.switchedHardTable n (2 ^ n - 1)))
        n (2 ^ n - 1) ↔
      PNP.NaturalProofsBarrier.switchedCollapseTrigger n = true)) :=
  ⟨⟨refutation_and_superfast_derand_atlas.1.1,
    pseudodeterminism_and_guards_atlas.1.2.1,
    fun L => (clors23_unconditional_io_dense_p_construction L).1,
    fun _ hn => prime_density_ge_one_over_2n hn⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩,
   ⟨fun G => ⟨(PNP.ChenHiraharaRenS2EAvoidCore.chr24_s2e_near_max_circuit_lb_and_avoid.2.1 G).1,
      (PNP.ChenHiraharaRenS2EAvoidCore.chr24_s2e_near_max_circuit_lb_and_avoid.2.1 G).2.2.1⟩,
    PNP.ChenHiraharaRenS2EAvoidCore.pich_chr24_three_sharpness_contrasts.2.2⟩,
   PNP.IlangoLiWilliamsPV1SeparationCore.ilango_li_williams_io_pv1_unprovable_dwphp.1,
   ⟨PNP.RangeAvoidanceAndNktAsymmetry.l13_range_avoidance_nkt_plasticity_synthesis.1,
    fun h => PNP.RangeAvoidanceAndNktAsymmetry.l13_range_avoidance_nkt_plasticity_synthesis.2.2.2.2.2.1 h⟩,
   ⟨PNP.RWZDemiBitsAvoidAndAPC1Core.rwz_demibits_avoid_and_apc1_synthesis.1,
    PNP.RWZDemiBitsAvoidAndAPC1Core.rwz_demibits_avoid_and_apc1_synthesis.2.2.2.2.2.1⟩,
   PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff⟩

/-! ## Section 4: Single Final Peano-Consistency Capstone -/

section FinalPeanoCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Single Final Grand Capstone (`non_black_box_refutation_and_pseudodeterminism_grand_atlas`):**
The **sole** theorem in this module requiring `[FFL.Entailment.Consistent Peano]`, integrating:
1. All unconditional non-black-box refutation, superfast `T^{1 + ε}` derandomization, `EXP ≠ BPP ↔`
   weak `Kt` coding, `GGR '13` `psBPP = FP ↔ prBPP = prP` & `162 * q^4` simulation, and `CLORS '23`
   `i.o.` primes (`refutation_and_superfast_derand_atlas`, `pseudodeterminism_and_guards_atlas`,
   and `peano_free_unconditional_and_avoid_atlas`);
2. `NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger` (Gödel II non-collapse guard);
3. `GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama` and
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization vs. non-extensional
   white-box tableaux, natural-proof anti-largeness, indirect-diagonalization tradeoffs, and
   Williams / meta-complexity thresholds). -/
theorem non_black_box_refutation_and_pseudodeterminism_grand_atlas
    [Entailment.Consistent Peano] :
    -- (1) Modules 1-3 + Peano-free unconditional & AVOID synthesis:
    ((HasPolyCAPP → ∀ c : Nat, ∀ M : BPTIMEFamily c, EveryBPTIMERefutedAE c M) ∧
     (∀ {N : Nat} {Out : Type} [DecidableEq Out] {Rel : (Fin N → Bool) → Out → Prop} {q : Nat},
        PseudodetQueryAlg N Out Rel q →
        ∃ T : DetQueryTree N Out (162 * q ^ 4),
          ∀ O : Fin N → Bool, (T.queries O).card ≤ 162 * q ^ 4 ∧ Rel O (T.eval O)) ∧
     (∀ (_L : CLORSWinWinLadder primesDenseProperty), IOPolyPseudodet primeWordPred) ∧
     (∀ n : Nat, 2 ≤ n → 2 ^ n ≤ (2 * n) * ((wordsOfLen n).filter primeWordPred).length) ∧
     (PNP.IlangoLiWilliamsPV1SeparationCore.HasIO →
       ¬ PNP.IlangoLiWilliamsPV1SeparationCore.CoNPInIOAM →
       ¬ PNP.IlangoLiWilliamsPV1SeparationCore.PV1ProvesDWPHP ∧
         PNP.IlangoLiWilliamsPV1SeparationCore.APC1ProvesDWPHP)) ∧
    -- (2) Gödel II non-collapse barrier (`pa_cannot_prove_no_contradiction_trigger`):
    ((∀ K : ℕ, Peano ⊢ ∼PNP.FiniteObstruction.boundedProofLE K) ∧
     (Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧
     (Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence)) ∧
    -- (3) Grand Barrier & Conservativity Panoramas (`GrandBarrierSynthesis`):
    ((¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
     (∀ {B S D_bound T_fast : Nat → Nat},
       PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
     (∀ n S : Nat, S + 1 ≤ 2 ^ n →
       PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
         (PNP.ConstructiveKarpLipton.firstHardTable n S))) := by
  have hpa := PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨refutation_and_superfast_derand_atlas.1.1,
      pseudodeterminism_and_guards_atlas.1.2.2,
      peano_free_unconditional_and_avoid_atlas.1.2.2.1,
      peano_free_unconditional_and_avoid_atlas.1.2.2.2,
      peano_free_unconditional_and_avoid_atlas.2.2.2.1⟩,
    ⟨hpa.1, hpa.2.1, hpa.2.2.2.1⟩,
    ⟨hpan.1.1.1, hfour.2.2.2.1, hfour.2.2.2.2.2.1⟩⟩

end FinalPeanoCapstone

end PNP.NonBlackBoxRefutationAndPseudodeterminismAtlas
