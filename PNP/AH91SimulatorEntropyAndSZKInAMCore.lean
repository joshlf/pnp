/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AH91StatDistAndSZKModelCore
import PNP.MerlinArthurProofSystemsAndCollapse

/-!
# Aiello–Håstad (1991) Core Theorems: Simulator-Coin Entropy Analysis, `SZK ⊆ AM ∩ co-AM`, and `PH` Collapse

This module formalizes the core simulator-coin vs. real-transcript analysis and flagship theorems
of William Aiello and Johan Håstad, *"Statistical zero-knowledge languages can be recognized in
two rounds"*, *Journal of Computer and System Sciences* **42**(3):327–345, 1991
(`doi:10.1016/0022-0000(91)90006-q`).

## Contents

1. **Simulator-Coin vs. Real-Transcript Analysis (Section 1):**
   - Decomposes simulator transcripts into verifier coins and prover replies (`simAccEvent`,
     `simAccProb`, `simCoinDist`, `accCoinFinset`).
   - Proves that the real transcript's coin marginal is exact uniform
     (`realTranscript_fst_eq_uniform`), hence `statDist (simCoinDist S x) uniform ≤ δ` on YES
     instances (`simCoinDist_statDist_uniform_le`) and `Pr_S[accept] ≥ c - δ`
     (`simAccProb_ge_of_szk`).
   - Proves the heavy-coin / fake-prover ratio and density bounds:
     - YES-instance heavy-coin tail bound (`yes_heavyCoinMass_le`, `yes_heavyCoinMass_two_le`),
     - NO-instance heavy-coin forcing (`no_reject_or_heavyCoin_ge`),
     - Exact heavy-coin / fake-prover ratio (`heavyCoin_fakeProver_ratio`),
     - Accepting-coin cardinality dichotomy (`accCoinFinset_card_ge_of_yes`,
       `accCoinFinset_card_le_of_no`).
2. **General `k`-Round Private-Coin Mimicking-Prover & Statistical-Gap Analysis (Section 2):**
   - Constructs the simulator-derived mimicking prover `kRoundMimicProver` for any `k`-round
     private-coin verifier `KRoundVerifier k R A B` and simulator distribution `D_sim`.
   - Proves the `k`-round hybrid coupling bound (`kRound_mimicProver_statDist_le`):
     `statDist (kRoundRealTranscript V P₀) D_sim ≤ δ` implies
     `statDist (kRoundRealTranscript V (kRoundMimicProver V D_sim)) (kRoundRealTranscript V P₀) ≤ 2 * k * δ`
     and `statDist (kRoundRealTranscript V (kRoundMimicProver V D_sim)) D_sim ≤ (2 * k + 1) * δ`.
   - Proves the `k`-round NO-instance statistical gap (`kRound_no_instance_statDist_gap`): soundness
     `≤ ε` forces either `Pr_{D_sim}[accept] ≤ 1/2` or
     `1/2 - ε ≤ statDist D_sim (kRoundRealTranscript V (kRoundMimicProver V D_sim))`.
3. **Flagship Theorem 1 — `SZK ⊆ AM` (`ah91_szk_subset_am`, Section 3):**
   - Builds the certified `CorePolyTimeFn` `2`-round Goldwasser–Sipser `AMProtocol` over the
     `4`-bit-padded accepting simulator-coin set, proving `InSZKParams c s δ L → InAM L` whenever
     `1/2 ≤ c - δ` and `32 * s ≤ 1`, and hence `ah91_szk_subset_am : InSZK L → InAM L`.
4. **Flagship Theorem 2 — `SZK ⊆ co-AM` (`ah91_szk_subset_co_am`, Section 4):**
   - Builds the certified `CorePolyTimeFn` `2`-round `AMProtocol` for `langCompl L`: Arthur draws
     a simulator coin `ω` and a `gf2Hash` key `h`, accepting immediately if `S(x, ω)` rejects and
     otherwise checking Merlin's Goldwasser–Sipser lower-bound witness for the heavy-coin preimage
     set `{ω' | S.simCoin x ω' = S.simCoin x ω}`. Proves `InSZKParams c s δ L → InCoAM L` under
     `1024 * s ≤ 1` and `(1 - c) + 3 * δ ≤ 1/8`, yielding `ah91_szk_subset_co_am : InSZK L → InCoAM L`.
5. **Unified Main Theorem & Structural Barrier Corollary (Section 5):**
   - `ah91_szk_subset_am_inter_co_am : ∀ L, InSZK L → InAM L ∧ InCoAM L`.
   - `ah91_inAM_implies_inBM_AM : InAM L → MerlinArthurProofSystems.InBM_AM L`.
   - `ah91_szk_np_complete_implies_ph_collapse`: if any `L ∈ InSZK` is `CorePolyTimeFn`-many-one
     hard for `InNP`, then `coNP ⊆ AM` and the Polynomial Hierarchy collapses to `Σ₂ᵖ = Π₂ᵖ`
     (alongside `coNP ⊆ NP/poly` and `satWord ∈ coNP/poly`).
-/

set_option autoImplicit false

namespace PNP.AH91SimulatorEntropyAndSZKInAMCore

open scoped BigOperators
open PNP.HeytingRefutationLattice
  (pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn core_id core_const core_comp core_pair core_fst core_snd core_fst_of core_snd_of
    core_append core_iteBool core_consBit_of)
open PNP.PolyTimeTransducerBridge
  (inBM_P_iff_satInP inBM_P_iff_corePolyTimeFn_singleton)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.ImpagliazzoFiveWorldsCore
  (InNP gf2Hash gf2Hash_length core_gf2Hash takeUnary takeUnary_eq dropUnary dropUnary_eq
    core_takeUnary core_dropUnary)
open PNP.BogdanovTrevisanAMDerandCore
  (InCoNP InNPPoly InCoNPPoly gf2ZeroCount gf2Hash_zero_miss_ub gf2Hash_zero_any_ub
    wordsOfLen_add_eq_flatMap btUnaryMul btUnaryMul_len core_btUnaryMul
    core_andBit core_orBit core_notBit core_eqBit core_polyUnary core_lenEqPoly)
open PNP.SecondOrderPHHierarchy
  (InBM_SigmaP InBM_PiP InBM_PH)
open PNP.MerlinArthurProofSystems
  (AMProofSystem PolyBoundedAMProofs InBM_AM coNP_in_AM_implies_ph_collapse_sigma2)
open PNP.AH91StatDistAndSZKModelCore

/-! ## Section 1: Simulator-Coin vs. Real-Transcript Analysis -/

/-- Accepting simulator event on simulator coin index `ω : Fin (2 ^ S.sLen x)`. -/
def simAccEvent {V : InteractiveSystem} (S : TranscriptSimulator V) (x : Word)
    (ω : Fin (2 ^ S.sLen x)) : Bool :=
  transcriptAcceptEvent V x (S.evalIdx x ω)

/-- Exact probability that simulator `S` outputs an accepting transcript on input `x`. -/
def simAccProb {V : InteractiveSystem} (S : TranscriptSimulator V) (x : Word) : ℚ :=
  probEvent (simTranscript S x) (transcriptAcceptEvent V x)

/-- Simulator's marginal distribution on verifier coins `Fin (2 ^ V.rLen x)`. -/
def simCoinDist {V : InteractiveSystem} (S : TranscriptSimulator V) (x : Word) :
    FinDist (Fin (2 ^ V.rLen x)) :=
  pushforward Prod.fst (simTranscript S x)

/-- Exact formula for `simAccProb S x` as a fraction of simulator coins `ω ∈ Fin (2 ^ S.sLen x)`. -/
theorem simAccProb_eq_card_div {V : InteractiveSystem} (S : TranscriptSimulator V) (x : Word) :
    simAccProb S x =
      ((Finset.univ.filter (fun ω : Fin (2 ^ S.sLen x) => simAccEvent S x ω = true)).card : ℚ) /
        ((2 : ℚ) ^ S.sLen x) := by
  unfold simAccProb simTranscript
  rw [probEvent_pushforward]
  unfold probEvent uniformDist simAccEvent
  simp only [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_one_div]

/-- Exact formula for `(simCoinDist S x).prob r` as the fraction of simulator coins mapping to `r`. -/
theorem simCoinDist_prob_eq {V : InteractiveSystem} (S : TranscriptSimulator V)
    (x : Word) (r : Fin (2 ^ V.rLen x)) :
    (simCoinDist S x).prob r =
      ((Finset.univ.filter (fun ω : Fin (2 ^ S.sLen x) => (S.evalIdx x ω).1 = r)).card : ℚ) /
        ((2 : ℚ) ^ S.sLen x) := by
  have hpush :
      (simCoinDist S x).prob r =
        probEvent (simTranscript S x) (fun rm => decide (rm.1 = r)) := by
    unfold simCoinDist pushforward probEvent
    simp only [decide_eq_true_eq]
  rw [hpush]
  unfold simTranscript
  rw [probEvent_pushforward]
  unfold probEvent uniformDist
  simp only [decide_eq_true_eq, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_one_div]

/-- The marginal distribution of verifier coins in any real interaction `realTranscript V P x` is
exact uniform over `Fin (2 ^ V.rLen x)`. -/
theorem realTranscript_fst_eq_uniform (V : InteractiveSystem) (P : HonestProver V) (x : Word) :
    pushforward Prod.fst (realTranscript V P x) = uniformDist (Fin (2 ^ V.rLen x)) := by
  cases h : pushforward Prod.fst (realTranscript V P x) with
  | mk p hp hsum =>
      have hpeq : p = (uniformDist (Fin (2 ^ V.rLen x))).prob := by
        funext r
        have hr : p r = (pushforward Prod.fst (realTranscript V P x)).prob r := by rw [h]
        rw [hr]
        unfold pushforward realTranscript uniformDist
        simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        have hfilt :
            Finset.univ.filter (fun rm : Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x) => rm.1 = r) =
              Finset.univ.image (fun m : Fin (2 ^ V.mLen x) => (r, m)) := by
          ext ⟨r', m⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun heq => ⟨m, heq.symm, rfl⟩, fun ⟨_, hr', _⟩ => hr'.symm⟩
        rw [hfilt, Finset.sum_image (fun _ _ _ _ heq => (Prod.mk.inj heq).2),
          ← Finset.mul_sum, (P.reply x r).sum_eq_one, mul_one]
      cases hpeq
      rfl

/-- By the data-processing inequality, `statDist (simCoinDist S x) uniform` is bounded by
`statDist (realTranscript V P x) (simTranscript S x)`. -/
theorem simCoinDist_statDist_uniform_le {V : InteractiveSystem} (P : HonestProver V)
    (S : TranscriptSimulator V) (x : Word) :
    statDist (simCoinDist S x) (uniformDist (Fin (2 ^ V.rLen x))) ≤
      statDist (realTranscript V P x) (simTranscript S x) := by
  rw [statDist_comm (realTranscript V P x) (simTranscript S x),
    ← realTranscript_fst_eq_uniform V P x]
  exact statDist_pushforward_le Prod.fst (simTranscript S x) (realTranscript V P x)

/-- On any YES instance where `c ≤ realAcceptProb V P x` and
`statDist (realTranscript V P x) (simTranscript S x) ≤ δ`, the simulator accepts with probability
at least `c - δ`. -/
theorem simAccProb_ge_of_szk {V : InteractiveSystem} {P : HonestProver V}
    {S : TranscriptSimulator V} {x : Word} {c δ : ℚ}
    (hcomp : c ≤ realAcceptProb V P x)
    (hzk : statDist (realTranscript V P x) (simTranscript S x) ≤ δ) :
    c - δ ≤ simAccProb S x := by
  have hlip := abs_probEvent_sub_le_statDist (realTranscript V P x) (simTranscript S x)
    (transcriptAcceptEvent V x)
  rw [abs_le] at hlip
  unfold realAcceptProb simAccProb at *
  linarith

/-- **YES-Instance Heavy-Coin Tail Bound (`yes_heavyCoinMass_le`):**
If `statDist (simCoinDist S x) uniform ≤ δ` and `1 < K`, then the simulator's probability of
landing on a verifier coin `r` with `(simCoinDist S x).prob r > K / 2^{rLen x}` is at most
`(K / (K - 1)) * δ`. -/
theorem yes_heavyCoinMass_le {V : InteractiveSystem} (S : TranscriptSimulator V) (x : Word)
    {K δ : ℚ} (hK : 1 < K)
    (hdist : statDist (simCoinDist S x) (uniformDist (Fin (2 ^ V.rLen x))) ≤ δ) :
    probEvent (simCoinDist S x)
        (fun r => decide (K / ((2 : ℚ) ^ V.rLen x) < (simCoinDist S x).prob r)) ≤
      (K / (K - 1)) * δ := by
  let U := uniformDist (Fin (2 ^ V.rLen x))
  let A : Finset (Fin (2 ^ V.rLen x)) :=
    Finset.univ.filter (fun r => decide (K / ((2 : ℚ) ^ V.rLen x) < (simCoinDist S x).prob r) = true)
  have hKpos : 0 < K := by linarith
  have hKm1 : 0 < K - 1 := by linarith
  have hterm : ∀ r ∈ A,
      ((K - 1) / K) * (simCoinDist S x).prob r ≤ (simCoinDist S x).prob r - U.prob r := by
    intro r hr
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hr
    have hU : U.prob r = (1 : ℚ) / ((2 : ℚ) ^ V.rLen x) := by
      simp [U, uniformDist]
    rw [hU]
    have hmul : K * ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) < (simCoinDist S x).prob r := by
      simpa only [mul_one_div] using hr
    have hdiv : (1 : ℚ) / ((2 : ℚ) ^ V.rLen x) < (simCoinDist S x).prob r / K := by
      rw [lt_div_iff₀ hKpos]
      linarith
    have hid : ((K - 1) / K) * (simCoinDist S x).prob r =
        (simCoinDist S x).prob r - (simCoinDist S x).prob r / K := by
      field_simp [ne_of_gt hKpos]
    linarith
  have hsum :
      ((K - 1) / K) * ∑ r ∈ A, (simCoinDist S x).prob r ≤
        ∑ r ∈ A, ((simCoinDist S x).prob r - U.prob r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsub := sum_sub_le_statDist (simCoinDist S x) U A
  have hle : ((K - 1) / K) * probEvent (simCoinDist S x)
      (fun r => decide (K / ((2 : ℚ) ^ V.rLen x) < (simCoinDist S x).prob r)) ≤ δ :=
    le_trans hsum (le_trans hsub hdist)
  have hfac : 0 < K / (K - 1) := div_pos hKpos hKm1
  have hmul_le := mul_le_mul_of_nonneg_left hle (le_of_lt hfac)
  have hcancel : (K / (K - 1)) * ((K - 1) / K) = 1 := by
    field_simp [ne_of_gt hKpos, ne_of_gt hKm1]
  linarith [show (K / (K - 1)) * (((K - 1) / K) *
      probEvent (simCoinDist S x)
        (fun r => decide (K / ((2 : ℚ) ^ V.rLen x) < (simCoinDist S x).prob r))) =
      probEvent (simCoinDist S x)
        (fun r => decide (K / ((2 : ℚ) ^ V.rLen x) < (simCoinDist S x).prob r)) by
    rw [← mul_assoc, hcancel, one_mul]]

/-- Specialization of `yes_heavyCoinMass_le` to `K = 2`: `Pr[simCoinDist(r) > 2 / 2^{rLen}] ≤ 2 * δ`. -/
theorem yes_heavyCoinMass_two_le {V : InteractiveSystem} (S : TranscriptSimulator V) (x : Word)
    {δ : ℚ} (hdist : statDist (simCoinDist S x) (uniformDist (Fin (2 ^ V.rLen x))) ≤ δ) :
    probEvent (simCoinDist S x)
        (fun r => decide ((2 : ℚ) / ((2 : ℚ) ^ V.rLen x) < (simCoinDist S x).prob r)) ≤
      2 * δ := by
  have h := yes_heavyCoinMass_le S x (K := 2) (by norm_num) hdist
  linarith [show ((2 : ℚ) / (2 - 1)) * δ = 2 * δ by ring]

/-- **NO-Instance Heavy-Coin Forcing (`no_reject_or_heavyCoin_ge`):**
Whenever `maxProverAcc V x ≤ s` and `0 ≤ M`, the simulator either outputs a rejecting transcript
or lands on a heavy verifier coin (`(simCoinDist S x).prob r ≥ M / 2^{rLen x}`) with probability
at least `1 - M * s`. -/
theorem no_reject_or_heavyCoin_ge {V : InteractiveSystem} (S : TranscriptSimulator V) (x : Word)
    {s M : ℚ} (hM : 0 ≤ M) (hsnd : maxProverAcc V x ≤ s) :
    1 - M * s ≤
      probEvent (uniformDist (Fin (2 ^ S.sLen x))) (fun ω =>
        !(simAccEvent S x ω) ||
          decide (M / ((2 : ℚ) ^ V.rLen x) ≤ (simCoinDist S x).prob (S.evalIdx x ω).1)) := by
  let E_good : Fin (2 ^ S.sLen x) → Bool := fun ω =>
    !(simAccEvent S x ω) ||
      decide (M / ((2 : ℚ) ^ V.rLen x) ≤ (simCoinDist S x).prob (S.evalIdx x ω).1)
  let E_bad : Fin (2 ^ S.sLen x) → Bool := fun ω => !(E_good ω)
  have hcompl := probEvent_add_compl (uniformDist (Fin (2 ^ S.sLen x))) E_good
  let AccR : Finset (Fin (2 ^ V.rLen x)) :=
    Finset.univ.filter (fun r => ∃ m : Fin (2 ^ V.mLen x), transcriptAcceptEvent V x (r, m) = true)
  let LightAccR : Finset (Fin (2 ^ V.rLen x)) :=
    AccR.filter (fun r => (simCoinDist S x).prob r < M / ((2 : ℚ) ^ V.rLen x))
  have hbad_le_light :
      probEvent (uniformDist (Fin (2 ^ S.sLen x))) E_bad ≤
        ∑ r ∈ LightAccR, (simCoinDist S x).prob r := by
    have h1 :
        probEvent (uniformDist (Fin (2 ^ S.sLen x))) E_bad ≤
          probEvent (uniformDist (Fin (2 ^ S.sLen x)))
            (fun ω => decide ((S.evalIdx x ω).1 ∈ LightAccR)) := by
      refine probEvent_mono _ fun ω hω => ?_
      simp only [E_bad, E_good, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false',
        decide_eq_false_iff_not, not_le] at hω
      simp only [decide_eq_true_eq, LightAccR, AccR, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨(S.evalIdx x ω).2, hω.1⟩, hω.2⟩
    have h2 :
        probEvent (uniformDist (Fin (2 ^ S.sLen x)))
            (fun ω => decide ((S.evalIdx x ω).1 ∈ LightAccR)) =
          ∑ r ∈ LightAccR, (simCoinDist S x).prob r := by
      have hpush :
          probEvent (simCoinDist S x) (fun r => decide (r ∈ LightAccR)) =
            probEvent (uniformDist (Fin (2 ^ S.sLen x)))
              (fun ω => decide ((S.evalIdx x ω).1 ∈ LightAccR)) := by
        unfold simCoinDist simTranscript
        rw [probEvent_pushforward, probEvent_pushforward]
      rw [← hpush]
      unfold probEvent
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r
      simp
    exact le_trans h1 (le_of_eq h2)
  have hlight_le :
      ∑ r ∈ LightAccR, (simCoinDist S x).prob r ≤ M * maxProverAcc V x := by
    calc
      ∑ r ∈ LightAccR, (simCoinDist S x).prob r
          ≤ ∑ _r ∈ LightAccR, (M / ((2 : ℚ) ^ V.rLen x)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            exact le_of_lt (Finset.mem_filter.mp hr).2
      _ = (LightAccR.card : ℚ) * (M / ((2 : ℚ) ^ V.rLen x)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (AccR.card : ℚ) * (M / ((2 : ℚ) ^ V.rLen x)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_filter_le AccR _
      _ = M * maxProverAcc V x := by
            unfold maxProverAcc
            dsimp only [AccR]
            ring
  have hMs : M * maxProverAcc V x ≤ M * s := mul_le_mul_of_nonneg_left hsnd hM
  have hbad_le : probEvent (uniformDist (Fin (2 ^ S.sLen x))) E_bad ≤ M * s :=
    le_trans hbad_le_light (le_trans hlight_le hMs)
  linarith

/-- **Heavy-Coin / Fake-Prover Ratio (`heavyCoin_fakeProver_ratio`):**
Whenever `maxProverAcc V x > 0` and `simAccProb S x > 0`, there exists an accepting verifier coin
`r` whose simulator probability exceeds the uniform probability `1 / 2^{rLen x}` by at least the
factor `simAccProb S x / maxProverAcc V x`. -/
theorem heavyCoin_fakeProver_ratio {V : InteractiveSystem} (S : TranscriptSimulator V) (x : Word)
    (hmax : 0 < maxProverAcc V x) (hsim : 0 < simAccProb S x) :
    ∃ r : Fin (2 ^ V.rLen x),
      (∃ m : Fin (2 ^ V.mLen x), transcriptAcceptEvent V x (r, m) = true) ∧
      (simAccProb S x / maxProverAcc V x) * ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) ≤
        (simCoinDist S x).prob r := by
  let AccR : Finset (Fin (2 ^ V.rLen x)) :=
    Finset.univ.filter (fun r => ∃ m : Fin (2 ^ V.mLen x), transcriptAcceptEvent V x (r, m) = true)
  have hcard_pos : 0 < AccR.card := by
    unfold maxProverAcc at hmax
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ V.rLen x := by positivity
    have hnum : (0 : ℚ) < (AccR.card : ℚ) := (div_pos_iff_of_pos_right h2pos).mp hmax
    exact_mod_cast hnum
  have hsim_le_accR : simAccProb S x ≤ ∑ r ∈ AccR, (simCoinDist S x).prob r := by
    have h1 :
        probEvent (simTranscript S x) (transcriptAcceptEvent V x) ≤
          probEvent (simTranscript S x) (fun rm => decide (rm.1 ∈ AccR)) := by
      refine probEvent_mono _ fun ⟨r, m⟩ hrm => ?_
      simp only [decide_eq_true_eq, AccR, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨m, hrm⟩
    have h2 :
        probEvent (simTranscript S x) (fun rm => decide (rm.1 ∈ AccR)) =
          ∑ r ∈ AccR, (simCoinDist S x).prob r := by
      have hpush :
          probEvent (simCoinDist S x) (fun r => decide (r ∈ AccR)) =
            probEvent (simTranscript S x) (fun rm => decide (rm.1 ∈ AccR)) :=
        probEvent_pushforward Prod.fst (simTranscript S x) (fun r => decide (r ∈ AccR))
      rw [← hpush]
      unfold probEvent
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp
    exact le_trans h1 (le_of_eq h2)
  by_contra hnone
  push Not at hnone
  have hstrict :
      ∑ r ∈ AccR, (simCoinDist S x).prob r <
        ∑ _r ∈ AccR, (simAccProb S x / maxProverAcc V x) * ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hcard_pos) fun r hr => ?_
    have hr' := (Finset.mem_filter.mp hr).2
    exact hnone r hr'
  have heval :
      ∑ _r ∈ AccR, (simAccProb S x / maxProverAcc V x) * ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) =
        simAccProb S x := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hmax_eq : maxProverAcc V x = (AccR.card : ℚ) / ((2 : ℚ) ^ V.rLen x) := rfl
    have hmax_ne : maxProverAcc V x ≠ 0 := ne_of_gt hmax
    have h2ne : ((2 : ℚ) ^ V.rLen x) ≠ 0 := by positivity
    rw [hmax_eq] at hmax_ne ⊢
    field_simp [hmax_ne, h2ne]
  linarith

/-- Finset of distinct verifier coins `r : Fin (2 ^ V.rLen x)` that appear in at least one
accepting transcript produced by simulator `S` on input `x`. -/
def accCoinFinset {V : InteractiveSystem} (S : TranscriptSimulator V) (x : Word) :
    Finset (Fin (2 ^ V.rLen x)) :=
  Finset.univ.filter (fun r =>
    ∃ ω : Fin (2 ^ S.sLen x), (S.evalIdx x ω).1 = r ∧ simAccEvent S x ω = true)

/-- YES-instance lower bound on `|accCoinFinset S x|`:
`(c - δ) * 2^{rLen x} ≤ (accCoinFinset S x).card`. -/
theorem accCoinFinset_card_ge_of_yes {V : InteractiveSystem} {P : HonestProver V}
    {S : TranscriptSimulator V} {x : Word} {c δ : ℚ}
    (hcomp : c ≤ realAcceptProb V P x)
    (hzk : statDist (realTranscript V P x) (simTranscript S x) ≤ δ) :
    (c - δ) * ((2 : ℚ) ^ V.rLen x) ≤ ((accCoinFinset S x).card : ℚ) := by
  let F : Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x) → Bool := fun rm =>
    transcriptAcceptEvent V x rm && !(decide (rm.1 ∈ accCoinFinset S x))
  have hsim_zero : probEvent (simTranscript S x) F = 0 := by
    unfold simTranscript
    rw [probEvent_pushforward]
    unfold probEvent
    refine Finset.sum_eq_zero fun ω hω => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hω
    exfalso
    exact hω.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ω, rfl, hω.1⟩⟩)
  have hlip := abs_probEvent_sub_le_statDist (realTranscript V P x) (simTranscript S x) F
  rw [hsim_zero, sub_zero, abs_le] at hlip
  have hreal_F : probEvent (realTranscript V P x) F ≤ δ := le_trans hlip.2 hzk
  have hreal_split :
      realAcceptProb V P x ≤
        probEvent (realTranscript V P x) (fun rm => decide (rm.1 ∈ accCoinFinset S x)) +
          probEvent (realTranscript V P x) F := by
    have hor :
        realAcceptProb V P x ≤
          probEvent (realTranscript V P x)
            (fun rm => decide (rm.1 ∈ accCoinFinset S x) || F rm) := by
      refine probEvent_mono _ fun rm hrm => ?_
      by_cases hmem : rm.1 ∈ accCoinFinset S x
      · simp [hmem]
      · simp [F, hrm, hmem]
    exact le_trans hor (probEvent_or_le _ _ _)
  have hreal_acc :
      probEvent (realTranscript V P x) (fun rm => decide (rm.1 ∈ accCoinFinset S x)) =
        ((accCoinFinset S x).card : ℚ) / ((2 : ℚ) ^ V.rLen x) := by
    have hpush :
        probEvent (pushforward Prod.fst (realTranscript V P x))
            (fun r => decide (r ∈ accCoinFinset S x)) =
          probEvent (realTranscript V P x) (fun rm => decide (rm.1 ∈ accCoinFinset S x)) :=
      probEvent_pushforward Prod.fst (realTranscript V P x) _
    rw [← hpush, realTranscript_fst_eq_uniform]
    unfold probEvent uniformDist
    have hfilt :
        Finset.univ.filter (fun r : Fin (2 ^ V.rLen x) => decide (r ∈ accCoinFinset S x) = true) =
          accCoinFinset S x := by
      ext r; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div]
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ V.rLen x := by positivity
  have hdiv : c - δ ≤ ((accCoinFinset S x).card : ℚ) / ((2 : ℚ) ^ V.rLen x) := by
    linarith
  exact (le_div_iff₀ h2pos).mp hdiv

/-- NO-instance upper bound on `|accCoinFinset S x|`:
`(accCoinFinset S x).card ≤ s * 2^{rLen x}` whenever `maxProverAcc V x ≤ s`. -/
theorem accCoinFinset_card_le_of_no {V : InteractiveSystem} (S : TranscriptSimulator V)
    {x : Word} {s : ℚ} (hsnd : maxProverAcc V x ≤ s) :
    ((accCoinFinset S x).card : ℚ) ≤ s * ((2 : ℚ) ^ V.rLen x) := by
  have hsub :
      accCoinFinset S x ⊆
        Finset.univ.filter (fun r : Fin (2 ^ V.rLen x) =>
          ∃ m : Fin (2 ^ V.mLen x), transcriptAcceptEvent V x (r, m) = true) := by
    intro r hr
    simp only [accCoinFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rcases hr with ⟨ω, hrw, hacc⟩
    refine ⟨(S.evalIdx x ω).2, ?_⟩
    rw [← hrw]
    exact hacc
  have hcard :
      ((accCoinFinset S x).card : ℚ) / ((2 : ℚ) ^ V.rLen x) ≤ maxProverAcc V x := by
    unfold maxProverAcc
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ V.rLen x := by positivity
    rw [div_le_div_iff_of_pos_right h2pos]
    exact_mod_cast Finset.card_le_card hsub
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ V.rLen x := by positivity
  exact (div_le_iff₀ h2pos).mp (le_trans hcard hsnd)

/-! ## Section 2: General `k`-Round Private-Coin Mimicking-Prover & Statistical-Gap Analysis -/

/-- Marginal probability of public prefix `(pref, a)` at round `i` under a `k`-round view
distribution `D`. -/
def kRoundHistProb {k R A B : Nat} (D : FinDist (Fin R × KRoundConv k A B))
    (i : Fin k) (pref : KRoundPrefix i.val A B) (a : Fin A) : ℚ :=
  ∑ rm ∈ Finset.univ.filter (fun rm : Fin R × KRoundConv k A B =>
      kRoundTake rm.2 (Nat.le_of_lt i.isLt) = pref ∧ (rm.2 i).1 = a), D.prob rm

/-- Joint probability of public prefix `(pref, a)` and round-`i` reply `b` under `D`. -/
def kRoundJointProb {k R A B : Nat} (D : FinDist (Fin R × KRoundConv k A B))
    (i : Fin k) (pref : KRoundPrefix i.val A B) (a : Fin A) (b : Fin B) : ℚ :=
  ∑ rm ∈ Finset.univ.filter (fun rm : Fin R × KRoundConv k A B =>
      kRoundTake rm.2 (Nat.le_of_lt i.isLt) = pref ∧ (rm.2 i).1 = a ∧ (rm.2 i).2 = b), D.prob rm

/-- Marginalization identity: `∑ b, kRoundJointProb D i pref a b = kRoundHistProb D i pref a`. -/
theorem kRoundJointProb_sum {k R A B : Nat} (D : FinDist (Fin R × KRoundConv k A B))
    (i : Fin k) (pref : KRoundPrefix i.val A B) (a : Fin A) :
    ∑ b : Fin B, kRoundJointProb D i pref a b = kRoundHistProb D i pref a := by
  unfold kRoundJointProb kRoundHistProb
  have h1 :
      ∑ b : Fin B,
        ∑ rm ∈ Finset.univ.filter (fun rm : Fin R × KRoundConv k A B =>
            kRoundTake rm.2 (Nat.le_of_lt i.isLt) = pref ∧ (rm.2 i).1 = a ∧ (rm.2 i).2 = b),
          D.prob rm =
      ∑ b : Fin B,
        ∑ rm ∈ (Finset.univ.filter (fun rm : Fin R × KRoundConv k A B =>
            kRoundTake rm.2 (Nat.le_of_lt i.isLt) = pref ∧ (rm.2 i).1 = a)).filter
              (fun rm => (rm.2 i).2 = b), D.prob rm := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr ?_ (fun _ _ => rfl)
    ext rm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [h1]
  exact Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun rm : Fin R × KRoundConv k A B =>
      kRoundTake rm.2 (Nat.le_of_lt i.isLt) = pref ∧ (rm.2 i).1 = a))
    (t := Finset.univ) (g := fun rm => (rm.2 i).2) (f := D.prob) (fun _ _ => Finset.mem_univ _)

/-- Aiello–Håstad mimicking prover `kRoundMimicProver`: at round `i`, given public history
`(pref, a)`, samples `b` from the exact conditional distribution of `D_sim` (falling back to
uniform on `Fin B` when `kRoundHistProb D_sim i pref a = 0`). -/
def kRoundMimicProver {k R A B : Nat} (V : KRoundVerifier k R A B)
    (D_sim : FinDist (Fin R × KRoundConv k A B)) : KRoundProver k A B where
  reply := fun i pref a =>
    if h : kRoundHistProb D_sim i pref a = 0 then
      have : Nonempty (Fin B) := ⟨⟨0, V.B_pos⟩⟩
      uniformDist (Fin B)
    else
      { prob := fun b => kRoundJointProb D_sim i pref a b / kRoundHistProb D_sim i pref a
        nonneg := fun b => div_nonneg
          (Finset.sum_nonneg fun _ _ => D_sim.nonneg _)
          (Finset.sum_nonneg fun _ _ => D_sim.nonneg _)
        sum_eq_one := by
          rw [← Finset.sum_div, kRoundJointProb_sum, div_self h] }

/-- For every public history `(pref, a)` and reply `b`, `kRoundMimicProver` satisfies
`kRoundHistProb D_sim i pref a * (kRoundMimicProver V D_sim).reply i pref a b =
kRoundJointProb D_sim i pref a b` (holding identically even when `kRoundHistProb = 0`). -/
theorem kRoundMimicProver_mul_hist {k R A B : Nat} (V : KRoundVerifier k R A B)
    (D_sim : FinDist (Fin R × KRoundConv k A B))
    (i : Fin k) (pref : KRoundPrefix i.val A B) (a : Fin A) (b : Fin B) :
    kRoundHistProb D_sim i pref a * ((kRoundMimicProver V D_sim).reply i pref a).prob b =
      kRoundJointProb D_sim i pref a b := by
  unfold kRoundMimicProver
  dsimp only
  split_ifs with h0
  · rw [h0, zero_mul]
    have hnonneg : ∀ b' : Fin B, 0 ≤ kRoundJointProb D_sim i pref a b' := fun _ =>
      Finset.sum_nonneg fun _ _ => D_sim.nonneg _
    have hle : kRoundJointProb D_sim i pref a b ≤ ∑ b' : Fin B, kRoundJointProb D_sim i pref a b' :=
      Finset.single_le_sum (fun b' _ => hnonneg b') (Finset.mem_univ b)
    rw [kRoundJointProb_sum, h0] at hle
    exact (le_antisymm hle (hnonneg b)).symm
  · exact mul_div_cancel₀ _ h0

/-- First `n` rounds of verifier-consistent conversation generated by coins `r` and replies `b`. -/
private def kRoundRunPref {k R A B : Nat} (V : KRoundVerifier k R A B) (r : Fin R)
    {n : Nat} (hn : n ≤ k) (b : Fin n → Fin B) : KRoundPrefix n A B :=
  fun t => (V.msg ⟨t.val, lt_of_lt_of_le t.isLt hn⟩ r (fun v => b ⟨v.val, lt_trans v.isLt t.isLt⟩), b t)

/-- Prefix restriction of a `n`-round public transcript to its first `m ≤ n` rounds. -/
private def kRoundTakePref {n m A B : Nat} (p : KRoundPrefix n A B) (hm : m ≤ n) :
    KRoundPrefix m A B :=
  fun t => p ⟨t.val, lt_of_lt_of_le t.isLt hm⟩

/-- Product of prover reply probabilities over the first `n ≤ k` rounds along reply vector `b`. -/
private def kRoundPrefixProb {k R A B : Nat} (V : KRoundVerifier k R A B)
    (P : KRoundProver k A B) (r : Fin R) {n : Nat} (hn : n ≤ k) (b : Fin n → Fin B) : ℚ :=
  ∏ t : Fin n,
    (P.reply ⟨t.val, lt_of_lt_of_le t.isLt hn⟩
      (kRoundTakePref (kRoundRunPref V r hn b) (Nat.le_of_lt t.isLt))
      (kRoundRunPref V r hn b t).1).prob (b t)

private theorem kRoundRunPref_snoc_castSucc {k R A B : Nat}
    (V : KRoundVerifier k R A B) (r : Fin R) {n : Nat} (hn1 : n + 1 ≤ k)
    (b' : Fin n → Fin B) (bl : Fin B) (t : Fin n) :
    kRoundRunPref V r hn1 (Fin.snoc (α := fun _ => Fin B) b' bl) t.castSucc =
      kRoundRunPref V r (Nat.le_of_succ_le hn1) b' t := by
  simp only [kRoundRunPref, Fin.snoc_castSucc]
  refine Prod.ext (congrArg (V.msg ⟨t.val, lt_of_lt_of_le t.castSucc.isLt hn1⟩ r) ?_) rfl
  funext v
  have hv : (⟨v.val, lt_trans v.isLt t.castSucc.isLt⟩ : Fin (n + 1)) =
      (⟨v.val, lt_trans v.isLt t.isLt⟩ : Fin n).castSucc := Fin.ext rfl
  rw [hv, Fin.snoc_castSucc]

private theorem kRoundPrefixProb_snoc {k R A B : Nat}
    (V : KRoundVerifier k R A B) (P : KRoundProver k A B) (r : Fin R)
    {n : Nat} (hn1 : n + 1 ≤ k) (b' : Fin n → Fin B) (bl : Fin B) :
    kRoundPrefixProb V P r hn1 (Fin.snoc (α := fun _ => Fin B) b' bl) =
      kRoundPrefixProb V P r (Nat.le_of_succ_le hn1) b' *
      (P.reply ⟨n, hn1⟩ (kRoundRunPref V r (Nat.le_of_succ_le hn1) b')
        (V.msg ⟨n, hn1⟩ r b')).prob bl := by
  unfold kRoundPrefixProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    have htake :
        kRoundTakePref (kRoundRunPref V r hn1 (Fin.snoc (α := fun _ => Fin B) b' bl))
          (Nat.le_of_lt t.castSucc.isLt) =
        kRoundTakePref (kRoundRunPref V r (Nat.le_of_succ_le hn1) b') (Nat.le_of_lt t.isLt) := by
      funext u
      have hu : (⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_of_lt t.castSucc.isLt)⟩ : Fin (n + 1)) =
          (⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_of_lt t.isLt)⟩ : Fin n).castSucc := Fin.ext rfl
      simp only [kRoundTakePref]
      rw [hu, kRoundRunPref_snoc_castSucc]
    have hmsg :
        (kRoundRunPref V r hn1 (Fin.snoc (α := fun _ => Fin B) b' bl) t.castSucc).1 =
        (kRoundRunPref V r (Nat.le_of_succ_le hn1) b' t).1 :=
      congrArg Prod.fst (kRoundRunPref_snoc_castSucc V r hn1 b' bl t)
    rw [htake, hmsg, Fin.snoc_castSucc]
    simp only [Fin.val_castSucc]
  · have htakeL :
        kRoundTakePref (kRoundRunPref V r hn1 (Fin.snoc (α := fun _ => Fin B) b' bl))
          (Nat.le_of_lt (Fin.last n).isLt) =
        kRoundRunPref V r (Nat.le_of_succ_le hn1) b' := by
      funext u
      have hu : (⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_of_lt (Fin.last n).isLt)⟩ : Fin (n + 1)) =
          u.castSucc := Fin.ext rfl
      simp only [kRoundTakePref]
      rw [hu, kRoundRunPref_snoc_castSucc]
    have hmsgL :
        (kRoundRunPref V r hn1 (Fin.snoc (α := fun _ => Fin B) b' bl) (Fin.last n)).1 =
        V.msg ⟨n, hn1⟩ r b' := by
      simp only [kRoundRunPref]
      apply congrArg (V.msg ⟨n, hn1⟩ r)
      funext v
      have hv : (⟨v.val, lt_trans v.isLt (Fin.last n).isLt⟩ : Fin (n + 1)) = v.castSucc :=
        Fin.ext rfl
      rw [hv, Fin.snoc_castSucc]
    rw [htakeL, hmsgL, Fin.snoc_last]
    simp only [Fin.val_last]

/-- Tail-sum normalization for a `k`-round prover: summing `kRoundPrefixProb` over all length-`n`
extensions of a fixed prefix `b0 : Fin m → Fin B` (`m ≤ n ≤ k`) equals `kRoundPrefixProb` at `b0`. -/
private theorem kRound_tail_sum_step {k R A B : Nat}
    (V : KRoundVerifier k R A B) (P : KRoundProver k A B) (r : Fin R)
    (m : Nat) (hm : m ≤ k) (b0 : Fin m → Fin B) :
    ∀ (d : Nat) (hd : m + d ≤ k),
      ∑ bf ∈ Finset.univ.filter (fun bf : Fin (m + d) → Fin B =>
          ∀ t : Fin m, bf ⟨t.val, by omega⟩ = b0 t),
        kRoundPrefixProb V P r hd bf = kRoundPrefixProb V P r hm b0 := by
  intro d
  induction d with
  | zero =>
      intro hd
      have hsing :
          Finset.univ.filter (fun bf : Fin (m + 0) → Fin B =>
            ∀ t : Fin m, bf ⟨t.val, by omega⟩ = b0 t) = {b0} := by
        ext bf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => funext h, fun h t => h ▸ rfl⟩
      rw [hsing, Finset.sum_singleton]
  | succ d ih =>
      intro hd
      let e : (Fin (m + (d + 1)) → Fin B) ≃ (Fin (m + d) → Fin B) × Fin B :=
        { toFun := fun bf => (Fin.init bf, bf (Fin.last _))
          invFun := fun p => Fin.snoc (α := fun _ => Fin B) p.1 p.2
          left_inv := fun bf => Fin.snoc_init_self bf
          right_inv := fun ⟨bf', bl⟩ => by simp }
      let S0 : Finset (Fin (m + d) → Fin B) :=
        Finset.univ.filter (fun bf' => ∀ t : Fin m, bf' ⟨t.val, by omega⟩ = b0 t)
      have hbij :
          Finset.univ.filter (fun bf : Fin (m + (d + 1)) → Fin B =>
            ∀ t : Fin m, bf ⟨t.val, by omega⟩ = b0 t) =
          (S0 ×ˢ (Finset.univ : Finset (Fin B))).image e.symm := by
        ext bf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_product, S0]
        constructor
        · intro h
          exact ⟨e bf, ⟨fun t => h t, trivial⟩, e.symm_apply_apply bf⟩
        · rintro ⟨⟨bf', bl⟩, ⟨hbf', _⟩, rfl⟩ t
          have hlt : (⟨t.val, by omega⟩ : Fin (m + (d + 1))) =
              (⟨t.val, by omega⟩ : Fin (m + d)).castSucc := Fin.ext rfl
          rw [hlt]
          simpa only [e, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc] using hbf' t
      rw [hbij, Finset.sum_image (fun _ _ _ _ h => e.symm.injective h), Finset.sum_product]
      have hinner : ∀ bf' ∈ S0,
          (∑ bl : Fin B, kRoundPrefixProb V P r hd (e.symm (bf', bl))) =
            kRoundPrefixProb V P r (Nat.le_of_succ_le hd) bf' := by
        intro bf' _
        have hsn : ∀ bl : Fin B,
            kRoundPrefixProb V P r hd (e.symm (bf', bl)) =
              kRoundPrefixProb V P r (Nat.le_of_succ_le hd) bf' *
                (P.reply ⟨m + d, hd⟩ (kRoundRunPref V r (Nat.le_of_succ_le hd) bf')
                  (V.msg ⟨m + d, hd⟩ r bf')).prob bl :=
          fun bl => kRoundPrefixProb_snoc V P r hd bf' bl
        simp_rw [hsn]
        rw [← Finset.mul_sum, (P.reply ⟨m + d, hd⟩ _ _).sum_eq_one, mul_one]
      rw [Finset.sum_congr rfl hinner]
      exact ih (Nat.le_of_succ_le hd)

private theorem kRound_tail_sum_eq {k R A B : Nat}
    (V : KRoundVerifier k R A B) (P : KRoundProver k A B) (r : Fin R)
    (m : Nat) (hm : m ≤ k) (b0 : Fin m → Fin B) :
    ∑ bf ∈ Finset.univ.filter (fun bf : Fin k → Fin B =>
        ∀ t : Fin m, bf ⟨t.val, lt_of_lt_of_le t.isLt hm⟩ = b0 t),
      kRoundPrefixProb V P r (le_refl k) bf = kRoundPrefixProb V P r hm b0 := by
  have hk_eq : m + (k - m) = k := by omega
  let ec : Fin (m + (k - m)) ≃ Fin k := finCongr hk_eq
  let ef : (Fin k → Fin B) ≃ (Fin (m + (k - m)) → Fin B) := Equiv.arrowCongr ec.symm (Equiv.refl _)
  rw [← kRound_tail_sum_step V P r m hm b0 (k - m) (by omega)]
  refine Finset.sum_bij (fun bf _ => ef bf) ?_ ?_ ?_ ?_
  · intro bf hbf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbf ⊢
    intro t
    have hidx : ec ⟨t.val, by omega⟩ = ⟨t.val, lt_of_lt_of_le t.isLt hm⟩ := Fin.ext rfl
    simp only [ef, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_symm,
      hidx]
    exact hbf t
  · intro _ _ _ _ h; exact ef.injective h
  · intro bf' hbf'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbf'
    refine ⟨ef.symm bf', ?_, ef.apply_symm_apply bf'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro t
    have hidx : ec.symm ⟨t.val, lt_of_lt_of_le t.isLt hm⟩ = ⟨t.val, by omega⟩ := Fin.ext rfl
    simp only [ef, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Function.comp_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, hidx]
    exact hbf' t
  · intro bf _
    unfold kRoundPrefixProb
    refine Fintype.prod_equiv ec.symm _ _ fun j => ?_
    have hbfj : ef bf (ec.symm j) = bf j := by simp [ef]
    rw [hbfj]
    have hj_eq : (⟨(ec.symm j).val, lt_of_lt_of_le (ec.symm j).isLt (by omega)⟩ : Fin k) =
        ⟨j.val, lt_of_lt_of_le j.isLt (le_refl k)⟩ := Fin.ext rfl
    have hrec : ∀ (j₁ j₂ : Fin k) (hj : j₁ = j₂) (p₁ : KRoundPrefix j₁.val A B)
        (p₂ : KRoundPrefix j₂.val A B) (hp : HEq p₁ p₂) (a₁ a₂ : Fin A) (ha : a₁ = a₂),
        (P.reply j₁ p₁ a₁).prob (bf j) = (P.reply j₂ p₂ a₂).prob (bf j) := by
      rintro j₁ _ rfl p₁ _ hp a₁ _ rfl
      cases eq_of_heq hp; rfl
    refine hrec _ _ hj_eq.symm _ _ ?_ _ _ ?_
    · refine heq_of_eq (by
        funext u
        simp only [kRoundTakePref, kRoundRunPref, ef, Equiv.arrowCongr_apply]
        rfl)
    · simp only [kRoundRunPref, ef, Equiv.arrowCongr_apply]
      rfl

/-- Exact factorization of `kRoundJointProb (kRoundRealTranscript V P)` into the verifier-coin
prefix weight times `(P.reply i pref a).prob b`. -/
private theorem kRoundRealTranscript_joint_factor {k R A B : Nat}
    (V : KRoundVerifier k R A B) (P : KRoundProver k A B)
    (i : Fin k) (pref : KRoundPrefix i.val A B) (a : Fin A) (b : Fin B) :
    let b_pref : Fin i.val → Fin B := fun t => (pref t).2
    let GoodR : Finset (Fin R) := Finset.univ.filter (fun r =>
      kRoundRunPref V r (Nat.le_of_lt i.isLt) b_pref = pref ∧ a = V.msg i r b_pref)
    kRoundJointProb (kRoundRealTranscript V P) i pref a b =
      (∑ r ∈ GoodR, ((1 : ℚ) / (R : ℚ)) *
        kRoundPrefixProb V P r (Nat.le_of_lt i.isLt) b_pref) *
      (P.reply i pref a).prob b := by
  intro b_pref GoodR
  unfold kRoundJointProb kRoundRealTranscript
  simp only
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hper_r : ∀ r : Fin R,
      (∑ m : KRoundConv k A B,
        if kRoundTake m (Nat.le_of_lt i.isLt) = pref ∧ (m i).1 = a ∧ (m i).2 = b then
          kRoundRealProb V P r m
        else 0) =
      if r ∈ GoodR then
        (((1 : ℚ) / (R : ℚ)) * kRoundPrefixProb V P r (Nat.le_of_lt i.isLt) b_pref) *
        (P.reply i pref a).prob b
      else 0 := by
    intro r
    have hconv :
        ∑ m : KRoundConv k A B,
          (if kRoundTake m (Nat.le_of_lt i.isLt) = pref ∧ (m i).1 = a ∧ (m i).2 = b then
            kRoundRealProb V P r m
          else 0) =
        ((1 : ℚ) / (R : ℚ)) *
          ∑ bf ∈ Finset.univ.filter (fun bf : Fin k → Fin B =>
              kRoundTake (V.runConv r bf) (Nat.le_of_lt i.isLt) = pref ∧
                (V.runConv r bf i).1 = a ∧ bf i = b),
            kRoundPrefixProb V P r (le_refl k) bf := by
      rw [Finset.mul_sum]
      have hstep :
          ∑ m : KRoundConv k A B,
            (if kRoundTake m (Nat.le_of_lt i.isLt) = pref ∧ (m i).1 = a ∧ (m i).2 = b then
              kRoundRealProb V P r m
            else 0) =
          ∑ m ∈ Finset.univ.filter (fun m : KRoundConv k A B =>
              V.consistent r m = true ∧ kRoundTake m (Nat.le_of_lt i.isLt) = pref ∧
                (m i).1 = a ∧ (m i).2 = b),
            ((1 : ℚ) / (R : ℚ)) *
              ∏ j : Fin k, (P.reply j (kRoundTake m (Nat.le_of_lt j.isLt)) (m j).1).prob (m j).2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold kRoundRealProb
        by_cases hc : V.consistent r m = true <;>
          by_cases hp : kRoundTake m (Nat.le_of_lt i.isLt) = pref ∧ (m i).1 = a ∧ (m i).2 = b <;>
          simp [hc, hp]
      rw [hstep]
      refine Finset.sum_bij (fun m _ => fun j => (m j).2) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        rw [← (V.consistent_iff_eq_runConv r m).mp hm.1]
        exact hm.2
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
        rw [(V.consistent_iff_eq_runConv r m₁).mp hm₁.1,
          (V.consistent_iff_eq_runConv r m₂).mp hm₂.1, h]
      · intro bf hbf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbf
        refine ⟨V.runConv r bf, ?_, by funext j; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(V.consistent_iff_eq_runConv r (V.runConv r bf)).mpr rfl, hbf.1, hbf.2.1, hbf.2.2⟩
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        conv_lhs => rw [(V.consistent_iff_eq_runConv r m).mp hm.1]
        rfl
    rw [hconv]
    by_cases hr : r ∈ GoodR
    · simp only [hr, ↓reduceIte]
      have hr' := (Finset.mem_filter.mp hr).2
      let b0 : Fin (i.val + 1) → Fin B := Fin.snoc (α := fun _ => Fin B) b_pref b
      have hfilt_eq :
          Finset.univ.filter (fun bf : Fin k → Fin B =>
            kRoundTake (V.runConv r bf) (Nat.le_of_lt i.isLt) = pref ∧
              (V.runConv r bf i).1 = a ∧ bf i = b) =
          Finset.univ.filter (fun bf : Fin k → Fin B =>
            ∀ t : Fin (i.val + 1), bf ⟨t.val, lt_of_lt_of_le t.isLt i.isLt⟩ = b0 t) := by
        ext bf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨htake, _, hbi⟩ t
          refine Fin.lastCases ?_ ?_ t
          · have hidx : (⟨(Fin.last i.val).val, lt_of_lt_of_le (Fin.last i.val).isLt i.isLt⟩ : Fin k) =
                i := Fin.ext rfl
            rw [hidx]; simpa only [b0, Fin.snoc_last] using hbi
          · intro t'
            have ht := congrArg Prod.snd (congrFun htake t')
            simpa only [kRoundTake, KRoundVerifier.runConv, b0, Fin.snoc_castSucc,
              Fin.val_castSucc, b_pref] using ht
        · intro hall
          have hpref_b : ∀ t : Fin i.val, bf ⟨t.val, lt_trans t.isLt i.isLt⟩ = b_pref t := fun t => by
            simpa only [b0, Fin.snoc_castSucc, Fin.val_castSucc] using hall t.castSucc
          have hbi : bf i = b := by
            simpa only [b0, Fin.snoc_last, Fin.val_last] using hall (Fin.last i.val)
          refine ⟨?_, ?_, hbi⟩
          · rw [← hr'.1]
            funext t
            simp only [kRoundTake, KRoundVerifier.runConv, kRoundRunPref]
            refine Prod.ext (congrArg (V.msg ⟨t.val, lt_trans t.isLt i.isLt⟩ r) ?_) (hpref_b t)
            funext v; exact hpref_b ⟨v.val, lt_trans v.isLt t.isLt⟩
          · simp only [KRoundVerifier.runConv, hr'.2]
            apply congrArg (V.msg i r)
            funext v; exact hpref_b v
      rw [hfilt_eq, kRound_tail_sum_eq V P r (i.val + 1) i.isLt b0,
        kRoundPrefixProb_snoc V P r i.isLt b_pref b, hr'.1, ← hr'.2, mul_assoc]
    · simp only [hr, ↓reduceIte]
      have hempty :
          Finset.univ.filter (fun bf : Fin k → Fin B =>
            kRoundTake (V.runConv r bf) (Nat.le_of_lt i.isLt) = pref ∧
              (V.runConv r bf i).1 = a ∧ bf i = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro bf _ ⟨htake, ha_eq, _⟩
        apply hr
        simp only [GoodR, Finset.mem_filter, Finset.mem_univ, true_and]
        have hpref_b : ∀ t : Fin i.val, bf ⟨t.val, lt_trans t.isLt i.isLt⟩ = b_pref t := fun t => by
          simpa only [kRoundTake, KRoundVerifier.runConv, b_pref] using
            congrArg Prod.snd (congrFun htake t)
        refine ⟨?_, ?_⟩
        · rw [← htake]
          funext t
          simp only [kRoundRunPref, kRoundTake, KRoundVerifier.runConv]
          refine Prod.ext (congrArg (V.msg ⟨t.val, lt_trans t.isLt i.isLt⟩ r) ?_) (hpref_b t).symm
          funext v; exact (hpref_b ⟨v.val, lt_trans v.isLt t.isLt⟩).symm
        · simp only [KRoundVerifier.runConv] at ha_eq
          rw [← ha_eq]
          apply congrArg (V.msg i r)
          funext v; exact hpref_b v
      rw [hempty, Finset.sum_empty, mul_zero]
  simp_rw [hper_r]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul]

/-- For any real interaction `D = kRoundRealTranscript V P`, the conditional reply distribution
satisfies `kRoundHistProb D i pref a * (P.reply i pref a).prob b = kRoundJointProb D i pref a b`. -/
theorem kRoundRealTranscript_joint_eq {k R A B : Nat}
    (V : KRoundVerifier k R A B) (P : KRoundProver k A B)
    (i : Fin k) (pref : KRoundPrefix i.val A B) (a : Fin A) (b : Fin B) :
    kRoundHistProb (kRoundRealTranscript V P) i pref a * (P.reply i pref a).prob b =
      kRoundJointProb (kRoundRealTranscript V P) i pref a b := by
  rw [← kRoundJointProb_sum]
  have hsum :
      ∑ b' : Fin B, kRoundJointProb (kRoundRealTranscript V P) i pref a b' =
        ∑ r ∈ Finset.univ.filter (fun r : Fin R =>
          kRoundRunPref V r (Nat.le_of_lt i.isLt) (fun t => (pref t).2) = pref ∧
          a = V.msg i r (fun t => (pref t).2)),
          ((1 : ℚ) / (R : ℚ)) *
            kRoundPrefixProb V P r (Nat.le_of_lt i.isLt) (fun t => (pref t).2) := by
    simp_rw [kRoundRealTranscript_joint_factor V P i pref a]
    rw [← Finset.mul_sum, (P.reply i pref a).sum_eq_one, mul_one]
  rw [hsum, kRoundRealTranscript_joint_factor V P i pref a b]

/-- Hybrid prover playing `P₀` on rounds `< j` and `P₁` on rounds `≥ j`. -/
def kRoundHybridProver {k A B : Nat} (P₀ P₁ : KRoundProver k A B) (j : Nat) :
    KRoundProver k A B where
  reply := fun i pref a => if i.val < j then P₀.reply i pref a else P₁.reply i pref a

/-- One-step hybrid statistical-distance identity: changing only round `i` from `P₁` to `P₀`
(while matching `P₀` on rounds `< i` and `P₁` on rounds `> i`) shifts `kRoundRealTranscript` by
`(1 / 2) * ∑ pref, a, b, kRoundHistProb (real P₀) i pref a * |P₀(b|pref,a) - P₁(b|pref,a)|`. -/
theorem kRound_hybrid_step_statDist {k R A B : Nat}
    (V : KRoundVerifier k R A B) (P₀ P₁ : KRoundProver k A B) (i : Fin k) :
    statDist (kRoundRealTranscript V (kRoundHybridProver P₀ P₁ (i.val + 1)))
      (kRoundRealTranscript V (kRoundHybridProver P₀ P₁ i.val)) =
    ((1 : ℚ) / 2) *
      ∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A, ∑ b : Fin B,
        kRoundHistProb (kRoundRealTranscript V P₀) i pref a *
          |(P₀.reply i pref a).prob b - (P₁.reply i pref a).prob b| := by
  let Q₁ := kRoundHybridProver P₀ P₁ (i.val + 1)
  let Q₀ := kRoundHybridProver P₀ P₁ i.val
  have hL1 :
      ∑ rm : Fin R × KRoundConv k A B,
        |(kRoundRealTranscript V Q₁).prob rm - (kRoundRealTranscript V Q₀).prob rm| =
      ∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A, ∑ b : Fin B,
        kRoundHistProb (kRoundRealTranscript V P₀) i pref a *
          |(P₀.reply i pref a).prob b - (P₁.reply i pref a).prob b| := by
    rw [Fintype.sum_prod_type]
    have hper_r_collapse : ∀ r : Fin R,
        ∑ m : KRoundConv k A B, |kRoundRealProb V Q₁ r m - kRoundRealProb V Q₀ r m| =
        ∑ b0 : Fin (i.val + 1) → Fin B,
          let bp : Fin i.val → Fin B := Fin.init b0
          let pref_r : KRoundPrefix i.val A B := kRoundRunPref V r (Nat.le_of_lt i.isLt) bp
          let a_r : Fin A := V.msg i r bp
          ((1 : ℚ) / (R : ℚ)) * kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) bp *
            |(P₀.reply i pref_r a_r).prob (b0 (Fin.last i.val)) -
              (P₁.reply i pref_r a_r).prob (b0 (Fin.last i.val))| := by
      intro r
      have himg :
          ∑ m : KRoundConv k A B, |kRoundRealProb V Q₁ r m - kRoundRealProb V Q₀ r m| =
          ∑ bf : Fin k → Fin B,
            ((1 : ℚ) / (R : ℚ)) *
              |kRoundPrefixProb V Q₁ r (le_refl k) bf - kRoundPrefixProb V Q₀ r (le_refl k) bf| := by
        have hfilt :
            ∑ m : KRoundConv k A B, |kRoundRealProb V Q₁ r m - kRoundRealProb V Q₀ r m| =
            ∑ m ∈ Finset.univ.filter (fun m : KRoundConv k A B => V.consistent r m = true),
              |kRoundRealProb V Q₁ r m - kRoundRealProb V Q₀ r m| := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun m _ hnot => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          simp [kRoundRealProb, hnot]
        rw [hfilt]
        refine Finset.sum_bij (fun m _ => fun j => (m j).2) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro m₁ hm₁ m₂ hm₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
          rw [(V.consistent_iff_eq_runConv r m₁).mp hm₁,
            (V.consistent_iff_eq_runConv r m₂).mp hm₂, h]
        · intro bf _
          refine ⟨V.runConv r bf, ?_, by funext j; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (V.consistent_iff_eq_runConv r (V.runConv r bf)).mpr rfl
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hrun := (V.consistent_iff_eq_runConv r m).mp hm
          have hcons : V.consistent r m = true := hm
          unfold kRoundRealProb
          simp only [hcons, ↓reduceIte]
          rw [← mul_sub, abs_mul,
            abs_of_nonneg (show (0 : ℚ) ≤ (1 : ℚ) / (R : ℚ) by positivity)]
          conv_lhs => rw [hrun]
          rfl
      rw [himg]
      let proj : (Fin k → Fin B) → (Fin (i.val + 1) → Fin B) :=
        fun bf t => bf ⟨t.val, lt_of_lt_of_le t.isLt i.isLt⟩
      rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b0 _ => ?_
      let bp : Fin i.val → Fin B := Fin.init b0
      let pref_r : KRoundPrefix i.val A B := kRoundRunPref V r (Nat.le_of_lt i.isLt) bp
      let a_r : Fin A := V.msg i r bp
      let pointDist (b_pt : Fin B) : FinDist (Fin B) :=
        { prob := fun b' => if b' = b_pt then 1 else 0
          nonneg := fun b' => by split_ifs <;> norm_num
          sum_eq_one := by simp }
      let Q_unit : KRoundProver k A B :=
        { reply := fun j pref a =>
            if hj : j.val < i.val + 1 then pointDist (b0 ⟨j.val, hj⟩) else P₁.reply j pref a }
      have htail1 :
          ∑ bf ∈ Finset.univ.filter (fun bf : Fin k → Fin B => proj bf = b0),
            kRoundPrefixProb V Q_unit r (le_refl k) bf = 1 := by
        have hts := kRound_tail_sum_eq V Q_unit r (i.val + 1) i.isLt b0
        have hrhs : kRoundPrefixProb V Q_unit r i.isLt b0 = 1 := by
          unfold kRoundPrefixProb
          refine Finset.prod_eq_one fun t _ => ?_
          simp [Q_unit, pointDist, t.isLt]
        rw [hrhs] at hts
        rw [← hts]
        refine Finset.sum_congr (by ext bf; simp [proj, funext_iff]) (fun _ _ => rfl)
      have hterm_eq : ∀ bf ∈ Finset.univ.filter (fun bf : Fin k → Fin B => proj bf = b0),
          ((1 : ℚ) / (R : ℚ)) *
            |kRoundPrefixProb V Q₁ r (le_refl k) bf - kRoundPrefixProb V Q₀ r (le_refl k) bf| =
          (((1 : ℚ) / (R : ℚ)) * kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) bp *
            |(P₀.reply i pref_r a_r).prob (b0 (Fin.last i.val)) -
              (P₁.reply i pref_r a_r).prob (b0 (Fin.last i.val))|) *
            kRoundPrefixProb V Q_unit r (le_refl k) bf := by
        intro bf hbf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbf
        have hbf_eq : ∀ t : Fin (i.val + 1), bf ⟨t.val, lt_of_lt_of_le t.isLt i.isLt⟩ = b0 t :=
          fun t => congrFun hbf t
        have hsplit : ∀ (Q : KRoundProver k A B),
            kRoundPrefixProb V Q r (le_refl k) bf =
            kRoundPrefixProb V Q r i.isLt b0 *
              (∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.val < i.val + 1),
                (Q.reply j (kRoundTakePref (kRoundRunPref V r (le_refl k) bf) (Nat.le_of_lt j.isLt))
                  (kRoundRunPref V r (le_refl k) bf j).1).prob (bf j)) := by
          intro Q
          unfold kRoundPrefixProb
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k => j.val < i.val + 1)]
          congr 1
          symm
          refine Finset.prod_bij
            (fun (t : Fin (i.val + 1)) _ => (⟨t.val, lt_of_lt_of_le t.isLt i.isLt⟩ : Fin k))
            ?_ ?_ ?_ ?_
          · intro t _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact t.isLt
          · intro t₁ _ t₂ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro t _
            rw [hbf_eq t]
            have hp :
                kRoundTakePref (kRoundRunPref V r i.isLt b0) (Nat.le_of_lt t.isLt) =
                kRoundTakePref (kRoundRunPref V r (le_refl k) bf)
                  (Nat.le_of_lt (lt_of_lt_of_le t.isLt i.isLt)) := by
              funext u
              simp only [kRoundTakePref, kRoundRunPref]
              refine Prod.ext (congrArg (V.msg ⟨u.val, lt_of_lt_of_le (lt_trans u.isLt t.isLt) i.isLt⟩ r) ?_)
                (hbf_eq ⟨u.val, lt_trans u.isLt t.isLt⟩).symm
              funext v
              exact (hbf_eq ⟨v.val, lt_trans v.isLt (lt_trans u.isLt t.isLt)⟩).symm
            have hm :
                (kRoundRunPref V r i.isLt b0 t).1 =
                (kRoundRunPref V r (le_refl k) bf ⟨t.val, lt_of_lt_of_le t.isLt i.isLt⟩).1 := by
              simp only [kRoundRunPref]
              apply congrArg (V.msg ⟨t.val, lt_of_lt_of_le t.isLt i.isLt⟩ r)
              funext v
              exact (hbf_eq ⟨v.val, lt_trans v.isLt t.isLt⟩).symm
            rw [hp, hm]
        let sufProd : ℚ :=
          ∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.val < i.val + 1),
            (P₁.reply j (kRoundTakePref (kRoundRunPref V r (le_refl k) bf) (Nat.le_of_lt j.isLt))
              (kRoundRunPref V r (le_refl k) bf j).1).prob (bf j)
        have hsuf_nn : 0 ≤ sufProd := Finset.prod_nonneg fun _ _ => (P₁.reply _ _ _).nonneg _
        have hqu : kRoundPrefixProb V Q_unit r (le_refl k) bf = sufProd := by
          rw [hsplit Q_unit]
          have h1 : kRoundPrefixProb V Q_unit r i.isLt b0 = 1 := by
            unfold kRoundPrefixProb
            refine Finset.prod_eq_one fun t _ => ?_
            simp [Q_unit, pointDist, t.isLt]
          rw [h1, one_mul]
          refine Finset.prod_congr rfl fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [Q_unit, hj]
        have hq1_eq : kRoundPrefixProb V Q₁ r (le_refl k) bf =
            kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) bp *
              (P₀.reply i pref_r a_r).prob (b0 (Fin.last i.val)) * sufProd := by
          rw [hsplit Q₁]
          have hs1 :
              ∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.val < i.val + 1),
                (Q₁.reply j (kRoundTakePref (kRoundRunPref V r (le_refl k) bf) (Nat.le_of_lt j.isLt))
                  (kRoundRunPref V r (le_refl k) bf j).1).prob (bf j) = sufProd := by
            refine Finset.prod_congr rfl fun j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [Q₁, kRoundHybridProver, hj, ↓reduceIte]
          rw [hs1]
          conv_lhs => rw [← Fin.snoc_init_self b0]
          rw [kRoundPrefixProb_snoc V Q₁ r i.isLt bp (b0 (Fin.last i.val))]
          have hp_eq : kRoundPrefixProb V Q₁ r (Nat.le_of_lt i.isLt) bp =
              kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) bp := by
            unfold kRoundPrefixProb
            refine Finset.prod_congr rfl fun t _ => ?_
            have hlt : t.val < i.val + 1 := by omega
            simp only [Q₁, kRoundHybridProver, hlt, ↓reduceIte]
          have hlast_q : (Q₁.reply ⟨i.val, i.isLt⟩ pref_r a_r).prob (b0 (Fin.last i.val)) =
              (P₀.reply i pref_r a_r).prob (b0 (Fin.last i.val)) := by
            simp only [Q₁, kRoundHybridProver, lt_add_one, ↓reduceIte]
          rw [hp_eq, hlast_q]
        have hq0_eq : kRoundPrefixProb V Q₀ r (le_refl k) bf =
            kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) bp *
              (P₁.reply i pref_r a_r).prob (b0 (Fin.last i.val)) * sufProd := by
          rw [hsplit Q₀]
          have hs0 :
              ∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.val < i.val + 1),
                (Q₀.reply j (kRoundTakePref (kRoundRunPref V r (le_refl k) bf) (Nat.le_of_lt j.isLt))
                  (kRoundRunPref V r (le_refl k) bf j).1).prob (bf j) = sufProd := by
            refine Finset.prod_congr rfl fun j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hge : ¬ (j.val < i.val) := by omega
            simp only [Q₀, kRoundHybridProver, hge, ↓reduceIte]
          rw [hs0]
          conv_lhs => rw [← Fin.snoc_init_self b0]
          rw [kRoundPrefixProb_snoc V Q₀ r i.isLt bp (b0 (Fin.last i.val))]
          have hp_eq : kRoundPrefixProb V Q₀ r (Nat.le_of_lt i.isLt) bp =
              kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) bp := by
            unfold kRoundPrefixProb
            refine Finset.prod_congr rfl fun t _ => ?_
            simp only [Q₀, kRoundHybridProver, t.isLt, ↓reduceIte]
          have hlast_q : (Q₀.reply ⟨i.val, i.isLt⟩ pref_r a_r).prob (b0 (Fin.last i.val)) =
              (P₁.reply i pref_r a_r).prob (b0 (Fin.last i.val)) := by
            simp only [Q₀, kRoundHybridProver, lt_irrefl, ↓reduceIte]
          rw [hp_eq, hlast_q]
        have hpref_nn : 0 ≤ kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) bp :=
          Finset.prod_nonneg fun _ _ => (P₀.reply _ _ _).nonneg _
        rw [hqu, hq1_eq, hq0_eq]
        have hring :
            kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) bp *
              (P₀.reply i pref_r a_r).prob (b0 (Fin.last i.val)) * sufProd -
            kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) bp *
              (P₁.reply i pref_r a_r).prob (b0 (Fin.last i.val)) * sufProd =
            kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) bp *
              ((P₀.reply i pref_r a_r).prob (b0 (Fin.last i.val)) -
                (P₁.reply i pref_r a_r).prob (b0 (Fin.last i.val))) * sufProd := by ring
        rw [hring, abs_mul, abs_mul, abs_of_nonneg hpref_nn, abs_of_nonneg hsuf_nn]
        ring
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, htail1, mul_one]
    change ∑ r : Fin R, ∑ m : KRoundConv k A B,
        |kRoundRealProb V Q₁ r m - kRoundRealProb V Q₀ r m| = _
    simp_rw [hper_r_collapse]
    let e_b0 : (Fin (i.val + 1) → Fin B) ≃ (Fin i.val → Fin B) × Fin B :=
      { toFun := fun b0 => (Fin.init b0, b0 (Fin.last i.val))
        invFun := fun p => Fin.snoc (α := fun _ => Fin B) p.1 p.2
        left_inv := fun b0 => Fin.snoc_init_self b0
        right_inv := fun ⟨bp, bi⟩ => by simp }
    have hrewrite : ∀ r : Fin R,
        (∑ b0 : Fin (i.val + 1) → Fin B,
          let bp : Fin i.val → Fin B := Fin.init b0
          let pref_r : KRoundPrefix i.val A B := kRoundRunPref V r (Nat.le_of_lt i.isLt) bp
          let a_r : Fin A := V.msg i r bp
          ((1 : ℚ) / (R : ℚ)) * kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) bp *
            |(P₀.reply i pref_r a_r).prob (b0 (Fin.last i.val)) -
              (P₁.reply i pref_r a_r).prob (b0 (Fin.last i.val))|) =
        ∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A, ∑ b : Fin B,
          if kRoundRunPref V r (Nat.le_of_lt i.isLt) (fun t => (pref t).2) = pref ∧
              a = V.msg i r (fun t => (pref t).2) then
            ((1 : ℚ) / (R : ℚ)) * kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) (fun t => (pref t).2) *
              |(P₀.reply i pref a).prob b - (P₁.reply i pref a).prob b|
          else 0 := by
      intro r
      have he_eq :
          (∑ b0 : Fin (i.val + 1) → Fin B,
            let bp : Fin i.val → Fin B := Fin.init b0
            let pref_r : KRoundPrefix i.val A B := kRoundRunPref V r (Nat.le_of_lt i.isLt) bp
            let a_r : Fin A := V.msg i r bp
            ((1 : ℚ) / (R : ℚ)) * kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) bp *
              |(P₀.reply i pref_r a_r).prob (b0 (Fin.last i.val)) -
                (P₁.reply i pref_r a_r).prob (b0 (Fin.last i.val))|) =
          ∑ p : (Fin i.val → Fin B) × Fin B,
            let pref_r : KRoundPrefix i.val A B := kRoundRunPref V r (Nat.le_of_lt i.isLt) p.1
            let a_r : Fin A := V.msg i r p.1
            ((1 : ℚ) / (R : ℚ)) * kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) p.1 *
              |(P₀.reply i pref_r a_r).prob p.2 - (P₁.reply i pref_r a_r).prob p.2| :=
        Fintype.sum_equiv e_b0 _ _ (fun _ => rfl)
      rw [he_eq, Fintype.sum_prod_type]
      symm
      have hswap :
          ∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A, ∑ b : Fin B,
            (if kRoundRunPref V r (Nat.le_of_lt i.isLt) (fun t => (pref t).2) = pref ∧
                a = V.msg i r (fun t => (pref t).2) then
              ((1 : ℚ) / (R : ℚ)) * kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) (fun t => (pref t).2) *
                |(P₀.reply i pref a).prob b - (P₁.reply i pref a).prob b|
            else 0) =
          ∑ pref ∈ Finset.univ.filter (fun pref : KRoundPrefix i.val A B =>
              kRoundRunPref V r (Nat.le_of_lt i.isLt) (fun t => (pref t).2) = pref),
            ∑ b : Fin B,
              ((1 : ℚ) / (R : ℚ)) * kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) (fun t => (pref t).2) *
                |(P₀.reply i pref (V.msg i r (fun t => (pref t).2))).prob b -
                  (P₁.reply i pref (V.msg i r (fun t => (pref t).2))).prob b| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun pref _ => ?_
        by_cases hpf : kRoundRunPref V r (Nat.le_of_lt i.isLt) (fun t => (pref t).2) = pref
        · simp [hpf]
        · simp [hpf]
      rw [hswap]
      refine Finset.sum_bij (fun pref _ => fun t => (pref t).2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        rw [← hp₁, ← hp₂, h]
      · intro bp _
        refine ⟨kRoundRunPref V r (Nat.le_of_lt i.isLt) bp, ?_, by funext t; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      · intro pref hpref
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpref
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only
        rw [hpref]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pref _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    congr 1
    have hhist :
        kRoundHistProb (kRoundRealTranscript V P₀) i pref a =
        ∑ r ∈ Finset.univ.filter (fun r : Fin R =>
          kRoundRunPref V r (Nat.le_of_lt i.isLt) (fun t => (pref t).2) = pref ∧
          a = V.msg i r (fun t => (pref t).2)),
          ((1 : ℚ) / (R : ℚ)) * kRoundPrefixProb V P₀ r (Nat.le_of_lt i.isLt) (fun t => (pref t).2) := by
      rw [← kRoundJointProb_sum]
      simp_rw [kRoundRealTranscript_joint_factor V P₀ i pref a]
      rw [← Finset.mul_sum, (P₀.reply i pref a).sum_eq_one, mul_one]
    exact hhist.symm
  unfold statDist
  rw [hL1]

/-- **General `k`-Round Aiello–Håstad Mimicking-Prover Coupling Theorem
(`kRound_mimicProver_statDist_le`):**
For ANY `k`-round private-coin interactive verifier `V`, honest prover `P₀`, and simulator view
distribution `D_sim` satisfying `statDist (kRoundRealTranscript V P₀) D_sim ≤ δ`:
1. `statDist (kRoundRealTranscript V (kRoundMimicProver V D_sim)) (kRoundRealTranscript V P₀) ≤ 2 * k * δ`,
2. `statDist (kRoundRealTranscript V (kRoundMimicProver V D_sim)) D_sim ≤ (2 * k + 1) * δ`. -/
theorem kRound_mimicProver_statDist_le {k R A B : Nat}
    (V : KRoundVerifier k R A B) (P₀ : KRoundProver k A B)
    (D_sim : FinDist (Fin R × KRoundConv k A B)) {δ : ℚ}
    (hzk : statDist (kRoundRealTranscript V P₀) D_sim ≤ δ) :
    statDist (kRoundRealTranscript V (kRoundMimicProver V D_sim)) (kRoundRealTranscript V P₀) ≤
      2 * (k : ℚ) * δ ∧
    statDist (kRoundRealTranscript V (kRoundMimicProver V D_sim)) D_sim ≤
      (2 * (k : ℚ) + 1) * δ := by
  let P_S := kRoundMimicProver V D_sim
  have hstep : ∀ i : Fin k,
      statDist (kRoundRealTranscript V (kRoundHybridProver P₀ P_S (i.val + 1)))
        (kRoundRealTranscript V (kRoundHybridProver P₀ P_S i.val)) ≤ 2 * δ := by
    intro i
    rw [kRound_hybrid_step_statDist V P₀ P_S i]
    have htri :
        ∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A, ∑ b : Fin B,
          kRoundHistProb (kRoundRealTranscript V P₀) i pref a *
            |(P₀.reply i pref a).prob b - (P_S.reply i pref a).prob b| ≤
        (∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A, ∑ b : Fin B,
          |kRoundJointProb (kRoundRealTranscript V P₀) i pref a b -
            kRoundJointProb D_sim i pref a b|) +
        (∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A,
          |kRoundHistProb D_sim i pref a - kRoundHistProb (kRoundRealTranscript V P₀) i pref a|) := by
      have hterm : ∀ (pref : KRoundPrefix i.val A B) (a : Fin A) (b : Fin B),
          kRoundHistProb (kRoundRealTranscript V P₀) i pref a *
            |(P₀.reply i pref a).prob b - (P_S.reply i pref a).prob b| ≤
          |kRoundJointProb (kRoundRealTranscript V P₀) i pref a b -
            kRoundJointProb D_sim i pref a b| +
          |kRoundHistProb D_sim i pref a - kRoundHistProb (kRoundRealTranscript V P₀) i pref a| *
            (P_S.reply i pref a).prob b := by
        intro pref a b
        have hp_nn : 0 ≤ kRoundHistProb (kRoundRealTranscript V P₀) i pref a :=
          Finset.sum_nonneg fun _ _ => (kRoundRealTranscript V P₀).nonneg _
        have hps_nn : 0 ≤ (P_S.reply i pref a).prob b := (P_S.reply i pref a).nonneg b
        conv_lhs =>
          rw [← abs_of_nonneg hp_nn, ← abs_mul, mul_sub,
            kRoundRealTranscript_joint_eq V P₀ i pref a b]
        calc
          |kRoundJointProb (kRoundRealTranscript V P₀) i pref a b -
              kRoundHistProb (kRoundRealTranscript V P₀) i pref a * (P_S.reply i pref a).prob b|
              ≤ |kRoundJointProb (kRoundRealTranscript V P₀) i pref a b -
                  kRoundHistProb D_sim i pref a * (P_S.reply i pref a).prob b| +
                |kRoundHistProb D_sim i pref a * (P_S.reply i pref a).prob b -
                  kRoundHistProb (kRoundRealTranscript V P₀) i pref a * (P_S.reply i pref a).prob b| :=
                abs_sub_le _ _ _
          _ = |kRoundJointProb (kRoundRealTranscript V P₀) i pref a b -
                kRoundJointProb D_sim i pref a b| +
              |kRoundHistProb D_sim i pref a - kRoundHistProb (kRoundRealTranscript V P₀) i pref a| *
                (P_S.reply i pref a).prob b := by
                have hmul_ps :
                    kRoundHistProb D_sim i pref a * (P_S.reply i pref a).prob b =
                      kRoundJointProb D_sim i pref a b :=
                  kRoundMimicProver_mul_hist V D_sim i pref a b
                rw [← sub_mul, abs_mul, abs_of_nonneg hps_nn, hmul_ps]
      have hsum_le :
          (∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A, ∑ b : Fin B,
            kRoundHistProb (kRoundRealTranscript V P₀) i pref a *
              |(P₀.reply i pref a).prob b - (P_S.reply i pref a).prob b|) ≤
          ∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A, ∑ b : Fin B,
            (|kRoundJointProb (kRoundRealTranscript V P₀) i pref a b -
                kRoundJointProb D_sim i pref a b| +
              |kRoundHistProb D_sim i pref a - kRoundHistProb (kRoundRealTranscript V P₀) i pref a| *
                (P_S.reply i pref a).prob b) :=
        Finset.sum_le_sum fun pref _ => Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun b _ => hterm pref a b
      simp_rw [Finset.sum_add_distrib] at hsum_le
      have hcollapse :
          ∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A, ∑ b : Fin B,
            |kRoundHistProb D_sim i pref a - kRoundHistProb (kRoundRealTranscript V P₀) i pref a| *
              (P_S.reply i pref a).prob b =
          ∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A,
            |kRoundHistProb D_sim i pref a - kRoundHistProb (kRoundRealTranscript V P₀) i pref a| := by
        refine Finset.sum_congr rfl fun pref _ => Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, (P_S.reply i pref a).sum_eq_one, mul_one]
      rw [hcollapse] at hsum_le
      exact hsum_le
    let fJ : Fin R × KRoundConv k A B → KRoundPrefix i.val A B × Fin A × Fin B :=
      fun rm => (kRoundTake rm.2 (Nat.le_of_lt i.isLt), (rm.2 i).1, (rm.2 i).2)
    let fH : Fin R × KRoundConv k A B → KRoundPrefix i.val A B × Fin A :=
      fun rm => (kRoundTake rm.2 (Nat.le_of_lt i.isLt), (rm.2 i).1)
    have hdpJ :
        ∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A, ∑ b : Fin B,
          |kRoundJointProb (kRoundRealTranscript V P₀) i pref a b -
            kRoundJointProb D_sim i pref a b| ≤ 2 * δ := by
      have hdp := statDist_pushforward_le fJ (kRoundRealTranscript V P₀) D_sim
      have heq :
          ∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A, ∑ b : Fin B,
            |kRoundJointProb (kRoundRealTranscript V P₀) i pref a b -
              kRoundJointProb D_sim i pref a b| =
          2 * statDist (pushforward fJ (kRoundRealTranscript V P₀)) (pushforward fJ D_sim) := by
        unfold statDist pushforward kRoundJointProb
        rw [← mul_assoc]; norm_num
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun pref _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1
        · congr 1
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext rm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, fJ, Prod.mk.injEq]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext rm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, fJ, Prod.mk.injEq]
      linarith
    have hdpH :
        ∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A,
          |kRoundHistProb D_sim i pref a - kRoundHistProb (kRoundRealTranscript V P₀) i pref a| ≤
          2 * δ := by
      have hdp := statDist_pushforward_le fH D_sim (kRoundRealTranscript V P₀)
      rw [statDist_comm D_sim (kRoundRealTranscript V P₀)] at hdp
      have heq :
          ∑ pref : KRoundPrefix i.val A B, ∑ a : Fin A,
            |kRoundHistProb D_sim i pref a - kRoundHistProb (kRoundRealTranscript V P₀) i pref a| =
          2 * statDist (pushforward fH D_sim) (pushforward fH (kRoundRealTranscript V P₀)) := by
        unfold statDist pushforward kRoundHistProb
        rw [← mul_assoc]; norm_num
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun pref _ => Finset.sum_congr rfl fun a _ => ?_
        congr 1
        · congr 1
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext rm; simp [fH, Prod.mk.injEq]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext rm; simp [fH, Prod.mk.injEq]
      linarith
    linarith
  have htelesc : ∀ j : Nat, j ≤ k →
      statDist (kRoundRealTranscript V (kRoundHybridProver P₀ P_S j))
        (kRoundRealTranscript V (kRoundHybridProver P₀ P_S 0)) ≤ 2 * (j : ℚ) * δ := by
    intro j
    induction j with
    | zero =>
        intro _; simp
    | succ j ih =>
        intro hj
        have h1 := statDist_triangle
          (kRoundRealTranscript V (kRoundHybridProver P₀ P_S (j + 1)))
          (kRoundRealTranscript V (kRoundHybridProver P₀ P_S j))
          (kRoundRealTranscript V (kRoundHybridProver P₀ P_S 0))
        have h2 := hstep ⟨j, hj⟩
        have h3 := ih (Nat.le_of_succ_le hj)
        push_cast
        linarith
  have hQ0 : kRoundHybridProver P₀ P_S 0 = P_S := by
    unfold kRoundHybridProver
    cases h : P_S
    simp
  have hQk : kRoundHybridProver P₀ P_S k = P₀ := by
    unfold kRoundHybridProver
    cases h : P₀
    congr 1
    funext i pref a
    simp [i.isLt]
  have hmain := htelesc k (le_refl k)
  rw [hQ0, hQk, statDist_comm] at hmain
  refine ⟨hmain, ?_⟩
  have htri2 := statDist_triangle
    (kRoundRealTranscript V P_S) (kRoundRealTranscript V P₀) D_sim
  linarith

/-- **General `k`-Round NO-Instance Statistical Gap (`kRound_no_instance_statDist_gap`):**
Under soundness `≤ ε` against every prover (in particular against `kRoundMimicProver V D_sim`),
either `D_sim` accepts with probability `≤ 1/2`, or `D_sim` is at statistical distance at least
`1/2 - ε` from the real interaction `kRoundRealTranscript V (kRoundMimicProver V D_sim)`. -/
theorem kRound_no_instance_statDist_gap {k R A B : Nat}
    (V : KRoundVerifier k R A B) (D_sim : FinDist (Fin R × KRoundConv k A B)) {ε : ℚ}
    (hsnd : ∀ P : KRoundProver k A B, kRoundAcceptProb V P ≤ ε) :
    probEvent D_sim (kRoundAcceptEvent V) ≤ (1 : ℚ) / 2 ∨
      (1 : ℚ) / 2 - ε ≤ statDist D_sim (kRoundRealTranscript V (kRoundMimicProver V D_sim)) := by
  by_cases hacc : probEvent D_sim (kRoundAcceptEvent V) ≤ (1 : ℚ) / 2
  · exact Or.inl hacc
  · right
    push Not at hacc
    have hlip := abs_probEvent_sub_le_statDist D_sim
      (kRoundRealTranscript V (kRoundMimicProver V D_sim)) (kRoundAcceptEvent V)
    rw [abs_le] at hlip
    have hs := hsnd (kRoundMimicProver V D_sim)
    unfold kRoundAcceptProb at hs
    linarith

/-- `t`-fold parallel product statistical-distance bound for `k`-round simulators: if
`statDist (kRoundRealTranscript V P₀) D_sim ≤ δ`, then `t`-fold parallel execution amplifies
statistical distance by at most `t * (2 * k + 1) * δ` against the mimicking prover. -/
theorem ah91_parallel_product_statDist_bound {k R A B : Nat} (t : Nat)
    (V : KRoundVerifier k R A B) (P₀ : KRoundProver k A B)
    (D_sim : FinDist (Fin R × KRoundConv k A B)) {δ : ℚ}
    (hzk : statDist (kRoundRealTranscript V P₀) D_sim ≤ δ) :
    statDist (powDist t (kRoundRealTranscript V (kRoundMimicProver V D_sim))) (powDist t D_sim) ≤
      (t : ℚ) * ((2 * (k : ℚ) + 1) * δ) := by
  have h1 := statDist_powDist_le t (kRoundRealTranscript V (kRoundMimicProver V D_sim)) D_sim
  have h2 := (kRound_mimicProver_statDist_le V P₀ D_sim hzk).2
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg t))

/-! ## Section 3: Flagship Theorem 1 — `SZK ⊆ AM` (`ah91_szk_subset_am`) -/

/-- `CorePolyTimeFn` closure for testing exact length equality `(f u).length = (g u).length`. -/
theorem core_lenEqFun {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length = (g u).length)]) :=
  (core_eqBit (core_replicateFalse hf) (core_replicateFalse hg)).of_eq fun u => by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have hlen := congrArg List.length h
      simpa only [List.length_replicate] using hlen
    · intro h
      rw [h]

/-- Exact probability invariance under padding Arthur's coin tape with unused trailing bits. -/
private theorem wordsOfLen_take_prob_eq (a b : Nat) (P : Word → Bool) :
    (((wordsOfLen (a + b)).filter (fun r => P (r.take a))).length : ℚ) /
      ((2 : ℚ) ^ (a + b)) =
    (((wordsOfLen a).filter P).length : ℚ) / ((2 : ℚ) ^ a) := by
  have hcnt :
      ((wordsOfLen (a + b)).filter (fun r => P (r.take a))).length =
        ((wordsOfLen a).filter P).length * 2 ^ b := by
    rw [wordsOfLen_add_eq_flatMap a b]
    have hfm : ∀ (xs : List Word), (∀ u ∈ xs, u.length = a) →
        ((xs.flatMap (fun u => (wordsOfLen b).map (fun v => u ++ v))).filter
          (fun r => P (r.take a))).length = (xs.filter P).length * 2 ^ b := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons u us ih =>
          have hu : u.length = a := hxs u List.mem_cons_self
          have hus : ∀ w ∈ us, w.length = a := fun w hw => hxs w (List.mem_cons_of_mem _ hw)
          rw [List.flatMap_cons, List.filter_append, List.length_append, ih hus, List.filter_cons]
          have hmap :
              (((wordsOfLen b).map (fun v => u ++ v)).filter (fun r => P (r.take a))).length =
                if P u = true then 2 ^ b else 0 := by
            rw [List.filter_map]
            have hcomp : ((fun r => P (r.take a)) ∘ fun v => u ++ v) = fun _ => P u := by
              funext v
              simp only [Function.comp_apply, List.take_left' hu]
            rw [List.length_map, hcomp]
            cases hPu : P u <;> simp [wordsOfLen_length]
          rw [hmap]
          cases hPu : P u
          · simp
          · simp only [↓reduceIte, List.length_cons]
            ring
    exact hfm (wordsOfLen a) (fun u hu => (mem_wordsOfLen_iff a u).mp hu)
  have hq :
      (((wordsOfLen (a + b)).filter (fun r => P (r.take a))).length : ℚ) =
        (((wordsOfLen a).filter P).length : ℚ) * (2 : ℚ) ^ b := by
    exact_mod_cast hcnt
  rw [hq, pow_add]
  have h2b : (2 : ℚ) ^ b ≠ 0 := by positivity
  field_simp [h2b]

open Classical in
/-- **Parameterized Flagship Theorem 1 (`ah91_szkParams_subset_am`):**
Every language in `InSZKParams c s δ` with `1 / 2 ≤ c - δ` and `32 * s ≤ 1` belongs to `InAM`,
witnessed by a certified `CorePolyTimeFn` `2`-round Goldwasser–Sipser `AMProtocol` over the
`4`-bit-padded accepting simulator-coin set. -/
theorem ah91_szkParams_subset_am {c s δ : ℚ} {L : Lang}
    (hcomp_gap : (1 : ℚ) / 2 ≤ c - δ) (hsnd_gap : 32 * s ≤ 1)
    (hSZK : InSZKParams c s δ L) : InAM L := by
  rcases hSZK with ⟨V, P, S, hcomp, hsnd, hzk⟩
  let cr' : Nat := (V.cr + 1) * (V.cr + 5)
  let kr' : Nat := 2 * V.kr
  let cw' : Nat := 2 * S.cs + 5
  let kw' : Nat := S.ks
  have hkey_le : ∀ x : Word, (V.rLen x + 1) * (V.rLen x + 5) ≤ cr' * (x.length + 1) ^ kr' := by
    intro x
    have h1 : 1 ≤ (x.length + 1) ^ V.kr := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have ha : V.rLen x + 1 ≤ (V.cr + 1) * (x.length + 1) ^ V.kr := by
      dsimp only [InteractiveSystem.rLen]
      calc V.cr * (x.length + 1) ^ V.kr + 1
          ≤ V.cr * (x.length + 1) ^ V.kr + (x.length + 1) ^ V.kr := Nat.add_le_add_left h1 _
        _ = (V.cr + 1) * (x.length + 1) ^ V.kr := by ring
    have hb : V.rLen x + 5 ≤ (V.cr + 5) * (x.length + 1) ^ V.kr := by
      dsimp only [InteractiveSystem.rLen]
      have h5 : 5 ≤ 5 * (x.length + 1) ^ V.kr := by linarith
      calc V.cr * (x.length + 1) ^ V.kr + 5
          ≤ V.cr * (x.length + 1) ^ V.kr + 5 * (x.length + 1) ^ V.kr := Nat.add_le_add_left h5 _
        _ = (V.cr + 5) * (x.length + 1) ^ V.kr := by ring
    calc (V.rLen x + 1) * (V.rLen x + 5)
        ≤ ((V.cr + 1) * (x.length + 1) ^ V.kr) * ((V.cr + 5) * (x.length + 1) ^ V.kr) :=
          Nat.mul_le_mul ha hb
      _ = cr' * ((x.length + 1) ^ V.kr * (x.length + 1) ^ V.kr) := by dsimp only [cr']; ring
      _ = cr' * (x.length + 1) ^ kr' := by rw [← pow_add, show V.kr + V.kr = kr' by dsimp only [kr']; ring]
  have hw_le : ∀ (x ω pad : Word), ω.length = S.sLen x → pad.length = 4 →
      (pairWord ω pad).length ≤ cw' * (x.length + 1) ^ kw' := by
    intro x ω pad hω hpad
    have h1 : 1 ≤ (x.length + 1) ^ S.ks := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [pairWord_length, hω, hpad]
    dsimp only [TranscriptSimulator.sLen, cw', kw']
    calc 2 * (S.cs * (x.length + 1) ^ S.ks) + 4 + 1
        = 2 * S.cs * (x.length + 1) ^ S.ks + 5 := by ring
      _ ≤ 2 * S.cs * (x.length + 1) ^ S.ks + 5 * (x.length + 1) ^ S.ks := by nlinarith
      _ = (2 * S.cs + 5) * (x.length + 1) ^ S.ks := by ring
  let verifyAM : Word → Word → Word → Bool := fun x coins w =>
    let ω := fstWord w
    let pad := sndWord w
    let rL := V.rLen x
    let key := coins.take ((rL + 1) * (rL + 5))
    decide (ω.length = S.sLen x) &&
    decide (pad.length = 4) &&
    V.accept x (S.simCoin x ω) (S.simMsg x ω) &&
    decide (gf2Hash (rL + 4) (rL + 1) key (S.simCoin x ω ++ pad) = List.replicate (rL + 1) false)
  have hcore_verify :
      CorePolyTimeFn (fun z =>
        [verifyAM (fstWord (fstWord z)) (sndWord (fstWord z)) (sndWord z)]) := by
    have hx : CorePolyTimeFn (fun z => fstWord (fstWord z)) := core_fst_of core_fst
    have hcoins : CorePolyTimeFn (fun z => sndWord (fstWord z)) := core_snd_of core_fst
    have hω : CorePolyTimeFn (fun z => fstWord (sndWord z)) := core_fst_of core_snd
    have hpad : CorePolyTimeFn (fun z => sndWord (sndWord z)) := core_snd_of core_snd
    have hrU : CorePolyTimeFn (fun z => List.replicate (V.rLen (fstWord (fstWord z))) true) :=
      core_polyUnary V.cr V.kr hx
    have hsU : CorePolyTimeFn (fun z => List.replicate (S.sLen (fstWord (fstWord z))) true) :=
      core_polyUnary S.cs S.ks hx
    have htU : CorePolyTimeFn (fun z => List.replicate (V.rLen (fstWord (fstWord z)) + 1) true) :=
      (core_consBit_of hrU true).of_eq fun z => by simp [List.replicate_succ]
    have hdU : CorePolyTimeFn (fun z => List.replicate (V.rLen (fstWord (fstWord z)) + 4) true) :=
      (core_append (core_const (List.replicate 4 true)) hrU).of_eq fun z => by
        rw [← List.replicate_add, Nat.add_comm]
    have hd1U : CorePolyTimeFn (fun z => List.replicate (V.rLen (fstWord (fstWord z)) + 5) true) :=
      (core_consBit_of hdU true).of_eq fun z => by simp [List.replicate_succ]
    have hkU : CorePolyTimeFn (fun z =>
        btUnaryMul (List.replicate (V.rLen (fstWord (fstWord z)) + 1) true)
          (List.replicate (V.rLen (fstWord (fstWord z)) + 5) true)) :=
      core_btUnaryMul htU hd1U
    have hkey : CorePolyTimeFn (fun z =>
        (sndWord (fstWord z)).take
          ((V.rLen (fstWord (fstWord z)) + 1) * (V.rLen (fstWord (fstWord z)) + 5))) :=
      (core_takeUnary hkU hcoins).of_eq fun z => by
        rw [takeUnary_eq, btUnaryMul_len, List.length_replicate, List.length_replicate]
    have hsc : CorePolyTimeFn (fun z => S.simCoin (fstWord (fstWord z)) (fstWord (sndWord z))) :=
      (core_comp S.core_simCoin (core_pair hx hω)).of_eq fun z => by
        simp [fstWord_pairWord, sndWord_pairWord]
    have hsm : CorePolyTimeFn (fun z => S.simMsg (fstWord (fstWord z)) (fstWord (sndWord z))) :=
      (core_comp S.core_simMsg (core_pair hx hω)).of_eq fun z => by
        simp [fstWord_pairWord, sndWord_pairWord]
    have hacc : CorePolyTimeFn (fun z =>
        [V.accept (fstWord (fstWord z)) (S.simCoin (fstWord (fstWord z)) (fstWord (sndWord z)))
          (S.simMsg (fstWord (fstWord z)) (fstWord (sndWord z)))]) :=
      (core_comp V.core_accept (core_pair (core_pair hx hsc) hsm)).of_eq fun z => by
        simp [fstWord_pairWord, sndWord_pairWord]
    have hlenω : CorePolyTimeFn (fun z =>
        [decide ((fstWord (sndWord z)).length = S.sLen (fstWord (fstWord z)))]) :=
      (core_lenEqFun hω hsU).of_eq fun z => by simp [List.length_replicate]
    have hlenPad : CorePolyTimeFn (fun z => [decide ((sndWord (sndWord z)).length = 4)]) :=
      (core_lenEqFun hpad (core_const (List.replicate 4 true))).of_eq fun z => by
        rfl
    have hhash : CorePolyTimeFn (fun z =>
        gf2Hash (V.rLen (fstWord (fstWord z)) + 4) (V.rLen (fstWord (fstWord z)) + 1)
          ((sndWord (fstWord z)).take
            ((V.rLen (fstWord (fstWord z)) + 1) * (V.rLen (fstWord (fstWord z)) + 5)))
          (S.simCoin (fstWord (fstWord z)) (fstWord (sndWord z)) ++ sndWord (sndWord z))) :=
      (core_gf2Hash hdU htU hkey (core_append hsc hpad)).of_eq fun z => by
        simp [List.length_replicate]
    have hzero : CorePolyTimeFn (fun z => List.replicate (V.rLen (fstWord (fstWord z)) + 1) false) :=
      (core_replicateFalse htU).of_eq fun z => by simp [List.length_replicate]
    have hheq : CorePolyTimeFn (fun z =>
        [decide (gf2Hash (V.rLen (fstWord (fstWord z)) + 4) (V.rLen (fstWord (fstWord z)) + 1)
          ((sndWord (fstWord z)).take
            ((V.rLen (fstWord (fstWord z)) + 1) * (V.rLen (fstWord (fstWord z)) + 5)))
          (S.simCoin (fstWord (fstWord z)) (fstWord (sndWord z)) ++ sndWord (sndWord z)) =
          List.replicate (V.rLen (fstWord (fstWord z)) + 1) false)]) :=
      core_eqBit hhash hzero
    exact core_andBit (core_andBit (core_andBit hlenω hlenPad) hacc) hheq
  -- Helper characterizing the padded accepting-coin list `S_AM x` of `(V.rLen x + 4)`-bit words.
  let S_AM (x : Word) : List Word :=
    (wordsOfLen (V.rLen x + 4)).filter fun u =>
      decide (∃ ω : Word, ω.length = S.sLen x ∧
        S.simCoin x ω = u.take (V.rLen x) ∧ V.accept x (S.simCoin x ω) (S.simMsg x ω) = true)
  have hS_AM_nodup : ∀ x : Word, (S_AM x).Nodup := fun x =>
    (wordsOfLen_nodup (V.rLen x + 4)).filter _
  have hS_AM_len : ∀ (x : Word), ∀ u ∈ S_AM x, u.length = V.rLen x + 4 := fun x u hu =>
    (mem_wordsOfLen_iff _ u).mp (List.mem_filter.mp hu).1
  have hS_AM_card : ∀ x : Word, (S_AM x).length = 16 * (accCoinFinset S x).card := by
    intro x
    let P_acc : Word → Bool := fun r =>
      decide (∃ ω : Word, ω.length = S.sLen x ∧ S.simCoin x ω = r ∧
        V.accept x (S.simCoin x ω) (S.simMsg x ω) = true)
    have hpad_cnt : (S_AM x).length = ((wordsOfLen (V.rLen x)).filter P_acc).length * 2 ^ 4 := by
      have hq := wordsOfLen_take_prob_eq (V.rLen x) 4 P_acc
      have h2a : (0 : ℚ) < (2 : ℚ) ^ V.rLen x := by positivity
      have h2b : (0 : ℚ) < (2 : ℚ) ^ (V.rLen x + 4) := by positivity
      have hmul :
          (((wordsOfLen (V.rLen x + 4)).filter (fun r => P_acc (r.take (V.rLen x)))).length : ℚ) =
            (((wordsOfLen (V.rLen x)).filter P_acc).length : ℚ) * (2 : ℚ) ^ 4 := by
        rw [div_eq_div_iff (ne_of_gt h2b) (ne_of_gt h2a)] at hq
        rw [pow_add] at hq
        have h2ne : (2 : ℚ) ^ V.rLen x ≠ 0 := ne_of_gt h2a
        nlinarith
      exact_mod_cast hmul
    have hfin_eq : ((wordsOfLen (V.rLen x)).filter P_acc).length = (accCoinFinset S x).card := by
      rw [← card_filter_fin_eq_wordsOfLen_filter (V.rLen x) P_acc]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_acc, accCoinFinset,
        decide_eq_true_eq]
      constructor
      · rintro ⟨ω, hωlen, hcoin, hacc⟩
        refine ⟨idxOfWord (S.sLen x) ω, ?_, ?_⟩
        · simp only [TranscriptSimulator.evalIdx, wordOfIdx_idxOfWord (S.sLen x) ω hωlen, hcoin,
            idxOfWord_wordOfIdx]
        · simp only [simAccEvent, transcriptAcceptEvent, TranscriptSimulator.evalIdx,
            wordOfIdx_idxOfWord (S.sLen x) ω hωlen,
            wordOfIdx_idxOfWord (V.rLen x) _ (S.simCoin_len x ω hωlen),
            wordOfIdx_idxOfWord (V.mLen x) _ (S.simMsg_len x ω hωlen)]
          exact hacc
      · rintro ⟨ω, hr, hacc⟩
        refine ⟨wordOfIdx (S.sLen x) ω, wordOfIdx_length (S.sLen x) ω, ?_, ?_⟩
        · have hc_len := S.simCoin_len x (wordOfIdx (S.sLen x) ω) (wordOfIdx_length _ ω)
          rw [← hr]
          exact (wordOfIdx_idxOfWord (V.rLen x) _ hc_len).symm
        · have hc_len := S.simCoin_len x (wordOfIdx (S.sLen x) ω) (wordOfIdx_length _ ω)
          have hm_len := S.simMsg_len x (wordOfIdx (S.sLen x) ω) (wordOfIdx_length _ ω)
          simpa only [simAccEvent, transcriptAcceptEvent, TranscriptSimulator.evalIdx,
            wordOfIdx_idxOfWord (V.rLen x) _ hc_len,
            wordOfIdx_idxOfWord (V.mLen x) _ hm_len] using hacc
    rw [hpad_cnt, hfin_eq]
    ring
  -- Equivalence between existence of a bounded/unbounded witness for `verifyAM` and `gf2ZeroCount ≥ 1`.
  have hhit_iff : ∀ (x key : Word),
      (∃ w : Word, w.length ≤ cw' * (x.length + 1) ^ kw' ∧
        verifyAM x key w = true) ↔
      (1 ≤ gf2ZeroCount (V.rLen x + 4) (V.rLen x + 1) (S_AM x)
        (key.take ((V.rLen x + 1) * (V.rLen x + 5)))) := by
    intro x key
    constructor
    · rintro ⟨w, _, hv⟩
      simp only [verifyAM, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨hω, hpad⟩, hacc⟩, hhash⟩
      let u := S.simCoin x (fstWord w) ++ sndWord w
      have hu_len : u.length = V.rLen x + 4 := by
        rw [List.length_append, S.simCoin_len x _ hω, hpad]
      have hu_mem : u ∈ S_AM x := by
        rw [List.mem_filter]
        refine ⟨(mem_wordsOfLen_iff _ u).mpr hu_len, decide_eq_true ⟨fstWord w, hω, ?_, hacc⟩⟩
        rw [List.take_left' (S.simCoin_len x _ hω)]
      have hu_filt : u ∈ (S_AM x).filter (fun z =>
          decide (gf2Hash (V.rLen x + 4) (V.rLen x + 1)
            (key.take ((V.rLen x + 1) * (V.rLen x + 5))) z =
            List.replicate (V.rLen x + 1) false)) :=
        List.mem_filter.mpr ⟨hu_mem, decide_eq_true hhash⟩
      exact List.length_pos_of_mem hu_filt
    · intro hpos
      obtain ⟨u, hu_filt⟩ := List.exists_mem_of_length_pos hpos
      rw [List.mem_filter, decide_eq_true_eq] at hu_filt
      rcases hu_filt with ⟨hu_mem, hhash⟩
      rw [List.mem_filter, decide_eq_true_eq] at hu_mem
      rcases hu_mem with ⟨hu_len_m, ⟨ω, hωlen, hcoin, hacc⟩⟩
      have hu_len : u.length = V.rLen x + 4 := (mem_wordsOfLen_iff _ u).mp hu_len_m
      let pad := u.drop (V.rLen x)
      have hpad_len : pad.length = 4 := by rw [List.length_drop, hu_len]; omega
      have hu_eq : S.simCoin x ω ++ pad = u := by
        rw [hcoin]; exact List.take_append_drop (V.rLen x) u
      refine ⟨pairWord ω pad, hw_le x ω pad hωlen hpad_len, ?_⟩
      simp only [verifyAM, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hωlen, hpad_len⟩, hacc⟩, by rw [hu_eq]; exact hhash⟩
  have hhit_iff_unb : ∀ (x key : Word),
      (∃ w : Word, verifyAM x key w = true) ↔
      (1 ≤ gf2ZeroCount (V.rLen x + 4) (V.rLen x + 1) (S_AM x)
        (key.take ((V.rLen x + 1) * (V.rLen x + 5)))) := by
    intro x key
    constructor
    · rintro ⟨w, hv⟩
      simp only [verifyAM, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨hω, hpad⟩, hacc⟩, hhash⟩
      let u := S.simCoin x (fstWord w) ++ sndWord w
      have hu_len : u.length = V.rLen x + 4 := by
        rw [List.length_append, S.simCoin_len x _ hω, hpad]
      have hu_mem : u ∈ S_AM x := by
        rw [List.mem_filter]
        refine ⟨(mem_wordsOfLen_iff _ u).mpr hu_len, decide_eq_true ⟨fstWord w, hω, ?_, hacc⟩⟩
        rw [List.take_left' (S.simCoin_len x _ hω)]
      have hu_filt : u ∈ (S_AM x).filter (fun z =>
          decide (gf2Hash (V.rLen x + 4) (V.rLen x + 1)
            (key.take ((V.rLen x + 1) * (V.rLen x + 5))) z =
            List.replicate (V.rLen x + 1) false)) :=
        List.mem_filter.mpr ⟨hu_mem, decide_eq_true hhash⟩
      exact List.length_pos_of_mem hu_filt
    · intro hpos
      obtain ⟨w, _, hv⟩ := (hhit_iff x key).mpr hpos
      exact ⟨w, hv⟩
  refine ⟨⟨cr', kr', cw', kw', verifyAM, hcore_verify, fun x hLx => ?_, fun x hLx => ?_⟩⟩
  · set rTot := cr' * (x.length + 1) ^ kr'
    set kLen := (V.rLen x + 1) * (V.rLen x + 5)
    have hsplit : rTot = kLen + (rTot - kLen) := by have := hkey_le x; omega
    have hfilt_eq :
        ((wordsOfLen rTot).filter fun coins =>
            decide (∃ w : Word, w.length ≤ cw' * (x.length + 1) ^ kw' ∧ verifyAM x coins w = true)) =
        ((wordsOfLen rTot).filter fun coins =>
            decide (1 ≤ gf2ZeroCount (V.rLen x + 4) (V.rLen x + 1) (S_AM x) (coins.take kLen))) :=
      List.filter_congr fun coins _ => Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]; exact hhit_iff x coins)
    dsimp only
    rw [hfilt_eq, hsplit,
      wordsOfLen_take_prob_eq kLen (rTot - kLen)
        (fun k => decide (1 ≤ gf2ZeroCount (V.rLen x + 4) (V.rLen x + 1) (S_AM x) k))]
    have hge_card := accCoinFinset_card_ge_of_yes (hcomp x hLx) (hzk x hLx)
    have hS_q : (8 : ℚ) * (2 : ℚ) ^ V.rLen x ≤ ((S_AM x).length : ℚ) := by
      rw [hS_AM_card x]
      push_cast
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ V.rLen x := by positivity
      nlinarith
    have hS_pos : 1 ≤ (S_AM x).length := by
      have h2pos : (1 : ℚ) ≤ (2 : ℚ) ^ V.rLen x := by
        exact_mod_cast Nat.one_le_pow (V.rLen x) 2 (by decide)
      have hge1 : (1 : ℚ) ≤ ((S_AM x).length : ℚ) := by linarith
      exact_mod_cast hge1
    have hgs := gf2ListHitProb_ge (V.rLen x + 4) (V.rLen x + 1) (S_AM x)
      (hS_AM_nodup x) (hS_AM_len x) hS_pos
    have h2t_le : 4 * (2 : ℚ) ^ (V.rLen x + 1) ≤ ((S_AM x).length : ℚ) := by
      rw [pow_succ']
      linarith
    have hS_qpos : (0 : ℚ) < ((S_AM x).length : ℚ) := by exact_mod_cast hS_pos
    have hdiv_le : ((2 : ℚ) ^ (V.rLen x + 1)) / ((S_AM x).length : ℚ) ≤ (1 : ℚ) / 4 := by
      rw [div_le_div_iff₀ hS_qpos (by norm_num)]
      linarith
    have hprob_eq :
        (((wordsOfLen kLen).filter fun k =>
            decide (1 ≤ gf2ZeroCount (V.rLen x + 4) (V.rLen x + 1) (S_AM x) k)).length : ℚ) /
          ((2 : ℚ) ^ kLen) = gf2ListHitProb (V.rLen x + 4) (V.rLen x + 1) (S_AM x) := rfl
    rw [hprob_eq]
    linarith
  · set rTot := cr' * (x.length + 1) ^ kr'
    set kLen := (V.rLen x + 1) * (V.rLen x + 5)
    have hsplit : rTot = kLen + (rTot - kLen) := by have := hkey_le x; omega
    have hfilt_eq :
        ((wordsOfLen rTot).filter fun coins =>
            decide (∃ w : Word, verifyAM x coins w = true)) =
        ((wordsOfLen rTot).filter fun coins =>
            decide (1 ≤ gf2ZeroCount (V.rLen x + 4) (V.rLen x + 1) (S_AM x) (coins.take kLen))) :=
      List.filter_congr fun coins _ => Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]; exact hhit_iff_unb x coins)
    dsimp only
    rw [hfilt_eq, hsplit,
      wordsOfLen_take_prob_eq kLen (rTot - kLen)
        (fun k => decide (1 ≤ gf2ZeroCount (V.rLen x + 4) (V.rLen x + 1) (S_AM x) k))]
    have hgs := gf2ListHitProb_le (V.rLen x + 4) (V.rLen x + 1) (S_AM x)
    have hle_card := accCoinFinset_card_le_of_no S (hsnd x hLx)
    have hS_le : 4 * ((S_AM x).length : ℚ) ≤ (2 : ℚ) ^ (V.rLen x + 1) := by
      rw [hS_AM_card x, pow_succ']
      push_cast
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ V.rLen x := by positivity
      nlinarith
    have h2t_pos : (0 : ℚ) < (2 : ℚ) ^ (V.rLen x + 1) := by positivity
    have hdiv_le : ((S_AM x).length : ℚ) / ((2 : ℚ) ^ (V.rLen x + 1)) ≤ (1 : ℚ) / 4 := by
      rw [div_le_div_iff₀ h2t_pos (by norm_num)]
      linarith
    have hprob_eq :
        (((wordsOfLen kLen).filter fun k =>
            decide (1 ≤ gf2ZeroCount (V.rLen x + 4) (V.rLen x + 1) (S_AM x) k)).length : ℚ) /
          ((2 : ℚ) ^ kLen) = gf2ListHitProb (V.rLen x + 4) (V.rLen x + 1) (S_AM x) := rfl
    rw [hprob_eq]
    exact le_trans hgs hdiv_le

/-- **Flagship Theorem 1 (`ah91_szk_subset_am`):**
Every Statistical Zero-Knowledge language lies in `AM` (`InSZK L → InAM L`). -/
theorem ah91_szk_subset_am {L : Lang} (hSZK : InSZK L) : InAM L :=
  ah91_szkParams_subset_am (by norm_num) (by norm_num) hSZK

/-! ## Section 4: Flagship Theorem 2 — `SZK ⊆ co-AM` (`ah91_szk_subset_co_am`) -/

-- Exact splitting of a `wordsOfLen (a + b)` filter count into a sum over prefix `ω ∈ wordsOfLen a`
-- of the inner suffix filter counts over `k ∈ wordsOfLen b`.
private theorem wordsOfLen_add_filter_eq_sum (a b : Nat) (P : Word → Word → Bool) :
    ((wordsOfLen (a + b)).filter (fun r => P (r.take a) (r.drop a))).length =
      ((wordsOfLen a).map (fun ω => ((wordsOfLen b).filter (fun k => P ω k)).length)).sum := by
  rw [wordsOfLen_add_eq_flatMap a b]
  have hfm : ∀ (xs : List Word), (∀ u ∈ xs, u.length = a) →
      ((xs.flatMap (fun u => (wordsOfLen b).map (fun v => u ++ v))).filter
        (fun r => P (r.take a) (r.drop a))).length =
      (xs.map (fun ω => ((wordsOfLen b).filter (fun k => P ω k)).length)).sum := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons u us ih =>
        have hu : u.length = a := hxs u List.mem_cons_self
        have hus : ∀ w ∈ us, w.length = a := fun w hw => hxs w (List.mem_cons_of_mem _ hw)
        rw [List.flatMap_cons, List.filter_append, List.length_append, ih hus, List.map_cons,
          List.sum_cons]
        congr 1
        rw [List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun v _ => ?_
        simp only [Function.comp_apply, List.take_left' hu, List.drop_left' hu]
  exact hfm (wordsOfLen a) (fun u hu => (mem_wordsOfLen_iff a u).mp hu)

-- Certified verifier for the co-AM protocol in Aiello–Håstad (1991).
private def coAMVerify (V : InteractiveSystem) (S : TranscriptSimulator V)
    (x coins w : Word) : Bool :=
  let sL := S.sLen x
  let rL := V.rLen x
  let d := sL + rL + 6
  let t := sL + 10
  let kLen := t * (d + 1)
  let ω := coins.take sL
  let key := (coins.drop sL).take kLen
  !(V.accept x (S.simCoin x ω) (S.simMsg x ω)) ||
  (decide (w.length = d) &&
   decide (S.simCoin x (w.take sL) = S.simCoin x ω) &&
   decide (gf2Hash d t key w = List.replicate t false))

-- Padded preimage list of `(S.sLen x + V.rLen x + 6)`-bit words whose `S.sLen x`-bit prefix
-- induces the same simulator coin `S.simCoin x ω`.
private def coAMPre (V : InteractiveSystem) (S : TranscriptSimulator V) (x ω : Word) : List Word :=
  (wordsOfLen (S.sLen x + V.rLen x + 6)).filter fun w =>
    decide (S.simCoin x (w.take (S.sLen x)) = S.simCoin x ω)

private theorem coAMPre_nodup (V : InteractiveSystem) (S : TranscriptSimulator V) (x ω : Word) :
    (coAMPre V S x ω).Nodup :=
  (wordsOfLen_nodup _).filter _

private theorem coAMPre_len (V : InteractiveSystem) (S : TranscriptSimulator V) (x ω : Word) :
    ∀ w ∈ coAMPre V S x ω, w.length = S.sLen x + V.rLen x + 6 := fun w hw =>
  (mem_wordsOfLen_iff _ w).mp (List.mem_filter.mp hw).1

private theorem coAMVerify_core (V : InteractiveSystem) (S : TranscriptSimulator V) :
    CorePolyTimeFn (fun z =>
      [coAMVerify V S (fstWord (fstWord z)) (sndWord (fstWord z)) (sndWord z)]) := by
  have hx : CorePolyTimeFn (fun z => fstWord (fstWord z)) := core_fst_of core_fst
  have hcoins : CorePolyTimeFn (fun z => sndWord (fstWord z)) := core_snd_of core_fst
  have hw : CorePolyTimeFn (fun z => sndWord z) := core_snd
  have hsU : CorePolyTimeFn (fun z => List.replicate (S.sLen (fstWord (fstWord z))) true) :=
    core_polyUnary S.cs S.ks hx
  have hrU : CorePolyTimeFn (fun z => List.replicate (V.rLen (fstWord (fstWord z))) true) :=
    core_polyUnary V.cr V.kr hx
  have hdU : CorePolyTimeFn (fun z =>
      List.replicate (S.sLen (fstWord (fstWord z)) + V.rLen (fstWord (fstWord z)) + 6) true) :=
    (core_append (core_append hsU hrU) (core_const (List.replicate 6 true))).of_eq fun z => by
      rw [← List.replicate_add, ← List.replicate_add]
  have hd1U : CorePolyTimeFn (fun z =>
      List.replicate (S.sLen (fstWord (fstWord z)) + V.rLen (fstWord (fstWord z)) + 7) true) :=
    (core_consBit_of hdU true).of_eq fun z => by
      change true :: List.replicate (S.sLen (fstWord (fstWord z)) + V.rLen (fstWord (fstWord z)) + 6) true = _
      rw [← List.replicate_succ]
  have htU : CorePolyTimeFn (fun z =>
      List.replicate (S.sLen (fstWord (fstWord z)) + 10) true) :=
    (core_append hsU (core_const (List.replicate 10 true))).of_eq fun z => by
      rw [← List.replicate_add]
  have hkU : CorePolyTimeFn (fun z =>
      btUnaryMul (List.replicate (S.sLen (fstWord (fstWord z)) + 10) true)
        (List.replicate (S.sLen (fstWord (fstWord z)) + V.rLen (fstWord (fstWord z)) + 7) true)) :=
    core_btUnaryMul htU hd1U
  have hω : CorePolyTimeFn (fun z => (sndWord (fstWord z)).take (S.sLen (fstWord (fstWord z)))) :=
    (core_takeUnary hsU hcoins).of_eq fun z => by
      rw [takeUnary_eq, List.length_replicate]
  have hdrop : CorePolyTimeFn (fun z =>
      (sndWord (fstWord z)).drop (S.sLen (fstWord (fstWord z)))) :=
    (core_dropUnary hsU hcoins).of_eq fun z => by
      rw [dropUnary_eq, List.length_replicate]
  have hkey : CorePolyTimeFn (fun z =>
      ((sndWord (fstWord z)).drop (S.sLen (fstWord (fstWord z)))).take
        ((S.sLen (fstWord (fstWord z)) + 10) *
          (S.sLen (fstWord (fstWord z)) + V.rLen (fstWord (fstWord z)) + 7))) :=
    (core_takeUnary hkU hdrop).of_eq fun z => by
      rw [takeUnary_eq, btUnaryMul_len, List.length_replicate, List.length_replicate]
  have hw_take : CorePolyTimeFn (fun z => (sndWord z).take (S.sLen (fstWord (fstWord z)))) :=
    (core_takeUnary hsU hw).of_eq fun z => by
      rw [takeUnary_eq, List.length_replicate]
  have hscω : CorePolyTimeFn (fun z =>
      S.simCoin (fstWord (fstWord z))
        ((sndWord (fstWord z)).take (S.sLen (fstWord (fstWord z))))) :=
    (core_comp S.core_simCoin (core_pair hx hω)).of_eq fun z => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hsmω : CorePolyTimeFn (fun z =>
      S.simMsg (fstWord (fstWord z))
        ((sndWord (fstWord z)).take (S.sLen (fstWord (fstWord z))))) :=
    (core_comp S.core_simMsg (core_pair hx hω)).of_eq fun z => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hscw : CorePolyTimeFn (fun z =>
      S.simCoin (fstWord (fstWord z))
        ((sndWord z).take (S.sLen (fstWord (fstWord z))))) :=
    (core_comp S.core_simCoin (core_pair hx hw_take)).of_eq fun z => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hrej : CorePolyTimeFn (fun z =>
      [!(V.accept (fstWord (fstWord z))
        (S.simCoin (fstWord (fstWord z))
          ((sndWord (fstWord z)).take (S.sLen (fstWord (fstWord z)))))
        (S.simMsg (fstWord (fstWord z))
          ((sndWord (fstWord z)).take (S.sLen (fstWord (fstWord z))))))]) :=
    core_notBit ((core_comp V.core_accept (core_pair (core_pair hx hscω) hsmω)).of_eq fun z => by
      simp [fstWord_pairWord, sndWord_pairWord])
  have hlenw : CorePolyTimeFn (fun z =>
      [decide ((sndWord z).length =
        S.sLen (fstWord (fstWord z)) + V.rLen (fstWord (fstWord z)) + 6)]) :=
    (core_lenEqFun hw hdU).of_eq fun z => by simp [List.length_replicate]
  have hceq : CorePolyTimeFn (fun z =>
      [decide (S.simCoin (fstWord (fstWord z))
          ((sndWord z).take (S.sLen (fstWord (fstWord z)))) =
        S.simCoin (fstWord (fstWord z))
          ((sndWord (fstWord z)).take (S.sLen (fstWord (fstWord z)))))]) :=
    core_eqBit hscw hscω
  have hhash : CorePolyTimeFn (fun z =>
      gf2Hash (S.sLen (fstWord (fstWord z)) + V.rLen (fstWord (fstWord z)) + 6)
        (S.sLen (fstWord (fstWord z)) + 10)
        (((sndWord (fstWord z)).drop (S.sLen (fstWord (fstWord z)))).take
          ((S.sLen (fstWord (fstWord z)) + 10) *
            (S.sLen (fstWord (fstWord z)) + V.rLen (fstWord (fstWord z)) + 7)))
        (sndWord z)) :=
    (core_gf2Hash hdU htU hkey hw).of_eq fun z => by simp [List.length_replicate]
  have hzero : CorePolyTimeFn (fun z =>
      List.replicate (S.sLen (fstWord (fstWord z)) + 10) false) :=
    (core_replicateFalse htU).of_eq fun z => by simp [List.length_replicate]
  have hheq := core_eqBit hhash hzero
  exact core_orBit hrej (core_andBit (core_andBit hlenw hceq) hheq)

private theorem coAMPre_card (V : InteractiveSystem) (S : TranscriptSimulator V)
    (x : Word) (ωIdx : Fin (2 ^ S.sLen x)) :
    ((coAMPre V S x (wordOfIdx (S.sLen x) ωIdx)).length : ℚ) =
      ((2 : ℚ) ^ (S.sLen x + V.rLen x + 6)) *
        (simCoinDist S x).prob (S.evalIdx x ωIdx).1 := by
  let ω := wordOfIdx (S.sLen x) ωIdx
  have hω_len : ω.length = S.sLen x := wordOfIdx_length _ _
  let P_eq : Word → Bool := fun u => decide (S.simCoin x u = S.simCoin x ω)
  have hpad_q := wordsOfLen_take_prob_eq (S.sLen x) (V.rLen x + 6) P_eq
  have hassoc : S.sLen x + (V.rLen x + 6) = S.sLen x + V.rLen x + 6 := by omega
  rw [hassoc] at hpad_q
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ (S.sLen x + V.rLen x + 6) := by positivity
  have hpre_eq : ((coAMPre V S x ω).length : ℚ) / ((2 : ℚ) ^ (S.sLen x + V.rLen x + 6)) =
      (((wordsOfLen (S.sLen x)).filter P_eq).length : ℚ) / ((2 : ℚ) ^ S.sLen x) := hpad_q
  have hcard_eq :
      ((wordsOfLen (S.sLen x)).filter P_eq).length =
      (Finset.univ.filter (fun ω' : Fin (2 ^ S.sLen x) =>
        (S.evalIdx x ω').1 = (S.evalIdx x ωIdx).1)).card := by
    rw [← card_filter_fin_eq_wordsOfLen_filter (S.sLen x) P_eq]
    congr 1
    ext ω'
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, P_eq, decide_eq_true_eq,
      TranscriptSimulator.evalIdx]
    have h1 := S.simCoin_len x (wordOfIdx (S.sLen x) ω') (wordOfIdx_length _ _)
    have h2 := S.simCoin_len x ω hω_len
    constructor
    · intro h
      dsimp only [ω] at h
      rw [h]
    · intro h
      have h' := congrArg (wordOfIdx (V.rLen x)) h
      rw [wordOfIdx_idxOfWord _ _ h1, wordOfIdx_idxOfWord _ _ h2] at h'
      exact h'
  rw [hcard_eq, ← simCoinDist_prob_eq S x (S.evalIdx x ωIdx).1] at hpre_eq
  exact ((div_eq_iff (ne_of_gt h2pos)).mp hpre_eq).trans (mul_comm _ _)

private theorem coAMVerify_take_eq (V : InteractiveSystem) (S : TranscriptSimulator V)
    (x coins : Word) :
    coAMVerify V S x (coins.take (S.sLen x + (S.sLen x + 10) * (S.sLen x + V.rLen x + 7))) =
      coAMVerify V S x coins := by
  funext w
  have h1 : (coins.take (S.sLen x + (S.sLen x + 10) * (S.sLen x + V.rLen x + 7))).take (S.sLen x) =
      coins.take (S.sLen x) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have h2 :
      ((coins.take (S.sLen x + (S.sLen x + 10) * (S.sLen x + V.rLen x + 7))).drop (S.sLen x)).take
        ((S.sLen x + 10) * (S.sLen x + V.rLen x + 7)) =
      (coins.drop (S.sLen x)).take ((S.sLen x + 10) * (S.sLen x + V.rLen x + 7)) := by
    rw [List.drop_take, List.take_take]
    have hmin :
        min ((S.sLen x + 10) * (S.sLen x + V.rLen x + 7))
          (S.sLen x + (S.sLen x + 10) * (S.sLen x + V.rLen x + 7) - S.sLen x) =
        (S.sLen x + 10) * (S.sLen x + V.rLen x + 7) := by omega
    rw [hmin]
  dsimp only [coAMVerify]
  rw [h1, h2]

private theorem coAM_inner_iff_bd (V : InteractiveSystem) (S : TranscriptSimulator V)
    {x ω key : Word} {bound : Nat} (hbd : S.sLen x + V.rLen x + 6 ≤ bound)
    (hω : ω.length = S.sLen x) (hkey : key.length = (S.sLen x + 10) * (S.sLen x + V.rLen x + 7)) :
    (∃ w : Word, w.length ≤ bound ∧ coAMVerify V S x (ω ++ key) w = true) ↔
    (V.accept x (S.simCoin x ω) (S.simMsg x ω) = false ∨
      1 ≤ gf2ZeroCount (S.sLen x + V.rLen x + 6) (S.sLen x + 10) (coAMPre V S x ω) key) := by
  have htake : (ω ++ key).take (S.sLen x) = ω := List.take_left' hω
  have hdrop : ((ω ++ key).drop (S.sLen x)).take
      ((S.sLen x + 10) * (S.sLen x + V.rLen x + 7)) = key := by
    rw [List.drop_left' hω, List.take_of_length_le (le_of_eq hkey)]
  constructor
  · rintro ⟨w, _, hv⟩
    dsimp only [coAMVerify] at hv
    rw [htake, hdrop] at hv
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with hrej | ⟨⟨hwlen, hceq⟩, hhash⟩
    · exact Or.inl hrej
    · right
      have hw_mem : w ∈ coAMPre V S x ω :=
        List.mem_filter.mpr ⟨(mem_wordsOfLen_iff _ w).mpr hwlen, decide_eq_true hceq⟩
      have hw_filt : w ∈ (coAMPre V S x ω).filter (fun z =>
          decide (gf2Hash (S.sLen x + V.rLen x + 6) (S.sLen x + 10) key z =
            List.replicate (S.sLen x + 10) false)) :=
        List.mem_filter.mpr ⟨hw_mem, decide_eq_true hhash⟩
      exact List.length_pos_of_mem hw_filt
  · rintro (hrej | hpos)
    · refine ⟨[], Nat.zero_le _, ?_⟩
      dsimp only [coAMVerify]
      rw [htake, hrej]
      simp
    · obtain ⟨w, hw_filt⟩ := List.exists_mem_of_length_pos hpos
      rw [List.mem_filter, decide_eq_true_eq] at hw_filt
      rcases hw_filt with ⟨hw_mem, hhash⟩
      rw [coAMPre, List.mem_filter, decide_eq_true_eq] at hw_mem
      rcases hw_mem with ⟨hw_len_m, hceq⟩
      have hw_len : w.length = S.sLen x + V.rLen x + 6 := (mem_wordsOfLen_iff _ w).mp hw_len_m
      refine ⟨w, by rw [hw_len]; exact hbd, ?_⟩
      dsimp only [coAMVerify]
      rw [htake, hdrop]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨⟨hw_len, hceq⟩, hhash⟩

private theorem coAM_inner_iff_unb (V : InteractiveSystem) (S : TranscriptSimulator V)
    {x ω key : Word}
    (hω : ω.length = S.sLen x) (hkey : key.length = (S.sLen x + 10) * (S.sLen x + V.rLen x + 7)) :
    (∃ w : Word, coAMVerify V S x (ω ++ key) w = true) ↔
    (V.accept x (S.simCoin x ω) (S.simMsg x ω) = false ∨
      1 ≤ gf2ZeroCount (S.sLen x + V.rLen x + 6) (S.sLen x + 10) (coAMPre V S x ω) key) := by
  constructor
  · rintro ⟨w, hv⟩
    have htake : (ω ++ key).take (S.sLen x) = ω := List.take_left' hω
    have hdrop : ((ω ++ key).drop (S.sLen x)).take
        ((S.sLen x + 10) * (S.sLen x + V.rLen x + 7)) = key := by
      rw [List.drop_left' hω, List.take_of_length_le (le_of_eq hkey)]
    dsimp only [coAMVerify] at hv
    rw [htake, hdrop] at hv
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with hrej | ⟨⟨hwlen, hceq⟩, hhash⟩
    · exact Or.inl hrej
    · right
      have hw_mem : w ∈ coAMPre V S x ω :=
        List.mem_filter.mpr ⟨(mem_wordsOfLen_iff _ w).mpr hwlen, decide_eq_true hceq⟩
      have hw_filt : w ∈ (coAMPre V S x ω).filter (fun z =>
          decide (gf2Hash (S.sLen x + V.rLen x + 6) (S.sLen x + 10) key z =
            List.replicate (S.sLen x + 10) false)) :=
        List.mem_filter.mpr ⟨hw_mem, decide_eq_true hhash⟩
      exact List.length_pos_of_mem hw_filt
  · intro h
    obtain ⟨w, _, hv⟩ := (coAM_inner_iff_bd V S (le_refl _) hω hkey).mpr h
    exact ⟨w, hv⟩

-- Shared averaging identity rewriting `wordsOfLen rTot` acceptance probability into the
-- uniform average over simulator coins `ωIdx : Fin (2 ^ S.sLen x)` of the hash-key success rate.
private theorem coAM_prob_eq_avg (V : InteractiveSystem) (S : TranscriptSimulator V)
    (x : Word) (rTot : Nat) (P_need : Word → Bool)
    (hneed_le : S.sLen x + (S.sLen x + 10) * (S.sLen x + V.rLen x + 7) ≤ rTot)
    (htake : ∀ coins, P_need coins =
      P_need (coins.take (S.sLen x + (S.sLen x + 10) * (S.sLen x + V.rLen x + 7))))
    (hinner : ∀ ω key, ω.length = S.sLen x →
      key.length = (S.sLen x + 10) * (S.sLen x + V.rLen x + 7) →
      P_need (ω ++ key) = decide (V.accept x (S.simCoin x ω) (S.simMsg x ω) = false ∨
        1 ≤ gf2ZeroCount (S.sLen x + V.rLen x + 6) (S.sLen x + 10) (coAMPre V S x ω) key)) :
    (((wordsOfLen rTot).filter P_need).length : ℚ) / ((2 : ℚ) ^ rTot) =
      ((1 : ℚ) / ((2 : ℚ) ^ S.sLen x)) *
        ∑ ωIdx : Fin (2 ^ S.sLen x),
          (((wordsOfLen ((S.sLen x + 10) * (S.sLen x + V.rLen x + 7))).filter (fun key =>
            decide (V.accept x (S.simCoin x (wordOfIdx (S.sLen x) ωIdx))
              (S.simMsg x (wordOfIdx (S.sLen x) ωIdx)) = false ∨
              1 ≤ gf2ZeroCount (S.sLen x + V.rLen x + 6) (S.sLen x + 10)
                (coAMPre V S x (wordOfIdx (S.sLen x) ωIdx)) key))).length : ℚ) /
            ((2 : ℚ) ^ ((S.sLen x + 10) * (S.sLen x + V.rLen x + 7))) := by
  set sL := S.sLen x
  set rL := V.rLen x
  set kLen := (sL + 10) * (sL + rL + 7)
  set need := sL + kLen
  have hsplit : rTot = need + (rTot - need) := by omega
  have hfilt_take :
      (wordsOfLen rTot).filter P_need =
      (wordsOfLen rTot).filter (fun coins => P_need (coins.take need)) :=
    List.filter_congr fun coins _ => htake coins
  rw [hfilt_take, hsplit, wordsOfLen_take_prob_eq need (rTot - need) P_need]
  let Q_pair : Word → Word → Bool := fun ω key =>
    decide (V.accept x (S.simCoin x ω) (S.simMsg x ω) = false ∨
      1 ≤ gf2ZeroCount (sL + rL + 6) (sL + 10) (coAMPre V S x ω) key)
  have hpair_eq :
      ((wordsOfLen need).filter P_need).length =
        ((wordsOfLen sL).map (fun ω => ((wordsOfLen kLen).filter (Q_pair ω)).length)).sum := by
    have heq1 :
        (wordsOfLen (sL + kLen)).filter P_need =
        (wordsOfLen (sL + kLen)).filter (fun c => Q_pair (c.take sL) (c.drop sL)) := by
      refine List.filter_congr fun c hc => ?_
      have hclen : c.length = sL + kLen := (mem_wordsOfLen_iff _ c).mp hc
      have htlen : (c.take sL).length = sL := by rw [List.length_take, hclen]; omega
      have hdlen : (c.drop sL).length = kLen := by rw [List.length_drop, hclen]; omega
      have hcapp : c.take sL ++ c.drop sL = c := List.take_append_drop sL c
      conv_lhs => rw [← hcapp]
      exact hinner (c.take sL) (c.drop sL) htlen hdlen
    change ((wordsOfLen (sL + kLen)).filter P_need).length = _
    rw [heq1, wordsOfLen_add_filter_eq_sum sL kLen Q_pair]
  rw [hpair_eq]
  have hlist_eq :
      (((wordsOfLen sL).map (fun ω => ((wordsOfLen kLen).filter (Q_pair ω)).length)).sum : ℚ) =
      ∑ ωIdx : Fin (2 ^ sL),
        (((wordsOfLen kLen).filter (Q_pair (wordOfIdx sL ωIdx))).length : ℚ) := by
    have hnat :
        ((wordsOfLen sL).map (fun ω => ((wordsOfLen kLen).filter (Q_pair ω)).length)).sum =
        ∑ ωIdx : Fin (2 ^ sL), ((wordsOfLen kLen).filter (Q_pair (wordOfIdx sL ωIdx))).length := by
      have hfr : wordsOfLen sL = (List.finRange (2 ^ sL)).map (wordOfIdx sL) := by
        apply List.ext_getElem
        · simp [wordsOfLen_length]
        · intro i h1 h2; simp [wordOfIdx]
      conv_lhs => rw [hfr, List.map_map]
      simp only [Fin.sum_univ_def, Function.comp_def]
    exact_mod_cast hnat
  rw [hlist_eq, Finset.mul_sum, Finset.sum_div]
  have h2s : (0 : ℚ) < (2 : ℚ) ^ sL := by positivity
  have h2k : (0 : ℚ) < (2 : ℚ) ^ kLen := by positivity
  refine Finset.sum_congr rfl fun ωIdx _ => ?_
  have hpow : (2 : ℚ) ^ need = (2 : ℚ) ^ sL * (2 : ℚ) ^ kLen := by
    dsimp only [need]; rw [pow_add]
  rw [hpow]
  field_simp [ne_of_gt h2s, ne_of_gt h2k]
  rfl

open Classical in
private theorem coAM_complete (V : InteractiveSystem) (S : TranscriptSimulator V)
    {s : ℚ} (x : Word) (rTot bound : Nat)
    (hsnd_gap : 1024 * s ≤ 1)
    (hsnd : maxProverAcc V x ≤ s)
    (hneed_le : S.sLen x + (S.sLen x + 10) * (S.sLen x + V.rLen x + 7) ≤ rTot)
    (hbd : S.sLen x + V.rLen x + 6 ≤ bound) :
    (3 : ℚ) / 4 ≤
      (((wordsOfLen rTot).filter fun coins =>
        decide (∃ w : Word, w.length ≤ bound ∧ coAMVerify V S x coins w = true)).length : ℚ) /
        ((2 : ℚ) ^ rTot) := by
  set sL := S.sLen x
  set rL := V.rLen x
  set kLen := (sL + 10) * (sL + rL + 7)
  let P_need : Word → Bool := fun c =>
    decide (∃ w : Word, w.length ≤ bound ∧ coAMVerify V S x c w = true)
  let Q_pair : Word → Word → Bool := fun ω key =>
    decide (V.accept x (S.simCoin x ω) (S.simMsg x ω) = false ∨
      1 ≤ gf2ZeroCount (sL + rL + 6) (sL + 10) (coAMPre V S x ω) key)
  change (3 : ℚ) / 4 ≤ (((wordsOfLen rTot).filter P_need).length : ℚ) / ((2 : ℚ) ^ rTot)
  rw [coAM_prob_eq_avg V S x rTot P_need hneed_le
    (fun coins => by simp only [P_need, coAMVerify_take_eq])
    (fun ω key hω hkey => Bool.eq_iff_iff.mpr (by
      simp only [P_need, decide_eq_true_eq]
      exact coAM_inner_iff_bd V S hbd hω hkey))]
  let Goodω : Fin (2 ^ sL) → Bool := fun ωIdx =>
    !(simAccEvent S x ωIdx) ||
      decide ((128 : ℚ) / ((2 : ℚ) ^ rL) ≤ (simCoinDist S x).prob (S.evalIdx x ωIdx).1)
  have hterm_ge : ∀ ωIdx : Fin (2 ^ sL),
      (if Goodω ωIdx = true then (7 : ℚ) / 8 else 0) ≤
        (((wordsOfLen kLen).filter (Q_pair (wordOfIdx sL ωIdx))).length : ℚ) /
          ((2 : ℚ) ^ kLen) := by
    intro ωIdx
    by_cases hg : Goodω ωIdx = true
    · simp only [hg, ↓reduceIte]
      simp only [Goodω, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg
      rcases hg with hrej | hheavy
      · have hrejW : V.accept x (S.simCoin x (wordOfIdx sL ωIdx))
            (S.simMsg x (wordOfIdx sL ωIdx)) = false := by
          have hc_len := S.simCoin_len x (wordOfIdx sL ωIdx) (wordOfIdx_length _ _)
          have hm_len := S.simMsg_len x (wordOfIdx sL ωIdx) (wordOfIdx_length _ _)
          dsimp only [sL, rL] at hc_len hm_len ⊢
          simpa only [simAccEvent, transcriptAcceptEvent, TranscriptSimulator.evalIdx,
            wordOfIdx_idxOfWord (V.rLen x) _ hc_len, wordOfIdx_idxOfWord (V.mLen x) _ hm_len] using
            hrej
        have hall : (wordsOfLen kLen).filter (Q_pair (wordOfIdx sL ωIdx)) = wordsOfLen kLen :=
          List.filter_eq_self.mpr fun k _ => by simp [Q_pair, hrejW]
        rw [hall, wordsOfLen_length]
        have h2k : (0 : ℚ) < (2 : ℚ) ^ kLen := by positivity
        rw [Nat.cast_pow, Nat.cast_ofNat, div_self (ne_of_gt h2k)]
        norm_num
      · have hpre_ge : 8 * (2 : ℚ) ^ (sL + 10) ≤
            ((coAMPre V S x (wordOfIdx sL ωIdx)).length : ℚ) := by
          rw [coAMPre_card V S x ωIdx]
          have hpow : (2 : ℚ) ^ (sL + rL + 6) = (2 : ℚ) ^ rL * (2 : ℚ) ^ (sL + 6) := by
            rw [← pow_add, show sL + rL + 6 = rL + (sL + 6) by omega]
          have hpow2 : (2 : ℚ) ^ (sL + 10) = 16 * (2 : ℚ) ^ (sL + 6) := by
            rw [show sL + 10 = (sL + 6) + 4 by omega, pow_add]; ring
          have h2r : (0 : ℚ) < (2 : ℚ) ^ rL := by positivity
          have h2s6 : (0 : ℚ) < (2 : ℚ) ^ (sL + 6) := by positivity
          have hmul : (128 : ℚ) ≤ (2 : ℚ) ^ rL * (simCoinDist S x).prob (S.evalIdx x ωIdx).1 := by
            have h' := (div_le_iff₀ h2r).mp hheavy
            linarith
          rw [hpow, hpow2]
          nlinarith
        have hpre_pos : 1 ≤ (coAMPre V S x (wordOfIdx sL ωIdx)).length := by
          have h2pos : (1 : ℚ) ≤ (2 : ℚ) ^ (sL + 10) := by
            exact_mod_cast Nat.one_le_pow (sL + 10) 2 (by decide)
          have hge1 : (1 : ℚ) ≤ ((coAMPre V S x (wordOfIdx sL ωIdx)).length : ℚ) := by linarith
          exact_mod_cast hge1
        have hgs := gf2ListHitProb_ge (sL + rL + 6) (sL + 10) (coAMPre V S x (wordOfIdx sL ωIdx))
          (coAMPre_nodup V S x _) (coAMPre_len V S x _) hpre_pos
        have hdiv_le : ((2 : ℚ) ^ (sL + 10)) / ((coAMPre V S x (wordOfIdx sL ωIdx)).length : ℚ) ≤
            (1 : ℚ) / 8 := by
          have hpos : (0 : ℚ) < ((coAMPre V S x (wordOfIdx sL ωIdx)).length : ℚ) := by
            exact_mod_cast hpre_pos
          rw [div_le_div_iff₀ hpos (by norm_num)]
          linarith
        have hmono :
            gf2ListHitProb (sL + rL + 6) (sL + 10) (coAMPre V S x (wordOfIdx sL ωIdx)) ≤
              (((wordsOfLen kLen).filter (Q_pair (wordOfIdx sL ωIdx))).length : ℚ) /
                ((2 : ℚ) ^ kLen) := by
          unfold gf2ListHitProb
          have h2k : (0 : ℚ) < (2 : ℚ) ^ kLen := by positivity
          have hk_eq : (sL + 10) * (sL + rL + 6 + 1) = kLen := by dsimp only [kLen]
          rw [hk_eq, div_le_div_iff_of_pos_right h2k]
          have hfl : ∀ l : List Word,
              (l.filter fun k => decide (1 ≤ gf2ZeroCount (sL + rL + 6) (sL + 10)
                (coAMPre V S x (wordOfIdx sL ωIdx)) k)).length ≤
              (l.filter (Q_pair (wordOfIdx sL ωIdx))).length := by
            intro l
            induction l with
            | nil => simp
            | cons k ks ih =>
                simp only [List.filter_cons]
                by_cases h1 : 1 ≤ gf2ZeroCount (sL + rL + 6) (sL + 10)
                    (coAMPre V S x (wordOfIdx sL ωIdx)) k
                · have h2 : Q_pair (wordOfIdx sL ωIdx) k = true := by simp [Q_pair, h1]
                  simp only [decide_eq_true h1, h2, ↓reduceIte, List.length_cons]
                  omega
                · cases h2 : Q_pair (wordOfIdx sL ωIdx) k
                  · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
                    exact ih
                  · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                    omega
          exact_mod_cast hfl (wordsOfLen kLen)
        linarith
    · have hgf : Goodω ωIdx = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  have havg :
      ((7 : ℚ) / 8) * probEvent (uniformDist (Fin (2 ^ sL))) Goodω ≤
      ((1 : ℚ) / ((2 : ℚ) ^ sL)) *
        ∑ ωIdx : Fin (2 ^ sL),
          (((wordsOfLen kLen).filter (Q_pair (wordOfIdx sL ωIdx))).length : ℚ) /
            ((2 : ℚ) ^ kLen) := by
    have hsum_le := Finset.sum_le_sum fun ωIdx (_ : ωIdx ∈ Finset.univ) => hterm_ge ωIdx
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (show (0 : ℚ) ≤ (1 : ℚ) / ((2 : ℚ) ^ sL) by positivity)
    have hlhs :
        ((1 : ℚ) / ((2 : ℚ) ^ sL)) *
          ∑ ωIdx : Fin (2 ^ sL), (if Goodω ωIdx = true then (7 : ℚ) / 8 else 0) =
        ((7 : ℚ) / 8) * probEvent (uniformDist (Fin (2 ^ sL))) Goodω := by
      unfold probEvent uniformDist
      rw [← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      ring
    linarith
  have hforce := no_reject_or_heavyCoin_ge S x (M := 128) (by norm_num) hsnd
  have h78 : (7 : ℚ) / 8 ≤ probEvent (uniformDist (Fin (2 ^ sL))) Goodω := by linarith
  linarith

open Classical in
private theorem coAM_sound (V : InteractiveSystem) (P : HonestProver V) (S : TranscriptSimulator V)
    {c δ : ℚ} (x : Word) (rTot : Nat)
    (hzk_gap : (1 - c) + 3 * δ ≤ (1 : ℚ) / 8)
    (hcomp : c ≤ realAcceptProb V P x)
    (hzk : statDist (realTranscript V P x) (simTranscript S x) ≤ δ)
    (hneed_le : S.sLen x + (S.sLen x + 10) * (S.sLen x + V.rLen x + 7) ≤ rTot) :
    (((wordsOfLen rTot).filter fun coins =>
      decide (∃ w : Word, coAMVerify V S x coins w = true)).length : ℚ) /
      ((2 : ℚ) ^ rTot) ≤ (1 : ℚ) / 4 := by
  set sL := S.sLen x
  set rL := V.rLen x
  set kLen := (sL + 10) * (sL + rL + 7)
  let P_need : Word → Bool := fun c => decide (∃ w : Word, coAMVerify V S x c w = true)
  let Q_pair : Word → Word → Bool := fun ω key =>
    decide (V.accept x (S.simCoin x ω) (S.simMsg x ω) = false ∨
      1 ≤ gf2ZeroCount (sL + rL + 6) (sL + 10) (coAMPre V S x ω) key)
  change (((wordsOfLen rTot).filter P_need).length : ℚ) / ((2 : ℚ) ^ rTot) ≤ (1 : ℚ) / 4
  rw [coAM_prob_eq_avg V S x rTot P_need hneed_le
    (fun coins => by simp only [P_need, coAMVerify_take_eq])
    (fun ω key hω hkey => Bool.eq_iff_iff.mpr (by
      simp only [P_need, decide_eq_true_eq]
      exact coAM_inner_iff_unb V S hω hkey))]
  let BadRej : Fin (2 ^ sL) → Bool := fun ωIdx => !(simAccEvent S x ωIdx)
  let BadHeavy : Fin (2 ^ sL) → Bool := fun ωIdx =>
    decide ((2 : ℚ) / ((2 : ℚ) ^ rL) < (simCoinDist S x).prob (S.evalIdx x ωIdx).1)
  have hterm_le : ∀ ωIdx : Fin (2 ^ sL),
      (((wordsOfLen kLen).filter (Q_pair (wordOfIdx sL ωIdx))).length : ℚ) / ((2 : ℚ) ^ kLen) ≤
        (if BadRej ωIdx = true then 1 else 0) +
        (if BadHeavy ωIdx = true then 1 else 0) + (1 : ℚ) / 8 := by
    intro ωIdx
    have hle1 :
        (((wordsOfLen kLen).filter (Q_pair (wordOfIdx sL ωIdx))).length : ℚ) /
          ((2 : ℚ) ^ kLen) ≤ 1 := by
      have h2k : (0 : ℚ) < (2 : ℚ) ^ kLen := by positivity
      rw [div_le_one h2k]
      have hcard : ((wordsOfLen kLen).filter (Q_pair (wordOfIdx sL ωIdx))).length ≤ 2 ^ kLen := by
        rw [← wordsOfLen_length kLen]; exact List.length_filter_le _ _
      exact_mod_cast hcard
    by_cases hrj : BadRej ωIdx = true
    · simp only [hrj, ↓reduceIte]
      have h0 : (0 : ℚ) ≤ if BadHeavy ωIdx = true then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · by_cases hhv : BadHeavy ωIdx = true
      · have hrjf : BadRej ωIdx = false := Bool.eq_false_iff.mpr hrj
        simp only [hrjf, hhv, Bool.false_eq_true, ↓reduceIte]
        linarith
      · have hrjf : BadRej ωIdx = false := Bool.eq_false_iff.mpr hrj
        have hhvf : BadHeavy ωIdx = false := Bool.eq_false_iff.mpr hhv
        simp only [hrjf, hhvf, Bool.false_eq_true, ↓reduceIte, zero_add]
        have haccT : V.accept x (S.simCoin x (wordOfIdx sL ωIdx))
            (S.simMsg x (wordOfIdx sL ωIdx)) = true := by
          have h1 : simAccEvent S x ωIdx = true := by
            cases h : simAccEvent S x ωIdx
            · exfalso; exact hrj (by simp [BadRej, h])
            · rfl
          have hc_len := S.simCoin_len x (wordOfIdx sL ωIdx) (wordOfIdx_length _ _)
          have hm_len := S.simMsg_len x (wordOfIdx sL ωIdx) (wordOfIdx_length _ _)
          dsimp only [sL, rL] at hc_len hm_len ⊢
          simpa only [simAccEvent, transcriptAcceptEvent, TranscriptSimulator.evalIdx,
            wordOfIdx_idxOfWord (V.rLen x) _ hc_len, wordOfIdx_idxOfWord (V.mLen x) _ hm_len] using
            h1
        have hlight : (simCoinDist S x).prob (S.evalIdx x ωIdx).1 ≤ (2 : ℚ) / ((2 : ℚ) ^ rL) := by
          simp only [BadHeavy, decide_eq_true_eq, not_lt] at hhv
          exact hhv
        have hq_eq : Q_pair (wordOfIdx sL ωIdx) =
            fun k => decide (1 ≤ gf2ZeroCount (sL + rL + 6) (sL + 10)
              (coAMPre V S x (wordOfIdx sL ωIdx)) k) := by
          funext k; simp [Q_pair, haccT]
        rw [hq_eq]
        have hk_eq : kLen = (sL + 10) * (sL + rL + 6 + 1) := by dsimp only [kLen]
        have hgs :
            (((wordsOfLen kLen).filter fun k =>
                decide (1 ≤ gf2ZeroCount (sL + rL + 6) (sL + 10)
                  (coAMPre V S x (wordOfIdx sL ωIdx)) k)).length : ℚ) /
              ((2 : ℚ) ^ kLen) ≤
            ((coAMPre V S x (wordOfIdx sL ωIdx)).length : ℚ) / ((2 : ℚ) ^ (sL + 10)) := by
          rw [hk_eq]
          exact gf2ListHitProb_le (sL + rL + 6) (sL + 10) (coAMPre V S x (wordOfIdx sL ωIdx))
        have hpre_le : 8 * ((coAMPre V S x (wordOfIdx sL ωIdx)).length : ℚ) ≤
            (2 : ℚ) ^ (sL + 10) := by
          rw [coAMPre_card V S x ωIdx]
          have hpow : (2 : ℚ) ^ (sL + rL + 6) = (2 : ℚ) ^ rL * (2 : ℚ) ^ (sL + 6) := by
            rw [← pow_add, show sL + rL + 6 = rL + (sL + 6) by omega]
          have hpow2 : (2 : ℚ) ^ (sL + 10) = 16 * (2 : ℚ) ^ (sL + 6) := by
            rw [show sL + 10 = (sL + 6) + 4 by omega, pow_add]; ring
          have h2r : (0 : ℚ) < (2 : ℚ) ^ rL := by positivity
          have h2s6 : (0 : ℚ) < (2 : ℚ) ^ (sL + 6) := by positivity
          have hmul : (2 : ℚ) ^ rL * (simCoinDist S x).prob (S.evalIdx x ωIdx).1 ≤ 2 := by
            have h' := (le_div_iff₀ h2r).mp hlight
            linarith
          rw [hpow, hpow2]
          nlinarith
        have h2t : (0 : ℚ) < (2 : ℚ) ^ (sL + 10) := by positivity
        have hdiv_le : ((coAMPre V S x (wordOfIdx sL ωIdx)).length : ℚ) / ((2 : ℚ) ^ (sL + 10)) ≤
            (1 : ℚ) / 8 := by
          rw [div_le_div_iff₀ h2t (by norm_num)]
          linarith
        exact le_trans hgs hdiv_le
  have hsum_ub := Finset.sum_le_sum fun ωIdx (_ : ωIdx ∈ Finset.univ) => hterm_le ωIdx
  have hmul := mul_le_mul_of_nonneg_left hsum_ub
    (show (0 : ℚ) ≤ (1 : ℚ) / ((2 : ℚ) ^ sL) by positivity)
  have hrhs_eval :
      ((1 : ℚ) / ((2 : ℚ) ^ sL)) *
        ∑ ωIdx : Fin (2 ^ sL),
          ((if BadRej ωIdx = true then (1 : ℚ) else 0) +
           (if BadHeavy ωIdx = true then (1 : ℚ) else 0) + (1 : ℚ) / 8) =
      probEvent (uniformDist (Fin (2 ^ sL))) BadRej +
      probEvent (uniformDist (Fin (2 ^ sL))) BadHeavy + (1 : ℚ) / 8 := by
    simp_rw [Finset.sum_add_distrib]
    rw [mul_add, mul_add]
    have h1 :
        ((1 : ℚ) / ((2 : ℚ) ^ sL)) *
          ∑ ωIdx : Fin (2 ^ sL), (if BadRej ωIdx = true then (1 : ℚ) else 0) =
          probEvent (uniformDist (Fin (2 ^ sL))) BadRej := by
      unfold probEvent uniformDist
      rw [← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      ring
    have h2 :
        ((1 : ℚ) / ((2 : ℚ) ^ sL)) *
          ∑ ωIdx : Fin (2 ^ sL), (if BadHeavy ωIdx = true then (1 : ℚ) else 0) =
          probEvent (uniformDist (Fin (2 ^ sL))) BadHeavy := by
      unfold probEvent uniformDist
      rw [← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      ring
    have h3 :
        ((1 : ℚ) / ((2 : ℚ) ^ sL)) * ∑ _ωIdx : Fin (2 ^ sL), ((1 : ℚ) / 8) = (1 : ℚ) / 8 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      have h2s : (2 : ℚ) ^ sL ≠ 0 := by positivity
      field_simp [h2s]
    rw [h1, h2, h3]
  have hrej_le : probEvent (uniformDist (Fin (2 ^ sL))) BadRej ≤ (1 - c) + δ := by
    have hacc_ge := simAccProb_ge_of_szk hcomp hzk
    have hcompl := probEvent_add_compl (uniformDist (Fin (2 ^ sL))) (simAccEvent S x)
    have hsim_eq : simAccProb S x = probEvent (uniformDist (Fin (2 ^ sL))) (simAccEvent S x) := by
      unfold simAccProb simTranscript
      rw [probEvent_pushforward]
      rfl
    linarith
  have hheavy_le : probEvent (uniformDist (Fin (2 ^ sL))) BadHeavy ≤ 2 * δ := by
    have hpush :
        probEvent (simCoinDist S x)
            (fun r => decide ((2 : ℚ) / ((2 : ℚ) ^ rL) < (simCoinDist S x).prob r)) =
          probEvent (uniformDist (Fin (2 ^ sL))) BadHeavy := by
      unfold simCoinDist simTranscript
      rw [probEvent_pushforward, probEvent_pushforward]
      rfl
    rw [← hpush]
    exact yes_heavyCoinMass_two_le S x
      (le_trans (simCoinDist_statDist_uniform_le P S x) hzk)
  linarith

open Classical in
/-- **Parameterized Flagship Theorem 2 (`ah91_szkParams_subset_co_am` — Aiello–Håstad 1991):**
Every language in `InSZKParams c s δ` with `1024 * s ≤ 1` and `(1 - c) + 3 * δ ≤ 1 / 8` belongs
to `InCoAM`, witnessed by a certified `CorePolyTimeFn` `2`-round `AMProtocol` for `langCompl L`
combining simulator rejection checking with Goldwasser–Sipser heavy-coin preimage lower-bound
hashing. -/
theorem ah91_szkParams_subset_co_am {c s δ : ℚ} {L : Lang}
    (hsnd_gap : 1024 * s ≤ 1) (hzk_gap : (1 - c) + 3 * δ ≤ (1 : ℚ) / 8)
    (hSZK : InSZKParams c s δ L) : InCoAM L := by
  rcases hSZK with ⟨V, P, S, hcomp, hsnd, hzk⟩
  let degM : Nat := max S.ks V.kr
  let cr' : Nat := S.cs + (S.cs + 10) * (S.cs + V.cr + 7)
  let kr' : Nat := 2 * degM
  let cw' : Nat := S.cs + V.cr + 6
  let kw' : Nat := degM
  have hsL_bd : ∀ x : Word, S.sLen x ≤ S.cs * (x.length + 1) ^ degM := fun x =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  have hrL_bd : ∀ x : Word, V.rLen x ≤ V.cr * (x.length + 1) ^ degM := fun x =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
  have hneed_le : ∀ x : Word,
      S.sLen x + (S.sLen x + 10) * (S.sLen x + V.rLen x + 7) ≤ cr' * (x.length + 1) ^ kr' := by
    intro x
    have h1 : 1 ≤ (x.length + 1) ^ degM := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1_2 : (x.length + 1) ^ degM ≤ (x.length + 1) ^ kr' :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [kr']; omega)
    have hs1 : S.sLen x ≤ S.cs * (x.length + 1) ^ kr' :=
      le_trans (hsL_bd x) (Nat.mul_le_mul_left _ h1_2)
    have ha : S.sLen x + 10 ≤ (S.cs + 10) * (x.length + 1) ^ degM := by
      have := hsL_bd x; nlinarith
    have hb : S.sLen x + V.rLen x + 7 ≤ (S.cs + V.cr + 7) * (x.length + 1) ^ degM := by
      have := hsL_bd x; have := hrL_bd x; nlinarith
    have hprod :
        (S.sLen x + 10) * (S.sLen x + V.rLen x + 7) ≤
          (S.cs + 10) * (S.cs + V.cr + 7) * (x.length + 1) ^ kr' := by
      calc (S.sLen x + 10) * (S.sLen x + V.rLen x + 7)
          ≤ ((S.cs + 10) * (x.length + 1) ^ degM) * ((S.cs + V.cr + 7) * (x.length + 1) ^ degM) :=
            Nat.mul_le_mul ha hb
        _ = (S.cs + 10) * (S.cs + V.cr + 7) * ((x.length + 1) ^ degM * (x.length + 1) ^ degM) := by
            ring
        _ = (S.cs + 10) * (S.cs + V.cr + 7) * (x.length + 1) ^ kr' := by
            rw [← pow_add, show degM + degM = kr' by dsimp only [kr']; ring]
    calc S.sLen x + (S.sLen x + 10) * (S.sLen x + V.rLen x + 7)
        ≤ S.cs * (x.length + 1) ^ kr' +
            (S.cs + 10) * (S.cs + V.cr + 7) * (x.length + 1) ^ kr' :=
          Nat.add_le_add hs1 hprod
      _ = cr' * (x.length + 1) ^ kr' := by dsimp only [cr']; ring
  have hd_le : ∀ x : Word, S.sLen x + V.rLen x + 6 ≤ cw' * (x.length + 1) ^ kw' := by
    intro x
    have h1 : 1 ≤ (x.length + 1) ^ degM := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have := hsL_bd x; have := hrL_bd x
    dsimp only [cw', kw']
    nlinarith
  exact ⟨⟨cr', kr', cw', kw', coAMVerify V S, coAMVerify_core V S,
    fun x hLx => coAM_complete V S x _ _ hsnd_gap (hsnd x (by simpa [langCompl] using hLx))
      (hneed_le x) (hd_le x),
    fun x hLx => coAM_sound V P S x _ hzk_gap (hcomp x (by simpa [langCompl] using hLx))
      (hzk x (by simpa [langCompl] using hLx)) (hneed_le x)⟩⟩

/-- **Flagship Theorem 2 (`ah91_szk_subset_co_am` — Aiello–Håstad 1991):**
Every Statistical Zero-Knowledge language lies in `co-AM` (`InSZK L → InCoAM L`). -/
theorem ah91_szk_subset_co_am {L : Lang} (hSZK : InSZK L) : InCoAM L :=
  ah91_szkParams_subset_co_am (by norm_num) (by norm_num) hSZK

/-! ## Section 5: Unified Main Theorem & Structural Barrier Corollary (`BHZ` PH Collapse) -/

/-- **Unified Main Theorem (Aiello–Håstad 1991, `ah91_szk_subset_am_inter_co_am`):**
Every Statistical Zero-Knowledge language can be recognized in `2` rounds together with its
complement: `∀ L, InSZK L → InAM L ∧ InCoAM L`. -/
theorem ah91_szk_subset_am_inter_co_am (L : Lang) (hSZK : InSZK L) :
    InAM L ∧ InCoAM L :=
  ⟨ah91_szk_subset_am hSZK, ah91_szk_subset_co_am hSZK⟩

open Classical in
/-- Direct bridge embedding our certified `CorePolyTimeFn` `InAM L` into the clocked
`BinaryMachine` class `MerlinArthurProofSystems.InBM_AM L`. -/
theorem ah91_inAM_implies_inBM_AM {L : Lang} (hAM : InAM L) : InBM_AM L := by
  rcases hAM with ⟨A⟩
  let R : Word → Bool := fun z => A.verify (fstWord (fstWord z)) (sndWord (fstWord z)) (sndWord z)
  obtain ⟨prog, c, k, hprog⟩ :=
    (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr A.core_verify)
  have heval : ∀ x r w : Word,
      BinaryMachine.evaluate prog (pairWord (pairWord x r) w)
        (c * ((pairWord (pairWord x r) w).length + 1) ^ k) = some (A.verify x r w) := by
    intro x r w
    simpa only [R, fstWord_pairWord, sndWord_pairWord] using hprog (pairWord (pairWord x r) w)
  let B : AMProofSystem L :=
    { prog := prog
      c := c
      k := k
      cr := A.cr
      kr := A.kr
      total := fun z => ⟨R z, hprog z⟩
      complete := fun x hLx => by
        have hc := A.complete x hLx
        set rLen := A.cr * (x.length + 1) ^ A.kr
        set wLen := A.cw * (x.length + 1) ^ A.kw
        have h2r : (0 : ℚ) < (2 : ℚ) ^ rLen := by positivity
        have hq : (3 : ℚ) * (2 : ℚ) ^ rLen ≤
            4 * (((wordsOfLen rLen).filter fun r =>
              decide (∃ w : Word, w.length ≤ wLen ∧ A.verify x r w = true)).length : ℚ) := by
          rw [div_le_div_iff₀ (by norm_num) h2r] at hc
          linarith
        have hnat : 3 * 2 ^ rLen ≤
            4 * ((wordsOfLen rLen).filter fun r =>
              decide (∃ w : Word, w.length ≤ wLen ∧ A.verify x r w = true)).length := by
          exact_mod_cast hq
        have hmono :
            ((wordsOfLen rLen).filter fun r =>
              decide (∃ w : Word, w.length ≤ wLen ∧ A.verify x r w = true)).length ≤
            ((wordsOfLen rLen).filter fun r =>
              decide (∃ π : Word,
                BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
                  (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)).length := by
          have hfl : ∀ l : List Word,
              (l.filter fun r => decide (∃ w : Word, w.length ≤ wLen ∧ A.verify x r w = true)).length ≤
              (l.filter fun r => decide (∃ π : Word,
                BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
                  (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)).length := by
            intro l
            induction l with
            | nil => simp
            | cons r rs ih =>
                simp only [List.filter_cons]
                by_cases h1 : ∃ w : Word, w.length ≤ wLen ∧ A.verify x r w = true
                · obtain ⟨w, hw1, hw⟩ := h1
                  have h1' : ∃ w : Word, w.length ≤ wLen ∧ A.verify x r w = true := ⟨w, hw1, hw⟩
                  have h2 : ∃ π : Word, BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
                      (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true :=
                    ⟨w, by rw [heval x r w, hw]⟩
                  simp only [decide_eq_true h1', decide_eq_true h2, ↓reduceIte,
                    List.length_cons]
                  omega
                · by_cases h2 : ∃ π : Word, BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
                      (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true
                  · simp only [decide_eq_false h1, decide_eq_true h2, Bool.false_eq_true, ↓reduceIte,
                      List.length_cons]
                    omega
                  · simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
                    exact ih
          exact hfl (wordsOfLen rLen)
        change 2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
          decide (∃ π : Word, BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
            (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)).length
        omega
      sound := fun x hLx => by
        have hs := A.sound x hLx
        set rLen := A.cr * (x.length + 1) ^ A.kr
        have h2r : (0 : ℚ) < (2 : ℚ) ^ rLen := by positivity
        have hq : 4 * (((wordsOfLen rLen).filter fun r =>
              decide (∃ w : Word, A.verify x r w = true)).length : ℚ) ≤ (2 : ℚ) ^ rLen := by
          rw [div_le_div_iff₀ h2r (by norm_num)] at hs
          linarith
        have hnat : 4 * ((wordsOfLen rLen).filter fun r =>
              decide (∃ w : Word, A.verify x r w = true)).length ≤ 2 ^ rLen := by
          exact_mod_cast hq
        have heq_f :
            ((wordsOfLen rLen).filter fun r =>
              decide (∃ π : Word,
                BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
                  (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)) =
            ((wordsOfLen rLen).filter fun r =>
              decide (∃ w : Word, A.verify x r w = true)) :=
          List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by
            simp only [decide_eq_true_eq]
            exact exists_congr fun π => by rw [heval x r π]; simp)
        dsimp only
        rw [heq_f]
        omega }
  refine ⟨B, A.cw, A.kw, fun x hLx => ?_⟩
  have hc := A.complete x hLx
  set rLen := A.cr * (x.length + 1) ^ A.kr
  set wLen := A.cw * (x.length + 1) ^ A.kw
  have h2r : (0 : ℚ) < (2 : ℚ) ^ rLen := by positivity
  have hq : (3 : ℚ) * (2 : ℚ) ^ rLen ≤
      4 * (((wordsOfLen rLen).filter fun r =>
        decide (∃ w : Word, w.length ≤ wLen ∧ A.verify x r w = true)).length : ℚ) := by
    rw [div_le_div_iff₀ (by norm_num) h2r] at hc
    linarith
  have hnat : 3 * 2 ^ rLen ≤
      4 * ((wordsOfLen rLen).filter fun r =>
        decide (∃ w : Word, w.length ≤ wLen ∧ A.verify x r w = true)).length := by
    exact_mod_cast hq
  have heq_f :
      ((wordsOfLen (B.rLen x)).filter fun r =>
        decide (∃ π : Word, π.length ≤ A.cw * (x.length + 1) ^ A.kw ∧ B.accepts x r π = true)) =
      ((wordsOfLen rLen).filter fun r =>
        decide (∃ w : Word, w.length ≤ wLen ∧ A.verify x r w = true)) :=
    List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      refine exists_congr fun π => and_congr_right fun _ => ?_
      simp only [AMProofSystem.accepts, B, heval x r π]
      cases A.verify x r π <;> decide)
  rw [heq_f]
  change 2 * 2 ^ rLen ≤ _
  omega

/-- Direct bridge embedding `InCoAM L` into `MerlinArthurProofSystems.InBM_AM (langCompl L)`. -/
theorem ah91_inCoAM_implies_compl_inBM_AM {L : Lang} (hCoAM : InCoAM L) :
    InBM_AM (langCompl L) :=
  ah91_inAM_implies_inBM_AM hCoAM

/-- **Structural Barrier Corollary (`ah91_szk_np_complete_implies_ph_collapse`):**
If ANY language `L ∈ InSZK` is `CorePolyTimeFn`-many-one hard for `InNP`, then:
1. `co-NP ⊆ InAM` and `co-NP ⊆ InBM_AM`,
2. The entire Polynomial Hierarchy collapses to the second level (`PH = Σ₂ᵖ = Π₂ᵖ`),
3. Every `co-NP` language lies in `NP/poly`, and `SAT ∈ co-NP/poly`. -/
theorem ah91_szk_np_complete_implies_ph_collapse {L : Lang}
    (hSZK : InSZK L)
    (hHard : ∀ K : Lang, InNP K → ∃ f : Word → Word, CorePolyTimeFn f ∧ ∀ x, K x = L (f x)) :
    (∀ K : Lang, InCoNP K → InAM K ∧ InBM_AM K) ∧
    (∀ K : Lang, InBM_PH K → InBM_SigmaP 2 K) ∧
    (∀ (m : Nat) (K : Lang), InBM_PiP m K → InBM_SigmaP 2 K) ∧
    (∀ K : Lang, InBM_SigmaP 2 K ↔ InBM_PiP 2 K) ∧
    ((∀ K : Lang, InCoNP K → InNPPoly K) ∧ InCoNPPoly SATCertificate.satWord) := by
  have hCoAM_L : InAM (langCompl L) := ah91_szk_subset_co_am hSZK
  have hCoNP_AM : ∀ K : Lang, InCoNP K → InAM K := by
    intro K hK
    obtain ⟨f, hf, hred⟩ := hHard (langCompl K) hK
    have hred' : ∀ x : Word, K x = langCompl L (f x) := fun x => by
      have hx := congrArg Bool.not (hred x)
      simpa only [langCompl, Bool.not_not] using hx
    exact inAM_of_corePolyReduction hf hred' hCoAM_L
  have hCoNP_BM : ∀ K : Lang, InCoNP K → InBM_AM K :=
    fun K hK => ah91_inAM_implies_inBM_AM (hCoNP_AM K hK)
  obtain ⟨hPH, hPi, hEq, hPoly⟩ := coNP_in_AM_implies_ph_collapse_sigma2 hCoNP_BM
  exact ⟨fun K hK => ⟨hCoNP_AM K hK, hCoNP_BM K hK⟩, hPH, hPi, hEq, hPoly⟩

end PNP.AH91SimulatorEntropyAndSZKInAMCore
