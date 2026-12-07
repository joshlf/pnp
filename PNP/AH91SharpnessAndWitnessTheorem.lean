/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AH91StatDistAndSZKModelCore
import PNP.AH91SimulatorEntropyAndSZKInAMCore
import PNP.ConstructiveKarpLipton
import PNP.YapThirdLevelCollapseCore

/-!
# Aiello–Håstad (1991) Sharpness Contrasts and Executable `decide` Witnesses

This module establishes sharp boundary contrasts showing why each hypothesis in the
Aiello–Håstad (1991) theorem (`SZK ⊆ AM ∩ co-AM`) is essential, together with concrete
`decide`-verified finite witnesses of the core quantitative mechanisms:

## Section 1: `NP ⊆ AM`, `co-NP ⊆ co-AM`, and the `δ = 1` Collapse
- `satWord_mem_inAM` and `inNP_subset_inAM` / `inCoNP_subset_inCoAM`: every `InNP` language
  lies in `InAM` (`0` random coins, certified `CorePolyTimeFn` SAT verifier via
  `YapThirdLevelCollapseCore.core_evalFormulaWord` and `inBM_NP_cookLevin_reduction`), and every
  `InCoNP` language lies in `InCoAM`.
- `ah91_trivial_stat_dist_one_collapses`: at statistical-distance tolerance `δ = 1`, the
  simulator condition `statDist (realTranscript V P x) (simTranscript S x) ≤ 1` holds
  unconditionally for a trivial constant `CorePolyTimeFn` simulator, so `InSZKParams c s 1 L`
  collapses to plain interactive proofs without any zero-knowledge constraint — and in particular
  captures all of `InNP` (`inNP_subset_inSZKParams_delta_one`, including `SATCertificate.satWord`),
  in sharp contrast to `InSZK` (`δ = 1 / 32`), where `SATCertificate.satWord ∈ InSZK` collapses
  `PH = Σ₂ᵖ = Π₂ᵖ`.

## Section 2: Zero Completeness–Soundness Gap (`c ≤ s`) Fails Separation
- `ah91_zero_gap_fails_separation`: at `c = s = 1 / 2` and `δ = 0` (exact perfect simulation),
  **every** language `L : Lang` — including the non-`P/poly` Shannon diagonal language
  `ConstructiveKarpLipton.diagonalHardLang` — belongs to `InSZKParams (1 / 2) (1 / 2) 0 L`.

## Section 3: Round Compression Contrast (`2` Rounds vs. `1` Round)
- `ah91_round_compression_contrast`: every `L ∈ InSZK` compresses to `2`-round `InAM L ∧ InCoAM L`,
  whereas `1`-round nondeterministic proofs (`InNP`) capture `InCoAM` (`∀ L, InCoAM L → InNP L`)
  only if `NP = co-NP` (`∀ L, InNP L ↔ InCoNP L`).

## Section 4: Executable `decide` Witnesses and Exact `FinDist` Companions
Four pure `by decide` executable witnesses paired with their exact `FinDist` / `statDist` /
`hashHitProb` rational companion theorems:
1. `ah91_witness_fin4_statDist_decide` & `ah91_witness_fin4_statDist`: `Fin 4` statistical-distance
   symmetry, triangle inequality, and strict data-processing contraction (`3 / 8` to `1 / 8`).
2. `ah91_witness_gs_zmod5_hash_decide` & `ah91_witness_gs_zmod5_hash`: Goldwasser–Sipser `ZMod 5`
   affine pairwise-independent hash coverage gap (`|S| = 4` giving `17 / 25` and `|S| = 5` giving
   `21 / 25 ≥ 3 / 4`, versus `|S| = 1` giving `1 / 5 ≤ 1 / 4`).
3. `ah91_witness_coin_concentration_decide` & `ah91_witness_coin_concentration`: real-vs-cheating
   simulator coin concentration on `Fin 4` (`statDist = 0`, uniform mass `1 / 4` vs. `statDist = 3 / 4`,
   concentrated mass `1`, heavy-coin ratio `4`).
4. `ah91_witness_delta_one_vacuous_decide` & `ah91_witness_delta_one_vacuous`: disjoint point-mass
   distributions on `Fin 2` demonstrating that `statDist = 1 ≤ 1` is vacuous at `δ = 1`.
-/

set_option autoImplicit false

namespace PNP.AH91SharpnessAndWitnessTheorem

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn core_id core_const core_comp core_pair core_fst core_snd core_fst_of core_snd_of
    core_ite core_headBit)
open PNP.ImpagliazzoFiveWorldsCore (InNP)
open PNP.BogdanovTrevisanAMDerandCore (InCoNP core_polyUnary core_eqBit)
open PNP.PolyTimeTransducerBridge (inBM_NP_cookLevin_reduction pairWord_eq_pairProof)
open PNP.CanonicalPairsAndOptimalSystems (inBM_NP_of_polyCheck)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff InPPoly diagonalHardLang
    diagonalHardLang_not_inPPoly)
open PNP.SATCertificate (satWord decodeFormula encodeFormula decodeFormula_sound
  satWord_encodeFormula_iff)
open PNP.YapThirdLevelCollapseCore
  (evalFormulaWord core_evalFormulaWord evalFormulaWord_encodeFormula
    evalFormulaWord_of_satWord_false)
open PNP.SecondOrderPHHierarchy (InBM_SigmaP InBM_PiP InBM_PH)
open PNP.AH91StatDistAndSZKModelCore
open PNP.AH91SimulatorEntropyAndSZKInAMCore

-- Extensionality helper for `FinDist`.
private theorem finDist_eq {α : Type} [Fintype α] {P Q : FinDist α}
    (h : ∀ a : α, P.prob a = Q.prob a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

/-- Point-mass (Dirac) distribution placing probability `1` on a single element `a : α`. -/
def pointDist {α : Type} [Fintype α] [DecidableEq α] (a : α) : FinDist α where
  prob x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-! ## Section 1: `NP ⊆ AM`, `co-NP ⊆ co-AM`, and the `δ = 1` Collapse -/

-- Extract an exact-length satisfying assignment witness whenever `satWord φ = true`.
private theorem exists_satWord_witness {φ : Word} (h : satWord φ = true) {L : Nat}
    (hL : φ.length ≤ L) :
    ∃ w : Word, w.length = L ∧ evalFormulaWord φ w = [true] := by
  rcases hd : decodeFormula φ with _ | ⟨n, f⟩
  · simp [satWord, hd] at h
  · obtain rfl := decodeFormula_sound hd
    have hsat : PNP.FiniteSearch.Satisfiable f := (satWord_encodeFormula_iff f).mp h
    obtain ⟨α, hα⟩ := hsat
    have hn_le : n ≤ (encodeFormula f).length := by
      simp only [encodeFormula, List.length_append, PNP.SATCertificate.unary_length]
      omega
    let w : Word := List.ofFn α ++ List.replicate (L - n) false
    have hw_len : w.length = L := by
      simp only [w, List.length_append, List.length_ofFn, List.length_replicate]
      omega
    have hw_get : ∀ i : Fin n, w.getD i.val false = α i := by
      intro i
      have hi_lt : i.val < (List.ofFn α).length := by simp [i.isLt]
      have htot : i.val < w.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htot, Option.getD_some,
        w, List.getElem_append_left hi_lt, List.getElem_ofFn]
    refine ⟨w, hw_len, ?_⟩
    rw [evalFormulaWord_encodeFormula f w α hw_get, hα]

-- Certified `CorePolyTimeFn` decider for `[evalFormulaWord x w == [true]]`.
private theorem core_evalFormulaWord_eq_true :
    CorePolyTimeFn (fun z =>
      [decide (evalFormulaWord (fstWord (fstWord z)) (sndWord z) = [true])]) :=
  core_eqBit
    (core_evalFormulaWord (core_fst_of core_fst) core_snd)
    (core_const [true])

open Classical in
/-- `SATCertificate.satWord` lies in `InAM` with `0` random coins, witness length bound
`x.length + 1`, perfect completeness (`1 ≥ 3 / 4`), and perfect soundness (`0 ≤ 1 / 4`). -/
theorem satWord_mem_inAM : InAM satWord := by
  refine ⟨⟨0, 0, 1, 1,
    fun x _ w => decide (evalFormulaWord x w = [true]),
    core_evalFormulaWord_eq_true,
    fun x hsat => ?_,
    fun x hunsat => ?_⟩⟩
  · obtain ⟨w, hwlen, hweval⟩ := exists_satWord_witness hsat (Nat.le_succ x.length)
    have hex : ∃ w' : Word, w'.length ≤ 1 * (x.length + 1) ^ 1 ∧
        decide (evalFormulaWord x w' = [true]) = true :=
      ⟨w, by rw [hwlen]; simp, decide_eq_true hweval⟩
    have hr0 : 0 * (x.length + 1) ^ 0 = 0 := by simp
    rw [hr0]
    simp only [wordsOfLen, List.filter_cons, List.filter_nil, decide_eq_true hex, ↓reduceIte,
      List.length_singleton, Nat.cast_one, pow_zero, div_one]
    norm_num
  · have hno : ¬ ∃ w' : Word, decide (evalFormulaWord x w' = [true]) = true := by
      rintro ⟨w', hw'⟩
      rw [evalFormulaWord_of_satWord_false hunsat w'] at hw'
      cases hw'
    have hr0 : 0 * (x.length + 1) ^ 0 = 0 := by simp
    rw [hr0]
    simp only [wordsOfLen, List.filter_cons, List.filter_nil, decide_eq_false hno,
      Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.cast_zero, pow_zero, zero_div]
    norm_num

/-- Every `InNP` language lies in `InAM` (`NP ⊆ AM`), via Cook–Levin `CorePolyTimeFn` reduction
to `SATCertificate.satWord`. -/
theorem inNP_subset_inAM {L : Lang} (hNP : InNP L) : InAM L := by
  obtain ⟨f, hf, hred⟩ := inBM_NP_cookLevin_reduction hNP
  exact inAM_of_corePolyReduction hf hred satWord_mem_inAM

/-- Every `InCoNP` language lies in `InCoAM` (`co-NP ⊆ co-AM`). -/
theorem inCoNP_subset_inCoAM {L : Lang} (hCoNP : InCoNP L) : InCoAM L :=
  inNP_subset_inAM hCoNP

/-- Trivial constant-zero `CorePolyTimeFn` transcript simulator for any `InteractiveSystem V`. -/
def trivialZeroSimulator (V : InteractiveSystem) : TranscriptSimulator V where
  cs := 0
  ks := 0
  simCoin := fun x _ => List.replicate (V.rLen x) false
  simMsg := fun x _ => List.replicate (V.mLen x) false
  simCoin_len := fun x _ _ => List.length_replicate
  simMsg_len := fun x _ _ => List.length_replicate
  core_simCoin :=
    (core_replicateFalse (core_polyUnary V.cr V.kr core_fst)).of_eq fun z => by
      simp [InteractiveSystem.rLen, List.length_replicate]
  core_simMsg :=
    (core_replicateFalse (core_polyUnary V.cm V.km core_fst)).of_eq fun z => by
      simp [InteractiveSystem.mLen, List.length_replicate]

/-- **Sharpness Contrast 1 (`ah91_trivial_stat_dist_one_collapses`):**
At statistical-distance threshold `δ = 1`, `InSZKParams c s 1 L` collapses completely to plain
interactive proofs without any zero-knowledge guarantee: `trivialZeroSimulator V` satisfies
`statDist (realTranscript V P x) (simTranscript (trivialZeroSimulator V) x) ≤ 1` unconditionally
for every `(V, P, x)`. -/
theorem ah91_trivial_stat_dist_one_collapses (c s : ℚ) (L : Lang) :
    InSZKParams c s 1 L ↔
      ∃ (V : InteractiveSystem) (P : HonestProver V),
        (∀ x : Word, L x = true → c ≤ realAcceptProb V P x) ∧
        (∀ x : Word, L x = false → maxProverAcc V x ≤ s) := by
  constructor
  · rintro ⟨V, P, _, hcomp, hsnd, _⟩
    exact ⟨V, P, hcomp, hsnd⟩
  · rintro ⟨V, P, hcomp, hsnd⟩
    exact ⟨V, P, trivialZeroSimulator V, hcomp, hsnd,
      fun x _ => statDist_le_one (realTranscript V P x)
        (simTranscript (trivialZeroSimulator V) x)⟩

open Classical in
/-- At `δ = 1`, every language in `InNP` (including `SATCertificate.satWord`) belongs to
`InSZKParams 1 0 1` with perfect completeness `1` and soundness error `0`, showing that
relaxing the statistical-distance threshold to `δ = 1` destroys the `SZK ⊆ co-AM` / `PH`-collapse
barrier. -/
theorem inNP_subset_inSZKParams_delta_one {L : Lang} (hNP : InNP L) :
    InSZKParams 1 0 1 L := by
  obtain ⟨f, hf, hred⟩ := inBM_NP_cookLevin_reduction hNP
  rcases hf with ⟨wf⟩
  let V : InteractiveSystem :=
    { cr := 0
      kr := 0
      cm := wf.coeff + 1
      km := wf.deg
      accept := fun x _ w => decide (evalFormulaWord (f x) w = [true])
      core_accept :=
        core_eqBit
          (core_evalFormulaWord (core_comp ⟨wf⟩ (core_fst_of core_fst)) core_snd)
          (core_const [true]) }
  have hf_le : ∀ x : Word, (f x).length ≤ V.mLen x := fun x => by
    have h1 := wf.len_le x
    have hpow : 1 ≤ (x.length + 1) ^ wf.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [InteractiveSystem.mLen, V]
    nlinarith
  let P : HonestProver V :=
    { reply := fun x _ =>
        if h : satWord (f x) = true then
          let w := Classical.choose (exists_satWord_witness h (hf_le x))
          pointDist (idxOfWord (V.mLen x) w)
        else pointDist ⟨0, Nat.pow_pos (by decide)⟩ }
  refine (ah91_trivial_stat_dist_one_collapses 1 0 L).mpr ⟨V, P, fun x hLx => ?_, fun x hLx => ?_⟩
  · have hsat : satWord (f x) = true := by rw [← hred x]; exact hLx
    let w := Classical.choose (exists_satWord_witness hsat (hf_le x))
    have hw_spec := Classical.choose_spec (exists_satWord_witness hsat (hf_le x))
    let m0 : Fin (2 ^ V.mLen x) := idxOfWord (V.mLen x) w
    let r0 : Fin (2 ^ V.rLen x) := ⟨0, Nat.pow_pos (by decide)⟩
    have hr0 : V.rLen x = 0 := by simp [InteractiveSystem.rLen, V]
    have hacc : transcriptAcceptEvent V x (r0, m0) = true := by
      change decide (evalFormulaWord (f x) (wordOfIdx (V.mLen x) (idxOfWord (V.mLen x) w)) =
        [true]) = true
      rw [wordOfIdx_idxOfWord _ _ hw_spec.1, hw_spec.2]
      rfl
    have hmem : (r0, m0) ∈ Finset.univ.filter (fun rm => transcriptAcceptEvent V x rm = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc⟩
    have hprob : (realTranscript V P x).prob (r0, m0) = 1 := by
      change ((1 : ℚ) / (2 : ℚ) ^ V.rLen x) * (P.reply x r0).prob m0 = 1
      rw [hr0, pow_zero, div_one, one_mul]
      dsimp only [P]
      simp only [hsat, ↓reduceDIte]
      change (pointDist m0).prob m0 = 1
      simp [pointDist]
    unfold realAcceptProb probEvent
    have hge := Finset.single_le_sum
      (f := fun rm => (realTranscript V P x).prob rm)
      (fun rm _ => (realTranscript V P x).nonneg rm) hmem
    linarith
  · have hunsat : satWord (f x) = false := by rw [← hred x]; exact hLx
    unfold maxProverAcc
    have hempty :
        Finset.univ.filter (fun r : Fin (2 ^ V.rLen x) =>
          ∃ m : Fin (2 ^ V.mLen x), transcriptAcceptEvent V x (r, m) = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ ⟨m, hm⟩
      change decide (evalFormulaWord (f x) (wordOfIdx (V.mLen x) m) = [true]) = true at hm
      rw [evalFormulaWord_of_satWord_false hunsat] at hm
      cases hm
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

-- `SATCertificate.satWord` lies in `InNP` via `inBM_NP_of_polyCheck` and `core_evalFormulaWord`.
private theorem satWord_mem_inNP : InNP satWord := by
  let R : Word → Bool := fun z => decide (evalFormulaWord (fstWord z) (sndWord z) = [true])
  have hR : CorePolyTimeFn (fun z => [R z]) :=
    core_eqBit (core_evalFormulaWord core_fst core_snd) (core_const [true])
  refine inBM_NP_of_polyCheck R hR 1 1 (fun x pf hacc => ?_) (fun x hsat => ?_)
  · by_contra hne
    have hf : satWord x = false := Bool.eq_false_iff.mpr hne
    rw [← pairWord_eq_pairProof] at hacc
    simp only [R, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq] at hacc
    rw [evalFormulaWord_of_satWord_false hf pf] at hacc
    cases hacc
  · obtain ⟨w, hwlen, hweval⟩ := exists_satWord_witness hsat (Nat.le_succ x.length)
    refine ⟨w, by rw [hwlen]; simp, ?_⟩
    rw [← pairWord_eq_pairProof]
    simp only [R, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]
    exact hweval

/-- Sharpness contrast pairing `SATCertificate.satWord ∈ InSZKParams 1 0 1` unconditionally
against the `PH = Σ₂ᵖ = Π₂ᵖ` collapse forced by `SATCertificate.satWord ∈ InSZK` (`δ = 1 / 32`). -/
theorem satWord_delta_one_vs_szk_collapse :
    InSZKParams 1 0 1 satWord ∧
    (InSZK satWord →
      (∀ K : Lang, InBM_PH K → InBM_SigmaP 2 K) ∧
      (∀ K : Lang, InBM_SigmaP 2 K ↔ InBM_PiP 2 K)) := by
  refine ⟨inNP_subset_inSZKParams_delta_one satWord_mem_inNP, fun hSZK => ?_⟩
  have hcol := ah91_szk_np_complete_implies_ph_collapse hSZK
    (fun K hK => inBM_NP_cookLevin_reduction hK)
  exact ⟨hcol.2.1, hcol.2.2.2.1⟩

/-! ## Section 2: Zero Completeness–Soundness Gap (`c ≤ s`) Fails Separation -/

-- 1-coin fair-flip `InteractiveSystem` ignoring input `x`, accepting with exact probability `1 / 2`.
private def fairFlipSystem : InteractiveSystem where
  cr := 1
  kr := 0
  cm := 0
  km := 0
  accept := fun _ r _ => r.headD false
  core_accept :=
    (core_ite (core_comp core_headBit (core_snd_of core_fst))
      (core_const [true]) (core_const [false])).of_eq fun z => by
      cases sndWord (fstWord z) with
      | nil => rfl
      | cons b _ => cases b <;> rfl

private def fairFlipProver : HonestProver fairFlipSystem where
  reply := fun _ _ => pointDist ⟨0, Nat.pow_pos (by decide)⟩

private def fairFlipSimulator : TranscriptSimulator fairFlipSystem where
  cs := 1
  ks := 0
  simCoin := fun _ ω => ω
  simMsg := fun _ _ => []
  simCoin_len := fun _ _ hω => hω
  simMsg_len := fun _ _ _ => rfl
  core_simCoin := core_snd
  core_simMsg := core_const []

private theorem wordOfIdx_one_eq : ∀ v : Fin 2, wordOfIdx 1 v = [decide (v.val = 1)] := by
  decide

private theorem fairFlip_accept_iff (x : Word)
    (r : Fin (2 ^ fairFlipSystem.rLen x)) (m : Fin (2 ^ fairFlipSystem.mLen x)) :
    transcriptAcceptEvent fairFlipSystem x (r, m) = true ↔ r.val = 1 := by
  have hr1 : fairFlipSystem.rLen x = 1 := by simp [InteractiveSystem.rLen, fairFlipSystem]
  have hv' : r.val < 2 := by simpa [hr1] using r.isLt
  have hw : wordOfIdx (fairFlipSystem.rLen x) r = [decide (r.val = 1)] := by
    have h1 := wordOfIdx_one_eq ⟨r.val, hv'⟩
    have heq : wordOfIdx (fairFlipSystem.rLen x) r = wordOfIdx 1 ⟨r.val, hv'⟩ := by
      cases hr1; rfl
    rw [heq, h1]
  change (wordOfIdx (fairFlipSystem.rLen x) r).headD false = true ↔ r.val = 1
  rw [hw]
  simp

private theorem fairFlip_realAcceptProb (x : Word) :
    realAcceptProb fairFlipSystem fairFlipProver x = (1 : ℚ) / 2 := by
  have hr1 : fairFlipSystem.rLen x = 1 := by simp [InteractiveSystem.rLen, fairFlipSystem]
  have hm0 : fairFlipSystem.mLen x = 0 := by simp [InteractiveSystem.mLen, fairFlipSystem]
  let r1 : Fin (2 ^ fairFlipSystem.rLen x) := ⟨1, by rw [hr1]; decide⟩
  let m0 : Fin (2 ^ fairFlipSystem.mLen x) := ⟨0, Nat.pow_pos (by decide)⟩
  have hflt :
      Finset.univ.filter (fun rm => transcriptAcceptEvent fairFlipSystem x rm = true) =
        {(r1, m0)} := by
    ext ⟨r, m⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
      fairFlip_accept_iff x r m]
    constructor
    · intro hr
      refine ⟨Fin.ext hr, Fin.ext ?_⟩
      have hm_lt : m.val < 1 := by simpa [hm0, pow_zero] using m.isLt
      change m.val = 0
      omega
    · rintro ⟨rfl, _⟩; rfl
  unfold realAcceptProb probEvent
  rw [hflt, Finset.sum_singleton]
  simp only [realTranscript, hr1, pow_one, fairFlipProver, pointDist, m0, ↓reduceIte, mul_one]

private theorem fairFlip_maxProverAcc (x : Word) :
    maxProverAcc fairFlipSystem x = (1 : ℚ) / 2 := by
  have hr1 : fairFlipSystem.rLen x = 1 := by simp [InteractiveSystem.rLen, fairFlipSystem]
  let r1 : Fin (2 ^ fairFlipSystem.rLen x) := ⟨1, by rw [hr1]; decide⟩
  have hflt :
      Finset.univ.filter (fun r : Fin (2 ^ fairFlipSystem.rLen x) =>
        ∃ m : Fin (2 ^ fairFlipSystem.mLen x),
          transcriptAcceptEvent fairFlipSystem x (r, m) = true) = {r1} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      fairFlip_accept_iff x r]
    constructor
    · rintro ⟨_, hr⟩; exact Fin.ext hr
    · rintro rfl; exact ⟨⟨0, Nat.pow_pos (by decide)⟩, rfl⟩
  unfold maxProverAcc
  rw [hflt, Finset.card_singleton, hr1]
  norm_num

private theorem fairFlip_statDist_zero (x : Word) :
    statDist (realTranscript fairFlipSystem fairFlipProver x)
      (simTranscript fairFlipSimulator x) = 0 := by
  have heq : realTranscript fairFlipSystem fairFlipProver x =
      simTranscript fairFlipSimulator x := by
    have hm0 : fairFlipSystem.mLen x = 0 := by simp [InteractiveSystem.mLen, fairFlipSystem]
    apply finDist_eq
    intro ⟨r, m⟩
    have hm_val : m = ⟨0, Nat.pow_pos (by decide)⟩ := by
      apply Fin.ext
      have hm_lt : m.val < 1 := by simpa [hm0, pow_zero] using m.isLt
      change m.val = 0
      omega
    have hm_idx : ∀ ω : Fin (2 ^ fairFlipSimulator.sLen x),
        idxOfWord (fairFlipSystem.mLen x)
          (fairFlipSimulator.simMsg x (wordOfIdx (fairFlipSimulator.sLen x) ω)) =
          ⟨0, Nat.pow_pos (by decide)⟩ := by
      intro ω
      apply Fin.ext
      have hm_lt :
          (idxOfWord (fairFlipSystem.mLen x)
            (fairFlipSimulator.simMsg x (wordOfIdx (fairFlipSimulator.sLen x) ω))).val < 1 := by
        simpa [hm0, pow_zero] using
          (idxOfWord (fairFlipSystem.mLen x)
            (fairFlipSimulator.simMsg x (wordOfIdx (fairFlipSimulator.sLen x) ω))).isLt
      change (idxOfWord (fairFlipSystem.mLen x) _).val = 0
      omega
    have hlhs : (realTranscript fairFlipSystem fairFlipProver x).prob (r, m) =
        (1 : ℚ) / ((2 : ℚ) ^ fairFlipSystem.rLen x) := by
      simp only [realTranscript, fairFlipProver, pointDist, hm_val, ↓reduceIte, mul_one]
    have hrhs : (simTranscript fairFlipSimulator x).prob (r, m) =
        (1 : ℚ) / ((2 : ℚ) ^ fairFlipSystem.rLen x) := by
      unfold simTranscript pushforward uniformDist
      dsimp only
      have heval : ∀ ω : Fin (2 ^ fairFlipSystem.rLen x),
          fairFlipSimulator.evalIdx x ω = (r, m) ↔ ω = r := by
        intro ω
        simp only [TranscriptSimulator.evalIdx, Prod.mk.injEq, hm_idx ω, hm_val, and_true]
        exact ⟨fun h => (idxOfWord_wordOfIdx (fairFlipSystem.rLen x) ω).symm.trans h,
          fun h => by rw [h]; exact idxOfWord_wordOfIdx (fairFlipSystem.rLen x) r⟩
      rw [Finset.sum_filter]
      refine (Finset.sum_eq_single r ?_ ?_).trans ?_
      · intro ω _ hne
        have hne' : ¬ fairFlipSimulator.evalIdx x ω = (r, m) := fun h => hne ((heval ω).mp h)
        simp [hne']
      · intro hnot
        exact absurd (Finset.mem_univ r) hnot
      · have hr_eq : fairFlipSimulator.evalIdx x r = (r, m) := (heval r).mpr rfl
        simp [hr_eq, Fintype.card_fin]
        rfl
    rw [hlhs, hrhs]
  rw [heq, statDist_self]

/-- **Sharpness Contrast 2 (`ah91_zero_gap_fails_separation`):**
When completeness does not exceed soundness (`c = s = 1 / 2`), even with **zero** statistical
simulation error (`δ = 0`), **every** language `L : Lang` lies in `InSZKParams (1 / 2) (1 / 2) 0 L`.
In particular, the non-`P/poly` Shannon diagonal language `diagonalHardLang` belongs to
`InSZKParams (1 / 2) (1 / 2) 0`, demonstrating that a strict completeness–soundness gap is
indispensable for `SZK ⊆ AM ∩ co-AM`. -/
theorem ah91_zero_gap_fails_separation :
    (∀ L : Lang, InSZKParams ((1 : ℚ) / 2) ((1 : ℚ) / 2) 0 L) ∧
    (InSZKParams ((1 : ℚ) / 2) ((1 : ℚ) / 2) 0 diagonalHardLang ∧ ¬ InPPoly diagonalHardLang) := by
  have hall : ∀ L : Lang, InSZKParams ((1 : ℚ) / 2) ((1 : ℚ) / 2) 0 L := fun L =>
    ⟨fairFlipSystem, fairFlipProver, fairFlipSimulator,
      fun x _ => by rw [fairFlip_realAcceptProb x],
      fun x _ => by rw [fairFlip_maxProverAcc x],
      fun x _ => by rw [fairFlip_statDist_zero x]⟩
  exact ⟨hall, hall diagonalHardLang, diagonalHardLang_not_inPPoly⟩

/-! ## Section 3: Round Compression Contrast (`2` Rounds vs. `1` Round) -/

/-- **Sharpness Contrast 3 (`ah91_round_compression_contrast`):**
1. Every `L ∈ InSZK` compresses into `2`-round `InAM L ∧ InCoAM L` (Aiello–Håstad 1991).
2. Every `1`-round `InNP` language lies in `InAM`, and every `InCoNP` language lies in `InCoAM`.
3. Consequently, `1`-round nondeterministic proofs (`InNP`) cannot capture `InCoAM` unless
   `NP = co-NP` (`(∀ L, InCoAM L → InNP L) → (∀ L, InNP L ↔ InCoNP L)`). -/
theorem ah91_round_compression_contrast :
    (∀ L : Lang, InSZK L → InAM L ∧ InCoAM L) ∧
    (∀ L : Lang, InNP L → InAM L) ∧
    (∀ L : Lang, InCoNP L → InCoAM L) ∧
    ((∀ L : Lang, InCoAM L → InNP L) → ∀ L : Lang, InNP L ↔ InCoNP L) := by
  refine ⟨ah91_szk_subset_am_inter_co_am, fun _ h => inNP_subset_inAM h,
    fun _ h => inCoNP_subset_inCoAM h, fun hcap L => ?_⟩
  constructor
  · intro hNP
    have hcomp_coNP : InCoNP (langCompl L) := by
      have heq : (fun x => !(langCompl L x)) = L := funext fun x => by simp [langCompl]
      change InNP (fun x => !(langCompl L x))
      rw [heq]
      exact hNP
    exact hcap (langCompl L) (inCoNP_subset_inCoAM hcomp_coNP)
  · intro hCoNP
    exact hcap L (inCoNP_subset_inCoAM hCoNP)

/-! ## Section 4: Executable `decide` Witnesses and Exact `FinDist` Companions -/

/-- Executable `L₁` distance numerator between two `Nat`-weighted distributions on `Fin n`. -/
def execL1 {n : Nat} (p q : Fin n → Nat) : Nat :=
  ((List.finRange n).map fun i => Int.natAbs ((p i : Int) - (q i : Int))).sum

/-- Executable pushforward of a `Nat`-weighted distribution along `f : Fin n → Fin m`. -/
def execPushforward {n m : Nat} (f : Fin n → Fin m) (p : Fin n → Nat) (y : Fin m) : Nat :=
  (((List.finRange n).filter fun x => decide (f x = y)).map p).sum

/-- Executable `ZMod 5` affine hash hit count: number of pairs `(a, b) ∈ (ZMod 5)²` such that
some `x ∈ S` satisfies `a * x + b = y`. -/
def execZMod5HitCount (S : List (ZMod 5)) (y : ZMod 5) : Nat :=
  ((List.finRange 5).flatMap fun a : Fin 5 =>
    (List.finRange 5).map fun b : Fin 5 => ((a : ZMod 5), (b : ZMod 5))).countP
    fun ab => S.any fun x => decide (ab.1 * x + ab.2 = y)

/-- Coarse projection `Fin 4 → Fin 2` merging pairs `{0, 1} ↦ 0` and `{2, 3} ↦ 1`. -/
def witnessProj42 (i : Fin 4) : Fin 2 :=
  ⟨i.val / 2, by omega⟩

/-- Integer-scaled weights `(4, 2, 1, 1)` (denominator `8`) for `witnessDistP`. -/
def witnessWeightsP (x : Fin 4) : Nat :=
  match x.val with
  | 0 => 4
  | 1 => 2
  | 2 => 1
  | _ => 1

/-- Integer-scaled weights `(1, 4, 2, 1)` (denominator `8`) for `witnessDistQ`. -/
def witnessWeightsQ (x : Fin 4) : Nat :=
  match x.val with
  | 0 => 1
  | 1 => 4
  | 2 => 2
  | _ => 1

/-- Integer-scaled weights `(2, 2, 2, 2)` (denominator `8`) for `witnessDistR`. -/
def witnessWeightsR (_ : Fin 4) : Nat := 2

/-- **Executable `decide` Witness 1 (`ah91_witness_fin4_statDist_decide`):**
Pure `by decide` verification on `Fin 4` (denominator `8`) of exact `L₁ = 6` (`statDist = 3 / 8`),
symmetry, triangle inequality, and strict data-processing contraction under `witnessProj42`
(`L₁ = 2 < 6`, i.e., `statDist = 1 / 8 < 3 / 8`). -/
theorem ah91_witness_fin4_statDist_decide :
    ((List.finRange 4).map witnessWeightsP).sum = 8 ∧
    ((List.finRange 4).map witnessWeightsQ).sum = 8 ∧
    execL1 witnessWeightsP witnessWeightsQ = 6 ∧
    execL1 witnessWeightsP witnessWeightsQ = execL1 witnessWeightsQ witnessWeightsP ∧
    execL1 witnessWeightsP witnessWeightsR ≤
      execL1 witnessWeightsP witnessWeightsQ + execL1 witnessWeightsQ witnessWeightsR ∧
    execL1 (execPushforward witnessProj42 witnessWeightsP)
      (execPushforward witnessProj42 witnessWeightsQ) = 2 ∧
    execL1 (execPushforward witnessProj42 witnessWeightsP)
      (execPushforward witnessProj42 witnessWeightsQ) <
      execL1 witnessWeightsP witnessWeightsQ := by
  decide

/-- Concrete distribution `P` on `Fin 4`: `(1/2, 1/4, 1/8, 1/8)`. -/
def witnessDistP : FinDist (Fin 4) where
  prob x := (witnessWeightsP x : ℚ) / 8
  nonneg x := by positivity
  sum_eq_one := by
    rw [Fin.sum_univ_four]
    norm_num [witnessWeightsP]

/-- Concrete distribution `Q` on `Fin 4`: `(1/8, 1/2, 1/4, 1/8)`. -/
def witnessDistQ : FinDist (Fin 4) where
  prob x := (witnessWeightsQ x : ℚ) / 8
  nonneg x := by positivity
  sum_eq_one := by
    rw [Fin.sum_univ_four]
    norm_num [witnessWeightsQ]

/-- Concrete distribution `R` on `Fin 4`: `(1/4, 1/4, 1/4, 1/4)`. -/
def witnessDistR : FinDist (Fin 4) where
  prob x := (witnessWeightsR x : ℚ) / 8
  nonneg x := by positivity
  sum_eq_one := by
    rw [Fin.sum_univ_four]
    norm_num [witnessWeightsR]

/-- Exact `FinDist` companion to `ah91_witness_fin4_statDist_decide`:
`statDist P Q = 3 / 8`, symmetry, triangle inequality, and strict data-processing contraction
`statDist (pushforward f P) (pushforward f Q) = 1 / 8 < 3 / 8`. -/
theorem ah91_witness_fin4_statDist :
    statDist witnessDistP witnessDistQ = 3 / 8 ∧
    statDist witnessDistP witnessDistQ = statDist witnessDistQ witnessDistP ∧
    statDist witnessDistP witnessDistR ≤
      statDist witnessDistP witnessDistQ + statDist witnessDistQ witnessDistR ∧
    statDist (pushforward witnessProj42 witnessDistP)
      (pushforward witnessProj42 witnessDistQ) = 1 / 8 ∧
    statDist (pushforward witnessProj42 witnessDistP)
      (pushforward witnessProj42 witnessDistQ) <
      statDist witnessDistP witnessDistQ := by
  have hpq : statDist witnessDistP witnessDistQ = 3 / 8 := by
    unfold statDist
    rw [Fin.sum_univ_four]
    norm_num [witnessDistP, witnessDistQ, witnessWeightsP, witnessWeightsQ]
  have hpush :
      statDist (pushforward witnessProj42 witnessDistP)
        (pushforward witnessProj42 witnessDistQ) = 1 / 8 := by
    unfold statDist pushforward
    dsimp only
    rw [Fin.sum_univ_two]
    have h0 : Finset.univ.filter (fun x : Fin 4 => witnessProj42 x = 0) = {0, 1} := by decide
    have h1 : Finset.univ.filter (fun x : Fin 4 => witnessProj42 x = 1) = {2, 3} := by decide
    rw [h0, h1]
    norm_num [witnessDistP, witnessDistQ, witnessWeightsP, witnessWeightsQ]
  refine ⟨hpq, statDist_comm _ _, statDist_triangle _ _ _, hpush, by linarith⟩

/-- **Executable `decide` Witness 2 (`ah91_witness_gs_zmod5_hash_decide`):**
Pure `by decide` verification of the Goldwasser–Sipser `ZMod 5` affine hash coverage gap
(`a * x + b = 0` over `(a, b) ∈ (ZMod 5)²`):
- `|S₄| = 4` gives `17 / 25` hits vs. `|S₁| = 1` giving `5 / 25 = 1 / 5 ≤ 1 / 4`, and
- `|S₅| = 5` gives `21 / 25 ≥ 3 / 4`. -/
theorem ah91_witness_gs_zmod5_hash_decide :
    execZMod5HitCount [0, 1, 2, 3] 0 = 17 ∧
    execZMod5HitCount [0] 0 = 5 ∧
    execZMod5HitCount [0, 1, 2, 3, 4] 0 = 21 ∧
    4 * execZMod5HitCount [0] 0 ≤ 25 ∧
    3 * 25 ≤ 4 * execZMod5HitCount [0, 1, 2, 3, 4] 0 ∧
    execZMod5HitCount [0] 0 < execZMod5HitCount [0, 1, 2, 3] 0 := by
  decide

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete `4`-element subset `{0, 1, 2, 3} ⊆ ZMod 5` for the Goldwasser–Sipser witness. -/
def witnessZMod5Set4 : Finset (ZMod 5) := {0, 1, 2, 3}

/-- Concrete `5`-element subset `Finset.univ ⊆ ZMod 5` crossing the `3 / 4` threshold. -/
def witnessZMod5Set5 : Finset (ZMod 5) := Finset.univ

/-- Concrete `1`-element subset `{0} ⊆ ZMod 5` for the Goldwasser–Sipser soundness side. -/
def witnessZMod5Set1 : Finset (ZMod 5) := {0}

/-- Exact `hashHitProb (zmodAffineHash 5)` companion to `ah91_witness_gs_zmod5_hash_decide`. -/
theorem ah91_witness_gs_zmod5_hash :
    witnessZMod5Set4.card = 4 ∧
    witnessZMod5Set1.card = 1 ∧
    hashHitProb (zmodAffineHash 5) witnessZMod5Set4 0 = 17 / 25 ∧
    hashHitProb (zmodAffineHash 5) witnessZMod5Set1 0 = 1 / 5 ∧
    hashHitProb (zmodAffineHash 5) witnessZMod5Set1 0 ≤ 1 / 4 ∧
    (3 : ℚ) / 4 ≤ hashHitProb (zmodAffineHash 5) witnessZMod5Set5 0 ∧
    hashHitProb (zmodAffineHash 5) witnessZMod5Set5 0 = 21 / 25 := by
  have hcard4 : (Finset.univ.filter fun h : ZMod 5 × ZMod 5 =>
      ∃ x ∈ witnessZMod5Set4, (zmodAffineHash 5).eval h x = 0).card = 17 := by decide
  have hcard1 : (Finset.univ.filter fun h : ZMod 5 × ZMod 5 =>
      ∃ x ∈ witnessZMod5Set1, (zmodAffineHash 5).eval h x = 0).card = 5 := by decide
  have hcard5 : (Finset.univ.filter fun h : ZMod 5 × ZMod 5 =>
      ∃ x ∈ witnessZMod5Set5, (zmodAffineHash 5).eval h x = 0).card = 21 := by decide
  have hp4 : hashHitProb (zmodAffineHash 5) witnessZMod5Set4 0 = 17 / 25 := by
    unfold hashHitProb
    rw [hcard4]
    norm_num [zmodAffineHash]
  have hp1 : hashHitProb (zmodAffineHash 5) witnessZMod5Set1 0 = 1 / 5 := by
    unfold hashHitProb
    rw [hcard1]
    norm_num [zmodAffineHash]
  have hp5 : hashHitProb (zmodAffineHash 5) witnessZMod5Set5 0 = 21 / 25 := by
    unfold hashHitProb
    rw [hcard5]
    norm_num [zmodAffineHash]
  refine ⟨by decide, by decide, hp4, hp1, by linarith, by linarith, hp5⟩

/-- Uniform coin weights `(1, 1, 1, 1)` on `Fin 4` (denominator `4`). -/
def witnessUniformWeights (_ : Fin 4) : Nat := 1

/-- Cheating simulator coin weights `(4, 0, 0, 0)` on `Fin 4` (denominator `4`). -/
def witnessCheatingWeights (x : Fin 4) : Nat := if x.val = 0 then 4 else 0

/-- **Executable `decide` Witness 3 (`ah91_witness_coin_concentration_decide`):**
Pure `by decide` verification on `Fin 4` (denominator `4`) of the YES-vs-NO coin-concentration
dichotomy:
- Uniform YES-instance: `L₁ = 0`, heavy-coin mass (`> 2`, i.e., `> 1 / 2`) is `0`;
- Cheating NO-instance: `L₁ = 6` (`statDist = 6 / 8 = 3 / 4`), coin `0` has `4x` uniform weight,
  and heavy-coin mass (`≥ 4`, i.e., `≥ 1`) is `4` (`= 100%`). -/
theorem ah91_witness_coin_concentration_decide :
    execL1 witnessUniformWeights witnessUniformWeights = 0 ∧
    (((List.finRange 4).filter fun r => decide (2 < witnessUniformWeights r)).map
      witnessUniformWeights).sum = 0 ∧
    execL1 witnessCheatingWeights witnessUniformWeights = 6 ∧
    witnessCheatingWeights 0 = 4 * witnessUniformWeights 0 ∧
    (((List.finRange 4).filter fun r => decide (4 ≤ witnessCheatingWeights r)).map
      witnessCheatingWeights).sum = 4 := by
  decide

/-- Concrete cheating simulator coin distribution on `Fin 4` concentrating all mass on coin `0`. -/
def witnessCheatingCoinDist : FinDist (Fin 4) where
  prob x := (witnessCheatingWeights x : ℚ) / 4
  nonneg x := by positivity
  sum_eq_one := by
    rw [Fin.sum_univ_four]
    norm_num [witnessCheatingWeights]

/-- Exact `FinDist` companion to `ah91_witness_coin_concentration_decide`. -/
theorem ah91_witness_coin_concentration :
    statDist (uniformDist (Fin 4)) (uniformDist (Fin 4)) = 0 ∧
    probEvent (uniformDist (Fin 4))
      (fun r => decide ((1 : ℚ) / 2 < (uniformDist (Fin 4)).prob r)) = 0 ∧
    statDist witnessCheatingCoinDist (uniformDist (Fin 4)) = 3 / 4 ∧
    witnessCheatingCoinDist.prob 0 = 4 * (uniformDist (Fin 4)).prob 0 ∧
    probEvent witnessCheatingCoinDist
      (fun r => decide ((1 : ℚ) ≤ witnessCheatingCoinDist.prob r)) = 1 := by
  have hunif :
      probEvent (uniformDist (Fin 4))
        (fun r => decide ((1 : ℚ) / 2 < (uniformDist (Fin 4)).prob r)) = 0 := by
    have hempty :
        Finset.univ.filter (fun r : Fin 4 =>
          decide ((1 : ℚ) / 2 < (uniformDist (Fin 4)).prob r) = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _
      simp only [uniformDist, Fintype.card_fin, decide_eq_true_eq]
      norm_num
    unfold probEvent
    rw [hempty, Finset.sum_empty]
  have hsd : statDist witnessCheatingCoinDist (uniformDist (Fin 4)) = 3 / 4 := by
    unfold statDist
    rw [Fin.sum_univ_four]
    norm_num [witnessCheatingCoinDist, witnessCheatingWeights, uniformDist]
  have hrat : witnessCheatingCoinDist.prob 0 = 4 * (uniformDist (Fin 4)).prob 0 := by
    norm_num [witnessCheatingCoinDist, witnessCheatingWeights, uniformDist]
  have hheavy :
      probEvent witnessCheatingCoinDist
        (fun r => decide ((1 : ℚ) ≤ witnessCheatingCoinDist.prob r)) = 1 := by
    have hsing :
        Finset.univ.filter (fun r : Fin 4 =>
          decide ((1 : ℚ) ≤ witnessCheatingCoinDist.prob r) = true) = {0} := by
      ext r
      fin_cases r <;> norm_num [witnessCheatingCoinDist, witnessCheatingWeights]
    unfold probEvent
    rw [hsing, Finset.sum_singleton]
    norm_num [witnessCheatingCoinDist, witnessCheatingWeights]
  exact ⟨statDist_self _, hunif, hsd, hrat, hheavy⟩

/-- Point-mass weights `(1, 0)` on `Fin 2`. -/
def witnessPointZeroWeights (x : Fin 2) : Nat := if x.val = 0 then 1 else 0

/-- Point-mass weights `(0, 1)` on `Fin 2`. -/
def witnessPointOneWeights (x : Fin 2) : Nat := if x.val = 1 then 1 else 0

/-- **Executable `decide` Witness 4 (`ah91_witness_delta_one_vacuous_decide`):**
Pure `by decide` verification on `Fin 2` that maximally disjoint point masses `(1, 0)` and `(0, 1)`
have `L₁ = 2` (`statDist = 2 / 2 = 1 ≤ 1`) despite opposite probabilities `1` vs. `0` on `{0}`. -/
theorem ah91_witness_delta_one_vacuous_decide :
    execL1 witnessPointZeroWeights witnessPointOneWeights = 2 ∧
    execL1 witnessPointZeroWeights witnessPointOneWeights ≤ 2 ∧
    witnessPointZeroWeights 0 = 1 ∧
    witnessPointOneWeights 0 = 0 := by
  decide

/-- Point-mass distribution on `0 : Fin 2`. -/
def witnessPointZero : FinDist (Fin 2) := pointDist (0 : Fin 2)

/-- Point-mass distribution on `1 : Fin 2`. -/
def witnessPointOne : FinDist (Fin 2) := pointDist (1 : Fin 2)

/-- Exact `FinDist` companion to `ah91_witness_delta_one_vacuous_decide`. -/
theorem ah91_witness_delta_one_vacuous :
    statDist witnessPointZero witnessPointOne = 1 ∧
    statDist witnessPointZero witnessPointOne ≤ 1 ∧
    probEvent witnessPointZero (fun i => decide (i = 0)) = 1 ∧
    probEvent witnessPointOne (fun i => decide (i = 0)) = 0 := by
  have hsd : statDist witnessPointZero witnessPointOne = 1 := by
    unfold statDist
    rw [Fin.sum_univ_two]
    norm_num [witnessPointZero, witnessPointOne, pointDist]
  have h0 : probEvent witnessPointZero (fun i => decide (i = 0)) = 1 := by
    have hflt : Finset.univ.filter (fun i : Fin 2 => decide (i = 0) = true) = {0} := by decide
    unfold probEvent
    rw [hflt, Finset.sum_singleton]
    norm_num [witnessPointZero, pointDist]
  have h1 : probEvent witnessPointOne (fun i => decide (i = 0)) = 0 := by
    have hflt : Finset.univ.filter (fun i : Fin 2 => decide (i = 0) = true) = {0} := by decide
    unfold probEvent
    rw [hflt, Finset.sum_singleton]
    norm_num [witnessPointOne, pointDist]
  exact ⟨hsd, le_of_eq hsd, h0, h1⟩

end PNP.AH91SharpnessAndWitnessTheorem
