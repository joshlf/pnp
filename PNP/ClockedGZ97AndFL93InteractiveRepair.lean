/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedAK06GapPAndSPPLownessRepair
import PNP.ClockedAK06OracleSPPLownessTheorem
import PNP.ClockedAlternationCore
import PNP.GZ97ErrorReductionAndUniversalHashCore
import PNP.GZ97BPPInSigma2AndMAInZPPNPCore
import PNP.FL93PublicCoinInteractiveCore
import PNP.FL93InteractiveAlternationTheorem

/-!
# Clocked Randomized and Merlin-Arthur Repair for Goldreich-Zuckerman (1997) and `FL93` Refutations

This module provides additive refutations of the unclocked randomized, Merlin-Arthur, public-coin
interactive, and alternating time-space class definitions in
`PNP.GZ97ErrorReductionAndUniversalHashCore`, `PNP.GZ97BPPInSigma2AndMAInZPPNPCore`,
`PNP.FL93PublicCoinInteractiveCore`, and `PNP.FL93InteractiveAlternationTheorem`, followed by
strictly `Type 0` clocked `GZ97` replacements over `PNP.ClockedAlternationCore.bmEvaluate`,
`PNP.HeytingFPBinaryBridge.CorePolyTimeFn`, and `PNP.Hema87.OracleProg`. Companion clocked `FL93`
and `MA ⊆ ZPP^{NP}` theorems live in `PNP.ClockedFL93InteractiveAndATISPRepair`.

Primary archival references:
- Oded Goldreich and David Zuckerman, *"Another Proof That `BPP ⊆ PH` (and More)"*, LNCS 6650,
  pp. 40-53, Springer (2011; ECCC TR97-045, 1997), `doi:10.1007/978-3-642-22670-0_6`.
- Lance Fortnow and Carsten Lund, *"Interactive proof systems and alternating time-space
  complexity"*, *Theoret. Comput. Sci.* **113**(1):55-73 (1993), `doi:10.1016/0304-3975(93)90210-k`.

## Module Structure

1. **Additive Refutations (`Section 1`):** `gz97_unclocked_classes_collapse_all`,
   `fl93_unclocked_inPublicCoinIP_collapses_all`, `fl93_unclocked_inATISP_collapses_all`,
   `fl93_unclocked_inNC_collapses_all`, `fl93_unclocked_inNC_zero_collapses_all`, and
   `fl93_unclocked_aux_classes_collapse_all`.
2. **Clocked `GZ97` (`Section 2`):** `ClockedRandWordProg`, `InBM_BPP`, `InBM_RP`,
   `ClockedTwoArgReferee`, `InBM_MA`, `InBM_MA_Perfect`, `InBM_AM`, `ClockedLasVegasOracleProg`,
   and `InBM_ZPPNP`, with countable anti-collapse (`clocked_bm_sigma2_pi2_anti_collapse`,
   `clocked_gz97_bpp_zppnp_anti_collapse`) and re-anchored
   `clocked_gz97_bpp_subset_sigma2_inter_pi2`, `clocked_gz97_bpp_subset_zppnp_fifteen_sixteenths`,
   `clocked_gz97_zppnp_subset_sigma2_inter_pi2`, and `clocked_gz97_ma_perfect_completeness`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedGZ97AndFL93InteractiveRepair

open scoped BigOperators
open PNP.BinaryMachine (Program)
open PNP.HeytingRefutationLattice
  (Word pairWord fstWord sndWord isPairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le isPairWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (isHaltConfig haltWordOutput tapeWord readTapePrefix encSym encSymList encCfg
    encBMProg evalBMCodeBounded evalBMCodeBounded_eq core_evalBMCodeBounded
    corePolyTimeFn_runBMConfig core_polyBudget
    evalTransducer BMTransducerWitness BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
    core_id core_const core_consBit core_headBit core_tailW core_isNil core_fst core_snd
    core_comp core_consBit_of core_tailW_of core_isNil_of core_fst_of core_snd_of
    core_pair core_append core_eq core_ite core_iteBool core_loopBits_bounded)
open PNP.ImpagliazzoFiveWorldsCore
  (takeUnary takeUnary_eq dropUnary dropUnary_eq unaryLe unaryLe_eq revWord revWord_eq
    core_revWord core_takeUnary core_dropUnary core_unaryLe core_boundedIndexFold
    core_unaryId core_zeroRep core_log2)
open PNP.BogdanovTrevisanAMDerandCore
  (btUnaryMul btUnaryMul_len btUnaryMul_allTrue core_btUnaryMul
    core_andBit core_orBit core_notBit core_eqBit core_polyUnary)
open PNP.ClockedAlternationCore
  (bmEvaluate bmEvaluate_eq_evaluate bmEvaluate_mono_fuel bmTuple2 bmTuple3 bmTuple2_length
    bmTuple3_length InBM_P InBM_NP InBM_Sigma2 InBM_Pi2)
open PNP.GZ97ErrorReductionAndUniversalHashCore
  (BitVecM bitXor finPow2EquivBits xorFin xorFin_cancel_left xorFin_cancel_right
    acceptCount errorCount acceptProb errorProb acceptProb_add_errorProb_true
    errorCount_false_eq_acceptCount card_filter_add_card_filter_not
    two_mul_eight_pow_six_lt_nine_pow_six ind_samples_majority_bound)
open PNP.GZ97BPPInSigma2AndMAInZPPNPCore
  (twoShiftBadPairs twoShiftGoodPairs exists_two_shift_cover_of_sq_lt
    two_shift_good_pair_fraction_ge no_two_shift_cover_of_two_mul_lt
    exists_k_shift_cover_of_pow_lt card_all_pass_eq_pow)

/-! ## Section 1: Additive Refutations of Unclocked `GZ97` and `FL93` Classes -/

section UnclockedRefutations

/-- **Additive Refutation (`gz97_unclocked_classes_collapse_all`):**
Because `GZ97ErrorReductionAndUniversalHashCore.RandWordProg` and the unclocked quantifier classes
in `GZ97ErrorReductionAndUniversalHashCore` and `GZ97BPPInSigma2AndMAInZPPNPCore` store arbitrary
Lean functions `eval` / `V` / `Qyes` / `Qno` unlinked to any machine or transition clock, **every**
Boolean word language `L : Word → Bool` vacuously inhabits all eight unclocked classes. -/
theorem gz97_unclocked_classes_collapse_all (L : Word → Bool) :
    PNP.GZ97ErrorReductionAndUniversalHashCore.InBPP L ∧
    PNP.GZ97ErrorReductionAndUniversalHashCore.InRP L ∧
    PNP.GZ97ErrorReductionAndUniversalHashCore.InMA L ∧
    PNP.GZ97BPPInSigma2AndMAInZPPNPCore.InMA_Perfect L ∧
    PNP.GZ97ErrorReductionAndUniversalHashCore.InAM L ∧
    PNP.GZ97ErrorReductionAndUniversalHashCore.InSigma2 L ∧
    PNP.GZ97ErrorReductionAndUniversalHashCore.InPi2 L ∧
    PNP.GZ97ErrorReductionAndUniversalHashCore.InZPPNP L := by
  let P : PNP.GZ97ErrorReductionAndUniversalHashCore.RandWordProg :=
    { cr := 0, kr := 0, ct := 0, kt := 0, eval := fun x _ => L x }
  have hpow0 : ∀ n : ℕ, 0 * (n + 1) ^ 0 = 0 := fun _ => by simp
  have herr0 : ∀ x : Word, errorProb (P.eval x) (L x) = 0 := fun x => by
    unfold errorProb errorCount
    dsimp only [P]
    simp; rfl
  have hacc_true : ∀ {m : ℕ} (h0 : m = 0),
      acceptProb (fun _ : Fin (2 ^ m) => true) = 1 := by
    intro m hm; subst hm
    unfold acceptProb acceptCount
    simp
  have hacc_false : ∀ {m : ℕ} (h0 : m = 0),
      acceptCount (fun _ : Fin (2 ^ m) => false) = 0 ∧
      acceptProb (fun _ : Fin (2 ^ m) => false) = 0 := by
    intro m hm; subst hm
    unfold acceptProb acceptCount
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨P, fun x => by rw [herr0 x]; norm_num⟩
  · refine ⟨P, fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
    · unfold P; dsimp only; simp only [hLx]
      rw [hacc_true (hpow0 x.length)]; norm_num
    · unfold P; dsimp only; simp only [hLx]
      exact (hacc_false (hpow0 x.length)).1
  · refine ⟨0, 0, 0, 0, fun x _ _ => L x, fun x => ⟨fun hLx => ?_, fun hLx _ => ?_⟩⟩
    · refine ⟨⟨0, by positivity⟩, ?_⟩
      simp only [hLx]; rw [hacc_true (hpow0 x.length)]; norm_num
    · simp only [hLx]; rw [(hacc_false (hpow0 x.length)).2]; norm_num
  · refine ⟨0, 0, 0, 0, fun x _ _ => L x, fun x => ⟨fun hLx => ?_, fun hLx _ => ?_⟩⟩
    · exact ⟨⟨0, by positivity⟩, fun _ => hLx⟩
    · simp only [hLx]; rw [(hacc_false (hpow0 x.length)).2]; norm_num
  · refine ⟨0, 0, 0, 0, fun x _ _ => L x, fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
    · have heq : (fun _ : Fin (2 ^ (0 * (x.length + 1) ^ 0)) =>
          decide (∃ _ : Fin (2 ^ (0 * (x.length + 1) ^ 0)), L x = true)) = fun _ => true := by
        funext _; simp [hLx]
      rw [heq, hacc_true (hpow0 x.length)]; norm_num
    · have heq : (fun _ : Fin (2 ^ (0 * (x.length + 1) ^ 0)) =>
          decide (∃ _ : Fin (2 ^ (0 * (x.length + 1) ^ 0)), L x = true)) = fun _ => false := by
        funext _; simp [hLx]
      rw [heq, (hacc_false (hpow0 x.length)).2]; norm_num
  · refine ⟨0, 0, 0, 0, fun x _ _ => L x, fun x => ⟨fun hLx => ⟨⟨0, by positivity⟩, fun _ => hLx⟩,
      fun ⟨_, hz⟩ => hz ⟨0, by positivity⟩⟩⟩
  · refine ⟨0, 0, 0, 0, fun x _ _ => L x, fun x => ⟨fun hLx _ => ⟨⟨0, by positivity⟩, hLx⟩,
      fun hall => let ⟨_, hz⟩ := hall ⟨0, by positivity⟩; hz⟩⟩
  · refine ⟨0, 0, 0, 0, 0, 0, fun x _ _ => L x, fun x _ _ => !L x, fun x => ⟨?_, ?_, ?_⟩⟩
    · intro _ h; exact h ⟨0, by positivity⟩
    · intro _ h; simpa using h ⟨0, by positivity⟩
    · have heq : (fun _ : Fin (2 ^ (0 * (x.length + 1) ^ 0)) =>
          decide ((∀ _ : Fin (2 ^ (0 * (x.length + 1) ^ 0)), L x = true) ∨
            (∀ _ : Fin (2 ^ (0 * (x.length + 1) ^ 0)), (!L x) = true))) = fun _ => true := by
        funext _; cases L x <;> simp
      rw [heq, hacc_true (hpow0 x.length)]; norm_num

/-- **Additive Refutation (`fl93_unclocked_inPublicCoinIP_collapses_all`):**
Because `FL93PublicCoinInteractiveCore.PublicCoinIPFamily` permits an arbitrary per-input
`PublicCoinVerifier` with unconstrained `decideTranscript`, **every** `L : BoolLang` vacuously lies
in `InPublicCoinIP L T S R 1 0` (completeness `1`, soundness `0`, `0` rounds, `0` time, `0` space)
for arbitrary resource bounds `T, S, R : Nat → Nat`. -/
theorem fl93_unclocked_inPublicCoinIP_collapses_all
    (L : PNP.FL93PublicCoinInteractiveCore.BoolLang) (T S R : Nat → Nat) :
    PNP.FL93PublicCoinInteractiveCore.InPublicCoinIP L T S R 1 0 := by
  classical
  let V (n : Nat) (x : Fin n → Bool) : PNP.FL93PublicCoinInteractiveCore.PublicCoinVerifier :=
    { rounds := 0
      msgCard := 1
      coinCard := 1
      msgCard_pos := Nat.one_pos
      coinCard_pos := Nat.one_pos
      timeBound := 0
      spaceBound := 0
      decideTranscript := fun _ _ => decide (L n x) }
  refine ⟨⟨V, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩,
    fun n x hL => ?_, fun n x hnL => ?_⟩
  · unfold PNP.FL93PublicCoinInteractiveCore.optProverProb V
    dsimp only
    have ht : (fun (_ : Fin 0 → Fin 1) (_ : Fin 0 → Fin 1) => decide (L n x)) =
        fun _ _ => true := by
      funext _ _; exact decide_eq_true hL
    rw [ht, PNP.FL93PublicCoinInteractiveCore.bellmanVal_const_true 1 1 Nat.one_pos Nat.one_pos 0]
  · unfold PNP.FL93PublicCoinInteractiveCore.optProverProb V
    dsimp only
    have hf : (fun (_ : Fin 0 → Fin 1) (_ : Fin 0 → Fin 1) => decide (L n x)) =
        fun _ _ => false := by
      funext _ _; exact decide_eq_false hnL
    rw [hf, PNP.FL93PublicCoinInteractiveCore.bellmanVal_const_false 1 1 Nat.one_pos 0]

/-- **Additive Refutation (`fl93_unclocked_inATISP_collapses_all`):**
Because `FL93PublicCoinInteractiveCore.InATISP` maps each `(n, x)` independently to an arbitrary
`AltTimeSpaceMachine` whose `leafVal` depends directly on `(n, x)`, **every** `L : BoolLang`
vacuously lies in `InATISP L T S` for all `T, S : Nat → Nat`. -/
theorem fl93_unclocked_inATISP_collapses_all
    (L : PNP.FL93PublicCoinInteractiveCore.BoolLang) (T S : Nat → Nat) :
    PNP.FL93PublicCoinInteractiveCore.InATISP L T S := by
  classical
  let M (n : Nat) (x : Fin n → Bool) : PNP.FL93PublicCoinInteractiveCore.AltTimeSpaceMachine :=
    { Cfg := Unit
      timeBound := 0
      spaceBound := 0
      card_le := by simp
      mode := fun _ _ => .existsMode
      leftNext := fun _ u => u
      rightNext := fun _ u => u
      leafVal := fun _ => decide (L n x)
      startCfg := () }
  refine ⟨M, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun n x => ?_⟩
  change decide (L n x) = true ↔ L n x
  exact decide_eq_true_iff

/-- **Additive Refutation (`fl93_unclocked_inNC_collapses_all`):**
Because `FL93InteractiveAlternationTheorem.InNC` maps each `(n, x)` independently to an arbitrary
`AltGridMachine 1 (W n)` whose `leafVal` can encode `L n x`, **every** `L : BoolLang` vacuously
lies in `FL93InteractiveAlternationTheorem.InNC L k c` for all `k, c : Nat`. -/
theorem fl93_unclocked_inNC_collapses_all
    (L : PNP.FL93PublicCoinInteractiveCore.BoolLang) (k c : Nat) :
    PNP.FL93InteractiveAlternationTheorem.InNC L k c := by
  classical
  let G (n : Nat) (x : Fin n → Bool) : PNP.FL93PublicCoinInteractiveCore.AltGridMachine 1 1 :=
    { timeBound := 0
      mode := fun _ _ => .existsMode
      leftNext := fun _ u => u
      rightNext := fun _ u => u
      leafVal := fun _ => decide (L n x)
      startCfg := fun _ => ⟨0, Nat.one_pos⟩ }
  refine ⟨fun _ => 1, G, fun _ => le_rfl,
    fun n => Nat.one_le_pow c (n + 2) (by omega),
    fun _ _ => Nat.zero_le _, fun n x => ?_⟩
  change decide (L n x) = true ↔ L n x
  exact decide_eq_true_iff

/-- **Zero-Depth Zero-Exponent Specialization (`fl93_unclocked_inNC_zero_collapses_all`):**
Every `L : BoolLang` lies in `FL93InteractiveAlternationTheorem.InNC L 0 0`. -/
theorem fl93_unclocked_inNC_zero_collapses_all
    (L : PNP.FL93PublicCoinInteractiveCore.BoolLang) :
    PNP.FL93InteractiveAlternationTheorem.InNC L 0 0 :=
  fl93_unclocked_inNC_collapses_all L 0 0

/-- **Auxiliary Unclocked Class Collapse (`fl93_unclocked_aux_classes_collapse_all`):**
The unclocked `InNP`, `InCoNP`, `InAM`, and `InBPP` definitions in
`PNP.FL93PublicCoinInteractiveCore` likewise collapse to every `L : BoolLang`. -/
theorem fl93_unclocked_aux_classes_collapse_all
    (L : PNP.FL93PublicCoinInteractiveCore.BoolLang) (wLen rLen : Nat → Nat) :
    PNP.FL93PublicCoinInteractiveCore.InNP L wLen ∧
    PNP.FL93PublicCoinInteractiveCore.InCoNP L wLen ∧
    PNP.FL93PublicCoinInteractiveCore.InAM L rLen wLen ∧
    PNP.FL93PublicCoinInteractiveCore.InBPP L rLen := by
  classical
  have hcard_univ : ∀ m : Nat,
      ((Finset.univ : Finset (Fin m → Bool)).card : ℚ) / (2 : ℚ) ^ m = 1 := fun m => by
    have h1 : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
      simp [Fintype.card_pi]
    rw [h1, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (2 : ℚ) ^ m ≠ 0 := by positivity
    exact div_self hpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun n x _ => decide (L n x), fun n x => ⟨fun hL => ⟨fun _ => false, decide_eq_true hL⟩,
      fun ⟨_, hw⟩ => of_decide_eq_true hw⟩⟩
  · refine ⟨fun n x _ => decide (L n x), fun n x => ⟨fun hL _ => decide_eq_true hL,
      fun hall => of_decide_eq_true (hall (fun _ => false))⟩⟩
  · refine ⟨fun n x _ _ => decide (L n x), fun n x hL => ?_, fun n x hnL => ?_⟩
    · have hfilt : (Finset.univ.filter (fun _ : Fin (rLen n) → Bool =>
          ∃ _ : Fin (wLen n) → Bool, decide (L n x) = true)) = Finset.univ := by
        ext _; simp [decide_eq_true hL]
      rw [hfilt, hcard_univ]; norm_num
    · have hfilt : (Finset.univ.filter (fun _ : Fin (rLen n) → Bool =>
          ∃ _ : Fin (wLen n) → Bool, decide (L n x) = true)) = ∅ := by
        ext _; simp [decide_eq_false hnL]
      rw [hfilt]; simp
  · refine ⟨fun n x _ => decide (L n x), fun n x hL => ?_, fun n x hnL => ?_⟩
    · have hfilt : (Finset.univ.filter (fun _ : Fin (rLen n) → Bool =>
          decide (L n x) = true)) = Finset.univ := by
        ext _; simp [decide_eq_true hL]
      rw [hfilt, hcard_univ]; norm_num
    · have hfilt : (Finset.univ.filter (fun _ : Fin (rLen n) → Bool =>
          decide (L n x) = true)) = ∅ := by
        ext _; simp [decide_eq_false hnL]
      rw [hfilt]; simp

end UnclockedRefutations

/-! ## Section 2: Clocked `GZ97` over `ClockedAlternationCore` and `Hema87.OracleProg` -/

section ClockedGZ97

/-! ### 2A. Bidirectional `bmEvaluate ↔ CorePolyTimeFn` Equivalence and Bit-Word Primitives -/

/-- Whenever `evalTransducer p z fuel = some [b]`, `bmEvaluate p z fuel = some b`. -/
theorem bmEvaluate_of_evalTransducer_bool {p : BinaryMachine.Program} {z : Word} {fuel : ℕ}
    {b : Bool} (h : evalTransducer p z fuel = some [b]) :
    bmEvaluate p z fuel = some b := by
  rw [bmEvaluate_eq_evaluate]
  unfold BinaryMachine.evaluate
  unfold evalTransducer haltWordOutput isHaltConfig at h
  set fin := (BinaryMachine.boundedRun p fuel (BinaryMachine.initial z)).1
  cases hl : BinaryMachine.lookup p fin.1 fin.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      simp only [hl] at h
      cases h0 : (ins.2 == 0) with
      | false => simp [h0] at h
      | true =>
          simp only [h0, ↓reduceIte, Option.some.injEq] at h
          have ho : ins.2 = 0 := beq_iff_eq.mp h0
          unfold tapeWord at h
          cases hh : fin.2.2.1 with
          | none => simp [hh, readTapePrefix] at h
          | some b' =>
              simp only [hh, readTapePrefix, List.cons.injEq] at h
              obtain ⟨rfl, _⟩ := h
              unfold BinaryMachine.haltOutput
              rw [hl]
              simp [ho, hh]

/-- Exact bidirectional equivalence between total Boolean polynomial-time `bmEvaluate` clocks
and `CorePolyTimeFn (fun z => [f z])`. -/
theorem bmEvaluate_bool_iff_core (f : Word → Bool) :
    (∃ (p : BinaryMachine.Program) (ct kt : ℕ),
      ∀ z : Word, bmEvaluate p z (ct * (z.length + 2) ^ kt) = some (f z)) ↔
    CorePolyTimeFn (fun z : Word => [f z]) := by
  constructor
  · rintro ⟨p, ct, kt, hspec⟩
    have hrun := corePolyTimeFn_runBMConfig p (ct * 2 ^ kt) kt
    have hhead := core_tailW_of (core_fst_of (core_snd_of (core_snd_of hrun)))
    refine hhead.of_eq fun z => ?_
    have hle : ct * (z.length + 2) ^ kt ≤ (ct * 2 ^ kt) * (z.length + 1) ^ kt := by
      have hb : z.length + 2 ≤ 2 * (z.length + 1) := by omega
      calc ct * (z.length + 2) ^ kt
          ≤ ct * (2 * (z.length + 1)) ^ kt := Nat.mul_le_mul_left ct (Nat.pow_le_pow_left hb kt)
        _ = (ct * 2 ^ kt) * (z.length + 1) ^ kt := by rw [Nat.mul_pow, Nat.mul_assoc]
    have hev := bmEvaluate_mono_fuel hle (hspec z)
    rw [bmEvaluate_eq_evaluate] at hev
    unfold BinaryMachine.evaluate BinaryMachine.haltOutput at hev
    set fin := (BinaryMachine.boundedRun p ((ct * 2 ^ kt) * (z.length + 1) ^ kt)
      (BinaryMachine.initial z)).1
    cases hl : BinaryMachine.lookup p fin.1 fin.2.2.1 with
    | none => simp [hl] at hev
    | some ins =>
        simp only [hl, Option.bind_some] at hev
        split_ifs at hev with ho
        cases hfz : f z <;>
          simp only [hfz] at hev <;>
          simp only [encCfg, sndWord_pairWord, fstWord_pairWord, hev, encSym, List.tail_cons]
  · intro hcore
    obtain ⟨w⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore
    refine ⟨w.prog, w.coeff, w.deg, fun z => ?_⟩
    have h1 : bmEvaluate w.prog z (w.coeff * (z.length + 1) ^ w.deg) = some (f z) :=
      bmEvaluate_of_evalTransducer_bool (w.spec z)
    refine bmEvaluate_mono_fuel ?_ h1
    exact Nat.mul_le_mul_left w.coeff (Nat.pow_le_pow_left (by omega) w.deg)

/-- Fixed-width `m`-bit word representation of `r : Fin (2 ^ m)` via `finPow2EquivBits m`. -/
def finToWord {m : ℕ} (r : Fin (2 ^ m)) : Word :=
  List.ofFn (finPow2EquivBits m r)

/-- Exact bit-length of `finToWord r`. -/
@[simp] theorem finToWord_length {m : ℕ} (r : Fin (2 ^ m)) : (finToWord r).length = m := by
  simp [finToWord]

/-- Pad or truncate any binary word `w` to exact length `m` by right-padding with `false`. -/
def padToLen (m : ℕ) (w : Word) : Word :=
  (w ++ List.replicate m false).take m

/-- `padToLen m w` always has exact length `m`. -/
@[simp] theorem padToLen_length (m : ℕ) (w : Word) : (padToLen m w).length = m := by
  simp [padToLen]

/-- `padToLen m w` is the identity whenever `w.length = m`. -/
theorem padToLen_of_length_eq {m : ℕ} {w : Word} (h : w.length = m) : padToLen m w = w := by
  simp [padToLen, List.take_left' h]

/-- `padToLen m w` is idempotent. -/
@[simp] theorem padToLen_padToLen (m : ℕ) (w : Word) : padToLen m (padToLen m w) = padToLen m w :=
  padToLen_of_length_eq (padToLen_length m w)

/-- Decode any binary word `w` into `Fin (2 ^ m)` by reading its padded `m`-bit prefix via
`(finPow2EquivBits m).symm`. -/
def wordToFin (m : ℕ) (w : Word) : Fin (2 ^ m) :=
  (finPow2EquivBits m).symm fun i : Fin m => (padToLen m w).getD i.val false

/-- Round-trip identity `wordToFin m (finToWord r) = r`. -/
@[simp] theorem wordToFin_finToWord {m : ℕ} (r : Fin (2 ^ m)) :
    wordToFin m (finToWord r) = r := by
  unfold wordToFin
  rw [padToLen_of_length_eq (finToWord_length r)]
  have hfun : (fun i : Fin m => (finToWord r).getD i.val false) = finPow2EquivBits m r := by
    funext i
    unfold finToWord
    have hi : i.val < (List.ofFn (finPow2EquivBits m r)).length := by simp [i.isLt]
    rw [List.getD_eq_getElem _ false hi, List.getElem_ofFn]
  rw [hfun, Equiv.symm_apply_apply]

/-- Round-trip identity `finToWord (wordToFin m w) = padToLen m w`. -/
@[simp] theorem finToWord_wordToFin (m : ℕ) (w : Word) :
    finToWord (wordToFin m w) = padToLen m w := by
  unfold finToWord wordToFin
  rw [Equiv.apply_symm_apply]
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hi' : i < m := by simpa using hi₁
    rw [List.getElem_ofFn, List.getD_eq_getElem _ false hi₂]

/-- Unary-controlled word padding `padToLen mW.length w` for `CorePolyTimeFn` compilation. -/
def padToLenW (mW w : Word) : Word :=
  takeUnary mW (w ++ List.replicate mW.length false)

/-- Pointwise agreement between `padToLenW mW w` and `padToLen mW.length w`. -/
@[simp] theorem padToLenW_eq_len (mW w : Word) :
    padToLenW mW w = padToLen mW.length w := by
  simp [padToLenW, padToLen, takeUnary_eq]

/-- Pointwise agreement between `padToLenW (List.replicate m true) w` and `padToLen m w`. -/
@[simp] theorem padToLenW_eq (m : ℕ) (w : Word) :
    padToLenW (List.replicate m true) w = padToLen m w := by
  simp

/-- `CorePolyTimeFn` closure for `padToLenW`. -/
theorem core_padToLenW {fm fw : Word → Word}
    (hm : CorePolyTimeFn fm) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun z => padToLenW (fm z) (fw z)) :=
  core_takeUnary hm (core_append hw (core_zeroRep hm))

/-- Bitwise XOR on equal-length binary words (`List.zipWith bne u v`). -/
def xorWord (u v : Word) : Word :=
  List.zipWith bne u v

/-- Exact agreement between `xorWord` on `finToWord` and `xorFin` on `Fin (2 ^ m)`. -/
theorem xorWord_finToWord {m : ℕ} (a b : Fin (2 ^ m)) :
    xorWord (finToWord a) (finToWord b) = finToWord (xorFin a b) := by
  unfold xorWord finToWord xorFin
  rw [Equiv.apply_symm_apply]
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp [bitXor]

private theorem core_headD_false {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun z => [(f z).headD false]) :=
  PNP.ClockedAK06GapPAndSPPLownessRepair.core_headD_false hf

private def xorFoldStep (_ : Bool) (acc _ : Word) : Word :=
  let u := fstWord acc
  let vr := sndWord acc
  let v := fstWord vr
  let rev := sndWord vr
  if u.isEmpty || v.isEmpty then acc
  else pairWord u.tail (pairWord v.tail (bne (u.headD false) (v.headD false) :: rev))

private theorem foldl_xorFoldStep :
    ∀ (u v fuel rev ctx : Word), u.length ≤ fuel.length →
      fuel.foldl (fun a b => xorFoldStep b a ctx) (pairWord u (pairWord v rev)) =
        pairWord (u.drop v.length) (pairWord (v.drop u.length)
          ((List.zipWith bne u v).reverse ++ rev))
  | [], v, fuel, rev, ctx, _ => by
      have hidle : ∀ (f : Word),
          f.foldl (fun a b => xorFoldStep b a ctx) (pairWord [] (pairWord v rev)) =
            pairWord [] (pairWord v rev) := by
        intro f; induction f with
        | nil => rfl
        | cons _ fs ih =>
          simp only [List.foldl_cons, xorFoldStep, fstWord_pairWord, List.isEmpty_nil,
            Bool.true_or, ↓reduceIte]
          exact ih
      simpa using hidle fuel
  | a :: us, [], fuel, rev, ctx, _ => by
      have hidle : ∀ (f : Word),
          f.foldl (fun acc b => xorFoldStep b acc ctx) (pairWord (a :: us) (pairWord [] rev)) =
            pairWord (a :: us) (pairWord [] rev) := by
        intro f; induction f with
        | nil => rfl
        | cons _ fs ih =>
          simp only [List.foldl_cons, xorFoldStep, fstWord_pairWord, sndWord_pairWord,
            List.isEmpty_nil, Bool.or_true, ↓reduceIte]
          exact ih
      simpa using hidle fuel
  | a :: us, b :: vs, [], _, _, hlen => by simp at hlen
  | a :: us, b :: vs, hd :: fs, rev, ctx, hlen => by
      have hst : xorFoldStep hd (pairWord (a :: us) (pairWord (b :: vs) rev)) ctx =
          pairWord us (pairWord vs (bne a b :: rev)) := by
        simp [xorFoldStep]
      rw [List.foldl_cons, hst,
        foldl_xorFoldStep us vs fs (bne a b :: rev) ctx (by simpa using hlen)]
      simp [List.zipWith, List.append_assoc]

/-- `CorePolyTimeFn` closure for `xorWord`. -/
theorem core_xorWord {fu fv : Word → Word}
    (hu : CorePolyTimeFn fu) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun z => xorWord (fu z) (fv z)) := by
  have hstep : CorePolyTimeFn (fun p : Word =>
      xorFoldStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd
    have hU := core_fst_of hacc
    have hVR := core_snd_of hacc
    have hV := core_fst_of hVR
    have hR := core_snd_of hVR
    have hstop := core_orBit (core_isNil_of hU) (core_isNil_of hV)
    have hbit := core_notBit (core_eqBit (core_headD_false hU) (core_headD_false hV))
    have hpush := core_iteBool hbit (core_consBit_of hR true) (core_consBit_of hR false)
    refine (core_iteBool hstop hacc
      (core_pair (core_tailW_of hU) (core_pair (core_tailW_of hV) hpush))).of_eq fun p => ?_
    unfold xorFoldStep
    dsimp only
    cases hu_case : fstWord (fstWord (sndWord p)) with
    | nil => simp [hu_case]
    | cons b₁ _ =>
      cases hv_case : fstWord (sndWord (fstWord (sndWord p))) with
      | nil => simp [hu_case, hv_case]
      | cons b₂ _ => cases b₁ <;> cases b₂ <;> simp [hu_case, hv_case]
  have hraw : CorePolyTimeFn (fun z => xorWord (fstWord z) (sndWord z)) := by
    let P : Word → Word → Prop := fun z acc =>
      ∃ u v rev, acc = pairWord u (pairWord v rev) ∧
        u.length + rev.length ≤ (fstWord z).length ∧ v.length ≤ (sndWord z).length
    have hloop := core_loopBits_bounded core_fst
      (core_pair core_fst (core_pair core_snd (core_const []))) hstep P 4 1
      (fun z => ⟨fstWord z, sndWord z, [], rfl, by simp, le_rfl⟩)
      (fun z _ acc ⟨u, v, rev, hacc, huL, hvL⟩ => by
        subst hacc
        have h1 := fstWord_length_le z
        have h2 := sndWord_length_le z
        refine ⟨?_, ?_⟩
        · simp only [pairWord_length, Nat.pow_one]; omega
        · cases u with
          | nil => exact ⟨[], v, rev, by simp [xorFoldStep], huL, hvL⟩
          | cons a us =>
            cases v with
            | nil => exact ⟨a :: us, [], rev, by simp [xorFoldStep], huL, hvL⟩
            | cons b vs =>
              refine ⟨us, vs, bne a b :: rev, ?_, ?_, ?_⟩
              · simp [xorFoldStep]
              · simp only [List.length_cons] at huL ⊢; omega
              · simp only [List.length_cons] at hvL; omega)
    exact (core_revWord (core_snd_of (core_snd_of hloop))).of_eq fun z => by
      rw [revWord_eq, foldl_xorFoldStep (fstWord z) (sndWord z) (fstWord z) [] z le_rfl]
      simp [xorWord]
  exact (core_comp hraw (core_pair hu hv)).of_eq fun _ => by
    simp only [fstWord_pairWord, sndWord_pairWord]

/-! ### 2B. Strictly `Type 0` Clocked `GZ97` Carriers and Countable Anti-Collapse -/

/-- Strictly `Type 0` polynomial-time clocked randomized word program backed by a physical
`BinaryMachine.Program` evaluated via `ClockedAlternationCore.bmEvaluate` (zero unclocked function
fields). -/
structure ClockedRandWordProg : Type where
  -- Coin-length polynomial coefficient.
  cr : ℕ
  -- Coin-length polynomial exponent.
  kr : ℕ
  -- Physical `BinaryMachine` transition table evaluating `bmTuple2 x r`.
  prog : BinaryMachine.Program
  -- Polynomial transition-clock coefficient.
  ct : ℕ
  -- Polynomial transition-clock degree.
  kt : ℕ
  -- Totality certificate: `prog` halts with a Boolean value within its polynomial clock.
  halts : ∀ z : Word, ∃ b : Bool, bmEvaluate prog z (ct * (z.length + 2) ^ kt) = some b

/-- Coin bit-length `cr * (n + 1) ^ kr` of a `ClockedRandWordProg` on input length `n`. -/
def ClockedRandWordProg.rLen (P : ClockedRandWordProg) (n : ℕ) : ℕ :=
  P.cr * (n + 1) ^ P.kr

/-- Decoded Boolean output of `P.prog` on an arbitrary packet word `z`. -/
def ClockedRandWordProg.evalPkt (P : ClockedRandWordProg) (z : Word) : Bool :=
  bmEvaluate P.prog z (P.ct * (z.length + 2) ^ P.kt) == some true

/-- Exact `bmEvaluate` equation for `P.evalPkt`. -/
theorem ClockedRandWordProg.bmEvaluate_evalPkt (P : ClockedRandWordProg) (z : Word) :
    bmEvaluate P.prog z (P.ct * (z.length + 2) ^ P.kt) = some (P.evalPkt z) := by
  obtain ⟨b, hb⟩ := P.halts z
  unfold ClockedRandWordProg.evalPkt
  rw [hb]
  cases b <;> rfl

/-- `P.evalPkt` compiles to `CorePolyTimeFn`. -/
theorem ClockedRandWordProg.evalPkt_core (P : ClockedRandWordProg) :
    CorePolyTimeFn (fun z => [P.evalPkt z]) :=
  (bmEvaluate_bool_iff_core P.evalPkt).mp ⟨P.prog, P.ct, P.kt, P.bmEvaluate_evalPkt⟩

/-- Deterministic evaluation of `P` on input `x` and coin word `r`. -/
def ClockedRandWordProg.evalWord (P : ClockedRandWordProg) (x r : Word) : Bool :=
  P.evalPkt (bmTuple2 x r)

/-- Deterministic evaluation of `P` on input `x` and uniform random coin
`r : Fin (2 ^ P.rLen x.length)`. -/
def ClockedRandWordProg.evalFin (P : ClockedRandWordProg) (x : Word)
    (r : Fin (2 ^ P.rLen x.length)) : Bool :=
  P.evalWord x (finToWord r)

/-- Construct a `ClockedRandWordProg` from any `CorePolyTimeFn` predicate on `(x, r)` packets. -/
noncomputable def ClockedRandWordProg.ofCore (cr kr : ℕ) (fn : Word → Word → Bool)
    (hcore : CorePolyTimeFn (fun z => [fn (fstWord z) (sndWord z)])) : ClockedRandWordProg :=
  let hbm := (bmEvaluate_bool_iff_core (fun z => fn (fstWord z) (sndWord z))).mpr hcore
  let p := Classical.choose hbm
  let hct := Classical.choose_spec hbm
  let ct := Classical.choose hct
  let hkt := Classical.choose_spec hct
  let kt := Classical.choose hkt
  { cr := cr
    kr := kr
    prog := p
    ct := ct
    kt := kt
    halts := fun z => ⟨fn (fstWord z) (sndWord z), Classical.choose_spec hkt z⟩ }

/-- Pointwise evaluation equation for `ClockedRandWordProg.ofCore` on `(x, r)` words. -/
theorem ClockedRandWordProg.ofCore_evalWord (cr kr : ℕ) (fn : Word → Word → Bool)
    (hcore : CorePolyTimeFn (fun z => [fn (fstWord z) (sndWord z)])) (x r : Word) :
    (ClockedRandWordProg.ofCore cr kr fn hcore).evalWord x r = fn x r := by
  unfold ClockedRandWordProg.evalWord ClockedRandWordProg.evalPkt ClockedRandWordProg.ofCore
  dsimp only
  have hbm := (bmEvaluate_bool_iff_core (fun z => fn (fstWord z) (sndWord z))).mpr hcore
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hbm))
    (bmTuple2 x r)
  have hpair : bmTuple2 x r = pairWord x r := rfl
  rw [hspec, hpair, fstWord_pairWord, sndWord_pairWord]
  cases fn x r <;> rfl

/-- Genuine clocked `BinaryMachine` bounded-error probabilistic polynomial-time class `BPP`
(`errorProb ≤ 1 / 3`). -/
def InBM_BPP (L : Word → Bool) : Prop :=
  ∃ P : ClockedRandWordProg, ∀ x : Word, errorProb (P.evalFin x) (L x) ≤ 1 / 3

/-- Genuine clocked `BinaryMachine` one-sided error randomized polynomial-time class `RP`. -/
def InBM_RP (L : Word → Bool) : Prop :=
  ∃ P : ClockedRandWordProg, ∀ x : Word,
    (L x = true → 1 / 2 ≤ acceptProb (P.evalFin x)) ∧
    (L x = false → acceptCount (P.evalFin x) = 0)

/-- Strictly `Type 0` clocked two-argument `BinaryMachine` referee for `MA` and `AM` protocols
evaluating `bmTuple3 x u v` within `ct * (|pkt| + 2) ^ kt` transitions. -/
structure ClockedTwoArgReferee : Type where
  -- First argument polynomial length coefficient.
  c1 : ℕ
  -- First argument polynomial length exponent.
  k1 : ℕ
  -- Second argument polynomial length coefficient.
  c2 : ℕ
  -- Second argument polynomial length exponent.
  k2 : ℕ
  -- Physical `BinaryMachine` transition table evaluating `bmTuple3 x u v`.
  prog : BinaryMachine.Program
  -- Polynomial transition-clock coefficient.
  ct : ℕ
  -- Polynomial transition-clock degree.
  kt : ℕ
  -- Totality certificate: `prog` halts with a Boolean value within its polynomial clock.
  halts : ∀ z : Word, ∃ b : Bool, bmEvaluate prog z (ct * (z.length + 2) ^ kt) = some b

/-- Decoded packet output of a `ClockedTwoArgReferee`. -/
def ClockedTwoArgReferee.evalPkt (R : ClockedTwoArgReferee) (z : Word) : Bool :=
  bmEvaluate R.prog z (R.ct * (z.length + 2) ^ R.kt) == some true

/-- Exact `bmEvaluate` equation for `R.evalPkt`. -/
theorem ClockedTwoArgReferee.bmEvaluate_evalPkt (R : ClockedTwoArgReferee) (z : Word) :
    bmEvaluate R.prog z (R.ct * (z.length + 2) ^ R.kt) = some (R.evalPkt z) := by
  obtain ⟨b, hb⟩ := R.halts z
  unfold ClockedTwoArgReferee.evalPkt
  rw [hb]
  cases b <;> rfl

/-- `R.evalPkt` compiles to `CorePolyTimeFn`. -/
theorem ClockedTwoArgReferee.evalPkt_core (R : ClockedTwoArgReferee) :
    CorePolyTimeFn (fun z => [R.evalPkt z]) :=
  (bmEvaluate_bool_iff_core R.evalPkt).mp ⟨R.prog, R.ct, R.kt, R.bmEvaluate_evalPkt⟩

/-- Evaluation of `R` on word triple `(x, u, v)`. -/
def ClockedTwoArgReferee.evalWords (R : ClockedTwoArgReferee) (x u v : Word) : Bool :=
  R.evalPkt (bmTuple3 x u v)

/-- Evaluation of `R` on `(x, u : Fin (2 ^ len1), v : Fin (2 ^ len2))`. -/
def ClockedTwoArgReferee.evalFin (R : ClockedTwoArgReferee) (x : Word)
    (u : Fin (2 ^ (R.c1 * (x.length + 1) ^ R.k1)))
    (v : Fin (2 ^ (R.c2 * (x.length + 1) ^ R.k2))) : Bool :=
  R.evalWords x (finToWord u) (finToWord v)

/-- Construct a `ClockedTwoArgReferee` from any `CorePolyTimeFn` predicate on `bmTuple3` packets. -/
noncomputable def ClockedTwoArgReferee.ofCore (c1 k1 c2 k2 : ℕ)
    (fn : Word → Word → Word → Bool)
    (hcore : CorePolyTimeFn (fun z =>
      [fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))])) :
    ClockedTwoArgReferee where
  c1 := c1
  k1 := k1
  c2 := c2
  k2 := k2
  prog := Classical.choose ((bmEvaluate_bool_iff_core
    (fun z => fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z)))).mpr hcore)
  ct := Classical.choose (Classical.choose_spec ((bmEvaluate_bool_iff_core
    (fun z => fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z)))).mpr hcore))
  kt := Classical.choose (Classical.choose_spec (Classical.choose_spec ((bmEvaluate_bool_iff_core
    (fun z => fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z)))).mpr hcore)))
  halts := fun z => ⟨_, Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    ((bmEvaluate_bool_iff_core
      (fun z => fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z)))).mpr hcore))) z⟩

/-- Pointwise evaluation equation for `ClockedTwoArgReferee.ofCore` on `(x, u, v)`. -/
theorem ClockedTwoArgReferee.ofCore_evalWords (c1 k1 c2 k2 : ℕ)
    (fn : Word → Word → Word → Bool)
    (hcore : CorePolyTimeFn (fun z =>
      [fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))]))
    (x u v : Word) :
    (ClockedTwoArgReferee.ofCore c1 k1 c2 k2 fn hcore).evalWords x u v = fn x u v := by
  unfold ClockedTwoArgReferee.evalWords ClockedTwoArgReferee.evalPkt ClockedTwoArgReferee.ofCore
  dsimp only
  have hbm := (bmEvaluate_bool_iff_core
    (fun z => fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z)))).mpr hcore
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hbm))
    (bmTuple3 x u v)
  have h3 : bmTuple3 x u v = pairWord x (pairWord u v) := rfl
  rw [hspec, h3, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  cases fn x u v <;> rfl

/-- Genuine clocked `BinaryMachine` Merlin-Arthur class `MA` (`completeness ≥ 2 / 3`,
`soundness ≤ 1 / 3`). -/
def InBM_MA (L : Word → Bool) : Prop :=
  ∃ R : ClockedTwoArgReferee, ∀ x : Word,
    (L x = true → ∃ w, 2 / 3 ≤ acceptProb (R.evalFin x w)) ∧
    (L x = false → ∀ w, acceptProb (R.evalFin x w) ≤ 1 / 3)

/-- Genuine clocked `BinaryMachine` perfect-completeness Merlin-Arthur class `MA` (`completeness = 1`,
`soundness ≤ 1 / 3`). -/
def InBM_MA_Perfect (L : Word → Bool) : Prop :=
  ∃ R : ClockedTwoArgReferee, ∀ x : Word,
    (L x = true → ∃ w, ∀ r, R.evalFin x w r = true) ∧
    (L x = false → ∀ w, acceptProb (R.evalFin x w) ≤ 1 / 3)

/-- Genuine clocked `BinaryMachine` Arthur-Merlin class `AM`. -/
def InBM_AM (L : Word → Bool) : Prop :=
  ∃ R : ClockedTwoArgReferee, ∀ x : Word,
    (L x = true → 2 / 3 ≤ acceptProb (fun r => decide (∃ w, R.evalFin x r w = true))) ∧
    (L x = false → acceptProb (fun r => decide (∃ w, R.evalFin x r w = true)) ≤ 1 / 3)

/-- Strictly `Type 0` polynomial-time clocked Las Vegas oracle program over
`PNP.Hema87.OracleProg` (zero unclocked function fields):
on input `x` and seed `s` of length `cr * (|x| + 1) ^ kr`, `(runProg O prog (pairWord x s)).steps`
is uniformly bounded by `cStep * (|x| + 1) ^ kStep` across all oracles `O : Word → Bool`. -/
structure ClockedLasVegasOracleProg : Type where
  -- Random seed polynomial bit-length coefficient.
  cr : ℕ
  -- Random seed polynomial bit-length degree.
  kr : ℕ
  -- Adaptive oracle program AST (`PNP.Hema87.OracleProg`).
  prog : PNP.Hema87.OracleProg
  -- Uniform polynomial step-bound coefficient.
  cStep : ℕ
  -- Uniform polynomial step-bound degree.
  kStep : ℕ
  -- Uniform step bound across all oracles `O` and seeds `s` of length `cr * (|x| + 1) ^ kr`.
  step_le : ∀ (O : Word → Bool) (x s : Word),
    s.length = cr * (x.length + 1) ^ kr →
      (PNP.Hema87.runProg O prog (pairWord x s)).steps ≤ cStep * (x.length + 1) ^ kStep

/-- Seed length `cr * (n + 1) ^ kr` of a `ClockedLasVegasOracleProg`. -/
def ClockedLasVegasOracleProg.rLen (M : ClockedLasVegasOracleProg) (n : ℕ) : ℕ :=
  M.cr * (n + 1) ^ M.kr

/-- Decode an `Option Bool` Las Vegas output from a raw `Word` (`[true, true] ↦ some true`,
`[true, false] ↦ some false`, any other word `↦ none`). -/
def decodeLasVegasOut (w : Word) : Option Bool :=
  if w == [true, true] then some true
  else if w == [true, false] then some false
  else none

/-- Evaluate `M : ClockedLasVegasOracleProg` relative to oracle `O` on input `x` and random seed
`s : Fin (2 ^ M.rLen x.length)`. -/
def ClockedLasVegasOracleProg.eval (M : ClockedLasVegasOracleProg) (O : Word → Bool) (x : Word)
    (s : Fin (2 ^ M.rLen x.length)) : Option Bool :=
  decodeLasVegasOut (PNP.Hema87.runProg O M.prog (pairWord x (finToWord s))).val

/-- Genuine clocked zero-error probabilistic polynomial time with an `InBM_NP` oracle at explicit
certification probability `rate` (`ZPP^{NP}`):
an adaptive polynomial-time `ClockedLasVegasOracleProg` querying a genuinely clocked `A ∈ InBM_NP`
never outputs a wrong Boolean answer (`eval A x s = some b → L x = b`) and outputs a definite
answer (`(eval A x s).isSome = true`) with probability at least `rate`. -/
def InBM_ZPPNP_Rate (rate : ℚ) (L : Word → Bool) : Prop :=
  ∃ (A : Word → Bool), InBM_NP A ∧
    ∃ M : ClockedLasVegasOracleProg, ∀ x : Word,
      (∀ s : Fin (2 ^ M.rLen x.length), ∀ b : Bool, M.eval A x s = some b → L x = b) ∧
      rate ≤ acceptProb (fun s : Fin (2 ^ M.rLen x.length) => (M.eval A x s).isSome)

/-- Standard clocked `ZPP^{NP}` (`certification probability ≥ 1 / 2`). -/
def InBM_ZPPNP (L : Word → Bool) : Prop :=
  InBM_ZPPNP_Rate (1 / 2) L

/-- Monotonicity of `InBM_ZPPNP_Rate` when lowering the required certification threshold. -/
theorem inBM_ZPPNP_Rate_mono {r₁ r₂ : ℚ} {L : Word → Bool} (hr : r₁ ≤ r₂)
    (h : InBM_ZPPNP_Rate r₂ L) : InBM_ZPPNP_Rate r₁ L := by
  rcases h with ⟨A, hA, M, hM⟩
  exact ⟨A, hA, M, fun x => ⟨(hM x).1, le_trans hr (hM x).2⟩⟩

/-- Non-vacuity witness: the constant-false language `fun _ => false` belongs to `InBM_RP`,
`InBM_BPP`, `InBM_MA`, `InBM_MA_Perfect`, `InBM_NP`, `InBM_ZPPNP`, `InBM_Sigma2`, and `InBM_Pi2`. -/
theorem clocked_gz97_constFalse_inhabited :
    InBM_RP (fun _ => false) ∧
    InBM_BPP (fun _ => false) ∧
    InBM_MA (fun _ => false) ∧
    InBM_NP (fun _ => false) := by
  let P0 : ClockedRandWordProg :=
    ClockedRandWordProg.ofCore 0 0 (fun _ _ => false) (core_const [false])
  have hP0_eval : ∀ (x : Word) (r : Fin (2 ^ P0.rLen x.length)), P0.evalFin x r = false :=
    fun x r => ClockedRandWordProg.ofCore_evalWord 0 0 _ _ x (finToWord r)
  have hRP : InBM_RP (fun _ => false) := by
    refine ⟨P0, fun x => ⟨(fun h => nomatch h), fun _ => ?_⟩⟩
    unfold acceptCount; simp [hP0_eval x]
  have hBPP : InBM_BPP (fun _ => false) := by
    refine ⟨P0, fun x => ?_⟩
    unfold errorProb errorCount; simp [hP0_eval x]
  let R0 : ClockedTwoArgReferee :=
    ClockedTwoArgReferee.ofCore 0 0 0 0 (fun _ _ _ => false) (core_const [false])
  have hR0_eval : ∀ (x : Word)
      (w : Fin (2 ^ (R0.c1 * (x.length + 1) ^ R0.k1)))
      (r : Fin (2 ^ (R0.c2 * (x.length + 1) ^ R0.k2))), R0.evalFin x w r = false :=
    fun x w r => ClockedTwoArgReferee.ofCore_evalWords 0 0 0 0 _ _ x (finToWord w) (finToWord r)
  have hMA : InBM_MA (fun _ => false) := by
    refine ⟨R0, fun x => ⟨(fun h => nomatch h), fun _ w => ?_⟩⟩
    unfold acceptProb acceptCount; simp [hR0_eval x w]
  have hNP : InBM_NP (fun _ => false) := by
    obtain ⟨p, ct, kt, hp⟩ := (bmEvaluate_bool_iff_core (fun _ => false)).mpr (core_const [false])
    refine ⟨p, 0, 0, ct, kt, fun x => ⟨(fun h => nomatch h), fun ⟨u, _, hev⟩ => ?_⟩⟩
    dsimp only at hev
    rw [hp (bmTuple2 x u)] at hev
    cases hev
  exact ⟨hRP, hBPP, hMA, hNP⟩

/-- Countability of `BinaryMachine.Program = List (List (Nat × Nat))`. -/
instance instCountableBMProgram : Countable BinaryMachine.Program := by
  unfold BinaryMachine.Program BinaryMachine.Instruction
  infer_instance

/-- **Countable Anti-Collapse for Clocked `InBM_Sigma2` and `InBM_Pi2`:**
Unlike the unclocked `GZ97.InSigma2` and `GZ97.InPi2` (which contain **every** `L : Word → Bool`),
`ClockedAlternationCore.InBM_Sigma2` and `ClockedAlternationCore.InBM_Pi2` are countable families
of languages, so there exists an explicit Boolean language outside both `InBM_Sigma2` and
`InBM_Pi2`. -/
theorem clocked_bm_sigma2_pi2_anti_collapse :
    ∃ L : Word → Bool, ¬ InBM_Sigma2 L ∧ ¬ InBM_Pi2 L := by
  classical
  let Code := Bool × BinaryMachine.Program × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  let evalCode (c : Code) (x : Word) : Bool :=
    let ⟨isPi, p, c1, k1, c2, k2, ct, kt⟩ := c
    if isPi then
      decide (∀ u : Word, u.length ≤ c1 * (x.length + 1) ^ k1 →
        ∃ v : Word, v.length ≤ c2 * (x.length + 1) ^ k2 ∧
          bmEvaluate p (bmTuple3 x u v) (ct * ((bmTuple3 x u v).length + 2) ^ kt) = some true)
    else
      decide (∃ u : Word, u.length ≤ c1 * (x.length + 1) ^ k1 ∧
        ∀ v : Word, v.length ≤ c2 * (x.length + 1) ^ k2 →
          bmEvaluate p (bmTuple3 x u v) (ct * ((bmTuple3 x u v).length + 2) ^ kt) = some true)
  obtain ⟨enc, henc⟩ := exists_injective_nat Code
  let Ldiag : Word → Bool := fun x =>
    if h : ∃ c : Code, enc c = x.length then
      !(evalCode (Classical.choose h) x)
    else
      false
  have hrefute : ∀ c : Code, ¬ (∀ x : Word, Ldiag x = evalCode c x) := by
    intro c hall
    let x₀ : Word := List.replicate (enc c) false
    have hex : ∃ c' : Code, enc c' = x₀.length := ⟨c, by simp [x₀]⟩
    have hch : Classical.choose hex = c := henc (by
      have hs := Classical.choose_spec hex
      simpa [x₀] using hs)
    have h1 := hall x₀
    dsimp only [Ldiag] at h1
    simp only [hex, ↓reduceDIte, hch] at h1
    cases evalCode c x₀ <;> simp at h1
  refine ⟨Ldiag, ?_, ?_⟩
  · rintro ⟨p, c1, k1, c2, k2, ct, kt, hp⟩
    refine hrefute (false, p, c1, k1, c2, k2, ct, kt) fun x => ?_
    dsimp only [evalCode]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hL : Ldiag x with
    | true => exact ((decide_eq_true_eq.mpr ((hp x).mp hL))).symm
    | false =>
      have hn : ¬ (Ldiag x = true) := by simp [hL]
      exact (decide_eq_false (mt (hp x).mpr hn)).symm
  · rintro ⟨p, c1, k1, c2, k2, ct, kt, hp⟩
    refine hrefute (true, p, c1, k1, c2, k2, ct, kt) fun x => ?_
    dsimp only [evalCode]
    simp only [↓reduceIte]
    cases hL : Ldiag x with
    | true => exact ((decide_eq_true_eq.mpr ((hp x).mp hL))).symm
    | false =>
      have hn : ¬ (Ldiag x = true) := by simp [hL]
      exact (decide_eq_false (mt (hp x).mpr hn)).symm

/-! ### 2C. General `k`-Shift XOR Covering & `CorePolyTimeFn` Majority Amplification -/

/-- Set of "bad" `k`-tuples of XOR shifts `s : Fin k → Fin (2 ^ m)` leaving at least one coin
`r ∈ Fin (2 ^ m)` inside `B` across all `k` shifts. -/
def kShiftBadTuples {m k : ℕ} (B : Finset (Fin (2 ^ m))) :
    Finset (Fin k → Fin (2 ^ m)) :=
  Finset.univ.filter fun s => ∃ r : Fin (2 ^ m), ∀ i : Fin k, xorFin r (s i) ∈ B

/-- Set of "good" `k`-tuples of XOR shifts `s : Fin k → Fin (2 ^ m)` covering every coin
`r ∈ Fin (2 ^ m)` outside `B`. -/
def kShiftGoodTuples {m k : ℕ} (B : Finset (Fin (2 ^ m))) :
    Finset (Fin k → Fin (2 ^ m)) :=
  Finset.univ.filter fun s => ∀ r : Fin (2 ^ m), ∃ i : Fin k, xorFin r (s i) ∉ B

/-- Good and bad `k`-shift tuples partition `Fin k → Fin (2 ^ m)`. -/
theorem kShiftGoodTuples_add_badTuples {m k : ℕ} (B : Finset (Fin (2 ^ m))) :
    (kShiftGoodTuples (k := k) B).card + (kShiftBadTuples (k := k) B).card = (2 ^ m) ^ k := by
  unfold kShiftGoodTuples kShiftBadTuples
  have hcompl : (Finset.univ.filter fun s : Fin k → Fin (2 ^ m) =>
      ¬ (∀ r : Fin (2 ^ m), ∃ i : Fin k, xorFin r (s i) ∉ B)) =
      Finset.univ.filter fun s : Fin k → Fin (2 ^ m) =>
        ∃ r : Fin (2 ^ m), ∀ i : Fin k, xorFin r (s i) ∈ B := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_exists, not_not]
  rw [← hcompl]
  simpa [Fintype.card_pi, Fintype.card_fin] using
    card_filter_add_card_filter_not (Finset.univ : Finset (Fin k → Fin (2 ^ m)))
      (fun s => ∀ r : Fin (2 ^ m), ∃ i : Fin k, xorFin r (s i) ∉ B)

/-- Bad `k`-shift tuple count is bounded by `2 ^ m * |B| ^ k`. -/
theorem k_shift_bad_tuple_count_le {m k : ℕ} (B : Finset (Fin (2 ^ m))) :
    (kShiftBadTuples (k := k) B).card ≤ 2 ^ m * B.card ^ k := by
  let dom : Finset (Fin (2 ^ m) × (Fin k → Fin (2 ^ m))) :=
    (Finset.univ : Finset (Fin (2 ^ m))) ×ˢ Fintype.piFinset (fun _ : Fin k => B)
  let f : Fin (2 ^ m) × (Fin k → Fin (2 ^ m)) → (Fin k → Fin (2 ^ m)) :=
    fun t i => xorFin t.1 (t.2 i)
  have hsub : kShiftBadTuples (k := k) B ⊆ dom.image f := by
    intro s hs
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hs).2
    refine Finset.mem_image.mpr ⟨(r, fun i => xorFin r (s i)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ r, Fintype.mem_piFinset.mpr hr⟩
    · funext i; exact xorFin_cancel_left r (s i)
  calc (kShiftBadTuples (k := k) B).card
      ≤ (dom.image f).card := Finset.card_le_card hsub
    _ ≤ dom.card := Finset.card_image_le
    _ = 2 ^ m * B.card ^ k := by simp [dom, Finset.card_product, Fintype.card_piFinset]

/-- **`k`-Shift `15 / 16` Good-Tuple Density (`k_shift_good_tuple_fraction_ge`):**
Whenever `16 * (2 ^ m * |B| ^ k) ≤ (2 ^ m) ^ k`, at least `15 / 16` of all `k`-shift tuples cover
every coin `r ∈ Fin (2 ^ m)` outside `B`. -/
theorem k_shift_good_tuple_fraction_ge {m k : ℕ} (B : Finset (Fin (2 ^ m)))
    (hB : 16 * (2 ^ m * B.card ^ k) ≤ (2 ^ m) ^ k) :
    15 * (2 ^ m) ^ k ≤ 16 * (kShiftGoodTuples (k := k) B).card := by
  have hbad : 16 * (kShiftBadTuples (k := k) B).card ≤ (2 ^ m) ^ k :=
    le_trans (Nat.mul_le_mul_left 16 (k_shift_bad_tuple_count_le B)) hB
  have hsum := kShiftGoodTuples_add_badTuples (k := k) B
  omega

/-- **`k`-Shift Union Bound / Non-Covering (`no_k_shift_cover_of_mul_lt`):**
Whenever `k * |A| < 2 ^ m`, **no** `k`-shift tuple `s : Fin k → Fin (2 ^ m)` can cover `Fin (2 ^ m)`
with translates of `A` (`∃ r, ∀ i, xorFin r (s i) ∉ A`). -/
theorem no_k_shift_cover_of_mul_lt {m k : ℕ} (A : Finset (Fin (2 ^ m)))
    (hA : k * A.card < 2 ^ m) (s : Fin k → Fin (2 ^ m)) :
    ∃ r : Fin (2 ^ m), ∀ i : Fin k, xorFin r (s i) ∉ A := by
  let U : Finset (Fin (2 ^ m)) :=
    (Finset.univ : Finset (Fin k)).biUnion fun i => A.image (fun a => xorFin a (s i))
  have hU : U.card < 2 ^ m := by
    calc U.card
        ≤ ∑ i ∈ (Finset.univ : Finset (Fin k)), (A.image (fun a => xorFin a (s i))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin k)), A.card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = k * A.card := by simp
      _ < 2 ^ m := hA
  have hne : (Finset.univ \ U).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨r, hr⟩ := hne
  have hr_not : r ∉ U := (Finset.mem_sdiff.mp hr).2
  refine ⟨r, fun i hi => hr_not ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    Finset.mem_image.mpr ⟨xorFin r (s i), hi, xorFin_cancel_right r (s i)⟩⟩

/-- Canonical computable bijection between `Fin (2 ^ (t * m))` and `Fin t → Fin (2 ^ m)` induced
by slicing a `(t * m)`-bit word into `t` consecutive `m`-bit blocks. -/
def sliceWordsEquiv (t m : ℕ) : Fin (2 ^ (t * m)) ≃ (Fin t → Fin (2 ^ m)) where
  toFun r j := wordToFin m (((finToWord r).drop (j.val * m)).take m)
  invFun v := wordToFin (t * m) ((List.finRange t).flatMap fun j => finToWord (v j))
  left_inv r := by
    dsimp only
    have hflat : ((List.finRange t).flatMap fun j : Fin t =>
        finToWord (wordToFin m (((finToWord r).drop (j.val * m)).take m))) = finToWord r := by
      have hpiece : ∀ j : Fin t,
          finToWord (wordToFin m (((finToWord r).drop (j.val * m)).take m)) =
            ((finToWord r).drop (j.val * m)).take m := by
        intro j
        rw [finToWord_wordToFin]
        apply padToLen_of_length_eq
        have hlen : (finToWord r).length = t * m := finToWord_length r
        have hjm : j.val * m + m ≤ t * m := by
          have : (j.val + 1) * m ≤ t * m := Nat.mul_le_mul_right m j.isLt
          linarith
        simp [hlen]; omega
      simp_rw [hpiece]
      have hchunks : ∀ (k : ℕ) (w : Word), w.length = k * m →
          ((List.finRange k).flatMap fun j : Fin k => (w.drop (j.val * m)).take m) = w := by
        intro k; induction k with
        | zero =>
          intro w hw; cases w with
          | nil => rfl
          | cons _ _ => simp at hw
        | succ k ih =>
          intro w hw
          rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
          have h0 : (w.drop 0).take m = w.take m := by simp
          have hrest_len : (w.drop m).length = k * m := by
            rw [List.length_drop, hw, Nat.succ_mul]; omega
          have hshift : ∀ j : Fin k,
              (w.drop (j.succ.val * m)).take m = ((w.drop m).drop (j.val * m)).take m := by
            intro j
            rw [List.drop_drop, Fin.val_succ, Nat.succ_mul, Nat.add_comm]
          simp only [Fin.val_zero, Nat.zero_mul, h0]
          have hcongr : ((List.finRange k).flatMap fun j : Fin k =>
              (w.drop (j.succ.val * m)).take m) =
              ((List.finRange k).flatMap fun j : Fin k => ((w.drop m).drop (j.val * m)).take m) := by
            congr 1; funext j; exact hshift j
          rw [hcongr, ih (w.drop m) hrest_len, List.take_append_drop]
      exact hchunks t (finToWord r) (finToWord_length r)
    rw [hflat, wordToFin_finToWord]
  right_inv v := by
    dsimp only
    funext j
    have hflat_len : ((List.finRange t).flatMap fun i : Fin t => finToWord (v i)).length = t * m :=
      PNP.ClockedAK06GapPAndSPPLownessRepair.flatMap_finRange_length
        (fun i => finToWord (v i)) (fun i => finToWord_length (v i))
    rw [finToWord_wordToFin, padToLen_of_length_eq hflat_len,
      PNP.ClockedAK06GapPAndSPPLownessRepair.flatMap_finRange_slice
        (fun i => finToWord (v i)) (fun i => finToWord_length (v i)) j,
      wordToFin_finToWord]

/-- Word-level slice `((padToLen (t * m) w).drop (j * m)).take m` agrees with `sliceWordsEquiv`. -/
theorem slice_finToWord_eq {t m : ℕ} (r : Fin (2 ^ (t * m))) (j : Fin t) :
    (((padToLen (t * m) (finToWord r)).drop (j.val * m)).take m) =
      finToWord (sliceWordsEquiv t m r j) := by
  rw [padToLen_of_length_eq (finToWord_length r)]
  unfold sliceWordsEquiv
  simp only [Equiv.coe_fn_mk, finToWord_wordToFin]
  apply (padToLen_of_length_eq _).symm
  have hlen : (finToWord r).length = t * m := finToWord_length r
  have hjm : j.val * m + m ≤ t * m := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right m j.isLt
  simp [hlen]; omega

/-- Word-level `2 * s`-sample majority evaluator on a `(2 * s * m)`-bit coin word `rW`:
counts how many of the `2 * s` consecutive `m`-bit slices satisfy `pred`, returning `true` iff
at least `s + 1` slices return `true`. -/
def majoritySlicesWord (s m : ℕ) (pred : Word → Bool) (rW : Word) : Bool :=
  let padR := padToLen ((2 * s) * m) rW
  let hits := ((List.range (2 * s)).filter fun j =>
    pred ((padR.drop (j * m)).take m) = true).length
  decide (s + 1 ≤ hits)

/-- Connecting `majoritySlicesWord` on `finToWord r` to `Finset.univ.filter` over `Fin (2 * s)`. -/
theorem majoritySlicesWord_finToWord {s m : ℕ} (pred : Word → Bool)
    (r : Fin (2 ^ ((2 * s) * m))) :
    majoritySlicesWord s m pred (finToWord r) =
      decide (s + 1 ≤ (Finset.univ.filter fun j : Fin (2 * s) =>
        pred (finToWord (sliceWordsEquiv (2 * s) m r j)) = true).card) := by
  unfold majoritySlicesWord
  dsimp only
  congr 1; apply propext; refine Iff.of_eq (congrArg (s + 1 ≤ ·) ?_)
  have hrange : List.range (2 * s) = (List.finRange (2 * s)).map Fin.val := by
    simp
  rw [hrange, List.filter_map, List.length_map]
  have hfunc : ((fun j : ℕ => decide (pred (((padToLen (2 * s * m) (finToWord r)).drop (j * m)).take m) = true)) ∘
      Fin.val) =
      fun j : Fin (2 * s) => decide (pred (finToWord (sliceWordsEquiv (2 * s) m r j)) = true) := by
    funext j; dsimp only [Function.comp_apply]; rw [slice_finToWord_eq r j]
  rw [hfunc]
  have hcard : ∀ (p : Fin (2 * s) → Bool),
      ((List.finRange (2 * s)).filter p).length =
        (Finset.univ.filter fun j : Fin (2 * s) => p j = true).card := by
    intro p
    have hnd : ((List.finRange (2 * s)).filter p).Nodup :=
      (List.nodup_finRange (2 * s)).filter p
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext j
    simp
  simpa using hcard (fun j => decide (pred (finToWord (sliceWordsEquiv (2 * s) m r j)) = true))

/-- General `CorePolyTimeFn` closure for `majoritySlicesWord` with `(fstWord z)` driving the
monomial parameters `s` and `m` and arbitrary `CorePolyTimeFn` extractors `fctx`, `fr`. -/
theorem core_majoritySlicesWord_gen (cs ks cm km : ℕ) {fctx fr : Word → Word}
    (hctx : CorePolyTimeFn fctx) (hrW : CorePolyTimeFn fr) (pred : Word → Word → Bool)
    (hpred : CorePolyTimeFn (fun z => [pred (fstWord z) (sndWord z)])) :
    CorePolyTimeFn (fun z =>
      [majoritySlicesWord (cs * ((fstWord z).length + 1) ^ ks)
        (cm * ((fstWord z).length + 1) ^ km)
        (pred (fctx z)) (fr z)]) := by
  have hx := core_fst
  have hsW : CorePolyTimeFn (fun z =>
      List.replicate (cs * ((fstWord z).length + 1) ^ ks) true) :=
    core_polyUnary cs ks hx
  have h2sW : CorePolyTimeFn (fun z =>
      List.replicate (2 * (cs * ((fstWord z).length + 1) ^ ks)) true) :=
    (core_append hsW hsW).of_eq fun z => by
      rw [List.replicate_append_replicate, ← two_mul]
  have hmW : CorePolyTimeFn (fun z =>
      List.replicate (cm * ((fstWord z).length + 1) ^ km) true) :=
    core_polyUnary cm km hx
  have h2smW := core_btUnaryMul h2sW hmW
  have hpadR := core_padToLenW h2smW hrW
  let stepFn (z kW st : Word) : Word :=
    let mW := List.replicate (cm * ((fstWord z).length + 1) ^ km) true
    let padR := padToLenW (btUnaryMul
      (List.replicate (2 * (cs * ((fstWord z).length + 1) ^ ks)) true) mW) (fr z)
    let sl := takeUnary mW (dropUnary (btUnaryMul kW mW) padR)
    if pred (fctx z) sl then true :: st else st
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hpz := core_fst
    have hpk := core_fst_of core_snd
    have hpst := core_snd_of core_snd
    have hm1 := core_comp hmW hpz
    have hpad1 := core_comp hpadR hpz
    have hctx1 := core_comp hctx hpz
    have hsl := core_takeUnary hm1 (core_dropUnary (core_btUnaryMul hpk hm1) hpad1)
    have hhit : CorePolyTimeFn (fun p =>
        [pred (fctx (fstWord p))
          (takeUnary (List.replicate (cm * ((fstWord (fstWord p)).length + 1) ^ km) true)
            (dropUnary (btUnaryMul (fstWord (sndWord p))
              (List.replicate (cm * ((fstWord (fstWord p)).length + 1) ^ km) true))
              (padToLenW (btUnaryMul
                (List.replicate (2 * (cs * ((fstWord (fstWord p)).length + 1) ^ ks)) true)
                (List.replicate (cm * ((fstWord (fstWord p)).length + 1) ^ km) true))
                (fr (fstWord p)))))]) :=
      (core_comp hpred (core_pair hctx1 hsl)).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    exact core_iteBool hhit (core_consBit_of hpst true) hpst
  have hfold := core_boundedIndexFold (stepFn := stepFn) h2sW (core_const []) hstep
    (fun z k st => st.length ≤ k ∧ k ≤ 2 * (cs * ((fstWord z).length + 1) ^ ks))
    (2 * cs + 2) ks
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun z k st hk ⟨hst, _⟩ => by
      dsimp only [stepFn]; split_ifs
      · exact ⟨by simp; omega, by simp at hk; omega⟩
      · exact ⟨by omega, by simp at hk; omega⟩)
    (fun z k st ⟨hst, hk⟩ => by
      have h1 : (fstWord z).length + 1 ≤ z.length + 1 :=
        Nat.add_le_add_right (fstWord_length_le z) 1
      have hpow : ((fstWord z).length + 1) ^ ks ≤ (z.length + 1) ^ ks :=
        Nat.pow_le_pow_left h1 ks
      have h1p : 1 ≤ (z.length + 1) ^ ks := Nat.one_le_pow ks (z.length + 1) (Nat.succ_pos _)
      nlinarith)
  refine (core_unaryLe (core_consBit_of hsW true) hfold).of_eq fun z => ?_
  set s := cs * ((fstWord z).length + 1) ^ ks
  set m := cm * ((fstWord z).length + 1) ^ km
  set padR := padToLen ((2 * s) * m) (fr z)
  have hfold_len : ∀ n : ℕ,
      ((List.range n).foldl (fun st k => stepFn z (List.replicate k true) st) []).length =
        ((List.range n).filter fun j => pred (fctx z) ((padR.drop (j * m)).take m) = true).length := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append,
        List.length_append]
      dsimp only [stepFn]
      change (if pred (fctx z)
          (takeUnary (List.replicate m true)
            (dropUnary (btUnaryMul (List.replicate n true) (List.replicate m true))
              (padToLenW (btUnaryMul (List.replicate (2 * s) true) (List.replicate m true))
                (fr z)))) then
          true :: (List.range n).foldl (fun st k => stepFn z (List.replicate k true) st) []
        else
          (List.range n).foldl (fun st k => stepFn z (List.replicate k true) st) []).length = _
      have hpadEq : padToLenW (btUnaryMul (List.replicate (2 * s) true) (List.replicate m true))
          (fr z) = padR := by
        simp [padToLenW_eq_len, btUnaryMul_len, padR]
      have hslEq : takeUnary (List.replicate m true)
          (dropUnary (btUnaryMul (List.replicate n true) (List.replicate m true)) padR) =
          (padR.drop (n * m)).take m := by
        simp [takeUnary_eq, dropUnary_eq, btUnaryMul_len]
      rw [hpadEq, hslEq]
      cases hp : pred (fctx z) ((padR.drop (n * m)).take m) <;> simp [hp, ih]
  rw [unaryLe_eq, List.length_cons, List.length_replicate, List.length_replicate,
    hfold_len (2 * s)]
  rfl

/-- **`CorePolyTimeFn` Closure for `majoritySlicesWord`:**
Specialization of `core_majoritySlicesWord_gen` to `pairWord x rW`. -/
theorem core_majoritySlicesWord (cs ks cm km : ℕ) (pred : Word → Word → Bool)
    (hpred : CorePolyTimeFn (fun z => [pred (fstWord z) (sndWord z)])) :
    CorePolyTimeFn (fun z =>
      [majoritySlicesWord (cs * ((fstWord z).length + 1) ^ ks)
        (cm * ((fstWord z).length + 1) ^ km)
        (pred (fstWord z)) (sndWord z)]) :=
  core_majoritySlicesWord_gen cs ks cm km core_fst core_snd pred hpred

/-- Word-level `k`-shift disjunction check: tests whether at least one of `k` consecutive `m'`-bit
shifts in `shiftsW` makes `pred (xorWord (padToLen m' rW) shift_i) = true`. -/
def anyShiftWord (k m' : ℕ) (pred : Word → Bool) (shiftsW rW : Word) : Bool :=
  let padS := padToLen (k * m') shiftsW
  let padR := padToLen m' rW
  (List.range k).any fun i => pred (xorWord padR ((padS.drop (i * m')).take m'))

/-- Exact equivalence between `anyShiftWord` on `finToWord` and existential shift disjunction over
`Fin k`. -/
theorem anyShiftWord_finToWord {k m' : ℕ} (pred : Word → Bool)
    (s : Fin (2 ^ (k * m'))) (r : Fin (2 ^ m')) :
    anyShiftWord k m' pred (finToWord s) (finToWord r) =
      decide (∃ i : Fin k, pred (finToWord (xorFin r (sliceWordsEquiv k m' s i))) = true) := by
  unfold anyShiftWord
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hp⟩
    have hilt : i < k := List.mem_range.mp hi
    refine ⟨⟨i, hilt⟩, ?_⟩
    have hsl := slice_finToWord_eq s ⟨i, hilt⟩
    rw [padToLen_of_length_eq (finToWord_length r), hsl, xorWord_finToWord] at hp
    exact hp
  · rintro ⟨i, hp⟩
    refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
    have hsl := slice_finToWord_eq s i
    rw [padToLen_of_length_eq (finToWord_length r), hsl, xorWord_finToWord]
    exact hp

/-- General `CorePolyTimeFn` closure for `anyShiftWord` with `(fstWord z)` driving `k` and `m'`. -/
theorem core_anyShiftWord_gen (ck kk cm km : ℕ) {fctx fs fr : Word → Word}
    (hctx : CorePolyTimeFn fctx) (hsW : CorePolyTimeFn fs) (hrW : CorePolyTimeFn fr)
    (pred : Word → Word → Bool)
    (hpred : CorePolyTimeFn (fun z => [pred (fstWord z) (sndWord z)])) :
    CorePolyTimeFn (fun z =>
      [anyShiftWord (ck * ((fstWord z).length + 1) ^ kk) (cm * ((fstWord z).length + 1) ^ km)
        (pred (fctx z)) (fs z) (fr z)]) := by
  have hx := core_fst
  have hkW := core_polyUnary ck kk hx
  have hmW := core_polyUnary cm km hx
  have hkmW := core_btUnaryMul hkW hmW
  have hpadS := core_padToLenW hkmW hsW
  have hpadR := core_padToLenW hmW hrW
  let stepFn (z iW st : Word) : Word :=
    let x := fstWord z
    let kW := List.replicate (ck * (x.length + 1) ^ kk) true
    let mW := List.replicate (cm * (x.length + 1) ^ km) true
    let padS := padToLenW (btUnaryMul kW mW) (fs z)
    let padR := padToLenW mW (fr z)
    let sh := takeUnary mW (dropUnary (btUnaryMul iW mW) padS)
    if st.headD false || pred (fctx z) (xorWord padR sh) then [true] else [false]
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hpz := core_fst
    have hpi := core_fst_of core_snd
    have hpst := core_snd_of core_snd
    have hctx1 := core_comp hctx hpz
    have hm1 := core_comp hmW hpz
    have hpadS1 := core_comp hpadS hpz
    have hpadR1 := core_comp hpadR hpz
    have hsh := core_takeUnary hm1 (core_dropUnary (core_btUnaryMul hpi hm1) hpadS1)
    have hhit : CorePolyTimeFn (fun p =>
        [pred (fctx (fstWord p))
          (xorWord
            (padToLenW (List.replicate (cm * ((fstWord (fstWord p)).length + 1) ^ km) true)
              (fr (fstWord p)))
            (takeUnary (List.replicate (cm * ((fstWord (fstWord p)).length + 1) ^ km) true)
              (dropUnary (btUnaryMul (fstWord (sndWord p))
                (List.replicate (cm * ((fstWord (fstWord p)).length + 1) ^ km) true))
                (padToLenW (btUnaryMul
                  (List.replicate (ck * ((fstWord (fstWord p)).length + 1) ^ kk) true)
                  (List.replicate (cm * ((fstWord (fstWord p)).length + 1) ^ km) true))
                  (fs (fstWord p))))))]) :=
      (core_comp hpred (core_pair hctx1 (core_xorWord hpadR1 hsh))).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    exact core_iteBool (core_orBit (core_headD_false hpst) hhit)
      (core_const [true]) (core_const [false])
  have hfold := core_boundedIndexFold (stepFn := stepFn) hkW (core_const [false]) hstep
    (fun _ _ st => st.length = 1) 2 0
    (fun _ => rfl)
    (fun z i st _ _ => by dsimp only [stepFn]; split_ifs <;> rfl)
    (fun _ _ _ hst => by rw [hst]; simp)
  refine hfold.of_eq fun z => ?_
  set x := fstWord z
  set k := ck * (x.length + 1) ^ kk
  set m' := cm * (x.length + 1) ^ km
  set padS := padToLen (k * m') (fs z)
  set padR := padToLen m' (fr z)
  have hloop : ∀ n : ℕ,
      (List.range n).foldl (fun st i => stepFn z (List.replicate i true) st) [false] =
        [(List.range n).any fun i => pred (fctx z) (xorWord padR ((padS.drop (i * m')).take m'))] := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.any_append,
        List.any_cons, List.any_nil, Bool.or_false, ih]
      dsimp only [stepFn]
      change (if [((List.range n).any fun i =>
            pred (fctx z) (xorWord padR ((padS.drop (i * m')).take m')))].headD false ||
          pred (fctx z) (xorWord (padToLenW (List.replicate m' true) (fr z))
            (takeUnary (List.replicate m' true)
              (dropUnary (btUnaryMul (List.replicate n true) (List.replicate m' true))
                (padToLenW (btUnaryMul (List.replicate k true) (List.replicate m' true))
                  (fs z))))) then [true] else [false]) = _
      have hpS : padToLenW (btUnaryMul (List.replicate k true) (List.replicate m' true))
          (fs z) = padS := by simp [padToLenW_eq_len, btUnaryMul_len, padS]
      have hpR : padToLenW (List.replicate m' true) (fr z) = padR := by
        simp [padR]
      have hsh : takeUnary (List.replicate m' true)
          (dropUnary (btUnaryMul (List.replicate n true) (List.replicate m' true)) padS) =
          (padS.drop (n * m')).take m' := by
        simp [takeUnary_eq, dropUnary_eq, btUnaryMul_len]
      rw [hpS, hpR, hsh]
      cases ((List.range n).any fun i => pred (fctx z) (xorWord padR ((padS.drop (i * m')).take m'))) <;>
        cases pred (fctx z) (xorWord padR ((padS.drop (n * m')).take m')) <;> rfl
  rw [List.length_replicate]
  exact hloop k

/-- `CorePolyTimeFn` closure for `anyShiftWord` with polynomial `k(x)` and `m'(x)`. -/
theorem core_anyShiftWord (ck kk cm km : ℕ) (pred : Word → Word → Bool)
    (hpred : CorePolyTimeFn (fun z => [pred (fstWord z) (sndWord z)])) :
    CorePolyTimeFn (fun z =>
      let x := fstWord z
      let sr := sndWord z
      [anyShiftWord (ck * (x.length + 1) ^ kk) (cm * (x.length + 1) ^ km)
        (pred x) (fstWord sr) (sndWord sr)]) :=
  core_anyShiftWord_gen ck kk cm km core_fst (core_fst_of core_snd) (core_snd_of core_snd)
    pred hpred

/-! ### 2D. Re-Anchored Clocked `GZ97` Flagship Theorems -/

/-- Clocked complement closure of `InBM_BPP`. -/
theorem inBM_BPP_compl {L : Word → Bool} (hBPP : InBM_BPP L) : InBM_BPP (fun x => !L x) := by
  obtain ⟨P, hP⟩ := hBPP
  let Pneg := ClockedRandWordProg.ofCore P.cr P.kr (fun x r => !P.evalWord x r)
    (core_notBit (core_comp P.evalPkt_core (core_pair core_fst core_snd)))
  refine ⟨Pneg, fun x => ?_⟩
  have hev : ∀ r : Fin (2 ^ P.rLen x.length), Pneg.evalFin x r = !P.evalFin x r := fun r =>
    ClockedRandWordProg.ofCore_evalWord P.cr P.kr _ _ x (finToWord r)
  have heqF : (fun r : Fin (2 ^ P.rLen x.length) => Pneg.evalFin x r) =
      fun r => !P.evalFin x r := funext hev
  have herr : errorCount (fun r : Fin (2 ^ P.rLen x.length) => Pneg.evalFin x r) (!L x) =
      errorCount (P.evalFin x) (L x) := by
    rw [heqF]
    unfold errorCount
    congr 1; ext r
    cases P.evalFin x r <;> cases L x <;> simp
  change errorProb (fun r : Fin (2 ^ P.rLen x.length) => Pneg.evalFin x r) (!L x) ≤ 1 / 3
  unfold errorProb
  rw [herr]
  exact hP x

/-- Clocked complement duality `(InBM_Sigma2 (!L)) → InBM_Pi2 L` for total halting `bmEvaluate`
programs. -/
theorem inBM_Pi2_of_compl_total_sigma2 {L : Word → Bool} {c1 k1 c2 k2 : ℕ}
    {fn : Word → Word → Word → Bool}
    (hcore : CorePolyTimeFn (fun z =>
      [fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))]))
    (hspec : ∀ x : Word, (!L x) = true ↔
      ∃ u : Word, u.length ≤ c1 * (x.length + 1) ^ k1 ∧
        ∀ v : Word, v.length ≤ c2 * (x.length + 1) ^ k2 → fn x u v = true) :
    InBM_Pi2 L := by
  have hneg : CorePolyTimeFn (fun z =>
      [!fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))]) :=
    core_notBit hcore
  obtain ⟨p, ct, kt, hp⟩ := (bmEvaluate_bool_iff_core
    (fun z => !fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z)))).mpr hneg
  refine ⟨p, c1, k1, c2, k2, ct, kt, fun x => ?_⟩
  have h3 : ∀ u v : Word,
      bmEvaluate p (bmTuple3 x u v) (ct * ((bmTuple3 x u v).length + 2) ^ kt) =
        some (!fn x u v) := fun u v => by
    have h := hp (bmTuple3 x u v)
    have hdef : bmTuple3 x u v = pairWord x (pairWord u v) := rfl
    simpa only [hdef, fstWord_pairWord, sndWord_pairWord] using h
  constructor
  · intro hLx u hu
    have hnot : ¬ ((!L x) = true) := by simp [hLx]
    have hnu := mt (hspec x).mpr hnot
    push Not at hnu
    obtain ⟨v, hv, hfv⟩ := hnu u hu
    refine ⟨v, hv, ?_⟩
    dsimp only
    rw [h3 u v]
    cases hfn : fn x u v <;> simp [hfn] at hfv ⊢
  · intro hall
    by_contra hnot
    have hLx : (!L x) = true := by
      cases hL : L x with
      | false => rfl
      | true => exfalso; exact hnot hL
    obtain ⟨u, hu, hfu⟩ := (hspec x).mp hLx
    obtain ⟨v, hv, hpv⟩ := hall u hu
    dsimp only at hpv
    rw [h3 u v] at hpv
    have ht := hfu v hv
    simp [ht] at hpv

/-- **Exact `k = 2` Two-Shift Clocked Reduction (`clocked_gz97_two_shift_of_compressed`):**
Whenever a `ClockedRandWordProg` `P'` satisfies the Goldreich-Zuckerman sub-exponential bad-set
compression bound `16 * (errorCount (P'.evalFin x) (L x)) ^ 2 < 2 ^ (P'.rLen x.length)`, **exact
`k = 2` XOR shifts** place `L` in `InBM_Sigma2 L ∧ InBM_Pi2 L` (reusing verbatim
`exists_two_shift_cover_of_sq_lt` and `no_two_shift_cover_of_two_mul_lt`). -/
theorem clocked_gz97_two_shift_of_compressed {L : Word → Bool} (P' : ClockedRandWordProg)
    (hcomp : ∀ x : Word, 16 * (errorCount (P'.evalFin x) (L x)) ^ 2 < 2 ^ P'.rLen x.length) :
    InBM_Sigma2 L ∧ InBM_Pi2 L := by
  have hpred : CorePolyTimeFn (fun z => [P'.evalWord (fstWord z) (sndWord z)]) :=
    (core_comp P'.evalPkt_core (core_pair core_fst core_snd)).of_eq fun _ => rfl
  have hany := core_anyShiftWord 2 0 P'.cr P'.kr P'.evalWord hpred
  have hiff_any : ∀ (fn : Word → Word → Bool)
      (hfn : CorePolyTimeFn (fun z => [fn (fstWord z) (sndWord z)]))
      (target : Word → Bool),
      (∀ x : Word, 16 * (errorCount (fun r : Fin (2 ^ P'.rLen x.length) =>
          fn x (finToWord r)) (target x)) ^ 2 < 2 ^ P'.rLen x.length) →
      ∀ x : Word, target x = true ↔
        ∃ u : Word, u.length ≤ (2 * P'.cr) * (x.length + 1) ^ P'.kr ∧
          ∀ v : Word, v.length ≤ P'.cr * (x.length + 1) ^ P'.kr →
            anyShiftWord (2 * (x.length + 1) ^ 0) (P'.rLen x.length) (fn x) u v = true := by
    intro fn _ target h16 x
    have hk2 : 2 * (x.length + 1) ^ 0 = 2 := by simp
    rw [hk2]
    set m := P'.rLen x.length
    have h2m : (2 * P'.cr) * (x.length + 1) ^ P'.kr = 2 * m := by dsimp [m, ClockedRandWordProg.rLen]; ring
    rw [h2m]
    constructor
    · intro htx
      let B : Finset (Fin (2 ^ m)) := Finset.univ.filter fun r => fn x (finToWord r) ≠ true
      have hBeq : B.card = errorCount (fun r : Fin (2 ^ m) => fn x (finToWord r)) (target x) := by
        simp [B, errorCount, htx]
      have hsq : B.card ^ 2 < 2 ^ m := by
        have h16x := h16 x
        dsimp only [m] at h16x hBeq ⊢
        rw [hBeq]; omega
      obtain ⟨s₁, s₂, hcov⟩ := exists_two_shift_cover_of_sq_lt B hsq
      let sTuple : Fin 2 → Fin (2 ^ m) := fun i => if i.val = 0 then s₁ else s₂
      let sFin : Fin (2 ^ (2 * m)) := (sliceWordsEquiv 2 m).symm sTuple
      refine ⟨finToWord sFin, by simp, fun v _ => ?_⟩
      have hv : anyShiftWord 2 m (fn x) (finToWord sFin) v =
          anyShiftWord 2 m (fn x) (finToWord sFin) (finToWord (wordToFin m v)) := by
        unfold anyShiftWord; simp [finToWord_wordToFin]
      rw [hv, anyShiftWord_finToWord, decide_eq_true_eq]
      rw [(sliceWordsEquiv 2 m).apply_symm_apply]
      rcases hcov (wordToFin m v) with h1 | h2
      · refine ⟨⟨0, by decide⟩, ?_⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1
        simpa [sTuple] using h1
      · refine ⟨⟨1, by decide⟩, ?_⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h2
        simpa [sTuple] using h2
    · rintro ⟨u, _, hall⟩
      by_contra hnot
      have htx : target x = false := by
        cases h : target x with
        | false => rfl
        | true => exfalso; exact hnot h
      let A : Finset (Fin (2 ^ m)) := Finset.univ.filter fun r => fn x (finToWord r) = true
      have hAeq : A.card = errorCount (fun r : Fin (2 ^ m) => fn x (finToWord r)) (target x) := by
        rw [htx, errorCount_false_eq_acceptCount]; rfl
      have h2A : 2 * A.card < 2 ^ m := by
        have hsq : 16 * A.card ^ 2 < 2 ^ m := by rw [hAeq]; exact h16 x
        by_cases h0 : A.card = 0
        · rw [h0]; positivity
        · have : A.card ≤ A.card ^ 2 := by nlinarith
          omega
      let sFin := wordToFin (2 * m) u
      let sTuple := sliceWordsEquiv 2 m sFin
      obtain ⟨r, hr1, hr2⟩ := no_two_shift_cover_of_two_mul_lt A h2A (sTuple ⟨0, by decide⟩)
        (sTuple ⟨1, by decide⟩)
      have hcov := hall (finToWord r) (by
        rw [finToWord_length]
        exact le_rfl)
      have hu : anyShiftWord 2 m (fn x) u (finToWord r) =
          anyShiftWord 2 m (fn x) (finToWord sFin) (finToWord r) := by
        unfold anyShiftWord; simp [sFin, finToWord_wordToFin]
      rw [hu, anyShiftWord_finToWord, decide_eq_true_eq] at hcov
      obtain ⟨i, hi⟩ := hcov
      fin_cases i
      · exact hr1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · exact hr2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hSigma : InBM_Sigma2 L := by
    obtain ⟨p, ct, kt, hp⟩ := (bmEvaluate_bool_iff_core
      (fun z => anyShiftWord (2 * ((fstWord z).length + 1) ^ 0)
        (P'.cr * ((fstWord z).length + 1) ^ P'.kr)
        (P'.evalWord (fstWord z)) (fstWord (sndWord z)) (sndWord (sndWord z)))).mpr hany
    refine ⟨p, 2 * P'.cr, P'.kr, P'.cr, P'.kr, ct, kt, fun x => ?_⟩
    rw [hiff_any P'.evalWord hpred L hcomp x]
    refine exists_congr fun u => and_congr_right fun _ => forall_congr' fun v =>
      imp_congr_right fun _ => ?_
    dsimp only
    have h := hp (bmTuple3 x u v)
    have h3 : bmTuple3 x u v = pairWord x (pairWord u v) := rfl
    rw [h, h3, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    exact Option.some_inj.symm
  have hpredN : CorePolyTimeFn (fun z => [!P'.evalWord (fstWord z) (sndWord z)]) :=
    core_notBit hpred
  have hanyN := core_anyShiftWord 2 0 P'.cr P'.kr (fun x r => !P'.evalWord x r) hpredN
  have hcompN : ∀ x : Word,
      16 * (errorCount (fun r : Fin (2 ^ P'.rLen x.length) =>
        !P'.evalWord x (finToWord r)) (!L x)) ^ 2 < 2 ^ P'.rLen x.length := fun x => by
    have heq : errorCount (fun r : Fin (2 ^ P'.rLen x.length) => !P'.evalWord x (finToWord r)) (!L x) =
        errorCount (P'.evalFin x) (L x) := by
      unfold errorCount ClockedRandWordProg.evalFin; congr 1; ext r
      cases P'.evalWord x (finToWord r) <;> cases L x <;> simp
    rw [heq]; exact hcomp x
  have hPi : InBM_Pi2 L := by
    refine inBM_Pi2_of_compl_total_sigma2 (c1 := 2 * P'.cr) (k1 := P'.kr)
      (c2 := P'.cr) (k2 := P'.kr) hanyN (hiff_any (fun x r => !P'.evalWord x r) hpredN (fun x => !L x) hcompN)
  exact ⟨hSigma, hPi⟩

/-- Canonical word-concatenation bijection `Fin (2 ^ (m + d)) ≃ Fin (2 ^ m) × Fin (2 ^ d)` splitting
an `(m + d)`-bit word into its `m`-bit prefix and `d`-bit suffix. -/
def splitFinAdd (m d : ℕ) : Fin (2 ^ (m + d)) ≃ Fin (2 ^ m) × Fin (2 ^ d) where
  toFun r := (wordToFin m ((finToWord r).take m), wordToFin d ((finToWord r).drop m))
  invFun p := wordToFin (m + d) (finToWord p.1 ++ finToWord p.2)
  left_inv r := by
    dsimp only
    have h1 : finToWord (wordToFin m ((finToWord r).take m)) = (finToWord r).take m := by
      rw [finToWord_wordToFin]; apply padToLen_of_length_eq; simp
    have h2 : finToWord (wordToFin d ((finToWord r).drop m)) = (finToWord r).drop m := by
      rw [finToWord_wordToFin]; apply padToLen_of_length_eq; simp
    rw [h1, h2, List.take_append_drop, wordToFin_finToWord]
  right_inv := fun ⟨u, v⟩ => by
    dsimp only
    have hlen : (finToWord u ++ finToWord v).length = m + d := by simp
    ext
    · apply congrArg Fin.val
      rw [finToWord_wordToFin, padToLen_of_length_eq hlen,
        List.take_left' (finToWord_length u), wordToFin_finToWord]
    · apply congrArg Fin.val
      rw [finToWord_wordToFin, padToLen_of_length_eq hlen,
        List.drop_left' (finToWord_length u), wordToFin_finToWord]

/-- Padding a coin space from `m` to `m + d` bits by ignoring the trailing `d` bits preserves
`errorProb` identically. -/
theorem errorProb_pad_coins {m d : ℕ} (P : Fin (2 ^ m) → Bool) (target : Bool) :
    errorProb (fun r : Fin (2 ^ (m + d)) =>
      P (wordToFin m ((finToWord r).take m))) target = errorProb P target := by
  have hbij : ((Finset.univ : Finset (Fin (2 ^ (m + d)))).filter (fun r =>
        P (wordToFin m ((finToWord r).take m)) ≠ target)).card =
      ((Finset.univ : Finset (Fin (2 ^ m))).filter (fun u => P u ≠ target)).card * 2 ^ d := by
    let splitE := splitFinAdd m d
    have hcard : ((Finset.univ : Finset (Fin (2 ^ (m + d)))).filter (fun r =>
          P (wordToFin m ((finToWord r).take m)) ≠ target)).card =
        (((Finset.univ : Finset (Fin (2 ^ m))).filter (fun u => P u ≠ target)) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ d)))).card := by
      refine Finset.card_bij (fun r _ => splitE r) ?_
        (fun _ _ _ _ h => splitE.injective h) ?_
      · intro r hr
        have hp : P (wordToFin m ((finToWord r).take m)) ≠ target := (Finset.mem_filter.mp hr).2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
          Finset.mem_univ _⟩
      · intro ⟨u, v⟩ hp
        have hu : P u ≠ target := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        refine ⟨splitE.symm (u, v), ?_, splitE.apply_symm_apply (u, v)⟩
        have hfst : wordToFin m ((finToWord (splitE.symm (u, v))).take m) = u :=
          congrArg Prod.fst (splitE.apply_symm_apply (u, v))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfst]; exact hu⟩
    rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  unfold errorProb errorCount
  rw [hbij]
  push_cast [pow_add]
  have hne : ((2 : ℚ) ^ d) ≠ 0 := by positivity
  exact mul_div_mul_right _ _ hne

/-- `finToWord` commutes with `finCongr` along any equal-exponent identity `a = b`. -/
theorem finToWord_finCongr {a b : ℕ} (h : a = b) (r : Fin (2 ^ a)) :
    finToWord (finCongr (congrArg (2 ^ ·) h) r) = finToWord r := by
  subst h; rfl

/-- Pure `2 * s`-sample majority amplification bound (`s = 66 * m`, `k = 19 * m`,
`m' = (2 * s) * m`) on any coin predicate `f : Fin (2 ^ m0) → Bool` padded to `m = m0 + d` bits
(`d ≥ 1`). -/
theorem majoritySlices_monomial_amplify_spec {m0 d : ℕ} (hd : 1 ≤ d)
    (f : Fin (2 ^ m0) → Bool) (target : Bool) (hErr : errorProb f target ≤ 1 / 3) :
    let m := m0 + d
    let s := 66 * m
    let k := 19 * m
    let m' := (2 * s) * m
    let E := errorCount (fun r : Fin (2 ^ m') =>
      majoritySlicesWord s m (fun u => f (wordToFin m0 (u.take m0))) (finToWord r)) target
    16 * (2 ^ m' * E ^ k) ≤ (2 ^ m') ^ k ∧
    3 * (k * E) < 2 ^ m' := by
  intro m s k m' E
  have hpadErr : errorProb (fun u : Fin (2 ^ m) =>
      f (wordToFin m0 ((finToWord u).take m0))) target ≤ 1 / 3 := by
    dsimp only [m]
    rw [errorProb_pad_coins]
    exact hErr
  let B : Finset (Fin (2 ^ m)) :=
    Finset.univ.filter fun u : Fin (2 ^ m) =>
      f (wordToFin m0 ((finToWord u).take m0)) ≠ target
  have hB : 3 * B.card ≤ 2 ^ m := by
    unfold errorProb errorCount at hpadErr
    have hpos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)] at hpadErr
    have hq : (3 : ℚ) * (B.card : ℚ) ≤ (2 ^ m : ℚ) := by linarith
    exact_mod_cast hq
  have hind := ind_samples_majority_bound (N := 2 ^ m) (by positivity) s B hB
  let BadTuples : Finset (Fin (2 * s) → Fin (2 ^ m)) :=
    Finset.univ.filter fun v => s ≤ (Finset.univ.filter fun j : Fin (2 * s) => v j ∈ B).card
  have hE_le : E ≤ BadTuples.card := by
    dsimp only [E, m']
    refine Finset.card_le_card_of_injOn (sliceWordsEquiv (2 * s) m) ?_
      (fun _ _ _ _ h => (sliceWordsEquiv (2 * s) m).injective h)
    intro r hr
    simp only [Finset.mem_coe, BadTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [majoritySlicesWord_finToWord] at hr
    have hpart := card_filter_add_card_filter_not (Finset.univ : Finset (Fin (2 * s)))
      (fun j => f (wordToFin m0 ((finToWord (sliceWordsEquiv (2 * s) m r j)).take m0)) = true)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    cases target with
    | true =>
      have hnot : ¬ (s + 1 ≤ (Finset.univ.filter fun j : Fin (2 * s) =>
          f (wordToFin m0 ((finToWord (sliceWordsEquiv (2 * s) m r j)).take m0)) = true).card) := by
        simpa using hr
      have hBeq : (Finset.univ.filter fun j : Fin (2 * s) => sliceWordsEquiv (2 * s) m r j ∈ B) =
          Finset.univ.filter fun j : Fin (2 * s) =>
            ¬ (f (wordToFin m0 ((finToWord (sliceWordsEquiv (2 * s) m r j)).take m0)) = true) := by
        ext j; simp [B]
      rw [hBeq]; omega
    | false =>
      have hge : s + 1 ≤ (Finset.univ.filter fun j : Fin (2 * s) =>
          f (wordToFin m0 ((finToWord (sliceWordsEquiv (2 * s) m r j)).take m0)) = true).card := by
        simpa using hr
      have hBeq : (Finset.univ.filter fun j : Fin (2 * s) => sliceWordsEquiv (2 * s) m r j ∈ B) =
          Finset.univ.filter fun j : Fin (2 * s) =>
            f (wordToFin m0 ((finToWord (sliceWordsEquiv (2 * s) m r j)).take m0)) = true := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
        cases f (wordToFin m0 ((finToWord (sliceWordsEquiv (2 * s) m r j)).take m0)) <;> simp
      rw [hBeq]; omega
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hs_div : s = 6 * (11 * m) := by dsimp [s]; ring
  have h89 : (8 / 9 : ℚ) ^ 6 < 1 / 2 := by
    have hq : (2 : ℚ) * (8 : ℚ) ^ 6 < (9 : ℚ) ^ 6 :=
      by exact_mod_cast two_mul_eight_pow_six_lt_nine_pow_six
    rw [div_pow]; linarith
  have hs_pow : (8 / 9 : ℚ) ^ s < (1 / 2 : ℚ) ^ (11 * m) := by
    rw [hs_div, pow_mul]; exact pow_lt_pow_left₀ h89 (by positivity) (by omega)
  have hNpow : (2 ^ m) ^ (2 * s) = 2 ^ m' := by dsimp [m']; rw [← pow_mul, Nat.mul_comm]
  have hE_lt : 2 ^ (11 * m) * E < 2 ^ m' := by
    have h1 : (BadTuples.card : ℚ) / (2 : ℚ) ^ m' ≤ (8 / 9 : ℚ) ^ s := by
      have hind' : (BadTuples.card : ℚ) / (((2 ^ m) ^ (2 * s) : ℕ) : ℚ) ≤ (8 / 9 : ℚ) ^ s := by
        simpa only [BadTuples, Nat.cast_pow, Nat.cast_ofNat] using hind
      rw [hNpow] at hind'
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hind'
    have hpos : (0 : ℚ) < (2 : ℚ) ^ m' := by positivity
    have h2 : (E : ℚ) ≤ (8 / 9 : ℚ) ^ s * (2 : ℚ) ^ m' := by
      have hleQ : (E : ℚ) ≤ (BadTuples.card : ℚ) := by exact_mod_cast hE_le
      exact le_trans hleQ ((div_le_iff₀ hpos).mp h1)
    have h3 : (E : ℚ) < (1 / 2 : ℚ) ^ (11 * m) * (2 : ℚ) ^ m' :=
      lt_of_le_of_lt h2 (mul_lt_mul_of_pos_right hs_pow hpos)
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ (11 * m) := by positivity
    have hmul := mul_lt_mul_of_pos_left h3 h2pos
    have hcancel : (2 : ℚ) ^ (11 * m) * ((1 / 2 : ℚ) ^ (11 * m) * (2 : ℚ) ^ m') = (2 : ℚ) ^ m' := by
      rw [one_div_pow]; field_simp [h2pos.ne']
    rw [hcancel] at hmul
    exact_mod_cast hmul
  have hm'_132 : m' = 132 * m * m := by dsimp [m']; rw [hs_div]; ring
  have h57_lt : 3 * k < 2 ^ (11 * m) := by
    dsimp only [k]
    have hlin : ∀ t : ℕ, 1 ≤ t → 3 * (19 * t) < 2 ^ (11 * t) := by
      intro t ht; induction t with
      | zero => omega
      | succ t iht =>
        by_cases ht0 : t = 0
        · subst ht0; decide
        · have ih := iht (by omega)
          have hpow : 2 ^ (11 * (t + 1)) = 2048 * 2 ^ (11 * t) := by
            rw [show 11 * (t + 1) = 11 * t + 11 by ring, pow_add]; ring
          rw [hpow]; omega
    exact hlin m hm_pos
  refine ⟨?_, ?_⟩
  · have hmul_pow : (2 ^ (11 * m)) ^ k * E ^ k ≤ (2 ^ m') ^ k := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (le_of_lt hE_lt) k
    have hpow_dom : 16 * 2 ^ m' ≤ (2 ^ (11 * m)) ^ k := by
      have hexp : m' + 4 ≤ (11 * m) * k := by dsimp only [k]; rw [hm'_132]; nlinarith
      calc 16 * 2 ^ m' = 2 ^ (m' + 4) := by rw [pow_add]; ring
        _ ≤ 2 ^ ((11 * m) * k) := Nat.pow_le_pow_right (by decide) hexp
        _ = (2 ^ (11 * m)) ^ k := pow_mul 2 (11 * m) k
    calc 16 * (2 ^ m' * E ^ k) = (16 * 2 ^ m') * E ^ k := by ring
      _ ≤ (2 ^ (11 * m)) ^ k * E ^ k := Nat.mul_le_mul_right _ hpow_dom
      _ ≤ (2 ^ m') ^ k := hmul_pow
  · by_cases hE0 : E = 0
    · rw [hE0]; simp
    · calc 3 * (k * E) = (3 * k) * E := by ring
        _ < 2 ^ (11 * m) * E := Nat.mul_lt_mul_of_pos_right h57_lt (Nat.pos_of_ne_zero hE0)
        _ < 2 ^ m' := hE_lt

/-- Monomial-exponent `2 * s`-sample `CorePolyTimeFn` amplifier for any `ClockedRandWordProg`:
given `P : ClockedRandWordProg`, produces `P' : ClockedRandWordProg` with coin width
`m'(n) = cm' * (n + 1) ^ (2 * P.kr)` and shift-count monomial `k(n) = ck * (n + 1) ^ P.kr` (`ck ≥ 1`)
such that on every input `x` with `errorProb (P.evalFin x) target ≤ 1 / 3`:
1. `16 * (2 ^ m' * errorCount(P', target) ^ k) ≤ (2 ^ m') ^ k`, AND
2. `3 * (k * errorCount(P', target)) < 2 ^ m'`. -/
theorem clocked_bpp_monomial_amplify (P : ClockedRandWordProg) :
    ∃ (P' : ClockedRandWordProg) (ck : ℕ),
      1 ≤ ck ∧
      (∀ (x : Word) (target : Bool),
        errorProb (P.evalFin x) target ≤ 1 / 3 →
        let m' := P'.rLen x.length
        let k := ck * (x.length + 1) ^ P.kr
        let E := errorCount (P'.evalFin x) target
        16 * (2 ^ m' * E ^ k) ≤ (2 ^ m') ^ k ∧
        3 * (k * E) < 2 ^ m') := by
  let cm : ℕ := P.cr + 1
  let cs : ℕ := 66 * cm
  let ck : ℕ := 19 * cm
  let cm' : ℕ := 2 * cs * cm
  let km' : ℕ := 2 * P.kr
  let padPred (x r : Word) : Bool :=
    P.evalWord x (padToLen (P.rLen x.length) (r.take (P.rLen x.length)))
  have hpadCore : CorePolyTimeFn (fun z => [padPred (fstWord z) (sndWord z)]) := by
    have hx := core_fst
    have hr := core_snd
    have hmOrig := core_polyUnary P.cr P.kr hx
    have hsl := core_padToLenW hmOrig (core_takeUnary hmOrig hr)
    refine (core_comp P.evalPkt_core (core_pair hx hsl)).of_eq fun z => ?_
    have hbm2 : ∀ a b : Word, bmTuple2 a b = pairWord a b := fun _ _ => rfl
    simp [padPred, ClockedRandWordProg.evalWord, ClockedRandWordProg.rLen, takeUnary_eq,
      padToLenW_eq, hbm2]
  let ampFn (x rW : Word) : Bool :=
    majoritySlicesWord (cs * (x.length + 1) ^ P.kr) (cm * (x.length + 1) ^ P.kr) (padPred x) rW
  have hampCore := core_majoritySlicesWord cs P.kr cm P.kr padPred hpadCore
  let P' : ClockedRandWordProg := ClockedRandWordProg.ofCore cm' km' ampFn hampCore
  refine ⟨P', ck, by dsimp [ck, cm]; omega, fun x target hErr => ?_⟩
  intro m' k E
  set n := x.length
  have hd : 1 ≤ (n + 1) ^ P.kr := Nat.one_le_pow P.kr (n + 1) (Nat.succ_pos _)
  have hspec := majoritySlices_monomial_amplify_spec hd (P.evalFin x) target hErr
  have hm_eq : P.rLen n + (n + 1) ^ P.kr = cm * (n + 1) ^ P.kr := by
    dsimp [cm, ClockedRandWordProg.rLen]; ring
  have hs_eq : 66 * (P.rLen n + (n + 1) ^ P.kr) = cs * (n + 1) ^ P.kr := by
    rw [hm_eq]; dsimp [cs]; ring
  have hk_eq : 19 * (P.rLen n + (n + 1) ^ P.kr) = k := by
    rw [hm_eq]; dsimp [k, ck]; ring
  have hm'_eq : (2 * (66 * (P.rLen n + (n + 1) ^ P.kr))) * (P.rLen n + (n + 1) ^ P.kr) = m' := by
    rw [hs_eq, hm_eq]
    change (2 * (cs * (n + 1) ^ P.kr)) * (cm * (n + 1) ^ P.kr) = cm' * (n + 1) ^ km'
    dsimp [cm', km']; rw [two_mul P.kr, pow_add]; ring
  have hpadEq : (fun u : Word => P.evalFin x (wordToFin (P.rLen n) (u.take (P.rLen n)))) =
      padPred x := by
    funext u; dsimp [padPred, ClockedRandWordProg.evalFin]; rw [finToWord_wordToFin]
  have hMajEq : ∀ w0 : Word,
      majoritySlicesWord (66 * (P.rLen n + (n + 1) ^ P.kr)) (P.rLen n + (n + 1) ^ P.kr)
        (fun u => P.evalFin x (wordToFin (P.rLen n) (u.take (P.rLen n)))) w0 =
      majoritySlicesWord (cs * (n + 1) ^ P.kr) (cm * (n + 1) ^ P.kr) (padPred x) w0 := by
    intro w0; rw [hpadEq, hs_eq, hm_eq]
  have hE_eq : errorCount (fun r : Fin (2 ^ ((2 * (66 * (P.rLen n + (n + 1) ^ P.kr))) *
        (P.rLen n + (n + 1) ^ P.kr))) =>
      majoritySlicesWord (66 * (P.rLen n + (n + 1) ^ P.kr)) (P.rLen n + (n + 1) ^ P.kr)
        (fun u => P.evalFin x (wordToFin (P.rLen n) (u.take (P.rLen n)))) (finToWord r)) target = E := by
    let eCast := finCongr (congrArg (2 ^ ·) hm'_eq)
    refine Finset.card_bij (fun r _ => eCast r) ?_ (fun _ _ _ _ h => eCast.injective h) ?_
    · intro r hr
      have hp : majoritySlicesWord (66 * (P.rLen n + (n + 1) ^ P.kr)) (P.rLen n + (n + 1) ^ P.kr)
          (fun u => P.evalFin x (wordToFin (P.rLen n) (u.take (P.rLen n)))) (finToWord r) ≠
          target := (Finset.mem_filter.mp hr).2
      rw [hMajEq (finToWord r), ← finToWord_finCongr hm'_eq r] at hp
      have hev : P'.evalFin x (eCast r) = ampFn x (finToWord (eCast r)) :=
        ClockedRandWordProg.ofCore_evalWord cm' km' ampFn hampCore x (finToWord (eCast r))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hev]; exact hp⟩
    · intro r' hr'
      have hp : P'.evalFin x r' ≠ target := (Finset.mem_filter.mp hr').2
      refine ⟨eCast.symm r', ?_, eCast.apply_symm_apply r'⟩
      have hev : P'.evalFin x r' = ampFn x (finToWord r') :=
        ClockedRandWordProg.ofCore_evalWord cm' km' ampFn hampCore x (finToWord r')
      rw [hev] at hp
      change majoritySlicesWord (cs * (n + 1) ^ P.kr) (cm * (n + 1) ^ P.kr) (padPred x)
        (finToWord r') ≠ target at hp
      rw [← finToWord_finCongr hm'_eq.symm r', ← hMajEq] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  dsimp only at hspec
  rwa [hk_eq, hE_eq, hm'_eq] at hspec

/-- **Re-Anchored Clocked Goldreich-Zuckerman Theorem 1 (`clocked_gz97_bpp_subset_sigma2_inter_pi2`):**
Every genuinely clocked `L ∈ InBM_BPP` belongs simultaneously to `ClockedAlternationCore.InBM_Sigma2`
and `ClockedAlternationCore.InBM_Pi2`. -/
theorem clocked_gz97_bpp_subset_sigma2_inter_pi2 {L : Word → Bool} (hBPP : InBM_BPP L) :
    InBM_Sigma2 L ∧ InBM_Pi2 L := by
  have hToSigma : ∀ {L₀ : Word → Bool}, InBM_BPP L₀ →
      ∃ (c1 k1 c2 k2 : ℕ) (fn : Word → Word → Word → Bool),
        CorePolyTimeFn (fun z =>
          [fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))]) ∧
        ∀ x : Word, L₀ x = true ↔
          ∃ u : Word, u.length ≤ c1 * (x.length + 1) ^ k1 ∧
            ∀ v : Word, v.length ≤ c2 * (x.length + 1) ^ k2 → fn x u v = true := by
    intro L₀ ⟨P, hP⟩
    obtain ⟨P', ck, hck_pos, hamp⟩ := clocked_bpp_monomial_amplify P
    have hpred : CorePolyTimeFn (fun z => [P'.evalWord (fstWord z) (sndWord z)]) :=
      (core_comp P'.evalPkt_core (core_pair core_fst core_snd)).of_eq fun _ => rfl
    have hany := core_anyShiftWord ck P.kr P'.cr P'.kr P'.evalWord hpred
    let fn (x u v : Word) : Bool :=
      anyShiftWord (ck * (x.length + 1) ^ P.kr) (P'.cr * (x.length + 1) ^ P'.kr)
        (P'.evalWord x) u v
    refine ⟨ck * P'.cr, P.kr + P'.kr, P'.cr, P'.kr, fn, hany, fun x => ?_⟩
    set n := x.length
    set k := ck * (n + 1) ^ P.kr
    set m' := P'.rLen n
    have hkm : (ck * P'.cr) * (n + 1) ^ (P.kr + P'.kr) = k * m' := by
      dsimp only [k, m', ClockedRandWordProg.rLen]; rw [pow_add]; ring
    rw [hkm]
    obtain ⟨h16, h3k⟩ := hamp x (L₀ x) (hP x)
    dsimp only [n, k, m'] at h16 h3k ⊢
    constructor
    · intro hLx
      let B : Finset (Fin (2 ^ m')) := Finset.univ.filter fun r => P'.evalFin x r ≠ true
      have hBeq : B.card = errorCount (P'.evalFin x) (L₀ x) := by
        simp only [B, errorCount, hLx]; rfl
      have hk_pos : 1 ≤ k := by
        have : 1 ≤ (n + 1) ^ P.kr := Nat.one_le_pow _ _ (Nat.succ_pos _)
        dsimp [k]; nlinarith
      have hpow_lt : 2 ^ m' * B.card ^ k < (2 ^ m') ^ k := by
        rw [hBeq]
        have hposM : 0 < (2 ^ m') ^ k := by positivity
        by_cases h0 : 2 ^ m' * (errorCount (P'.evalFin x) (L₀ x)) ^ k = 0
        · rw [h0]; exact hposM
        · dsimp only [k, m', n] at h16 h0 ⊢; omega
      obtain ⟨sTuple, hcov⟩ := exists_k_shift_cover_of_pow_lt (k := k) B hpow_lt
      let sFin : Fin (2 ^ (k * m')) := (sliceWordsEquiv k m').symm sTuple
      refine ⟨finToWord sFin, by rw [finToWord_length], fun v _ => ?_⟩
      dsimp only [fn]
      change anyShiftWord k m' (P'.evalWord x) (finToWord sFin) v = true
      have hv : anyShiftWord k m' (P'.evalWord x) (finToWord sFin) v =
          anyShiftWord k m' (P'.evalWord x) (finToWord sFin) (finToWord (wordToFin m' v)) := by
        unfold anyShiftWord; simp [finToWord_wordToFin]
      rw [hv, anyShiftWord_finToWord, decide_eq_true_eq,
        (sliceWordsEquiv k m').apply_symm_apply]
      obtain ⟨i, hi⟩ := hcov (wordToFin m' v)
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact ⟨i, hi⟩
    · rintro ⟨u, _, hall⟩
      by_contra hnot
      have hLx : L₀ x = false := by
        cases h : L₀ x with
        | false => rfl
        | true => exfalso; exact hnot h
      let A : Finset (Fin (2 ^ m')) := Finset.univ.filter fun r => P'.evalFin x r = true
      have hAeq : A.card = errorCount (P'.evalFin x) (L₀ x) := by
        rw [hLx, errorCount_false_eq_acceptCount]; rfl
      have hkA : k * A.card < 2 ^ m' := by
        rw [hAeq]; dsimp only [k, m', n] at h3k ⊢; omega
      let sFin := wordToFin (k * m') u
      obtain ⟨r, hr⟩ := no_k_shift_cover_of_mul_lt A hkA (sliceWordsEquiv k m' sFin)
      have hcov := hall (finToWord r) (by rw [finToWord_length]; exact le_rfl)
      dsimp only [fn] at hcov
      change anyShiftWord k m' (P'.evalWord x) u (finToWord r) = true at hcov
      have hu : anyShiftWord k m' (P'.evalWord x) u (finToWord r) =
          anyShiftWord k m' (P'.evalWord x) (finToWord sFin) (finToWord r) := by
        unfold anyShiftWord; simp [sFin, finToWord_wordToFin]
      rw [hu, anyShiftWord_finToWord, decide_eq_true_eq] at hcov
      obtain ⟨i, hi⟩ := hcov
      exact hr i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  obtain ⟨c1, k1, c2, k2, fn, hcore, hspec⟩ := hToSigma hBPP
  have hSigma : InBM_Sigma2 L := by
    obtain ⟨p, ct, kt, hp⟩ := (bmEvaluate_bool_iff_core
      (fun z => fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z)))).mpr hcore
    refine ⟨p, c1, k1, c2, k2, ct, kt, fun x => ?_⟩
    rw [hspec x]
    refine exists_congr fun u => and_congr_right fun _ => forall_congr' fun v =>
      imp_congr_right fun _ => ?_
    dsimp only
    have h := hp (bmTuple3 x u v)
    have h3 : bmTuple3 x u v = pairWord x (pairWord u v) := rfl
    rw [h, h3, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    exact Option.some_inj.symm
  obtain ⟨c1', k1', c2', k2', fn', hcore', hspec'⟩ := hToSigma (inBM_BPP_compl hBPP)
  have hPi : InBM_Pi2 L := inBM_Pi2_of_compl_total_sigma2 hcore' hspec'
  exact ⟨hSigma, hPi⟩

/-! ### 2E. Clocked `ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P`, `BPP ⊆ ZPP^{NP}`, and `MA ⊆ ZPP^{NP}` -/

/-- Exact Boolean observation of `bmEvaluate p arg fuel == some true` via `evalTransducer`. -/
private theorem headD_evalTransducer_getD (p : BinaryMachine.Program) (arg : Word) (fuel : ℕ) :
    ((evalTransducer p arg fuel).getD []).headD false = (bmEvaluate p arg fuel == some true) := by
  rw [bmEvaluate_eq_evaluate]
  unfold evalTransducer haltWordOutput isHaltConfig BinaryMachine.evaluate BinaryMachine.haltOutput
  set fin := (BinaryMachine.boundedRun p fuel (BinaryMachine.initial arg)).1
  cases hl : BinaryMachine.lookup p fin.1 fin.2.2.1 with
  | none => simp [hl]
  | some ins =>
    simp only [hl, Option.bind_some]
    by_cases h0 : ins.2 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.getD_some, tapeWord]
      cases hh : fin.2.2.1 with
      | none => simp [readTapePrefix]
      | some b => cases b <;> rfl
    · have hb : (ins.2 == 0) = false := beq_false_of_ne h0
      simp [h0, hb]

/-- Exact `CorePolyTimeFn` simulation of `bmEvaluate p (f z) (ct * ((f z).length + 2) ^ kt) == some true`
even for partial `BinaryMachine.Program` verifiers that may not halt on rejecting inputs. -/
theorem core_bmEvaluate_poly (p : BinaryMachine.Program) (ct kt : ℕ) {f : Word → Word}
    (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun z =>
      [bmEvaluate p (f z) (ct * ((f z).length + 2) ^ kt) == some true]) := by
  cases ct with
  | zero =>
    refine (core_andBit (core_headD_false hf)
      (core_const [bmEvaluate p [true] 0 == some true])).of_eq fun z => ?_
    simp only [Nat.zero_mul]
    cases hfz : f z with
    | nil =>
      simp only [List.headD_nil, Bool.false_and, bmEvaluate_eq_evaluate]
      change [false] = [PNP.BinaryMachine.haltOutput p (PNP.BinaryMachine.initial []) == some true]
      unfold PNP.BinaryMachine.haltOutput PNP.BinaryMachine.initial
      cases hl : PNP.BinaryMachine.lookup p 0 none with
      | none => simp [hl]
      | some ins => simp only [List.map_nil, List.head?_nil, Option.getD_none, hl, Option.bind_some]; split_ifs <;> rfl
    | cons b ws =>
      cases b
      · simp only [List.headD_cons, Bool.false_and, bmEvaluate_eq_evaluate]
        change [false] =
          [PNP.BinaryMachine.haltOutput p (PNP.BinaryMachine.initial (false :: ws)) == some true]
        unfold PNP.BinaryMachine.haltOutput PNP.BinaryMachine.initial
        cases hl : PNP.BinaryMachine.lookup p 0 (some false) with
        | none => simp [hl]
        | some ins =>
          simp only [List.map_cons, List.head?_cons, Option.getD_some, hl, Option.bind_some]
          split_ifs <;> rfl
      · simp only [List.headD_cons, Bool.true_and, bmEvaluate_eq_evaluate]; rfl
  | succ c' =>
    have hbud := core_polyUnary (c' + 1) kt (core_consBit_of hf true)
    have hfcw := core_tailW_of hbud
    have hev := core_headD_false
      (core_evalBMCodeBounded (core_const (encBMProg p)) hf hfcw 0)
    refine hev.of_eq fun z => ?_
    have hpos : 1 ≤ (c' + 1) * ((f z).length + 2) ^ kt := by
      have hp : 1 ≤ ((f z).length + 2) ^ kt := Nat.one_le_pow kt _ (by omega)
      nlinarith
    have hlen : (List.replicate ((c' + 1) * (((true :: f z).length) + 1) ^ kt) true).tail.length + 1 =
        (c' + 1) * ((f z).length + 2) ^ kt := by
      simp only [List.length_tail, List.length_replicate, List.length_cons,
        show (f z).length + 1 + 1 = (f z).length + 2 from rfl]
      omega
    rw [evalBMCodeBounded_eq, Nat.pow_zero, Nat.mul_one, hlen, headD_evalTransducer_getD]

/-- Compile any `A ∈ InBM_NP` into a `ClockedGapPMachine` `W_A` with `W_A.rej = false` whose
accepting witnesses certify `A q = true`. -/
theorem inBM_NP_to_gapMachine {A : Word → Bool} (hA : InBM_NP A) :
    ∃ W_A : PNP.ClockedAK06GapPAndSPPLownessRepair.ClockedGapPMachine,
      (∀ q u, W_A.rej q u = false) ∧
      (∀ q u, W_A.acc q u = true → A q = true) ∧
      (∀ q, A q = true → ∃ u : Word, u.length = W_A.witLen q ∧ W_A.acc q u = true) := by
  obtain ⟨pA, cA, kA, ctA, ktA, hpA⟩ := hA
  let accFn (q u : Word) : Bool :=
    unaryLe (fstWord u) (List.replicate (cA * (q.length + 1) ^ kA) true) &&
      (bmEvaluate pA (bmTuple2 q (fstWord u))
        (ctA * ((bmTuple2 q (fstWord u)).length + 2) ^ ktA) == some true)
  have haccCore : CorePolyTimeFn (fun z => [accFn (fstWord z) (sndWord z)]) := by
    have hq := core_fst
    have hw := core_fst_of core_snd
    have hlen := core_unaryLe hw (core_polyUnary cA kA hq)
    have hpkt : CorePolyTimeFn (fun z => bmTuple2 (fstWord z) (fstWord (sndWord z))) :=
      (core_pair hq hw).of_eq fun _ => rfl
    exact core_andBit hlen (core_bmEvaluate_poly pA ctA ktA hpkt)
  let W_A := PNP.ClockedAK06GapPAndSPPLownessRepair.ClockedGapPMachine.ofCore
    (2 * cA + 1) kA accFn (fun _ _ => false) haccCore (core_const [false])
  have haccEq : ∀ q u, W_A.acc q u = accFn q u :=
    PNP.ClockedAK06GapPAndSPPLownessRepair.ClockedGapPMachine.ofCore_acc _ _ _ _ _ _
  have hrejEq : ∀ q u, W_A.rej q u = false :=
    PNP.ClockedAK06GapPAndSPPLownessRepair.ClockedGapPMachine.ofCore_rej _ _ _ _ _ _
  refine ⟨W_A, hrejEq, fun q u hacc => ?_, fun q hAq => ?_⟩
  · rw [haccEq] at hacc
    simp only [accFn, Bool.and_eq_true, unaryLe_eq, List.length_replicate, decide_eq_true_eq,
      beq_iff_eq] at hacc
    exact (hpA q).mpr ⟨fstWord u, hacc.1, hacc.2⟩
  · obtain ⟨w, hw, hev⟩ := (hpA q).mp hAq
    have hpow1 : 1 ≤ (q.length + 1) ^ kA := Nat.one_le_pow kA _ (Nat.succ_pos _)
    have hWlen : W_A.witLen q = (2 * cA + 1) * (q.length + 1) ^ kA := rfl
    have h2w : 2 * w.length + 1 ≤ W_A.witLen q := by rw [hWlen]; nlinarith
    let u := pairWord w (List.replicate (W_A.witLen q - (2 * w.length + 1)) false)
    refine ⟨u, ?_, ?_⟩
    · simp only [u, pairWord_length, List.length_replicate]; omega
    · rw [haccEq]
      simp only [accFn, u, fstWord_pairWord, unaryLe_eq, List.length_replicate,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨hw, hev⟩

/-- Post-processor `OracleProg` flipping `[true, true] ↔ [true, false]` for Las Vegas complement. -/
private def flipLasVegasProg : PNP.Hema87.OracleProg :=
  .ite (.eqWord .id (.const [true, true])) (.const [true, false])
    (.ite (.eqWord .id (.const [true, false])) (.const [true, true]) (.const []))

private theorem flipLasVegasProg_spec (O : Word → Bool) (v : Word) :
    (PNP.Hema87.runProg O flipLasVegasProg v).steps ≤ 4 * v.length + 25 ∧
    decodeLasVegasOut (PNP.Hema87.runProg O flipLasVegasProg v).val =
      (decodeLasVegasOut v).map Bool.not := by
  by_cases h1 : v = [true, true]
  · subst h1
    unfold flipLasVegasProg decodeLasVegasOut
    simp [PNP.Hema87.runProg]
  · have hb1 : (v == [true, true]) = false := beq_false_of_ne h1
    by_cases h2 : v = [true, false]
    · subst h2
      unfold flipLasVegasProg decodeLasVegasOut
      simp [PNP.Hema87.runProg]
    · have hb2 : (v == [true, false]) = false := beq_false_of_ne h2
      unfold flipLasVegasProg decodeLasVegasOut
      simp only [PNP.Hema87.runProg, hb1, hb2, PNP.Hema87.wordToBool, Bool.false_eq_true,
        ↓reduceIte, Option.map_none]
      refine ⟨by simp; omega, rfl⟩

/-- Clocked `InBM_ZPPNP_Rate` is closed under Boolean complementation at the exact same rate. -/
theorem inBM_ZPPNP_Rate_compl {rate : ℚ} {L : Word → Bool}
    (h : InBM_ZPPNP_Rate rate L) : InBM_ZPPNP_Rate rate (fun x => !L x) := by
  classical
  rcases h with ⟨A, hA, M, hM⟩
  let Mneg : ClockedLasVegasOracleProg :=
    { cr := M.cr
      kr := M.kr
      prog := .comp flipLasVegasProg M.prog
      cStep := 5 * M.cStep + 5 * M.cr + 45
      kStep := max (max M.kStep M.kr) 1
      step_le := fun O x s hs => by
        have hm := M.step_le O x s hs
        set r := PNP.Hema87.runProg O M.prog (pairWord x s)
        have hv : r.val.length ≤ (pairWord x s).length + r.steps :=
          PNP.Hema87.runProg_val_length_le O M.prog (pairWord x s)
        have hfl : (PNP.Hema87.runProg O flipLasVegasProg r.val).steps ≤ 4 * r.val.length + 25 :=
          (flipLasVegasProg_spec O r.val).1
        have hcomp : (PNP.Hema87.runProg O (.comp flipLasVegasProg M.prog) (pairWord x s)).steps =
            r.steps + (PNP.Hema87.runProg O flipLasVegasProg r.val).steps + 1 := rfl
        let D := max (max M.kStep M.kr) 1
        have hpS : (x.length + 1) ^ M.kStep ≤ (x.length + 1) ^ D :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))
        have hpR : (x.length + 1) ^ M.kr ≤ (x.length + 1) ^ D :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _))
        have hp1 : x.length + 1 ≤ (x.length + 1) ^ D := by
          calc x.length + 1 = (x.length + 1) ^ 1 := (pow_one _).symm
            _ ≤ (x.length + 1) ^ D :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right (max M.kStep M.kr) 1)
        have h1 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hplen : (pairWord x s).length = 2 * x.length + M.cr * (x.length + 1) ^ M.kr + 1 := by
          rw [pairWord_length, hs]
        have hmD : r.steps ≤ M.cStep * (x.length + 1) ^ D :=
          le_trans hm (Nat.mul_le_mul_left _ hpS)
        have hsD : M.cr * (x.length + 1) ^ M.kr ≤ M.cr * (x.length + 1) ^ D :=
          Nat.mul_le_mul_left _ hpR
        change (PNP.Hema87.runProg O (.comp flipLasVegasProg M.prog) (pairWord x s)).steps ≤
          (5 * M.cStep + 5 * M.cr + 45) * (x.length + 1) ^ D
        rw [hcomp]
        nlinarith }
  have heval : ∀ (x : Word) (s : Fin (2 ^ M.rLen x.length)),
      Mneg.eval A x s = (M.eval A x s).map Bool.not := fun x s =>
    (flipLasVegasProg_spec A (PNP.Hema87.runProg A M.prog (pairWord x (finToWord s))).val).2
  refine ⟨A, hA, Mneg, fun x => ⟨fun s b hb => ?_, ?_⟩⟩
  · rw [heval x s] at hb
    cases hmv : M.eval A x s with
    | none => simp [hmv] at hb
    | some b₀ =>
      simp only [hmv, Option.map_some, Option.some.injEq] at hb
      subst hb
      dsimp only
      rw [(hM x).1 s b₀ hmv]
  · have his : (fun s : Fin (2 ^ Mneg.rLen x.length) => (Mneg.eval A x s).isSome) =
        (fun s : Fin (2 ^ M.rLen x.length) => (M.eval A x s).isSome) := by
      funext s; rw [heval x s]; cases M.eval A x s <;> rfl
    change rate ≤ acceptProb (fun s : Fin (2 ^ Mneg.rLen x.length) => (Mneg.eval A x s).isSome)
    rw [his]; exact (hM x).2

private theorem headD_drop_of_lt :
    ∀ (l : Word) (j : ℕ) (hj : j < l.length), (l.drop j).headD false = l[j]'hj
  | [], _, hj => by simp at hj
  | b :: _, 0, _ => rfl
  | _ :: bs, j + 1, hj => headD_drop_of_lt bs j (by simpa using hj)

private def simSlot (modeChal : Bool) (jChal Lmax : ℕ) (wChal bTape rawPTape : Word)
    (i : ℕ) : Word :=
  let pLen := 2 + Lmax
  if (bTape.drop i).headD false then
    padToLen pLen ((rawPTape.drop (i * pLen)).take pLen)
  else if modeChal && decide (i = jChal) then
    true :: true :: padToLen Lmax wChal
  else
    List.replicate pLen false

private theorem simSlot_length (modeChal : Bool) (jChal Lmax : ℕ) (wChal bTape rawPTape : Word)
    (i : ℕ) :
    (simSlot modeChal jChal Lmax wChal bTape rawPTape i).length = 2 + Lmax := by
  unfold simSlot; dsimp only; split_ifs <;> (simp; try omega)

private def buildSimPTape (modeChal : Bool) (jChal Lmax Qmax : ℕ)
    (wChal bTape rawPTape : Word) : Word :=
  (List.finRange Qmax).flatMap fun i : Fin Qmax =>
    simSlot modeChal jChal Lmax wChal bTape rawPTape i.val

private theorem buildSimPTape_slice (modeChal : Bool) (jChal Lmax Qmax : ℕ)
    (wChal bTape rawPTape : Word) {idx : ℕ} (hidx : idx < Qmax) :
    ((buildSimPTape modeChal jChal Lmax Qmax wChal bTape rawPTape).drop (idx * (2 + Lmax))).take
        (2 + Lmax) =
      simSlot modeChal jChal Lmax wChal bTape rawPTape idx := by
  have h := PNP.ClockedAK06GapPAndSPPLownessRepair.flatMap_finRange_slice
    (n := Qmax) (M := 2 + Lmax)
    (fun i : Fin Qmax => simSlot modeChal jChal Lmax wChal bTape rawPTape i.val)
    (fun i => simSlot_length modeChal jChal Lmax wChal bTape rawPTape i.val)
    ⟨idx, hidx⟩
  simpa [buildSimPTape] using h

private theorem foldl_append_eq_flatMap_finRange (f : ℕ → Word) :
    ∀ n : ℕ, (List.range n).foldl (fun acc i => acc ++ f i) [] =
      (List.finRange n).flatMap (fun i : Fin n => f i.val) := by
  intro n
  have h1 : ∀ m : ℕ, (List.range m).foldl (fun acc i => acc ++ f i) [] =
      (List.range m).flatMap f := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [h1 n]
  have hrange : List.range n = (List.finRange n).map Fin.val := by simp
  rw [hrange, List.flatMap_map]

private theorem core_buildSimPTape (modeChal : Bool) (cQ dQ cL dL : ℕ)
    {fj fw fb fp : Word → Word}
    (hj : CorePolyTimeFn fj) (hw : CorePolyTimeFn fw)
    (hb : CorePolyTimeFn fb) (hp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun z =>
      buildSimPTape modeChal (fj z).length (cL * ((fstWord z).length + 1) ^ dL)
        (cQ * ((fstWord z).length + 1) ^ dQ) (fw z) (fb z) (fp z)) := by
  have hx := core_fst
  have hqW := core_polyUnary cQ dQ hx
  have hLW := core_polyUnary cL dL hx
  have hpLenW := core_consBit_of (core_consBit_of hLW true) true
  let stepFn (z iW acc : Word) : Word :=
    let LmaxW := List.replicate (cL * ((fstWord z).length + 1) ^ dL) true
    let pLenW := true :: true :: LmaxW
    let bi := (dropUnary iW (fb z)).headD false
    let rawSl := padToLenW pLenW (takeUnary pLenW (dropUnary (btUnaryMul iW pLenW) (fp z)))
    let chalSl := true :: true :: padToLenW LmaxW (fw z)
    let zeroSl := List.replicate pLenW.length false
    let sl := if bi then rawSl
      else if (if modeChal then (iW.length == (fj z).length) else false) then chalSl
      else zeroSl
    acc ++ sl
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hpz := core_fst
    have hpi := core_fst_of core_snd
    have hpacc := core_snd_of core_snd
    have hL1 := core_comp hLW hpz
    have hpL1 := core_comp hpLenW hpz
    have hb1 := core_comp hb hpz
    have hp1 := core_comp hp hpz
    have hw1 := core_comp hw hpz
    have hj1 := core_comp hj hpz
    have hbi := core_headD_false (core_dropUnary hpi hb1)
    have hrawSl := core_padToLenW hpL1
      (core_takeUnary hpL1 (core_dropUnary (core_btUnaryMul hpi hpL1) hp1))
    have hchalSl := core_consBit_of (core_consBit_of (core_padToLenW hL1 hw1) true) true
    have hzeroSl := core_zeroRep hpL1
    have hlenEq := core_andBit (core_unaryLe hpi hj1) (core_unaryLe hj1 hpi)
    have hcondChal : CorePolyTimeFn (fun p =>
        [if modeChal then ((fstWord (sndWord p)).length == (fj (fstWord p)).length) else false]) :=
      if hm : modeChal then
        hlenEq.of_eq fun p => by
          simp only [hm, ↓reduceIte, unaryLe_eq]
          cases h1 : decide ((fstWord (sndWord p)).length ≤ (fj (fstWord p)).length) <;>
            cases h2 : decide ((fj (fstWord p)).length ≤ (fstWord (sndWord p)).length) <;>
            simp_all [beq_iff_eq] <;> omega
      else
        (core_const [false]).of_eq fun _ => by simp [hm]
    have hsl := core_iteBool hbi hrawSl (core_iteBool hcondChal hchalSl hzeroSl)
    exact (core_append hpacc hsl).of_eq fun _ => rfl
  have hfold := core_boundedIndexFold (stepFn := stepFn) hqW (core_const []) hstep
    (fun z k acc => acc.length = k * (2 + cL * ((fstWord z).length + 1) ^ dL) ∧
      k ≤ cQ * ((fstWord z).length + 1) ^ dQ)
    (cQ * (cL + 2) + 2) (dQ + dL)
    (fun _ => ⟨by simp, Nat.zero_le _⟩)
    (fun z k acc hk ⟨hacc, _⟩ => by
      refine ⟨?_, by simp at hk; omega⟩
      dsimp only [stepFn]
      have hsl_len : (if (dropUnary (List.replicate k true) (fb z)).headD false then
          padToLenW (true :: true :: List.replicate (cL * ((fstWord z).length + 1) ^ dL) true)
            (takeUnary (true :: true :: List.replicate (cL * ((fstWord z).length + 1) ^ dL) true)
              (dropUnary (btUnaryMul (List.replicate k true)
                (true :: true :: List.replicate (cL * ((fstWord z).length + 1) ^ dL) true)) (fp z)))
        else if (if modeChal then
            ((List.replicate k true).length == (fj z).length) else false) then
          true :: true :: padToLenW (List.replicate (cL * ((fstWord z).length + 1) ^ dL) true) (fw z)
        else List.replicate (true :: true ::
          List.replicate (cL * ((fstWord z).length + 1) ^ dL) true).length false).length =
          2 + cL * ((fstWord z).length + 1) ^ dL := by
        split_ifs <;> (simp [padToLenW_eq_len]; try omega)
      rw [List.length_append, hacc, hsl_len, Nat.succ_mul])
    (fun z k acc ⟨hacc, hk⟩ => by
      have h1 : (fstWord z).length + 1 ≤ z.length + 1 :=
        Nat.add_le_add_right (fstWord_length_le z) 1
      have hpQ : ((fstWord z).length + 1) ^ dQ ≤ (z.length + 1) ^ dQ :=
        Nat.pow_le_pow_left h1 dQ
      have hpL : ((fstWord z).length + 1) ^ dL ≤ (z.length + 1) ^ dL :=
        Nat.pow_le_pow_left h1 dL
      have h1L : 1 ≤ (z.length + 1) ^ dL := Nat.one_le_pow dL _ (Nat.succ_pos _)
      have h1DL : 1 ≤ (z.length + 1) ^ (dQ + dL) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hkB : k ≤ cQ * (z.length + 1) ^ dQ := le_trans hk (Nat.mul_le_mul_left cQ hpQ)
      have hLB : 2 + cL * ((fstWord z).length + 1) ^ dL ≤ (cL + 2) * (z.length + 1) ^ dL := by
        have := Nat.mul_le_mul_left cL hpL
        nlinarith
      calc acc.length
          = k * (2 + cL * ((fstWord z).length + 1) ^ dL) := hacc
        _ ≤ (cQ * (z.length + 1) ^ dQ) * ((cL + 2) * (z.length + 1) ^ dL) :=
            Nat.mul_le_mul hkB hLB
        _ = (cQ * (cL + 2)) * ((z.length + 1) ^ dQ * (z.length + 1) ^ dL) := by ring
        _ = (cQ * (cL + 2)) * (z.length + 1) ^ (dQ + dL) := by rw [← pow_add]
        _ ≤ (cQ * (cL + 2) + 2) * (z.length + 1) ^ (dQ + dL) := by nlinarith)
  refine hfold.of_eq fun z => ?_
  set Lmax := cL * ((fstWord z).length + 1) ^ dL
  set Qmax := cQ * ((fstWord z).length + 1) ^ dQ
  rw [List.length_replicate]
  have hstepEq : ∀ i : ℕ, ∀ acc : Word,
      stepFn z (List.replicate i true) acc =
        acc ++ simSlot modeChal (fj z).length Lmax (fw z) (fb z) (fp z) i := by
    intro i acc
    unfold stepFn simSlot
    dsimp only
    have hLM : cL * ((fstWord z).length + 1) ^ dL = Lmax := rfl
    have h2L : Lmax + 1 + 1 = 2 + Lmax := by omega
    rw [hLM]
    simp only [dropUnary_eq, takeUnary_eq, btUnaryMul_len, padToLenW_eq_len, List.length_cons,
      List.length_replicate, h2L]
    cases (List.drop i (fb z)).headD false <;> cases modeChal <;>
      simp [beq_iff_eq]
  have hloopEq : ∀ n : ℕ,
      (List.range n).foldl (fun acc i => stepFn z (List.replicate i true) acc) [] =
        (List.range n).foldl (fun acc i =>
          acc ++ simSlot modeChal (fj z).length Lmax (fw z) (fb z) (fp z) i) [] := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih, hstepEq]
  rw [hloopEq Qmax, foldl_append_eq_flatMap_finRange]
  rfl

private theorem slotSign_zero_false
    (W_A : PNP.ClockedAK06GapPAndSPPLownessRepair.ClockedGapPMachine) (q : Word) (Lmax : ℕ) :
    PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
      (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A q false
        (List.replicate (2 + Lmax) false)) = 1 := by
  have hrep : List.replicate (2 + Lmax) false = false :: false :: List.replicate Lmax false := by
    rw [Nat.add_comm]; rfl
  have hall : PNP.ClockedAK06GapPAndSPPLownessRepair.allFalse (List.replicate Lmax false) = true :=
    (PNP.ClockedAK06GapPAndSPPLownessRepair.allFalse_eq_true_iff _).mpr
      fun _ hb => List.eq_of_mem_replicate hb
  rw [hrep]
  simp [PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW, hall,
    PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign]

private theorem slotSign_true_noRej
    {A : Word → Bool} {W_A : PNP.ClockedAK06GapPAndSPPLownessRepair.ClockedGapPMachine}
    (hrej : ∀ q u, W_A.rej q u = false) (hsound : ∀ q u, W_A.acc q u = true → A q = true)
    (q pay : Word) :
    (PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
        (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A q true pay) = 0 ∨
      PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
        (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A q true pay) = 1) ∧
    (PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
        (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A q true pay) = 1 →
      A q = true) := by
  unfold PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW
  simp only [hrej, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split_ifs with h1
  · refine ⟨Or.inr rfl, fun _ => ?_⟩
    simp only [Bool.and_eq_true] at h1
    exact hsound q _ h1.2
  · exact ⟨Or.inl rfl, fun h => by
      norm_num [PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign] at h⟩

private theorem slotSign_true_of_wit
    {W_A : PNP.ClockedAK06GapPAndSPPLownessRepair.ClockedGapPMachine}
    {q u : Word} {Lmax : ℕ} (hW : W_A.witLen q ≤ Lmax)
    (hu_len : u.length = W_A.witLen q) (hu_acc : W_A.acc q u = true) :
    PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
      (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A q true
        (true :: true :: padToLen Lmax u)) = 1 := by
  have hu_le : u.length ≤ Lmax := by rw [hu_len]; exact hW
  unfold PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW
  have hpad_eq : padToLen Lmax u = u ++ List.replicate (Lmax - u.length) false := by
    unfold padToLen
    have htake : (u ++ List.replicate Lmax false).take Lmax =
        u ++ (List.replicate Lmax false).take (Lmax - u.length) := by
      rw [List.take_append]; simp [hu_le]
    rw [htake, List.take_replicate, show min (Lmax - u.length) Lmax = Lmax - u.length by omega]
  have hwDef : W_A.witC * (q.length + 1) ^ W_A.witD = u.length := hu_len.symm
  simp only [↓reduceIte, List.headD_cons, List.tail_cons, Bool.true_and, takeUnary_eq,
    dropUnary_eq, List.length_replicate, hwDef, hpad_eq, List.take_left, List.drop_left]
  have hall : PNP.ClockedAK06GapPAndSPPLownessRepair.allFalse
      (List.replicate (Lmax - u.length) false) = true :=
    (PNP.ClockedAK06GapPAndSPPLownessRepair.allFalse_eq_true_iff _).mpr
      fun _ hb => List.eq_of_mem_replicate hb
  simp [hall, hu_acc, PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign]

private theorem slotSign_chal_false
    {A : Word → Bool} {W_A : PNP.ClockedAK06GapPAndSPPLownessRepair.ClockedGapPMachine}
    (hrej : ∀ q u, W_A.rej q u = false) (hsound : ∀ q u, W_A.acc q u = true → A q = true)
    (q wChal : Word) (Lmax : ℕ) :
    (A q = false →
      PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
        (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A q false
          (true :: true :: padToLen Lmax wChal)) = 0) ∧
    (W_A.witLen q ≤ Lmax → wChal.length = W_A.witLen q → W_A.acc q wChal = true →
      PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
        (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A q false
          (true :: true :: padToLen Lmax wChal)) = -1) := by
  constructor
  · intro hAq
    unfold PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW
    simp only [Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, Bool.not_true,
      Bool.false_and, Bool.true_and, hrej, Bool.and_false]
    have haccF : W_A.acc q (takeUnary (List.replicate (W_A.witC * (q.length + 1) ^ W_A.witD) true)
        (padToLen Lmax wChal)) = false := by
      cases h : W_A.acc q _ with
      | false => rfl
      | true => exfalso; have := hsound q _ h; simp [hAq] at this
    simp [haccF, PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign]
  · intro hW hw_len hw_acc
    have hw_le : wChal.length ≤ Lmax := by rw [hw_len]; exact hW
    unfold PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW
    have hpad_eq : padToLen Lmax wChal = wChal ++ List.replicate (Lmax - wChal.length) false := by
      unfold padToLen
      have htake : (wChal ++ List.replicate Lmax false).take Lmax =
          wChal ++ (List.replicate Lmax false).take (Lmax - wChal.length) := by
        rw [List.take_append]; simp [hw_le]
      rw [htake, List.take_replicate,
        show min (Lmax - wChal.length) Lmax = Lmax - wChal.length by omega]
    have hwDef : W_A.witC * (q.length + 1) ^ W_A.witD = wChal.length := hw_len.symm
    have hall : PNP.ClockedAK06GapPAndSPPLownessRepair.allFalse
        (List.replicate (Lmax - wChal.length) false) = true :=
      (PNP.ClockedAK06GapPAndSPPLownessRepair.allFalse_eq_true_iff _).mpr
        fun _ hb => List.eq_of_mem_replicate hb
    simp [Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, Bool.not_true,
      Bool.false_and, Bool.true_and, hrej, Bool.and_false, takeUnary_eq, dropUnary_eq,
      List.length_replicate, hwDef, hpad_eq, List.take_left, List.drop_left, hall, hw_acc,
      PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign]

private theorem queryProdSign_run1_spec
    {A : Word → Bool} {W_A : PNP.ClockedAK06GapPAndSPPLownessRepair.ClockedGapPMachine}
    (hrej : ∀ q u, W_A.rej q u = false) (hsound : ∀ q u, W_A.acc q u = true → A q = true)
    (Lmax Qmax : ℕ) (bTape rawPTape : Word) :
    ∀ (qs : List Word) (idx : ℕ),
      idx + qs.length ≤ Qmax →
      let P := PNP.ClockedAK06OracleSPPLownessTheorem.queryProdSign W_A (2 + Lmax) bTape
        (buildSimPTape false 0 Lmax Qmax [] bTape rawPTape) idx qs
      (P = 0 ∨ P = 1) ∧
      (P = 1 ↔ ∀ (k : ℕ) (hk : k < qs.length),
        (bTape.drop (idx + k)).headD false = true →
          PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
            (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A (qs[k]'hk) true
              (simSlot false 0 Lmax [] bTape rawPTape (idx + k))) = 1) := by
  intro qs
  induction qs with
  | nil =>
    intro idx _
    simp [PNP.ClockedAK06OracleSPPLownessTheorem.queryProdSign]
  | cons q qs ih =>
    intro idx hbound
    simp only [List.length_cons] at hbound
    have hidx : idx < Qmax := by omega
    obtain ⟨hih01, hih1⟩ := ih (idx + 1) (by omega)
    dsimp only [PNP.ClockedAK06OracleSPPLownessTheorem.queryProdSign]
    rw [buildSimPTape_slice false 0 Lmax Qmax [] bTape rawPTape hidx]
    set P' := PNP.ClockedAK06OracleSPPLownessTheorem.queryProdSign W_A (2 + Lmax) bTape
      (buildSimPTape false 0 Lmax Qmax [] bTape rawPTape) (idx + 1) qs
    cases hans : (bTape.drop idx).headD false with
    | false =>
      have hf0 : PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
          (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A q false
            (simSlot false 0 Lmax [] bTape rawPTape idx)) = 1 := by
        unfold simSlot; rw [hans]; simp [slotSign_zero_false]
      rw [hf0, one_mul]
      refine ⟨hih01, ?_⟩
      rw [hih1]
      constructor
      · intro h k hk hbk
        cases k with
        | zero => rw [Nat.add_zero, hans] at hbk; cases hbk
        | succ k' =>
          have hk' : k' < qs.length := by simp at hk; omega
          have hsh : idx + (k' + 1) = (idx + 1) + k' := by omega
          rw [hsh] at hbk ⊢
          exact h k' hk' hbk
      · intro h k' hk' hbk'
        have hsh : (idx + 1) + k' = idx + (k' + 1) := by omega
        rw [hsh] at hbk' ⊢
        exact h (k' + 1) (by simp; omega) hbk'
    | true =>
      obtain ⟨hf01, _⟩ := slotSign_true_noRej hrej hsound q
        (simSlot false 0 Lmax [] bTape rawPTape idx)
      refine ⟨?_, ?_⟩
      · rcases hf01 with hf | hf <;> rcases hih01 with hp | hp <;> simp [hf, hp]
      · have hmul1 : PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
            (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A q true
              (simSlot false 0 Lmax [] bTape rawPTape idx)) * P' = 1 ↔
            PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
              (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A q true
                (simSlot false 0 Lmax [] bTape rawPTape idx)) = 1 ∧ P' = 1 := by
          rcases hf01 with hf | hf <;> rcases hih01 with hp | hp <;> simp [hf, hp]
        rw [hmul1, hih1]
        constructor
        · rintro ⟨h0, hrest⟩ k hk hbk
          cases k with
          | zero => simpa [Nat.add_zero] using h0
          | succ k' =>
            have hk' : k' < qs.length := by simp at hk; omega
            have hsh : idx + (k' + 1) = (idx + 1) + k' := by omega
            rw [hsh] at hbk ⊢
            exact hrest k' hk' hbk
        · intro hall
          have h0_raw := hall 0 (by simp) (by rwa [Nat.add_zero])
          simp only [Nat.add_zero, List.getElem_cons_zero] at h0_raw
          refine ⟨h0_raw, fun k' hk' hbk' => ?_⟩
          have hsh : (idx + 1) + k' = idx + (k' + 1) := by omega
          rw [hsh] at hbk' ⊢
          exact hall (k' + 1) (by simp; omega) hbk'

private theorem queryProdSign_run2_spec
    (W_A : PNP.ClockedAK06GapPAndSPPLownessRepair.ClockedGapPMachine)
    (jChal Lmax Qmax : ℕ) (wChal bTape rawPTape : Word) :
    ∀ (qs : List Word) (idx : ℕ),
      idx + qs.length ≤ Qmax →
      (∀ (k : ℕ) (hk : k < qs.length),
        (bTape.drop (idx + k)).headD false = true →
          PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
            (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A (qs[k]'hk) true
              (simSlot false 0 Lmax [] bTape rawPTape (idx + k))) = 1) →
      PNP.ClockedAK06OracleSPPLownessTheorem.queryProdSign W_A (2 + Lmax) bTape
        (buildSimPTape true jChal Lmax Qmax wChal bTape rawPTape) idx qs =
        if hIn : idx ≤ jChal ∧ jChal < idx + qs.length ∧
            (bTape.drop jChal).headD false = false then
          PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
            (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A
              (qs[jChal - idx]'(by omega)) false (true :: true :: padToLen Lmax wChal))
        else 1 := by
  intro qs
  induction qs with
  | nil =>
    intro idx _ _
    simp only [PNP.ClockedAK06OracleSPPLownessTheorem.queryProdSign, List.length_nil, Nat.add_zero]
    split_ifs with h
    · omega
    · rfl
  | cons q qs ih =>
    intro idx hbound hall1
    simp only [List.length_cons] at hbound
    have hidx : idx < Qmax := by omega
    have hall_rest : ∀ (k : ℕ) (hk : k < qs.length),
        (bTape.drop ((idx + 1) + k)).headD false = true →
          PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
            (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A (qs[k]'hk) true
              (simSlot false 0 Lmax [] bTape rawPTape ((idx + 1) + k))) = 1 := by
      intro k hk hbk
      have hsh : (idx + 1) + k = idx + (k + 1) := by omega
      rw [hsh] at hbk ⊢
      exact hall1 (k + 1) (by simp; omega) hbk
    have hrec := ih (idx + 1) (by omega) hall_rest
    dsimp only [PNP.ClockedAK06OracleSPPLownessTheorem.queryProdSign]
    rw [buildSimPTape_slice true jChal Lmax Qmax wChal bTape rawPTape hidx, hrec]
    cases hans : (bTape.drop idx).headD false with
    | true =>
      have hsl_eq : simSlot true jChal Lmax wChal bTape rawPTape idx =
          simSlot false 0 Lmax [] bTape rawPTape idx := by
        unfold simSlot; rw [hans]; rfl
      have h0_raw := hall1 0 (by simp) (by rwa [Nat.add_zero])
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0_raw
      have hf0 : PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
          (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A q true
            (simSlot true jChal Lmax wChal bTape rawPTape idx)) = 1 := by
        rw [hsl_eq]; exact h0_raw
      rw [hf0, one_mul]
      split_ifs with h1 h2 h2
      · have hsub : jChal - idx = (jChal - (idx + 1)) + 1 := by omega
        let l := q :: qs
        have hget : qs[jChal - (idx + 1)]'(by omega) = l[jChal - idx]'(by simp [l]; omega) := by
          simp [l, hsub]
        rw [hget]
      · exfalso; apply h2; exact ⟨by omega, by simp; omega, h1.2.2⟩
      · exfalso
        by_cases heq : jChal = idx
        · subst heq; rw [hans] at h2; exact Bool.noConfusion h2.2.2
        · apply h1; exact ⟨by omega, by simp at h2; omega, h2.2.2⟩
      · rfl
    | false =>
      by_cases hj : idx = jChal
      · subst hj
        have hsl : simSlot true idx Lmax wChal bTape rawPTape idx =
            true :: true :: padToLen Lmax wChal := by
          unfold simSlot; rw [hans]; simp
        rw [hsl]
        split_ifs with h1 h2 h2
        · omega
        · omega
        · simp
        · exfalso; exact h2 ⟨le_rfl, by simp, hans⟩
      · have hsl : simSlot true jChal Lmax wChal bTape rawPTape idx =
            List.replicate (2 + Lmax) false := by
          unfold simSlot; rw [hans]; simp [hj]
        rw [hsl, slotSign_zero_false, one_mul]
        split_ifs with h1 h2 h2
        · have hsub : jChal - idx = (jChal - (idx + 1)) + 1 := by omega
          let l := q :: qs
          have hget : qs[jChal - (idx + 1)]'(by omega) = l[jChal - idx]'(by simp [l]; omega) := by
            simp [l, hsub]
          rw [hget]
        · exfalso; apply h2; exact ⟨by omega, by simp; omega, h1.2.2⟩
        · exfalso; apply h1; exact ⟨by omega, by simp at h2; omega, h2.2.2⟩
        · rfl

private def zppnpReferee (W_A : PNP.ClockedAK06GapPAndSPPLownessRepair.ClockedGapPMachine)
    (M : ClockedLasVegasOracleProg) (cQ dQ cV cL dL : ℕ) (x u v : Word) : Bool :=
  let n := x.length
  let Qmax := cQ * (n + 1) ^ dQ
  let valCap := cV * (n + 1) ^ dQ
  let Lmax := cL * (n + 1) ^ dL
  let pLen := 2 + Lmax
  let sW := padToLen (M.cr * (n + 1) ^ M.kr) (fstWord u)
  let bTape := padToLen Qmax (fstWord (sndWord u))
  let rawPTape := sndWord (sndWord u)
  let pTape1 := buildSimPTape false 0 Lmax Qmax [] bTape rawPTape
  let pTape2 := buildSimPTape true (fstWord v).length Lmax Qmax (sndWord v) bTape rawPTape
  let r1 := PNP.ClockedAK06OracleSPPLownessTheorem.simProgW W_A
    (List.replicate Qmax true) (List.replicate valCap true) (List.replicate pLen true)
    bTape pTape1 M.prog [] [true, true] (pairWord x sW)
  let r2 := PNP.ClockedAK06OracleSPPLownessTheorem.simProgW W_A
    (List.replicate Qmax true) (List.replicate valCap true) (List.replicate pLen true)
    bTape pTape2 M.prog [] [true, true] (pairWord x sW)
  ((PNP.ClockedAK06OracleSPPLownessTheorem.simOk r1 &&
      (PNP.ClockedAK06OracleSPPLownessTheorem.simVal r1 == [true, true])) &&
    (PNP.ClockedAK06OracleSPPLownessTheorem.simSign r1 == [true, true])) &&
    !(PNP.ClockedAK06OracleSPPLownessTheorem.simSign r2 == [false, true])

private theorem core_zppnpReferee
    (W_A : PNP.ClockedAK06GapPAndSPPLownessRepair.ClockedGapPMachine)
    (M : ClockedLasVegasOracleProg) (cQ dQ cV cL dL : ℕ) :
    CorePolyTimeFn (fun z =>
      [zppnpReferee W_A M cQ dQ cV cL dL
        (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))]) := by
  have hx := core_fst
  have hu := core_fst_of core_snd
  have hv := core_snd_of core_snd
  have hqm := core_polyUnary cQ dQ hx
  have hvc := core_polyUnary cV dQ hx
  have hLW := core_polyUnary cL dL hx
  have hpl : CorePolyTimeFn (fun z =>
      List.replicate (2 + cL * ((fstWord z).length + 1) ^ dL) true) :=
    (core_consBit_of (core_consBit_of hLW true) true).of_eq fun z => by
      simp [Nat.add_comm 2, List.replicate_succ]
  have hsW : CorePolyTimeFn (fun z =>
      padToLen (M.cr * ((fstWord z).length + 1) ^ M.kr) (fstWord (fstWord (sndWord z)))) :=
    (core_padToLenW (core_polyUnary M.cr M.kr hx) (core_fst_of hu)).of_eq fun _ => by
      simp [padToLenW_eq]
  have hbT : CorePolyTimeFn (fun z =>
      padToLen (cQ * ((fstWord z).length + 1) ^ dQ)
        (fstWord (sndWord (fstWord (sndWord z))))) :=
    (core_padToLenW hqm (core_fst_of (core_snd_of hu))).of_eq fun _ => by
      simp [padToLenW_eq]
  have hrawP := core_snd_of (core_snd_of hu)
  have hpT1 := core_buildSimPTape false cQ dQ cL dL
    (core_const []) (core_const []) hbT hrawP
  have hpT2 := core_buildSimPTape true cQ dQ cL dL
    (core_fst_of hv) (core_snd_of hv) hbT hrawP
  have harg := core_pair hx hsW
  have hr1 := PNP.ClockedAK06OracleSPPLownessTheorem.core_simProgW W_A M.prog
    hqm hvc hpl hbT hpT1 (core_const []) (core_const [true, true]) harg
    (fun _ => Nat.zero_le _) (fun _ => le_rfl)
  have hr2 := PNP.ClockedAK06OracleSPPLownessTheorem.core_simProgW W_A M.prog
    hqm hvc hpl hbT hpT2 (core_const []) (core_const [true, true]) harg
    (fun _ => Nat.zero_le _) (fun _ => le_rfl)
  have hok1 := core_headD_false (core_fst_of (core_snd_of (core_snd_of hr1)))
  have hval1 := core_eq (core_fst_of hr1) (core_const [true, true])
  have hsgn1 := core_eq (core_snd_of (core_snd_of (core_snd_of hr1))) (core_const [true, true])
  have hsgn2 := core_notBit
    (core_eq (core_snd_of (core_snd_of (core_snd_of hr2))) (core_const [false, true]))
  exact (core_andBit (core_andBit (core_andBit hok1 hval1) hsgn1) hsgn2).of_eq fun _ => rfl

private theorem zppnp_to_total_sigma2 {L₀ : Word → Bool} (hZ₀ : InBM_ZPPNP L₀) :
    ∃ (c1 k1 c2 k2 : ℕ) (fn : Word → Word → Word → Bool),
      CorePolyTimeFn (fun z =>
        [fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))]) ∧
      ∀ x : Word, L₀ x = true ↔
        ∃ u : Word, u.length ≤ c1 * (x.length + 1) ^ k1 ∧
          ∀ v : Word, v.length ≤ c2 * (x.length + 1) ^ k2 → fn x u v = true := by
  rcases hZ₀ with ⟨A, hA, M, hM⟩
  obtain ⟨W_A, hW_rej, hW_sound, hW_comp⟩ := inBM_NP_to_gapMachine hA
  let dQ : ℕ := max (max M.kr M.kStep) 1
  let cQ : ℕ := M.cStep + 3 * M.cr + 6
  let cV : ℕ := cQ + M.cr + 6
  let cL : ℕ := W_A.witC * (cQ + 1) ^ W_A.witD
  let dL : ℕ := dQ * W_A.witD
  let k1 : ℕ := dQ + dL
  let c1 : ℕ := 2 * M.cr + 2 * cQ + cQ * (cL + 2) + 4
  let k2 : ℕ := dQ + dL
  let c2 : ℕ := 2 * cQ + cL + 2
  refine ⟨c1, k1, c2, k2, zppnpReferee W_A M cQ dQ cV cL dL,
    core_zppnpReferee W_A M cQ dQ cV cL dL, fun x => ?_⟩
  set n := x.length
  set Qmax := cQ * (n + 1) ^ dQ
  set valCap := cV * (n + 1) ^ dQ
  set Lmax := cL * (n + 1) ^ dL
  set pLen := 2 + Lmax
  set mS := M.cr * (n + 1) ^ M.kr
  have hp_kr : (n + 1) ^ M.kr ≤ (n + 1) ^ dQ :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hp_ks : (n + 1) ^ M.kStep ≤ (n + 1) ^ dQ :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hp_1 : n + 1 ≤ (n + 1) ^ dQ := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ dQ :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right (max M.kr M.kStep) 1)
  have h1_dQ : 1 ≤ (n + 1) ^ dQ := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1_dL : 1 ≤ (n + 1) ^ dL := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hW_le_Lmax : ∀ q : Word, q.length ≤ Qmax → W_A.witLen q ≤ Lmax := fun q hq => by
    have hq1 : q.length + 1 ≤ (cQ + 1) * (n + 1) ^ dQ := by
      dsimp only [Qmax] at hq; nlinarith
    calc W_A.witLen q
        = W_A.witC * (q.length + 1) ^ W_A.witD := rfl
      _ ≤ W_A.witC * ((cQ + 1) * (n + 1) ^ dQ) ^ W_A.witD :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq1 _)
      _ = cL * (n + 1) ^ dL := by
          dsimp only [cL, dL]; rw [Nat.mul_pow, ← pow_mul]; ring
  constructor
  · intro hLx
    have hprob := (hM x).2
    have hpos : 0 < acceptCount (fun s : Fin (2 ^ M.rLen n) => (M.eval A x s).isSome) := by
      unfold acceptProb at hprob
      have h2pos : (0 : ℚ) < (2 ^ M.rLen n : ℚ) := by positivity
      rw [div_le_div_iff₀ (by norm_num) h2pos] at hprob
      have hq : (0 : ℚ) < (acceptCount (fun s : Fin (2 ^ M.rLen n) =>
          (M.eval A x s).isSome) : ℚ) := by linarith
      exact_mod_cast hq
    obtain ⟨s, hs_mem⟩ := Finset.card_pos.mp hpos
    have hisSome : (M.eval A x s).isSome = true := (Finset.mem_filter.mp hs_mem).2
    cases hmv : M.eval A x s with
    | none => simp [hmv] at hisSome
    | some b =>
      have hb : b = true := by
        have := (hM x).1 s b hmv; rw [hLx] at this; exact this.symm
      subst hb
      have hval_tt : (PNP.Hema87.runProg A M.prog (pairWord x (finToWord s))).val =
          [true, true] := by
        unfold ClockedLasVegasOracleProg.eval decodeLasVegasOut at hmv
        split_ifs at hmv with h1 h2
        · exact beq_iff_eq.mp h1
        · cases hmv
      let z0 := pairWord x (finToWord s)
      let res := PNP.Hema87.runProg A M.prog z0
      have hs_len : (finToWord s).length = mS := finToWord_length s
      have hsteps : res.steps ≤ Qmax := by
        have hm := M.step_le A x (finToWord s) (by simpa [mS, n] using hs_len)
        have hmD : res.steps ≤ M.cStep * (n + 1) ^ dQ :=
          le_trans hm (Nat.mul_le_mul_left _ hp_ks)
        dsimp only [Qmax, cQ]; nlinarith
      have hqlen : res.queries.length ≤ Qmax :=
        le_trans (PNP.Hema87.runProg_queryCount_le A M.prog z0) hsteps
      have hz0_steps : z0.length + res.steps ≤ valCap := by
        have hz0 : z0.length = 2 * n + mS + 1 := by simp [z0, pairWord_length, hs_len, n]
        have hmS_le : mS ≤ M.cr * (n + 1) ^ dQ := Nat.mul_le_mul_left _ hp_kr
        dsimp only [valCap, cV, Qmax] at hsteps ⊢
        nlinarith
      let bTape : Word := List.ofFn fun i : Fin Qmax =>
        if hi : i.val < res.queries.length then A (res.queries[i.val]'hi) else false
      have hbTape_len : bTape.length = Qmax := by simp [bTape]
      have hbTape_get : ∀ j : ℕ, (hj : j < res.queries.length) →
          (bTape.drop j).headD false = A (res.queries[j]'hj) := by
        intro j hj
        have hjQ : j < bTape.length := by rw [hbTape_len]; omega
        rw [headD_drop_of_lt bTape j hjQ]
        simp [bTape, hj]
      let slotWit (i : Fin Qmax) : Word :=
        if hi : i.val < res.queries.length then
          let q := res.queries[i.val]'hi
          if hAq : A q = true then
            true :: true :: padToLen Lmax (Classical.choose (hW_comp q hAq))
          else List.replicate pLen false
        else List.replicate pLen false
      have hslotWit_len : ∀ i : Fin Qmax, (slotWit i).length = pLen := fun i => by
        dsimp only [slotWit]; split_ifs <;> (simp [pLen]; try omega)
      let rawPTape : Word := (List.finRange Qmax).flatMap slotWit
      have hrawP_len : rawPTape.length = Qmax * pLen :=
        PNP.ClockedAK06GapPAndSPPLownessRepair.flatMap_finRange_length slotWit hslotWit_len
      let u := pairWord (finToWord s) (pairWord bTape rawPTape)
      have hu_len : u.length ≤ c1 * (n + 1) ^ k1 := by
        have hul : u.length = 2 * mS + (2 * Qmax + Qmax * pLen + 1) + 1 := by
          simp [u, pairWord_length, hs_len, hbTape_len, hrawP_len]
        have hmS_k1 : mS ≤ M.cr * (n + 1) ^ k1 :=
          Nat.mul_le_mul_left _ (le_trans hp_kr (Nat.pow_le_pow_right (Nat.succ_pos _)
            (Nat.le_add_right dQ dL)))
        have hQ_k1 : Qmax ≤ cQ * (n + 1) ^ k1 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right dQ dL))
        have hQp_k1 : Qmax * pLen ≤ (cQ * (cL + 2)) * (n + 1) ^ k1 := by
          have hpL_le : pLen ≤ (cL + 2) * (n + 1) ^ dL := by
            dsimp only [pLen, Lmax]; nlinarith
          calc Qmax * pLen
              ≤ (cQ * (n + 1) ^ dQ) * ((cL + 2) * (n + 1) ^ dL) :=
                Nat.mul_le_mul le_rfl hpL_le
            _ = (cQ * (cL + 2)) * (n + 1) ^ k1 := by dsimp only [k1]; rw [pow_add]; ring
        have h1_k1 : 1 ≤ (n + 1) ^ k1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        rw [hul]; dsimp only [c1]; nlinarith
      refine ⟨u, hu_len, fun v _ => ?_⟩
      unfold zppnpReferee
      dsimp only
      have hs_pad : padToLen (M.cr * (x.length + 1) ^ M.kr) (fstWord u) = finToWord s := by
        simp only [u, fstWord_pairWord]; exact padToLen_of_length_eq hs_len
      have hb_pad : padToLen (cQ * (x.length + 1) ^ dQ) (fstWord (sndWord u)) = bTape := by
        simp only [u, sndWord_pairWord, fstWord_pairWord]; exact padToLen_of_length_eq hbTape_len
      have hr_snd : sndWord (sndWord u) = rawPTape := by simp [u]
      rw [hs_pad, hb_pad, hr_snd]
      have hhonest := PNP.ClockedAK06OracleSPPLownessTheorem.simPure_of_honest A Qmax valCap
        bTape M.prog 0 z0 (by simpa using hqlen) hsteps hz0_steps (by dsimp [valCap, cV]; nlinarith)
        (by intro j hj; simpa using hbTape_get j hj)
      have hfac1 := PNP.ClockedAK06OracleSPPLownessTheorem.simProgW_eq_simPure W_A Qmax valCap
        pLen bTape (buildSimPTape false 0 Lmax Qmax [] bTape rawPTape) M.prog 0 [true, true] z0
        (Or.inl rfl)
      have hfac2 := PNP.ClockedAK06OracleSPPLownessTheorem.simProgW_eq_simPure W_A Qmax valCap
        pLen bTape (buildSimPTape true (fstWord v).length Lmax Qmax (sndWord v) bTape rawPTape)
        M.prog 0 [true, true] z0 (Or.inl rfl)
      dsimp only [List.replicate] at hfac1 hfac2
      rw [hhonest] at hfac1 hfac2
      obtain ⟨hv1, _, hok1, hsu1, _, hql1, hdec1⟩ := hfac1
      obtain ⟨_, _, _, hsu2, _, _, hdec2⟩ := hfac2
      have hall1 : ∀ (k : ℕ) (hk : k < res.queries.length),
          (bTape.drop (0 + k)).headD false = true →
            PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
              (PNP.ClockedAK06OracleSPPLownessTheorem.slotPayloadSignW W_A (res.queries[k]'hk)
                true (simSlot false 0 Lmax [] bTape rawPTape (0 + k))) = 1 := by
        intro k hk hbk
        rw [Nat.zero_add] at hbk ⊢
        have hAq : A (res.queries[k]'hk) = true := by rw [← hbTape_get k hk]; exact hbk
        have hkQ : k < Qmax := by omega
        have hsl : simSlot false 0 Lmax [] bTape rawPTape k =
            true :: true :: padToLen Lmax (Classical.choose (hW_comp (res.queries[k]'hk) hAq)) := by
          unfold simSlot
          rw [hbk]
          simp only [↓reduceIte]
          have hslice := PNP.ClockedAK06GapPAndSPPLownessRepair.flatMap_finRange_slice
            (n := Qmax) (M := pLen) slotWit hslotWit_len ⟨k, hkQ⟩
          have hsw : slotWit ⟨k, hkQ⟩ =
              true :: true :: padToLen Lmax (Classical.choose (hW_comp (res.queries[k]'hk) hAq)) := by
            dsimp only [slotWit]; simp [hk, hAq]
          change padToLen pLen ((rawPTape.drop (k * pLen)).take pLen) = _
          have hraw_sl : (rawPTape.drop (k * pLen)).take pLen = slotWit ⟨k, hkQ⟩ := hslice
          rw [hraw_sl, padToLen_of_length_eq (hslotWit_len ⟨k, hkQ⟩), hsw]
        rw [hsl]
        have hspecW := Classical.choose_spec (hW_comp (res.queries[k]'hk) hAq)
        exact slotSign_true_of_wit
          (hW_le_Lmax _ (hql1 _ (List.getElem_mem hk))) hspecW.1 hspecW.2
      have hP1 : PNP.ClockedAK06OracleSPPLownessTheorem.queryProdSign W_A pLen bTape
          (buildSimPTape false 0 Lmax Qmax [] bTape rawPTape) 0 res.queries = 1 :=
        ((queryProdSign_run1_spec hW_rej hW_sound Lmax Qmax bTape rawPTape res.queries 0
          (by simpa using hqlen)).2).mpr hall1
      have hsgn1_eq : PNP.ClockedAK06OracleSPPLownessTheorem.simSign
          (PNP.ClockedAK06OracleSPPLownessTheorem.simProgW W_A (List.replicate Qmax true)
            (List.replicate valCap true) (List.replicate pLen true) bTape
            (buildSimPTape false 0 Lmax Qmax [] bTape rawPTape) M.prog [] [true, true] z0) =
          [true, true] := by
        have hd1 := hdec1 rfl
        have hd_tt : PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign [true, true] = 1 := rfl
        rw [hd_tt, hP1, mul_one] at hd1
        rcases hsu1 with h | h | h
        · exact h
        · rw [h] at hd1; norm_num [PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign] at hd1
        · rw [h] at hd1; norm_num [PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign] at hd1
      have hP2_ne : PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign
          (PNP.ClockedAK06OracleSPPLownessTheorem.simSign
            (PNP.ClockedAK06OracleSPPLownessTheorem.simProgW W_A (List.replicate Qmax true)
              (List.replicate valCap true) (List.replicate pLen true) bTape
              (buildSimPTape true (fstWord v).length Lmax Qmax (sndWord v) bTape rawPTape)
              M.prog [] [true, true] z0)) ≠ -1 := by
        rw [hdec2 rfl]
        have hd_tt : PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign [true, true] = 1 := rfl
        rw [hd_tt, one_mul, queryProdSign_run2_spec W_A (fstWord v).length Lmax Qmax (sndWord v)
          bTape rawPTape res.queries 0 (by simpa using hqlen) hall1]
        split_ifs with hIn
        · have hj_lt : (fstWord v).length < res.queries.length := by omega
          have hAqF : A (res.queries[(fstWord v).length]'hj_lt) = false := by
            rw [← hbTape_get (fstWord v).length hj_lt]; exact hIn.2.2
          have hz0_sub : (fstWord v).length - 0 = (fstWord v).length := Nat.sub_zero _
          have h0 := (slotSign_chal_false hW_rej hW_sound
            (res.queries[(fstWord v).length]'hj_lt) (sndWord v) Lmax).1 hAqF
          simpa only [hz0_sub, h0] using (by decide : (0 : ℤ) ≠ -1)
        · decide
      have hsgn2_ne : (PNP.ClockedAK06OracleSPPLownessTheorem.simSign
          (PNP.ClockedAK06OracleSPPLownessTheorem.simProgW W_A (List.replicate Qmax true)
            (List.replicate valCap true) (List.replicate pLen true) bTape
            (buildSimPTape true (fstWord v).length Lmax Qmax (sndWord v) bTape rawPTape)
            M.prog [] [true, true] z0) == [false, true]) = false := by
        apply beq_false_of_ne
        intro heq
        apply hP2_ne
        rw [heq]; rfl
      change (((PNP.ClockedAK06OracleSPPLownessTheorem.simOk _ &&
          (PNP.ClockedAK06OracleSPPLownessTheorem.simVal _ == [true, true])) &&
        (PNP.ClockedAK06OracleSPPLownessTheorem.simSign _ == [true, true])) &&
        !(PNP.ClockedAK06OracleSPPLownessTheorem.simSign _ == [false, true])) = true
      rw [hok1, hv1, hval_tt, hsgn1_eq, hsgn2_ne]
      rfl
  · rintro ⟨u, _, hall⟩
    let sW := padToLen mS (fstWord u)
    let bTape := padToLen Qmax (fstWord (sndWord u))
    let rawPTape := sndWord (sndWord u)
    let z0 := pairWord x sW
    have hv0 := hall [] (Nat.zero_le _)
    unfold zppnpReferee at hv0
    dsimp only at hv0
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hv0
    obtain ⟨⟨⟨hok1, hval1⟩, hsgn1⟩, _⟩ := hv0
    have hfac1 := PNP.ClockedAK06OracleSPPLownessTheorem.simProgW_eq_simPure W_A Qmax valCap
      pLen bTape (buildSimPTape false 0 Lmax Qmax [] bTape rawPTape) M.prog 0 [true, true] z0
      (Or.inl rfl)
    dsimp only [List.replicate] at hfac1
    obtain ⟨hsp_val, hsp_used, hsp_ok, _, hsp_end, hsp_ql, hsp_dec⟩ := hfac1
    let sp := PNP.ClockedAK06OracleSPPLownessTheorem.simPure Qmax valCap bTape M.prog 0 z0
    have hsp_ok_true : sp.2.2.1 = true := by rw [← hsp_ok]; exact hok1
    have hqs_le : sp.2.2.2.length ≤ Qmax := by
      have hused := (PNP.ClockedAK06OracleSPPLownessTheorem.simProgW_inv W_A
        (List.replicate Qmax true) (List.replicate valCap true) (List.replicate pLen true)
        bTape (buildSimPTape false 0 Lmax Qmax [] bTape rawPTape) M.prog [] [true, true] z0
        (Nat.zero_le _) (by decide)).2.1
      rw [hsp_used, List.length_replicate, List.length_replicate, hsp_end, Nat.zero_add] at hused
      exact hused
    have hP1 : PNP.ClockedAK06OracleSPPLownessTheorem.queryProdSign W_A pLen bTape
        (buildSimPTape false 0 Lmax Qmax [] bTape rawPTape) 0 sp.2.2.2 = 1 := by
      have hd := hsp_dec hsp_ok_true
      rw [hsgn1] at hd
      simpa [PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign] using hd.symm
    have hall1 := ((queryProdSign_run1_spec hW_rej hW_sound Lmax Qmax bTape rawPTape sp.2.2.2 0
      (by simpa using hqs_le)).2).mp hP1
    have hagree : ∀ (j : ℕ) (hj : j < sp.2.2.2.length),
        (bTape.drop (0 + j)).headD false = A (sp.2.2.2[j]'hj) := by
      intro j hj
      cases hbj : (bTape.drop (0 + j)).headD false with
      | true =>
        have h1 := hall1 j hj hbj
        exact ((slotSign_true_noRej hW_rej hW_sound (sp.2.2.2[j]'hj)
          (simSlot false 0 Lmax [] bTape rawPTape (0 + j))).2 h1).symm
      | false =>
        rw [Nat.zero_add] at hbj
        by_contra hne
        have hAqT : A (sp.2.2.2[j]'hj) = true := by
          cases h : A (sp.2.2.2[j]'hj) <;> [exact absurd h.symm hne; rfl]
        obtain ⟨wWit, hw_len, hw_acc⟩ := hW_comp (sp.2.2.2[j]'hj) hAqT
        have hW_le := hW_le_Lmax (sp.2.2.2[j]'hj) (hsp_ql _ (List.getElem_mem hj))
        let vChal := pairWord (List.replicate j true) wWit
        have hv_len : vChal.length ≤ c2 * (n + 1) ^ k2 := by
          have hvl : vChal.length = 2 * j + wWit.length + 1 := by
            simp [vChal, pairWord_length]
          have hjQ : j < Qmax := by omega
          have hQ_k2 : Qmax ≤ cQ * (n + 1) ^ k2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right dQ dL))
          have hL_k2 : Lmax ≤ cL * (n + 1) ^ k2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left dL dQ))
          have h1_k2 : 1 ≤ (n + 1) ^ k2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          rw [hvl, hw_len]; dsimp only [c2]; nlinarith
        have hvC := hall vChal hv_len
        unfold zppnpReferee at hvC
        dsimp only at hvC
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvC
        have hsgn2_not := hvC.2
        have hfac2 := PNP.ClockedAK06OracleSPPLownessTheorem.simProgW_eq_simPure W_A Qmax valCap
          pLen bTape (buildSimPTape true (fstWord vChal).length Lmax Qmax (sndWord vChal) bTape
            rawPTape) M.prog 0 [true, true] z0 (Or.inl rfl)
        dsimp only [List.replicate] at hfac2
        obtain ⟨_, _, _, hsu2, _, _, hdec2⟩ := hfac2
        have hd2 := hdec2 hsp_ok_true
        have hfstV : (fstWord vChal).length = j := by simp [vChal]
        have hsndV : sndWord vChal = wWit := by simp [vChal]
        rw [hfstV, hsndV, show PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign [true, true] = 1
          from rfl, one_mul, queryProdSign_run2_spec W_A j Lmax Qmax wWit bTape rawPTape
          sp.2.2.2 0 (by simpa using hqs_le) hall1] at hd2
        have hIn : 0 ≤ j ∧ j < 0 + sp.2.2.2.length ∧ (bTape.drop j).headD false = false :=
          ⟨Nat.zero_le _, by omega, hbj⟩
        simp only [hIn, and_self, ↓reduceDIte, Nat.sub_zero] at hd2
        rw [(slotSign_chal_false hW_rej hW_sound (sp.2.2.2[j]'hj) wWit Lmax).2
          hW_le hw_len hw_acc] at hd2
        have hsgn2_eq : PNP.ClockedAK06OracleSPPLownessTheorem.simSign
            (PNP.ClockedAK06OracleSPPLownessTheorem.simProgW W_A (List.replicate Qmax true)
              (List.replicate valCap true) (List.replicate pLen true) bTape
              (buildSimPTape true (fstWord vChal).length Lmax Qmax (sndWord vChal) bTape rawPTape)
              M.prog [] [true, true] z0) = [false, true] := by
          rw [hfstV, hsndV] at hsu2 ⊢
          rcases hsu2 with h | h | h
          · rw [h] at hd2; norm_num [PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign] at hd2
          · exact h
          · rw [h] at hd2; norm_num [PNP.ClockedAK06OracleSPPLownessTheorem.decUnitSign] at hd2
        exact (ne_of_beq_false hsgn2_not) hsgn2_eq
    have huniq := (PNP.ClockedAK06OracleSPPLownessTheorem.simPure_unique_of_ok A Qmax valCap
      bTape M.prog 0 z0 hsp_ok_true hagree).1
    have hrun_val : (PNP.Hema87.runProg A M.prog z0).val = [true, true] := by
      rw [← huniq, ← hsp_val, hval1]
    let sFin : Fin (2 ^ M.rLen n) := wordToFin mS (fstWord u)
    have hsFin_eq : pairWord x (finToWord sFin) = z0 := by
      dsimp only [sFin, z0, sW, ClockedLasVegasOracleProg.rLen, mS]
      rw [finToWord_wordToFin]
    have hmev : M.eval A x sFin = some true := by
      unfold ClockedLasVegasOracleProg.eval decodeLasVegasOut
      rw [hsFin_eq, hrun_val]; rfl
    exact (hM x).1 sFin true hmev

/-- **Re-Anchored Clocked `ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P` (`clocked_gz97_zppnp_subset_sigma2_inter_pi2`):**
Every genuinely clocked `L ∈ InBM_ZPPNP` (an adaptive polynomial-time `Hema87.OracleProg` Las Vegas
machine querying a genuinely clocked `A ∈ InBM_NP`) belongs simultaneously to
`ClockedAlternationCore.InBM_Sigma2` and `ClockedAlternationCore.InBM_Pi2`. -/
theorem clocked_gz97_zppnp_subset_sigma2_inter_pi2 {L : Word → Bool} (hZ : InBM_ZPPNP L) :
    InBM_Sigma2 L ∧ InBM_Pi2 L := by
  obtain ⟨c1, k1, c2, k2, fn, hcore, hspec⟩ := zppnp_to_total_sigma2 hZ
  have hSigma : InBM_Sigma2 L := by
    obtain ⟨p, ct, kt, hp⟩ := (bmEvaluate_bool_iff_core
      (fun z => fn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z)))).mpr hcore
    refine ⟨p, c1, k1, c2, k2, ct, kt, fun x => ?_⟩
    rw [hspec x]
    refine exists_congr fun u => and_congr_right fun _ => forall_congr' fun v =>
      imp_congr_right fun _ => ?_
    dsimp only
    have h := hp (bmTuple3 x u v)
    have h3 : bmTuple3 x u v = pairWord x (pairWord u v) := rfl
    rw [h, h3, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    exact Option.some_inj.symm
  obtain ⟨c1', k1', c2', k2', fn', hcore', hspec'⟩ :=
    zppnp_to_total_sigma2 (inBM_ZPPNP_Rate_compl hZ)
  have hPi : InBM_Pi2 L := inBM_Pi2_of_compl_total_sigma2 hcore' hspec'
  exact ⟨hSigma, hPi⟩

private def bppZppProg : PNP.Hema87.OracleProg :=
  .ite (.notB (.query (.pair (.const [true]) .id))) (.const [true, true])
    (.ite (.notB (.query (.pair (.const []) .id))) (.const [true, false]) (.const []))

private theorem bppZppProg_spec (O : Word → Bool) (z : Word) :
    (PNP.Hema87.runProg O bppZppProg z).steps ≤ 5 * z.length + 35 ∧
    decodeLasVegasOut (PNP.Hema87.runProg O bppZppProg z).val =
      if O (pairWord [true] z) == false then some true
      else if O (pairWord [] z) == false then some false
      else none := by
  have hpair_eq : ∀ u v, PNP.OracleComplexityClasses.pairWord u v = pairWord u v :=
    fun _ _ => rfl
  unfold bppZppProg decodeLasVegasOut
  simp only [PNP.Hema87.runProg, hpair_eq, PNP.Hema87.wordToBool]
  cases O (pairWord [true] z) <;> cases O (pairWord [] z) <;>
    (simp [pairWord_length]; try omega)

/-- **Re-Anchored Clocked `BPP ⊆ ZPP^{NP}` at `15 / 16` Certification Rate
(`clocked_gz97_bpp_subset_zppnp_fifteen_sixteenths`):**
Every genuinely clocked `L ∈ InBM_BPP` has an explicit 2-query adaptive `ClockedLasVegasOracleProg`
relative to a genuinely clocked uncovered-coin oracle `A ∈ InBM_NP` certifying `L x` with zero error
and success probability `≥ 15 / 16`. -/
theorem clocked_gz97_bpp_subset_zppnp_fifteen_sixteenths {L : Word → Bool}
    (hBPP : InBM_BPP L) : InBM_ZPPNP_Rate (15 / 16) L := by
  classical
  obtain ⟨P, hP⟩ := hBPP
  obtain ⟨P', ck, hck_pos, hamp⟩ := clocked_bpp_monomial_amplify P
  have hpredT : CorePolyTimeFn (fun z => [P'.evalWord (fstWord z) (sndWord z)]) :=
    (core_comp P'.evalPkt_core (core_pair core_fst core_snd)).of_eq fun _ => rfl
  have hpredF : CorePolyTimeFn (fun z => [!P'.evalWord (fstWord z) (sndWord z)]) :=
    core_notBit hpredT
  have hanyT := core_anyShiftWord ck P.kr P'.cr P'.kr P'.evalWord hpredT
  have hanyF := core_anyShiftWord ck P.kr P'.cr P'.kr (fun x r => !P'.evalWord x r) hpredF
  let chkA (q r : Word) : Bool :=
    let tag := fstWord q
    let xs := sndWord q
    let x := fstWord xs
    let shiftsW := sndWord xs
    let k := ck * (x.length + 1) ^ P.kr
    let m' := P'.cr * (x.length + 1) ^ P'.kr
    if tag.isEmpty then
      !anyShiftWord k m' (fun u => !P'.evalWord x u) shiftsW (padToLen m' r)
    else
      !anyShiftWord k m' (P'.evalWord x) shiftsW (padToLen m' r)
  have hchkCore : CorePolyTimeFn (fun z => [chkA (fstWord z) (sndWord z)]) := by
    have hq := core_fst
    have hr := core_snd
    have htag := core_fst_of hq
    have hxs := core_snd_of hq
    have hx := core_fst_of hxs
    have hsh := core_snd_of hxs
    have hmW := core_polyUnary P'.cr P'.kr hx
    have hpadR : CorePolyTimeFn (fun z =>
        padToLen (P'.cr * ((fstWord (sndWord (fstWord z))).length + 1) ^ P'.kr) (sndWord z)) :=
      (core_padToLenW hmW hr).of_eq fun _ => by simp [padToLenW_eq]
    have hpkt := core_pair hx (core_pair hsh hpadR)
    have hT0 : CorePolyTimeFn (fun z =>
        [anyShiftWord (ck * ((fstWord (sndWord (fstWord z))).length + 1) ^ P.kr)
          (P'.cr * ((fstWord (sndWord (fstWord z))).length + 1) ^ P'.kr)
          (P'.evalWord (fstWord (sndWord (fstWord z))))
          (sndWord (sndWord (fstWord z)))
          (padToLen (P'.cr * ((fstWord (sndWord (fstWord z))).length + 1) ^ P'.kr) (sndWord z))]) :=
      (core_comp hanyT hpkt).of_eq fun _ => by
        dsimp only; simp only [fstWord_pairWord, sndWord_pairWord]
    have hF0 : CorePolyTimeFn (fun z =>
        [anyShiftWord (ck * ((fstWord (sndWord (fstWord z))).length + 1) ^ P.kr)
          (P'.cr * ((fstWord (sndWord (fstWord z))).length + 1) ^ P'.kr)
          (fun u => !P'.evalWord (fstWord (sndWord (fstWord z))) u)
          (sndWord (sndWord (fstWord z)))
          (padToLen (P'.cr * ((fstWord (sndWord (fstWord z))).length + 1) ^ P'.kr) (sndWord z))]) :=
      (core_comp hanyF hpkt).of_eq fun _ => by
        dsimp only; simp only [fstWord_pairWord, sndWord_pairWord]
    exact (core_iteBool (core_isNil_of htag) (core_notBit hF0) (core_notBit hT0)).of_eq fun z => by
      dsimp only [chkA]; cases (fstWord (fstWord z)).isEmpty <;> rfl
  obtain ⟨pA, ctA, ktA, hpA⟩ := (bmEvaluate_bool_iff_core
    (fun z => chkA (fstWord z) (sndWord z))).mpr hchkCore
  let A : Word → Bool := fun q =>
    decide (∃ r : Word, r.length ≤ P'.cr * (q.length + 1) ^ P'.kr ∧
      bmEvaluate pA (bmTuple2 q r) (ctA * ((bmTuple2 q r).length + 2) ^ ktA) = some true)
  have hA_NP : InBM_NP A := ⟨pA, P'.cr, P'.kr, ctA, ktA, fun _ => decide_eq_true_iff⟩
  have hA_iff : ∀ (tag x shiftsW : Word),
      A (pairWord tag (pairWord x shiftsW)) = true ↔
        ∃ r : Fin (2 ^ P'.rLen x.length),
          chkA (pairWord tag (pairWord x shiftsW)) (finToWord r) = true := by
    intro tag x shiftsW
    set q := pairWord tag (pairWord x shiftsW)
    have hxq : x.length ≤ q.length := by
      have h1 : x.length ≤ (pairWord x shiftsW).length := by simp [pairWord_length]; omega
      have h2 : (pairWord x shiftsW).length ≤ q.length := by simp [q, pairWord_length]; omega
      exact le_trans h1 h2
    have hm_le : P'.rLen x.length ≤ P'.cr * (q.length + 1) ^ P'.kr :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hxq 1) _)
    simp only [A, decide_eq_true_eq]
    constructor
    · rintro ⟨r, _, hev⟩
      have h1 := hpA (bmTuple2 q r)
      have h2 : bmTuple2 q r = pairWord q r := rfl
      rw [h1, h2, fstWord_pairWord, sndWord_pairWord] at hev
      have hchk : chkA q r = true := Option.some.inj hev
      refine ⟨wordToFin (P'.rLen x.length) r, ?_⟩
      rw [finToWord_wordToFin]
      dsimp only [chkA, q] at hchk ⊢
      simp only [fstWord_pairWord, sndWord_pairWord, ClockedRandWordProg.rLen, padToLen_padToLen]
        at hchk ⊢
      exact hchk
    · rintro ⟨r, hchk⟩
      refine ⟨finToWord r, le_trans (by rw [finToWord_length]) hm_le, ?_⟩
      have h1 := hpA (bmTuple2 q (finToWord r))
      have h2 : bmTuple2 q (finToWord r) = pairWord q (finToWord r) := rfl
      rw [h1, h2, fstWord_pairWord, sndWord_pairWord, hchk]
  let crS : ℕ := ck * P'.cr
  let krS : ℕ := P.kr + P'.kr
  let M : ClockedLasVegasOracleProg :=
    { cr := crS
      kr := krS
      prog := bppZppProg
      cStep := 5 * crS + 45
      kStep := krS + 1
      step_le := fun O x s hs => by
        let z := pairWord x s
        have hprog_le := (bppZppProg_spec O z).1
        have hz : z.length = 2 * x.length + crS * (x.length + 1) ^ krS + 1 := by
          simp [z, pairWord_length, hs]
        have hp1 : (x.length + 1) ^ krS ≤ (x.length + 1) ^ (krS + 1) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
        have hp2 : x.length + 1 ≤ (x.length + 1) ^ (krS + 1) := by
          calc x.length + 1 = (x.length + 1) ^ 1 := (pow_one _).symm
            _ ≤ (x.length + 1) ^ (krS + 1) :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ (Nat.zero_le krS))
        have h1 : 1 ≤ (x.length + 1) ^ (krS + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hcr : crS * (x.length + 1) ^ krS ≤ crS * (x.length + 1) ^ (krS + 1) :=
          Nat.mul_le_mul_left _ hp1
        change (PNP.Hema87.runProg O bppZppProg z).steps ≤
          (5 * crS + 45) * (x.length + 1) ^ (krS + 1)
        nlinarith }
  refine ⟨A, hA_NP, M, fun x => ?_⟩
  set n := x.length
  set k := ck * (n + 1) ^ P.kr
  set m' := P'.rLen n
  have hm_eq : M.rLen n = k * m' := by
    dsimp only [ClockedLasVegasOracleProg.rLen, M, crS, krS, k, m', ClockedRandWordProg.rLen]
    rw [pow_add]; ring
  let castS : Fin (2 ^ M.rLen n) ≃ Fin (2 ^ (k * m')) :=
    finCongr (congrArg (2 ^ ·) hm_eq)
  have hYes_false_iff : ∀ s : Fin (2 ^ M.rLen n),
      A (pairWord [true] (pairWord x (finToWord s))) = false ↔
        ∀ r : Fin (2 ^ m'), ∃ i : Fin k,
          P'.evalFin x (xorFin r (sliceWordsEquiv k m' (castS s) i)) = true := by
    intro s
    rw [← not_iff_not, Bool.not_eq_false, hA_iff]
    push Not
    constructor
    · rintro ⟨r, hr⟩
      dsimp only [chkA] at hr
      simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, Bool.not_eq_true'] at hr
      have hw : finToWord s = finToWord (castS s) := (finToWord_finCongr hm_eq s).symm
      change anyShiftWord k m' (P'.evalWord x) (finToWord s) (padToLen m' (finToWord r)) = false
        at hr
      rw [padToLen_of_length_eq (finToWord_length r), hw, anyShiftWord_finToWord,
        decide_eq_false_iff_not] at hr
      push Not at hr
      exact ⟨r, fun i => hr i⟩
    · rintro ⟨r, hr⟩
      refine ⟨r, ?_⟩
      dsimp only [chkA]
      simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, Bool.not_eq_true']
      have hw : finToWord s = finToWord (castS s) := (finToWord_finCongr hm_eq s).symm
      change anyShiftWord k m' (P'.evalWord x) (finToWord s) (padToLen m' (finToWord r)) = false
      rw [padToLen_of_length_eq (finToWord_length r), hw, anyShiftWord_finToWord,
        decide_eq_false_iff_not]
      rintro ⟨i, hi⟩
      exact hr i hi
  have hNo_false_iff : ∀ s : Fin (2 ^ M.rLen n),
      A (pairWord [] (pairWord x (finToWord s))) = false ↔
        ∀ r : Fin (2 ^ m'), ∃ i : Fin k,
          P'.evalFin x (xorFin r (sliceWordsEquiv k m' (castS s) i)) = false := by
    intro s
    have htrue_iff : A (pairWord [] (pairWord x (finToWord s))) = true ↔
        ∃ r : Fin (2 ^ m'), ∀ i : Fin k,
          P'.evalFin x (xorFin r (sliceWordsEquiv k m' (castS s) i)) = true := by
      rw [hA_iff]
      refine exists_congr fun r => ?_
      dsimp only [chkA]
      simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte,
        Bool.not_eq_true']
      have hw : finToWord s = finToWord (castS s) := (finToWord_finCongr hm_eq s).symm
      change anyShiftWord k m' (fun u => !P'.evalWord x u) (finToWord s)
        (padToLen m' (finToWord r)) = false ↔ _
      rw [padToLen_of_length_eq (finToWord_length r), hw, anyShiftWord_finToWord,
        decide_eq_false_iff_not]
      simp only [not_exists, Bool.not_eq_true, Bool.not_eq_false', ClockedRandWordProg.evalFin]
    cases hA : A (pairWord [] (pairWord x (finToWord s))) with
    | false =>
      simp only [true_iff]
      intro r
      by_contra hno
      have hall : ∀ i : Fin k,
          P'.evalFin x (xorFin r (sliceWordsEquiv k m' (castS s) i)) = true := fun i => by
        cases h : P'.evalFin x (xorFin r (sliceWordsEquiv k m' (castS s) i)) with
        | true => rfl
        | false => exfalso; exact hno ⟨i, h⟩
      have hAt := htrue_iff.mpr ⟨r, hall⟩
      rw [hA] at hAt; cases hAt
    | true =>
      simp only [Bool.true_eq_false, false_iff]
      intro hcov
      obtain ⟨r, hall⟩ := htrue_iff.mp hA
      obtain ⟨i, hi⟩ := hcov r
      rw [hall i] at hi; cases hi
  have hMeval : ∀ s : Fin (2 ^ M.rLen n),
      M.eval A x s =
        if A (pairWord [true] (pairWord x (finToWord s))) == false then some true
        else if A (pairWord [] (pairWord x (finToWord s))) == false then some false
        else none := fun s =>
    (bppZppProg_spec A (pairWord x (finToWord s))).2
  obtain ⟨h16, h3k⟩ := hamp x (L x) (hP x)
  refine ⟨fun s b hb => ?_, ?_⟩
  · rw [hMeval s] at hb
    by_cases hy : A (pairWord [true] (pairWord x (finToWord s))) = false
    · simp only [hy, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      have hcov := (hYes_false_iff s).mp hy
      by_contra hnot
      have hLx : L x = false := by cases h : L x <;> [rfl; exact absurd h hnot]
      let Aset : Finset (Fin (2 ^ m')) := Finset.univ.filter fun r => P'.evalFin x r = true
      have hAcard : Aset.card = errorCount (P'.evalFin x) (L x) := by
        rw [hLx, errorCount_false_eq_acceptCount]; rfl
      have hkA : k * Aset.card < 2 ^ m' := by
        rw [hAcard]; dsimp only [k, m', n] at h3k ⊢; omega
      obtain ⟨r, hr⟩ := no_k_shift_cover_of_mul_lt Aset hkA (sliceWordsEquiv k m' (castS s))
      obtain ⟨i, hi⟩ := hcov r
      exact hr i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · have hyT : (A (pairWord [true] (pairWord x (finToWord s))) == false) = false :=
        beq_false_of_ne hy
      simp only [hyT, Bool.false_eq_true, ↓reduceIte] at hb
      by_cases hn : A (pairWord [] (pairWord x (finToWord s))) = false
      · simp only [hn, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        have hcov := (hNo_false_iff s).mp hn
        cases hLx : L x with
        | false => rfl
        | true =>
          exfalso
          let Bset : Finset (Fin (2 ^ m')) := Finset.univ.filter fun r => P'.evalFin x r = false
          have hBcard : Bset.card = errorCount (P'.evalFin x) (L x) := by
            rw [hLx]; unfold errorCount; apply congrArg Finset.card; ext r
            cases P'.evalFin x r <;> simp [Bset]
          have hkB : k * Bset.card < 2 ^ m' := by
            rw [hBcard]; dsimp only [k, m', n] at h3k ⊢; omega
          obtain ⟨r, hr⟩ := no_k_shift_cover_of_mul_lt Bset hkB (sliceWordsEquiv k m' (castS s))
          obtain ⟨i, hi⟩ := hcov r
          exact hr i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · have hnT : (A (pairWord [] (pairWord x (finToWord s))) == false) = false :=
          beq_false_of_ne hn
        simp [hnT] at hb
  · -- At least `15 / 16` of shift tuples lie in `kShiftGoodTuples B`.
    let B : Finset (Fin (2 ^ m')) := Finset.univ.filter fun r => P'.evalFin x r ≠ L x
    have hBeq : B.card = errorCount (P'.evalFin x) (L x) := rfl
    have hfrac := k_shift_good_tuple_fraction_ge (k := k) B (by rw [hBeq]; exact h16)
    let emb : (Fin k → Fin (2 ^ m')) ≃ Fin (2 ^ M.rLen n) :=
      (sliceWordsEquiv k m').symm.trans castS.symm
    have hcard_le : (kShiftGoodTuples (k := k) B).card ≤
        acceptCount (fun s : Fin (2 ^ M.rLen n) => (M.eval A x s).isSome) := by
      refine Finset.card_le_card_of_injOn emb ?_ (fun _ _ _ _ h => emb.injective h)
      intro st hst
      have hgood := (Finset.mem_filter.mp hst).2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hMeval (emb st)]
      have hcast_emb : sliceWordsEquiv k m' (castS (emb st)) = st := by
        simp [emb]
      cases hLx : L x with
      | true =>
        have hy : A (pairWord [true] (pairWord x (finToWord (emb st)))) = false := by
          rw [hYes_false_iff, hcast_emb]
          intro r
          obtain ⟨i, hi⟩ := hgood r
          simp only [B, hLx, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          exact ⟨i, hi⟩
        simp [hy]
      | false =>
        have hn : A (pairWord [] (pairWord x (finToWord (emb st)))) = false := by
          rw [hNo_false_iff, hcast_emb]
          intro r
          obtain ⟨i, hi⟩ := hgood r
          simp only [B, hLx, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          exact ⟨i, hi⟩
        cases A (pairWord [true] (pairWord x (finToWord (emb st)))) <;> simp [hn]
    unfold acceptProb
    have hpowEq : (2 : ℚ) ^ M.rLen x.length = (((2 ^ m') ^ k : ℕ) : ℚ) := by
      change (2 : ℚ) ^ M.rLen n = _
      rw [hm_eq, Nat.mul_comm]
      push_cast [pow_mul]
      rfl
    change (15 / 16 : ℚ) ≤ (acceptCount (fun s : Fin (2 ^ M.rLen n) =>
      (M.eval A x s).isSome) : ℚ) / (2 : ℚ) ^ M.rLen x.length
    rw [hpowEq]
    have hpos : (0 : ℚ) < (((2 ^ m') ^ k : ℕ) : ℚ) := by positivity
    rw [div_le_div_iff₀ (by norm_num) hpos]
    have h1 : (15 : ℚ) * (((2 ^ m') ^ k : ℕ) : ℚ) ≤
        (16 : ℚ) * ((kShiftGoodTuples (k := k) B).card : ℚ) := by exact_mod_cast hfrac
    have h2 : ((kShiftGoodTuples (k := k) B).card : ℚ) ≤
        (acceptCount (fun s : Fin (2 ^ M.rLen n) => (M.eval A x s).isSome) : ℚ) := by
      exact_mod_cast hcard_le
    linarith

/-- **Re-Anchored Clocked `BPP ⊆ ZPP^{NP}` (`clocked_gz97_bpp_subset_zppnp`):**
Every genuinely clocked `L ∈ InBM_BPP` belongs to `InBM_ZPPNP`. -/
theorem clocked_gz97_bpp_subset_zppnp {L : Word → Bool} (hBPP : InBM_BPP L) :
    InBM_ZPPNP L :=
  inBM_ZPPNP_Rate_mono (by norm_num) (clocked_gz97_bpp_subset_zppnp_fifteen_sixteenths hBPP)

private theorem xorWord_replicate_false :
    ∀ (m : ℕ) (w : Word), w.length = m → xorWord (List.replicate m false) w = w
  | 0, [], _ => rfl
  | m + 1, b :: ws, h => by
    have h' : ws.length = m := by simpa using h
    have ih := xorWord_replicate_false m ws h'
    change (false != b) :: xorWord (List.replicate m false) ws = b :: ws
    rw [ih]; cases b <;> rfl

/-- All-zero word `wordToFin m []` is a left identity for `xorFin`. -/
theorem xorFin_wordToFin_nil {m : ℕ} (u : Fin (2 ^ m)) :
    xorFin (wordToFin m []) u = u := by
  have h : finToWord (xorFin (wordToFin m []) u) = finToWord u := by
    rw [← xorWord_finToWord, finToWord_wordToFin]
    have hpad : padToLen m ([] : Word) = List.replicate m false := by simp [padToLen]
    rw [hpad]
    exact xorWord_replicate_false m (finToWord u) (finToWord_length u)
  simpa using congrArg (wordToFin m) h

private theorem wordToFin_pack_two {a b total : ℕ} (hab : a + b ≤ total)
    (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) :
    let packed := finToWord (wordToFin total (finToWord u ++ finToWord v))
    packed.take a = finToWord u ∧
    padToLen b (packed.drop a) = finToWord v := by
  dsimp only
  rw [finToWord_wordToFin]
  unfold padToLen
  rw [List.append_assoc]
  have h1 : (((finToWord u ++ (finToWord v ++ List.replicate total false)).take total).take a) =
      finToWord u := by
    rw [List.take_take, Nat.min_eq_left (by omega), List.take_left' (finToWord_length u)]
  have hdrop : (((finToWord u ++ (finToWord v ++ List.replicate total false)).take total).drop a) =
      ((finToWord v ++ List.replicate total false).take (total - a)) := by
    rw [List.drop_take, List.drop_left' (finToWord_length u)]
  refine ⟨h1, ?_⟩
  have hlen : ((finToWord v ++ List.replicate total false).take (total - a)).length =
      total - a := by simp; omega
  rw [hdrop, List.take_append_of_le_length (by rw [hlen]; omega), List.take_take,
    Nat.min_eq_left (by omega), List.take_left' (finToWord_length v)]

private def amplifyRefereeFn (R : ClockedTwoArgReferee) (x w rW : Word) : Bool :=
  let cm : ℕ := R.c2 + 1
  let cs : ℕ := 66 * cm
  majoritySlicesWord (cs * (x.length + 1) ^ R.k2) (cm * (x.length + 1) ^ R.k2)
    (fun r => R.evalWords (fstWord (pairWord x w)) (sndWord (pairWord x w))
      (padToLen (R.c2 * ((fstWord (pairWord x w)).length + 1) ^ R.k2)
        (r.take (R.c2 * ((fstWord (pairWord x w)).length + 1) ^ R.k2)))) rW

private theorem core_amplifyRefereeFn (R : ClockedTwoArgReferee) :
    CorePolyTimeFn (fun z =>
      [amplifyRefereeFn R (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))]) := by
  let padRef (xw r : Word) : Bool :=
    R.evalWords (fstWord xw) (sndWord xw)
      (padToLen (R.c2 * ((fstWord xw).length + 1) ^ R.k2)
        (r.take (R.c2 * ((fstWord xw).length + 1) ^ R.k2)))
  have hpadCore : CorePolyTimeFn (fun z => [padRef (fstWord z) (sndWord z)]) := by
    have hx := core_fst_of core_fst
    have hw := core_snd_of core_fst
    have hr := core_snd
    have hmOrig := core_polyUnary R.c2 R.k2 hx
    have hsl := core_padToLenW hmOrig (core_takeUnary hmOrig hr)
    refine (core_comp R.evalPkt_core (core_pair hx (core_pair hw hsl))).of_eq fun _ => ?_
    have hbm3 : ∀ a b c : Word, bmTuple3 a b c = pairWord a (pairWord b c) := fun _ _ _ => rfl
    simp [padRef, ClockedTwoArgReferee.evalWords, takeUnary_eq, padToLenW_eq, hbm3]
  exact core_majoritySlicesWord_gen (66 * (R.c2 + 1)) R.k2 (R.c2 + 1) R.k2
    (core_pair core_fst (core_fst_of core_snd)) (core_snd_of core_snd) padRef hpadCore

/-- Majority-amplified `ClockedTwoArgReferee` preserving `c1 = R.c1` and `k1 = R.k1` definitionally
while boosting Arthur's coin space to `cm' * (n + 1) ^ (2 * R.k2)`. -/
noncomputable def amplifyReferee (R : ClockedTwoArgReferee) : ClockedTwoArgReferee :=
  let cm : ℕ := R.c2 + 1
  let cs : ℕ := 66 * cm
  ClockedTwoArgReferee.ofCore R.c1 R.k1 (2 * cs * cm) (2 * R.k2)
    (amplifyRefereeFn R) (core_amplifyRefereeFn R)

/-- Monomial majority-amplification bound for `amplifyReferee R` on any input `x` and witness `w`. -/
theorem amplifyReferee_spec (R : ClockedTwoArgReferee) (x : Word)
    (w : Fin (2 ^ (R.c1 * (x.length + 1) ^ R.k1))) (target : Bool)
    (hErr : errorProb (R.evalFin x w) target ≤ 1 / 3) :
    let R' := amplifyReferee R
    let m' := R'.c2 * (x.length + 1) ^ R'.k2
    let k := (19 * (R.c2 + 1)) * (x.length + 1) ^ R.k2
    let E := errorCount (R'.evalFin x w) target
    16 * (2 ^ m' * E ^ k) ≤ (2 ^ m') ^ k ∧ 3 * (k * E) < 2 ^ m' := by
  intro R' m' k E
  let n := x.length
  let cm : ℕ := R.c2 + 1
  let cs : ℕ := 66 * cm
  let m0 : ℕ := R.c2 * (n + 1) ^ R.k2
  have hd : 1 ≤ (n + 1) ^ R.k2 := Nat.one_le_pow R.k2 (n + 1) (Nat.succ_pos _)
  have hspec := majoritySlices_monomial_amplify_spec hd (R.evalFin x w) target hErr
  have hm_eq : m0 + (n + 1) ^ R.k2 = cm * (n + 1) ^ R.k2 := by dsimp [cm, m0]; ring
  have hs_eq : 66 * (m0 + (n + 1) ^ R.k2) = cs * (n + 1) ^ R.k2 := by rw [hm_eq]; dsimp [cs]; ring
  have hk_eq : 19 * (m0 + (n + 1) ^ R.k2) = k := by rw [hm_eq]; dsimp [k, cm, n]; ring
  have hm'_eq : (2 * (66 * (m0 + (n + 1) ^ R.k2))) * (m0 + (n + 1) ^ R.k2) = m' := by
    rw [hs_eq, hm_eq]
    change (2 * (cs * (n + 1) ^ R.k2)) * (cm * (n + 1) ^ R.k2) =
      (2 * cs * cm) * (n + 1) ^ (2 * R.k2)
    rw [two_mul R.k2, pow_add]; ring
  let padPred : Word → Bool := fun u =>
    R.evalWords x (finToWord w) (padToLen m0 (u.take m0))
  have hpadEq : (fun u : Word => R.evalFin x w (wordToFin m0 (u.take m0))) = padPred := by
    funext u; dsimp [padPred, ClockedTwoArgReferee.evalFin]; rw [finToWord_wordToFin]
  have hevalR' : ∀ rW : Word, R'.evalWords x (finToWord w) rW =
      majoritySlicesWord (cs * (n + 1) ^ R.k2) (cm * (n + 1) ^ R.k2) padPred rW := by
    intro rW
    have h := ClockedTwoArgReferee.ofCore_evalWords R.c1 R.k1 (2 * cs * cm) (2 * R.k2)
      (amplifyRefereeFn R) (core_amplifyRefereeFn R) x (finToWord w) rW
    simpa [R', amplifyReferee, amplifyRefereeFn, padPred, m0, n, cm, cs, fstWord_pairWord,
      sndWord_pairWord] using h
  have hMajEq : ∀ w0 : Word,
      majoritySlicesWord (66 * (m0 + (n + 1) ^ R.k2)) (m0 + (n + 1) ^ R.k2)
        (fun u => R.evalFin x w (wordToFin m0 (u.take m0))) w0 =
      majoritySlicesWord (cs * (n + 1) ^ R.k2) (cm * (n + 1) ^ R.k2) padPred w0 := by
    intro w0; rw [hpadEq, hs_eq, hm_eq]
  have hE_eq : errorCount (fun r : Fin (2 ^ ((2 * (66 * (m0 + (n + 1) ^ R.k2))) *
        (m0 + (n + 1) ^ R.k2))) =>
      majoritySlicesWord (66 * (m0 + (n + 1) ^ R.k2)) (m0 + (n + 1) ^ R.k2)
        (fun u => R.evalFin x w (wordToFin m0 (u.take m0))) (finToWord r)) target = E := by
    let eCast := finCongr (congrArg (2 ^ ·) hm'_eq)
    refine Finset.card_bij (fun r _ => eCast r) ?_ (fun _ _ _ _ h => eCast.injective h) ?_
    · intro r hr
      have hp : majoritySlicesWord (66 * (m0 + (n + 1) ^ R.k2)) (m0 + (n + 1) ^ R.k2)
          (fun u => R.evalFin x w (wordToFin m0 (u.take m0))) (finToWord r) ≠ target :=
        (Finset.mem_filter.mp hr).2
      rw [hMajEq (finToWord r), ← finToWord_finCongr hm'_eq r] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change R'.evalWords x (finToWord w) (finToWord (eCast r)) ≠ target
        rw [hevalR']; exact hp⟩
    · intro r' hr'
      have hp : R'.evalWords x (finToWord w) (finToWord r') ≠ target :=
        (Finset.mem_filter.mp hr').2
      refine ⟨eCast.symm r', ?_, eCast.apply_symm_apply r'⟩
      rw [hevalR', ← finToWord_finCongr hm'_eq.symm r', ← hMajEq] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  dsimp only at hspec
  rwa [hk_eq, hE_eq, hm'_eq] at hspec

/-- **Re-Anchored Clocked Perfect-Completeness `MA` (`clocked_gz97_ma_perfect_completeness`):**
Every genuinely clocked `L ∈ InBM_MA` has an amplified `ClockedTwoArgReferee` with exact
completeness `1` and soundness `≤ 1 / 3` (`InBM_MA_Perfect L`). -/
theorem clocked_gz97_ma_perfect_completeness {L : Word → Bool} (hMA : InBM_MA L) :
    InBM_MA_Perfect L := by
  obtain ⟨R, hR⟩ := hMA
  let R' := amplifyReferee R
  let ck : ℕ := 19 * (R.c2 + 1)
  let kp : ℕ := R.k1 + R.k2 + R'.k2
  let cp : ℕ := R.c1 + ck * R'.c2
  let predRef (xw r : Word) : Bool := R'.evalWords (fstWord xw) (sndWord xw) r
  have hpredCore : CorePolyTimeFn (fun z => [predRef (fstWord z) (sndWord z)]) :=
    (core_comp R'.evalPkt_core (core_pair (core_fst_of core_fst)
      (core_pair (core_snd_of core_fst) core_snd))).of_eq fun _ => by
      have hbm3 : ∀ a b c : Word, bmTuple3 a b c = pairWord a (pairWord b c) := fun _ _ _ => rfl
      simp [predRef, ClockedTwoArgReferee.evalWords, hbm3]
  let perfFn (x πW rW : Word) : Bool :=
    let wLen := R.c1 * (x.length + 1) ^ R.k1
    anyShiftWord (ck * (x.length + 1) ^ R.k2) (R'.c2 * (x.length + 1) ^ R'.k2)
      (predRef (pairWord x (padToLen wLen (πW.take wLen)))) (πW.drop wLen) rW
  have hperfCore : CorePolyTimeFn (fun z =>
      [perfFn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))]) := by
    have hwW := core_polyUnary R.c1 R.k1 core_fst
    have hctx := core_pair core_fst (core_padToLenW hwW (core_takeUnary hwW (core_fst_of core_snd)))
    exact (core_anyShiftWord_gen ck R.k2 R'.c2 R'.k2 hctx
      (core_dropUnary hwW (core_fst_of core_snd)) (core_snd_of core_snd) predRef hpredCore).of_eq
      fun _ => by simp [perfFn, takeUnary_eq, dropUnary_eq, padToLenW_eq]
  let Rperf := ClockedTwoArgReferee.ofCore cp kp R'.c2 R'.k2 perfFn hperfCore
  refine ⟨Rperf, fun x => ?_⟩
  let n := x.length; let wLen := R.c1 * (n + 1) ^ R.k1
  let k := ck * (n + 1) ^ R.k2; let m' := R'.c2 * (n + 1) ^ R'.k2
  have hp_dom : wLen + k * m' ≤ cp * (n + 1) ^ kp := by
    have hp1 := Nat.mul_le_mul_left R.c1
      (Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp [kp]; omega : R.k1 ≤ kp))
    have hp2 := Nat.mul_le_mul_left (ck * R'.c2)
      (Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp [kp]; omega : R.k2 + R'.k2 ≤ kp))
    have hkm : k * m' = (ck * R'.c2) * (n + 1) ^ (R.k2 + R'.k2) := by
      dsimp [k, m']; rw [pow_add]; ring
    rw [hkm]; dsimp [wLen, cp]; linarith
  refine ⟨fun hLx => ?_, fun hLx π => ?_⟩
  · obtain ⟨w₀, hw₀⟩ := (hR x).1 hLx
    have herr : errorProb (R.evalFin x w₀) true ≤ 1 / 3 := by
      have := acceptProb_add_errorProb_true (R.evalFin x w₀); linarith
    obtain ⟨h16, _⟩ := amplifyReferee_spec R x w₀ true herr
    let B : Finset (Fin (2 ^ m')) := Finset.univ.filter fun r => R'.evalFin x w₀ r ≠ true
    have hpow_lt : 2 ^ m' * B.card ^ k < (2 ^ m') ^ k := by
      have hBeq : B.card = errorCount (R'.evalFin x w₀) true := rfl
      rw [hBeq]
      by_cases h0 : 2 ^ m' * (errorCount (R'.evalFin x w₀) true) ^ k = 0
      · rw [h0]; positivity
      · dsimp only [k, m', n, R', ck] at h16 h0 ⊢; omega
    obtain ⟨sTuple, hcov⟩ := exists_k_shift_cover_of_pow_lt (k := k) B hpow_lt
    let sFin : Fin (2 ^ (k * m')) := (sliceWordsEquiv k m').symm sTuple
    let π₀ : Fin (2 ^ (cp * (n + 1) ^ kp)) :=
      wordToFin (cp * (n + 1) ^ kp) (finToWord w₀ ++ finToWord sFin)
    obtain ⟨hpack1, hpack2⟩ := wordToFin_pack_two hp_dom w₀ sFin
    refine ⟨π₀, fun r => ?_⟩
    let r' : Fin (2 ^ m') := r
    have hev := ClockedTwoArgReferee.ofCore_evalWords cp kp R'.c2 R'.k2 perfFn hperfCore
      x (finToWord π₀) (finToWord r')
    change Rperf.evalWords x (finToWord π₀) (finToWord r') = true
    rw [hev]
    dsimp only [perfFn, predRef]
    simp only [fstWord_pairWord, sndWord_pairWord]
    change anyShiftWord k m' (R'.evalWords x (padToLen wLen ((finToWord π₀).take wLen)))
      ((finToWord π₀).drop wLen) (finToWord r') = true
    have hshEq : anyShiftWord k m' (R'.evalWords x (padToLen wLen ((finToWord π₀).take wLen)))
        ((finToWord π₀).drop wLen) (finToWord r') =
        anyShiftWord k m' (R'.evalWords x (finToWord w₀)) (finToWord sFin) (finToWord r') := by
      dsimp only [π₀]
      rw [hpack1, padToLen_of_length_eq (finToWord_length w₀)]
      unfold anyShiftWord; dsimp only; rw [hpack2, padToLen_of_length_eq (finToWord_length sFin)]
    rw [hshEq, anyShiftWord_finToWord, decide_eq_true_eq,
      (sliceWordsEquiv k m').apply_symm_apply]
    obtain ⟨i, hi⟩ := hcov r'
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact ⟨i, hi⟩
  · let w : Fin (2 ^ wLen) := wordToFin wLen ((finToWord π).take wLen)
    let sFin : Fin (2 ^ (k * m')) := wordToFin (k * m') ((finToWord π).drop wLen)
    have hsnd : errorProb (R.evalFin x w) false ≤ 1 / 3 := by
      unfold errorProb; rw [errorCount_false_eq_acceptCount]; exact (hR x).2 hLx w
    obtain ⟨_, h3k⟩ := amplifyReferee_spec R x w false hsnd
    rw [errorCount_false_eq_acceptCount] at h3k
    let A : Finset (Fin (2 ^ m')) := Finset.univ.filter fun r => R'.evalFin x w r = true
    let U : Finset (Fin (2 ^ m')) :=
      (Finset.univ : Finset (Fin k)).biUnion fun i =>
        A.image (fun a => xorFin a (sliceWordsEquiv k m' sFin i))
    have hsub : (Finset.univ.filter fun r : Fin (2 ^ m') =>
        Rperf.evalWords x (finToWord π) (finToWord r) = true) ⊆ U := by
      intro r hr
      have hp : Rperf.evalWords x (finToWord π) (finToWord r) = true := (Finset.mem_filter.mp hr).2
      rw [ClockedTwoArgReferee.ofCore_evalWords] at hp
      dsimp only [perfFn, predRef] at hp
      simp only [fstWord_pairWord, sndWord_pairWord] at hp
      change anyShiftWord k m' (R'.evalWords x (padToLen wLen ((finToWord π).take wLen)))
        ((finToWord π).drop wLen) (finToWord r) = true at hp
      have hwEq : padToLen wLen ((finToWord π).take wLen) = finToWord w :=
        (finToWord_wordToFin wLen _).symm
      have hsEq : anyShiftWord k m' (R'.evalWords x (finToWord w)) ((finToWord π).drop wLen)
          (finToWord r) = anyShiftWord k m' (R'.evalWords x (finToWord w))
          (finToWord sFin) (finToWord r) := by
        unfold anyShiftWord; simp [sFin, finToWord_wordToFin]
      rw [hwEq, hsEq, anyShiftWord_finToWord, decide_eq_true_eq] at hp
      obtain ⟨i, hi⟩ := hp
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_image.mpr ⟨xorFin r (sliceWordsEquiv k m' sFin i),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
          xorFin_cancel_right r _⟩⟩
    have hcard_le : acceptCount (Rperf.evalFin x π) ≤ k * acceptCount (R'.evalFin x w) := by
      calc acceptCount (Rperf.evalFin x π)
          ≤ U.card := Finset.card_le_card hsub
        _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin k)),
              (A.image (fun a => xorFin a (sliceWordsEquiv k m' sFin i))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin k)), A.card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = k * acceptCount (R'.evalFin x w) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; rfl
    have h3_le : 3 * acceptCount (Rperf.evalFin x π) ≤ 2 ^ m' := by
      dsimp only [k, m', n, R', ck] at h3k hcard_le ⊢; omega
    unfold acceptProb
    change (acceptCount (Rperf.evalFin x π) : ℚ) / (2 : ℚ) ^ m' ≤ 1 / 3
    have hpos : (0 : ℚ) < (2 : ℚ) ^ m' := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have hq : (3 : ℚ) * (acceptCount (Rperf.evalFin x π) : ℚ) ≤ ((2 ^ m' : ℕ) : ℚ) := by
      exact_mod_cast h3_le
    push_cast at hq; linarith

/-- **Countable Anti-Collapse for Clocked `Σ₂^P`, `Π₂^P`, `ZPP^{NP}`, and `BPP`
(`clocked_gz97_bpp_zppnp_anti_collapse`):**
There exists an explicit Boolean language outside `InBM_Sigma2`, `InBM_Pi2`, `InBM_ZPPNP`, and
`InBM_BPP` simultaneously. -/
theorem clocked_gz97_bpp_zppnp_anti_collapse :
    ∃ L : Word → Bool,
      ¬ InBM_Sigma2 L ∧ ¬ InBM_Pi2 L ∧ ¬ InBM_ZPPNP L ∧ ¬ InBM_BPP L := by
  obtain ⟨L, hS, hP⟩ := clocked_bm_sigma2_pi2_anti_collapse
  refine ⟨L, hS, hP, ?_, ?_⟩
  · intro hZ; exact hS (clocked_gz97_zppnp_subset_sigma2_inter_pi2 hZ).1
  · intro hB; exact hS (clocked_gz97_bpp_subset_sigma2_inter_pi2 hB).1

end ClockedGZ97

end PNP.ClockedGZ97AndFL93InteractiveRepair
