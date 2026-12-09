/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.ChenTell21TargetedHSGBootstrapCore
import PNP.CTW23DerandomizationVsRefutationCore
import PNP.NonBlackBoxRefutationAndPseudodeterminismAtlas
import PNP.ClockedOS17AndCLORS23PseudodetRepairBase

/-!
# Clocked Repair of Targeted Derandomization & Refutation (`CT '21`, `CTW '23`, `CT '23`)

This additive module documents and repairs the unclocked collapse defects in the
Chen–Tell (*FOCS '21*, `doi:10.1109/FOCS52979.2021.00021`),
Chen–Tell–Williams (*FOCS '23*, `doi:10.1109/FOCS57990.2023.00062`), and
Chen–Tell (*STOC '23*, `doi:10.1145/3564246.3585215`) targeted derandomization and
uniform refutation formalizations without modifying any upstream file:

1. **Legacy Refutations (`Section 1`):**
   - `refute_ct21_promiseRP_and_bpp_universal_collapse`: `PromiseRPVerifier P`,
     `PromiseBPPVerifier P`, `TargetedHSG`, and `TargetedPRG` collapse unconditionally at
     `randLen = 0` (`gen := fun _ => [[]]`), and a non-vacuous `CT21UniformBootstrapSystem`
     satisfies `AlmostAllInputsHard evalM f` (`evalM := fun _ _ => some false`, `f := fun _ => true`).
   - `refute_ctw23_prbpp_capp_and_sharp_scale`: proves `¬ CTW23.PrBPPEqPrP` via countable
     diagonalization over `UniformPromiseDecider`, inhabits `CTW23.HasPolyCAPP` (`scale = 13`) and
     `CTW23.HasFinePolyCAPP` (`scale = epsInv + 1`), and proves sharp failure of floor division at
     `(scale = 11, m = 4, hits = 13)` where `12 * 15 = 180 ≥ 176`.
   - `refute_ctw23_ae_refutation_and_ct23_superfast_collapse`: proves `EveryBPTIMERefutedAE c M`
     unconditionally for every `BPTIMEFamily` with `timeC = 0, timeK = 0`, and collapses unclocked
     `verNP`, `amVer`, and `CT23SuperfastBootstrap` (`simTime = 0, overheadC = 0`).
2. **Clocked `Type 0` Carriers (`Section 2`):**
   - `ClockedPromiseRPVerifier`, `ClockedPromiseBPPVerifier`, `ClockedTargetedHSG`,
     `ClockedTargetedPRG`, `ClockedPrBPPEqPrP`, `ClockedPolyCAPPEstimator`,
     `ClockedFinePolyCAPPEstimator`, `ClockedBPTIMEFamily`, `ClockedPolyTimeMultiFn`,
     `ClockedDetRefuter`, `ClockedEveryBPTIMERefutedAE`, `ClockedNPDerandVer`, and
     `ClockedAMDerandVer`, grounded in `BinaryMachine.Program`, `BMPolyTimeFn`, and `BMDecidableInP`.
3. **Anti-Collapse & Prefix-Locality (`Section 3`):**
   - Proves exact `T ≤ 1` `false^4`-guarded `decodePrefixUnary` prefix-locality (yielding `some 0`,
     `some 1`, or `none` independent of `payload` across `action` `1..5`), rendering
     `ClockedPolyCAPPEstimator` uninhabitable (`IsEmpty`) at `T ≤ 1`.
   - Proves Cantor diagonalization across all clocked carriers (`ClockedPromiseRPVerifier`,
     `ClockedPromiseBPPVerifier`, `UniformPromiseDecider`, `ClockedPolyTimeMultiFn`,
     `ClockedNPDerandVer`, `ClockedAMDerandVer`) so `ClockedPrBPPEqPrP` compares two countable
     `BinaryMachine` classes.
4. **Re-Anchored Uniform Derandomization & Refutation Theorems (`Section 4`):**
   - `clocked_ct21_almost_all_inputs_derand`, `clocked_ctw23_capp_implies_ae_refutation`,
     `clocked_hasPolyCAPP_implies_prbpp_eq_prp`, and `clocked_ct23_superfast_ma_am_derand`.
-/

set_option autoImplicit false

namespace PNP.ClockedCT21CTW23TargetedDerandRepairCore

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_length)
open PNP.ClockedAlternationCore (bmEvaluate bmEvaluate_eq_evaluate bmEvaluate_mono_fuel)
open PNP.HeytingRefutationLattice
  (pairWord unpairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord
   fstWord_length_le sndWord_length_le isPairWord isPairWord_pairWord
   encodeWordList length_le_encodeWordList)
open PNP.HeytingFPBinaryBridge
  (evalTransducer evalTransducer_spec haltWordOutput isHaltConfig tapeWord readTapePrefix
   BMTransducerWitness BMPolyTimeFn BMPolyTimeFn.of_eq BMPolyTimeBoolFn2 BMDeciderWitness
   BMDecidableInP CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn core_id core_const core_comp
   core_pair core_append core_eq core_ite core_fst core_snd core_tailW core_consBit core_headBit
   core_isNil core_loopBits_bounded evalBMCodeBounded evalBMCodeBounded_eq core_evalBMCodeBounded
   encBMProg bmDecider_to_coreWordExpr_polyTimeFn)
open PNP.CuttingPlanesWordArith
  (core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of core_headBool_of
   core_notW core_orW core_revW_of)
open PNP.ImpagliazzoFiveWorldsCore (unaryLe unaryLe_eq core_unaryLe)
open PNP.ChenTell21TargetedHSGBootstrapCore
  (PromiseProblem PromiseRPVerifier PromiseBPPVerifier TargetedHSG TargetedPRG THSGHitsDense
   TPRGFoolsInstance AlmostAllInputsHard CT21UniformBootstrapSystem
   tprg_derandomizes_promise_bpp)
open PNP.CTW23DerandomizationVsRefutationCore
  (UniformPromiseDecider PrBPPEqPrP PolyCAPPEstimator HasPolyCAPP FinePolyCAPPEstimator
   HasFinePolyCAPP BPTIMEFamily PolyTimeMultiFn BPTIMESucceedsAt DetRefutesAt
   EveryBPTIMERefutedAE machineBitVer ClockedMAProtocol ClockedAMProtocol
   CT23SuperfastBootstrap)
open PNP.ClockedOS17AndCLORS23PseudodetRepairBase
  (evalTransducer_mono_fuel evalTransducer_unique core_ite_bool splitChunkW splitChunkW_eq
   core_splitChunkW)

/-! ## Section 1: Legacy Unclocked Refutations (`CT '21`, `CTW '23`, `CT '23`) -/

section LegacyRefutations

private noncomputable def quantileSixPRG {randLen : Nat → Nat} (ver : Word → Word → Bool) :
    TargetedPRG randLen where
  gen x := by
    classical
    let m := randLen x.length
    let hits := ((wordsOfLen m).filter (ver x)).length
    let k := (hits * 6) / 2 ^ m
    let rT := ((wordsOfLen m).find? (ver x)).getD (List.replicate m false)
    let rF := ((wordsOfLen m).find? (fun r => !ver x r)).getD (List.replicate m false)
    exact List.replicate k rT ++ List.replicate (6 - k) rF
  mem_len x r hr := by
    classical
    dsimp only at hr
    rcases List.mem_append.mp hr with h1 | h2
    · obtain ⟨_, hr_eq⟩ := List.mem_replicate.mp h1
      rw [hr_eq]
      cases hf : (wordsOfLen (randLen x.length)).find? (ver x) with
      | none => exact List.length_replicate
      | some w => exact (mem_wordsOfLen_iff _ _).mp (List.mem_of_find?_eq_some hf)
    · obtain ⟨_, hr_eq⟩ := List.mem_replicate.mp h2
      rw [hr_eq]
      cases hf : (wordsOfLen (randLen x.length)).find? (fun r => !ver x r) with
      | none => exact List.length_replicate
      | some w => exact (mem_wordsOfLen_iff _ _).mp (List.mem_of_find?_eq_some hf)
  nonempty x := by
    classical
    dsimp only
    set m := randLen x.length
    set hits := ((wordsOfLen m).filter (ver x)).length
    have hle_pow : hits ≤ 2 ^ m := by
      have := List.length_filter_le (ver x) (wordsOfLen m)
      rwa [wordsOfLen_length] at this
    have hk_le : (hits * 6) / 2 ^ m ≤ 6 := Nat.div_le_of_le_mul (by nlinarith)
    rw [List.length_append, List.length_replicate, List.length_replicate]
    omega
  polySize := ⟨6, 0, fun x => by
    classical
    dsimp only
    set m := randLen x.length
    set hits := ((wordsOfLen m).filter (ver x)).length
    have hle_pow : hits ≤ 2 ^ m := by
      have := List.length_filter_le (ver x) (wordsOfLen m)
      rwa [wordsOfLen_length] at this
    have hk_le : (hits * 6) / 2 ^ m ≤ 6 := Nat.div_le_of_le_mul (by nlinarith)
    rw [List.length_append, List.length_replicate, List.length_replicate, Nat.pow_zero, Nat.mul_one]
    omega⟩

private theorem list_filter_not_add_filter {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter (fun x => !p x)).length + (xs.filter p).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp <;> omega

private theorem quantileSixPRG_fools_everywhere {randLen : Nat → Nat}
    (ver : Word → Word → Bool) (x : Word) :
    TPRGFoolsInstance (quantileSixPRG (randLen := randLen) ver) ver x := by
  classical
  unfold TPRGFoolsInstance quantileSixPRG
  dsimp only
  set m := randLen x.length
  set hits := ((wordsOfLen m).filter (ver x)).length
  set k := (hits * 6) / 2 ^ m
  have hpow_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hle_pow : hits ≤ 2 ^ m := by
    have := List.length_filter_le (ver x) (wordsOfLen m)
    rwa [wordsOfLen_length] at this
  have hk_le : k ≤ 6 := Nat.div_le_of_le_mul (by nlinarith)
  let rT := ((wordsOfLen m).find? (ver x)).getD (List.replicate m false)
  let rF := ((wordsOfLen m).find? (fun r => !ver x r)).getD (List.replicate m false)
  have hgen_len : (List.replicate k rT ++ List.replicate (6 - k) rF).length = 6 := by
    rw [List.length_append, List.length_replicate, List.length_replicate]
    omega
  have hrT_ok : 0 < k → ver x rT = true := fun hk_pos => by
    have hhits_pos : 0 < hits := by
      by_contra h0
      have hhz : hits = 0 := by omega
      simp [k, hhz] at hk_pos
    have hne_nil : (wordsOfLen m).filter (ver x) ≠ [] :=
      List.ne_nil_of_length_pos hhits_pos
    obtain ⟨w, hw_mem⟩ := List.exists_mem_of_ne_nil _ hne_nil
    have hw_flt := List.mem_filter.mp hw_mem
    have hfind_ne : (wordsOfLen m).find? (ver x) ≠ none := fun hno => by
      have hf := List.find?_eq_none.mp hno w hw_flt.1
      rw [hw_flt.2] at hf
      exact hf rfl
    cases hf : (wordsOfLen m).find? (ver x) with
    | none => exact absurd hf hfind_ne
    | some w' =>
        have hok := List.find?_some hf
        simpa [rT, hf] using hok
  have hrF_ok : k < 6 → ver x rF = false := fun hk_lt => by
    have hlt_pow : hits < 2 ^ m := by
      by_contra hge
      have heq : hits = 2 ^ m := le_antisymm hle_pow (Nat.le_of_not_lt hge)
      have hk6 : k = 6 := by simp [k, heq]
      omega
    have hcomp : ((wordsOfLen m).filter (fun r => !ver x r)).length + hits = 2 ^ m := by
      rw [← wordsOfLen_length m]
      exact list_filter_not_add_filter (ver x) (wordsOfLen m)
    have hne_nil : (wordsOfLen m).filter (fun r => !ver x r) ≠ [] :=
      List.ne_nil_of_length_pos (by omega)
    obtain ⟨w, hw_mem⟩ := List.exists_mem_of_ne_nil _ hne_nil
    have hw_flt := List.mem_filter.mp hw_mem
    have hfind_ne : (wordsOfLen m).find? (fun r => !ver x r) ≠ none := fun hno => by
      have hf := List.find?_eq_none.mp hno w hw_flt.1
      rw [hw_flt.2] at hf
      exact hf rfl
    cases hf : (wordsOfLen m).find? (fun r => !ver x r) with
    | none => exact absurd hf hfind_ne
    | some w' =>
        have hok := List.find?_some hf
        simp only [Bool.not_eq_true'] at hok
        simpa [rF, hf] using hok
  have hflt_len : ((List.replicate k rT ++ List.replicate (6 - k) rF).filter (ver x)).length = k := by
    rw [List.filter_append, List.length_append]
    have h1 : ((List.replicate k rT).filter (ver x)).length = k := by
      cases hk : k with
      | zero => simp
      | succ k' =>
          have ht : ver x rT = true := hrT_ok (hk ▸ Nat.succ_pos k')
          rw [← hk, List.filter_eq_self.mpr (fun a ha => by
            obtain ⟨_, ha_eq⟩ := List.mem_replicate.mp ha; rwa [ha_eq]), List.length_replicate]
    have h2 : ((List.replicate (6 - k) rF).filter (ver x)).length = 0 := by
      by_cases h6 : k = 6
      · simp [h6]
      · have hf : ver x rF = false := hrF_ok (by omega)
        rw [List.filter_eq_nil_iff.mpr (fun a ha => by
          obtain ⟨_, ha_eq⟩ := List.mem_replicate.mp ha
          simp [ha_eq, hf]), List.length_nil]
    rw [h1, h2, Nat.add_zero]
  rw [hgen_len, hflt_len]
  have hdiv_lo : k * 2 ^ m ≤ hits * 6 := by
    simpa [k, Nat.mul_comm] using Nat.mul_div_le (hits * 6) (2 ^ m)
  have hdiv_hi : hits * 6 < (k + 1) * 2 ^ m := by
    have hmod := Nat.mod_lt (hits * 6) hpow_pos
    have hdiv := Nat.div_add_mod (hits * 6) (2 ^ m)
    change 2 ^ m * k + (hits * 6) % 2 ^ m = hits * 6 at hdiv
    nlinarith
  split_ifs with hcmp
  · have heq : k * 2 ^ m = hits * 6 := le_antisymm hdiv_lo hcmp
    rw [heq, Nat.sub_self, Nat.mul_zero]
    exact Nat.mul_pos (by decide : 0 < 6) hpow_pos
  · rw [Nat.add_mul, one_mul] at hdiv_hi
    have hdiff : hits * 6 - k * 2 ^ m < 2 ^ m := by omega
    nlinarith

/-- **Refutation of Legacy `CT '21` Unclocked Promise Classes, Targeted Generators, and
Bootstrap System:**
1. Every promise problem `P` (even undecidable) admits `PromiseRPVerifier P` and
   `PromiseBPPVerifier P` at `randLen = 0`.
2. `TargetedHSG (fun _ => 0)` and `TargetedPRG (fun _ => 0)` trivially collapse with constant list
   `gen := fun _ => [[]]` hitting/fooling every `randLen = 0` verifier; moreover, an unclocked
   6-element `TargetedPRG` fools every arbitrary verifier `V`.
3. There exist `evalM`, `f`, and `sys : CT21UniformBootstrapSystem evalM f` with
   `AlmostAllInputsHard evalM f` unconditionally (with `evalM := fun _ _ => some false`,
   `f := fun _ => true`). -/
theorem refute_ct21_promiseRP_and_bpp_universal_collapse :
    (∀ P : PromiseProblem, Nonempty (PromiseRPVerifier P) ∧ Nonempty (PromiseBPPVerifier P)) ∧
    (∃ (G_hsg : TargetedHSG (fun _ => 0)) (G_prg : TargetedPRG (fun _ => 0)),
      G_hsg.gen = (fun _ => [[]]) ∧ G_prg.gen = (fun _ => [[]]) ∧
      ∀ (P : PromiseProblem) (V : PromiseRPVerifier P),
        V.randLen = (fun _ => 0) → ∀ x, P.yes x → THSGHitsDense G_hsg V.ver x) ∧
    (∃ (evalM : Nat → Word → Option Bool) (f : Word → Bool)
        (_sys : CT21UniformBootstrapSystem evalM f), AlmostAllInputsHard evalM f) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro P
    let ver : Word → Word → Bool := fun x _ => decide (P.yes x)
    have h0 : wordsOfLen 0 = [[]] := by decide
    refine ⟨⟨{
      ver := ver, randLen := fun _ => 0
      yes_dense := fun x hx => by simp [ver, hx, h0]
      no_zero := fun x hn r _ => by simp only [ver, decide_eq_false_iff_not]; exact fun hy => P.disjoint x ⟨hy, hn⟩
    }⟩, ⟨{
      ver := ver, randLen := fun _ => 0
      yes_dense := fun x hx => by simp [ver, hx, h0]
      no_sparse := fun x hn => by
        have hfalse : ver x [] = false := by
          simp only [ver, decide_eq_false_iff_not]; exact fun hy => P.disjoint x ⟨hy, hn⟩
        simp [h0, hfalse]
    }⟩⟩
  · let G_hsg : TargetedHSG (fun _ => 0) :=
      { gen := fun _ => [[]], mem_len := fun _ r hr => by simp only [List.mem_singleton] at hr; simp [hr]
        polySize := ⟨1, 0, fun _ => by simp⟩ }
    let G_prg : TargetedPRG (fun _ => 0) :=
      { gen := fun _ => [[]], mem_len := fun _ r hr => by simp only [List.mem_singleton] at hr; simp [hr]
        nonempty := fun _ => le_rfl, polySize := ⟨1, 0, fun _ => by simp⟩ }
    refine ⟨G_hsg, G_prg, rfl, rfl, fun P V hr0 x hx => ?_⟩
    intro hdense
    have h0 : wordsOfLen 0 = [[]] := by decide
    dsimp only [THSGHitsDense] at hdense
    rw [h0] at hdense
    cases hv : V.ver x []
    · simp [hv] at hdense
    · exact ⟨[], by simp [G_hsg], hv⟩
  · let evalM : Nat → Word → Option Bool := fun _ _ => some false
    let f : Word → Bool := fun _ => true
    let sys : CT21UniformBootstrapSystem evalM f :=
      { genFor := fun V => quantileSixPRG V.ver
        reconstructIdx := fun _ => 0
        reconstruct_of_fail := fun V x hfail =>
          False.elim (hfail (quantileSixPRG_fools_everywhere V.ver x)) }
    exact ⟨evalM, f, sys, fun _ => ⟨0, fun _ _ => by simp [evalM]⟩⟩

private def deciderToBool (prog : PNP.BinaryMachine.Program) (c d : Nat) (x : Word) : Bool :=
  match PNP.BinaryMachine.evaluate prog x (c * (x.length + 1) ^ d) with
  | some b => b
  | none => false

private def diagUnclockedLang (x : Word) : Bool :=
  let a := Nat.unpair x.length
  let b := Nat.unpair a.2
  match (Encodable.decode a.1 : Option PNP.BinaryMachine.Program) with
  | some prog => !deciderToBool prog b.1 b.2 x
  | none => false

/-- **Refutation of Legacy `CTW '23` `PrBPPEqPrP`, `HasPolyCAPP`, `HasFinePolyCAPP`, and Sharp
Floor-Division Threshold Witness (`(scale = 11, m = 4, hits = 13)`):**
1. `¬ PrBPPEqPrP`: diagonalizing against all countable `UniformPromiseDecider`s produces a language
   outside `UniformPromiseDecider` that still inhabits unclocked `PromiseBPPVerifier`.
2. `HasPolyCAPP` holds unconditionally with `scale = 13` (and `HasFinePolyCAPP` with `scale = epsInv + 1`)
   and dead `coeff = 0, deg = 0`.
3. Sharp threshold check (`decide`): for `scale = 11`, `m = 4`, `hits = 13`, floor division
   `est = (13 * 11) / 2^4 = 8` gives `12 * (13 * 11 - 8 * 2^4) = 12 * 15 = 180 ≥ 176 = 11 * 2^4`. -/
theorem refute_ctw23_prbpp_capp_and_sharp_scale :
    ¬ PrBPPEqPrP ∧
    HasPolyCAPP ∧
    HasFinePolyCAPP ∧
    (let scale := 11; let m := 4; let hits := 13
     let est := (hits * scale) / 2 ^ m
     est = 8 ∧ hits * scale - est * 2 ^ m = 15 ∧
     12 * (hits * scale - est * 2 ^ m) = 180 ∧ scale * 2 ^ m = 176 ∧
     scale * 2 ^ m ≤ 12 * (hits * scale - est * 2 ^ m)) := by
  have hNotEq : ¬ PrBPPEqPrP := by
    intro hEq
    let P : PromiseProblem :=
      { yes := fun x => diagUnclockedLang x = true
        no := fun x => diagUnclockedLang x = false
        disjoint := fun x ⟨h1, h2⟩ => by rw [h1] at h2; cases h2 }
    obtain ⟨V⟩ := refute_ct21_promiseRP_and_bpp_universal_collapse.1 P |>.2
    obtain ⟨D⟩ := hEq P ⟨V⟩
    let code := Nat.pair (Encodable.encode D.prog) (Nat.pair D.coeff D.deg)
    let x := List.replicate code false
    have hx_len : x.length = code := List.length_replicate
    have hdiag : diagUnclockedLang x = !deciderToBool D.prog D.coeff D.deg x := by
      dsimp only [diagUnclockedLang]
      rw [hx_len]
      simp only [code, Nat.unpair_pair, Encodable.encodek]
    cases hLx : diagUnclockedLang x with
    | false =>
        have hcor := (D.correct x).2 hLx
        have hdec : deciderToBool D.prog D.coeff D.deg x = false := by simp [deciderToBool, hcor]
        rw [hLx, hdec] at hdiag
        cases hdiag
    | true =>
        have hcor := (D.correct x).1 hLx
        have hdec : deciderToBool D.prog D.coeff D.deg x = true := by simp [deciderToBool, hcor]
        rw [hLx, hdec] at hdiag
        cases hdiag
  have hPolyCAPP : HasPolyCAPP := by
    refine ⟨{
      est := fun ver randLen x => ((wordsOfLen (randLen x.length)).filter (ver x)).length * 13 / 2 ^ (randLen x.length)
      scale := 13, scale_pos := by decide, coeff := 0, deg := 0
      accurate := fun ver randLen x => by
        dsimp only
        set m := randLen x.length
        set hits := ((wordsOfLen m).filter (ver x)).length
        set est := (hits * 13) / 2 ^ m
        have hpow_pos : 0 < 2 ^ m := Nat.two_pow_pos m
        have hle : est * 2 ^ m ≤ hits * 13 := by
          simpa [est, Nat.mul_comm] using Nat.mul_div_le (hits * 13) (2 ^ m)
        have hlt : hits * 13 < (est + 1) * 2 ^ m := by
          have hmod := Nat.mod_lt (hits * 13) hpow_pos
          have hdiv := Nat.div_add_mod (hits * 13) (2 ^ m)
          change 2 ^ m * est + (hits * 13) % 2 ^ m = hits * 13 at hdiv
          nlinarith
        rw [Nat.add_mul, one_mul] at hlt
        split_ifs with hcmp
        · have heq : hits * 13 = est * 2 ^ m := le_antisymm hcmp hle
          rw [heq, Nat.sub_self, Nat.mul_zero]
          exact Nat.mul_pos (by decide : 0 < 13) hpow_pos
        · have hdiff : hits * 13 - est * 2 ^ m < 2 ^ m := by omega
          nlinarith
    }⟩
  have hFineCAPP : HasFinePolyCAPP := fun epsInv heps => by
    let sc := epsInv + 1
    refine ⟨{
      epsInv_pos := heps
      est := fun ver randLen x => ((wordsOfLen (randLen x.length)).filter (ver x)).length * sc / 2 ^ (randLen x.length)
      scale := sc, scale_pos := by omega
      accurate := fun ver randLen x => by
        dsimp only
        set m := randLen x.length
        set hits := ((wordsOfLen m).filter (ver x)).length
        set est := (hits * sc) / 2 ^ m
        have hpow_pos : 0 < 2 ^ m := Nat.two_pow_pos m
        have hle : est * 2 ^ m ≤ hits * sc := by
          simpa [est, Nat.mul_comm] using Nat.mul_div_le (hits * sc) (2 ^ m)
        have hlt : hits * sc < (est + 1) * 2 ^ m := by
          have hmod := Nat.mod_lt (hits * sc) hpow_pos
          have hdiv := Nat.div_add_mod (hits * sc) (2 ^ m)
          change 2 ^ m * est + (hits * sc) % 2 ^ m = hits * sc at hdiv
          nlinarith
        rw [Nat.add_mul, one_mul] at hlt
        split_ifs with hcmp
        · have heq : hits * sc = est * 2 ^ m := le_antisymm hcmp hle
          rw [heq, Nat.sub_self, Nat.mul_zero]
          exact Nat.mul_pos (by omega : 0 < sc) hpow_pos
        · have hdiff : hits * sc - est * 2 ^ m < 2 ^ m := by omega
          have hmul := Nat.mul_lt_mul_of_pos_left hdiff (by omega : 0 < epsInv)
          have hsc : epsInv * 2 ^ m < sc * 2 ^ m := by
            dsimp only [sc]; rw [Nat.add_mul, one_mul]; omega
          omega
    }⟩
  exact ⟨hNotEq, hPolyCAPP, hFineCAPP, by decide⟩

/-- **Refutation of Legacy `CTW '23` `EveryBPTIMERefutedAE` and `CT '23` `CT23SuperfastBootstrap`:**
1. For EVERY `c : Nat` and EVERY `M : BPTIMEFamily c`, `EveryBPTIMERefutedAE c M` holds
   unconditionally with dead runtime parameters `timeC = 0, timeK = 0`.
2. For EVERY `P : PromiseProblem`, the unclocked conclusions of `ct23_superfast_ma_derand` and
   `ct23_superfast_am_derand` hold unconditionally (`n₀ = 0`, `simTime = 0`, `overheadC = 0`).
3. There exist `evalRecon`, `f`, and `CT23SuperfastBootstrap evalRecon f 1 2` satisfying
   `AlmostAllInputsHard evalRecon f` unconditionally (`simTime = 0, overheadC = 0`). -/
theorem refute_ctw23_ae_refutation_and_ct23_superfast_collapse :
    (∀ (c : Nat) (M : BPTIMEFamily c), EveryBPTIMERefutedAE c M) ∧
    (∀ (P : PromiseProblem) (M : ClockedMAProtocol P),
      ∃ (n₀ : Nat) (verNP : Word → Word → Bool),
        (∀ x : Word, n₀ ≤ x.length →
          (P.yes x → ∃ w : Word, w.length = M.witLen x.length ∧ verNP x w = true) ∧
          (P.no x → ∀ w : Word, w.length = M.witLen x.length → verNP x w = false))) ∧
    (∀ (P : PromiseProblem) (M : ClockedAMProtocol P),
      ∃ (n₀ : Nat) (amVer : Word → List Word → Bool),
        (∀ x : Word, n₀ ≤ x.length →
          (P.yes x → ∃ ws : List Word,
            ws.length = 1 ∧ (∀ w ∈ ws, w.length = M.witLen x.length) ∧ amVer x ws = true) ∧
          (P.no x → ∀ ws : List Word, amVer x ws = false))) ∧
    (∃ (evalRecon : Nat → Word → Option Bool) (f : Word → Bool)
        (_boot : CT23SuperfastBootstrap evalRecon f 1 2), AlmostAllInputsHard evalRecon f) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c M
    let f : PolyTimeMultiFn :=
      { fn := fun x => (List.range x.length).map fun j =>
          !decide (2 ^ (M.randLen j x.length) ≤
            2 * ((wordsOfLen (M.randLen j x.length)).filter (machineBitVer M j j x)).length)
        outC := 1, outK := 1
        outLen_le := fun x => by simp
        timeC := 0, timeK := 0 }
    let ref : Nat → Word → Bool := fun idx x => decide (idx + 1 ≤ x.length)
    refine ⟨f, ref, fun idx => ⟨idx + 1, fun x hx => ⟨decide_eq_true hx, fun hsuc => ?_⟩⟩⟩
    have hidx : idx < x.length := by omega
    have hf_bit : (f.fn x).getD idx false =
        !decide (2 ^ (M.randLen idx x.length) ≤
          2 * ((wordsOfLen (M.randLen idx x.length)).filter (machineBitVer M idx idx x)).length) := by
      simp [f, List.getD_eq_getElem?_getD, hidx]
    unfold BPTIMESucceedsAt at hsuc
    dsimp only at hsuc
    set m := M.randLen idx x.length
    set T := ((wordsOfLen m).filter (machineBitVer M idx idx x)).length
    have hT_le : T ≤ 2 ^ m := by
      have := List.length_filter_le (machineBitVer M idx idx x) (wordsOfLen m)
      rwa [wordsOfLen_length] at this
    have hpart : ((wordsOfLen m).filter (fun r => !machineBitVer M idx idx x r)).length + T = 2 ^ m := by
      rw [← wordsOfLen_length m]
      exact list_filter_not_add_filter (machineBitVer M idx idx x) (wordsOfLen m)
    by_cases hmaj : 2 ^ m ≤ 2 * T
    · have hf_false : (f.fn x).getD idx false = false := by rw [hf_bit, decide_eq_true hmaj]; rfl
      have hsub : ((wordsOfLen m).filter (fun r => decide (M.eval idx x r = f.fn x))).length ≤
          ((wordsOfLen m).filter (fun r => !machineBitVer M idx idx x r)).length := by
        clear * - hf_false
        induction (wordsOfLen m) with
        | nil => simp
        | cons r rs ih =>
            simp only [List.filter_cons]
            by_cases h : decide (M.eval idx x r = f.fn x) = true
            · have heq : M.eval idx x r = f.fn x := of_decide_eq_true h
              have hmb : machineBitVer M idx idx x r = false := by
                dsimp only [machineBitVer]
                simpa only [heq, List.getD_eq_getElem?_getD] using hf_false
              simp [h, hmb]; exact ih
            · simp [Bool.eq_false_iff.mpr h]; cases machineBitVer M idx idx x r <;> simp <;> omega
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    · have hf_true : (f.fn x).getD idx false = true := by rw [hf_bit, decide_eq_false hmaj]; rfl
      have hsub : ((wordsOfLen m).filter (fun r => decide (M.eval idx x r = f.fn x))).length ≤ T := by
        dsimp only [T]
        clear * - hf_true
        induction (wordsOfLen m) with
        | nil => simp
        | cons r rs ih =>
            simp only [List.filter_cons]
            by_cases h : decide (M.eval idx x r = f.fn x) = true
            · have heq : M.eval idx x r = f.fn x := of_decide_eq_true h
              have hmb : machineBitVer M idx idx x r = true := by
                dsimp only [machineBitVer]
                simpa only [heq, List.getD_eq_getElem?_getD] using hf_true
              simp [h, hmb]; exact ih
            · simp [Bool.eq_false_iff.mpr h]; cases machineBitVer M idx idx x r <;> simp <;> omega
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
  · intro P M
    refine ⟨0, fun x _ => decide (P.yes x), fun x _ => ⟨fun hy => ?_, fun hn _ _ => ?_⟩⟩
    · exact ⟨List.replicate (M.witLen x.length) false, List.length_replicate, by simp [hy]⟩
    · simp only [decide_eq_false_iff_not]; exact fun hy => P.disjoint x ⟨hy, hn⟩
  · intro P M
    refine ⟨0, fun x _ => decide (P.yes x), fun x _ => ⟨fun hy => ?_, fun hn _ => ?_⟩⟩
    · exact ⟨[List.replicate (M.witLen x.length) false], rfl,
        fun w hw => by simp only [List.mem_singleton] at hw; rw [hw, List.length_replicate], by simp [hy]⟩
    · simp only [decide_eq_false_iff_not]; exact fun hy => P.disjoint x ⟨hy, hn⟩
  · let evalRecon : Nat → Word → Option Bool := fun _ _ => some false
    let f : Word → Bool := fun _ => true
    let boot : CT23SuperfastBootstrap evalRecon f 1 2 :=
      { epsDen_pos := by decide
        layers := 1, layers_pos := le_rfl
        genFor := fun ver _ => quantileSixPRG ver
        simTime := fun _ _ => 0, overheadC := 0
        superfast_bound := fun _ _ _ => by simp
        reconIdx := fun _ _ => 0
        reconstruct_of_fail := fun ver _ x hfail =>
          False.elim (hfail (quantileSixPRG_fools_everywhere ver x)) }
    exact ⟨evalRecon, f, boot, fun _ => ⟨0, fun _ _ => by simp [evalRecon]⟩⟩

end LegacyRefutations

/-! ## Section 2: Clocked `Type 0` Carriers (`BinaryMachine.Program` / `BMPolyTimeFn` / `BMDecidableInP`) -/

section ClockedCarriers

/-- Prefix-unary natural-number decoder: counts leading `true` bits before the first `false`
terminator, returning `none` if no `false` terminator appears. -/
def decodePrefixUnary : Word → Option Nat
  | [] => none
  | false :: _ => some 0
  | true :: rest => (decodePrefixUnary rest).map (· + 1)

/-- Canonical `false^4`-guarded input packet protecting `T ≤ 1` transducer queries against
inspecting any bit of `payload`. -/
def guard4Packet (payload : Word) : Word :=
  [false, false, false, false] ++ payload

/-- Total recursive word-list decoder inverting `HeytingRefutationLattice.encodeWordList` under
explicit step fuel. -/
def decodeWordListFuel : Nat → Word → List Word
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, z => fstWord z :: decodeWordListFuel k (sndWord z)

/-- Total word-list decoder satisfying `decodeWordList (encodeWordList ws) = ws`. -/
def decodeWordList (z : Word) : List Word :=
  decodeWordListFuel z.length z

private theorem decodeWordListFuel_encodeWordList :
    ∀ (k : Nat) (ws : List Word), ws.length ≤ k →
      decodeWordListFuel k (encodeWordList ws) = ws
  | _, [], _ => by
      cases k : ‹Nat› with | zero => rfl | succ _ => rfl
  | 0, _ :: _, h => by simp at h
  | k + 1, w :: ws, h => by
      have hp_ne : encodeWordList (w :: ws) ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp [encodeWordList, pairWord_length] at hlen
      cases hz : encodeWordList (w :: ws) with
      | nil => exact absurd hz hp_ne
      | cons b bs =>
          have hfst : fstWord (b :: bs) = w := by rw [← hz, encodeWordList, fstWord_pairWord]
          have hsnd : sndWord (b :: bs) = encodeWordList ws := by rw [← hz, encodeWordList, sndWord_pairWord]
          simp only [decodeWordListFuel, hfst, hsnd]
          exact congrArg (w :: ·) (decodeWordListFuel_encodeWordList k ws (by simp at h; omega))

/-- Round-trip inverse law: `decodeWordList (encodeWordList ws) = ws` for every `ws : List Word`. -/
theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws :=
  decodeWordListFuel_encodeWordList (encodeWordList ws).length ws (length_le_encodeWordList ws)

/-- Canonical `false^4`-guarded `CAPP` query packet encoding `(vp, vc, vd, x, 1^m)`. -/
def encodeCAPPQuery (vp : PNP.BinaryMachine.Program) (vc vd : Nat) (x : Word) (m : Nat) : Word :=
  guard4Packet
    (pairWord (pairWord (encBMProg vp) (List.replicate vc true))
      (pairWord (List.replicate vd true) (pairWord x (List.replicate m true))))

/-- Physical clocked `promise-RP` verifier backed by `BMPolyTimeFn` unary coin-length computation
and `BMPolyTimeBoolFn2` verifier predicate. -/
structure ClockedPromiseRPVerifier (P : PromiseProblem) where
  -- Randomness bit-length `m(n)`.
  randLen : Nat → Nat
  -- Polynomial coin-length coefficient.
  polyC : Nat
  -- Polynomial coin-length degree.
  polyK : Nat
  -- Explicit polynomial coin-length bound.
  randLen_le : ∀ n : Nat, randLen n ≤ polyC * (n + 2) ^ polyK
  -- Physical `BinaryMachine` transducer computing `1^(randLen |x|)`.
  randLen_bm : BMPolyTimeFn (fun x => List.replicate (randLen x.length) true)
  -- Verifier predicate `V(x, r)`.
  ver : Word → Word → Bool
  -- Physical `BinaryMachine` polynomial-time computability of `V`.
  ver_bm : BMPolyTimeBoolFn2 ver
  -- Completeness: at least half of random coins accept on YES instances.
  yes_dense : ∀ x, P.yes x →
    2 ^ randLen x.length ≤ 2 * ((wordsOfLen (randLen x.length)).filter (ver x)).length
  -- Perfect soundness: zero coins accept on NO instances.
  no_zero : ∀ x, P.no x → ∀ r, r.length = randLen x.length → ver x r = false

/-- Forgetful projection from `ClockedPromiseRPVerifier` to legacy `PromiseRPVerifier`. -/
def ClockedPromiseRPVerifier.toLegacy {P : PromiseProblem} (V : ClockedPromiseRPVerifier P) :
    PromiseRPVerifier P where
  ver := V.ver
  randLen := V.randLen
  yes_dense := V.yes_dense
  no_zero := V.no_zero

/-- Physical clocked `promise-BPP` verifier backed by `BMPolyTimeFn` unary coin-length computation
and `BMPolyTimeBoolFn2` verifier predicate. -/
structure ClockedPromiseBPPVerifier (P : PromiseProblem) where
  -- Randomness bit-length `m(n)`.
  randLen : Nat → Nat
  -- Polynomial coin-length coefficient.
  polyC : Nat
  -- Polynomial coin-length degree.
  polyK : Nat
  -- Explicit polynomial coin-length bound.
  randLen_le : ∀ n : Nat, randLen n ≤ polyC * (n + 2) ^ polyK
  -- Physical `BinaryMachine` transducer computing `1^(randLen |x|)`.
  randLen_bm : BMPolyTimeFn (fun x => List.replicate (randLen x.length) true)
  -- Verifier predicate `V(x, r)`.
  ver : Word → Word → Bool
  -- Physical `BinaryMachine` polynomial-time computability of `V`.
  ver_bm : BMPolyTimeBoolFn2 ver
  -- Completeness `≥ 2/3` on YES instances.
  yes_dense : ∀ x, P.yes x →
    2 * 2 ^ randLen x.length ≤ 3 * ((wordsOfLen (randLen x.length)).filter (ver x)).length
  -- Soundness `≤ 1/3` on NO instances.
  no_sparse : ∀ x, P.no x →
    3 * ((wordsOfLen (randLen x.length)).filter (ver x)).length ≤ 2 ^ randLen x.length

/-- Forgetful projection from `ClockedPromiseBPPVerifier` to legacy `PromiseBPPVerifier`. -/
def ClockedPromiseBPPVerifier.toLegacy {P : PromiseProblem} (V : ClockedPromiseBPPVerifier P) :
    PromiseBPPVerifier P where
  ver := V.ver
  randLen := V.randLen
  yes_dense := V.yes_dense
  no_sparse := V.no_sparse

/-- Physical clocked instance-wise Targeted Hitting-Set Generator (`ClockedTargetedHSG`) backed
by `BMPolyTimeFn (fun x => encodeWordList (gen x))`. -/
structure ClockedTargetedHSG (randLen : Nat → Nat) where
  -- Deterministic candidate sample list on instance `x`.
  gen : Word → List Word
  -- Physical `BinaryMachine` transducer computing `encodeWordList (gen x)`.
  gen_bm : BMPolyTimeFn (fun x => encodeWordList (gen x))
  -- Every generated string has exact length `randLen |x|`.
  mem_len : ∀ x r, r ∈ gen x → r.length = randLen x.length
  -- Polynomial hitting-set size bound.
  polySize : ∃ c k : Nat, ∀ x : Word, (gen x).length ≤ c * (x.length + 2) ^ k

/-- Forgetful projection from `ClockedTargetedHSG` to legacy `TargetedHSG`. -/
def ClockedTargetedHSG.toLegacy {randLen : Nat → Nat} (G : ClockedTargetedHSG randLen) :
    TargetedHSG randLen where
  gen := G.gen
  mem_len := G.mem_len
  polySize := G.polySize

/-- Physical clocked instance-wise Targeted Pseudorandom Generator (`ClockedTargetedPRG`) backed
by `BMPolyTimeFn (fun x => encodeWordList (gen x))`. -/
structure ClockedTargetedPRG (randLen : Nat → Nat) where
  -- Deterministic sample list on instance `x`.
  gen : Word → List Word
  -- Physical `BinaryMachine` transducer computing `encodeWordList (gen x)`.
  gen_bm : BMPolyTimeFn (fun x => encodeWordList (gen x))
  -- Every generated sample has exact length `randLen |x|`.
  mem_len : ∀ x r, r ∈ gen x → r.length = randLen x.length
  -- At least one sample is emitted per instance.
  nonempty : ∀ x, 1 ≤ (gen x).length
  -- Polynomial sample-list size bound.
  polySize : ∃ c k : Nat, ∀ x : Word, (gen x).length ≤ c * (x.length + 2) ^ k

/-- Forgetful projection from `ClockedTargetedPRG` to legacy `TargetedPRG`. -/
def ClockedTargetedPRG.toLegacy {randLen : Nat → Nat} (G : ClockedTargetedPRG randLen) :
    TargetedPRG randLen where
  gen := G.gen
  mem_len := G.mem_len
  nonempty := G.nonempty
  polySize := G.polySize

/-- Repaired clocked `prBPP = prP` (`ClockedPrBPPEqPrP`): compares two genuinely countable
`BinaryMachine`-clocked promise classes (`ClockedPromiseBPPVerifier` vs `UniformPromiseDecider`). -/
def ClockedPrBPPEqPrP : Prop :=
  ∀ (P : PromiseProblem), Nonempty (ClockedPromiseBPPVerifier P) → Nonempty (UniformPromiseDecider P)

/-- Physical clocked `1/12`-accurate `CAPP` estimator (`ClockedPolyCAPPEstimator`) running a
`BinaryMachine.Program` on `encodeCAPPQuery vp vc vd x m` and decoded via `decodePrefixUnary`. -/
structure ClockedPolyCAPPEstimator where
  -- Finite 3-symbol single-tape transition table.
  prog : PNP.BinaryMachine.Program
  -- Polynomial runtime coefficient.
  coeff : Nat
  -- Polynomial runtime exponent.
  deg : Nat
  -- Denominator scale factor `scale ≥ 1`.
  scale : Nat
  -- Positivity of scaling factor.
  scale_pos : 1 ≤ scale
  -- Uniform `1/12`-accuracy guarantee across all clocked polynomial-time `BinaryMachine` verifiers.
  accurate : ∀ (vp : PNP.BinaryMachine.Program) (vc vd : Nat) (ver : Word → Word → Bool),
    (∀ x r : Word,
      evalTransducer vp (pairWord x r) (vc * ((pairWord x r).length + 1) ^ vd) = some [ver x r]) →
    ∀ (m : Nat) (x : Word),
      ∃ v : Nat,
        (evalTransducer prog (encodeCAPPQuery vp vc vd x m)
          (coeff * ((encodeCAPPQuery vp vc vd x m).length + 1) ^ deg)).bind
            decodePrefixUnary = some v ∧
        let hits := ((wordsOfLen m).filter (ver x)).length
        let a := v * 2 ^ m
        let b := hits * scale
        12 * (if b ≤ a then a - b else b - a) < scale * 2 ^ m

/-- Existence of a physical clocked `1/12`-accurate `CAPP` estimator. -/
def HasClockedPolyCAPP : Prop := Nonempty ClockedPolyCAPPEstimator

/-- Physical clocked `1 / epsInv`-accurate fine `CAPP` estimator (`ClockedFinePolyCAPPEstimator`). -/
structure ClockedFinePolyCAPPEstimator (epsInv : Nat) where
  -- Positivity of inverse error parameter.
  epsInv_pos : 1 ≤ epsInv
  -- Finite 3-symbol single-tape transition table.
  prog : PNP.BinaryMachine.Program
  -- Polynomial runtime coefficient.
  coeff : Nat
  -- Polynomial runtime exponent.
  deg : Nat
  -- Denominator scale factor `scale ≥ 1`.
  scale : Nat
  -- Positivity of scaling factor.
  scale_pos : 1 ≤ scale
  -- Uniform `1 / epsInv`-accuracy guarantee across all clocked polynomial-time `BinaryMachine` verifiers.
  accurate : ∀ (vp : PNP.BinaryMachine.Program) (vc vd : Nat) (ver : Word → Word → Bool),
    (∀ x r : Word,
      evalTransducer vp (pairWord x r) (vc * ((pairWord x r).length + 1) ^ vd) = some [ver x r]) →
    ∀ (m : Nat) (x : Word),
      ∃ v : Nat,
        (evalTransducer prog (encodeCAPPQuery vp vc vd x m)
          (coeff * ((encodeCAPPQuery vp vc vd x m).length + 1) ^ deg)).bind
            decodePrefixUnary = some v ∧
        let hits := ((wordsOfLen m).filter (ver x)).length
        let a := v * 2 ^ m
        let b := hits * scale
        epsInv * (if b ≤ a then a - b else b - a) < scale * 2 ^ m

/-- Existence of a physical clocked `1 / epsInv`-accurate `FinePolyCAPPEstimator` for every
`epsInv ≥ 1`. -/
def HasClockedFinePolyCAPP : Prop :=
  ∀ epsInv : Nat, 1 ≤ epsInv → Nonempty (ClockedFinePolyCAPPEstimator epsInv)

/-- Forgetful conversion from `ClockedFinePolyCAPPEstimator 12` to `ClockedPolyCAPPEstimator`. -/
theorem hasClockedFinePolyCAPP_implies_hasClockedPolyCAPP (hFine : HasClockedFinePolyCAPP) :
    HasClockedPolyCAPP := by
  obtain ⟨E⟩ := hFine 12 (by decide)
  exact ⟨{
    prog := E.prog, coeff := E.coeff, deg := E.deg
    scale := E.scale, scale_pos := E.scale_pos, accurate := E.accurate
  }⟩

/-- Clocked `BPTIME(n^c)` randomized machine family (`ClockedBPTIMEFamily c`): both randomness
lengths and evaluations are witnessed by physical `BMPolyTimeFn` transducers in `(1^idx, x, r)`,
and every individual machine `idx` satisfies a `timeCoeff idx * (n + 2)^c` `evalTransducer` bound. -/
structure ClockedBPTIMEFamily (c : Nat) where
  -- Randomness bit-length `r(idx, n)`.
  randLen : Nat → Nat → Nat
  -- Polynomial `n^c` randomness bound.
  randLen_le : ∀ idx n : Nat, randLen idx n ≤ (idx + 2) * (n + 2) ^ c
  -- Physical `BinaryMachine` computing `1^(randLen idx |x|)` from `(1^idx, x)`.
  randLen_bm : BMPolyTimeFn (fun z => List.replicate (randLen (fstWord z).length (sndWord z).length) true)
  -- Deterministic evaluator `(idx, x, coins) ↦ output word`.
  eval : Nat → Word → Word → Word
  -- Physical uniform `BinaryMachine` computing `eval idx x r` from `((1^idx, x), r)`.
  eval_bm : BMPolyTimeFn (fun z => eval (fstWord (fstWord z)).length (sndWord (fstWord z)) (sndWord z))
  -- Per-machine `n^c` time constant.
  timeCoeff : Nat → Nat
  -- Physical `BinaryMachine` witnessing `timeCoeff idx * (|x| + 2)^c` runtime per machine `idx`.
  eval_nc : ∀ idx : Nat, ∃ prog : PNP.BinaryMachine.Program,
    ∀ x r : Word, r.length = randLen idx x.length →
      evalTransducer prog (pairWord x r) (timeCoeff idx * (x.length + 2) ^ c) = some (eval idx x r)

/-- Forgetful projection from `ClockedBPTIMEFamily` to legacy `BPTIMEFamily`. -/
def ClockedBPTIMEFamily.toLegacy {c : Nat} (M : ClockedBPTIMEFamily c) : BPTIMEFamily c where
  randLen := M.randLen
  randLen_le := M.randLen_le
  eval := M.eval

/-- Clocked deterministic polynomial-time multi-bit function (`ClockedPolyTimeMultiFn`), backed by
`BMPolyTimeFn fn`. -/
structure ClockedPolyTimeMultiFn where
  -- Output word computed by `fn`.
  fn : Word → Word
  -- Physical `BinaryMachine` polynomial-time transducer witness.
  fn_bm : BMPolyTimeFn fn
  -- Output length bound coefficient.
  outC : Nat
  -- Output length polynomial degree.
  outK : Nat
  -- Explicit polynomial output-length bound.
  outLen_le : ∀ x : Word, (fn x).length ≤ outC * (x.length + 2) ^ outK

/-- Forgetful projection from `ClockedPolyTimeMultiFn` to legacy `PolyTimeMultiFn`. -/
noncomputable def ClockedPolyTimeMultiFn.toLegacy (F : ClockedPolyTimeMultiFn) : PolyTimeMultiFn where
  fn := F.fn
  outC := F.outC
  outK := F.outK
  outLen_le := F.outLen_le
  timeC := (Classical.choice F.fn_bm).coeff
  timeK := (Classical.choice F.fn_bm).deg

/-- Clocked deterministic polynomial-time refuter (`ClockedDetRefuter`) backed by a physical
`BinaryMachine` deciding `(1^idx, x) ↦ [ref idx x]`. -/
structure ClockedDetRefuter where
  -- Refuter predicate `(idx, x) ↦ Bool`.
  ref : Nat → Word → Bool
  -- Physical `BinaryMachine` transducer witness for `(1^idx, x) ↦ [ref idx x]`.
  ref_bm : BMPolyTimeFn (fun z => [ref (fstWord z).length (sndWord z)])

/-- Clocked almost-all-inputs (`a.e.`) deterministic refutation (`ClockedEveryBPTIMERefutedAE`):
requires both the target function `F : ClockedPolyTimeMultiFn` and refuter `R : ClockedDetRefuter`
to be realized by physical polynomial-time `BinaryMachine` transducers. -/
def ClockedEveryBPTIMERefutedAE (c : Nat) (M : ClockedBPTIMEFamily c) : Prop :=
  ∃ (F : ClockedPolyTimeMultiFn) (R : ClockedDetRefuter),
    ∀ idx : Nat, ∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length →
      DetRefutesAt M.toLegacy F.fn R.ref idx x

/-- Every `ClockedEveryBPTIMERefutedAE c M` immediately forgets to `EveryBPTIMERefutedAE c M.toLegacy`. -/
theorem clockedEveryBPTIMERefutedAE_toLegacy {c : Nat} {M : ClockedBPTIMEFamily c}
    (h : ClockedEveryBPTIMERefutedAE c M) : EveryBPTIMERefutedAE c M.toLegacy := by
  rcases h with ⟨F, R, hRef⟩
  exact ⟨F.toLegacy, R.ref, hRef⟩

/-- Clocked `CT '21` uniform non-black-box bootstrap interface (`ClockedCT21UniformBootstrapSystem`)
whose per-verifier targeted generators are genuine `ClockedTargetedPRG`s. -/
structure ClockedCT21UniformBootstrapSystem (evalM : Nat → Word → Option Bool) (f : Word → Bool) where
  -- Physical clocked targeted PRG produced for any `ClockedPromiseBPPVerifier`.
  genFor : {P : PromiseProblem} → (V : ClockedPromiseBPPVerifier P) → ClockedTargetedPRG V.randLen
  -- Uniform reconstructor index.
  reconstructIdx : {P : PromiseProblem} → (V : ClockedPromiseBPPVerifier P) → Nat
  -- Reconstruction soundness: failure to fool `V.ver` on `x` reconstructs `f x`.
  reconstruct_of_fail :
    ∀ {P : PromiseProblem} (V : ClockedPromiseBPPVerifier P) (x : Word),
      ¬ TPRGFoolsInstance (genFor V).toLegacy V.ver x →
      evalM (reconstructIdx V) x = some (f x)

/-- Clocked `MATIME` protocol (`ClockedMAProtocolBM`) with physical `BinaryMachine` witnesses on
witness length, coin length, and the 3-argument verifier predicate. -/
structure ClockedMAProtocolBM (P : PromiseProblem) where
  -- Merlin witness bit-length `w(n)`.
  witLen : Nat → Nat
  -- Physical `BinaryMachine` computing `1^(witLen |x|)`.
  witLen_bm : BMPolyTimeFn (fun x => List.replicate (witLen x.length) true)
  -- Arthur random-coin bit-length `r(n)`.
  coinLen : Nat → Nat
  -- Physical `BinaryMachine` computing `1^(coinLen |x|)`.
  coinLen_bm : BMPolyTimeFn (fun x => List.replicate (coinLen x.length) true)
  -- Verifier deterministic step bound `T(n)`.
  timeBound : Nat → Nat
  -- Verifier predicate `V(x, w, r)`.
  ver : Word → Word → Word → Bool
  -- Physical `BinaryMachine` computing `ver` on `(x, (w, r))`.
  ver_bm : BMPolyTimeFn (fun z => [ver (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))])
  -- Completeness `≥ 2/3` on YES instances.
  complete : ∀ x : Word, P.yes x →
    ∃ w : Word, w.length = witLen x.length ∧
      2 * 2 ^ coinLen x.length ≤
        3 * ((wordsOfLen (coinLen x.length)).filter (fun r => ver x w r)).length
  -- Soundness `≤ 1/3` on NO instances.
  sound : ∀ x : Word, P.no x →
    ∀ w : Word, w.length = witLen x.length →
      3 * ((wordsOfLen (coinLen x.length)).filter (fun r => ver x w r)).length ≤
        2 ^ coinLen x.length

/-- Forgetful projection from `ClockedMAProtocolBM` to legacy `ClockedMAProtocol`. -/
def ClockedMAProtocolBM.toLegacy {P : PromiseProblem} (M : ClockedMAProtocolBM P) :
    ClockedMAProtocol P where
  witLen := M.witLen
  coinLen := M.coinLen
  timeBound := M.timeBound
  ver := M.ver
  complete := M.complete
  sound := M.sound

/-- Clocked `AMTIME` protocol (`ClockedAMProtocolBM`) with physical `BinaryMachine` witnesses on
coin length, witness length, and the 3-argument verifier predicate. -/
structure ClockedAMProtocolBM (P : PromiseProblem) where
  -- Arthur random-coin bit-length `r(n)`.
  coinLen : Nat → Nat
  -- Physical `BinaryMachine` computing `1^(coinLen |x|)`.
  coinLen_bm : BMPolyTimeFn (fun x => List.replicate (coinLen x.length) true)
  -- Merlin response bit-length `w(n)`.
  witLen : Nat → Nat
  -- Physical `BinaryMachine` computing `1^(witLen |x|)`.
  witLen_bm : BMPolyTimeFn (fun x => List.replicate (witLen x.length) true)
  -- Verifier deterministic step bound `T(n)`.
  timeBound : Nat → Nat
  -- Verifier predicate `V(x, r, w)`.
  ver : Word → Word → Word → Bool
  -- Physical `BinaryMachine` computing `ver` on `(x, (r, w))`.
  ver_bm : BMPolyTimeFn (fun z => [ver (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))])
  -- Completeness `≥ 2/3` on YES instances.
  complete : ∀ x : Word, P.yes x →
    2 * 2 ^ coinLen x.length ≤
      3 * ((wordsOfLen (coinLen x.length)).filter (fun r =>
        (wordsOfLen (witLen x.length)).any (fun w => ver x r w))).length
  -- Soundness `≤ 1/3` on NO instances.
  sound : ∀ x : Word, P.no x →
    3 * ((wordsOfLen (coinLen x.length)).filter (fun r =>
      (wordsOfLen (witLen x.length)).any (fun w => ver x r w))).length ≤
      2 ^ coinLen x.length

/-- Forgetful projection from `ClockedAMProtocolBM` to legacy `ClockedAMProtocol`. -/
def ClockedAMProtocolBM.toLegacy {P : PromiseProblem} (M : ClockedAMProtocolBM P) :
    ClockedAMProtocol P where
  coinLen := M.coinLen
  witLen := M.witLen
  timeBound := M.timeBound
  ver := M.ver
  complete := M.complete
  sound := M.sound

/-- Clocked `CT '23` superfast non-black-box bootstrapper (`ClockedCT23SuperfastBootstrap`) whose
`genFor` produces genuine `ClockedTargetedPRG`s backed by physical `BMPolyTimeFn` transducers. -/
structure ClockedCT23SuperfastBootstrap (evalRecon : Nat → Word → Option Bool) (f : Word → Bool)
    (epsNum epsDen : Nat) where
  -- Positive denominator of `ε = epsNum / epsDen`.
  epsDen_pos : 1 ≤ epsDen
  -- Constant number of GKR/RM bootstrapping layers `L ≥ 1`.
  layers : Nat
  -- Positivity of layer count.
  layers_pos : 1 ≤ layers
  -- Per-instance clocked targeted PRG for any `(ver, coinLen)`.
  genFor : (Word → Word → Bool) → (coinLen : Nat → Nat) → ClockedTargetedPRG coinLen
  -- Superfast `T^{1 + ε}` simulation runtime bound.
  simTime : (Nat → Nat) → Nat → Nat
  -- Constant overhead factor `C ≥ 1`.
  overheadC : Nat
  -- Exact superfast power law `(simTime T n)^epsDen ≤ overheadC^epsDen * (T n)^(epsDen + epsNum)`.
  superfast_bound : ∀ (T : Nat → Nat) (n : Nat),
    1 ≤ T n → (simTime T n) ^ epsDen ≤ overheadC ^ epsDen * (T n) ^ (epsDen + epsNum)
  -- Reconstructor index for `(ver, coinLen)`.
  reconIdx : (Word → Word → Bool) → (Nat → Nat) → Nat
  -- Non-black-box reconstruction soundness: fooling failure on `x` yields `f x`.
  reconstruct_of_fail : ∀ (ver : Word → Word → Bool) (coinLen : Nat → Nat) (x : Word),
    ¬ TPRGFoolsInstance (genFor ver coinLen).toLegacy ver x →
    evalRecon (reconIdx ver coinLen) x = some (f x)

/-- Forgetful projection from `ClockedCT23SuperfastBootstrap` to legacy `CT23SuperfastBootstrap`. -/
def ClockedCT23SuperfastBootstrap.toLegacy {evalRecon : Nat → Word → Option Bool} {f : Word → Bool}
    {epsNum epsDen : Nat} (boot : ClockedCT23SuperfastBootstrap evalRecon f epsNum epsDen) :
    CT23SuperfastBootstrap evalRecon f epsNum epsDen where
  epsDen_pos := boot.epsDen_pos
  layers := boot.layers
  layers_pos := boot.layers_pos
  genFor := fun ver coinLen => (boot.genFor ver coinLen).toLegacy
  simTime := boot.simTime
  overheadC := boot.overheadC
  superfast_bound := boot.superfast_bound
  reconIdx := boot.reconIdx
  reconstruct_of_fail := boot.reconstruct_of_fail

/-- Clocked derandomized `NP` verifier (`ClockedNPDerandVer P witLen`) produced by superfast
`MA` derandomization, backed by a physical `BMPolyTimeBoolFn2` witness `verNP_bm`. -/
structure ClockedNPDerandVer (P : PromiseProblem) (witLen : Nat → Nat) where
  -- Deterministic `NP` verification predicate `V(x, w)`.
  verNP : Word → Word → Bool
  -- Physical `BinaryMachine` polynomial-time witness for `(x, w) ↦ [verNP x w]`.
  verNP_bm : BMPolyTimeBoolFn2 verNP
  -- Finite length threshold `n₀`.
  n₀ : Nat
  -- Completeness on YES instances of length `≥ n₀`.
  complete : ∀ x : Word, n₀ ≤ x.length → P.yes x →
    ∃ w : Word, w.length = witLen x.length ∧ verNP x w = true
  -- Soundness on NO instances of length `≥ n₀`.
  sound : ∀ x : Word, n₀ ≤ x.length → P.no x →
    ∀ w : Word, w.length = witLen x.length → verNP x w = false

/-- Clocked derandomized `AM → NP` verifier (`ClockedAMDerandVer P witLen numWitnesses`) backed
by a physical `BMPolyTimeFn` witness decoding `(x, encodeWordList ws)`. -/
structure ClockedAMDerandVer (P : PromiseProblem) (witLen : Nat → Nat) (numWitnesses : Word → Nat) where
  -- Deterministic `NP` verification predicate `V(x, ws)` taking Merlin's response list `ws`.
  amVer : Word → List Word → Bool
  -- Physical `BinaryMachine` polynomial-time witness on `(x, encodeWordList ws)`.
  amVer_bm : BMPolyTimeFn (fun z => [amVer (fstWord z) (decodeWordList (sndWord z))])
  -- Finite length threshold `n₀`.
  n₀ : Nat
  -- Completeness on YES instances of length `≥ n₀`.
  complete : ∀ x : Word, n₀ ≤ x.length → P.yes x →
    ∃ ws : List Word, ws.length = numWitnesses x ∧
      (∀ w ∈ ws, w.length = witLen x.length) ∧ amVer x ws = true
  -- Soundness on NO instances of length `≥ n₀`.
  sound : ∀ x : Word, n₀ ≤ x.length → P.no x → ∀ ws : List Word, amVer x ws = false

end ClockedCarriers

/-! ## Section 3: Prefix-Locality (`T ≤ 1`), Cantor Anti-Collapse, & Inhabitedness -/

section AntiCollapse

private theorem readTapePrefix_map_some_eq : ∀ w : Word, readTapePrefix (w.map some) = w
  | [] => rfl
  | b :: bs => congrArg (b :: ·) (readTapePrefix_map_some_eq bs)

private theorem readTapePrefix_none_head (r : List PNP.BinaryMachine.Symbol) :
    readTapePrefix (none :: r) = [] := rfl

private theorem evalTransducer_guard4_t0 (p : PNP.BinaryMachine.Program) (payload : Word) :
    (evalTransducer p (guard4Packet payload) 0).bind decodePrefixUnary =
      match PNP.BinaryMachine.lookup p 0 (some false) with
      | some (_, 0) => some 0
      | _ => none := by
  unfold evalTransducer haltWordOutput isHaltConfig guard4Packet
  have hinit : (PNP.BinaryMachine.boundedRun p 0
      (PNP.BinaryMachine.initial ([false, false, false, false] ++ payload))).1 =
      (0, ([], some false, ([false, false, false] ++ payload).map some)) := rfl
  rw [hinit]
  cases hl : PNP.BinaryMachine.lookup p 0 (some false) with
  | none => simp
  | some ins =>
      rcases ins with ⟨q', op⟩
      cases op with
      | zero =>
          simp only [tapeWord, readTapePrefix]
          rfl
      | succ op' =>
          simp

private theorem evalTransducer_guard4_t1 (p : PNP.BinaryMachine.Program) (payload : Word) :
    (evalTransducer p (guard4Packet payload) 1).bind decodePrefixUnary =
      match PNP.BinaryMachine.lookup p 0 (some false) with
      | none => none
      | some (q', op) =>
          if op = 0 then some 0
          else if q' < p.length then
            if op = 1 then none
            else if op = 2 then
              match PNP.BinaryMachine.lookup p q' (some false) with
              | some (_, 0) => some 0
              | _ => none
            else if op = 3 then none
            else if op = 4 then
              match PNP.BinaryMachine.lookup p q' (some false) with
              | some (_, 0) => some 0
              | _ => none
            else if op = 5 then
              match PNP.BinaryMachine.lookup p q' (some true) with
              | some (_, 0) => some 1
              | _ => none
            else none
          else none := by
  unfold evalTransducer haltWordOutput isHaltConfig guard4Packet
  rw [PNP.BinaryMachine.boundedRun_succ]
  have h0 : PNP.BinaryMachine.boundedRun p 0 (PNP.BinaryMachine.initial ([false, false, false, false] ++ payload)) =
      ((0, ([], some false, ([false, false, false] ++ payload).map some)), 0) := rfl
  rw [h0]
  unfold PNP.BinaryMachine.tick PNP.BinaryMachine.step
  cases hl : PNP.BinaryMachine.lookup p 0 (some false) with
  | none => simp [hl]
  | some ins =>
      rcases ins with ⟨q', op⟩
      dsimp only [Option.bind]
      by_cases hlt : q' < p.length
      · simp only [hlt, ↓reduceIte]
        unfold PNP.BinaryMachine.action
        rcases op with _ | _ | _ | _ | _ | _ | op'
        · simp [hl, tapeWord, readTapePrefix]; rfl
        · simp only [↓reduceIte, PNP.BinaryMachine.left]
          cases hl1 : PNP.BinaryMachine.lookup p q' none with
          | none => simp [hl1]
          | some ins1 =>
              rcases ins1 with ⟨_, op1⟩
              cases op1 with
              | zero => simp [hl1, tapeWord, readTapePrefix]; rfl
              | succ _ => simp [hl1]
        · simp only [↓reduceIte, PNP.BinaryMachine.right]
          cases hl1 : PNP.BinaryMachine.lookup p q' (some false) with
          | none => simp [hl1]
          | some ins1 =>
              rcases ins1 with ⟨_, op1⟩
              cases op1 with
              | zero => simp [hl1, tapeWord, readTapePrefix]; rfl
              | succ _ => simp [hl1]
        · simp only [↓reduceIte, PNP.BinaryMachine.write]
          cases hl1 : PNP.BinaryMachine.lookup p q' none with
          | none => simp [hl1]
          | some ins1 =>
              rcases ins1 with ⟨_, op1⟩
              cases op1 with
              | zero => simp [hl1, tapeWord, readTapePrefix]; rfl
              | succ _ => simp [hl1]
        · simp only [↓reduceIte, PNP.BinaryMachine.write]
          cases hl1 : PNP.BinaryMachine.lookup p q' (some false) with
          | none => simp [hl1]
          | some ins1 =>
              rcases ins1 with ⟨_, op1⟩
              cases op1 with
              | zero => simp [hl1, tapeWord, readTapePrefix]; rfl
              | succ _ => simp [hl1]
        · simp only [↓reduceIte, PNP.BinaryMachine.write]
          cases hl1 : PNP.BinaryMachine.lookup p q' (some true) with
          | none => simp [hl1]
          | some ins1 =>
              rcases ins1 with ⟨_, op1⟩
              cases op1 with
              | zero => simp [hl1, tapeWord, readTapePrefix]; rfl
              | succ _ => simp [hl1]
        · simp [hl]
      · simp only [hlt, ↓reduceIte]
        cases op with
        | zero => simp [hl, tapeWord, readTapePrefix]; rfl
        | succ op' => simp [hl]

/-- **Exact `T ≤ 1` `false^4`-Guarded Prefix-Locality for `decodePrefixUnary`:**
On `guard4Packet payload` (`false :: false :: false :: false :: payload`), in `t ≤ 1` steps ANY
`BinaryMachine.Program` under `action 1..5` can produce only `some 0`, `some 1`, or `none`,
completely independent of `payload`. -/
theorem guard4_decodePrefixUnary_t_le_1_indep (p : PNP.BinaryMachine.Program) {t : Nat} (ht : t ≤ 1)
    (payload₁ payload₂ : Word) :
    (evalTransducer p (guard4Packet payload₁) t).bind decodePrefixUnary =
      (evalTransducer p (guard4Packet payload₂) t).bind decodePrefixUnary ∧
    (∀ v : Nat, (evalTransducer p (guard4Packet payload₁) t).bind decodePrefixUnary = some v → v ≤ 1) := by
  have hle : t = 0 ∨ t = 1 := by omega
  rcases hle with rfl | rfl
  · rw [evalTransducer_guard4_t0, evalTransducer_guard4_t0]
    refine ⟨rfl, fun v hv => ?_⟩
    cases hl : PNP.BinaryMachine.lookup p 0 (some false) with
    | none => simp [hl] at hv
    | some ins => rcases ins with ⟨_, op⟩; cases op with | zero => simp [hl] at hv; omega | succ _ => simp [hl] at hv
  · rw [evalTransducer_guard4_t1, evalTransducer_guard4_t1]
    refine ⟨rfl, fun v hv => ?_⟩
    cases hl : PNP.BinaryMachine.lookup p 0 (some false) with
    | none => simp [hl] at hv
    | some ins =>
        rcases ins with ⟨q', op⟩
        simp only [hl] at hv
        by_cases hlt : q' < p.length
        · rcases op with _ | _ | _ | _ | _ | _ | op'
          · simp at hv; subst hv; decide
          · simp [hlt] at hv
          · simp only [hlt, ↓reduceIte] at hv
            cases hl1 : PNP.BinaryMachine.lookup p q' (some false) with
            | none => simp [hl1] at hv
            | some ins1 =>
                rcases ins1 with ⟨_, op1⟩
                cases op1 with | zero => simp [hl1] at hv; omega | succ _ => simp [hl1] at hv
          · simp [hlt] at hv
          · simp only [hlt, ↓reduceIte] at hv
            cases hl1 : PNP.BinaryMachine.lookup p q' (some false) with
            | none => simp [hl1] at hv
            | some ins1 =>
                rcases ins1 with ⟨_, op1⟩
                cases op1 with | zero => simp [hl1] at hv; omega | succ _ => simp [hl1] at hv
          · simp only [hlt, ↓reduceIte] at hv
            cases hl1 : PNP.BinaryMachine.lookup p q' (some true) with
            | none => simp [hl1] at hv
            | some ins1 =>
                rcases ins1 with ⟨_, op1⟩
                cases op1 with | zero => simp [hl1] at hv; omega | succ _ => simp [hl1] at hv
          · simp [hlt] at hv
        · cases op with
          | zero => simp at hv; subst hv; decide
          | succ _ => simp [hlt] at hv

/-- **`IsEmpty` for Sub-2-Step `ClockedPolyCAPPEstimator` and `ClockedFinePolyCAPPEstimator`:**
No `BinaryMachine.Program` clocked at `T ≤ 1` (`coeff * (q.length + 1) ^ deg ≤ 1`, in particular
`coeff ≤ 1 ∧ deg = 0`) can implement a `ClockedPolyCAPPEstimator` or a
`ClockedFinePolyCAPPEstimator epsInv` (`2 ≤ epsInv`). -/
theorem clocked_polyCAPP_t_le_1_isEmpty :
    IsEmpty { E : ClockedPolyCAPPEstimator //
      ∀ vp vc vd x m, E.coeff * ((encodeCAPPQuery vp vc vd x m).length + 1) ^ E.deg ≤ 1 } ∧
    IsEmpty { E : ClockedPolyCAPPEstimator // E.coeff ≤ 1 ∧ E.deg = 0 } ∧
    (∀ epsInv : Nat, 2 ≤ epsInv →
      IsEmpty { E : ClockedFinePolyCAPPEstimator epsInv // E.coeff ≤ 1 ∧ E.deg = 0 }) := by
  have hFalseProg : ∃ wF : BMTransducerWitness (fun _ : Word => [false]), True := by
    obtain ⟨w⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [false])
    exact ⟨w, trivial⟩
  have hTrueProg : ∃ wT : BMTransducerWitness (fun _ : Word => [true]), True := by
    obtain ⟨w⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [true])
    exact ⟨w, trivial⟩
  obtain ⟨wF, _⟩ := hFalseProg; obtain ⟨wT, _⟩ := hTrueProg
  have hFine_empty : ∀ (epsInv : Nat) (heps : 2 ≤ epsInv) (E : ClockedFinePolyCAPPEstimator epsInv),
      (∀ vp vc vd x m, E.coeff * ((encodeCAPPQuery vp vc vd x m).length + 1) ^ E.deg ≤ 1) → False := by
    intro epsInv heps E hT1
    obtain ⟨vF, hvF, haccF⟩ := E.accurate wF.prog wF.coeff wF.deg (fun _ _ => false)
      (fun x r => by simpa using wF.spec (pairWord x r)) 0 []
    obtain ⟨vT, hvT, haccT⟩ := E.accurate wT.prog wT.coeff wT.deg (fun _ _ => true)
      (fun x r => by simpa using wT.spec (pairWord x r)) 0 []
    have hqF : E.coeff * ((encodeCAPPQuery wF.prog wF.coeff wF.deg [] 0).length + 1) ^ E.deg ≤ 1 :=
      hT1 wF.prog wF.coeff wF.deg [] 0
    have hqT : E.coeff * ((encodeCAPPQuery wT.prog wT.coeff wT.deg [] 0).length + 1) ^ E.deg ≤ 1 :=
      hT1 wT.prog wT.coeff wT.deg [] 0
    have hlenF : 5 ≤ (encodeCAPPQuery wF.prog wF.coeff wF.deg [] 0).length + 1 := by
      simp [encodeCAPPQuery, guard4Packet]
    have hlenT : 5 ≤ (encodeCAPPQuery wT.prog wT.coeff wT.deg [] 0).length + 1 := by
      simp [encodeCAPPQuery, guard4Packet]
    have hfuel_eq : E.coeff * ((encodeCAPPQuery wF.prog wF.coeff wF.deg [] 0).length + 1) ^ E.deg =
        E.coeff * ((encodeCAPPQuery wT.prog wT.coeff wT.deg [] 0).length + 1) ^ E.deg := by
      cases hc : E.coeff with
      | zero => simp
      | succ c' =>
          cases hd : E.deg with
          | zero => simp
          | succ d' =>
              have h5 : 5 ≤ ((encodeCAPPQuery wF.prog wF.coeff wF.deg [] 0).length + 1) ^ (d' + 1) :=
                le_trans hlenF (Nat.le_self_pow (Nat.succ_ne_zero d') _)
              rw [hc, hd] at hqF; nlinarith
    have hindep := (guard4_decodePrefixUnary_t_le_1_indep E.prog hqF
      (pairWord (pairWord (encBMProg wF.prog) (List.replicate wF.coeff true))
        (pairWord (List.replicate wF.deg true) (pairWord [] [])))
      (pairWord (pairWord (encBMProg wT.prog) (List.replicate wT.coeff true))
        (pairWord (List.replicate wT.deg true) (pairWord [] [])))).1
    change (evalTransducer E.prog (encodeCAPPQuery wF.prog wF.coeff wF.deg [] 0)
        (E.coeff * ((encodeCAPPQuery wF.prog wF.coeff wF.deg [] 0).length + 1) ^ E.deg)).bind
        decodePrefixUnary =
      (evalTransducer E.prog (encodeCAPPQuery wT.prog wT.coeff wT.deg [] 0)
        (E.coeff * ((encodeCAPPQuery wF.prog wF.coeff wF.deg [] 0).length + 1) ^ E.deg)).bind
        decodePrefixUnary at hindep
    conv at hindep => rhs; rw [hfuel_eq]
    rw [hvF, hvT] at hindep
    have hv_eq : vF = vT := Option.some.inj hindep
    dsimp only at haccF haccT
    have hfltF : (wordsOfLen 0).filter (fun _ : Word => false) = [] := by decide
    have hfltT : (wordsOfLen 0).filter (fun _ : Word => true) = [[]] := by decide
    rw [hfltF] at haccF; rw [hfltT] at haccT
    simp only [List.length_nil, List.length_cons, Nat.pow_zero, Nat.mul_one, Nat.zero_add,
      Nat.one_mul, Nat.zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at haccF haccT
    have hsc := E.scale_pos
    by_cases hT : E.scale ≤ vT
    · simp only [hT, ↓reduceIte] at haccT
      have : E.scale ≤ epsInv * vF := by rw [hv_eq]; nlinarith
      omega
    · simp only [hT, ↓reduceIte] at haccT
      have hadd : epsInv * vF + epsInv * (E.scale - vT) = epsInv * E.scale := by
        rw [← Nat.mul_add, hv_eq, Nat.add_sub_of_le (Nat.le_of_not_ge hT)]
      have h2s : 2 * E.scale ≤ epsInv * E.scale := Nat.mul_le_mul_right _ heps
      omega
  refine ⟨⟨fun ⟨E, hT1⟩ => ?_⟩, ⟨fun ⟨E, hc, hd⟩ => ?_⟩, fun epsInv heps => ⟨fun ⟨E, hc, hd⟩ => ?_⟩⟩
  · exact hFine_empty 12 (by decide) ⟨by decide, E.prog, E.coeff, E.deg, E.scale, E.scale_pos, E.accurate⟩ hT1
  · exact hFine_empty 12 (by decide) ⟨by decide, E.prog, E.coeff, E.deg, E.scale, E.scale_pos, E.accurate⟩
      (fun _ _ _ _ _ => by dsimp only; rw [hd, Nat.pow_zero, Nat.mul_one]; exact hc)
  · exact hFine_empty epsInv heps E (fun _ _ _ _ _ => by rw [hd, Nat.pow_zero, Nat.mul_one]; exact hc)

/-- **Zero-Transition Blindness for `BMPolyTimeBoolFn2` and `ClockedDetRefuter`:**
At `coeff = 0`, no `BinaryMachine.Program` can evaluate `BMPolyTimeBoolFn2` on any non-empty input
pair or implement a `ClockedDetRefuter`. -/
theorem clocked_zero_step_refuter_isEmpty :
    IsEmpty { R : ClockedDetRefuter // ∃ w : BMTransducerWitness (fun z => [R.ref (fstWord z).length (sndWord z)]),
      w.coeff = 0 } := by
  refine ⟨fun ⟨R, w, h0⟩ => ?_⟩
  have hsp := w.spec (pairWord [true] [true])
  rw [h0, Nat.zero_mul] at hsp
  unfold evalTransducer haltWordOutput at hsp
  cases hh : isHaltConfig w.prog
      (PNP.BinaryMachine.boundedRun w.prog 0 (PNP.BinaryMachine.initial (pairWord [true] [true]))).1 with
  | true =>
      simp only [hh, ↓reduceIte, Option.some.injEq] at hsp
      have hlen := congrArg List.length hsp
      have hlen_gt : 2 ≤ (tapeWord (PNP.BinaryMachine.boundedRun w.prog 0
          (PNP.BinaryMachine.initial (pairWord [true] [true]))).1.2).length := by
        have : (PNP.BinaryMachine.boundedRun w.prog 0 (PNP.BinaryMachine.initial (pairWord [true] [true]))).1 =
            PNP.BinaryMachine.initial (pairWord [true] [true]) := rfl
        rw [this]
        have htw : tapeWord (PNP.BinaryMachine.initial (pairWord [true] [true])).2 = pairWord [true] [true] := by decide
        rw [htw]; decide
      simp at hlen; omega
  | false =>
      simp only [hh, Bool.false_eq_true, ↓reduceIte] at hsp
      cases hsp

private def promiseOfBool (L : Word → Bool) : PromiseProblem where
  yes x := L x = true
  no x := L x = false
  disjoint x := by rintro ⟨h1, h2⟩; rw [h1] at h2; cases h2

private def enumBPPCode (e : Nat) (x : Word) : Bool :=
  let a := Nat.unpair e
  let r := Nat.unpair a.1; let r2 := Nat.unpair r.2
  let v := Nat.unpair a.2; let v2 := Nat.unpair v.2
  match (Encodable.decode r.1 : Option PNP.BinaryMachine.Program),
      (Encodable.decode v.1 : Option PNP.BinaryMachine.Program) with
  | some pR, some pV =>
      let m := ((evalTransducer pR (List.replicate x.length false) (r2.1 * (x.length + 1) ^ r2.2)).getD []).length
      let hits := ((wordsOfLen m).filter fun coins =>
        (evalTransducer pV (pairWord x coins) (v2.1 * ((pairWord x coins).length + 1) ^ v2.2)).getD [] == [true]).length
      decide (2 * 2 ^ m ≤ 3 * hits)
  | _, _ => false

private def enumRPCode (e : Nat) (x : Word) : Bool :=
  let a := Nat.unpair e
  let r := Nat.unpair a.1; let r2 := Nat.unpair r.2
  let v := Nat.unpair a.2; let v2 := Nat.unpair v.2
  match (Encodable.decode r.1 : Option PNP.BinaryMachine.Program),
      (Encodable.decode v.1 : Option PNP.BinaryMachine.Program) with
  | some pR, some pV =>
      let m := ((evalTransducer pR (List.replicate x.length false) (r2.1 * (x.length + 1) ^ r2.2)).getD []).length
      let hits := ((wordsOfLen m).filter fun coins =>
        (evalTransducer pV (pairWord x coins) (v2.1 * ((pairWord x coins).length + 1) ^ v2.2)).getD [] == [true]).length
      decide (2 ^ m ≤ 2 * hits)
  | _, _ => false

private def enumDecCode (e : Nat) (x : Word) : Bool :=
  let a := Nat.unpair e
  let b := Nat.unpair a.2
  match (Encodable.decode a.1 : Option PNP.BinaryMachine.Program) with
  | some p => deciderToBool p b.1 b.2 x
  | none => false

private def enumNPVerCode (e : Nat) (x : Word) : Bool :=
  let a := Nat.unpair e
  let b := Nat.unpair a.2
  match (Encodable.decode a.1 : Option PNP.BinaryMachine.Program) with
  | some p => (evalTransducer p (pairWord x []) (b.1 * ((pairWord x []).length + 1) ^ b.2)).getD [] == [true]
  | none => false

private def enumAMVerCode (e : Nat) (x : Word) : Bool :=
  let a := Nat.unpair e
  let b := Nat.unpair a.2
  match (Encodable.decode a.1 : Option PNP.BinaryMachine.Program) with
  | some p =>
      (evalTransducer p (pairWord x (encodeWordList [[]]))
        (b.1 * ((pairWord x (encodeWordList [[]])).length + 1) ^ b.2)).getD [] == [true]
  | none => false

private def diagAllClockedPromiseLang (x : Word) : Bool :=
  let r := x.length % 5
  let idx := x.length / 5
  if r = 0 then !enumBPPCode idx x
  else if r = 1 then !enumRPCode idx x
  else if r = 2 then !enumDecCode idx x
  else if r = 3 then !enumNPVerCode idx x
  else !enumAMVerCode idx x

private def enumMultiFnCode (e : Nat) (x : Word) : Word :=
  let a := Nat.unpair e
  let b := Nat.unpair a.2
  match (Encodable.decode a.1 : Option PNP.BinaryMachine.Program) with
  | some p => (evalTransducer p x (b.1 * (x.length + 1) ^ b.2)).getD []
  | none => []

private def diagMultiFnOut (x : Word) : Word :=
  [!((enumMultiFnCode x.length x).headD false)]

/-- **Countable-vs-Countable Cantor Anti-Collapse Across All Clocked `CT '21` / `CTW '23` /
`CT '23` Carriers (`clocked_ct_cantor_anti_collapse`):**
1. Exhibits a single total Boolean promise problem `P = promiseOfBool diagAllClockedPromiseLang`
   simultaneously outside ALL five countable `BinaryMachine`-clocked classes
   (`ClockedPromiseBPPVerifier`, `ClockedPromiseRPVerifier`, `UniformPromiseDecider`,
   `ClockedNPDerandVer P (fun _ => 0)`, `ClockedAMDerandVer P (fun _ => 0) (fun _ => 1)`), proving
   both sides of `ClockedPrBPPEqPrP` are countable.
2. Exhibits an explicit `Word → Word` function `diagMultiFnOut` (`(diagMultiFnOut x).length ≤ 1`)
   not computable by ANY `ClockedPolyTimeMultiFn`.
3. Exhibits concrete inhabitedness witnesses for all core clocked carriers (`allTrue` / `allFalse`
   and `hasClockedPolyCAPP_implies_clockedPrBPPEqPrP` consistency). -/
theorem clocked_ct_cantor_anti_collapse :
    (∃ P : PromiseProblem, (∀ x : Word, P.yes x ∨ P.no x) ∧
      ¬ Nonempty (ClockedPromiseBPPVerifier P) ∧
      ¬ Nonempty (ClockedPromiseRPVerifier P) ∧
      ¬ Nonempty (UniformPromiseDecider P) ∧
      ¬ Nonempty (ClockedNPDerandVer P (fun _ => 0)) ∧
      ¬ Nonempty (ClockedAMDerandVer P (fun _ => 0) (fun _ => 1))) ∧
    (∃ g : Word → Word, (∀ x, (g x).length = 1) ∧
      ∀ F : ClockedPolyTimeMultiFn, F.fn ≠ g) ∧
    (Nonempty (ClockedPromiseBPPVerifier (promiseOfBool (fun _ => true))) ∧
      Nonempty (ClockedPromiseRPVerifier (promiseOfBool (fun _ => true))) ∧
      Nonempty (UniformPromiseDecider (promiseOfBool (fun _ => true))) ∧
      Nonempty (ClockedTargetedPRG (fun _ => 0)) ∧
      Nonempty (ClockedTargetedHSG (fun _ => 0)) ∧
      Nonempty ClockedPolyTimeMultiFn ∧
      Nonempty ClockedDetRefuter ∧
      Nonempty (ClockedBPTIMEFamily 0)) := by
  let L := diagAllClockedPromiseLang
  let P := promiseOfBool L
  have htot : ∀ x : Word, P.yes x ∨ P.no x := fun x => by cases h : L x <;> [exact Or.inr h; exact Or.inl h]
  have hNotBPP : ¬ Nonempty (ClockedPromiseBPPVerifier P) := by
    rintro ⟨V⟩; obtain ⟨wR⟩ := V.randLen_bm; obtain ⟨wV⟩ := V.ver_bm
    let idx := Nat.pair (Nat.pair (Encodable.encode wR.prog) (Nat.pair wR.coeff wR.deg))
      (Nat.pair (Encodable.encode wV.prog) (Nat.pair wV.coeff wV.deg))
    let x := List.replicate (5 * idx) false
    have hlen : x.length = 5 * idx := List.length_replicate
    have hr0 : x.length % 5 = 0 := by rw [hlen]; omega
    have hdiv : x.length / 5 = idx := by rw [hlen]; omega
    have hL_eq : L x = !enumBPPCode idx x := by simp [L, diagAllClockedPromiseLang, hr0, hdiv]
    have hm_eq : ((evalTransducer wR.prog (List.replicate x.length false)
        (wR.coeff * (x.length + 1) ^ wR.deg)).getD []).length = V.randLen x.length := by
      have hsp := wR.spec (List.replicate x.length false); simp only [List.length_replicate] at hsp; rw [hsp]; simp
    have hv_eq : ∀ coins : Word,
        ((evalTransducer wV.prog (pairWord x coins)
          (wV.coeff * ((pairWord x coins).length + 1) ^ wV.deg)).getD [] == [true]) = V.ver x coins := by
      intro coins; have hsp := wV.spec (pairWord x coins); simp only [fstWord_pairWord, sndWord_pairWord] at hsp
      rw [hsp]; cases V.ver x coins <;> rfl
    have henum : enumBPPCode idx x =
        decide (2 * 2 ^ V.randLen x.length ≤ 3 * ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length) := by
      dsimp only [enumBPPCode, idx]; simp only [Nat.unpair_pair, Encodable.encodek, hm_eq]
      rw [List.filter_congr (l := wordsOfLen (V.randLen x.length)) fun coins _ => hv_eq coins]
    rw [henum] at hL_eq
    cases hLx : L x with
    | false =>
        have hno := V.no_sparse x hLx; have hpos : 1 ≤ 2 ^ V.randLen x.length := Nat.one_le_two_pow
        have hd : decide (2 * 2 ^ V.randLen x.length ≤
            3 * ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length) = false :=
          decide_eq_false (by omega)
        rw [hLx, hd] at hL_eq; cases hL_eq
    | true =>
        have hd : decide (2 * 2 ^ V.randLen x.length ≤
            3 * ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length) = true :=
          decide_eq_true (V.yes_dense x hLx)
        rw [hLx, hd] at hL_eq; cases hL_eq
  have hNotRP : ¬ Nonempty (ClockedPromiseRPVerifier P) := by
    rintro ⟨V⟩; obtain ⟨wR⟩ := V.randLen_bm; obtain ⟨wV⟩ := V.ver_bm
    let idx := Nat.pair (Nat.pair (Encodable.encode wR.prog) (Nat.pair wR.coeff wR.deg))
      (Nat.pair (Encodable.encode wV.prog) (Nat.pair wV.coeff wV.deg))
    let x := List.replicate (5 * idx + 1) false
    have hlen : x.length = 5 * idx + 1 := List.length_replicate
    have hr1 : x.length % 5 = 1 := by rw [hlen]; omega
    have hdiv : x.length / 5 = idx := by rw [hlen]; omega
    have hL_eq : L x = !enumRPCode idx x := by simp [L, diagAllClockedPromiseLang, hr1, hdiv]
    have hm_eq : ((evalTransducer wR.prog (List.replicate x.length false)
        (wR.coeff * (x.length + 1) ^ wR.deg)).getD []).length = V.randLen x.length := by
      have hsp := wR.spec (List.replicate x.length false); simp only [List.length_replicate] at hsp; rw [hsp]; simp
    have hv_eq : ∀ coins : Word,
        ((evalTransducer wV.prog (pairWord x coins)
          (wV.coeff * ((pairWord x coins).length + 1) ^ wV.deg)).getD [] == [true]) = V.ver x coins := by
      intro coins; have hsp := wV.spec (pairWord x coins); simp only [fstWord_pairWord, sndWord_pairWord] at hsp
      rw [hsp]; cases V.ver x coins <;> rfl
    have henum : enumRPCode idx x =
        decide (2 ^ V.randLen x.length ≤ 2 * ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length) := by
      dsimp only [enumRPCode, idx]; simp only [Nat.unpair_pair, Encodable.encodek, hm_eq]
      rw [List.filter_congr (l := wordsOfLen (V.randLen x.length)) fun coins _ => hv_eq coins]
    rw [henum] at hL_eq
    cases hLx : L x with
    | false =>
        have hflt : (wordsOfLen (V.randLen x.length)).filter (V.ver x) = [] :=
          List.filter_eq_nil_iff.mpr fun r hr => by simp [V.no_zero x hLx r ((mem_wordsOfLen_iff _ _).mp hr)]
        have hpos : 1 ≤ 2 ^ V.randLen x.length := Nat.one_le_two_pow
        have hd : decide (2 ^ V.randLen x.length ≤
            2 * ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length) = false := by
          rw [hflt, List.length_nil, Nat.mul_zero]; exact decide_eq_false (by omega)
        rw [hLx, hd] at hL_eq; cases hL_eq
    | true =>
        have hd : decide (2 ^ V.randLen x.length ≤
            2 * ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length) = true :=
          decide_eq_true (V.yes_dense x hLx)
        rw [hLx, hd] at hL_eq; cases hL_eq
  have hNotDec : ¬ Nonempty (UniformPromiseDecider P) := by
    rintro ⟨D⟩
    let idx := Nat.pair (Encodable.encode D.prog) (Nat.pair D.coeff D.deg)
    let x := List.replicate (5 * idx + 2) false
    have hlen : x.length = 5 * idx + 2 := List.length_replicate
    have hr2 : x.length % 5 = 2 := by rw [hlen]; omega
    have hdiv : x.length / 5 = idx := by rw [hlen]; omega
    have hL_eq : L x = !enumDecCode idx x := by simp [L, diagAllClockedPromiseLang, hr2, hdiv]
    have henum : enumDecCode idx x = deciderToBool D.prog D.coeff D.deg x := by
      dsimp only [enumDecCode, idx]; simp only [Nat.unpair_pair, Encodable.encodek]
    rw [henum] at hL_eq
    cases hLx : L x with
    | false =>
        have hc := (D.correct x).2 hLx
        have hdec : deciderToBool D.prog D.coeff D.deg x = false := by simp [deciderToBool, hc]
        rw [hLx, hdec] at hL_eq; cases hL_eq
    | true =>
        have hc := (D.correct x).1 hLx
        have hdec : deciderToBool D.prog D.coeff D.deg x = true := by simp [deciderToBool, hc]
        rw [hLx, hdec] at hL_eq; cases hL_eq
  have hNotNP : ¬ Nonempty (ClockedNPDerandVer P (fun _ => 0)) := by
    rintro ⟨N⟩; obtain ⟨wN⟩ := N.verNP_bm
    let coeff' := wN.coeff + N.n₀
    let idx' := Nat.pair (Encodable.encode wN.prog) (Nat.pair coeff' wN.deg)
    have hcoeff_ge : N.n₀ ≤ coeff' := Nat.le_add_left _ _
    have hp1 : coeff' ≤ Nat.pair coeff' wN.deg := Nat.left_le_pair coeff' wN.deg
    have hp2 : Nat.pair coeff' wN.deg ≤ idx' := Nat.right_le_pair _ _
    let x' := List.replicate (5 * idx' + 3) false
    have hlen' : x'.length = 5 * idx' + 3 := List.length_replicate
    have hge' : N.n₀ ≤ x'.length := by omega
    have hr3 : x'.length % 5 = 3 := by rw [hlen']; omega
    have hdiv : x'.length / 5 = idx' := by rw [hlen']; omega
    have hL_eq : L x' = !enumNPVerCode idx' x' := by simp [L, diagAllClockedPromiseLang, hr3, hdiv]
    have hspec' : evalTransducer wN.prog (pairWord x' []) (coeff' * ((pairWord x' []).length + 1) ^ wN.deg) =
        some [N.verNP x' []] := by
      have hfuel : wN.coeff * ((pairWord x' []).length + 1) ^ wN.deg ≤
          coeff' * ((pairWord x' []).length + 1) ^ wN.deg :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      have hsp := wN.spec (pairWord x' [])
      simp only [fstWord_pairWord, sndWord_pairWord] at hsp
      exact evalTransducer_mono_fuel hfuel hsp
    have henum : enumNPVerCode idx' x' = N.verNP x' [] := by
      dsimp only [enumNPVerCode, idx']
      simp only [Nat.unpair_pair, Encodable.encodek, hspec']
      cases N.verNP x' [] <;> rfl
    rw [henum] at hL_eq
    cases hLx : L x' with
    | false =>
        have hsnd := N.sound x' hge' hLx [] rfl
        rw [hLx, hsnd] at hL_eq; cases hL_eq
    | true =>
        obtain ⟨w, hw_len, hw_ok⟩ := N.complete x' hge' hLx
        have hw_nil : w = [] := List.length_eq_zero_iff.mp hw_len
        subst hw_nil; rw [hLx, hw_ok] at hL_eq; cases hL_eq
  have hNotAM : ¬ Nonempty (ClockedAMDerandVer P (fun _ => 0) (fun _ => 1)) := by
    rintro ⟨A⟩; obtain ⟨wA⟩ := A.amVer_bm
    let coeff' := wA.coeff + A.n₀
    let idx' := Nat.pair (Encodable.encode wA.prog) (Nat.pair coeff' wA.deg)
    have hcoeff_ge : A.n₀ ≤ coeff' := Nat.le_add_left _ _
    have hp1 : coeff' ≤ Nat.pair coeff' wA.deg := Nat.left_le_pair coeff' wA.deg
    have hp2 : Nat.pair coeff' wA.deg ≤ idx' := Nat.right_le_pair _ _
    let x' := List.replicate (5 * idx' + 4) false
    have hlen' : x'.length = 5 * idx' + 4 := List.length_replicate
    have hge' : A.n₀ ≤ x'.length := by omega
    have hr4 : x'.length % 5 = 4 := by rw [hlen']; omega
    have hdiv : x'.length / 5 = idx' := by rw [hlen']; omega
    have hL_eq : L x' = !enumAMVerCode idx' x' := by simp [L, diagAllClockedPromiseLang, hr4, hdiv]
    have hspec' : evalTransducer wA.prog (pairWord x' (encodeWordList [[]]))
        (coeff' * ((pairWord x' (encodeWordList [[]])).length + 1) ^ wA.deg) = some [A.amVer x' [[]]] := by
      have hfuel : wA.coeff * ((pairWord x' (encodeWordList [[]])).length + 1) ^ wA.deg ≤
          coeff' * ((pairWord x' (encodeWordList [[]])).length + 1) ^ wA.deg :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      have hsp := wA.spec (pairWord x' (encodeWordList [[]]))
      simp only [fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList] at hsp
      exact evalTransducer_mono_fuel hfuel hsp
    have henum : enumAMVerCode idx' x' = A.amVer x' [[]] := by
      dsimp only [enumAMVerCode, idx']
      simp only [Nat.unpair_pair, Encodable.encodek, hspec']
      cases A.amVer x' [[]] <;> rfl
    rw [henum] at hL_eq
    cases hLx : L x' with
    | false =>
        have hsnd := A.sound x' hge' hLx [[]]
        rw [hLx, hsnd] at hL_eq; cases hL_eq
    | true =>
        obtain ⟨ws, hws_len, hws_mem, hws_ok⟩ := A.complete x' hge' hLx
        rcases ws with _ | ⟨w0, ws'⟩
        · cases hws_len
        · have hnil : ws' = [] := List.length_eq_zero_iff.mp (by simpa using hws_len)
          subst hnil
          have hw0 : w0 = [] := List.length_eq_zero_iff.mp (hws_mem w0 List.mem_cons_self)
          subst hw0
          rw [hLx, hws_ok] at hL_eq; cases hL_eq
  have hMulti : ∃ g : Word → Word, (∀ x, (g x).length = 1) ∧ ∀ F : ClockedPolyTimeMultiFn, F.fn ≠ g := by
    refine ⟨diagMultiFnOut, fun _ => rfl, fun F hEq => ?_⟩
    obtain ⟨wF⟩ := F.fn_bm
    let idx := Nat.pair (Encodable.encode wF.prog) (Nat.pair wF.coeff wF.deg)
    let x := List.replicate idx false
    have hlen : x.length = idx := List.length_replicate
    have h1 := congrFun hEq x
    have hsp := wF.spec x
    have henum : enumMultiFnCode x.length x = F.fn x := by
      rw [hlen]; dsimp only [enumMultiFnCode, idx]
      simp only [Nat.unpair_pair, Encodable.encodek, hsp]; rfl
    have h2 : (F.fn x).headD false = !((enumMultiFnCode x.length x).headD false) := by
      simpa [diagMultiFnOut] using congrArg (fun w => w.headD false) h1
    rw [henum] at h2
    cases hb : (F.fn x).headD false <;> [rw [hb] at h2; rw [hb] at h2] <;> cases h2
  have hInhab :
      Nonempty (ClockedPromiseBPPVerifier (promiseOfBool (fun _ => true))) ∧
      Nonempty (ClockedPromiseRPVerifier (promiseOfBool (fun _ => true))) ∧
      Nonempty (UniformPromiseDecider (promiseOfBool (fun _ => true))) ∧
      Nonempty (ClockedTargetedPRG (fun _ => 0)) ∧
      Nonempty (ClockedTargetedHSG (fun _ => 0)) ∧
      Nonempty ClockedPolyTimeMultiFn ∧
      Nonempty ClockedDetRefuter ∧
      Nonempty (ClockedBPTIMEFamily 0) := by
    have hbmNil : BMPolyTimeFn (fun _ : Word => ([] : Word)) := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [])
    have hbmTrue : BMPolyTimeFn (fun _ : Word => [true]) := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [true])
    have hbmEncNil : BMPolyTimeFn (fun _ : Word => encodeWordList [[]]) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const (encodeWordList [[]]))
    have hbmFalse : BMPolyTimeFn (fun _ : Word => [false]) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [false])
    have h0 : wordsOfLen 0 = [[]] := by decide
    let writeBlankProg : PNP.BinaryMachine.Program :=
      [[(1, 3), (1, 3), (1, 3)], [(0, 0), (0, 0), (0, 0)]]
    have hBlankSpec : ∀ w : Word, evalTransducer writeBlankProg w 1 = some [] := fun w => by
      unfold evalTransducer haltWordOutput isHaltConfig
      rw [PNP.BinaryMachine.boundedRun_succ]
      have h0 : PNP.BinaryMachine.boundedRun writeBlankProg 0 (PNP.BinaryMachine.initial w) =
          (PNP.BinaryMachine.initial w, 0) := rfl
      rw [h0]
      cases w with
      | nil => rfl
      | cons b _ => cases b <;> rfl
    refine ⟨⟨{
      randLen := fun _ => 0, polyC := 0, polyK := 0, randLen_le := fun _ => Nat.zero_le _
      randLen_bm := hbmNil, ver := fun _ _ => true, ver_bm := hbmTrue
      yes_dense := fun _ _ => by simp [h0]
      no_sparse := fun _ hno => by cases hno
    }⟩, ⟨{
      randLen := fun _ => 0, polyC := 0, polyK := 0, randLen_le := fun _ => Nat.zero_le _
      randLen_bm := hbmNil, ver := fun _ _ => true, ver_bm := hbmTrue
      yes_dense := fun _ _ => by simp [h0]
      no_zero := fun _ hno => by cases hno
    }⟩, ⟨{
      prog := PNP.BinaryMachine.writeTrueProgram, coeff := 1, deg := 0
      correct := fun x => ⟨fun _ => by
        rw [Nat.pow_zero, Nat.mul_one]
        cases x with | nil => decide | cons b _ => cases b <;> rfl, fun hno => by cases hno⟩
    }⟩, ⟨{
      gen := fun _ => [[]], gen_bm := hbmEncNil
      mem_len := fun _ r hr => by simp only [List.mem_singleton] at hr; simp [hr]
      nonempty := fun _ => le_rfl, polySize := ⟨1, 0, fun _ => by simp⟩
    }⟩, ⟨{
      gen := fun _ => [[]], gen_bm := hbmEncNil
      mem_len := fun _ r hr => by simp only [List.mem_singleton] at hr; simp [hr]
      polySize := ⟨1, 0, fun _ => by simp⟩
    }⟩, ⟨{
      fn := fun _ => [], fn_bm := hbmNil, outC := 0, outK := 0, outLen_le := fun _ => Nat.zero_le _
    }⟩, ⟨{
      ref := fun _ _ => false, ref_bm := hbmFalse
    }⟩, ⟨{
      randLen := fun _ _ => 0, randLen_le := fun _ _ => Nat.zero_le _
      randLen_bm := hbmNil, eval := fun _ _ _ => [], eval_bm := hbmNil
      timeCoeff := fun _ => 1
      eval_nc := fun _ => ⟨writeBlankProg, fun x r _ => by
        rw [Nat.pow_zero, Nat.mul_one]; exact hBlankSpec (pairWord x r)⟩
    }⟩⟩
  exact ⟨⟨P, htot, hNotBPP, hNotRP, hNotDec, hNotNP, hNotAM⟩, hMulti, hInhab⟩

end AntiCollapse

/-! ## Section 4: Re-Anchored Clocked Uniform Derandomization & Refutation Theorems -/

section ReAnchoredTheorems

private theorem evaluate_of_evalTransducer_singleton {p : PNP.BinaryMachine.Program} {x : Word}
    {fuel : Nat} {b : Bool} (h : evalTransducer p x fuel = some [b]) :
    PNP.BinaryMachine.evaluate p x fuel = some b := by
  unfold evalTransducer haltWordOutput isHaltConfig at h
  unfold PNP.BinaryMachine.evaluate PNP.BinaryMachine.haltOutput
  set c := (PNP.BinaryMachine.boundedRun p fuel (PNP.BinaryMachine.initial x)).1
  cases hl : PNP.BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      simp only [hl] at h
      by_cases h0 : ins.2 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        have hhead : c.2.2.1 = some b := by
          unfold tapeWord at h
          cases hh : c.2.2.1 with
          | none => simp [hh, readTapePrefix] at h
          | some b' => simp only [hh, readTapePrefix, List.cons.injEq] at h; rw [h.1]
        simp [h0, hhead]
      · simp [h0] at h

private theorem bmPolyTimeFn_bool_to_BMDecidableInP {f : Word → Bool}
    (hf : BMPolyTimeFn (fun x => [f x])) : BMDecidableInP f := by
  rcases hf with ⟨w⟩
  exact ⟨⟨w.prog, w.coeff, w.deg, fun x => evaluate_of_evalTransducer_singleton (w.spec x)⟩⟩

private theorem core_and_bool {a b : Word → Bool}
    (ha : CorePolyTimeFn (fun x => [a x])) (hb : CorePolyTimeFn (fun x => [b x])) :
    CorePolyTimeFn (fun x => [a x && b x]) :=
  (core_ite ha hb (core_const [false])).of_eq fun x => by cases a x <;> cases b x <;> rfl

private theorem core_mem_const_list : ∀ ws : List Word,
    CorePolyTimeFn (fun x => [decide (x ∈ ws)])
  | [] => (core_const [false]).of_eq fun _ => by simp
  | w :: ws =>
      (core_ite_bool (core_eq core_id (core_const w)) (core_const [true]) (core_mem_const_list ws)).of_eq
        fun x => by
          by_cases hxw : x = w
          · simp [hxw]
          · have hb : (x == w) = false := beq_eq_false_iff_ne.mpr hxw
            simp [hb, hxw]

private theorem core_lt_const_len (n₀ : Nat) :
    CorePolyTimeFn (fun x => [decide (x.length < n₀)]) := by
  cases n₀ with
  | zero => exact (core_const [false]).of_eq fun _ => by simp
  | succ k =>
      exact (core_unaryLe core_id (core_const (List.replicate k true))).of_eq fun x => by
        rw [unaryLe_eq, List.length_replicate]
        simp only [Nat.lt_succ_iff]

private theorem core_take_const : ∀ (k : Nat) {f : Word → Word},
    CorePolyTimeFn f → CorePolyTimeFn (fun x => (f x).take k)
  | 0, _, _ => (core_const []).of_eq fun _ => by simp
  | k + 1, f, hf =>
      let ht := core_take_const k (core_tailW_of hf)
      (core_ite_bool (core_isNil_of hf) (core_const [])
        (core_ite_bool (core_headBool_of hf)
          (core_consBit_of ht true) (core_consBit_of ht false))).of_eq fun x => by
        cases hfx : f x with
        | nil => rfl
        | cons b bs => cases b <;> simp

private theorem decodePrefixUnary_ge_iff {w : Word} {v k : Nat} (hd : decodePrefixUnary w = some v) :
    k ≤ v ↔ w.take k = List.replicate k true := by
  induction k generalizing w v with
  | zero => simp
  | succ k ih =>
      cases w with
      | nil => simp [decodePrefixUnary] at hd
      | cons b bs =>
          cases b with
          | false =>
              simp only [decodePrefixUnary, Option.some.injEq] at hd
              subst hd
              simp [List.take_succ_cons, List.replicate_succ]
          | true =>
              simp only [decodePrefixUnary, Option.map_eq_some_iff] at hd
              obtain ⟨v', hv', rfl⟩ := hd
              simp only [List.take_succ_cons, List.replicate_succ, List.cons.injEq, true_and]
              exact (Nat.succ_le_succ_iff).trans (ih hv')

private theorem core_eval_ge_half_scale (E : ClockedPolyCAPPEstimator) {fq : Word → Word}
    (hfq : CorePolyTimeFn fq) :
    CorePolyTimeFn (fun x =>
      [(evalBMCodeBounded E.coeff E.deg (encBMProg E.prog) (fq x)).take ((E.scale + 1) / 2) ==
        List.replicate ((E.scale + 1) / 2) true]) := by
  have hev := core_evalBMCodeBounded (core_const (encBMProg E.prog)) hfq
    (core_const (List.replicate E.coeff true)) E.deg
  exact core_eq (core_take_const ((E.scale + 1) / 2) (hev.of_eq fun x => by simp))
    (core_const (List.replicate ((E.scale + 1) / 2) true))

private theorem eval_ge_half_scale_spec (E : ClockedPolyCAPPEstimator) (q : Word) {v : Nat}
    (hv : (evalTransducer E.prog q (E.coeff * (q.length + 1) ^ E.deg)).bind decodePrefixUnary = some v) :
    ((evalBMCodeBounded E.coeff E.deg (encBMProg E.prog) q).take ((E.scale + 1) / 2) ==
      List.replicate ((E.scale + 1) / 2) true) = decide (E.scale ≤ 2 * v) := by
  cases htr : evalTransducer E.prog q (E.coeff * (q.length + 1) ^ E.deg) with
  | none => simp [htr] at hv
  | some out =>
      rw [htr] at hv
      have hmono := evalTransducer_mono_fuel
        (Nat.mul_le_mul_right _ (Nat.le_succ E.coeff)) htr
      rw [evalBMCodeBounded_eq, hmono, Option.getD_some]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, ← decodePrefixUnary_ge_iff hv]
      omega

private def countListMajStep (verProg : PNP.BinaryMachine.Program) (verC verD : Nat) (_ : Bool)
    (st inp : Word) : Word :=
  let rem := fstWord st
  let tot := fstWord (sndWord st)
  let hits := sndWord (sndWord st)
  if rem.isEmpty then st
  else
    let r := fstWord rem
    let ok := (evalBMCodeBounded verC verD (encBMProg verProg) (pairWord inp r) == [true])
    pairWord (sndWord rem) (pairWord (true :: tot) (if ok then true :: hits else hits))

private theorem foldl_countListMajStep_spec (verProg : PNP.BinaryMachine.Program) (verC verD : Nat)
    (ver : Word → Word → Bool)
    (hver : ∀ x r : Word,
      evalTransducer verProg (pairWord x r) (verC * ((pairWord x r).length + 1) ^ verD) = some [ver x r])
    (inp : Word) :
    ∀ (k : Nat) (ws : List Word) (tot hits : Word),
      ws.length ≤ k →
      let fin := (List.replicate k true).foldl (fun st b => countListMajStep verProg verC verD b st inp)
        (pairWord (encodeWordList ws) (pairWord tot hits))
      fstWord (sndWord fin) = List.replicate ws.length true ++ tot ∧
      sndWord (sndWord fin) = List.replicate (ws.filter (ver inp)).length true ++ hits := by
  intro k
  induction k with
  | zero =>
      intro ws tot hits hlen
      have hnil : ws = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst hnil; simp [encodeWordList]
  | succ k ih =>
      intro ws tot hits hlen
      rw [List.replicate_succ, List.foldl_cons]
      cases ws with
      | nil =>
          have hst : countListMajStep verProg verC verD true (pairWord (encodeWordList []) (pairWord tot hits)) inp =
              pairWord (encodeWordList []) (pairWord tot hits) := by
            simp [countListMajStep, encodeWordList]
          rw [hst]; exact ih [] tot hits (Nat.zero_le _)
      | cons r rs =>
          have hp_ne : encodeWordList (r :: rs) ≠ [] := by
            intro hnil; have hl := congrArg List.length hnil; simp [encodeWordList, pairWord_length] at hl
          have hisEmpty : (encodeWordList (r :: rs)).isEmpty = false := by
            cases he : encodeWordList (r :: rs) with
            | nil => exact absurd he hp_ne
            | cons _ _ => rfl
          have heval : (evalBMCodeBounded verC verD (encBMProg verProg) (pairWord inp r) == [true]) = ver inp r := by
            have hmono := evalTransducer_mono_fuel
              (Nat.mul_le_mul_right _ (Nat.le_succ verC)) (hver inp r)
            rw [evalBMCodeBounded_eq, hmono, Option.getD_some]
            cases ver inp r <;> rfl
          have hstep : countListMajStep verProg verC verD true
              (pairWord (encodeWordList (r :: rs)) (pairWord tot hits)) inp =
              pairWord (encodeWordList rs)
                (pairWord (true :: tot) (if ver inp r then true :: hits else hits)) := by
            dsimp only [countListMajStep]
            simp only [fstWord_pairWord, sndWord_pairWord, hisEmpty, Bool.false_eq_true, ↓reduceIte]
            rw [encodeWordList, fstWord_pairWord, sndWord_pairWord, heval]
          rw [hstep]
          have ih' := ih rs (true :: tot) (if ver inp r then true :: hits else hits) (by simp at hlen; omega)
          rcases ih' with ⟨ih1, ih2⟩
          refine ⟨?_, ?_⟩
          · rw [ih1, List.length_cons, List.replicate_succ', List.append_assoc]; rfl
          · rw [ih2]; cases hvr : ver inp r
            · simp [hvr]
            · simp only [List.filter_cons, hvr, ↓reduceIte, List.length_cons, List.replicate_succ',
                List.append_assoc]; rfl

private theorem core_countListMaj {fg : Word → Word} (hg : CorePolyTimeFn fg)
    (verProg : PNP.BinaryMachine.Program) (verC verD : Nat) :
    CorePolyTimeFn (fun x =>
      let fin := (fg x).foldl (fun st b => countListMajStep verProg verC verD b st x)
        (pairWord (fg x) (pairWord [] []))
      [unaryLe (fstWord (sndWord fin)) (sndWord (sndWord fin) ++ sndWord (sndWord fin))]) := by
  have hrem := core_fst_of (core_fst_of core_snd)
  have htot := core_fst_of (core_snd_of (core_fst_of core_snd))
  have hhits := core_snd_of (core_snd_of (core_fst_of core_snd))
  have hev := core_evalBMCodeBounded (core_const (encBMProg verProg))
    (core_pair (core_snd_of (core_snd_of core_snd)) (core_fst_of hrem))
    (core_const (List.replicate verC true)) verD
  have hok : CorePolyTimeFn (fun p =>
      [evalBMCodeBounded verC verD (encBMProg verProg)
        (pairWord (sndWord (sndWord (sndWord p))) (fstWord (fstWord (fstWord (sndWord p))))) == [true]]) :=
    core_eq (hev.of_eq fun _ => by simp) (core_const [true])
  have hstep : CorePolyTimeFn (fun p =>
      countListMajStep verProg verC verD ((fstWord p).headD false)
        (fstWord (sndWord p)) (sndWord (sndWord (sndWord p)))) :=
    (core_ite_bool (core_isNil_of hrem) (core_fst_of core_snd)
      (core_pair (core_snd_of hrem)
        (core_pair (core_consBit_of htot true)
          (core_ite_bool hok (core_consBit_of hhits true) hhits)))).of_eq fun p => by
      dsimp only [countListMajStep]
  let Inv : Word → Word → Prop := fun u st => ∃ rem tot hits : Word,
    st = pairWord rem (pairWord tot hits) ∧
    rem.length + tot.length ≤ u.length ∧ hits.length ≤ tot.length
  have hloop : CorePolyTimeFn (fun x =>
      (fg x).foldl (fun st b => countListMajStep verProg verC verD b st x)
        (pairWord (fg x) (pairWord [] []))) :=
    (core_comp (core_loopBits_bounded
      (stepFn := fun b st u => countListMajStep verProg verC verD b st (sndWord u))
      core_fst (core_pair core_fst (core_const (pairWord [] [])))
      hstep Inv 6 1
      (fun u => ⟨fstWord u, [], [], rfl, by simp [fstWord_length_le], Nat.zero_le _⟩)
      (fun u _ st ⟨rem, tot, hits, hst, hrt, hht⟩ => by
        subst hst
        have hlen_st : (pairWord rem (pairWord tot hits)).length ≤ 6 * (u.length + 1) ^ 1 := by
          rw [pairWord_length, pairWord_length, pow_one]; omega
        refine ⟨hlen_st, ?_⟩
        cases rem with
        | nil =>
            exact ⟨[], tot, hits, by simp only [countListMajStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte],
              hrt, hht⟩
        | cons b bs =>
            have hrem_ne : (b :: bs).isEmpty = false := rfl
            have hsnd_lt : (sndWord (b :: bs)).length < (b :: bs).length := by
              by_cases hp : isPairWord (b :: bs) = true
              · have hp_eq : pairWord (fstWord (b :: bs)) (sndWord (b :: bs)) = b :: bs := by
                  simpa only [isPairWord, beq_iff_eq] using hp
                have hpl : (b :: bs).length = (pairWord (fstWord (b :: bs)) (sndWord (b :: bs))).length :=
                  congrArg List.length hp_eq.symm
                rw [pairWord_length] at hpl; omega
              · have h1 : sndWord (b :: bs) = [] := by
                  dsimp only [sndWord]
                  cases hu : unpairWord (b :: bs) with
                  | none => rfl
                  | some p => exfalso; exact hp (PNP.HeytingRefutationLattice.isPairWord_iff.mpr ⟨p.1, p.2, hu⟩)
                rw [h1]; simp
            dsimp only [countListMajStep]
            simp only [fstWord_pairWord, sndWord_pairWord, hrem_ne, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> exact ⟨sndWord (b :: bs), true :: tot, _, rfl,
              by simp only [List.length_cons]; omega,
              by simp only [List.length_cons]; omega⟩)) (core_pair hg core_id)).of_eq
      fun _ => by simp only [fstWord_pairWord, sndWord_pairWord]
  have htotF := core_fst_of (core_snd_of hloop)
  have hhitsF := core_snd_of (core_snd_of hloop)
  exact core_unaryLe htotF (core_append hhitsF hhitsF)

private theorem countListMaj_spec {randLen : Nat → Nat} (verProg : PNP.BinaryMachine.Program)
    (verC verD : Nat) (ver : Word → Word → Bool)
    (hver : ∀ x r : Word,
      evalTransducer verProg (pairWord x r) (verC * ((pairWord x r).length + 1) ^ verD) = some [ver x r])
    (G : ClockedTargetedPRG randLen) (x : Word) :
    let enc := encodeWordList (G.gen x)
    let fin := enc.foldl (fun st b => countListMajStep verProg verC verD b st x)
      (pairWord enc (pairWord [] []))
    unaryLe (fstWord (sndWord fin)) (sndWord (sndWord fin) ++ sndWord (sndWord fin)) =
      decide ((G.gen x).length ≤ 2 * ((G.gen x).filter (ver x)).length) := by
  dsimp only
  set enc := encodeWordList (G.gen x)
  have hrep : enc.foldl (fun st b => countListMajStep verProg verC verD b st x) (pairWord enc (pairWord [] [])) =
      (List.replicate enc.length true).foldl
        (fun st b => countListMajStep verProg verC verD b st x) (pairWord enc (pairWord [] [])) := by
    have hgen : ∀ (xs : Word) (n : Nat) (st : Word), xs.length = n →
        xs.foldl (fun s b => countListMajStep verProg verC verD b s x) st =
        (List.replicate n true).foldl (fun s b => countListMajStep verProg verC verD b s x) st := by
      intro xs; induction xs with
      | nil => intro n st hn; subst hn; rfl
      | cons b bs ih =>
          intro n st hn; cases n with
          | zero => simp at hn
          | succ n' =>
              simp only [List.length_cons] at hn
              simp only [List.foldl_cons, List.replicate_succ]
              have hstep : countListMajStep verProg verC verD b st x =
                  countListMajStep verProg verC verD true st x := rfl
              rw [hstep]; exact ih n' _ (by omega)
    exact hgen enc enc.length _ rfl
  rw [hrep]
  have hspec := foldl_countListMajStep_spec verProg verC verD ver hver x enc.length (G.gen x) [] []
    (length_le_encodeWordList (G.gen x))
  rw [unaryLe_eq, hspec.1, hspec.2]
  simp only [List.append_nil, List.length_append, List.length_replicate, Nat.two_mul]

/-- **Re-Anchored `CT '21` Uniform Non-Black-Box Derandomization
(`clocked_ct21_almost_all_inputs_derand`):**
Under `ClockedCT21UniformBootstrapSystem evalM f` and `AlmostAllInputsHard evalM f`:
1. For every `ClockedPromiseBPPVerifier V`, there is an explicit threshold `n₀` above which
   `(sys.genFor V).toLegacy` fools `V.ver` on every input `x` (`n₀ ≤ x.length`).
2. Patching the finite prefix `< n₀` produces a **physical `BMDecidableInP` decider** `D`
   (an actual `UniformPromiseDecider P`) deciding `P` in the worst case on ALL YES and NO
   instances. -/
theorem clocked_ct21_almost_all_inputs_derand
    {evalM : Nat → Word → Option Bool} {f : Word → Bool}
    (sys : ClockedCT21UniformBootstrapSystem evalM f) (hAA : AlmostAllInputsHard evalM f)
    {P : PromiseProblem} (V : ClockedPromiseBPPVerifier P) :
    (∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length → TPRGFoolsInstance (sys.genFor V).toLegacy V.ver x) ∧
    (∃ D : Word → Bool, BMDecidableInP D ∧
      ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false)) ∧
    Nonempty (UniformPromiseDecider P) := by
  classical
  obtain ⟨n₀, hn₀⟩ := hAA (sys.reconstructIdx V)
  have hfool : ∀ x : Word, n₀ ≤ x.length → TPRGFoolsInstance (sys.genFor V).toLegacy V.ver x := by
    intro x hx; by_contra hfail; exact hn₀ x hx (sys.reconstruct_of_fail V x hfail)
  let G := sys.genFor V
  obtain ⟨wg⟩ := G.gen_bm
  obtain ⟨wv⟩ := V.ver_bm
  have hg_core : CorePolyTimeFn (fun x => encodeWordList (G.gen x)) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr ⟨wg⟩
  let goodFinite : List Word :=
    ((List.range n₀).flatMap wordsOfLen).filter fun x =>
      decide (2 * 2 ^ (V.randLen x.length) ≤ 3 * ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length)
  have hgf_mem : ∀ x : Word, x.length < n₀ →
      (decide (x ∈ goodFinite) =
        decide (2 * 2 ^ (V.randLen x.length) ≤ 3 * ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length)) := by
    intro x hlt
    simp only [goodFinite, List.mem_filter, List.mem_flatMap, List.mem_range]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨⟨x.length, hlt, (mem_wordsOfLen_iff _ _).mpr rfl⟩, h⟩
  let D : Word → Bool := fun x =>
    if x.length < n₀ then decide (x ∈ goodFinite)
    else decide ((G.gen x).length ≤ 2 * ((G.gen x).filter (V.ver x)).length)
  have hMajCore := core_countListMaj hg_core wv.prog wv.coeff wv.deg
  have hDCore : CorePolyTimeFn (fun x => [D x]) := by
    refine (core_ite_bool (core_lt_const_len n₀) (core_mem_const_list goodFinite) hMajCore).of_eq fun x => ?_
    dsimp only [D]
    by_cases hlt : x.length < n₀
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hspec := countListMaj_spec wv.prog wv.coeff wv.deg V.ver
        (fun u r => by simpa [fstWord_pairWord, sndWord_pairWord] using wv.spec (pairWord u r)) G x
      exact congrArg (fun b => [b]) hspec
  have hDBM : BMDecidableInP D :=
    bmPolyTimeFn_bool_to_BMDecidableInP ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hDCore)
  have hCorrect : ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false) := fun x => by
    dsimp only [D]
    by_cases hlt : x.length < n₀
    · simp only [hlt, ↓reduceIte, hgf_mem x hlt]
      constructor
      · intro hy; exact decide_eq_true (V.yes_dense x hy)
      · intro hn
        have hs := V.no_sparse x hn; have hpos : 1 ≤ 2 ^ V.randLen x.length := Nat.one_le_two_pow
        exact decide_eq_false (by omega)
    · have hge : n₀ ≤ x.length := Nat.le_of_not_lt hlt
      simp only [hlt, ↓reduceIte]
      exact tprg_derandomizes_promise_bpp V.toLegacy G.toLegacy x (hfool x hge)
  rcases hDBM with ⟨wD⟩
  exact ⟨⟨n₀, hfool⟩, ⟨D, ⟨wD⟩, hCorrect⟩, ⟨⟨wD.prog, wD.coeff, wD.deg, fun x =>
    ⟨fun hy => by rw [wD.spec x, (hCorrect x).1 hy], fun hn => by rw [wD.spec x, (hCorrect x).2 hn]⟩⟩⟩⟩

/-- **Re-Anchored `HasClockedPolyCAPP → ClockedPrBPPEqPrP`
(`clocked_hasPolyCAPP_implies_prbpp_eq_prp`):**
Every physical `ClockedPolyCAPPEstimator` derandomizes every `ClockedPromiseBPPVerifier` into a
physical `UniformPromiseDecider P`. -/
theorem clocked_hasPolyCAPP_implies_prbpp_eq_prp (hCAPP : HasClockedPolyCAPP) :
    ClockedPrBPPEqPrP := by
  rcases hCAPP with ⟨E⟩
  intro P ⟨V⟩
  obtain ⟨wr⟩ := V.randLen_bm; obtain ⟨wv⟩ := V.ver_bm
  let q : Word → Word := fun x =>
    encodeCAPPQuery wv.prog wv.coeff wv.deg x (V.randLen x.length)
  have hq : CorePolyTimeFn q :=
    core_append (core_const [false, false, false, false])
      (core_pair (core_const (pairWord (encBMProg wv.prog) (List.replicate wv.coeff true)))
        (core_pair (core_const (List.replicate wv.deg true))
          (core_pair core_id ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr ⟨wr⟩))))
  have hEvalCore := core_eval_ge_half_scale E hq
  obtain ⟨wD⟩ := bmPolyTimeFn_bool_to_BMDecidableInP ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hEvalCore)
  let D : Word → Bool := fun x =>
    (evalBMCodeBounded E.coeff E.deg (encBMProg E.prog) (q x)).take ((E.scale + 1) / 2) ==
      List.replicate ((E.scale + 1) / 2) true
  have hspecV : ∀ u r : Word,
      evalTransducer wv.prog (pairWord u r) (wv.coeff * ((pairWord u r).length + 1) ^ wv.deg) = some [V.ver u r] :=
    fun u r => by simpa [fstWord_pairWord, sndWord_pairWord] using wv.spec (pairWord u r)
  have hCorrect : ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false) := fun x => by
    obtain ⟨v, hv_eq, hacc⟩ := E.accurate wv.prog wv.coeff wv.deg V.ver hspecV (V.randLen x.length) x
    have hD_eq : D x = decide (E.scale ≤ 2 * v) := eval_ge_half_scale_spec E (q x) hv_eq
    rw [hD_eq]
    dsimp only at hacc
    set m := V.randLen x.length
    set hits := ((wordsOfLen m).filter (V.ver x)).length
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hsc : 1 ≤ E.scale := E.scale_pos
    have hgap : 12 * (if hits * E.scale ≤ v * 2 ^ m then v * 2 ^ m - hits * E.scale
        else hits * E.scale - v * 2 ^ m) < E.scale * 2 ^ m := hacc
    constructor
    · intro hy
      have hd := V.yes_dense x hy
      have hmul : 2 * (E.scale * 2 ^ m) ≤ 3 * (hits * E.scale) := by
        have h0 := Nat.mul_le_mul_right E.scale hd; linarith
      have hgt : E.scale * 2 ^ m < 2 * (v * 2 ^ m) := by
        by_cases hcmp : hits * E.scale ≤ v * 2 ^ m
        · have hsub : 12 * (v * 2 ^ m - hits * E.scale) < E.scale * 2 ^ m := by simpa [hcmp] using hgap
          omega
        · have hsub : 12 * (hits * E.scale - v * 2 ^ m) < E.scale * 2 ^ m := by simpa [hcmp] using hgap
          omega
      have hle : E.scale ≤ 2 * v := by
        by_contra hlt
        have h1 : 2 * v < E.scale := Nat.lt_of_not_ge hlt
        have h2 : 2 * (v * 2 ^ m) < E.scale * 2 ^ m := by
          simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right h1 h2m
        omega
      exact decide_eq_true hle
    · intro hn
      have hs := V.no_sparse x hn
      have hmul : 3 * (hits * E.scale) ≤ E.scale * 2 ^ m := by
        have h0 := Nat.mul_le_mul_right E.scale hs; linarith
      have hlt : 2 * (v * 2 ^ m) < E.scale * 2 ^ m := by
        by_cases hcmp : hits * E.scale ≤ v * 2 ^ m
        · have hsub : 12 * (v * 2 ^ m - hits * E.scale) < E.scale * 2 ^ m := by simpa [hcmp] using hgap
          omega
        · have hsub : 12 * (hits * E.scale - v * 2 ^ m) < E.scale * 2 ^ m := by simpa [hcmp] using hgap
          omega
      have hnot : ¬ (E.scale ≤ 2 * v) := fun hle => by
        have h1 : E.scale * 2 ^ m ≤ 2 * (v * 2 ^ m) := by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (2 ^ m) hle
        omega
      exact decide_eq_false hnot
  exact ⟨⟨wD.prog, wD.coeff, wD.deg, fun x =>
    ⟨fun hy => by have h1 := (hCorrect x).1 hy; dsimp only [D] at h1; rw [wD.spec x, h1],
     fun hn => by have h2 := (hCorrect x).2 hn; dsimp only [D] at h2; rw [wD.spec x, h2]⟩⟩⟩

private theorem tail_drop_eq_drop_succ : ∀ (j : Nat) (w : Word), w.tail.drop j = w.drop (j + 1)
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | _, _ :: _ => by simp

private theorem drop_tail_eq_drop_succ : ∀ (j : Nat) (w : Word), (w.drop j).tail = w.drop (j + 1)
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | j + 1, _ :: xs => drop_tail_eq_drop_succ j xs

private theorem foldl_tail_eq_drop : ∀ (xs w : Word),
    xs.foldl (fun rem _ => rem.tail) w = w.drop xs.length
  | [], _ => rfl
  | _ :: xs, w => by
      simp only [List.foldl_cons, List.length_cons, foldl_tail_eq_drop xs w.tail, tail_drop_eq_drop_succ]

private def ctwDiagStepFn (E : ClockedPolyCAPPEstimator)
    (wbProg : PNP.BinaryMachine.Program) (wbC wbD : Nat)
    (wrProg : PNP.BinaryMachine.Program) (wrC wrD : Nat)
    (_ : Bool) (st x : Word) : Word :=
  let ir := fstWord st; let idxU := fstWord ir; let acc := sndWord ir; let rem := sndWord st
  if rem.isEmpty then st
  else
    let x' := pairWord idxU x
    let mUnary := evalBMCodeBounded wrC wrD (encBMProg wrProg) x'
    let q := guard4Packet (pairWord (pairWord (encBMProg wbProg) (List.replicate wbC true))
      (pairWord (List.replicate wbD true) (pairWord x' mUnary)))
    let out := evalBMCodeBounded E.coeff E.deg (encBMProg E.prog) q
    let b := !(out.take ((E.scale + 1) / 2) == List.replicate ((E.scale + 1) / 2) true)
    pairWord (pairWord (true :: idxU) (b :: acc)) rem.tail

private theorem foldl_ctwDiagStepFn_spec {c : Nat} (E : ClockedPolyCAPPEstimator)
    (M : ClockedBPTIMEFamily c)
    (bitVer : Word → Word → Bool)
    (_hbitVer : ∀ x' r, bitVer x' r = (M.eval (fstWord x').length (sndWord x') r).getD (fstWord x').length false)
    (wb : BMTransducerWitness (fun u => [bitVer (fstWord u) (sndWord u)]))
    (wr : BMTransducerWitness (fun z => List.replicate (M.randLen (fstWord z).length (sndWord z).length) true))
    (x : Word)
    (hstep_bit : ∀ j : Nat, j < x.length →
      ∃ v : Nat,
        (evalTransducer E.prog (encodeCAPPQuery wb.prog wb.coeff wb.deg (pairWord (List.replicate j true) x)
            (M.randLen j x.length))
          (E.coeff * ((encodeCAPPQuery wb.prog wb.coeff wb.deg (pairWord (List.replicate j true) x)
            (M.randLen j x.length)).length + 1) ^ E.deg)).bind decodePrefixUnary = some v ∧
        let m := M.randLen j x.length
        let hits := ((wordsOfLen m).filter (bitVer (pairWord (List.replicate j true) x))).length
        12 * (if hits * E.scale ≤ v * 2 ^ m then v * 2 ^ m - hits * E.scale
              else hits * E.scale - v * 2 ^ m) < E.scale * 2 ^ m) :
    ∀ (k : Nat) (_hk : k ≤ x.length),
      let fin := (List.replicate k true).foldl
        (fun st b => ctwDiagStepFn E wb.prog wb.coeff wb.deg wr.prog wr.coeff wr.deg b st x)
        (pairWord (pairWord [] []) x)
      fstWord (fstWord fin) = List.replicate k true ∧
      sndWord fin = x.drop k ∧
      (sndWord (fstWord fin)).length = k ∧
      ∀ (j : Nat) (_hj : j < k),
        ∃ v : Nat,
          (evalTransducer E.prog (encodeCAPPQuery wb.prog wb.coeff wb.deg (pairWord (List.replicate j true) x)
              (M.randLen j x.length))
            (E.coeff * ((encodeCAPPQuery wb.prog wb.coeff wb.deg (pairWord (List.replicate j true) x)
              (M.randLen j x.length)).length + 1) ^ E.deg)).bind decodePrefixUnary = some v ∧
          (sndWord (fstWord fin)).reverse.getD j false = !decide (E.scale ≤ 2 * v) := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨rfl, rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
      intro hk
      nth_rw 1 [List.replicate_succ']
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set stK := (List.replicate k true).foldl
        (fun st b => ctwDiagStepFn E wb.prog wb.coeff wb.deg wr.prog wr.coeff wr.deg b st x)
        (pairWord (pairWord [] []) x)
      obtain ⟨hidx, hrem, haccLen, hjPrev⟩ := ih (by omega)
      have hx_drop : x.drop k ≠ [] := fun hnil => by
        have hl := congrArg List.length hnil
        simp only [List.length_drop, List.length_nil] at hl; omega
      have hdrop_ne : (x.drop k).isEmpty = false := by
        cases hd : x.drop k with
        | nil => exact absurd hd hx_drop
        | cons _ _ => rfl
      have hstep_eq : ctwDiagStepFn E wb.prog wb.coeff wb.deg wr.prog wr.coeff wr.deg true stK x =
          let x' := pairWord (List.replicate k true) x
          let mUnary := evalBMCodeBounded wr.coeff wr.deg (encBMProg wr.prog) x'
          let q := guard4Packet (pairWord (pairWord (encBMProg wb.prog) (List.replicate wb.coeff true))
            (pairWord (List.replicate wb.deg true) (pairWord x' mUnary)))
          let out := evalBMCodeBounded E.coeff E.deg (encBMProg E.prog) q
          let b := !(out.take ((E.scale + 1) / 2) == List.replicate ((E.scale + 1) / 2) true)
          pairWord (pairWord (List.replicate (k + 1) true) (b :: sndWord (fstWord stK))) (x.drop (k + 1)) := by
        dsimp only [ctwDiagStepFn]
        simp only [hrem, hdrop_ne, Bool.false_eq_true, ↓reduceIte, hidx, drop_tail_eq_drop_succ]
        rw [List.replicate_succ]
      dsimp only
      rw [hstep_eq]
      dsimp only
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      refine ⟨rfl, rfl, by simp [haccLen], fun j hj => ?_⟩
      by_cases hjk : j < k
      · obtain ⟨v, hv, hprev⟩ := hjPrev j hjk
        refine ⟨v, hv, ?_⟩
        rw [List.reverse_cons, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [haccLen]; exact hjk)]
        simpa [List.getD_eq_getElem?_getD] using hprev
      · have hjeq : j = k := by omega
        subst hjeq
        obtain ⟨v, hv, _⟩ := hstep_bit j (by omega)
        have hm_eq : evalBMCodeBounded wr.coeff wr.deg (encBMProg wr.prog) (pairWord (List.replicate j true) x) =
            List.replicate (M.randLen j x.length) true := by
          have hmono := evalTransducer_mono_fuel
            (Nat.mul_le_mul_right _ (Nat.le_succ wr.coeff))
            (wr.spec (pairWord (List.replicate j true) x))
          simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate] at hmono
          rw [evalBMCodeBounded_eq, hmono, Option.getD_some]
        have hq_eq : guard4Packet (pairWord (pairWord (encBMProg wb.prog) (List.replicate wb.coeff true))
              (pairWord (List.replicate wb.deg true) (pairWord (pairWord (List.replicate j true) x)
                (evalBMCodeBounded wr.coeff wr.deg (encBMProg wr.prog) (pairWord (List.replicate j true) x))))) =
            encodeCAPPQuery wb.prog wb.coeff wb.deg (pairWord (List.replicate j true) x) (M.randLen j x.length) := by
          rw [hm_eq]; rfl
        have hb_inner : ((evalBMCodeBounded E.coeff E.deg (encBMProg E.prog)
              (guard4Packet (pairWord (pairWord (encBMProg wb.prog) (List.replicate wb.coeff true))
                (pairWord (List.replicate wb.deg true) (pairWord (pairWord (List.replicate j true) x)
                  (evalBMCodeBounded wr.coeff wr.deg (encBMProg wr.prog) (pairWord (List.replicate j true) x))))))).take
                ((E.scale + 1) / 2) ==
              List.replicate ((E.scale + 1) / 2) true) = decide (E.scale ≤ 2 * v) := by
          rw [hq_eq, eval_ge_half_scale_spec E _ hv]
        refine ⟨v, hv, ?_⟩
        rw [List.reverse_cons, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp [haccLen]), congrArg Bool.not hb_inner]
        simp [haccLen]

/-- **Re-Anchored `CTW '23` Forward Theorem (`clocked_ctw23_capp_implies_ae_refutation`):**
From `HasClockedPolyCAPP`, for every exponent `c : Nat` and every `M : ClockedBPTIMEFamily c`,
there exists an explicit **`ClockedPolyTimeMultiFn` `F`** and a physical **`ClockedDetRefuter` `R`**
(`ClockedEveryBPTIMERefutedAE c M`) such that every machine `idx` is refuted on all inputs of
length `≥ idx + 1` (`a.e.`). -/
theorem clocked_ctw23_capp_implies_ae_refutation (hCAPP : HasClockedPolyCAPP) (c : Nat)
    (M : ClockedBPTIMEFamily c) :
    ClockedEveryBPTIMERefutedAE c M := by
  classical
  rcases hCAPP with ⟨E⟩
  obtain ⟨wr⟩ := M.randLen_bm
  obtain ⟨we⟩ := M.eval_bm
  let dropCore : CorePolyTimeFn (fun p => (fstWord p).foldl (fun rem _ => rem.tail) (sndWord p)) :=
    core_loopBits_bounded core_fst core_snd (core_tailW_of (core_fst_of core_snd))
      (fun u acc => acc.length ≤ (sndWord u).length) 1 1
      (fun u => le_rfl)
      (fun u _ acc hle => ⟨by
        rw [pow_one, one_mul]
        exact le_trans hle (le_trans (sndWord_length_le u) (Nat.le_succ _)),
        by simp only [List.length_tail]; omega⟩)
  let bitVer : Word → Word → Bool := fun x' r =>
    (M.eval (fstWord x').length (sndWord x') r).getD (fstWord x').length false
  have hbitVerCore : CorePolyTimeFn (fun u => [bitVer (fstWord u) (sndWord u)]) := by
    have hev : CorePolyTimeFn (fun u => M.eval (fstWord (fstWord u)).length (sndWord (fstWord u)) (sndWord u)) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr ⟨we⟩
    have hdrop := core_comp dropCore (core_pair (core_fst_of core_fst) hev)
    refine (core_headBool_of hdrop).of_eq fun u => ?_
    rw [fstWord_pairWord, sndWord_pairWord, foldl_tail_eq_drop]
    simp only [bitVer, List.getD_eq_getElem?_getD, List.head?_drop, List.headD_eq_head?_getD]
  obtain ⟨wb⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hbitVerCore
  have hwb_spec : ∀ x' r : Word,
      evalTransducer wb.prog (pairWord x' r) (wb.coeff * ((pairWord x' r).length + 1) ^ wb.deg) =
        some [bitVer x' r] := fun x' r => by
    simpa [fstWord_pairWord, sndWord_pairWord] using wb.spec (pairWord x' r)
  let stepCore : CorePolyTimeFn (fun p =>
      ctwDiagStepFn E wb.prog wb.coeff wb.deg wr.prog wr.coeff wr.deg
        ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hir := core_fst_of (core_fst_of core_snd)
    have hidxU := core_fst_of hir
    have hacc := core_snd_of hir
    have hrem := core_snd_of (core_fst_of core_snd)
    have hx := core_snd_of core_snd
    have hx' := core_pair hidxU hx
    have hmU : CorePolyTimeFn (fun p => evalBMCodeBounded wr.coeff wr.deg (encBMProg wr.prog)
        (pairWord (fstWord (fstWord (fstWord (sndWord p)))) (sndWord (sndWord p)))) :=
      (core_evalBMCodeBounded (core_const (encBMProg wr.prog)) hx'
        (core_const (List.replicate wr.coeff true)) wr.deg).of_eq fun _ => by simp
    have hq : CorePolyTimeFn (fun p =>
        guard4Packet (pairWord (pairWord (encBMProg wb.prog) (List.replicate wb.coeff true))
          (pairWord (List.replicate wb.deg true) (pairWord
            (pairWord (fstWord (fstWord (fstWord (sndWord p)))) (sndWord (sndWord p)))
            (evalBMCodeBounded wr.coeff wr.deg (encBMProg wr.prog)
              (pairWord (fstWord (fstWord (fstWord (sndWord p)))) (sndWord (sndWord p)))))))) :=
      (core_append (core_const [false, false, false, false])
        (core_pair (core_const (pairWord (encBMProg wb.prog) (List.replicate wb.coeff true)))
          (core_pair (core_const (List.replicate wb.deg true)) (core_pair hx' hmU)))).of_eq fun _ => by
        simp only [guard4Packet, List.cons_append, List.nil_append]
    have hb := core_notW (core_eval_ge_half_scale E hq)
    exact (core_ite_bool (core_isNil_of hrem) (core_fst_of core_snd)
      (core_pair
        (core_pair (core_consBit_of hidxU true)
          (core_ite_bool hb (core_consBit_of hacc true) (core_consBit_of hacc false)))
        (core_tailW_of hrem))).of_eq fun p => by
      dsimp only [ctwDiagStepFn]
      generalize ((evalBMCodeBounded E.coeff E.deg (encBMProg E.prog)
        (guard4Packet (pairWord (pairWord (encBMProg wb.prog) (List.replicate wb.coeff true))
          (pairWord (List.replicate wb.deg true) (pairWord
            (pairWord (fstWord (fstWord (fstWord (sndWord p)))) (sndWord (sndWord p)))
            (evalBMCodeBounded wr.coeff wr.deg (encBMProg wr.prog)
              (pairWord (fstWord (fstWord (fstWord (sndWord p)))) (sndWord (sndWord p))))))))).take
          ((E.scale + 1) / 2) == List.replicate ((E.scale + 1) / 2) true) = bTake
      cases bTake <;> cases (sndWord (fstWord (sndWord p))).isEmpty <;> rfl
  let Inv : Word → Word → Prop := fun x st =>
    ∃ idxU acc rem : Word, st = pairWord (pairWord idxU acc) rem ∧
      idxU.length + rem.length ≤ x.length ∧ acc.length = idxU.length
  have hloop : CorePolyTimeFn (fun x =>
      (x.foldl (fun st b => ctwDiagStepFn E wb.prog wb.coeff wb.deg wr.prog wr.coeff wr.deg b st x)
        (pairWord (pairWord [] []) x))) :=
    core_loopBits_bounded core_id (core_pair (core_const (pairWord [] [])) core_id) stepCore Inv 6 1
      (fun x => ⟨[], [], x, rfl, by simp, rfl⟩)
      (fun x _ st ⟨idxU, acc, rem, hst, hir, ha⟩ => by
        subst hst
        have hlen_st : (pairWord (pairWord idxU acc) rem).length ≤ 6 * (x.length + 1) ^ 1 := by
          rw [pairWord_length, pairWord_length, pow_one]; omega
        refine ⟨hlen_st, ?_⟩
        cases rem with
        | nil => exact ⟨idxU, acc, [], by simp [ctwDiagStepFn], hir, ha⟩
        | cons b bs =>
            dsimp only [ctwDiagStepFn]
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.tail_cons]
            exact ⟨true :: idxU, _ :: acc, bs, rfl, by simp at hir ⊢; omega, by simp [ha]⟩)
  let diagFn : Word → Word := fun x =>
    (sndWord (fstWord (x.foldl
      (fun st b => ctwDiagStepFn E wb.prog wb.coeff wb.deg wr.prog wr.coeff wr.deg b st x)
      (pairWord (pairWord [] []) x)))).reverse
  have hdiagCore : CorePolyTimeFn diagFn := core_revW_of (core_snd_of (core_fst_of hloop))
  obtain ⟨wDiag⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hdiagCore
  have hfold_eq : ∀ x : Word,
      x.foldl (fun st b => ctwDiagStepFn E wb.prog wb.coeff wb.deg wr.prog wr.coeff wr.deg b st x)
        (pairWord (pairWord [] []) x) =
      (List.replicate x.length true).foldl
        (fun st b => ctwDiagStepFn E wb.prog wb.coeff wb.deg wr.prog wr.coeff wr.deg b st x)
        (pairWord (pairWord [] []) x) := by
    intro x
    have hgen : ∀ (xs : Word) (k : Nat) (st : Word), xs.length = k →
        xs.foldl (fun s b => ctwDiagStepFn E wb.prog wb.coeff wb.deg wr.prog wr.coeff wr.deg b s x) st =
        (List.replicate k true).foldl
          (fun s b => ctwDiagStepFn E wb.prog wb.coeff wb.deg wr.prog wr.coeff wr.deg b s x) st := by
      intro xs; induction xs with
      | nil => intro k st hk; subst hk; rfl
      | cons b bs ih =>
          intro k st hk; cases k with
          | zero => simp at hk
          | succ k' =>
              simp only [List.length_cons] at hk
              simp only [List.foldl_cons, List.replicate_succ]
              exact ih k' _ (by omega)
    exact hgen x x.length _ rfl
  have hstep_bit : ∀ (x : Word) (j : Nat), j < x.length →
      ∃ v : Nat,
        (evalTransducer E.prog (encodeCAPPQuery wb.prog wb.coeff wb.deg
            (pairWord (List.replicate j true) x) (M.randLen j x.length))
          (E.coeff * ((encodeCAPPQuery wb.prog wb.coeff wb.deg
            (pairWord (List.replicate j true) x) (M.randLen j x.length)).length + 1) ^ E.deg)).bind
            decodePrefixUnary = some v ∧
        let m := M.randLen j x.length
        let hits := ((wordsOfLen m).filter (bitVer (pairWord (List.replicate j true) x))).length
        12 * (if hits * E.scale ≤ v * 2 ^ m then v * 2 ^ m - hits * E.scale
              else hits * E.scale - v * 2 ^ m) < E.scale * 2 ^ m :=
    fun x j _ => E.accurate wb.prog wb.coeff wb.deg bitVer hwb_spec
      (M.randLen j x.length) (pairWord (List.replicate j true) x)
  have hF_spec : ∀ x : Word,
      (diagFn x).length = x.length ∧
      ∀ (j : Nat), j < x.length → ∃ v : Nat,
        (evalTransducer E.prog (encodeCAPPQuery wb.prog wb.coeff wb.deg
            (pairWord (List.replicate j true) x) (M.randLen j x.length))
          (E.coeff * ((encodeCAPPQuery wb.prog wb.coeff wb.deg
            (pairWord (List.replicate j true) x) (M.randLen j x.length)).length + 1) ^ E.deg)).bind
            decodePrefixUnary = some v ∧
        (diagFn x).getD j false = !decide (E.scale ≤ 2 * v) ∧
        12 * (if ((wordsOfLen (M.randLen j x.length)).filter
              (bitVer (pairWord (List.replicate j true) x))).length * E.scale ≤ v * 2 ^ (M.randLen j x.length)
            then v * 2 ^ (M.randLen j x.length) - ((wordsOfLen (M.randLen j x.length)).filter
              (bitVer (pairWord (List.replicate j true) x))).length * E.scale
            else ((wordsOfLen (M.randLen j x.length)).filter
              (bitVer (pairWord (List.replicate j true) x))).length * E.scale - v * 2 ^ (M.randLen j x.length)) <
          E.scale * 2 ^ (M.randLen j x.length) := by
    intro x
    have hspec := foldl_ctwDiagStepFn_spec E M bitVer (fun _ _ => rfl) wb wr x
      (hstep_bit x) x.length le_rfl
    dsimp only [diagFn]
    rw [hfold_eq x]
    refine ⟨by simp [hspec.2.2.1], fun j hj => ?_⟩
    obtain ⟨v, hv_eq, hbit⟩ := hspec.2.2.2 j hj
    obtain ⟨v', hv'_eq, hacc'⟩ := hstep_bit x j hj
    have hv_uniq : v = v' := Option.some.inj (hv_eq.symm.trans hv'_eq)
    subst hv_uniq
    exact ⟨v, hv_eq, hbit, hacc'⟩
  let F : ClockedPolyTimeMultiFn :=
    { fn := diagFn, fn_bm := ⟨wDiag⟩, outC := 1, outK := 1
      outLen_le := fun x => by rw [(hF_spec x).1, Nat.pow_one, Nat.one_mul]; omega }
  let ref : Nat → Word → Bool := fun idx x => decide (idx + 1 ≤ x.length)
  have hRefCore : CorePolyTimeFn (fun z => [ref (fstWord z).length (sndWord z)]) :=
    (core_unaryLe (core_consBit_of core_fst true) core_snd).of_eq fun z => by
      dsimp only [ref]; rw [unaryLe_eq, List.length_cons]
  obtain ⟨wRef⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hRefCore
  let R : ClockedDetRefuter := { ref := ref, ref_bm := ⟨wRef⟩ }
  refine ⟨F, R, fun idx => ⟨idx + 1, fun x hx => ⟨decide_eq_true hx, fun hsuc => ?_⟩⟩⟩
  have hlt : idx < x.length := by omega
  obtain ⟨v, _, hbit, hacc⟩ := (hF_spec x).2 idx hlt
  have hbitAgree : 2 * 2 ^ (M.randLen idx x.length) ≤
      3 * ((wordsOfLen (M.randLen idx x.length)).filter
        (fun r => bitVer (pairWord (List.replicate idx true) x) r == (F.fn x).getD idx false)).length := by
    unfold BPTIMESucceedsAt at hsuc
    dsimp only [ClockedBPTIMEFamily.toLegacy] at hsuc
    have hsub : ((wordsOfLen (M.randLen idx x.length)).filter (fun r => decide (M.eval idx x r = F.fn x))).length ≤
        ((wordsOfLen (M.randLen idx x.length)).filter
          (fun r => bitVer (pairWord (List.replicate idx true) x) r == (F.fn x).getD idx false)).length := by
      clear * -
      induction (wordsOfLen (M.randLen idx x.length)) with
      | nil => simp
      | cons r rs ih =>
          simp only [List.filter_cons]
          by_cases h : decide (M.eval idx x r = F.fn x) = true
          · have heq : M.eval idx x r = F.fn x := of_decide_eq_true h
            have hbe : (bitVer (pairWord (List.replicate idx true) x) r == (F.fn x).getD idx false) = true := by
              simp [bitVer, heq]
            simp only [h, hbe, ↓reduceIte, List.length_cons]
            exact Nat.succ_le_succ ih
          · have hf : decide (M.eval idx x r = F.fn x) = false := Bool.eq_false_iff.mpr h
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            cases (bitVer (pairWord (List.replicate idx true) x) r == (F.fn x).getD idx false)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
            · simp only [↓reduceIte, List.length_cons]; exact Nat.le_succ_of_le ih
    exact le_trans hsuc (Nat.mul_le_mul_left 3 hsub)
  set m := M.randLen idx x.length
  set hits := ((wordsOfLen m).filter (bitVer (pairWord (List.replicate idx true) x))).length
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsc : 1 ≤ E.scale := E.scale_pos
  have hcomp : ((wordsOfLen m).filter (fun r => !bitVer (pairWord (List.replicate idx true) x) r)).length +
      hits = 2 ^ m := by
    rw [← wordsOfLen_length m]
    exact list_filter_not_add_filter (bitVer (pairWord (List.replicate idx true) x)) (wordsOfLen m)
  by_cases hround : E.scale ≤ 2 * v
  · have hf : (F.fn x).getD idx false = false := by rw [hbit, decide_eq_true hround]; rfl
    rw [hf] at hbitAgree
    have hflt_eq : (wordsOfLen m).filter (fun r => bitVer (pairWord (List.replicate idx true) x) r == false) =
        (wordsOfLen m).filter (fun r => !bitVer (pairWord (List.replicate idx true) x) r) := by
      apply List.filter_congr; intro r _
      cases bitVer (pairWord (List.replicate idx true) x) r <;> rfl
    rw [hflt_eq] at hbitAgree
    have hhits_le : 3 * hits ≤ 2 ^ m := by omega
    have hmul : 3 * (hits * E.scale) ≤ E.scale * 2 ^ m := by
      have h0 := Nat.mul_le_mul_right E.scale hhits_le; linarith
    have hlt2 : 2 * (v * 2 ^ m) < E.scale * 2 ^ m := by
      by_cases hcmp : hits * E.scale ≤ v * 2 ^ m
      · have hsub : 12 * (v * 2 ^ m - hits * E.scale) < E.scale * 2 ^ m := by simpa [hcmp] using hacc
        omega
      · have hsub : 12 * (hits * E.scale - v * 2 ^ m) < E.scale * 2 ^ m := by simpa [hcmp] using hacc
        omega
    have h1 : E.scale * 2 ^ m ≤ 2 * (v * 2 ^ m) := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (2 ^ m) hround
    omega
  · have ht : (F.fn x).getD idx false = true := by rw [hbit, decide_eq_false hround]; rfl
    rw [ht] at hbitAgree
    have hflt_eq : (wordsOfLen m).filter (fun r => bitVer (pairWord (List.replicate idx true) x) r == true) =
        (wordsOfLen m).filter (bitVer (pairWord (List.replicate idx true) x)) := by
      apply List.filter_congr; intro r _
      cases bitVer (pairWord (List.replicate idx true) x) r <;> rfl
    rw [hflt_eq] at hbitAgree
    have hmul : 2 * (E.scale * 2 ^ m) ≤ 3 * (hits * E.scale) := by
      have h0 := Nat.mul_le_mul_right E.scale hbitAgree; linarith
    have hgt2 : E.scale * 2 ^ m < 2 * (v * 2 ^ m) := by
      by_cases hcmp : hits * E.scale ≤ v * 2 ^ m
      · have hsub : 12 * (v * 2 ^ m - hits * E.scale) < E.scale * 2 ^ m := by simpa [hcmp] using hacc
        omega
      · have hsub : 12 * (hits * E.scale - v * 2 ^ m) < E.scale * 2 ^ m := by simpa [hcmp] using hacc
        omega
    have h1 : 2 * (v * 2 ^ m) < E.scale * 2 ^ m := by
      have hnot : 2 * v < E.scale := Nat.lt_of_not_ge hround
      simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right hnot h2m
    omega

private theorem sndWord_lt_length {w : Word} (hne : w ≠ []) : (sndWord w).length < w.length := by
  cases w with
  | nil => exact absurd rfl hne
  | cons b bs =>
      by_cases hp : isPairWord (b :: bs) = true
      · have hp_eq : pairWord (fstWord (b :: bs)) (sndWord (b :: bs)) = b :: bs := by
          simpa only [isPairWord, beq_iff_eq] using hp
        have hpl : (b :: bs).length = (pairWord (fstWord (b :: bs)) (sndWord (b :: bs))).length :=
          congrArg List.length hp_eq.symm
        rw [pairWord_length] at hpl; omega
      · have h1 : sndWord (b :: bs) = [] := by
          dsimp only [sndWord]
          cases hu : unpairWord (b :: bs) with
          | none => rfl
          | some p => exfalso; exact hp (PNP.HeytingRefutationLattice.isPairWord_iff.mpr ⟨p.1, p.2, hu⟩)
        rw [h1]; simp

private theorem decodeWordListFuel_eq_of_ge :
    ∀ (k₁ k₂ : Nat) (w : Word), w.length ≤ k₁ → w.length ≤ k₂ →
      decodeWordListFuel k₁ w = decodeWordListFuel k₂ w
  | 0, 0, [], _, _ => rfl
  | 0, _ + 1, [], _, _ => rfl
  | _ + 1, 0, [], _, _ => rfl
  | _ + 1, _ + 1, [], _, _ => rfl
  | 0, _, _ :: _, h1, _ => by simp at h1
  | _, 0, _ :: _, _, h2 => by simp at h2
  | k₁ + 1, k₂ + 1, b :: bs, h1, h2 => by
      simp only [decodeWordListFuel]
      have hlt : (sndWord (b :: bs)).length < (b :: bs).length := sndWord_lt_length (by simp)
      have h1' : (b :: bs).length ≤ k₁ + 1 := h1
      have h2' : (b :: bs).length ≤ k₂ + 1 := h2
      exact congrArg (fstWord (b :: bs) :: ·) (decodeWordListFuel_eq_of_ge k₁ k₂ (sndWord (b :: bs))
        (by omega) (by omega))

private def amZipStep (verProg : PNP.BinaryMachine.Program) (verC verD : Nat)
    (wlProg : PNP.BinaryMachine.Program) (wlC wlD : Nat) (_ : Bool) (st x : Word) : Word :=
  let remPair := fstWord st; let remG := fstWord remPair; let remW := sndWord remPair
  let statPair := sndWord st; let counts := fstWord statPair; let okFlag := sndWord statPair
  let tot := fstWord counts; let hits := sndWord counts
  if remG.isEmpty && remW.isEmpty then st
  else if remG.isEmpty || remW.isEmpty then pairWord (pairWord [] []) (pairWord (pairWord tot hits) [])
  else
    let r := fstWord remG; let w := fstWord remW
    let lenW := evalBMCodeBounded wlC wlD (encBMProg wlProg) x
    let lenOk := unaryLe w lenW && unaryLe lenW w
    let verOk := (evalBMCodeBounded verC verD (encBMProg verProg) (pairWord x (pairWord r w)) == [true])
    pairWord (pairWord (sndWord remG) (sndWord remW))
      (pairWord (pairWord (true :: tot) (if lenOk && verOk then true :: hits else hits)) okFlag)

private theorem pairWord_isEmpty (a b : Word) : (pairWord a b).isEmpty = false := by
  have hpos : 0 < (pairWord a b).length := by rw [pairWord_length]; omega
  cases hp : pairWord a b with
  | nil => simp [hp] at hpos
  | cons _ _ => rfl

private theorem foldl_amZipStep_spec (verProg : PNP.BinaryMachine.Program) (verC verD : Nat)
    (ver : Word → Word → Word → Bool)
    (hver : ∀ x r w : Word,
      evalTransducer verProg (pairWord x (pairWord r w))
        (verC * ((pairWord x (pairWord r w)).length + 1) ^ verD) = some [ver x r w])
    (wlProg : PNP.BinaryMachine.Program) (wlC wlD : Nat) (witLen : Nat → Nat)
    (hwl : ∀ x : Word, evalTransducer wlProg x (wlC * (x.length + 1) ^ wlD) =
      some (List.replicate (witLen x.length) true))
    (x : Word) :
    ∀ (k : Nat) (gs : List Word) (remW : Word) (tot hits okFlag : Word),
      gs.length + remW.length ≤ k →
      let fin := (List.replicate k true).foldl
        (fun st b => amZipStep verProg verC verD wlProg wlC wlD b st x)
        (pairWord (pairWord (encodeWordList gs) remW) (pairWord (pairWord tot hits) okFlag))
      let ws := decodeWordList remW
      let ok := !((sndWord (sndWord fin)).isEmpty)
      let fTot := fstWord (fstWord (sndWord fin))
      let fHits := sndWord (fstWord (sndWord fin))
      (gs.length = ws.length →
        ok = !okFlag.isEmpty ∧
        fTot.length = tot.length + gs.length ∧
        fHits.length = hits.length +
          ((gs.zip ws).filter (fun rw => decide (rw.2.length = witLen x.length) && ver x rw.1 rw.2)).length) ∧
      (gs.length ≠ ws.length → ok = false) := by
  intro k
  induction k with
  | zero =>
      intro gs remW tot hits okFlag hlen
      have hgs : gs = [] := List.length_eq_zero_iff.mp (by omega)
      have hrw : remW = [] := List.length_eq_zero_iff.mp (by omega)
      subst hgs; subst hrw
      simp [decodeWordList, decodeWordListFuel, encodeWordList]
  | succ k ih =>
      intro gs remW tot hits okFlag hlen
      rw [List.replicate_succ, List.foldl_cons]
      have hlenW_eq : evalBMCodeBounded wlC wlD (encBMProg wlProg) x = List.replicate (witLen x.length) true := by
        have hmono := evalTransducer_mono_fuel (Nat.mul_le_mul_right _ (Nat.le_succ wlC)) (hwl x)
        rw [evalBMCodeBounded_eq, hmono, Option.getD_some]
      cases gs with
      | nil =>
          cases remW with
          | nil =>
              have hst : amZipStep verProg verC verD wlProg wlC wlD true
                  (pairWord (pairWord (encodeWordList []) []) (pairWord (pairWord tot hits) okFlag)) x =
                  pairWord (pairWord (encodeWordList []) []) (pairWord (pairWord tot hits) okFlag) := by
                simp [amZipStep, encodeWordList]
              rw [hst]
              exact ih [] [] tot hits okFlag (by simp)
          | cons b bs =>
              have hws_ne : decodeWordList (b :: bs) ≠ [] := by
                dsimp only [decodeWordList]; simp [decodeWordListFuel]
              have hstep : amZipStep verProg verC verD wlProg wlC wlD true
                  (pairWord (pairWord (encodeWordList []) (b :: bs)) (pairWord (pairWord tot hits) okFlag)) x =
                  pairWord (pairWord (encodeWordList []) []) (pairWord (pairWord tot hits) []) := by
                simp [amZipStep, encodeWordList]
              rw [hstep]
              have ih' := ih [] [] tot hits [] (by simp)
              have h0 : [].length = (decodeWordList []).length := rfl
              refine ⟨fun heq => by exfalso; simp [decodeWordList, decodeWordListFuel] at heq,
                fun _ => (ih'.1 h0).1⟩
      | cons g gs' =>
          have hg_ne : encodeWordList (g :: gs') ≠ [] := by
            intro hn; have hl := congrArg List.length hn; simp [encodeWordList, pairWord_length] at hl
          have hg_empty : (encodeWordList (g :: gs')).isEmpty = false := by
            cases he : encodeWordList (g :: gs') with | nil => exact absurd he hg_ne | cons _ _ => rfl
          cases remW with
          | nil =>
              have hstep : amZipStep verProg verC verD wlProg wlC wlD true
                  (pairWord (pairWord (encodeWordList (g :: gs')) []) (pairWord (pairWord tot hits) okFlag)) x =
                  pairWord (pairWord (encodeWordList []) []) (pairWord (pairWord tot hits) []) := by
                dsimp only [amZipStep]
                rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
                  hg_empty, List.isEmpty_nil]
                simp [encodeWordList]
              rw [hstep]
              have ih' := ih [] [] tot hits [] (by simp)
              have h0 : [].length = (decodeWordList []).length := rfl
              refine ⟨fun heq => by simp [decodeWordList, decodeWordListFuel] at heq, fun _ => (ih'.1 h0).1⟩
          | cons b bs =>
              have hws_eq : decodeWordList (b :: bs) = fstWord (b :: bs) :: decodeWordList (sndWord (b :: bs)) := by
                dsimp only [decodeWordList]
                simp only [List.length_cons, decodeWordListFuel]
                have hlt : (sndWord (b :: bs)).length < (b :: bs).length := sndWord_lt_length (by simp)
                exact congrArg (fstWord (b :: bs) :: ·) (decodeWordListFuel_eq_of_ge bs.length
                  (sndWord (b :: bs)).length (sndWord (b :: bs)) (by simp at hlt; omega) le_rfl)
              have hver_eq : (evalBMCodeBounded verC verD (encBMProg verProg)
                  (pairWord x (pairWord g (fstWord (b :: bs)))) == [true]) = ver x g (fstWord (b :: bs)) := by
                have hmono := evalTransducer_mono_fuel (Nat.mul_le_mul_right _ (Nat.le_succ verC))
                  (hver x g (fstWord (b :: bs)))
                rw [evalBMCodeBounded_eq, hmono, Option.getD_some]
                cases ver x g (fstWord (b :: bs)) <;> rfl
              have hlen_eq : (unaryLe (fstWord (b :: bs)) (evalBMCodeBounded wlC wlD (encBMProg wlProg) x) &&
                  unaryLe (evalBMCodeBounded wlC wlD (encBMProg wlProg) x) (fstWord (b :: bs))) =
                  decide ((fstWord (b :: bs)).length = witLen x.length) := by
                rw [hlenW_eq, unaryLe_eq, unaryLe_eq, List.length_replicate]
                rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
              have hstep : amZipStep verProg verC verD wlProg wlC wlD true
                  (pairWord (pairWord (encodeWordList (g :: gs')) (b :: bs)) (pairWord (pairWord tot hits) okFlag)) x =
                  pairWord (pairWord (encodeWordList gs') (sndWord (b :: bs)))
                    (pairWord (pairWord (true :: tot) (if decide ((fstWord (b :: bs)).length = witLen x.length) &&
                      ver x g (fstWord (b :: bs)) then true :: hits else hits)) okFlag) := by
                dsimp only [amZipStep]
                simp only [fstWord_pairWord, sndWord_pairWord, hg_empty, List.isEmpty_cons,
                  Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                rw [encodeWordList, fstWord_pairWord, sndWord_pairWord, hlen_eq, hver_eq]
              rw [hstep]
              have hsnd_lt : (sndWord (b :: bs)).length < (b :: bs).length := sndWord_lt_length (by simp)
              have ih' := ih gs' (sndWord (b :: bs)) (true :: tot)
                (if decide ((fstWord (b :: bs)).length = witLen x.length) && ver x g (fstWord (b :: bs))
                  then true :: hits else hits) okFlag (by simp at hlen hsnd_lt ⊢; omega)
              rw [hws_eq]
              refine ⟨fun heq => ?_, fun hne => ih'.2 (by simp at hne; exact hne)⟩
              have heq' : gs'.length = (decodeWordList (sndWord (b :: bs))).length := by
                simp only [List.length_cons] at heq; omega
              obtain ⟨h1, h2, h3⟩ := ih'.1 heq'
              refine ⟨h1, by rw [h2]; simp only [List.length_cons]; omega, ?_⟩
              simp only [List.zip_cons_cons, List.filter_cons, h3]
              cases decide ((fstWord (b :: bs)).length = witLen x.length) && ver x g (fstWord (b :: bs)) with
              | false => simp
              | true => simp only [↓reduceIte, List.length_cons]; omega

/-- **Re-Anchored `CT '23` Superfast `T^{1 + ε}` Derandomization of `MA`, `AM`, and `prBPP`
(`clocked_ct23_superfast_ma_am_derand`):**
Under `ClockedCT23SuperfastBootstrap` and `AlmostAllInputsHard evalRecon f`:
1. Every `ClockedMAProtocolBM P` collapses above `n₀` to a physical `ClockedNPDerandVer P M.witLen`
   (`BMPolyTimeBoolFn2`) with `(simTime T n)^epsDen ≤ overheadC^epsDen * (T n)^(epsDen + epsNum)`.
2. Every `ClockedAMProtocolBM P` collapses above `n₀` to a physical `ClockedAMDerandVer P M.witLen`
   (`BMPolyTimeFn` over `encodeWordList`) with the same superfast power bound.
3. Every `ClockedPromiseBPPVerifier P` collapses above `n₀` to a physical `BMDecidableInP` decider
   with the same superfast power bound. -/
theorem clocked_ct23_superfast_ma_am_derand
    {evalRecon : Nat → Word → Option Bool} {f : Word → Bool} {epsNum epsDen : Nat}
    (boot : ClockedCT23SuperfastBootstrap evalRecon f epsNum epsDen)
    (hAA : AlmostAllInputsHard evalRecon f) :
    (∀ {P : PromiseProblem} (M : ClockedMAProtocolBM P),
      ∃ _N : ClockedNPDerandVer P M.witLen,
        ∀ n : Nat, 1 ≤ M.timeBound n →
          (boot.simTime M.timeBound n) ^ epsDen ≤
            boot.overheadC ^ epsDen * (M.timeBound n) ^ (epsDen + epsNum)) ∧
    (∀ {P : PromiseProblem} (M : ClockedAMProtocolBM P),
      let amPred : Word → Word → Bool := fun x r =>
        (wordsOfLen (M.witLen x.length)).any (fun w => M.ver x r w)
      ∃ _A : ClockedAMDerandVer P M.witLen (fun x => ((boot.genFor amPred M.coinLen).gen x).length),
        ∀ n : Nat, 1 ≤ M.timeBound n →
          (boot.simTime M.timeBound n) ^ epsDen ≤
            boot.overheadC ^ epsDen * (M.timeBound n) ^ (epsDen + epsNum)) ∧
    (∀ {P : PromiseProblem} (V : ClockedPromiseBPPVerifier P) (timeBound : Nat → Nat),
      (∃ (n₀ : Nat) (D : Word → Bool), BMDecidableInP D ∧
        ∀ x : Word, n₀ ≤ x.length →
          TPRGFoolsInstance (boot.genFor V.ver V.randLen).toLegacy V.ver x ∧
          (P.yes x → D x = true) ∧ (P.no x → D x = false)) ∧
      (∀ n : Nat, 1 ≤ timeBound n →
        (boot.simTime timeBound n) ^ epsDen ≤
          boot.overheadC ^ epsDen * (timeBound n) ^ (epsDen + epsNum))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro P M
    obtain ⟨wc⟩ := M.coinLen_bm; obtain ⟨wv⟩ := M.ver_bm
    let packVer : Word → Word → Bool := fun xw r =>
      M.ver (fstWord xw) (sndWord xw) (r.take (M.coinLen (fstWord xw).length))
    have hpackCore : CorePolyTimeFn (fun u => [packVer (fstWord u) (sndWord u)]) := by
      have hxw := core_fst; have hr := core_snd
      have hx := core_fst_of hxw; have hw := core_snd_of hxw
      have hcLen : CorePolyTimeFn (fun u =>
          evalBMCodeBounded wc.coeff wc.deg (encBMProg wc.prog) (fstWord (fstWord u))) :=
        (core_evalBMCodeBounded (core_const (encBMProg wc.prog)) hx
          (core_const (List.replicate wc.coeff true)) wc.deg).of_eq fun _ => by simp
      have hTake := core_fst_of (core_splitChunkW hcLen hr)
      have hv : CorePolyTimeFn (fun u => evalBMCodeBounded wv.coeff wv.deg (encBMProg wv.prog)
          (pairWord (fstWord (fstWord u)) (pairWord (sndWord (fstWord u))
            (fstWord (splitChunkW
              (evalBMCodeBounded wc.coeff wc.deg (encBMProg wc.prog) (fstWord (fstWord u)))
              (sndWord u)))))) :=
        (core_evalBMCodeBounded (core_const (encBMProg wv.prog))
          (core_pair hx (core_pair hw hTake)) (core_const (List.replicate wv.coeff true)) wv.deg).of_eq
          fun _ => by simp
      refine (core_eq hv (core_const [true])).of_eq fun u => ?_
      have hc_eq : evalBMCodeBounded wc.coeff wc.deg (encBMProg wc.prog) (fstWord (fstWord u)) =
          List.replicate (M.coinLen (fstWord (fstWord u)).length) true := by
        have hmono := evalTransducer_mono_fuel (Nat.mul_le_mul_right _ (Nat.le_succ wc.coeff))
          (wc.spec (fstWord (fstWord u)))
        rw [evalBMCodeBounded_eq, hmono, Option.getD_some]
      have htake_eq : fstWord (splitChunkW (evalBMCodeBounded wc.coeff wc.deg (encBMProg wc.prog) (fstWord (fstWord u)))
          (sndWord u)) = (sndWord u).take (M.coinLen (fstWord (fstWord u)).length) := by
        rw [hc_eq, splitChunkW_eq, fstWord_pairWord, List.length_replicate]
      have harg_eq := wv.spec (pairWord (fstWord (fstWord u)) (pairWord (sndWord (fstWord u))
        ((sndWord u).take (M.coinLen (fstWord (fstWord u)).length))))
      simp only [fstWord_pairWord, sndWord_pairWord] at harg_eq
      have hmonoV := evalTransducer_mono_fuel (Nat.mul_le_mul_right _ (Nat.le_succ wv.coeff)) harg_eq
      dsimp only [packVer]; rw [htake_eq, evalBMCodeBounded_eq, hmonoV, Option.getD_some]
      cases M.ver (fstWord (fstWord u)) (sndWord (fstWord u))
        ((sndWord u).take (M.coinLen (fstWord (fstWord u)).length)) <;> rfl
    obtain ⟨wp⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hpackCore
    let packCoin : Nat → Nat := PNP.CTW23DerandomizationVsRefutationCore.maxCoinLen M.coinLen
    let Gpack := boot.genFor packVer packCoin
    obtain ⟨wg⟩ := Gpack.gen_bm
    let verNP : Word → Word → Bool := fun x w =>
      decide ((Gpack.gen (pairWord x w)).length ≤
        2 * ((Gpack.gen (pairWord x w)).filter (packVer (pairWord x w))).length)
    have hMajCore := core_comp (core_countListMaj ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr ⟨wg⟩)
      wp.prog wp.coeff wp.deg) (core_pair core_fst core_snd)
    have hverNP_bm : BMPolyTimeBoolFn2 verNP := (corePolyTimeFn_iff_bmPolyTimeFn _).mp <| hMajCore.of_eq fun z => by
      have hspec := countListMaj_spec wp.prog wp.coeff wp.deg packVer
        (fun u r => by simpa [fstWord_pairWord, sndWord_pairWord] using wp.spec (pairWord u r))
        Gpack (pairWord (fstWord z) (sndWord z))
      dsimp only [Function.comp_def, verNP]
      exact congrArg (fun b => [b]) hspec
    obtain ⟨m₀, hm₀⟩ := hAA (boot.reconIdx packVer packCoin)
    have hspec_m0 : ∀ x : Word, m₀ ≤ x.length →
        (P.yes x → ∃ w : Word, w.length = M.witLen x.length ∧ verNP x w = true) ∧
        (P.no x → ∀ w : Word, w.length = M.witLen x.length → verNP x w = false) := by
      intro x hx
      have hPairFool : ∀ w : Word, TPRGFoolsInstance Gpack.toLegacy packVer (pairWord x w) := fun w => by
        by_contra hfail
        have hlen : m₀ ≤ (pairWord x w).length := by rw [pairWord_length]; omega
        exact hm₀ (pairWord x w) hlen (boot.reconstruct_of_fail packVer packCoin (pairWord x w) hfail)
      have hMaj : ∀ w : Word,
          (2 * 2 ^ (M.coinLen x.length) ≤ 3 * ((wordsOfLen (M.coinLen x.length)).filter (M.ver x w)).length →
            verNP x w = true) ∧
          (3 * ((wordsOfLen (M.coinLen x.length)).filter (M.ver x w)).length ≤ 2 ^ (M.coinLen x.length) →
            verNP x w = false) := by
        intro w
        have hk_le : M.coinLen x.length ≤ packCoin (pairWord x w).length :=
          PNP.CTW23DerandomizationVsRefutationCore.le_maxCoinLen (by rw [pairWord_length]; omega)
        have hsum : M.coinLen x.length + (packCoin (pairWord x w).length - M.coinLen x.length) =
            packCoin (pairWord x w).length := Nat.add_sub_of_le hk_le
        have hflt : (wordsOfLen (packCoin (pairWord x w).length)).filter (packVer (pairWord x w)) =
            (wordsOfLen (M.coinLen x.length +
              (packCoin (pairWord x w).length - M.coinLen x.length))).filter
                (fun r => M.ver x w (r.take (M.coinLen x.length))) := by
          rw [hsum]; apply List.filter_congr; intro r _
          simp only [packVer, fstWord_pairWord, sndWord_pairWord]
        have hcnt : ((wordsOfLen (packCoin (pairWord x w).length)).filter (packVer (pairWord x w))).length =
            2 ^ (packCoin (pairWord x w).length - M.coinLen x.length) *
              ((wordsOfLen (M.coinLen x.length)).filter (M.ver x w)).length := by
          rw [hflt, PNP.CTW23DerandomizationVsRefutationCore.wordsOfLen_take_count]
        set xw := pairWord x w; set m := packCoin xw.length; set k := M.coinLen x.length
        set len := (Gpack.gen xw).length; set hits := ((Gpack.gen xw).filter (packVer xw)).length
        set uhits := ((wordsOfLen m).filter (packVer xw)).length
        have hfool := hPairFool w
        unfold TPRGFoolsInstance at hfool; dsimp only [ClockedTargetedPRG.toLegacy] at hfool
        change 6 * (if uhits * len ≤ hits * 2 ^ m then hits * 2 ^ m - uhits * len
          else uhits * len - hits * 2 ^ m) < len * 2 ^ m at hfool
        have hpow_split : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel hk_le]
        have hposLen : 1 ≤ len := Gpack.nonempty xw; have hposPow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        constructor
        · intro hy
          have hy_m : 2 * 2 ^ m ≤ 3 * uhits := by
            rw [hcnt, hpow_split]; have h0 := Nat.mul_le_mul_left (2 ^ (m - k)) hy; linarith
          have hmul : 2 * (len * 2 ^ m) ≤ 3 * (uhits * len) := by
            have h0 := Nat.mul_le_mul_right len hy_m; linarith
          have hgt : len * 2 ^ m < 2 * (hits * 2 ^ m) := by
            by_cases hcmp : uhits * len ≤ hits * 2 ^ m
            · have hsub : 6 * (hits * 2 ^ m - uhits * len) < len * 2 ^ m := by simpa [hcmp] using hfool
              omega
            · have hsub : 6 * (uhits * len - hits * 2 ^ m) < len * 2 ^ m := by simpa [hcmp] using hfool
              omega
          have hle : len ≤ 2 * hits := by
            by_contra hlt
            have h1 : 2 * hits < len := Nat.lt_of_not_ge hlt
            have h2 : 2 * (hits * 2 ^ m) < len * 2 ^ m := by
              simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right h1 hposPow
            omega
          exact decide_eq_true hle
        · intro hn
          have hn_m : 3 * uhits ≤ 2 ^ m := by
            rw [hcnt, hpow_split]; have h0 := Nat.mul_le_mul_left (2 ^ (m - k)) hn; linarith
          have hmul : 3 * (uhits * len) ≤ len * 2 ^ m := by
            have h0 := Nat.mul_le_mul_right len hn_m; linarith
          have hlt : 2 * (hits * 2 ^ m) < len * 2 ^ m := by
            by_cases hcmp : uhits * len ≤ hits * 2 ^ m
            · have hsub : 6 * (hits * 2 ^ m - uhits * len) < len * 2 ^ m := by simpa [hcmp] using hfool
              omega
            · have hsub : 6 * (uhits * len - hits * 2 ^ m) < len * 2 ^ m := by simpa [hcmp] using hfool
              omega
          have hnot : ¬ (len ≤ 2 * hits) := fun hle => by
            have h1 : len * 2 ^ m ≤ 2 * (hits * 2 ^ m) := by
              simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (2 ^ m) hle
            omega
          exact decide_eq_false hnot
      constructor
      · intro hy; obtain ⟨w, hw_len, hw_acc⟩ := M.complete x hy; exact ⟨w, hw_len, (hMaj w).1 hw_acc⟩
      · intro hn w hw_len; exact (hMaj w).2 (M.sound x hn w hw_len)
    exact ⟨⟨verNP, hverNP_bm, m₀, fun x hx => (hspec_m0 x hx).1, fun x hx => (hspec_m0 x hx).2⟩,
      fun n hn => boot.superfast_bound M.timeBound n hn⟩
  · intro P M
    dsimp only
    let amPred : Word → Word → Bool := fun x r => (wordsOfLen (M.witLen x.length)).any (fun w => M.ver x r w)
    let Gam := boot.genFor amPred M.coinLen
    obtain ⟨wg⟩ := Gam.gen_bm; obtain ⟨wl⟩ := M.witLen_bm; obtain ⟨wv⟩ := M.ver_bm
    let pairCount : Word → List Word → Nat := fun x ws =>
      ((Gam.gen x).zip ws).filter (fun rw => decide (rw.2.length = M.witLen x.length) && M.ver x rw.1 rw.2) |>.length
    let amVer : Word → List Word → Bool := fun x ws =>
      decide (ws.length = (Gam.gen x).length ∧ (Gam.gen x).length ≤ 2 * pairCount x ws)
    have hamStepCore : CorePolyTimeFn (fun p =>
        amZipStep wv.prog wv.coeff wv.deg wl.prog wl.coeff wl.deg
          ((fstWord p).headD false) (fstWord (sndWord p)) (fstWord (sndWord (sndWord p)))) := by
      have hst := core_fst_of core_snd; have hx := core_fst_of (core_snd_of core_snd)
      have hremPair := core_fst_of hst; have hstatPair := core_snd_of hst
      have hremG := core_fst_of hremPair; have hremW := core_snd_of hremPair
      have hcounts := core_fst_of hstatPair; have hokFlag := core_snd_of hstatPair
      have htot := core_fst_of hcounts; have hhits := core_snd_of hcounts
      have hbothEmpty := core_and_bool (core_isNil_of hremG) (core_isNil_of hremW)
      have heitherEmpty := core_orW (core_isNil_of hremG) (core_isNil_of hremW)
      have hr := core_fst_of hremG; have hw := core_fst_of hremW
      have hlenW : CorePolyTimeFn (fun p =>
          evalBMCodeBounded wl.coeff wl.deg (encBMProg wl.prog) (fstWord (sndWord (sndWord p)))) :=
        (core_evalBMCodeBounded (core_const (encBMProg wl.prog)) hx
          (core_const (List.replicate wl.coeff true)) wl.deg).of_eq fun _ => by simp
      have hlenOk := core_and_bool (core_unaryLe hw hlenW) (core_unaryLe hlenW hw)
      have hverOut : CorePolyTimeFn (fun p => evalBMCodeBounded wv.coeff wv.deg (encBMProg wv.prog)
          (pairWord (fstWord (sndWord (sndWord p))) (pairWord (fstWord (fstWord (fstWord (fstWord (sndWord p)))))
            (fstWord (sndWord (fstWord (fstWord (sndWord p)))))))) :=
        (core_evalBMCodeBounded (core_const (encBMProg wv.prog))
          (core_pair hx (core_pair hr hw)) (core_const (List.replicate wv.coeff true)) wv.deg).of_eq
          fun _ => by simp
      have hverOk := core_eq hverOut (core_const [true])
      have hgood := core_and_bool hlenOk hverOk
      have hfailBranch := core_pair (core_const (pairWord [] [])) (core_pair (core_pair htot hhits) (core_const []))
      have hstepBranch := core_pair (core_pair (core_snd_of hremG) (core_snd_of hremW))
        (core_pair (core_pair (core_consBit_of htot true) (core_ite_bool hgood (core_consBit_of hhits true) hhits))
          hokFlag)
      refine (core_ite_bool hbothEmpty hst (core_ite_bool heitherEmpty hfailBranch hstepBranch)).of_eq fun p => by
        dsimp only [amZipStep]
    let Inv : Word → Word → Prop := fun u st =>
      ∃ remG remW tot hits okFlag : Word,
        st = pairWord (pairWord remG remW) (pairWord (pairWord tot hits) okFlag) ∧
        remG.length + tot.length ≤ (fstWord (sndWord u)).length ∧
        remW.length ≤ (sndWord (sndWord u)).length ∧
        hits.length ≤ tot.length ∧ okFlag.length ≤ 1
    have hgCore : CorePolyTimeFn (fun z => encodeWordList (Gam.gen (fstWord z))) :=
      core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr ⟨wg⟩) core_fst
    have hloop : CorePolyTimeFn (fun z =>
        ((encodeWordList (Gam.gen (fstWord z))) ++ sndWord z).foldl
          (fun st b => amZipStep wv.prog wv.coeff wv.deg wl.prog wl.coeff wl.deg b st (fstWord z))
          (pairWord (pairWord (encodeWordList (Gam.gen (fstWord z))) (sndWord z))
            (pairWord (pairWord [] []) [true]))) :=
      (core_comp (core_loopBits_bounded
        (stepFn := fun b st u => amZipStep wv.prog wv.coeff wv.deg wl.prog wl.coeff wl.deg b st (fstWord u))
        (core_append (core_fst_of core_snd) (core_snd_of core_snd))
        (core_pair (core_pair (core_fst_of core_snd) (core_snd_of core_snd))
          (core_const (pairWord (pairWord [] []) [true])))
        hamStepCore Inv 9 1
        (fun _ => ⟨_, _, [], [], [true], rfl, by simp, le_rfl, le_rfl, le_rfl⟩)
        (fun u _ st ⟨remG, remW, tot, hits, okFlag, hst, hrg, hrw, hhits, hok⟩ => by
          subst hst
          have h1 := fstWord_length_le (sndWord u)
          have h2 := sndWord_length_le (sndWord u)
          have h3 := sndWord_length_le u
          have hlen_st : (pairWord (pairWord remG remW) (pairWord (pairWord tot hits) okFlag)).length ≤
              9 * (u.length + 1) ^ 1 := by
            rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length, pow_one]
            omega
          refine ⟨hlen_st, ?_⟩
          dsimp only [amZipStep]; simp only [fstWord_pairWord, sndWord_pairWord]
          by_cases hb : remG.isEmpty && remW.isEmpty
          · simp only [hb, ↓reduceIte]; exact ⟨remG, remW, tot, hits, okFlag, rfl, hrg, hrw, hhits, hok⟩
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            by_cases he : remG.isEmpty || remW.isEmpty
            · simp only [he, ↓reduceIte]
              exact ⟨[], [], tot, hits, [], rfl, by simp only [List.length_nil, Nat.zero_add]; omega,
                Nat.zero_le _, hhits, Nat.zero_le _⟩
            · simp only [he, Bool.false_eq_true, ↓reduceIte]
              have hrg_ne : remG ≠ [] := fun hnil => by simp [hnil] at he
              have hrw_ne : remW ≠ [] := fun hnil => by simp [hnil] at he
              have hrg_lt := sndWord_lt_length hrg_ne
              have hrw_lt := sndWord_lt_length hrw_ne
              refine ⟨sndWord remG, sndWord remW, true :: tot, _, okFlag, rfl,
                by simp only [List.length_cons]; omega, by omega, ?_, hok⟩
              split_ifs <;> simp only [List.length_cons] <;> omega))
        (core_pair core_fst (core_pair hgCore core_snd))).of_eq fun _ => by
          simp only [fstWord_pairWord, sndWord_pairWord]
    have hstat := core_snd_of hloop
    have hcounts := core_fst_of hstat; have hokF := core_snd_of hstat
    have htotF := core_fst_of hcounts; have hhitsF := core_snd_of hcounts
    have hamCore : CorePolyTimeFn (fun z => [amVer (fstWord z) (decodeWordList (sndWord z))]) := by
      refine (core_and_bool (core_notW (core_isNil_of hokF))
        (core_unaryLe htotF (core_append hhitsF hhitsF))).of_eq fun z => ?_
      dsimp only [amVer]
      set enc := encodeWordList (Gam.gen (fstWord z))
      have hfold_eq : (enc ++ sndWord z).foldl
          (fun st b => amZipStep wv.prog wv.coeff wv.deg wl.prog wl.coeff wl.deg b st (fstWord z))
          (pairWord (pairWord enc (sndWord z)) (pairWord (pairWord [] []) [true])) =
          (List.replicate (enc.length + (sndWord z).length) true).foldl
            (fun st b => amZipStep wv.prog wv.coeff wv.deg wl.prog wl.coeff wl.deg b st (fstWord z))
            (pairWord (pairWord enc (sndWord z)) (pairWord (pairWord [] []) [true])) := by
        have hgen : ∀ (xs : Word) (k : Nat) (st : Word), xs.length = k →
            xs.foldl (fun s b => amZipStep wv.prog wv.coeff wv.deg wl.prog wl.coeff wl.deg b s (fstWord z)) st =
            (List.replicate k true).foldl
              (fun s b => amZipStep wv.prog wv.coeff wv.deg wl.prog wl.coeff wl.deg b s (fstWord z)) st := by
          intro xs; induction xs with
          | nil => intro k st hk; subst hk; rfl
          | cons b bs ih =>
              intro k st hk; cases k with
              | zero => simp at hk
              | succ k' => simp only [List.length_cons] at hk; simp only [List.foldl_cons, List.replicate_succ]
                           exact ih k' _ (by omega)
        exact hgen (enc ++ sndWord z) (enc.length + (sndWord z).length) _ (List.length_append)
      rw [hfold_eq]
      have hspec := foldl_amZipStep_spec wv.prog wv.coeff wv.deg M.ver
        (fun x r w => by simpa [fstWord_pairWord, sndWord_pairWord] using wv.spec (pairWord x (pairWord r w)))
        wl.prog wl.coeff wl.deg M.witLen
        (fun x => by simpa using wl.spec x) (fstWord z)
        (enc.length + (sndWord z).length) (Gam.gen (fstWord z)) (sndWord z) [] [] [true]
        (Nat.add_le_add_right (length_le_encodeWordList _) _)
      dsimp only at hspec
      by_cases hlen : (Gam.gen (fstWord z)).length = (decodeWordList (sndWord z)).length
      · obtain ⟨hok, htot, hhits⟩ := hspec.1 hlen
        rw [unaryLe_eq, List.length_append, hok, htot, hhits]
        simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.length_nil, Nat.zero_add,
          Nat.two_mul, pairCount, hlen, true_and]
      · have hne : (decodeWordList (sndWord z)).length ≠ (Gam.gen (fstWord z)).length := Ne.symm hlen
        rw [hspec.2 hlen]
        simp only [Bool.false_and]
        exact congrArg (fun b => [b]) (decide_eq_false (fun h => hne h.1)).symm
    obtain ⟨wAM⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hamCore
    obtain ⟨n₀, hn₀⟩ := hAA (boot.reconIdx amPred M.coinLen)
    have hcomplete : ∀ x : Word, n₀ ≤ x.length → P.yes x →
        ∃ ws : List Word, ws.length = (Gam.gen x).length ∧
          (∀ w ∈ ws, w.length = M.witLen x.length) ∧ amVer x ws = true := by
      intro x hx hyes
      have hFool : TPRGFoolsInstance Gam.toLegacy amPred x := by
        by_contra hfail; exact hn₀ x hx (boot.reconstruct_of_fail amPred M.coinLen x hfail)
      unfold TPRGFoolsInstance at hFool; dsimp only [ClockedTargetedPRG.toLegacy] at hFool
      set m := M.coinLen x.length; set len := (Gam.gen x).length
      set hits := ((Gam.gen x).filter (amPred x)).length
      set uhits := ((wordsOfLen m).filter (amPred x)).length
      have hposLen : 1 ≤ len := Gam.nonempty x; have hposPow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hd := M.complete x hyes
      have hmul : 2 * (len * 2 ^ m) ≤ 3 * (uhits * len) := by
        have h0 := Nat.mul_le_mul_right len hd; linarith
      have hgt : len * 2 ^ m < 2 * (hits * 2 ^ m) := by
        by_cases hcmp : uhits * len ≤ hits * 2 ^ m
        · have hsub : 6 * (hits * 2 ^ m - uhits * len) < len * 2 ^ m := by simpa [hcmp] using hFool
          omega
        · have hsub : 6 * (uhits * len - hits * 2 ^ m) < len * 2 ^ m := by simpa [hcmp] using hFool
          omega
      have hle : len ≤ 2 * hits := by
        by_contra hlt
        have h1 : 2 * hits < len := Nat.lt_of_not_ge hlt
        have h2 : 2 * (hits * 2 ^ m) < len * 2 ^ m := by
          simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right h1 hposPow
        omega
      let pickW : Word → Word := fun r =>
        ((wordsOfLen (M.witLen x.length)).find? (fun w => M.ver x r w)).getD
          (List.replicate (M.witLen x.length) false)
      let ws := (Gam.gen x).map pickW
      have hws_len : ws.length = len := by simp [ws, len]
      have hws_mem : ∀ w ∈ ws, w.length = M.witLen x.length := by
        intro w hw; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw; dsimp only [pickW]
        cases hf : (wordsOfLen (M.witLen x.length)).find? (fun w => M.ver x r w) with
        | none => simp [List.length_replicate]
        | some w0 => exact (mem_wordsOfLen_iff _ _).mp (List.mem_of_find?_eq_some hf)
      have hpc_ge : hits ≤ pairCount x ws := by
        dsimp only [pairCount, hits, ws]; clear hle hgt hmul hd hFool
        induction (Gam.gen x) with
        | nil => exact Nat.le_refl 0
        | cons r rs ih =>
            simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
            cases hpred : amPred x r with
            | false => cases decide ((pickW r).length = M.witLen x.length) && M.ver x r (pickW r) <;> simp <;> omega
            | true =>
                obtain ⟨w0, hw0_mem, hw0_ok⟩ := List.any_eq_true.mp hpred
                have hne : (wordsOfLen (M.witLen x.length)).find? (fun w => M.ver x r w) ≠ none := by
                  intro hn; have hf := List.find?_eq_none.mp hn w0 hw0_mem; rw [hw0_ok] at hf; exact hf rfl
                obtain ⟨w1, hf⟩ := Option.ne_none_iff_exists'.mp hne
                have hw1_len := (mem_wordsOfLen_iff _ _).mp (List.mem_of_find?_eq_some hf)
                have hw1_ver := List.find?_some hf
                have hpick_ok : (decide ((r, pickW r).2.length = M.witLen x.length) &&
                    M.ver x (r, pickW r).1 (r, pickW r).2) = true := by simp [pickW, hf, hw1_len, hw1_ver]
                rw [hpick_ok]; simp only [↓reduceIte, List.length_cons]; omega
      exact ⟨ws, hws_len, hws_mem, decide_eq_true ⟨hws_len, by omega⟩⟩
    have hsound : ∀ x : Word, n₀ ≤ x.length → P.no x → ∀ ws : List Word, amVer x ws = false := by
      intro x hx hno ws
      have hFool : TPRGFoolsInstance Gam.toLegacy amPred x := by
        by_contra hfail; exact hn₀ x hx (boot.reconstruct_of_fail amPred M.coinLen x hfail)
      unfold TPRGFoolsInstance at hFool; dsimp only [ClockedTargetedPRG.toLegacy] at hFool
      set m := M.coinLen x.length; set len := (Gam.gen x).length
      set hits := ((Gam.gen x).filter (amPred x)).length
      set uhits := ((wordsOfLen m).filter (amPred x)).length
      have hposLen : 1 ≤ len := Gam.nonempty x; have hposPow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hs := M.sound x hno
      have hmul : 3 * (uhits * len) ≤ len * 2 ^ m := by
        have h0 := Nat.mul_le_mul_right len hs; linarith
      have hlt : 2 * (hits * 2 ^ m) < len * 2 ^ m := by
        by_cases hcmp : uhits * len ≤ hits * 2 ^ m
        · have hsub : 6 * (hits * 2 ^ m - uhits * len) < len * 2 ^ m := by simpa [hcmp] using hFool
          omega
        · have hsub : 6 * (uhits * len - hits * 2 ^ m) < len * 2 ^ m := by simpa [hcmp] using hFool
          omega
      have hnot : ¬ (len ≤ 2 * hits) := fun hle => by
        have h1 : len * 2 ^ m ≤ 2 * (hits * 2 ^ m) := by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (2 ^ m) hle
        omega
      have hpc_le : pairCount x ws ≤ hits := by
        dsimp only [pairCount, hits]; clear hnot hlt hmul hs hFool
        induction (Gam.gen x) generalizing ws with
        | nil => simp
        | cons r rs ih =>
            cases ws with
            | nil => simp
            | cons w ws' =>
                simp only [List.zip_cons_cons, List.filter_cons]; have ih' := ih ws'
                cases hok : decide (w.length = M.witLen x.length) && M.ver x r w with
                | true =>
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                    have hpred : amPred x r = true :=
                      List.any_eq_true.mpr ⟨w, (mem_wordsOfLen_iff _ _).mpr hok.1, hok.2⟩
                    simp only [↓reduceIte, List.length_cons, hpred]; omega
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases amPred x r <;> simp <;> omega
      apply decide_eq_false; intro ⟨_, hle⟩; omega
    exact ⟨⟨amVer, ⟨wAM⟩, n₀, hcomplete, hsound⟩, fun n hn => boot.superfast_bound M.timeBound n hn⟩
  · intro P V timeBound
    let G := boot.genFor V.ver V.randLen
    obtain ⟨wg⟩ := G.gen_bm; obtain ⟨wv⟩ := V.ver_bm
    let D : Word → Bool := fun x => decide ((G.gen x).length ≤ 2 * ((G.gen x).filter (V.ver x)).length)
    have hDCore : CorePolyTimeFn (fun x => [D x]) :=
      (core_countListMaj ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr ⟨wg⟩) wv.prog wv.coeff wv.deg).of_eq fun x => by
        have hspec := countListMaj_spec wv.prog wv.coeff wv.deg V.ver
          (fun u r => by simpa [fstWord_pairWord, sndWord_pairWord] using wv.spec (pairWord u r)) G x
        exact congrArg (fun b => [b]) hspec
    have hDBM : BMDecidableInP D :=
      bmPolyTimeFn_bool_to_BMDecidableInP ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hDCore)
    obtain ⟨n₀, hn₀⟩ := hAA (boot.reconIdx V.ver V.randLen)
    refine ⟨⟨n₀, D, hDBM, fun x hx => ?_⟩, fun n hn => boot.superfast_bound timeBound n hn⟩
    have hf : TPRGFoolsInstance G.toLegacy V.ver x := by
      by_contra hfail; exact hn₀ x hx (boot.reconstruct_of_fail V.ver V.randLen x hfail)
    exact ⟨hf, tprg_derandomizes_promise_bpp V.toLegacy G.toLegacy x hf⟩

end ReAnchoredTheorems

end PNP.ClockedCT21CTW23TargetedDerandRepairCore

