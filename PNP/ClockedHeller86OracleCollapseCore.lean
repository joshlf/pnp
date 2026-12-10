/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedHeller86BPPExpRepairCore

/-!
# Clocked Heller (1986) Relativized Inclusions & Priority-Freezing Collapse Oracle

This module completes the step-charged `OracleTapeMachine` repair of Heller (1986)
(`https://doi.org/10.1016/s0019-9958(86)80012-2`), establishing:
- Complete relativizing inclusions `P^A ⊆ NP^A ∩ co-NP^A ∩ BPP^A`, `NP^A ⊆ Σ_2^{P,A}`,
  `EXP^A ⊆ NEXP^A`, `Σ_2^{P,A} ⊆ EXP^A`, `BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A} ⊆ EXP^A`;
- Construction of `clockedHellerOracle` and the simultaneous exponential collapse and
  separation `clocked_heller86_oracle_bpp_eq_nexp`.
-/

set_option autoImplicit false

namespace PNP.ClockedHeller86OracleCollapseCore

open PNP.Heller86
open PNP.OracleTapeMachine
open PNP.ClockedAlternationCore hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.ClockedBFNWPublishableProofsRepairCore
open PNP.ConsFreePrograms hiding Word
open PNP.ClockedHeller86BPPExpRepairCore hiding Word

/-- Binary word (`List Bool`) shared across clocked Heller (1986) oracle classes. -/
abbrev Word := List Bool

/-! ## Section 2: Complete Relativized Heller (1986) Inclusions & Collapse Oracle -/

section ClockedHeller86

private theorem local_otmStepHead (p : OracleTapeMachine.Program) :
    CorePolyTimeFn
      (fun pkt => otmStepW p (fun flag _ => flag.headD false) [pkt.headD false] (sndWord pkt.tail)) :=
  have hO' : CorePolyTimeFn (fun z => [(fun flag _ : Word => flag.headD false) (fstWord z) (sndWord z)]) :=
    (core_ite core_fst (core_const [true]) (core_const [false])).of_eq fun z => by
      rcases fstWord z with _ | ⟨_ | _, _⟩ <;> simp
  have hflag : CorePolyTimeFn (fun pkt : Word => [pkt.headD false]) :=
    (core_ite core_id (core_const [true]) (core_const [false])).of_eq fun pkt => by
      cases pkt with | nil => rfl | cons b _ => cases b <;> rfl
  core_comp (core_otmStepW_local p hO') (core_pair hflag (core_snd_of (core_tailW_of core_id)))

private theorem otmSimPairFstPoly (p : OracleTapeMachine.Program) (ct₀ kt₀ : Nat) :
    ∃ (q : OracleTapeMachine.Program) (ct kt : Nat),
      ∀ (A : Heller86.Oracle) (x w : Word) (b : Bool),
        OracleTapeMachine.evaluate p A x (otmPolyFuel ct₀ kt₀ x.length) = some b →
        OracleTapeMachine.evaluate q A (pairWord x w) (otmPolyFuel ct kt (x.length + w.length)) = some b := by
  let fuelU (inp : Word) := List.replicate (otmPolyFuel ct₀ kt₀ (fstWord inp).length) true
  let initOTM (inp : Word) := encOTMCfg (OracleTapeMachine.initial (fstWord inp))
  let fInit (inp : Word) := let cnt := fuelU inp; let cfg := initOTM inp
    if cnt.isEmpty then pairWord (if otmHaltedTrueW p cfg then [true] else []) (pairWord [] [])
    else pairWord [false] (pairWord (if otmIsQueryW p cfg then otmQueryWordW cfg else []) (pairWord cnt cfg))
  let fStep (pkt : Word) :=
    let cfg1 := otmStepW p (fun flag _ => flag.headD false) [pkt.headD false] (sndWord pkt.tail)
    let cnt1 := (fstWord pkt.tail).tail
    if cnt1.isEmpty then pairWord (if otmHaltedTrueW p cfg1 then [true] else []) (pairWord [] [])
    else pairWord [false] (pairWord (if otmIsQueryW p cfg1 then otmQueryWordW cfg1 else []) (pairWord cnt1 cfg1))
  let g := core_pair (core_polyBudget_mul ct₀ kt₀ core_fst) core_otmInitFst
  have hiH : CorePolyTimeFn (fun inp => [otmHaltedTrueW p (initOTM inp)]) :=
    core_comp (core_otmHaltedTrueW_local p) core_otmInitFst
  have hiQ : CorePolyTimeFn (fun inp => [otmIsQueryW p (initOTM inp)]) :=
    core_comp (core_otmIsQueryW p) core_otmInitFst
  have hfInit : CorePolyTimeFn fInit :=
    (core_ite (core_isNil_of (core_fst_of g))
      (core_pair (core_iteBool hiH (core_const [true]) (core_const [])) (core_const (pairWord [] [])))
      (core_pair (core_const [false]) (core_pair (core_iteBool hiQ
        (core_comp core_otmQueryWordW core_otmInitFst) (core_const [])) g))).of_eq fun inp => by
      by_cases hc : ct₀ = 0 <;> simp [fInit, initOTM, fuelU, otmPolyFuel, hc]
  let hcfg1 := local_otmStepHead p; let hcnt1 := core_tailW_of (core_fst_of (core_tailW_of core_id))
  have hsH : CorePolyTimeFn (fun pkt =>
      [otmHaltedTrueW p (otmStepW p (fun flag _ => flag.headD false) [pkt.headD false] (sndWord pkt.tail))]) :=
    core_comp (core_otmHaltedTrueW_local p) hcfg1
  have hsQ : CorePolyTimeFn (fun pkt =>
      [otmIsQueryW p (otmStepW p (fun flag _ => flag.headD false) [pkt.headD false] (sndWord pkt.tail))]) :=
    core_comp (core_otmIsQueryW p) hcfg1
  have hbT : (some true == some true) = true := rfl
  have hbF : (some false == some true) = false := rfl
  have hfStep : CorePolyTimeFn fStep :=
    (core_ite (core_isNil_of hcnt1)
      (core_pair (core_iteBool hsH (core_const [true]) (core_const [])) (core_const (pairWord [] [])))
      (core_pair (core_const [false]) (core_pair (core_iteBool hsQ
        (core_comp core_otmQueryWordW hcfg1) (core_const [])) (core_pair hcnt1 hcfg1)))).of_eq fun pkt => by
      dsimp only [fStep]; cases (fstWord pkt.tail).tail.isEmpty <;> rfl
  obtain ⟨Q, c1, d1, c2, d2, _, _, hCW⟩ := otmCoreWhile_core fInit fStep hfInit hfStep
  let K := 12 * ct₀ + 4 * p.length + 120; let D := max kt₀ 1
  refine ⟨Q, (K + 3) * ((c1 + c2 + 8020) * (K + 10) ^ (max d1 d2 + 2)) + 2, D * (max d1 d2 + 3),
    fun A x w b hEv => ?_⟩
  let n := x.length + w.length; let F := otmPolyFuel ct₀ kt₀ x.length
  let cfgAt (m : Nat) := OracleTapeMachine.run p A m (OracleTapeMachine.initial x)
  have h1n : 1 ≤ (n + 2) ^ D := Nat.one_le_pow D _ (by omega)
  have hnd : n + 2 ≤ (n + 2) ^ D := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (le_max_right kt₀ 1)
  have hF_bd : F ≤ ct₀ * (n + 2) ^ D := by
    dsimp [F, otmPolyFuel]
    exact Nat.mul_le_mul_left ct₀ (le_trans (Nat.pow_le_pow_left (by omega) kt₀)
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have hFK_bd : F ≤ K * (n + 2) ^ D := le_trans hF_bd (Nat.mul_le_mul_right _ (by dsimp [K]; omega))
  have hx_bd : x.length ≤ (n + 2) ^ D := by dsimp [n] at hnd ⊢; omega
  have hQ_bd : x.length + F + 1 ≤ K * (n + 2) ^ D := by dsimp [K]; nlinarith
  have hL_bd : 2 * F + 2 * p.length + 10 * (x.length + F) + 60 ≤ K * (n + 2) ^ D := by dsimp [K]; nlinarith
  have hInp_bd : (pairWord x w).length ≤ K * (n + 2) ^ D := by
    rw [pairWord_length]
    have h2n : 2 * x.length + w.length + 1 ≤ 2 * (n + 2) ^ D := by dsimp [n] at hnd ⊢; omega
    exact le_trans h2n (Nat.mul_le_mul_right _ (by dsimp [K]; omega))
  have hHalted_b : otmHaltedTrueW p (encOTMCfg (cfgAt F)) = b := by
    rw [otmHaltedTrueW_enc]; change (OracleTapeMachine.evaluate p A x F == some true) = b
    rw [hEv]; cases b <;> rfl
  let Qbd := x.length + F + 1; let Lbd := 2 * F + 2 * p.length + 10 * (x.length + F) + 60
  let Inv : Nat → Word → Prop := fun remN pkt => ∃ m, m + remN + 1 = F ∧
    pkt = A (if otmIsQueryW p (encOTMCfg (cfgAt m)) then otmQueryWordW (encOTMCfg (cfgAt m)) else []) ::
      pairWord (List.replicate (F - m) true) (encOTMCfg (cfgAt m))
  obtain ⟨fuel, hf, he⟩ : ∃ fuel,
      fuel ≤ (2 + c1 * ((pairWord x w).length + 10) ^ d1 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10)) +
        (F + 2) * (2 + c2 * (Lbd + 10) ^ d2 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) +
          7 * Qbd + 10) + 2 ∧
      OracleTapeMachine.evaluate Q A (pairWord x w) fuel = some b := by
    cases hFz : F with
    | zero =>
        have hI : fInit (pairWord x w) =
            pairWord (if otmHaltedTrueW p (encOTMCfg (cfgAt 0)) then [true] else []) (pairWord [] []) := by
          dsimp only [fInit, initOTM, fuelU, cfgAt, OracleTapeMachine.run]
          rw [fstWord_pairWord, show otmPolyFuel ct₀ kt₀ x.length = 0 from hFz]; rfl
        have hdone0 : OTMWhileDone b (if otmHaltedTrueW p (encOTMCfg (cfgAt 0)) then [true] else []) := by
          have hb0 : otmHaltedTrueW p (encOTMCfg (cfgAt 0)) = b := by simpa [hFz] using hHalted_b
          rw [hb0]; cases b <;> simp [OTMWhileDone]
        obtain ⟨fuel, hf, he⟩ := hCW A (pairWord x w) b 0 Qbd Lbd Inv _ [] [] (by split_ifs <;> simp) hI
          (by rw [hI, pairWord_length, pairWord_length]; split_ifs <;> simp [Lbd])
          (Or.inl hdone0) (fun _ _ ⟨_, hm, _⟩ => by omega)
        exact ⟨fuel, le_trans hf (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) 2),
          he⟩
    | succ F' =>
        have ⟨hC0, _, hQL0⟩ := otmCfgAt_prop p A x 0 F (Nat.zero_le _)
        change (encOTMCfg (cfgAt 0)).length ≤ _ at hC0
        change (otmQueryWordW (encOTMCfg (cfgAt 0))).length ≤ Qbd at hQL0
        have hI : fInit (pairWord x w) = pairWord [false]
            (pairWord (if otmIsQueryW p (encOTMCfg (cfgAt 0)) then otmQueryWordW (encOTMCfg (cfgAt 0)) else [])
              (pairWord (List.replicate (F' + 1) true) (encOTMCfg (cfgAt 0)))) := by
          dsimp only [fInit, initOTM, fuelU, cfgAt, OracleTapeMachine.run]
          rw [fstWord_pairWord, show otmPolyFuel ct₀ kt₀ x.length = F' + 1 from hFz]; rfl
        have hIL : (fInit (pairWord x w)).length ≤ Lbd := by
          rw [hI, pairWord_length, pairWord_length, pairWord_length, List.length_replicate]
          dsimp only [cfgAt] at hC0 hQL0 ⊢; dsimp only [Qbd] at hQL0; dsimp only [Lbd]
          have h0F : F' + 1 = F := hFz.symm
          split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
        have hstep : ∀ (n' : Nat) (pkt : Word), Inv n' pkt → pkt.length ≤ Lbd ∧
            ∃ tag' q' nextPkt', tag'.length ≤ 1 ∧ fStep pkt = pairWord tag' (pairWord q' nextPkt') ∧
              (fStep pkt).length ≤ Lbd ∧ OTMWhileStep b Qbd Inv A n' tag' q' nextPkt' := by
          intro n' pkt ⟨m, hm, hpkt⟩; subst hpkt
          obtain ⟨hCm, hqm_eq, hQm⟩ := otmCfgAt_prop p A x m F (by omega)
          change (encOTMCfg (cfgAt m)).length ≤ _ at hCm
          change otmQueryWordW (encOTMCfg (cfgAt m)) = _ at hqm_eq
          change (otmQueryWordW (encOTMCfg (cfgAt m))).length ≤ Qbd at hQm
          have hStepCfg : otmStepW p (fun flag _ => flag.headD false)
              [A (if otmIsQueryW p (encOTMCfg (cfgAt m)) then otmQueryWordW (encOTMCfg (cfgAt m)) else [])]
              (encOTMCfg (cfgAt m)) = encOTMCfg (cfgAt (m + 1)) := by
            rw [otmStepW_enc_of_oracle p A _ (cfgAt m) (fun hq => by simp [hq, hqm_eq, cfgAt])]
            dsimp only [cfgAt]; rw [← otm_run_add]
          have hTail : (List.replicate (F - m) true).tail = List.replicate n' true := by
            rw [show F - m = n' + 1 by omega, List.replicate_succ, List.tail_cons]
          refine ⟨by simp only [List.length_cons, pairWord_length, List.length_replicate, Lbd]
                     dsimp only [cfgAt] at hCm ⊢; omega, ?_⟩
          cases n' with
          | zero =>
              have hf0 : fStep (A (if otmIsQueryW p (encOTMCfg (cfgAt m)) then otmQueryWordW (encOTMCfg (cfgAt m))
                    else []) :: pairWord (List.replicate (F - m) true) (encOTMCfg (cfgAt m))) =
                  pairWord (if otmHaltedTrueW p (encOTMCfg (cfgAt (m + 1))) then [true] else []) (pairWord [] []) := by
                dsimp only [fStep]
                simp only [List.headD_cons, List.tail_cons, fstWord_pairWord, sndWord_pairWord, hTail]
                rw [hStepCfg]; simp
              refine ⟨_, [], [], by split_ifs <;> simp, hf0,
                by rw [hf0, pairWord_length, pairWord_length]; split_ifs <;> simp [Lbd], ?_⟩
              rw [show m + 1 = F by omega, hHalted_b]; cases b <;> simp [OTMWhileStep, OTMWhileDone]
          | succ n'' =>
              obtain ⟨hCm1, _, hQm1⟩ := otmCfgAt_prop p A x (m + 1) F (by omega)
              change (encOTMCfg (cfgAt (m + 1))).length ≤ _ at hCm1
              change (otmQueryWordW (encOTMCfg (cfgAt (m + 1)))).length ≤ Qbd at hQm1
              have hfs : fStep (A (if otmIsQueryW p (encOTMCfg (cfgAt m)) then otmQueryWordW (encOTMCfg (cfgAt m))
                    else []) :: pairWord (List.replicate (F - m) true) (encOTMCfg (cfgAt m))) =
                  pairWord [false]
                    (pairWord (if otmIsQueryW p (encOTMCfg (cfgAt (m + 1)))
                      then otmQueryWordW (encOTMCfg (cfgAt (m + 1))) else [])
                      (pairWord (List.replicate (n'' + 1) true) (encOTMCfg (cfgAt (m + 1))))) := by
                dsimp only [fStep]
                simp only [List.headD_cons, List.tail_cons, fstWord_pairWord, sndWord_pairWord, hTail]
                rw [hStepCfg]; simp [List.replicate_succ]
              refine ⟨[false],
                if otmIsQueryW p (encOTMCfg (cfgAt (m + 1))) then otmQueryWordW (encOTMCfg (cfgAt (m + 1))) else [],
                pairWord (List.replicate (n'' + 1) true) (encOTMCfg (cfgAt (m + 1))), by simp, hfs,
                by rw [hfs, pairWord_length, pairWord_length, pairWord_length, List.length_replicate]
                   dsimp only [cfgAt] at hCm1 hQm1 ⊢; dsimp only [Qbd] at hQm1; dsimp only [Lbd]
                   split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega,
                Or.inr ⟨rfl, by dsimp only [Qbd, cfgAt] at hQm1 ⊢; split_ifs; exact hQm1; exact Nat.zero_le _,
                  ⟨m + 1, by omega, by simp [show F - (m + 1) = n'' + 1 by omega]⟩⟩⟩
        obtain ⟨fuel, hf, he⟩ := hCW A (pairWord x w) b F' Qbd Lbd Inv _ _ _ (by simp) hI hIL
          (Or.inr ⟨rfl, by dsimp only [Qbd, cfgAt] at hQL0 ⊢; split_ifs; exact hQL0; exact Nat.zero_le _,
            ⟨0, by omega, by simp [hFz]⟩⟩) hstep
        exact ⟨fuel, le_trans hf (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) 2),
          he⟩
  exact otm_evaluate_mono Q A (pairWord x w)
    (le_trans hf (otmCore_le_polyFuel (by dsimp [K]; omega) hInp_bd hFK_bd hQ_bd hL_bd)) he

private theorem otmSimPairFstExp (p : OracleTapeMachine.Program) (sc₀ sd₀ : Nat) :
    ∃ (q : OracleTapeMachine.Program) (sc sd : Nat),
      ∀ (A : Heller86.Oracle) (x w : Word) (b : Bool), w.length = 1 →
        OracleTapeMachine.evaluate p A x (otmExpFuel sc₀ sd₀ x.length) = some b →
        OracleTapeMachine.evaluate q A (pairWord x w) (otmExpFuel sc sd x.length) = some b := by
  let mBitFn (inp : Word) := List.replicate (sc₀ * ((fstWord inp).length + 2) ^ sd₀) true
  let fInit (inp : Word) := let cfg := encOTMCfg (OracleTapeMachine.initial (fstWord inp))
    pairWord [false] (pairWord (if otmIsQueryW p cfg then otmQueryWordW cfg else []) (pairWord (mBitFn inp) cfg))
  let fStep (pkt : Word) :=
    let cnt := fstWord pkt.tail
    let cfg1 := otmStepW p (fun flag _ => flag.headD false) [pkt.headD false] (sndWord pkt.tail)
    if cnt.all (!·) then pairWord (if otmHaltedTrueW p cfg1 then [true] else []) (pairWord [] [])
    else pairWord [false] (pairWord (if otmIsQueryW p cfg1 then otmQueryWordW cfg1 else [])
      (pairWord (decBinWord cnt) cfg1))
  have hiQ : CorePolyTimeFn
      (fun inp => [otmIsQueryW p (encOTMCfg (OracleTapeMachine.initial (fstWord inp)))]) :=
    core_comp (core_otmIsQueryW p) core_otmInitFst
  have hfInit : CorePolyTimeFn fInit := core_pair (core_const [false]) (core_pair
    (core_iteBool hiQ (core_comp core_otmQueryWordW core_otmInitFst) (core_const []))
    (core_pair (core_polyBudget_mul sc₀ sd₀ core_fst) core_otmInitFst))
  let hcfg1 := local_otmStepHead p; let hcnt := core_fst_of (core_tailW_of core_id)
  have hsH : CorePolyTimeFn (fun pkt =>
      [otmHaltedTrueW p (otmStepW p (fun flag _ => flag.headD false) [pkt.headD false] (sndWord pkt.tail))]) :=
    core_comp (core_otmHaltedTrueW_local p) hcfg1
  have hsQ : CorePolyTimeFn (fun pkt =>
      [otmIsQueryW p (otmStepW p (fun flag _ => flag.headD false) [pkt.headD false] (sndWord pkt.tail))]) :=
    core_comp (core_otmIsQueryW p) hcfg1
  have hbT : (some true == some true) = true := rfl
  have hbF : (some false == some true) = false := rfl
  have hfStep : CorePolyTimeFn fStep :=
    (core_ite (core_isZeroBin_of hcnt)
      (core_pair (core_iteBool hsH (core_const [true]) (core_const [])) (core_const (pairWord [] [])))
      (core_pair (core_const [false]) (core_pair (core_iteBool hsQ
        (core_comp core_otmQueryWordW hcfg1) (core_const [])) (core_pair (core_decBinWord_of hcnt) hcfg1)))).of_eq
      fun pkt => by dsimp only [fStep]; cases (fstWord pkt.tail).all (!·) <;> rfl
  obtain ⟨Q, c1, d1, c2, d2, _, _, hCW⟩ := otmCoreWhile_core fInit fStep hfInit hfStep
  let M := (c1 + c2 + 8000) * 16 ^ (max d1 d2 + 2) + 20; let C_E := 2 * sc₀ + 2 * p.length + 70
  refine ⟨Q, (3 * M + max d1 d2 + 3) * (C_E + 4), max sd₀ 1, fun A x w b hw1 hEv => ?_⟩
  let mBit := sc₀ * (x.length + 2) ^ sd₀; let F := 2 ^ mBit
  have h1F : 1 ≤ F := Nat.one_le_pow mBit 2 (by decide)
  let cfgAt (m : Nat) := OracleTapeMachine.run p A m (OracleTapeMachine.initial x)
  have hHalted_b : otmHaltedTrueW p (encOTMCfg (cfgAt F)) = b := by
    rw [otmHaltedTrueW_enc]; change (OracleTapeMachine.evaluate p A x (otmExpFuel sc₀ sd₀ x.length) == some true) = b
    rw [hEv]; cases b <;> rfl
  let Qbd := x.length + F + 1; let Lbd := 2 * mBit + 2 * p.length + 10 * (x.length + F) + 60
  let Inv : Nat → Word → Prop := fun remN pkt => ∃ cnt, cnt.length = mBit ∧ Heller86.natOfWord cnt = remN ∧
    let m := F - 1 - remN
    pkt = A (if otmIsQueryW p (encOTMCfg (cfgAt m)) then otmQueryWordW (encOTMCfg (cfgAt m)) else []) ::
      pairWord cnt (encOTMCfg (cfgAt m))
  have ⟨hC0, _, hQL0⟩ := otmCfgAt_prop p A x 0 F (Nat.zero_le _)
  change (encOTMCfg (cfgAt 0)).length ≤ _ at hC0
  change (otmQueryWordW (encOTMCfg (cfgAt 0))).length ≤ Qbd at hQL0
  have hI : fInit (pairWord x w) = pairWord [false]
      (pairWord (if otmIsQueryW p (encOTMCfg (cfgAt 0)) then otmQueryWordW (encOTMCfg (cfgAt 0)) else [])
        (pairWord (List.replicate mBit true) (encOTMCfg (cfgAt 0)))) := by
    simp only [fInit, mBitFn, mBit, cfgAt, OracleTapeMachine.run, fstWord_pairWord]
  have hIL : (fInit (pairWord x w)).length ≤ Lbd := by
    rw [hI, pairWord_length, pairWord_length, pairWord_length, List.length_replicate]
    dsimp only [cfgAt, Qbd] at hC0 hQL0 ⊢; dsimp only [Lbd]
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  have hstep : ∀ (n' : Nat) (pkt : Word), Inv n' pkt → pkt.length ≤ Lbd ∧
      ∃ tag' q' nextPkt', tag'.length ≤ 1 ∧ fStep pkt = pairWord tag' (pairWord q' nextPkt') ∧
        (fStep pkt).length ≤ Lbd ∧ OTMWhileStep b Qbd Inv A n' tag' q' nextPkt' := by
    intro n' pkt ⟨cnt, hcntL, hcntV, hpkt⟩; subst hpkt
    have hn_lt : n' < F := by rw [← hcntV]; dsimp only [F]; rw [← hcntL]; exact Heller86.natOfWord_lt cnt
    let m := F - 1 - n'; have hm_lt : m < F := by omega
    obtain ⟨hCm, hqm_eq, hQm⟩ := otmCfgAt_prop p A x m F (by omega)
    change (encOTMCfg (cfgAt m)).length ≤ _ at hCm
    change otmQueryWordW (encOTMCfg (cfgAt m)) = _ at hqm_eq
    change (otmQueryWordW (encOTMCfg (cfgAt m))).length ≤ Qbd at hQm
    have hStepCfg : otmStepW p (fun flag _ => flag.headD false)
        [A (if otmIsQueryW p (encOTMCfg (cfgAt m)) then otmQueryWordW (encOTMCfg (cfgAt m)) else [])]
        (encOTMCfg (cfgAt m)) = encOTMCfg (cfgAt (m + 1)) := by
      rw [otmStepW_enc_of_oracle p A _ (cfgAt m) (fun hq => by simp [hq, hqm_eq, cfgAt])]
      dsimp only [cfgAt]; rw [← otm_run_add]
    dsimp only [m] at hCm hQm hStepCfg
    refine ⟨by simp only [List.length_cons, pairWord_length, hcntL, Lbd]
               dsimp only [cfgAt] at hCm ⊢; omega, ?_⟩
    cases n' with
    | zero =>
        have hz : cnt.all (!·) = true := (all_not_eq_true_iff_natOfWord_zero cnt).mpr hcntV
        have hf0 : fStep (A (if otmIsQueryW p (encOTMCfg (cfgAt (F - 1 - 0)))
              then otmQueryWordW (encOTMCfg (cfgAt (F - 1 - 0))) else []) ::
              pairWord cnt (encOTMCfg (cfgAt (F - 1 - 0)))) =
            pairWord (if otmHaltedTrueW p (encOTMCfg (cfgAt (F - 1 - 0 + 1))) then [true] else [])
              (pairWord [] []) := by
          dsimp only [fStep]
          simp only [List.headD_cons, List.tail_cons, fstWord_pairWord, sndWord_pairWord]
          rw [hStepCfg, hz]; rfl
        refine ⟨_, [], [], by split_ifs <;> simp, hf0,
          by rw [hf0, pairWord_length, pairWord_length]; split_ifs <;> simp [Lbd], ?_⟩
        rw [show F - 1 - 0 + 1 = F by omega, hHalted_b]; cases b <;> simp [OTMWhileStep, OTMWhileDone]
    | succ n'' =>
        have hnz : cnt.all (!·) = false := Bool.eq_false_iff.mpr fun h => by
          have := (all_not_eq_true_iff_natOfWord_zero cnt).mp h; omega
        have hcntV' := natOfWord_decBinWord hnz
        obtain ⟨hCm1, _, hQm1⟩ := otmCfgAt_prop p A x (m + 1) F (by omega)
        change (encOTMCfg (cfgAt (m + 1))).length ≤ _ at hCm1
        change (otmQueryWordW (encOTMCfg (cfgAt (m + 1)))).length ≤ Qbd at hQm1
        dsimp only [m] at hCm1 hQm1
        have hfs : fStep (A (if otmIsQueryW p (encOTMCfg (cfgAt (F - 1 - (n'' + 1))))
              then otmQueryWordW (encOTMCfg (cfgAt (F - 1 - (n'' + 1)))) else []) ::
              pairWord cnt (encOTMCfg (cfgAt (F - 1 - (n'' + 1))))) =
            pairWord [false]
              (pairWord (if otmIsQueryW p (encOTMCfg (cfgAt (F - 1 - (n'' + 1) + 1)))
                then otmQueryWordW (encOTMCfg (cfgAt (F - 1 - (n'' + 1) + 1))) else [])
                (pairWord (decBinWord cnt) (encOTMCfg (cfgAt (F - 1 - (n'' + 1) + 1))))) := by
          dsimp only [fStep]
          simp only [List.headD_cons, List.tail_cons, fstWord_pairWord, sndWord_pairWord]
          rw [hStepCfg, hnz]; rfl
        refine ⟨[false],
          if otmIsQueryW p (encOTMCfg (cfgAt (F - 1 - (n'' + 1) + 1)))
            then otmQueryWordW (encOTMCfg (cfgAt (F - 1 - (n'' + 1) + 1))) else [],
          pairWord (decBinWord cnt) (encOTMCfg (cfgAt (F - 1 - (n'' + 1) + 1))), by simp, hfs,
          by rw [hfs, pairWord_length, pairWord_length, pairWord_length, decBinWord_length, hcntL]
             dsimp only [cfgAt, Qbd] at hCm1 hQm1 ⊢; dsimp only [Lbd]
             split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega,
          Or.inr ⟨rfl, by dsimp only [Qbd, cfgAt] at hQm1 ⊢; split_ifs; exact hQm1; exact Nat.zero_le _,
            ⟨decBinWord cnt, by rw [decBinWord_length, hcntL], by omega,
              by rw [show F - 1 - n'' = F - 1 - (n'' + 1) + 1 by omega]⟩⟩⟩
  obtain ⟨fuel, hf, he⟩ := hCW A (pairWord x w) b (F - 1) Qbd Lbd Inv _ _ _ (by simp) hI hIL
    (Or.inr ⟨rfl, by dsimp only [Qbd, cfgAt] at hQL0 ⊢; split_ifs; exact hQL0; exact Nat.zero_le _,
      ⟨List.replicate mBit true, List.length_replicate, natOfWord_replicate_true mBit, by simp⟩⟩) hstep
  let E := C_E * (x.length + 2) ^ max sd₀ 1
  have hmBit_le : mBit ≤ sc₀ * (x.length + 2) ^ max sd₀ 1 :=
    Nat.mul_le_mul_left sc₀ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hx_le : x.length ≤ (x.length + 2) ^ max sd₀ 1 := le_trans (by omega) (Nat.le_self_pow (by omega) (x.length + 2))
  have hp2 : 1 ≤ (x.length + 2) ^ max sd₀ 1 := Nat.one_le_pow _ _ (by omega)
  have h1E : 1 ≤ E := Nat.mul_pos (by dsimp [C_E]; omega) hp2
  have hm4 : mBit + 4 ≤ E := by dsimp [E, C_E]; nlinarith
  have hxL : (pairWord x w).length ≤ 2 ^ E := by
    rw [pairWord_length, hw1]; exact le_trans (by dsimp [E, C_E]; nlinarith) Nat.lt_two_pow_self.le
  have hF_E : 16 * F ≤ 2 ^ E := calc 16 * F = 2 ^ (mBit + 4) := by dsimp [F]; rw [Nat.pow_add]; ring
    _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hm4
  have hC_E : 2 * mBit + 2 * p.length + 10 * x.length + 60 ≤ 2 ^ E := by
    have : 2 * mBit + 2 * p.length + 10 * x.length + 60 ≤ E := by dsimp [E, C_E]; nlinarith
    exact le_trans this Nat.lt_two_pow_self.le
  have hL_E : Lbd ≤ 2 ^ (E + 4) := by
    dsimp [Lbd]; have h1 : 2 ^ E * 16 = 2 ^ (E + 4) := by rw [Nat.pow_add]
    omega
  have hBound := otmCore_le_expFuel_wide (c1 := c1) (d1 := d1) (c2 := c2) (d2 := d2)
    (xLen := (pairWord x w).length) (N := F - 1) (Qbd := Qbd) (Lbd := Lbd) (by omega : 1 ≤ E + 4)
    (le_trans hxL (Nat.pow_le_pow_right (by decide) (by omega)))
    (le_trans (by omega : F - 1 ≤ 16 * F) (le_trans hF_E (Nat.pow_le_pow_right (by decide) (by omega))))
    (le_trans (by dsimp [Qbd, Lbd]; omega) hL_E) hL_E
  have hExpLe : (3 * M + max d1 d2 + 3) * (E + 4) ≤
      (3 * M + max d1 d2 + 3) * (C_E + 4) * (x.length + 2) ^ max sd₀ 1 := by
    have hE4 : E + 4 ≤ (C_E + 4) * (x.length + 2) ^ max sd₀ 1 := by dsimp [E]; nlinarith
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hE4
  have h1 : fuel ≤ 2 ^ ((3 * M + max d1 d2 + 3) * (E + 4)) := le_trans hf hBound
  have h2 : 2 ^ ((3 * M + max d1 d2 + 3) * (E + 4)) ≤
      otmExpFuel ((3 * M + max d1 d2 + 3) * (C_E + 4)) (max sd₀ 1) x.length := by
    unfold otmExpFuel; exact Nat.pow_le_pow_right (by omega) hExpLe
  exact otm_evaluate_mono Q A (pairWord x w) (le_trans h1 h2) he

/-- Step-charged `P^A ⊆ NP^A` inclusion for every oracle `A`. -/
theorem clockedHellerInPA_subset_inNPA (A : Heller86.Oracle) (L : Word → Prop)
    (h : ClockedHellerInPA A L) : ClockedHellerInNPA A L := by
  obtain ⟨p, ct₀, kt₀, hp⟩ := h; obtain ⟨q, ct, kt, hq⟩ := otmSimPairFstPoly p ct₀ kt₀
  refine ⟨q, 0, 0, ct, kt, fun x w hw => ?_, fun x => ?_⟩
  · obtain ⟨b, hb, _⟩ := hp x; have h0 : w.length = 0 := by simpa [Heller86.polyBound] using hw
    exact ⟨b, by simpa [h0] using hq A x w b hb⟩
  · obtain ⟨b, hb, hiff⟩ := hp x; refine ⟨fun hLx => ⟨[], by simp [Heller86.polyBound], ?_⟩, ?_⟩
    · simpa using hq A x [] true (hb.trans (by simp [hiff.mpr hLx]))
    · rintro ⟨w, hw, htrue⟩; have h0 : w.length = 0 := by simpa [Heller86.polyBound] using hw
      have := hq A x w b hb; simp only [h0, Nat.add_zero] at this; rw [this] at htrue
      exact hiff.mp (Option.some.inj htrue)

/-- Step-charged `P^A ⊆ co-NP^A` inclusion for every oracle `A`. -/
theorem clockedHellerInPA_subset_inCoNPA (A : Heller86.Oracle) (L : Word → Prop)
    (h : ClockedHellerInPA A L) : ClockedHellerInCoNPA A L := by
  obtain ⟨p, ct₀, kt₀, hp⟩ := h; obtain ⟨q, ct, kt, hq⟩ := otmSimPairFstPoly p ct₀ kt₀
  refine ⟨q, 0, 0, ct, kt, fun x w hw => ?_, fun x => ?_⟩
  · obtain ⟨b, hb, _⟩ := hp x; have h0 : w.length = 0 := by simpa [Heller86.polyBound] using hw
    exact ⟨b, by simpa [h0] using hq A x w b hb⟩
  · obtain ⟨b, hb, hiff⟩ := hp x; refine ⟨fun hLx w hw => ?_, fun hall => ?_⟩
    · have h0 : w.length = 0 := by simpa [Heller86.polyBound] using hw
      simpa [h0] using hq A x w true (hb.trans (by simp [hiff.mpr hLx]))
    · have := hall [] (by simp [Heller86.polyBound]); have hq0 := hq A x [] b hb
      rw [List.length_nil, Nat.add_zero] at hq0; rw [hq0] at this; exact hiff.mp (Option.some.inj this)

/-- Step-charged `P^A ⊆ BPP^A` inclusion for every oracle `A`. -/
theorem clockedHellerInPA_subset_inBPPA (A : Heller86.Oracle) (L : Word → Prop)
    (h : ClockedHellerInPA A L) : ClockedHellerInBPPA A L := by
  obtain ⟨p, ct₀, kt₀, hp⟩ := h; obtain ⟨q, ct, kt, hq⟩ := otmSimPairFstPoly p ct₀ kt₀
  refine ⟨q, 0, 0, ct, kt, fun x r hr => ?_, fun x hLx => ?_, fun x hnLx => ?_⟩
  · obtain ⟨b, hb, _⟩ := hp x; have h0 : r.length = 0 := by simpa [Heller86.polyBound] using hr
    exact ⟨b, by simpa [h0] using hq A x r b hb⟩
  · obtain ⟨b, hb, hiff⟩ := hp x
    have htrue : OracleTapeMachine.evaluate q A (pairWord x []) (otmPolyFuel ct kt x.length) = some true := by
      simpa using hq A x [] true (hb.trans (by simp [hiff.mpr hLx]))
    have h0 : ∀ c : Fin (2 ^ Heller86.polyBound 0 0 x.length),
        Heller86.wordOfFin (Heller86.polyBound 0 0 x.length) c = [] := fun c =>
      List.eq_nil_of_length_eq_zero (by rw [Heller86.wordOfFin_length]; rfl)
    have hcnt : otmAcceptCount q A x (Heller86.polyBound 0 0 x.length) (otmPolyFuel ct kt x.length) = 1 := by
      unfold otmAcceptCount
      have hsub : ∀ c : Fin (2 ^ Heller86.polyBound 0 0 x.length), c = ⟨0, by simp [Heller86.polyBound]⟩ :=
        fun c => Fin.ext (Nat.lt_one_iff.mp (by simpa [Heller86.polyBound] using c.isLt))
      have hfilt : (Finset.univ.filter fun c : Fin (2 ^ Heller86.polyBound 0 0 x.length) =>
          OracleTapeMachine.evaluate q A (pairWord x (Heller86.wordOfFin _ c))
            (otmPolyFuel ct kt x.length) == some true) = {⟨0, by simp [Heller86.polyBound]⟩} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, h0 c, htrue,
          beq_self_eq_true, true_iff]; exact hsub c
      rw [hfilt, Finset.card_singleton]
    unfold otmAcceptProb; rw [hcnt]; norm_num [Heller86.polyBound]
  · obtain ⟨b, hb, hiff⟩ := hp x
    have hbf : b = false := Bool.eq_false_iff.mpr fun ht => hnLx (hiff.mp ht)
    have hfalse : OracleTapeMachine.evaluate q A (pairWord x []) (otmPolyFuel ct kt x.length) = some false := by
      simpa using hq A x [] false (hb.trans (by simp [hbf]))
    have h0 : ∀ c : Fin (2 ^ Heller86.polyBound 0 0 x.length),
        Heller86.wordOfFin (Heller86.polyBound 0 0 x.length) c = [] := fun c =>
      List.eq_nil_of_length_eq_zero (by rw [Heller86.wordOfFin_length]; rfl)
    have hcnt : otmAcceptCount q A x (Heller86.polyBound 0 0 x.length) (otmPolyFuel ct kt x.length) = 0 := by
      unfold otmAcceptCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _; rw [h0 c, hfalse]; simp
    unfold otmAcceptProb; rw [hcnt]; norm_num [Heller86.polyBound]

/-- Step-charged `NP^A ⊆ Σ_2^{P,A}` inclusion for every oracle `A`. -/
theorem clockedHellerInNPA_subset_inSigma2PA (A : Heller86.Oracle) (L : Word → Prop)
    (h : ClockedHellerInNPA A L) : ClockedHellerInSigma2PA A L := by
  obtain ⟨p, wc, wd, ct, kt, htot, hL⟩ := h
  refine ⟨p, wc, wd, 0, 0, ct, kt, fun x y z hy hz => ?_, fun x => ?_⟩
  · have hz0 : z = [] := List.eq_nil_of_length_eq_zero (by simpa [Heller86.polyBound] using hz)
    simpa [hz0] using htot x y hy
  · refine (hL x).trans ⟨fun ⟨w, hw, ht⟩ => ⟨w, hw, fun z hz => ?_⟩, fun ⟨y, hy, hz⟩ => ⟨y, hy, ?_⟩⟩
    · have hz0 : z = [] := List.eq_nil_of_length_eq_zero (by simpa [Heller86.polyBound] using hz)
      simpa [hz0] using ht
    · simpa using hz [] (by simp [Heller86.polyBound])

private theorem otmNegate_eval_poly (p : OracleTapeMachine.Program) (A : Heller86.Oracle) (ct kt : Nat)
    {x y : Word} {b : Bool} (hb : OracleTapeMachine.evaluate p A y (otmPolyFuel ct kt x.length) = some b) :
    OracleTapeMachine.evaluate (otmNegate p) A y (otmPolyFuel (ct + 1) kt x.length) = some (!b) := by
  have := Nat.one_le_pow kt (x.length + 2) (by omega)
  have hf : otmPolyFuel ct kt x.length + 1 ≤ otmPolyFuel (ct + 1) kt x.length := by
    unfold otmPolyFuel; rw [Nat.add_mul, Nat.one_mul]; omega
  exact otm_evaluate_mono (otmNegate p) A y hf (evaluate_otmNegate_of_some p A y _ b hb)

/-- Complement closure of step-charged `EXP^A` for every oracle `A`. -/
theorem clockedHellerInEXPA_compl (A : Heller86.Oracle) (L : Word → Prop) :
    ClockedHellerInEXPA A L ↔ ClockedHellerInEXPA A (fun x => ¬ L x) := by
  have hfw : ∀ K : Word → Prop, ClockedHellerInEXPA A K → ClockedHellerInEXPA A (fun x => ¬ K x) := by
    rintro K ⟨p, sc, sd, hp⟩; refine ⟨otmNegate p, sc + 1, sd, fun x => ?_⟩; obtain ⟨b, hb, hiff⟩ := hp x
    have hf : otmExpFuel sc sd x.length + 1 ≤ otmExpFuel (sc + 1) sd x.length := by
      unfold otmExpFuel; have h1 : 1 ≤ 2 ^ (sc * (x.length + 2) ^ sd) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ (x.length + 2) ^ sd := Nat.one_le_pow _ _ (by omega)
      have he : 2 ^ (sc * (x.length + 2) ^ sd) + 2 ^ (sc * (x.length + 2) ^ sd) =
          2 ^ (sc * (x.length + 2) ^ sd + 1) := by rw [Nat.pow_succ]; omega
      have hp' := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show sc * (x.length + 2) ^ sd + 1 ≤ (sc + 1) * (x.length + 2) ^ sd by rw [Nat.add_mul, Nat.one_mul]; omega)
      omega
    exact ⟨!b, otm_evaluate_mono (otmNegate p) A x hf (evaluate_otmNegate_of_some p A x _ b hb),
      by cases b <;> simpa using hiff.not⟩
  exact ⟨hfw L, fun h => by convert hfw (fun x => ¬ L x) h using 1; funext x; exact propext Classical.not_not.symm⟩

/-- Exact complement equivalence `Π_2^{P,A} ↔ co-(Σ_2^{P,A})` via `otmNegate`. -/
theorem clockedHellerInPi2PA_iff_compl_inSigma2PA (A : Heller86.Oracle) (L : Word → Prop) :
    ClockedHellerInPi2PA A L ↔ ClockedHellerInSigma2PA A (fun x => ¬ L x) := by
  constructor
  · rintro ⟨p, yc, yd, zc, zd, ct, kt, htot, hL⟩
    refine ⟨otmNegate p, yc, yd, zc, zd, ct + 1, kt, fun x y z hy hz => ?_, fun x => ?_⟩
    · obtain ⟨b, hb⟩ := htot x y z hy hz; exact ⟨!b, otmNegate_eval_poly p A ct kt hb⟩
    · dsimp only; rw [hL x]; push Not
      refine exists_congr fun y => and_congr_right fun hy => forall_congr' fun z => forall_congr' fun hz => ?_
      obtain ⟨b, hb⟩ := htot x y z hy hz; have hb' := otmNegate_eval_poly p A ct kt hb
      cases b <;> simp [hb, hb']
  · rintro ⟨p, yc, yd, zc, zd, ct, kt, htot, hL⟩
    refine ⟨otmNegate p, yc, yd, zc, zd, ct + 1, kt, fun x y z hy hz => ?_, fun x => ?_⟩
    · obtain ⟨b, hb⟩ := htot x y z hy hz; exact ⟨!b, otmNegate_eval_poly p A ct kt hb⟩
    · have hL' := hL x; dsimp only at hL'; rw [← Classical.not_not (a := L x), hL']; push Not
      refine forall_congr' fun y => forall_congr' fun hy => exists_congr fun z => and_congr_right fun hz => ?_
      obtain ⟨b, hb⟩ := htot x y z hy hz; have hb' := otmNegate_eval_poly p A ct kt hb
      cases b <;> simp [hb, hb']

private theorem otmAcceptCount_neg (p : OracleTapeMachine.Program) (A : Heller86.Oracle) (x : Word)
    (m ct kt : Nat) (htot : ∀ c : Fin (2 ^ m), ∃ b : Bool,
      OracleTapeMachine.evaluate p A (pairWord x (Heller86.wordOfFin m c)) (otmPolyFuel ct kt x.length) = some b) :
    otmAcceptCount (otmNegate p) A x m (otmPolyFuel (ct + 1) kt x.length) +
      otmAcceptCount p A x m (otmPolyFuel ct kt x.length) = 2 ^ m := by
  unfold otmAcceptCount
  have hdisj : ∀ c : Fin (2 ^ m),
      (OracleTapeMachine.evaluate (otmNegate p) A (pairWord x (Heller86.wordOfFin m c))
        (otmPolyFuel (ct + 1) kt x.length) == some true) =
      !(OracleTapeMachine.evaluate p A (pairWord x (Heller86.wordOfFin m c))
        (otmPolyFuel ct kt x.length) == some true) := by
    intro c; obtain ⟨b, hb⟩ := htot c; have hb' := otmNegate_eval_poly p A ct kt hb; rw [hb, hb']; cases b <;> rfl
  have hf1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ m))))
    (p := fun c => (OracleTapeMachine.evaluate p A (pairWord x (Heller86.wordOfFin m c))
      (otmPolyFuel ct kt x.length) == some true) = true)
  have hf2 : (Finset.univ.filter fun c => OracleTapeMachine.evaluate (otmNegate p) A
        (pairWord x (Heller86.wordOfFin m c)) (otmPolyFuel (ct + 1) kt x.length) == some true) =
      Finset.univ.filter fun c => ¬ ((OracleTapeMachine.evaluate p A (pairWord x (Heller86.wordOfFin m c))
        (otmPolyFuel ct kt x.length) == some true) = true) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdisj c]
    cases OracleTapeMachine.evaluate p A (pairWord x (Heller86.wordOfFin m c))
      (otmPolyFuel ct kt x.length) == some true <;> simp
  rw [Finset.card_univ, Fintype.card_fin] at hf1; rw [hf2]; omega

/-- Complement closure of step-charged `BPP^A` via `otmNegate`. -/
theorem clockedHellerInBPPA_compl (A : Heller86.Oracle) (L : Word → Prop) :
    ClockedHellerInBPPA A L ↔ ClockedHellerInBPPA A (fun x => ¬ L x) := by
  have hfw : ∀ K : Word → Prop, ClockedHellerInBPPA A K → ClockedHellerInBPPA A (fun x => ¬ K x) := by
    rintro K ⟨p, rc, rd, ct, kt, htot, hYes, hNo⟩
    have hsub : ∀ x : Word, otmAcceptProb (otmNegate p) A x (Heller86.polyBound rc rd x.length)
          (otmPolyFuel (ct + 1) kt x.length) =
        1 - otmAcceptProb p A x (Heller86.polyBound rc rd x.length) (otmPolyFuel ct kt x.length) := by
      intro x; have hsum := otmAcceptCount_neg p A x (Heller86.polyBound rc rd x.length) ct kt
        fun c => htot x _ (Heller86.wordOfFin_length _ c)
      unfold otmAcceptProb; have h2p : (0 : ℚ) < (2 ^ Heller86.polyBound rc rd x.length : ℚ) := by positivity
      have h2q : (otmAcceptCount (otmNegate p) A x (Heller86.polyBound rc rd x.length)
            (otmPolyFuel (ct + 1) kt x.length) : ℚ) = (2 ^ Heller86.polyBound rc rd x.length : ℚ) -
            (otmAcceptCount p A x (Heller86.polyBound rc rd x.length) (otmPolyFuel ct kt x.length) : ℚ) := by
        have hq : ((_ : Nat) : ℚ) = ((2 ^ Heller86.polyBound rc rd x.length : Nat) : ℚ) := congrArg Nat.cast hsum
        push_cast at hq; linarith
      rw [h2q, sub_div, div_self (ne_of_gt h2p)]
    refine ⟨otmNegate p, rc, rd, ct + 1, kt, fun x r hr => ?_, fun x hnKx => ?_, fun x hnn => ?_⟩
    · obtain ⟨b, hb⟩ := htot x r hr; exact ⟨!b, otmNegate_eval_poly p A ct kt hb⟩
    · rw [hsub x]; linarith [hNo x hnKx]
    · rw [hsub x]; linarith [hYes x (by by_contra hn; exact hnn hn)]
  exact ⟨hfw L, fun h => by convert hfw (fun x => ¬ L x) h using 1; funext x; exact propext Classical.not_not.symm⟩

/-- Step-charged `EXP^A ⊆ NEXP^A` inclusion for every oracle `A`. -/
theorem clockedHellerInEXPA_subset_inNEXPA (A : Heller86.Oracle) (L : Word → Prop)
    (h : ClockedHellerInEXPA A L) : ClockedHellerInNEXPA A L := by
  obtain ⟨p, sc₀, sd₀, hp⟩ := h; obtain ⟨q, sc, sd, hq⟩ := otmSimPairFstExp p sc₀ sd₀
  refine ⟨q, 0, 0, sc, sd, fun x w hw => ?_, fun x => ?_⟩
  · obtain ⟨b, hb, _⟩ := hp x; have h1 : w.length = 1 := by simpa [Heller86.polyBound] using hw
    exact ⟨b, hq A x w b h1 hb⟩
  · obtain ⟨b, hb, hiff⟩ := hp x; refine ⟨fun hLx => ⟨[true], by simp [Heller86.polyBound], ?_⟩, ?_⟩
    · exact hq A x [true] true rfl (hb.trans (by simp [hiff.mpr hLx]))
    · rintro ⟨w, hw, htrue⟩; have h1 : w.length = 1 := by simpa [Heller86.polyBound] using hw
      have := hq A x w b h1 hb; rw [this] at htrue; exact hiff.mp (Option.some.inj htrue)

private theorem core_hellerPolyBudget_of {f : Word → Word} (c d : Nat) (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (Heller86.polyBound c d (f u).length) true) :=
  (core_ite (core_isNil_of hf) (core_const (List.replicate c true))
    (core_polyBudget_mul c d (core_tailW_of hf))).of_eq fun u => by
    cases f u <;> simp [Heller86.polyBound]

private theorem core_andBit_of {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [(f u).headD false && (g u).headD false]) :=
  (core_ite hf (core_ite hg (core_const [true]) (core_const [false])) (core_const [false])).of_eq fun u => by
    rcases f u with _ | ⟨_ | _, _⟩ <;> rcases g u with _ | ⟨_ | _, _⟩ <;> simp

private theorem drop_drop_mul_add (w : Word) (i r : Nat) :
    (w.drop (i * r)).drop r = w.drop ((i + 1) * r) := by
  rw [List.drop_drop, show i * r + r = (i + 1) * r by ring]

/-- Step-charged `Σ_2^{P,A} ⊆ EXP^A` inclusion for every oracle `A`. -/
theorem clockedHellerInSigma2PA_subset_inEXPA (A : Heller86.Oracle) (L : Word → Prop)
    (h : ClockedHellerInSigma2PA A L) : ClockedHellerInEXPA A L := by
  obtain ⟨p, yc, yd, zc, zd, ct₀, kt₀, htot, hL⟩ := h
  let ct := ct₀ + 1
  have hFmono : ∀ n, otmPolyFuel ct₀ kt₀ n ≤ otmPolyFuel ct kt₀ n := fun n =>
    Nat.mul_le_mul_right _ (by dsimp [ct]; omega)
  have htot' : ∀ x y z : Word, y.length = Heller86.polyBound yc yd x.length →
      z.length = Heller86.polyBound zc zd x.length →
      ∃ b : Bool, OracleTapeMachine.evaluate p A (pairWord x (y ++ z)) (otmPolyFuel ct kt₀ x.length) = some b := by
    intro x y z hy hz; obtain ⟨b, hb⟩ := htot x y z hy hz
    exact ⟨b, otm_evaluate_mono p A _ (hFmono x.length) hb⟩
  have hL' : ∀ x : Word, L x ↔ ∃ y : Word, y.length = Heller86.polyBound yc yd x.length ∧
      ∀ z : Word, z.length = Heller86.polyBound zc zd x.length →
        OracleTapeMachine.evaluate p A (pairWord x (y ++ z)) (otmPolyFuel ct kt₀ x.length) = some true := by
    intro x; rw [hL x]; constructor
    · rintro ⟨y, hy, hz⟩; exact ⟨y, hy, fun z hzL =>
        otm_evaluate_mono p A _ (hFmono x.length) (hz z hzL)⟩
    · rintro ⟨y, hy, hz⟩; refine ⟨y, hy, fun z hzL => ?_⟩
      obtain ⟨b, hb⟩ := htot x y z hy hzL
      have hb' := otm_evaluate_mono p A _ (hFmono x.length) hb
      rw [hz z hzL] at hb'; cases Option.some.inj hb'; exact hb
  let mYFn (x : Word) := List.replicate (Heller86.polyBound yc yd x.length) true
  let mZFn (x : Word) := List.replicate (Heller86.polyBound zc zd x.length) true
  let fFn (x : Word) := List.replicate (otmPolyFuel ct kt₀ x.length) true
  let mkState (x y z : Word) (allZ : Bool) : Word :=
    let cfg := encOTMCfg (OracleTapeMachine.initial (pairWord x (y ++ z)))
    pairWord [false] (pairWord (if otmIsQueryW p cfg then otmQueryWordW cfg else [])
      (pairWord x (pairWord y (pairWord z (pairWord [allZ] (pairWord (fFn x) cfg))))))
  let fInit (x : Word) : Word := mkState x (mYFn x) (mZFn x) true
  let fStep (pkt : Word) : Word :=
    let st := pkt.tail
    let x := fstWord st; let r1 := sndWord st
    let y := fstWord r1; let r2 := sndWord r1
    let z := fstWord r2; let r3 := sndWord r2
    let allZ := fstWord r3; let r4 := sndWord r3
    let remF := fstWord r4; let cfg := sndWord r4
    let cfg1 := otmStepW p (fun flag _ => flag.headD false) [pkt.headD false] cfg
    let remF1 := remF.tail
    if remF1.isEmpty then
      let newAllZ := allZ.headD false && otmHaltedTrueW p cfg1
      if z.all (!·) then
        if newAllZ then pairWord [true] (pairWord [] [])
        else if y.all (!·) then pairWord [] (pairWord [] [])
        else mkState x (decBinWord y) (mZFn x) true
      else mkState x y (decBinWord z) newAllZ
    else pairWord [false] (pairWord (if otmIsQueryW p cfg1 then otmQueryWordW cfg1 else [])
      (pairWord x (pairWord y (pairWord z (pairWord allZ (pairWord remF1 cfg1))))))
  have hmY_c : CorePolyTimeFn mYFn := core_hellerPolyBudget_of yc yd core_id
  have hmZ_c : CorePolyTimeFn mZFn := core_hellerPolyBudget_of zc zd core_id
  have hf_c : CorePolyTimeFn fFn := core_polyBudget_mul ct kt₀ core_id
  have hmkState : ∀ {fx fy fz fa : Word → Word}, CorePolyTimeFn fx → CorePolyTimeFn fy → CorePolyTimeFn fz →
      CorePolyTimeFn fa → CorePolyTimeFn (fun u => mkState (fx u) (fy u) (fz u) ((fa u).headD false)) := by
    intro fx fy fz fa hfx hfy hfz hfa
    have hcfg : CorePolyTimeFn (fun u => encOTMCfg (OracleTapeMachine.initial (pairWord (fx u) (fy u ++ fz u)))) :=
      (core_comp core_otmInitFst (core_pair (core_pair hfx (core_append hfy hfz)) (core_const []))).of_eq fun u => by
        simp only [fstWord_pairWord]
    have hq : CorePolyTimeFn (fun u =>
        [otmIsQueryW p (encOTMCfg (OracleTapeMachine.initial (pairWord (fx u) (fy u ++ fz u))))]) :=
      core_comp (core_otmIsQueryW p) hcfg
    refine (core_pair (core_const [false]) (core_pair (core_iteBool hq (core_comp core_otmQueryWordW hcfg)
      (core_const [])) (core_pair hfx (core_pair hfy (core_pair hfz (core_pair
        (core_ite hfa (core_const [true]) (core_const [false]))
        (core_pair (core_comp hf_c hfx) hcfg))))))).of_eq fun u => by
      dsimp only [mkState]
      rcases fa u with _ | ⟨_ | _, _⟩ <;> rfl
  have hfInit : CorePolyTimeFn fInit :=
    (hmkState core_id hmY_c hmZ_c (core_const [true])).of_eq fun x => by
      dsimp only [fInit]; rw [List.headD_cons]
  let hst := core_tailW_of core_id
  let hx := core_fst_of hst; let hr1 := core_snd_of hst
  let hy := core_fst_of hr1; let hr2 := core_snd_of hr1
  let hz := core_fst_of hr2; let hr3 := core_snd_of hr2
  let hallZ := core_fst_of hr3; let hr4 := core_snd_of hr3
  let hremF := core_fst_of hr4; let hcfg := core_snd_of hr4
  have hO' : CorePolyTimeFn (fun z => [(fun flag _ : Word => flag.headD false) (fstWord z) (sndWord z)]) :=
    (core_ite core_fst (core_const [true]) (core_const [false])).of_eq fun z => by
      rcases fstWord z with _ | ⟨_ | _, _⟩ <;> simp
  have hflag : CorePolyTimeFn (fun pkt : Word => [pkt.headD false]) :=
    (core_ite core_id (core_const [true]) (core_const [false])).of_eq fun pkt => by
      cases pkt with | nil => rfl | cons b _ => cases b <;> rfl
  have hcfg1 : CorePolyTimeFn (fun pkt => otmStepW p (fun flag _ => flag.headD false) [pkt.headD false]
      (sndWord (sndWord (sndWord (sndWord (sndWord pkt.tail)))))) :=
    core_comp (core_otmStepW_local p hO') (core_pair hflag hcfg)
  have hh1 : CorePolyTimeFn (fun pkt => [otmHaltedTrueW p (otmStepW p (fun flag _ => flag.headD false)
      [pkt.headD false] (sndWord (sndWord (sndWord (sndWord (sndWord pkt.tail))))))]) :=
    core_comp (core_otmHaltedTrueW_local p) hcfg1
  have hnewAllZ : CorePolyTimeFn (fun pkt =>
      [(fstWord (sndWord (sndWord (sndWord pkt.tail)))).headD false &&
        otmHaltedTrueW p (otmStepW p (fun flag _ => flag.headD false) [pkt.headD false]
          (sndWord (sndWord (sndWord (sndWord (sndWord pkt.tail))))))]) :=
    (core_andBit_of hallZ hh1).of_eq fun pkt => by simp only [List.headD_cons]
  have hNextY := hmkState hx (core_decBinWord_of hy) (core_comp hmZ_c hx) (core_const [true])
  have hNextZ := hmkState hx hy (core_decBinWord_of hz) hnewAllZ
  have hq1 : CorePolyTimeFn (fun pkt => [otmIsQueryW p (otmStepW p (fun flag _ => flag.headD false)
      [pkt.headD false] (sndWord (sndWord (sndWord (sndWord (sndWord pkt.tail))))))]) :=
    core_comp (core_otmIsQueryW p) hcfg1
  have hCont := core_pair (core_const [false]) (core_pair
    (core_iteBool hq1 (core_comp core_otmQueryWordW hcfg1) (core_const []))
    (core_pair hx (core_pair hy (core_pair hz (core_pair hallZ (core_pair (core_tailW_of hremF) hcfg1))))))
  have hbT : (some true == some true) = true := rfl
  have hbF : (some false == some true) = false := rfl
  have hfStep : CorePolyTimeFn fStep :=
    (core_ite (core_isNil_of (core_tailW_of hremF))
      (core_ite (core_isZeroBin_of hz)
        (core_ite hnewAllZ (core_const (pairWord [true] (pairWord [] [])))
          (core_ite (core_isZeroBin_of hy) (core_const (pairWord [] (pairWord [] []))) hNextY))
        hNextZ)
      hCont).of_eq fun pkt => by
      dsimp only [fStep]
      cases (fstWord (sndWord (sndWord (sndWord (sndWord pkt.tail))))).tail.isEmpty <;>
        cases (fstWord (sndWord (sndWord pkt.tail))).all (!·) <;>
        cases ((fstWord (sndWord (sndWord (sndWord pkt.tail)))).headD false &&
          otmHaltedTrueW p (otmStepW p (fun flag _ => flag.headD false) [pkt.headD false]
            (sndWord (sndWord (sndWord (sndWord (sndWord pkt.tail))))))) <;>
        cases (fstWord (sndWord pkt.tail)).all (!·) <;>
        simp only [List.head?_cons, List.headD_cons, hbT, hbF, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Q, c1, d1, c2, d2, _, _, hCW⟩ := otmCoreWhile_core fInit fStep hfInit hfStep
  let M := (c1 + c2 + 8000) * 16 ^ (max d1 d2 + 2) + 20
  let C_E := 30 * yc + 30 * zc + 25 * ct + 4 * p.length + 300
  let D_E := max (max yd zd) (max kt₀ 1)
  refine ⟨Q, (3 * M + max d1 d2 + 3) * (2 * C_E + 4), D_E, fun x => ?_⟩
  let mY := Heller86.polyBound yc yd x.length; let mZ := Heller86.polyBound zc zd x.length
  let F := otmPolyFuel ct kt₀ x.length
  have h1F : 1 ≤ F := by
    dsimp [F, otmPolyFuel, ct]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (by omega))
  let yOK (y : Word) : Prop := ∀ z' : Word, z'.length = mZ →
    OracleTapeMachine.evaluate p A (pairWord x (y ++ z')) F = some true
  let bOut : Bool := @decide (L x) (Classical.propDecidable (L x))
  have hbOut_iff : bOut = true ↔ L x := @decide_eq_true_iff (L x) (Classical.propDecidable (L x))
  let cfgAt (y z : Word) (m : Nat) :=
    OracleTapeMachine.run p A m (OracleTapeMachine.initial (pairWord x (y ++ z)))
  let Qbd := 2 * x.length + 2 * (mY + mZ) + F + 20
  let Lbd := 24 * x.length + 24 * mY + 24 * mZ + 4 * p.length + 20 * F + 200
  let Inv : Nat → Word → Prop := fun remN pkt =>
    ∃ (y z : Word) (allZ : Bool) (r : Nat),
      y.length = mY ∧ z.length = mZ ∧ 1 ≤ r ∧ r ≤ F ∧
      remN = (Heller86.natOfWord y * 2 ^ mZ + Heller86.natOfWord z) * F + (r - 1) ∧
      (∀ y' : Word, y'.length = mY → Heller86.natOfWord y < Heller86.natOfWord y' → ¬ yOK y') ∧
      (allZ = true ↔ ∀ z' : Word, z'.length = mZ → Heller86.natOfWord z < Heller86.natOfWord z' →
        OracleTapeMachine.evaluate p A (pairWord x (y ++ z')) F = some true) ∧
      let m := F - r; let cfg := encOTMCfg (cfgAt y z m)
      pkt = A (if otmIsQueryW p cfg then otmQueryWordW cfg else []) ::
        pairWord x (pairWord y (pairWord z (pairWord [allZ] (pairWord (List.replicate r true) cfg))))
  have hcfgLen_le : ∀ (y z : Word) (m : Nat), y.length = mY → z.length = mZ → m ≤ F →
      (encOTMCfg (cfgAt y z m)).length ≤ 2 * p.length + 8 * (2 * x.length + 2 * (mY + mZ) + 1 + F) + 40 ∧
      otmQueryWordW (encOTMCfg (cfgAt y z m)) = OracleTapeMachine.queryWord (cfgAt y z m).2.2 ∧
      (otmQueryWordW (encOTMCfg (cfgAt y z m))).length ≤ Qbd := by
    intro y z m hy hz hm
    have hpr := otmCfgAt_prop p A (pairWord x (y ++ z)) m F hm
    have hplen : (pairWord x (y ++ z)).length = 2 * x.length + mY + mZ + 1 := by
      rw [pairWord_length, List.length_append, hy, hz]; ring
    have h1 := hpr.1; have h2 := hpr.2.2
    dsimp only [cfgAt] at h1 h2 ⊢; rw [hplen] at h1 h2
    exact ⟨by omega, hpr.2.1, by dsimp [Qbd]; omega⟩
  have hIL : (fInit x).length ≤ Lbd := by
    obtain ⟨hC0, _, hQL0⟩ :=
      hcfgLen_le (mYFn x) (mZFn x) 0 List.length_replicate List.length_replicate (Nat.zero_le _)
    dsimp only [fInit, mkState, mYFn, mZFn, fFn, cfgAt, OracleTapeMachine.run] at hC0 hQL0 ⊢
    rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length, pairWord_length, pairWord_length,
      pairWord_length, List.length_replicate, List.length_replicate, List.length_replicate,
      List.length_singleton]
    dsimp only [Qbd, Lbd] at hQL0 ⊢
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  have hstep : ∀ (n' : Nat) (pkt : Word), Inv n' pkt → pkt.length ≤ Lbd ∧
      ∃ tag' q' nextPkt', tag'.length ≤ 1 ∧ fStep pkt = pairWord tag' (pairWord q' nextPkt') ∧
        (fStep pkt).length ≤ Lbd ∧ OTMWhileStep bOut Qbd Inv A n' tag' q' nextPkt' := by
    intro n' pkt ⟨y, z, allZ, r, hy, hz, hr1, hrF, hn_eq, hNoPrevY, hAllZ_iff, hpkt⟩
    subst hpkt
    let m := F - r; have hmF : m ≤ F := by omega
    obtain ⟨hCm, hqm_eq, hQm⟩ := hcfgLen_le y z m hy hz hmF
    have hStepCfg : otmStepW p (fun flag _ => flag.headD false)
        [A (if otmIsQueryW p (encOTMCfg (cfgAt y z m)) then otmQueryWordW (encOTMCfg (cfgAt y z m)) else [])]
        (encOTMCfg (cfgAt y z m)) = encOTMCfg (cfgAt y z (m + 1)) := by
      rw [otmStepW_enc_of_oracle p A _ (cfgAt y z m) (fun hq => by simp [hq, hqm_eq])]
      dsimp only [cfgAt]; rw [← otm_run_add]
    have hpktLen : (A (if otmIsQueryW p (encOTMCfg (cfgAt y z m)) then otmQueryWordW (encOTMCfg (cfgAt y z m))
        else []) :: pairWord x (pairWord y (pairWord z (pairWord [allZ]
          (pairWord (List.replicate r true) (encOTMCfg (cfgAt y z m))))))).length ≤ Lbd := by
      simp only [List.length_cons, List.length_nil, pairWord_length, hy, hz, List.length_replicate, Lbd]
      omega
    refine ⟨hpktLen, ?_⟩
    cases r with
    | zero => omega
    | succ r' =>
      cases r' with
      | zero =>
          have hF_eq : m + 1 = F := by dsimp [m]; omega
          have hStepCfgF : otmStepW p (fun flag _ => flag.headD false)
              [A (if otmIsQueryW p (encOTMCfg (cfgAt y z m)) then otmQueryWordW (encOTMCfg (cfgAt y z m)) else [])]
              (encOTMCfg (cfgAt y z m)) = encOTMCfg (cfgAt y z F) := by rw [← hF_eq]; exact hStepCfg
          obtain ⟨bRes, hbRes⟩ := htot' x y z hy hz
          have hHaltEq : otmHaltedTrueW p (encOTMCfg (cfgAt y z F)) = bRes := by
            rw [otmHaltedTrueW_enc]; change (OracleTapeMachine.evaluate p A (pairWord x (y ++ z)) F == some true) = bRes
            rw [hbRes]; cases bRes <;> rfl
          let newAllZ := allZ && bRes
          have hNewAllZ : newAllZ = true ↔ ∀ z' : Word, z'.length = mZ → Heller86.natOfWord z ≤ Heller86.natOfWord z' →
              OracleTapeMachine.evaluate p A (pairWord x (y ++ z')) F = some true := by
            dsimp [newAllZ]; rw [Bool.and_eq_true, hAllZ_iff]
            constructor
            · rintro ⟨hPrev, hCur⟩ z' hz' hle
              rcases Nat.lt_or_eq_of_le hle with hlt | heq
              · exact hPrev z' hz' hlt
              · have hzEq : z' = z := by
                  rw [← Heller86.wordOfNat_natOfWord z', hz', ← heq, ← hz, Heller86.wordOfNat_natOfWord z]
                rw [hzEq]; dsimp only [F]; rw [hbRes, hCur]
            · intro hAll; refine ⟨fun z' hz' hlt => hAll z' hz' (Nat.le_of_lt hlt), ?_⟩
              have this := hAll z hz le_rfl; dsimp only [F] at this; rw [hbRes] at this; exact Option.some.inj this
          by_cases hzz : z.all (!·) = true
          · have hz0 : Heller86.natOfWord z = 0 := (all_not_eq_true_iff_natOfWord_zero z).mp hzz
            have hyOK_iff : newAllZ = true ↔ yOK y := by
              rw [hNewAllZ]; constructor
              · intro hA z' hz'; exact hA z' hz' (by omega)
              · intro hY z' hz' _; exact hY z' hz'
            by_cases hna : newAllZ = true
            · have hbOutT : bOut = true := hbOut_iff.mpr ((hL' x).mpr ⟨y, hy, hyOK_iff.mp hna⟩)
              have hfs : fStep (A (if otmIsQueryW p (encOTMCfg (cfgAt y z m))
                    then otmQueryWordW (encOTMCfg (cfgAt y z m)) else []) ::
                    pairWord x (pairWord y (pairWord z (pairWord [allZ]
                      (pairWord (List.replicate 1 true) (encOTMCfg (cfgAt y z m))))))) =
                  pairWord [true] (pairWord [] []) := by
                dsimp only [fStep]; simp only [List.headD_cons, List.tail_cons, fstWord_pairWord, sndWord_pairWord,
                  List.replicate_one, List.tail_cons, List.isEmpty_nil, ↓reduceIte]
                rw [hStepCfgF, hHaltEq]; simp [hzz, newAllZ, hna]
              refine ⟨[true], [], [], by simp, hfs, by rw [hfs]; simp [Lbd], ?_⟩
              have hDone : OTMWhileDone bOut [true] := by rw [hbOutT]; exact Or.inr ⟨rfl, rfl⟩
              cases n' with
              | zero => exact hDone
              | succ _ => exact Or.inl hDone
            · have hnaF : newAllZ = false := Bool.eq_false_iff.mpr hna
              have hnyOK : ¬ yOK y := fun hyk => hna (hyOK_iff.mpr hyk)
              by_cases hyy : y.all (!·) = true
              · have hy0 : Heller86.natOfWord y = 0 := (all_not_eq_true_iff_natOfWord_zero y).mp hyy
                have hn_zero : n' = 0 := by rw [hn_eq, hy0, hz0]; simp
                have hbOutF : bOut = false := Bool.eq_false_iff.mpr fun hb => by
                  obtain ⟨y', hy', hok'⟩ := (hL' x).mp (hbOut_iff.mp hb)
                  rcases Nat.lt_trichotomy (Heller86.natOfWord y') 0 with _ | hy'0 | hgt
                  · omega
                  · have hyEq : y' = y := by
                      dsimp only [mY] at hy
                      rw [← Heller86.wordOfNat_natOfWord y', hy', hy'0, ← hy0, ← hy, Heller86.wordOfNat_natOfWord y]
                    exact hnyOK (hyEq ▸ hok')
                  · exact hNoPrevY y' hy' (hy0 ▸ hgt) hok'
                have hfs : fStep (A (if otmIsQueryW p (encOTMCfg (cfgAt y z m))
                      then otmQueryWordW (encOTMCfg (cfgAt y z m)) else []) ::
                      pairWord x (pairWord y (pairWord z (pairWord [allZ]
                        (pairWord (List.replicate 1 true) (encOTMCfg (cfgAt y z m))))))) =
                    pairWord [] (pairWord [] []) := by
                  dsimp only [fStep]; simp only [List.headD_cons, List.tail_cons, fstWord_pairWord, sndWord_pairWord,
                    List.replicate_one, List.isEmpty_nil, ↓reduceIte]
                  rw [hStepCfgF, hHaltEq]; simp [hzz, newAllZ, hnaF, hyy]
                refine ⟨[], [], [], by simp, hfs, by rw [hfs]; simp [Lbd], ?_⟩
                subst hn_zero; rw [hbOutF]; exact Or.inl ⟨rfl, rfl⟩
              · have hyne0 : Heller86.natOfWord y ≠ 0 := (all_not_eq_true_iff_natOfWord_zero y).not.mp hyy
                have hyz_n : Heller86.natOfWord (decBinWord y) + 1 = Heller86.natOfWord y :=
                  natOfWord_decBinWord (Bool.eq_false_iff.mpr hyy)
                have hnz_eq : ∃ n'', n' = n'' + 1 ∧
                    n'' = (Heller86.natOfWord (decBinWord y) * 2 ^ mZ + Heller86.natOfWord (mZFn x)) * F +
                      (F - 1) := by
                  have hlt : 0 < Heller86.natOfWord y := Nat.pos_of_ne_zero hyne0
                  have h2mZ : Heller86.natOfWord (mZFn x) + 1 = 2 ^ mZ := by
                    dsimp [mZFn, mZ]; rw [natOfWord_replicate_true]
                    have := Nat.one_le_pow mZ 2 (by decide); dsimp [mZ] at this; omega
                  have hnpos : 0 < n' := by
                    have h01 : (0 + 1 - 1 : Nat) = 0 := rfl
                    rw [hn_eq, hz0, h01, Nat.add_zero, Nat.add_zero]
                    exact Nat.mul_pos (Nat.mul_pos hlt (Nat.one_le_pow _ _ (by decide))) h1F
                  refine ⟨n' - 1, (Nat.sub_add_cancel hnpos).symm, ?_⟩
                  have h01 : (0 + 1 - 1 : Nat) = 0 := rfl
                  have hMul : Heller86.natOfWord y * 2 ^ mZ * F =
                      (Heller86.natOfWord (decBinWord y) * 2 ^ mZ + Heller86.natOfWord (mZFn x)) * F + F := by
                    rw [← hyz_n, ← h2mZ]; ring
                  rw [hn_eq, hz0, h01, Nat.add_zero, Nat.add_zero]; omega
                obtain ⟨n'', rfl, hn''⟩ := hnz_eq
                obtain ⟨hC_n, _, hQ_n⟩ := hcfgLen_le (decBinWord y) (mZFn x) 0
                  (by rw [decBinWord_length, hy]) List.length_replicate (Nat.zero_le _)
                have hfs : fStep (A (if otmIsQueryW p (encOTMCfg (cfgAt y z m))
                      then otmQueryWordW (encOTMCfg (cfgAt y z m)) else []) ::
                      pairWord x (pairWord y (pairWord z (pairWord [allZ]
                        (pairWord (List.replicate 1 true) (encOTMCfg (cfgAt y z m))))))) =
                    mkState x (decBinWord y) (mZFn x) true := by
                  dsimp only [fStep]; simp only [List.headD_cons, List.tail_cons, fstWord_pairWord, sndWord_pairWord,
                    List.replicate_one, List.isEmpty_nil, ↓reduceIte]
                  rw [hStepCfgF, hHaltEq]; simp [hzz, newAllZ, hnaF, Bool.eq_false_iff.mpr hyy]
                refine ⟨[false],
                  if otmIsQueryW p (encOTMCfg (cfgAt (decBinWord y) (mZFn x) 0))
                    then otmQueryWordW (encOTMCfg (cfgAt (decBinWord y) (mZFn x) 0)) else [],
                  pairWord x (pairWord (decBinWord y) (pairWord (mZFn x) (pairWord [true]
                    (pairWord (fFn x) (encOTMCfg (cfgAt (decBinWord y) (mZFn x) 0)))))),
                  by simp, hfs, ?_, Or.inr ⟨rfl, ?_,
                  ⟨decBinWord y, mZFn x, true, F, by rw [decBinWord_length, hy], List.length_replicate,
                    h1F, le_rfl, hn'', fun y' hy' hlt' => ?_, ⟨fun _ z' hz' hlt' => ?_, fun _ => rfl⟩, ?_⟩⟩⟩
                · change (encOTMCfg (OracleTapeMachine.initial (pairWord x (decBinWord y ++ mZFn x)))).length ≤ _
                    at hC_n
                  change (otmQueryWordW (encOTMCfg (OracleTapeMachine.initial
                    (pairWord x (decBinWord y ++ mZFn x))))).length ≤ Qbd at hQ_n
                  rw [hfs]; dsimp only [mkState, mZFn, fFn] at hC_n hQ_n ⊢
                  rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length, pairWord_length,
                    pairWord_length, pairWord_length, decBinWord_length, hy, List.length_replicate,
                    List.length_replicate, List.length_singleton]
                  dsimp only [Qbd, Lbd] at hQ_n ⊢; split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
                · split_ifs; exact hQ_n; exact Nat.zero_le _
                · by_cases heqy : Heller86.natOfWord y' = Heller86.natOfWord y
                  · have hyEq : y' = y := by
                      rw [← Heller86.wordOfNat_natOfWord y', hy', heqy, ← hy, Heller86.wordOfNat_natOfWord y]
                    exact hyEq ▸ hnyOK
                  · exact hNoPrevY y' hy' (by omega)
                · dsimp [mZFn, mZ] at hz' hlt' ⊢; rw [natOfWord_replicate_true] at hlt'
                  have hltZ := Heller86.natOfWord_lt z'; rw [hz'] at hltZ; omega
                · rw [Nat.sub_self]
          · have hzzF : z.all (!·) = false := Bool.eq_false_iff.mpr hzz
            have hzne0 : Heller86.natOfWord z ≠ 0 := (all_not_eq_true_iff_natOfWord_zero z).not.mp hzz
            have hz_n : Heller86.natOfWord (decBinWord z) + 1 = Heller86.natOfWord z := natOfWord_decBinWord hzzF
            have hnz_eq : ∃ n'', n' = n'' + 1 ∧
                n'' = (Heller86.natOfWord y * 2 ^ mZ + Heller86.natOfWord (decBinWord z)) * F + (F - 1) := by
              have hnpos : 0 < n' := by
                have h01 : (0 + 1 - 1 : Nat) = 0 := rfl
                rw [hn_eq, h01, Nat.add_zero]
                exact Nat.mul_pos (by omega) h1F
              refine ⟨n' - 1, (Nat.sub_add_cancel hnpos).symm, ?_⟩
              have h01 : (0 + 1 - 1 : Nat) = 0 := rfl
              rw [hn_eq, h01, Nat.add_zero, ← hz_n, ← Nat.add_assoc, Nat.add_mul, Nat.one_mul]; omega
            obtain ⟨n'', rfl, hn''⟩ := hnz_eq
            obtain ⟨hC_n, _, hQ_n⟩ := hcfgLen_le y (decBinWord z) 0 hy (by rw [decBinWord_length, hz]) (Nat.zero_le _)
            have hfs : fStep (A (if otmIsQueryW p (encOTMCfg (cfgAt y z m))
                  then otmQueryWordW (encOTMCfg (cfgAt y z m)) else []) ::
                  pairWord x (pairWord y (pairWord z (pairWord [allZ]
                    (pairWord (List.replicate 1 true) (encOTMCfg (cfgAt y z m))))))) =
                mkState x y (decBinWord z) newAllZ := by
              dsimp only [fStep]; simp only [List.headD_cons, List.tail_cons, fstWord_pairWord, sndWord_pairWord,
                List.replicate_one, List.isEmpty_nil, ↓reduceIte]
              rw [hStepCfgF, hHaltEq]; simp [hzzF, newAllZ]
            refine ⟨[false],
              if otmIsQueryW p (encOTMCfg (cfgAt y (decBinWord z) 0))
                then otmQueryWordW (encOTMCfg (cfgAt y (decBinWord z) 0)) else [],
              pairWord x (pairWord y (pairWord (decBinWord z) (pairWord [newAllZ]
                (pairWord (fFn x) (encOTMCfg (cfgAt y (decBinWord z) 0)))))),
              by simp, hfs, ?_, Or.inr ⟨rfl, ?_,
              ⟨y, decBinWord z, newAllZ, F, hy, by rw [decBinWord_length, hz], h1F, le_rfl, hn'',
                hNoPrevY, hNewAllZ.trans (forall_congr' fun z' => forall_congr' fun _ =>
                  ⟨fun h hlt' => h (by omega), fun h hle => h (by omega)⟩), ?_⟩⟩⟩
            · change (encOTMCfg (OracleTapeMachine.initial (pairWord x (y ++ decBinWord z)))).length ≤ _ at hC_n
              change (otmQueryWordW (encOTMCfg (OracleTapeMachine.initial
                (pairWord x (y ++ decBinWord z))))).length ≤ Qbd at hQ_n
              rw [hfs]; dsimp only [mkState, fFn] at hC_n hQ_n ⊢
              rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length, pairWord_length,
                pairWord_length, pairWord_length, hy, decBinWord_length, hz, List.length_replicate,
                List.length_singleton]
              dsimp only [Qbd, Lbd] at hQ_n ⊢; split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
            · split_ifs; exact hQ_n; exact Nat.zero_le _
            · rw [Nat.sub_self]
      | succ r'' =>
          have hn_eq' : n' = (Heller86.natOfWord y * 2 ^ mZ + Heller86.natOfWord z) * F + (r'' + 1) := by
            simpa using hn_eq
          let n'' := (Heller86.natOfWord y * 2 ^ mZ + Heller86.natOfWord z) * F + r''
          have hn_succ : n' = n'' + 1 := by omega
          rw [hn_succ]
          obtain ⟨hCm1, _, hQm1⟩ := hcfgLen_le y z (m + 1) hy hz (by dsimp [m]; omega)
          have hfs : fStep (A (if otmIsQueryW p (encOTMCfg (cfgAt y z m))
                then otmQueryWordW (encOTMCfg (cfgAt y z m)) else []) ::
                pairWord x (pairWord y (pairWord z (pairWord [allZ]
                  (pairWord (List.replicate (r'' + 2) true) (encOTMCfg (cfgAt y z m))))))) =
              pairWord [false] (pairWord (if otmIsQueryW p (encOTMCfg (cfgAt y z (m + 1)))
                then otmQueryWordW (encOTMCfg (cfgAt y z (m + 1))) else [])
              (pairWord x (pairWord y (pairWord z (pairWord [allZ]
                (pairWord (List.replicate (r'' + 1) true) (encOTMCfg (cfgAt y z (m + 1))))))))) := by
            dsimp only [fStep]; simp only [List.headD_cons, List.tail_cons, fstWord_pairWord, sndWord_pairWord,
              List.replicate_succ, List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rw [hStepCfg]
          refine ⟨[false],
            if otmIsQueryW p (encOTMCfg (cfgAt y z (m + 1)))
              then otmQueryWordW (encOTMCfg (cfgAt y z (m + 1))) else [],
            pairWord x (pairWord y (pairWord z (pairWord [allZ]
              (pairWord (List.replicate (r'' + 1) true) (encOTMCfg (cfgAt y z (m + 1))))))),
            by simp, hfs, ?_, Or.inr ⟨rfl, ?_,
            ⟨y, z, allZ, r'' + 1, hy, hz, by omega, by omega, rfl, hNoPrevY, hAllZ_iff, ?_⟩⟩⟩
          · rw [hfs]; simp only [pairWord_length, hy, hz, List.length_singleton, List.length_replicate, Lbd]
            dsimp only [Qbd] at hQm1; split_ifs; all_goals (try simp only [List.length_nil]); omega
          · split_ifs; exact hQm1; exact Nat.zero_le _
          · simp only [show F - (r'' + 1) = m + 1 by dsimp [m]; omega]
  obtain ⟨hC_0, _, hQ_0⟩ := hcfgLen_le (mYFn x) (mZFn x) 0 List.length_replicate List.length_replicate (Nat.zero_le _)
  let N := 2 ^ mY * 2 ^ mZ * F - 1
  have hInv0 : Inv N (A (if otmIsQueryW p (encOTMCfg (cfgAt (mYFn x) (mZFn x) 0))
      then otmQueryWordW (encOTMCfg (cfgAt (mYFn x) (mZFn x) 0)) else []) ::
      pairWord x (pairWord (mYFn x) (pairWord (mZFn x) (pairWord [true]
        (pairWord (fFn x) (encOTMCfg (cfgAt (mYFn x) (mZFn x) 0))))))) := by
    refine ⟨mYFn x, mZFn x, true, F, List.length_replicate, List.length_replicate, h1F, le_rfl, ?_,
      fun y' hy' hlt' => ?_, ⟨fun _ z' hz' hlt' => ?_, fun _ => rfl⟩, by rw [Nat.sub_self]⟩
    · have h2Y : Heller86.natOfWord (mYFn x) + 1 = 2 ^ mY := by
        dsimp [mYFn, mY]; rw [natOfWord_replicate_true]; have := Nat.one_le_pow mY 2 (by decide); dsimp [mY] at this
        omega
      have h2Z : Heller86.natOfWord (mZFn x) + 1 = 2 ^ mZ := by
        dsimp [mZFn, mZ]; rw [natOfWord_replicate_true]; have := Nat.one_le_pow mZ 2 (by decide); dsimp [mZ] at this
        omega
      have hY1 : 1 ≤ 2 ^ mY := Nat.one_le_pow _ _ (by decide)
      have hZ1 : 1 ≤ 2 ^ mZ := Nat.one_le_pow _ _ (by decide)
      have hpos : 1 ≤ 2 ^ mY * 2 ^ mZ * F := Nat.mul_pos (Nat.mul_pos hY1 hZ1) h1F
      have hMul : 2 ^ mY * 2 ^ mZ = (Heller86.natOfWord (mYFn x) * 2 ^ mZ + Heller86.natOfWord (mZFn x)) + 1 := by
        rw [← h2Y, ← h2Z]; ring
      dsimp only [N]; rw [hMul, Nat.add_mul, Nat.one_mul]; omega
    · dsimp [mYFn, mY] at hy' hlt' ⊢; rw [natOfWord_replicate_true] at hlt'
      have hltY := Heller86.natOfWord_lt y'; rw [hy'] at hltY; omega
    · dsimp [mZFn, mZ] at hz' hlt' ⊢; rw [natOfWord_replicate_true] at hlt'
      have hltZ := Heller86.natOfWord_lt z'; rw [hz'] at hltZ; omega
  have hI0 : fInit x = pairWord [false] (pairWord
      (if otmIsQueryW p (encOTMCfg (cfgAt (mYFn x) (mZFn x) 0))
        then otmQueryWordW (encOTMCfg (cfgAt (mYFn x) (mZFn x) 0)) else [])
      (pairWord x (pairWord (mYFn x) (pairWord (mZFn x) (pairWord [true]
        (pairWord (fFn x) (encOTMCfg (cfgAt (mYFn x) (mZFn x) 0)))))))) := rfl
  obtain ⟨fuel, hf, he⟩ := hCW A x bOut N Qbd Lbd Inv [false]
    (if otmIsQueryW p (encOTMCfg (cfgAt (mYFn x) (mZFn x) 0))
      then otmQueryWordW (encOTMCfg (cfgAt (mYFn x) (mZFn x) 0)) else [])
    (pairWord x (pairWord (mYFn x) (pairWord (mZFn x) (pairWord [true]
      (pairWord (fFn x) (encOTMCfg (cfgAt (mYFn x) (mZFn x) 0)))))))
    (by simp) hI0 hIL
    (Or.inr ⟨rfl, by split_ifs; exact hQ_0; exact Nat.zero_le _, hInv0⟩)
    hstep
  let E := C_E * (x.length + 2) ^ D_E
  have h1D : 1 ≤ D_E := le_trans (le_max_right kt₀ 1) (le_max_right _ _)
  have hP1 : 1 ≤ (x.length + 2) ^ D_E := Nat.one_le_pow _ _ (by omega)
  have hxD : x.length + 2 ≤ (x.length + 2) ^ D_E := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ x.length + 2) h1D
  have hmY_le : mY ≤ yc * (x.length + 2) ^ D_E := by
    dsimp [mY, Heller86.polyBound]
    exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hmZ_le : mZ ≤ zc * (x.length + 2) ^ D_E := by
    dsimp [mZ, Heller86.polyBound]
    exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))))
  have hF_le : F ≤ ct * (x.length + 2) ^ D_E := by
    dsimp [F, otmPolyFuel]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hE_pow : E ≤ 2 ^ E := Nat.lt_two_pow_self.le
  have hF_E : F ≤ 2 ^ E :=
    le_trans hF_le (le_trans (by dsimp [E, C_E]; nlinarith only [hP1]) hE_pow)
  have h2YZF : 2 ^ mY * 2 ^ mZ * F ≤ 2 ^ (mY + mZ + E) := by
    rw [Nat.pow_add, Nat.pow_add]; exact Nat.mul_le_mul_left _ hF_E
  have hNE : N ≤ 2 ^ (E + E) := by
    have hSum : mY + mZ ≤ E := by
      dsimp [E, C_E]; nlinarith only [hmY_le, hmZ_le, hP1]
    exact le_trans (Nat.sub_le _ _) (le_trans h2YZF (Nat.pow_le_pow_right (by decide) (by omega)))
  have hx_E : x.length ≤ 2 ^ (E + E) := by
    have hxE : x.length ≤ E := by dsimp [E, C_E]; nlinarith only [hxD, hP1]
    exact le_trans hxE (le_trans hE_pow (Nat.pow_le_pow_right (by decide) (by omega)))
  have hL_E : Lbd ≤ 2 ^ (2 * E + 4) := by
    have hL_le_E : Lbd ≤ E := by
      dsimp [Lbd, E, C_E]; nlinarith only [hmY_le, hmZ_le, hF_le, hxD, hP1]
    exact le_trans hL_le_E (le_trans hE_pow (Nat.pow_le_pow_right (by decide) (by omega)))
  have h1E : 1 ≤ 2 * E + 4 := by omega
  have hBound := otmCore_le_expFuel_wide (c1 := c1) (d1 := d1) (c2 := c2) (d2 := d2)
    (xLen := x.length) (N := N) (Qbd := Qbd) (Lbd := Lbd) h1E
    (le_trans hx_E (Nat.pow_le_pow_right (by decide) (by omega)))
    (le_trans hNE (Nat.pow_le_pow_right (by decide) (by omega)))
    (le_trans (by dsimp [Qbd, Lbd]; omega) hL_E) hL_E
  have hExpLe : (3 * M + max d1 d2 + 3) * (2 * E + 4) ≤
      (3 * M + max d1 d2 + 3) * (2 * C_E + 4) * (x.length + 2) ^ D_E := by
    have hE24 : 2 * E + 4 ≤ (2 * C_E + 4) * (x.length + 2) ^ D_E := by dsimp [E]; nlinarith only [hP1]
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hE24
  change _ ≤ 2 ^ ((3 * M + max d1 d2 + 3) * (2 * E + 4)) at hBound
  have h1 : fuel ≤ 2 ^ ((3 * M + max d1 d2 + 3) * (2 * E + 4)) := le_trans hf hBound
  have h2 : 2 ^ ((3 * M + max d1 d2 + 3) * (2 * E + 4)) ≤
      otmExpFuel ((3 * M + max d1 d2 + 3) * (2 * C_E + 4)) D_E x.length := by
    unfold otmExpFuel; exact Nat.pow_le_pow_right (by omega) hExpLe
  exact ⟨bOut, otm_evaluate_mono Q A x (le_trans h1 h2) he, hbOut_iff⟩

/-! ### Step-Charged `BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A} ⊆ EXP^A` -/

private def symToNat : BinaryMachine.Symbol → Nat
  | none => 0
  | some false => 1
  | some true => 2

private def natToSym : Nat → BinaryMachine.Symbol
  | 0 => none
  | 1 => some false
  | _ => some true

private theorem natToSym_symToNat (s : BinaryMachine.Symbol) : natToSym (symToNat s) = s := by
  cases s with | none => rfl | some b => cases b <;> rfl

private def encSymListNat : List BinaryMachine.Symbol → Word
  | [] => []
  | none :: xs => false :: false :: encSymListNat xs
  | some false :: xs => true :: false :: encSymListNat xs
  | some true :: xs => true :: true :: encSymListNat xs

private def decSymListNat : Word → List BinaryMachine.Symbol
  | false :: false :: xs => none :: decSymListNat xs
  | true :: false :: xs => some false :: decSymListNat xs
  | true :: true :: xs => some true :: decSymListNat xs
  | _ => []

private theorem decSymListNat_enc (xs : List BinaryMachine.Symbol) :
    decSymListNat (encSymListNat xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
      cases a with
      | none => simp [encSymListNat, decSymListNat, ih]
      | some b => cases b <;> simp [encSymListNat, decSymListNat, ih]

private def encTapeNat (t : BinaryMachine.TapeData) : Nat :=
  Nat.pair (symToNat t.2.1)
    (Nat.pair (Heller86.encodeWord (encSymListNat t.1))
      (Heller86.encodeWord (encSymListNat t.2.2)))

private def decTapeNat (n : Nat) : BinaryMachine.TapeData :=
  (decSymListNat (Heller86.decodeWord n.unpair.2.unpair.1),
   natToSym n.unpair.1,
   decSymListNat (Heller86.decodeWord n.unpair.2.unpair.2))

private theorem decTapeNat_enc (t : BinaryMachine.TapeData) : decTapeNat (encTapeNat t) = t := by
  rcases t with ⟨l, h, r⟩
  simp [decTapeNat, encTapeNat, natToSym_symToNat, decSymListNat_enc]

private def encCfgNat (c : OracleTapeMachine.Config) : Nat :=
  Nat.pair c.1 (Nat.pair (encTapeNat c.2.1) (encTapeNat c.2.2))

private def decCfgNat (n : Nat) : OracleTapeMachine.Config :=
  (n.unpair.1, (decTapeNat n.unpair.2.unpair.1, decTapeNat n.unpair.2.unpair.2))

private theorem decCfgNat_enc (c : OracleTapeMachine.Config) : decCfgNat (encCfgNat c) = c := by
  rcases c with ⟨q, t1, t2⟩
  simp [decCfgNat, encCfgNat, decTapeNat_enc]

/-- Lift a step-charged `OracleTapeMachine.Program` with polynomial step budget `otmPolyFuel ct kt`
to a `Heller86.OracleMachine` preserving `maxQueryLen ≤ stepBound` and identical execution. -/
def otmToOracleMachine (p : OracleTapeMachine.Program) (ct kt : Nat) : Heller86.OracleMachine where
  stepBound n := otmPolyFuel ct kt n
  maxQueryLen n := otmPolyFuel ct kt n
  initState := 0
  step x aux st :=
    let cfg := if st = 0 then OracleTapeMachine.initial (pairWord x aux) else decCfgNat (st - 1)
    match OracleTapeMachine.machine p cfg with
    | .halt b => .halt (b.getD false)
    | .step d => .silent (encCfgNat d + 1)
    | .query q next => .query q (encCfgNat (next false) + 1) (encCfgNat (next true) + 1)

private theorem otmToOracleMachine_execSteps (p : OracleTapeMachine.Program) (A : Heller86.Oracle)
    (ct kt : Nat) (x aux : Word) :
    ∀ (fuel : Nat) (s : OracleTapeMachine.Config) (st : Nat) (b : Bool),
      ((st = 0 ∧ s = OracleTapeMachine.initial (pairWord x aux)) ∨ st = encCfgNat s + 1) →
      fuel + OracleTapeMachine.weight s.2.2 ≤ otmPolyFuel ct kt x.length →
      OracleFuel.output (OracleTapeMachine.machine p) (OracleTapeMachine.run p A fuel s) = some b →
      (Heller86.execSteps (otmToOracleMachine p ct kt) A x aux fuel st).1 = b := by
  intro fuel
  induction fuel with
  | zero =>
      intro s st b hst _ hout
      have hcfg : (if st = 0 then OracleTapeMachine.initial (pairWord x aux) else decCfgNat (st - 1)) = s := by
        rcases hst with ⟨rfl, rfl⟩ | rfl
        · rfl
        · simp [decCfgNat_enc]
      change OracleFuel.output (OracleTapeMachine.machine p) s = some b at hout
      unfold OracleFuel.output at hout
      cases hm : OracleTapeMachine.machine p s with
      | halt ob =>
          rw [hm] at hout
          rcases ob with _ | b'
          · simp at hout
          · cases Option.some.inj hout
            unfold Heller86.execSteps
            have hstep : (otmToOracleMachine p ct kt).step x aux st = .halt b := by
              dsimp only [otmToOracleMachine]; rw [hcfg, hm]; rfl
            rw [hstep]
      | step _ => rw [hm] at hout; simp at hout
      | query _ _ => rw [hm] at hout; simp at hout
  | succ fuel ih =>
      intro s st b hst hwt hout
      have hcfg : (if st = 0 then OracleTapeMachine.initial (pairWord x aux) else decCfgNat (st - 1)) = s := by
        rcases hst with ⟨rfl, rfl⟩ | rfl
        · rfl
        · simp [decCfgNat_enc]
      have hres := OracleTapeMachine.machine_resources p s
      cases hm : OracleTapeMachine.machine p s with
      | halt ob =>
          rw [OracleTapeMachine.run, hm] at hout
          unfold OracleFuel.output at hout; rw [hm] at hout
          rcases ob with _ | b'
          · simp at hout
          · cases Option.some.inj hout
            unfold Heller86.execSteps
            have hstep : (otmToOracleMachine p ct kt).step x aux st = .halt b := by
              dsimp only [otmToOracleMachine]; rw [hcfg, hm]; rfl
            rw [hstep]
      | step d =>
          rw [OracleTapeMachine.run, hm] at hout
          rw [hm] at hres
          unfold Heller86.execSteps
          have hstep : (otmToOracleMachine p ct kt).step x aux st = .silent (encCfgNat d + 1) := by
            dsimp only [otmToOracleMachine]; rw [hcfg, hm]
          rw [hstep]
          exact ih d (encCfgNat d + 1) b (Or.inr rfl) (by omega) hout
      | query q next =>
          rw [OracleTapeMachine.run, hm] at hout
          rw [hm] at hres
          have hqLen : q.length ≤ (otmToOracleMachine p ct kt).maxQueryLen x.length := by
            change q.length ≤ otmPolyFuel ct kt x.length; omega
          unfold Heller86.execSteps
          have hstep : (otmToOracleMachine p ct kt).step x aux st =
              .query q (encCfgNat (next false) + 1) (encCfgNat (next true) + 1) := by
            dsimp only [otmToOracleMachine]; rw [hcfg, hm]
          rw [hstep]; simp only [hqLen, ↓reduceIte]
          cases hAq : A q
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih (next false) (encCfgNat (next false) + 1) b (Or.inr rfl)
              (by rw [hres.2 false]; omega) (by simpa [hAq] using hout)
          · simp only [↓reduceIte]
            exact ih (next true) (encCfgNat (next true) + 1) b (Or.inr rfl)
              (by rw [hres.2 true]; omega) (by simpa [hAq] using hout)

/-- Exact operational equivalence between `OracleTapeMachine.evaluate` and
`Heller86.runMachine (otmToOracleMachine p ct kt)`. -/
theorem otmToOracleMachine_spec (p : OracleTapeMachine.Program) (A : Heller86.Oracle)
    (ct kt : Nat) (x aux : Word) (b : Bool)
    (hev : OracleTapeMachine.evaluate p A (pairWord x aux) (otmPolyFuel ct kt x.length) = some b) :
    Heller86.runMachine (otmToOracleMachine p ct kt) A x aux = b := by
  unfold Heller86.runMachine Heller86.runMachinePair
  change (Heller86.execSteps (otmToOracleMachine p ct kt) A x aux (otmPolyFuel ct kt x.length) 0).1 = b
  have hwt0 : OracleTapeMachine.weight (OracleTapeMachine.initial (pairWord x aux)).2.2 = 0 := by
    simp [OracleTapeMachine.initial, OracleTapeMachine.blank, OracleTapeMachine.weight, OracleTapeMachine.cells]
  exact otmToOracleMachine_execSteps p A ct kt x aux (otmPolyFuel ct kt x.length)
    (OracleTapeMachine.initial (pairWord x aux)) 0 b (Or.inl ⟨rfl, rfl⟩) (by rw [hwt0]; omega) hev

private theorem core_unaryLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (f u).length true) := by
  have wf := Classical.choice hf
  let st : Bool → Word → Word → Word := fun _ acc _ =>
    if (fstWord acc).isEmpty then acc else pairWord (fstWord acc).tail (true :: sndWord acc)
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hst : CorePolyTimeFn (fun p => st ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_consBit_of hout true))).of_eq fun p => by
      dsimp only [st]; cases (fstWord (fstWord (sndWord p))).isEmpty <;> rfl
  have hloop := core_loopBits_bounded (stepFn := st) hf (core_pair hf (core_const [])) hst
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (f u).length)
    (2 * wf.coeff + 2) wf.deg (fun u => ⟨f u, [], rfl, Nat.add_zero _⟩)
    (fun u _ _ ⟨rem, out, haccEq, hl⟩ => by
      subst haccEq; have hfl := wf.len_le u; have h1p := Nat.one_le_pow wf.deg (u.length + 1) (Nat.succ_pos _)
      refine ⟨by rw [pairWord_length]; nlinarith, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [st], hl⟩
      | cons _ rs =>
          exact ⟨rs, true :: out, by simp [st], by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfd : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => st b a u) (pairWord rem out) = pairWord [] (List.replicate xs.length true ++ out) := by
    intro xs; induction xs with
    | nil => intro rem out u h; cases rem with | nil => simp | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem out u h; cases rem with
        | nil => simp at h
        | cons _ rs =>
            simp only [List.foldl_cons, st, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [ih rs (true :: out) u (Nat.succ.inj h), List.length_cons, List.replicate_succ', List.append_assoc]
            simp
  exact (core_snd_of hloop).of_eq fun u => by simpa [List.append_nil] using congrArg sndWord (hfd (f u) (f u) [] u rfl)

private theorem core_mulLenRep {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => List.replicate ((f u).length * (g u).length) true) := by
  have wf := Classical.choice hf; have wg := Classical.choice hg
  have hgu := core_unaryLen hg
  let st : Bool → Word → Word → Word := fun _ acc u =>
    if (fstWord acc).isEmpty then acc else pairWord (fstWord acc).tail (List.replicate (g u).length true ++ sndWord acc)
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hst : CorePolyTimeFn (fun p => st ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_append (core_comp hgu (core_snd_of core_snd)) hout))).of_eq fun p => by
      dsimp only [st]; cases (fstWord (fstWord (sndWord p))).isEmpty <;> rfl
  have hloop := core_loopBits_bounded (stepFn := st) hf (core_pair hf (core_const [])) hst
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧
      rem.length ≤ (f u).length ∧ rem.length * (g u).length + out.length ≤ (f u).length * (g u).length)
    (2 * wf.coeff + wf.coeff * wg.coeff + 2) (wf.deg + wg.deg)
    (fun u => ⟨f u, [], rfl, le_rfl, by simp⟩)
    (fun u _ _ ⟨rem, out, haccEq, hrle, hmul⟩ => by
      subst haccEq; have hfl := wf.len_le u; have hgl := wg.len_le u
      have h1p := Nat.one_le_pow (wf.deg + wg.deg) (u.length + 1) (Nat.succ_pos _)
      have hfr : (f u).length ≤ wf.coeff * (u.length + 1) ^ (wf.deg + wg.deg) :=
        le_trans hfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
      have hprod : (f u).length * (g u).length ≤ (wf.coeff * wg.coeff) * (u.length + 1) ^ (wf.deg + wg.deg) := by
        rw [Nat.pow_add]; calc
          (f u).length * (g u).length ≤ (wf.coeff * (u.length + 1) ^ wf.deg) * (wg.coeff * (u.length + 1) ^ wg.deg) :=
            Nat.mul_le_mul hfl hgl
          _ = (wf.coeff * wg.coeff) * ((u.length + 1) ^ wf.deg * (u.length + 1) ^ wg.deg) := by ring
      refine ⟨by rw [pairWord_length]; nlinarith, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [st], hrle, hmul⟩
      | cons _ rs =>
          refine ⟨rs, List.replicate (g u).length true ++ out, by simp [st], by simp at hrle; omega, ?_⟩
          simp only [List.length_append, List.length_replicate]
          simp only [List.length_cons, Nat.succ_mul] at hmul; omega)
  have hfd : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => st b a u) (pairWord rem out) =
        pairWord [] (List.replicate (xs.length * (g u).length) true ++ out) := by
    intro xs; induction xs with
    | nil => intro rem out u h; cases rem with | nil => simp | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem out u h; cases rem with
        | nil => simp at h
        | cons _ rs =>
            simp only [List.foldl_cons, st, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [ih rs (List.replicate (g u).length true ++ out) u (Nat.succ.inj h),
              List.length_cons, Nat.succ_mul, ← List.append_assoc, List.replicate_add]
  exact (core_snd_of hloop).of_eq fun u => by simpa [List.append_nil] using congrArg sndWord (hfd (f u) (f u) [] u rfl)

private theorem accLength_drop_not_isEmpty_iff {l : Word} {s : Nat} :
    (!(l.drop s).isEmpty) = true ↔ s < l.length := by
  rw [Bool.not_eq_true', List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil, List.length_drop]
  omega

private def otmAmpRFn (rc rd : Nat) (inp : Word) : Word :=
  List.replicate (Heller86.polyBound rc rd (fstWord inp).length) true

private def otmAmpSFn (rc rd : Nat) (inp : Word) : Word :=
  List.replicate (8 * (otmAmpRFn rc rd inp ++ List.replicate 10 true).length) true

private def otmAmpTFn (rc rd : Nat) (inp : Word) : Word :=
  List.replicate (2 * (otmAmpSFn rc rd inp).length) true

private def otmAmpMFn (rc rd : Nat) (inp : Word) : Word :=
  List.replicate ((otmAmpTFn rc rd inp).length * (otmAmpRFn rc rd inp).length) true

private def otmAmpKFn (rc rd : Nat) (inp : Word) : Word :=
  true :: otmAmpMFn rc rd inp

private def otmAmpFFn (ct kt : Nat) (inp : Word) : Word :=
  List.replicate (otmPolyFuel ct kt (fstWord inp).length) true

private theorem otmAmpRFn_poly (rc rd : Nat) : CorePolyTimeFn (otmAmpRFn rc rd) :=
  core_hellerPolyBudget_of rc rd core_fst

private theorem otmAmpSFn_poly (rc rd : Nat) : CorePolyTimeFn (otmAmpSFn rc rd) :=
  core_mulLenRep (core_const (List.replicate 8 true))
    (core_append (otmAmpRFn_poly rc rd) (core_const (List.replicate 10 true)))

private theorem otmAmpTFn_poly (rc rd : Nat) : CorePolyTimeFn (otmAmpTFn rc rd) :=
  core_mulLenRep (core_const [true, true]) (otmAmpSFn_poly rc rd)

private theorem otmAmpMFn_poly (rc rd : Nat) : CorePolyTimeFn (otmAmpMFn rc rd) :=
  core_mulLenRep (otmAmpTFn_poly rc rd) (otmAmpRFn_poly rc rd)

private theorem otmAmpKFn_poly (rc rd : Nat) : CorePolyTimeFn (otmAmpKFn rc rd) :=
  core_consBit_of (otmAmpMFn_poly rc rd) true

private theorem otmAmpFFn_poly (ct kt : Nat) : CorePolyTimeFn (otmAmpFFn ct kt) :=
  core_polyBudget_mul ct kt core_fst

private def otmAmpMkConsts (x zU rU sU tU mU fU : Word) : Word :=
  pairWord x (pairWord zU (pairWord rU (pairWord sU (pairWord tU (pairWord mU fU)))))

private def otmAmpMkTrial (p : OracleTapeMachine.Program)
    (yTail cjTail kCtr iCtr accU consts : Word) : Word :=
  let x := fstWord consts; let rU := fstWord (sndWord (sndWord consts))
  let fU := sndWord (sndWord (sndWord (sndWord (sndWord (sndWord consts)))))
  let cfg := encOTMCfg (OracleTapeMachine.initial (pairWord x (cjTail.take rU.length)))
  pairWord [false] (pairWord (if otmIsQueryW p cfg then otmQueryWordW cfg else [])
    (pairWord (pairWord yTail (pairWord cjTail (pairWord kCtr (pairWord iCtr
      (pairWord accU (pairWord fU cfg)))))) consts))

private theorem otmAmpMkTrial_poly (p : OracleTapeMachine.Program)
    {fy fcj fk fi fa fcon : Word → Word}
    (hfy : CorePolyTimeFn fy) (hfcj : CorePolyTimeFn fcj) (hfk : CorePolyTimeFn fk)
    (hfi : CorePolyTimeFn fi) (hfa : CorePolyTimeFn fa) (hfcon : CorePolyTimeFn fcon) :
    CorePolyTimeFn (fun u => otmAmpMkTrial p (fy u) (fcj u) (fk u) (fi u) (fa u) (fcon u)) := by
  let fx := core_fst_of hfcon; let frU := core_fst_of (core_snd_of (core_snd_of hfcon))
  let ffU := core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of hfcon)))))
  have hcfg : CorePolyTimeFn (fun u =>
      encOTMCfg (OracleTapeMachine.initial (pairWord (fstWord (fcon u))
        ((fcj u).take (fstWord (sndWord (sndWord (fcon u)))).length)))) :=
    (core_comp core_otmInitFst (core_pair (core_pair fx (core_takeW_of hfcj frU)) (core_const []))).of_eq
      fun u => by simp only [fstWord_pairWord]
  have hq : CorePolyTimeFn (fun u => [otmIsQueryW p (encOTMCfg (OracleTapeMachine.initial
      (pairWord (fstWord (fcon u)) ((fcj u).take (fstWord (sndWord (sndWord (fcon u)))).length))))]) :=
    core_comp (core_otmIsQueryW p) hcfg
  exact (core_pair (core_const [false]) (core_pair (core_iteBool hq (core_comp core_otmQueryWordW hcfg)
    (core_const [])) (core_pair (core_pair hfy (core_pair hfcj (core_pair hfk (core_pair hfi
      (core_pair hfa (core_pair ffU hcfg)))))) hfcon))).of_eq fun _ => rfl

private def otmAmpFInit (rc rd ct kt yc yd : Nat) (p : OracleTapeMachine.Program)
    (inp : Word) : Word :=
  let x := fstWord inp; let yz := sndWord inp
  let yU := otmAmpRFn yc yd inp; let rU := otmAmpRFn rc rd inp; let sU := otmAmpSFn rc rd inp
  let tU := otmAmpTFn rc rd inp; let mU := otmAmpMFn rc rd inp
  let kU := otmAmpKFn rc rd inp; let fU := otmAmpFFn ct kt inp
  let y0 := yz.take yU.length
  let zU := (yz.drop yU.length).take mU.length
  let cj0 := Heller86.xorWord zU (y0.take mU.length)
  otmAmpMkTrial p y0 cj0 kU tU [] (otmAmpMkConsts x zU rU sU tU mU fU)

private theorem otmAmpFInit_poly (rc rd ct kt yc yd : Nat) (p : OracleTapeMachine.Program) :
    CorePolyTimeFn (otmAmpFInit rc rd ct kt yc yd p) := by
  let hyL := otmAmpRFn_poly yc yd
  let hm := otmAmpMFn_poly rc rd
  let hy0 := core_takeW_of core_snd hyL
  let hzU := core_takeW_of (core_dropW_of core_snd hyL) hm
  let hcj0 := core_xorWord_of hzU (core_takeW_of hy0 hm)
  let hconsts := core_pair core_fst (core_pair hzU (core_pair (otmAmpRFn_poly rc rd) (core_pair
    (otmAmpSFn_poly rc rd) (core_pair (otmAmpTFn_poly rc rd) (core_pair hm (otmAmpFFn_poly ct kt))))))
  exact (otmAmpMkTrial_poly p hy0 hcj0 (otmAmpKFn_poly rc rd) (otmAmpTFn_poly rc rd)
    (core_const []) hconsts).of_eq fun _ => rfl

private def otmAmpFStep (p : OracleTapeMachine.Program) (pkt : Word) : Word :=
  let st := fstWord pkt.tail; let consts := sndWord pkt.tail
  let yTail := fstWord st; let st1 := sndWord st
  let cjTail := fstWord st1; let st2 := sndWord st1
  let kCtr := fstWord st2; let st3 := sndWord st2
  let iCtr := fstWord st3; let st4 := sndWord st3
  let accU := fstWord st4; let st5 := sndWord st4
  let remF := fstWord st5; let cfg := sndWord st5
  let c1 := sndWord consts; let zU := fstWord c1; let c2 := sndWord c1
  let rU := fstWord c2; let c3 := sndWord c2; let sU := fstWord c3
  let c4 := sndWord c3; let tU := fstWord c4; let mU := fstWord (sndWord c4)
  let cfg1 := otmStepW p (fun flag _ => flag.headD false) [pkt.headD false] cfg
  let remF1 := remF.tail
  if remF1.isEmpty then
    let newAcc := if otmHaltedTrueW p cfg1 then true :: accU else accU
    let iCtr1 := iCtr.tail
    if iCtr1.isEmpty then
      if !(newAcc.drop sU.length).isEmpty then pairWord [true] (pairWord [] [])
      else
        let kCtr1 := kCtr.tail
        if kCtr1.isEmpty then pairWord [] (pairWord [] [])
        else
          let yTail1 := yTail.drop mU.length
          let cj1 := Heller86.xorWord zU (yTail1.take mU.length)
          otmAmpMkTrial p yTail1 cj1 kCtr1 tU [] consts
    else otmAmpMkTrial p yTail (cjTail.drop rU.length) kCtr iCtr1 newAcc consts
  else
    pairWord [false] (pairWord (if otmIsQueryW p cfg1 then otmQueryWordW cfg1 else [])
      (pairWord (pairWord yTail (pairWord cjTail (pairWord kCtr (pairWord iCtr
        (pairWord accU (pairWord remF1 cfg1)))))) consts))

private theorem otmAmpFStep_poly (p : OracleTapeMachine.Program) :
    CorePolyTimeFn (otmAmpFStep p) := by
  let hbody := core_tailW_of core_id
  let hst := core_fst_of hbody; let hcon := core_snd_of hbody
  let hyT := core_fst_of hst; let hst1 := core_snd_of hst
  let hcjT := core_fst_of hst1; let hst2 := core_snd_of hst1
  let hkC := core_fst_of hst2; let hst3 := core_snd_of hst2
  let hiC := core_fst_of hst3; let hst4 := core_snd_of hst3
  let haccU := core_fst_of hst4; let hst5 := core_snd_of hst4
  let hremF := core_fst_of hst5; let hcfg := core_snd_of hst5
  let hc1 := core_snd_of hcon; let hzU := core_fst_of hc1
  let hc2 := core_snd_of hc1; let hrU := core_fst_of hc2
  let hc3 := core_snd_of hc2; let hsU := core_fst_of hc3
  let hc4 := core_snd_of hc3; let htU := core_fst_of hc4
  let hmU := core_fst_of (core_snd_of hc4)
  have hO' : CorePolyTimeFn (fun z => [(fun flag _ : Word => flag.headD false) (fstWord z) (sndWord z)]) :=
    (core_ite core_fst (core_const [true]) (core_const [false])).of_eq fun z => by
      rcases fstWord z with _ | ⟨_ | _, _⟩ <;> simp
  have hflag : CorePolyTimeFn (fun pkt : Word => [pkt.headD false]) :=
    (core_ite core_id (core_const [true]) (core_const [false])).of_eq fun pkt => by
      cases pkt with | nil => rfl | cons b _ => cases b <;> rfl
  have hcfg1 : CorePolyTimeFn (fun pkt => otmStepW p (fun flag _ => flag.headD false) [pkt.headD false]
      (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (fstWord pkt.tail)))))))) :=
    core_comp (core_otmStepW_local p hO') (core_pair hflag hcfg)
  have hh1 : CorePolyTimeFn (fun pkt => [otmHaltedTrueW p (otmStepW p (fun flag _ => flag.headD false)
      [pkt.headD false] (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (fstWord pkt.tail))))))))]) :=
    core_comp (core_otmHaltedTrueW_local p) hcfg1
  have hnewAcc : CorePolyTimeFn (fun pkt =>
      if otmHaltedTrueW p (otmStepW p (fun flag _ => flag.headD false) [pkt.headD false]
          (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (fstWord pkt.tail))))))))
        then true :: fstWord (sndWord (sndWord (sndWord (sndWord (fstWord pkt.tail)))))
        else fstWord (sndWord (sndWord (sndWord (sndWord (fstWord pkt.tail)))))) :=
    core_iteBool hh1 (core_consBit_of haccU true) haccU
  have hiC1 := core_tailW_of hiC
  have hkC1 := core_tailW_of hkC
  have hyT1 := core_dropW_of hyT hmU
  have hcj1Shift := core_xorWord_of hzU (core_takeW_of hyT1 hmU)
  have hNextShift := otmAmpMkTrial_poly p hyT1 hcj1Shift hkC1 htU (core_const []) hcon
  have hNextTrial := otmAmpMkTrial_poly p hyT (core_dropW_of hcjT hrU) hkC hiC1 hnewAcc hcon
  have hq1 : CorePolyTimeFn (fun pkt => [otmIsQueryW p (otmStepW p (fun flag _ => flag.headD false)
      [pkt.headD false] (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (fstWord pkt.tail))))))))]) :=
    core_comp (core_otmIsQueryW p) hcfg1
  have hCont := core_pair (core_const [false]) (core_pair
    (core_iteBool hq1 (core_comp core_otmQueryWordW hcfg1) (core_const []))
    (core_pair (core_pair hyT (core_pair hcjT (core_pair hkC (core_pair hiC
      (core_pair haccU (core_pair (core_tailW_of hremF) hcfg1)))))) hcon))
  refine (core_ite (core_isNil_of (core_tailW_of hremF))
    (core_ite (core_isNil_of hiC1)
      (core_ite (core_isNil_of (core_dropW_of hnewAcc hsU))
        (core_ite (core_isNil_of hkC1) (core_const (pairWord [] (pairWord [] []))) hNextShift)
        (core_const (pairWord [true] (pairWord [] []))))
      hNextTrial)
    hCont).of_eq fun pkt => ?_
  have hite_nil : ∀ (w a b : Word),
      (if ([w.isEmpty].head? == some true) = true then a else b) =
        if w.isEmpty = true then a else b := fun w a b => by cases w.isEmpty <;> rfl
  simp only [hite_nil]
  dsimp only [otmAmpFStep]
  cases hR : (fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (fstWord pkt.tail))))))).tail.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    cases hH : otmHaltedTrueW p (otmStepW p (fun flag _ => flag.headD false) [pkt.headD false]
      (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (fstWord pkt.tail))))))))
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hI : (fstWord (sndWord (sndWord (sndWord (fstWord pkt.tail))))).tail.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        cases hD : (List.drop _ _).isEmpty
        · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem otmAmpK0_bounds (yc zc rc ct pL : Nat) :
    let K0 := 200 * (yc + zc + 20 * rc + ct + pL + 100) + zc * (16 * rc + 160) * ct
    2 + yc + zc ≤ K0 ∧
    zc * (16 * rc + 160) * ct ≤ K0 ∧
    2 + rc + ct + 2 ≤ K0 ∧
    60 * (1 + yc + zc + rc + (8 * rc + 80) + (16 * rc + 160) + zc + zc + ct + pL +
      (2 + rc + ct + 2)) + 500 ≤ K0 := by
  intro K0; dsimp only [K0]; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem otmAmpVerify_spec (p : OracleTapeMachine.Program) (rc rd ct kt : Nat) (hct : 1 ≤ ct) :
    let zc := (16 * rc + 160) * rc + 1; let zd := 2 * rd
    let yc := zc * zc; let yd := 4 * rd
    ∃ (Q : OracleTapeMachine.Program) (K D : Nat),
      ∀ (A : Heller86.Oracle),
      (∀ x r : Word, r.length = Heller86.polyBound rc rd x.length →
        ∃ b : Bool, OracleTapeMachine.evaluate p A (pairWord x r) (otmPolyFuel ct kt x.length) = some b) →
      ∀ (x y z : Word), y.length = Heller86.polyBound yc yd x.length →
        z.length = Heller86.polyBound zc zd x.length →
        let M := otmToOracleMachine p ct kt
        let rLen := Heller86.polyBound rc rd x.length
        let s := 8 * (rLen + 10); let m' := 2 * s * rLen; let k := m' + 1
        ∃ bOut : Bool,
          (bOut = true ↔ ∃ j : Fin k, Heller86.ampAccept M A x rLen s
            (Heller86.xorWord (z.take m') ((y.drop (j.val * m')).take m')) = true) ∧
          OracleTapeMachine.evaluate Q A (pairWord x (y ++ z)) (otmPolyFuel K D x.length) = some bOut := by
  intro zc zd yc yd
  obtain ⟨Q, c1, d1, c2, d2, _, _, hCW⟩ := otmCoreWhile_core
    (otmAmpFInit rc rd ct kt yc yd p) (otmAmpFStep p)
    (otmAmpFInit_poly rc rd ct kt yc yd p) (otmAmpFStep_poly p)
  let K0 := 200 * (yc + zc + 20 * rc + ct + p.length + 100) + zc * (16 * rc + 160) * ct
  let D0 := yd + zd + max kt 1
  refine ⟨Q, (K0 + 3) * ((c1 + c2 + 8020) * (K0 + 10) ^ (max d1 d2 + 2)) + 2, D0 * (max d1 d2 + 3), ?_⟩
  · intro A htot x y z hy hz M rLen s m' k
    let T := 2 * s
    let yLen := Heller86.polyBound yc yd x.length; let zLen := Heller86.polyBound zc zd x.length
    let F := otmPolyFuel ct kt x.length
    have h1F : 1 ≤ F := by
      dsimp [F, otmPolyFuel]; exact Nat.mul_pos hct (Nat.one_le_pow _ _ (by omega))
    have h1T : 1 ≤ T := by dsimp [T, s]; omega
    have h1k : 1 ≤ k := by dsimp [k]; omega
    have hr : rLen ≤ rc * (x.length + 2) ^ rd :=
      Nat.mul_le_mul_left rc (Nat.pow_le_pow_left (by omega) rd)
    have hT_le : T ≤ (16 * rc + 160) * (x.length + 2) ^ rd := by
      have hp1 : 1 ≤ (x.length + 2) ^ rd := Nat.one_le_pow _ _ (by omega)
      dsimp [T, s]; nlinarith only [hr, hp1]
    have hm_mul_z : m' ≤ ((16 * rc + 160) * rc) * (x.length + 1) ^ zd := by
      have hr' : rLen ≤ rc * (x.length + 1) ^ rd := le_rfl
      have hT' : T ≤ (16 * rc + 160) * (x.length + 1) ^ rd := by
        have hp1 : 1 ≤ (x.length + 1) ^ rd := Nat.one_le_pow _ _ (Nat.succ_pos _)
        dsimp [T, s, rLen, Heller86.polyBound]; nlinarith only [hp1]
      dsimp [m', zd]; rw [show 2 * rd = rd + rd by omega, Nat.pow_add]
      calc T * rLen ≤ ((16 * rc + 160) * (x.length + 1) ^ rd) * (rc * (x.length + 1) ^ rd) :=
            Nat.mul_le_mul hT' hr'
        _ = ((16 * rc + 160) * rc) * ((x.length + 1) ^ rd * (x.length + 1) ^ rd) := by ring
    have hm_le_z : m' ≤ zLen := by
      have hpz : 1 ≤ (x.length + 1) ^ zd := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp [zLen, Heller86.polyBound, zc]; nlinarith only [hm_mul_z, hpz]
    have hk_le_z : k ≤ zLen := by
      have hpz : 1 ≤ (x.length + 1) ^ zd := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp [k, zLen, Heller86.polyBound, zc]; nlinarith only [hm_mul_z, hpz]
    let bOut : Bool :=
      @decide (∃ j : Fin k, Heller86.ampAccept M A x rLen s
          (Heller86.xorWord (z.take m') ((y.drop (j.val * m')).take m')) = true)
        (Classical.propDecidable _)
    have hbOut_iff : bOut = true ↔ ∃ j : Fin k, Heller86.ampAccept M A x rLen s
        (Heller86.xorWord (z.take m') ((y.drop (j.val * m')).take m')) = true :=
      @decide_eq_true_iff _ (Classical.propDecidable _)
    let inp := pairWord x (y ++ z)
    let x0 := x; let zU := z.take m'; let rU := otmAmpRFn rc rd inp; let sU := otmAmpSFn rc rd inp
    let tU := otmAmpTFn rc rd inp; let mU := otmAmpMFn rc rd inp
    let kU := otmAmpKFn rc rd inp; let fU := otmAmpFFn ct kt inp
    let consts := otmAmpMkConsts x0 zU rU sU tU mU fU
    have hrUL : rU.length = rLen := by
      dsimp only [rU, otmAmpRFn, inp, rLen]; rw [fstWord_pairWord, List.length_replicate]
    have hsUL : sU.length = s := by
      dsimp only [sU, otmAmpSFn, otmAmpRFn, inp, s, rLen]; rw [fstWord_pairWord]
      simp only [List.length_replicate, List.length_append]
    have htUL : tU.length = T := by
      dsimp only [tU, otmAmpTFn, otmAmpSFn, otmAmpRFn, inp, T, s, rLen]; rw [fstWord_pairWord]
      simp only [List.length_replicate, List.length_append]
    have hmUL : mU.length = m' := by
      dsimp only [mU, otmAmpMFn, otmAmpTFn, otmAmpSFn, otmAmpRFn, inp, m', T, s, rLen]
      rw [fstWord_pairWord]; simp only [List.length_replicate, List.length_append]
    have hkUL : kU.length = k := by dsimp only [kU, otmAmpKFn, k]; rw [List.length_cons, hmUL]
    have hfUL : fU.length = F := by
      dsimp only [fU, otmAmpFFn, inp, F]; rw [fstWord_pairWord, List.length_replicate]
    have hzUL : zU.length = m' := by rw [List.length_take, hz]; exact min_eq_left hm_le_z
    have hxC : fstWord consts = x0 := by
      dsimp only [consts, otmAmpMkConsts]; exact fstWord_pairWord _ _
    have hzC : fstWord (sndWord consts) = zU := by
      dsimp only [consts, otmAmpMkConsts]; simp only [fstWord_pairWord, sndWord_pairWord]
    have hrC : fstWord (sndWord (sndWord consts)) = rU := by
      dsimp only [consts, otmAmpMkConsts]; simp only [fstWord_pairWord, sndWord_pairWord]
    have hsC : fstWord (sndWord (sndWord (sndWord consts))) = sU := by
      dsimp only [consts, otmAmpMkConsts]; simp only [fstWord_pairWord, sndWord_pairWord]
    have htC : fstWord (sndWord (sndWord (sndWord (sndWord consts)))) = tU := by
      dsimp only [consts, otmAmpMkConsts]; simp only [fstWord_pairWord, sndWord_pairWord]
    have hmC : fstWord (sndWord (sndWord (sndWord (sndWord (sndWord consts))))) = mU := by
      dsimp only [consts, otmAmpMkConsts]; simp only [fstWord_pairWord, sndWord_pairWord]
    have hfC : sndWord (sndWord (sndWord (sndWord (sndWord (sndWord consts))))) = fU := by
      dsimp only [consts, otmAmpMkConsts]; simp only [sndWord_pairWord]
    have htEq : tU = List.replicate (T - 0) true := by
      dsimp only [tU, otmAmpTFn, otmAmpSFn, otmAmpRFn, inp, T, s, rLen]; rw [fstWord_pairWord]
      simp only [List.length_replicate, List.length_append, Nat.sub_zero]
    have hmEq : mU = List.replicate m' true := by
      dsimp only [mU, otmAmpMFn, otmAmpTFn, otmAmpSFn, otmAmpRFn, inp, m', T, s, rLen]
      rw [fstWord_pairWord]; simp only [List.length_replicate, List.length_append]
    have hkEq : kU = List.replicate (k - 0) true := by
      dsimp only [kU, otmAmpKFn, k]; rw [show m' + 1 - 0 = m' + 1 by omega, List.replicate_succ]
      exact congrArg (true :: ·) hmEq
    have hfEq : fU = List.replicate F true := by
      dsimp only [fU, otmAmpFFn, inp, F]; rw [fstWord_pairWord]
    have htail_rep : ∀ m : Nat, 1 ≤ m → (List.replicate m true).tail = List.replicate (m - 1) true :=
      fun m hm => by cases m with | zero => omega | succ k => rfl
    have hisEmpty_rep_false : ∀ m : Nat, 1 ≤ m → (List.replicate m true).isEmpty = false :=
      fun m hm => by cases m with | zero => omega | succ k => rfl
    have hConstsLen : consts.length ≤ 2 * x.length + 4 * m' + 2 * rLen + 2 * s + 2 * T + F + 10 := by
      dsimp only [consts, otmAmpMkConsts, x0]
      simp only [pairWord_length, hzUL, hrUL, hsUL, htUL, hmUL, hfUL]; omega
    let blkOf (j i : Nat) : Word :=
      ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen)).take rLen
    have hblkLen : ∀ j < k, ∀ i < T, (blkOf j i).length = rLen := fun j hj i hi => by
      dsimp [blkOf]; rw [List.length_take, List.length_drop, Heller86.xorWord_length, hzUL]
      have hyL : ((y.drop (j * m')).take m').length = m' := by
        rw [List.length_take, List.length_drop, hy]
        have h1 : (j + 1) * m' ≤ k * m' := Nat.mul_le_mul_right m' hj
        have h2 : j * m' + m' = (j + 1) * m' := by ring
        have hkm_le_y : k * m' ≤ yLen := by
          calc k * m' ≤ zLen * zLen := Nat.mul_le_mul hk_le_z hm_le_z
            _ = yLen := by
                dsimp [zLen, yLen, Heller86.polyBound, yc, yd]
                rw [show 4 * rd = zd + zd by omega, Nat.pow_add]; ring
        omega
      rw [hyL, min_self]
      have h1 : (i + 1) * rLen ≤ T * rLen := Nat.mul_le_mul_right rLen hi
      have h2 : i * rLen + rLen = (i + 1) * rLen := by ring
      dsimp only [T] at h1; rw [← h2] at h1; dsimp only [m']; omega
    let accCount (j : Nat) : Nat → Nat :=
      Nat.rec 0 (fun i ih => ih + if Heller86.runMachine M A x (blkOf j i) = true then 1 else 0)
    have haccCount_le : ∀ j i, accCount j i ≤ i := fun j i => by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
          have hstep : accCount j (i + 1) =
              accCount j i + if Heller86.runMachine M A x (blkOf j i) = true then 1 else 0 := rfl
          rw [hstep]; split_ifs <;> omega
    have haccCount_T : ∀ j : Nat,
        accCount j T = (Finset.univ.filter fun i : Fin (2 * s) =>
          Heller86.runMachine M A x (((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop
            (i.val * rLen)).take rLen) = true).card := by
      intro j
      have hgen : ∀ (n : Nat) (hn : n ≤ T),
          accCount j n = (Finset.univ.filter fun i : Fin n =>
            Heller86.runMachine M A x (blkOf j i.val) = true).card := fun n hn => by
        induction n with
        | zero => simp [accCount]
        | succ n ih =>
            rw [Finset.card_filter, Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [← Finset.card_filter, ← ih (Nat.le_of_lt hn)]
      exact hgen T le_rfl
    have hamp_iff : ∀ j : Nat,
        s < accCount j T ↔
          Heller86.ampAccept M A x rLen s (Heller86.xorWord zU ((y.drop (j * m')).take m')) = true := by
      intro j; rw [haccCount_T j]; unfold Heller86.ampAccept; simp only [decide_eq_true_eq]
    let Qbd := 2 * x.length + rLen + F + 2
    let Lbd := 60 * (x.length + yLen + zLen + rLen + s + T + m' + k + F + p.length + Qbd) + 500
    let cfgAt (j i m : Nat) :=
      OracleTapeMachine.run p A m (OracleTapeMachine.initial (pairWord x (blkOf j i)))
    have hcfgLen_le : ∀ j < k, ∀ i < T, ∀ m ≤ F,
        (encOTMCfg (cfgAt j i m)).length ≤ 2 * p.length + 8 * (2 * x.length + rLen + 1 + F) + 40 ∧
        otmQueryWordW (encOTMCfg (cfgAt j i m)) = OracleTapeMachine.queryWord (cfgAt j i m).2.2 ∧
        (otmQueryWordW (encOTMCfg (cfgAt j i m))).length ≤ Qbd := by
      intro j hj i hi m hm
      have hpr := otmCfgAt_prop p A (pairWord x (blkOf j i)) m F hm
      have hplen : (pairWord x (blkOf j i)).length = 2 * x.length + rLen + 1 := by
        rw [pairWord_length, hblkLen j hj i hi]
      have h1 := hpr.1; have h2 := hpr.2.2
      dsimp only [cfgAt] at h1 h2 ⊢; rw [hplen] at h1 h2
      exact ⟨by omega, hpr.2.1, by dsimp [Qbd]; omega⟩
    have hPktBd : ∀ (qWord : Word) (yTail cjTail kCtr iCtr accU remF cfg : Word),
        qWord.length ≤ Qbd → yTail.length ≤ yLen → cjTail.length ≤ m' →
        kCtr.length ≤ k → iCtr.length ≤ T → accU.length ≤ T → remF.length ≤ F →
        cfg.length ≤ 2 * p.length + 16 * x.length + 8 * rLen + 8 * F + 48 →
        (pairWord [false] (pairWord qWord
          (pairWord (pairWord yTail (pairWord cjTail (pairWord kCtr (pairWord iCtr
            (pairWord accU (pairWord remF cfg)))))) consts))).length ≤ Lbd := by
      intro qW yT cjT kC iC acc rem cfg hqW hyT hcjT hkC hiC hacc hrem hcfgL
      simp only [pairWord_length, List.length_singleton]
      dsimp only [Lbd, Qbd] at hqW ⊢
      omega
    have hmkTrial_len : ∀ j < k, ∀ i < T, ∀ yTail cjTail kCtr iCtr accU remF : Word,
        yTail.length ≤ yLen → cjTail.length ≤ m' → kCtr.length ≤ k → iCtr.length ≤ T →
        accU.length ≤ T → remF.length = F →
        let cfg := encOTMCfg (cfgAt j i 0)
        (pairWord [false] (pairWord (if otmIsQueryW p cfg then otmQueryWordW cfg else [])
          (pairWord (pairWord yTail (pairWord cjTail (pairWord kCtr (pairWord iCtr
            (pairWord accU (pairWord remF cfg)))))) consts))).length ≤ Lbd := by
      intro j hj i hi yT cjT kC iC acc rem hyT hcjT hkC hiC hacc hremF cfg
      obtain ⟨hCm, _, hQm⟩ := hcfgLen_le j hj i hi 0 (Nat.zero_le _)
      change cfg.length ≤ _ at hCm
      change (otmQueryWordW cfg).length ≤ Qbd at hQm
      refine hPktBd _ yT cjT kC iC acc rem cfg ?_ hyT hcjT hkC hiC hacc (by omega) (by omega)
      split_ifs; exact hQm; exact Nat.zero_le _
    let N := k * T * F - 1
    let Inv : Nat → Word → Prop := fun remN pkt =>
      ∃ (j i r : Nat) (accU : Word),
        j < k ∧ i < T ∧ 1 ≤ r ∧ r ≤ F ∧
        remN = ((k - 1 - j) * T + (T - 1 - i)) * F + (r - 1) ∧
        (∀ j' < j, Heller86.ampAccept M A x rLen s (Heller86.xorWord zU ((y.drop (j' * m')).take m')) = false) ∧
        accU.length = accCount j i ∧
        let yTail := y.drop (j * m')
        let cjTail := (Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen)
        let cfg := encOTMCfg (cfgAt j i (F - r))
        pkt = A (if otmIsQueryW p cfg then otmQueryWordW cfg else []) ::
          pairWord (pairWord yTail (pairWord cjTail (pairWord (List.replicate (k - j) true)
            (pairWord (List.replicate (T - i) true) (pairWord accU (pairWord (List.replicate r true) cfg))))))
            consts
    have hI0 : otmAmpFInit rc rd ct kt yc yd p inp =
        pairWord [false] (pairWord
          (if otmIsQueryW p (encOTMCfg (cfgAt 0 0 0)) then otmQueryWordW (encOTMCfg (cfgAt 0 0 0)) else [])
          (pairWord (pairWord (y.drop (0 * m'))
            (pairWord ((Heller86.xorWord zU ((y.drop (0 * m')).take m')).drop (0 * rLen))
              (pairWord (List.replicate (k - 0) true) (pairWord (List.replicate (T - 0) true)
                (pairWord [] (pairWord (List.replicate F true) (encOTMCfg (cfgAt 0 0 0))))))))
            consts)) := by
      have hyU' : (otmAmpRFn yc yd inp).length = yLen := by
        dsimp only [otmAmpRFn, inp, yLen]; rw [fstWord_pairWord, List.length_replicate]
      have htakeY : (sndWord inp).take (otmAmpRFn yc yd inp).length = y := by
        dsimp only [inp]; rw [sndWord_pairWord, hyU', List.take_left' hy]
      have hdropZ : ((sndWord inp).drop (otmAmpRFn yc yd inp).length).take mU.length = zU := by
        dsimp only [inp, zU]; rw [sndWord_pairWord, hyU', List.drop_left' hy, hmUL]
      have hInit0 : otmAmpFInit rc rd ct kt yc yd p inp =
          otmAmpMkTrial p (y.drop (0 * m')) ((Heller86.xorWord zU ((y.drop (0 * m')).take m')).drop (0 * rLen))
            kU tU [] consts := by
        dsimp only [otmAmpFInit]; simp only [Nat.zero_mul, List.drop_zero]
        have hxI : fstWord inp = x0 := by dsimp only [inp, x0]; exact fstWord_pairWord _ _
        rw [htakeY, hdropZ, hmUL, hxI]
      have hcfg0 : encOTMCfg (OracleTapeMachine.initial (pairWord (fstWord consts)
          (((Heller86.xorWord zU (y.take m')).drop (0 * rLen)).take (fstWord (sndWord (sndWord consts))).length))) =
          encOTMCfg (cfgAt 0 0 0) := by
        rw [hxC, hrC, hrUL]; simp only [cfgAt, blkOf, x0, Nat.zero_mul, List.drop_zero]; rfl
      rw [hInit0]; dsimp only [otmAmpMkTrial]
      rw [hfC]; simp only [Nat.zero_mul, List.drop_zero] at hcfg0 ⊢
      rw [hcfg0, hkEq, htEq, hfEq]
    have hIL : (otmAmpFInit rc rd ct kt yc yd p inp).length ≤ Lbd := by
      rw [hI0]
      exact hmkTrial_len 0 h1k 0 h1T (y.drop (0 * m'))
        ((Heller86.xorWord zU ((y.drop (0 * m')).take m')).drop (0 * rLen))
        (List.replicate (k - 0) true) (List.replicate (T - 0) true) [] (List.replicate F true)
        (by rw [List.length_drop, hy]; omega)
        (by rw [List.length_drop, Heller86.xorWord_length, hzUL]; omega)
        (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
        (by simp) (by rw [List.length_replicate])
    have hInv0 : Inv N (A (if otmIsQueryW p (encOTMCfg (cfgAt 0 0 0))
          then otmQueryWordW (encOTMCfg (cfgAt 0 0 0)) else []) ::
        pairWord (pairWord (y.drop (0 * m'))
          (pairWord ((Heller86.xorWord zU ((y.drop (0 * m')).take m')).drop (0 * rLen))
            (pairWord (List.replicate (k - 0) true) (pairWord (List.replicate (T - 0) true)
              (pairWord [] (pairWord (List.replicate F true) (encOTMCfg (cfgAt 0 0 0)))))))) consts) := by
      have hkt : ((k - 1 - 0) * T + (T - 1 - 0)) + 1 = k * T := by
        simp only [Nat.sub_zero]
        calc (k - 1) * T + (T - 1) + 1 = (k - 1) * T + T := by omega
          _ = (k - 1 + 1) * T := by rw [Nat.add_mul, Nat.one_mul]
          _ = k * T := by rw [Nat.sub_add_cancel h1k]
      have hN_eq : N = ((k - 1 - 0) * T + (T - 1 - 0)) * F + (F - 1) := by
        have hpos : 1 ≤ k * T * F := Nat.mul_pos (Nat.mul_pos h1k h1T) h1F
        dsimp only [N]; rw [← hkt, Nat.add_mul, Nat.one_mul]; omega
      exact ⟨0, 0, F, [], h1k, h1T, h1F, le_rfl, hN_eq, fun j' hj' => absurd hj' (Nat.not_lt_zero _),
        rfl, by rw [Nat.sub_self]⟩
    obtain ⟨_, _, hQ_0⟩ := hcfgLen_le 0 h1k 0 h1T 0 (Nat.zero_le _)
    have hstep : ∀ (n' : Nat) (pkt : Word), Inv n' pkt → pkt.length ≤ Lbd ∧
        ∃ tag' q' nextPkt', tag'.length ≤ 1 ∧ otmAmpFStep p pkt = pairWord tag' (pairWord q' nextPkt') ∧
          (otmAmpFStep p pkt).length ≤ Lbd ∧ OTMWhileStep bOut Qbd Inv A n' tag' q' nextPkt' := by
      intro n' pkt ⟨j, i, r, accU, hj, hi, hr1, hrF, hn_eq, hNoPrev, hAccEq, hpkt⟩
      subst hpkt
      let m := F - r; have hmF : m ≤ F := by omega
      obtain ⟨hCm, hqm_eq, hQm⟩ := hcfgLen_le j hj i hi m hmF
      let cfg := encOTMCfg (cfgAt j i m)
      have hStepCfg : otmStepW p (fun flag _ => flag.headD false)
          [A (if otmIsQueryW p cfg then otmQueryWordW cfg else [])] cfg =
          encOTMCfg (cfgAt j i (m + 1)) := by
        rw [otmStepW_enc_of_oracle p A _ (cfgAt j i m) (fun hq => by
          dsimp only [cfg] at hq ⊢; simp [hq, hqm_eq])]
        dsimp only [cfgAt]; rw [← otm_run_add]
      have hyT_le : (y.drop (j * m')).length ≤ yLen := by rw [List.length_drop, hy]; omega
      have hcjT_le : ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen)).length ≤ m' := by
        rw [List.length_drop, Heller86.xorWord_length, hzUL]; omega
      have haccU_le : accU.length ≤ T := by rw [hAccEq]; exact le_trans (haccCount_le j i) (Nat.le_of_lt hi)
      have hpktLen : (A (if otmIsQueryW p cfg then otmQueryWordW cfg else []) ::
          pairWord (pairWord (y.drop (j * m'))
            (pairWord ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen))
              (pairWord (List.replicate (k - j) true) (pairWord (List.replicate (T - i) true)
                (pairWord accU (pairWord (List.replicate r true) cfg)))))) consts).length ≤ Lbd := by
        have hBd := hPktBd (if otmIsQueryW p cfg then otmQueryWordW cfg else [])
          (y.drop (j * m')) ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen))
          (List.replicate (k - j) true) (List.replicate (T - i) true) accU (List.replicate r true) cfg
          (by dsimp only [cfg]; split_ifs; exact hQm; exact Nat.zero_le _)
          hyT_le hcjT_le (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
          haccU_le (by rw [List.length_replicate]; exact hrF) (by dsimp only [cfg]; omega)
        simp only [List.length_cons, pairWord_length] at hBd ⊢
        omega
      refine ⟨hpktLen, ?_⟩
      cases r with
      | zero => omega
      | succ r' =>
        cases r' with
        | zero =>
            have hF_eq : m + 1 = F := by dsimp [m]; omega
            have hStepCfgF : otmStepW p (fun flag _ => flag.headD false)
                [A (if otmIsQueryW p cfg then otmQueryWordW cfg else [])] cfg =
                encOTMCfg (cfgAt j i F) := by rw [← hF_eq]; exact hStepCfg
            obtain ⟨bRes, hbRes⟩ := htot x (blkOf j i) (hblkLen j hj i hi)
            have hRunRes : Heller86.runMachine M A x (blkOf j i) = bRes := by
              dsimp only [M]; exact otmToOracleMachine_spec p A ct kt x (blkOf j i) bRes hbRes
            have hHaltEq : otmHaltedTrueW p (encOTMCfg (cfgAt j i F)) = bRes := by
              rw [otmHaltedTrueW_enc]
              change (OracleTapeMachine.evaluate p A (pairWord x (blkOf j i)) F == some true) = bRes
              rw [hbRes]; cases bRes <;> rfl
            let newAcc := if bRes then true :: accU else accU
            have hNewAccLen : newAcc.length = accCount j (i + 1) := by
              cases hb : bRes <;> simp only [newAcc, hb, Bool.false_eq_true, ↓reduceIte]
              · simp [accCount, hRunRes, hb, hAccEq]
              · simp [accCount, hRunRes, hb, hAccEq]
            have hrepF : (List.replicate 1 true).tail = [] := rfl
            have hrepI : (List.replicate (T - i) true).tail = List.replicate (T - i - 1) true :=
              htail_rep (T - i) (by omega)
            by_cases hiLast : T - i - 1 = 0
            · have hiEq : i + 1 = T := by omega
              have hNewAccT : newAcc.length = accCount j T := by rw [hNewAccLen, hiEq]
              have hsDrop_iff : (!(newAcc.drop sU.length).isEmpty) = true ↔
                  Heller86.ampAccept M A x rLen s (Heller86.xorWord zU ((y.drop (j * m')).take m')) = true := by
                rw [accLength_drop_not_isEmpty_iff, hsUL, hNewAccT, hamp_iff j]
              by_cases hAmp : Heller86.ampAccept M A x rLen s
                  (Heller86.xorWord zU ((y.drop (j * m')).take m')) = true
              · have hDropT : (!(newAcc.drop sU.length).isEmpty) = true := hsDrop_iff.mpr hAmp
                have hbOutT : bOut = true := hbOut_iff.mpr ⟨⟨j, hj⟩, hAmp⟩
                have hfs : otmAmpFStep p (A (if otmIsQueryW p cfg then otmQueryWordW cfg else []) ::
                    pairWord (pairWord (y.drop (j * m'))
                      (pairWord ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen))
                        (pairWord (List.replicate (k - j) true) (pairWord (List.replicate (T - i) true)
                          (pairWord accU (pairWord (List.replicate 1 true) cfg)))))) consts) =
                    pairWord [true] (pairWord [] []) := by
                  dsimp only [otmAmpFStep]; simp only [List.headD_cons, List.tail_cons, fstWord_pairWord,
                    sndWord_pairWord, hrepF, List.isEmpty_nil, ↓reduceIte, hStepCfgF, hHaltEq]
                  rw [hrepI, hiLast]; simp only [List.replicate_zero, List.isEmpty_nil, ↓reduceIte, hsC]
                  change (if !(newAcc.drop sU.length).isEmpty then pairWord [true] (pairWord [] []) else _) = _
                  rw [hDropT]; rfl
                refine ⟨[true], [], [], by simp, hfs, by rw [hfs]; simp [Lbd], ?_⟩
                have hDone : OTMWhileDone bOut [true] := by rw [hbOutT]; exact Or.inr ⟨rfl, rfl⟩
                cases n' with
                | zero => exact hDone
                | succ _ => exact Or.inl hDone
              · have hAmpF : Heller86.ampAccept M A x rLen s
                    (Heller86.xorWord zU ((y.drop (j * m')).take m')) = false := Bool.eq_false_iff.mpr hAmp
                have hDropF : (!(newAcc.drop sU.length).isEmpty) = false :=
                  Bool.eq_false_iff.mpr fun h => hAmp (hsDrop_iff.mp h)
                have hrepK : (List.replicate (k - j) true).tail = List.replicate (k - j - 1) true :=
                  htail_rep (k - j) (by omega)
                by_cases hjLast : k - j - 1 = 0
                · have hjEq : j + 1 = k := by omega
                  have hn0 : n' = 0 := by rw [hn_eq, show k - 1 - j = 0 by omega, show T - 1 - i = 0 by omega]; simp
                  have hbOutF : bOut = false := Bool.eq_false_iff.mpr fun hb => by
                    obtain ⟨⟨j', hj'⟩, hj'T⟩ := hbOut_iff.mp hb
                    by_cases hlt : j' < j
                    · exact absurd (hNoPrev j' hlt) (by rw [hj'T]; decide)
                    · have : j' = j := by omega
                      subst this; exact absurd hj'T (by rw [hAmpF]; decide)
                  have hfs : otmAmpFStep p (A (if otmIsQueryW p cfg then otmQueryWordW cfg else []) ::
                      pairWord (pairWord (y.drop (j * m'))
                        (pairWord ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen))
                          (pairWord (List.replicate (k - j) true) (pairWord (List.replicate (T - i) true)
                            (pairWord accU (pairWord (List.replicate 1 true) cfg)))))) consts) =
                      pairWord [] (pairWord [] []) := by
                    dsimp only [otmAmpFStep]; simp only [List.headD_cons, List.tail_cons, fstWord_pairWord,
                      sndWord_pairWord, hrepF, List.isEmpty_nil, ↓reduceIte, hStepCfgF, hHaltEq]
                    rw [hrepI, hiLast]; simp only [List.replicate_zero, List.isEmpty_nil, ↓reduceIte, hsC]
                    change (if !(newAcc.drop sU.length).isEmpty then _ else _) = _
                    rw [hDropF]; simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hrepK, hjLast]; simp
                  refine ⟨[], [], [], by simp, hfs, by rw [hfs]; simp [Lbd], ?_⟩
                  subst hn0; rw [hbOutF]; exact Or.inl ⟨rfl, rfl⟩
                · have hj1 : j + 1 < k := by omega
                  have hnz : ∃ n'', n' = n'' + 1 ∧
                      n'' = ((k - 1 - (j + 1)) * T + (T - 1 - 0)) * F + (F - 1) := by
                    have hpos : 0 < n' := by
                      rw [hn_eq]; have : 1 ≤ k - 1 - j := by omega
                      have : 1 ≤ (k - 1 - j) * T := Nat.mul_pos this h1T
                      have : 1 ≤ ((k - 1 - j) * T + (T - 1 - i)) * F := Nat.mul_pos (by omega) h1F
                      omega
                    refine ⟨n' - 1, (Nat.sub_add_cancel hpos).symm, ?_⟩
                    have hkSplit : (k - 1 - j) * T = (k - 1 - (j + 1)) * T + T := by
                      rw [show k - 1 - j = (k - 1 - (j + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
                    have hi0 : T - 1 - i = 0 := by omega
                    have hT0 : T = (T - 1 - 0) + 1 := by omega
                    have hTF : ((k - 1 - (j + 1)) * T + (T - 1 - 0) + 1) * F =
                        ((k - 1 - (j + 1)) * T + (T - 1 - 0)) * F + F := by
                      rw [Nat.add_mul, Nat.one_mul]
                    have hn_rew : n' = ((k - 1 - (j + 1)) * T + (T - 1 - 0)) * F + F := by
                      have hbase : n' = ((k - 1 - j) * T + 0) * F := by rw [hn_eq, hi0]; rfl
                      rw [hbase, hkSplit, Nat.add_zero]
                      conv_lhs => left; rhs; rw [hT0]
                      rw [← Nat.add_assoc, hTF]
                    omega
                  obtain ⟨n'', rfl, hn''⟩ := hnz
                  have hdropY : (y.drop (j * m')).drop mU.length = y.drop ((j + 1) * m') := by
                    rw [hmUL]; exact drop_drop_mul_add y j m'
                  have hcj0 : (Heller86.xorWord zU ((y.drop ((j + 1) * m')).take m')).drop (0 * rLen) =
                      Heller86.xorWord zU ((y.drop ((j + 1) * m')).take m') := by simp
                  have hkNonEmpty : (List.replicate (k - (j + 1)) true).isEmpty = false :=
                    hisEmpty_rep_false (k - (j + 1)) (by omega)
                  have hfs : otmAmpFStep p (A (if otmIsQueryW p cfg then otmQueryWordW cfg else []) ::
                      pairWord (pairWord (y.drop (j * m'))
                        (pairWord ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen))
                          (pairWord (List.replicate (k - j) true) (pairWord (List.replicate (T - i) true)
                            (pairWord accU (pairWord (List.replicate 1 true) cfg)))))) consts) =
                      otmAmpMkTrial p (y.drop ((j + 1) * m'))
                        ((Heller86.xorWord zU ((y.drop ((j + 1) * m')).take m')).drop (0 * rLen))
                        (List.replicate (k - (j + 1)) true) (List.replicate (T - 0) true) [] consts := by
                    dsimp only [otmAmpFStep]; simp only [List.headD_cons, List.tail_cons, fstWord_pairWord,
                      sndWord_pairWord, hrepF, List.isEmpty_nil, ↓reduceIte, hStepCfgF, hHaltEq]
                    rw [hrepI, hiLast]; simp only [List.replicate_zero, List.isEmpty_nil, ↓reduceIte, hsC]
                    change (if !(newAcc.drop sU.length).isEmpty then _ else _) = _
                    rw [hDropF]; simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hrepK, show k - j - 1 = k - (j + 1) by omega, hkNonEmpty]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hmC, hzC, htC, hdropY, hmUL, hcj0, show List.replicate (T - 0) true = tU from htEq.symm]
                  obtain ⟨_, _, hQ_n⟩ := hcfgLen_le (j + 1) hj1 0 h1T 0 (Nat.zero_le _)
                  have hcfgN : encOTMCfg (OracleTapeMachine.initial (pairWord x0
                      (((Heller86.xorWord zU ((y.drop ((j + 1) * m')).take m')).drop (0 * rLen)).take rU.length))) =
                      encOTMCfg (cfgAt (j + 1) 0 0) := by
                    dsimp only [cfgAt, blkOf, x0]; rw [hrUL]; simp only [Nat.zero_mul, List.drop_zero]; rfl
                  have hfLen : (otmAmpMkTrial p (y.drop ((j + 1) * m'))
                      ((Heller86.xorWord zU ((y.drop ((j + 1) * m')).take m')).drop (0 * rLen))
                      (List.replicate (k - (j + 1)) true) (List.replicate (T - 0) true) [] consts).length ≤ Lbd := by
                    dsimp only [otmAmpMkTrial]; rw [hxC, hrC, hcfgN, hfC, hfEq]
                    exact hmkTrial_len (j + 1) hj1 0 h1T (y.drop ((j + 1) * m'))
                      ((Heller86.xorWord zU ((y.drop ((j + 1) * m')).take m')).drop (0 * rLen))
                      (List.replicate (k - (j + 1)) true) (List.replicate (T - 0) true) [] (List.replicate F true)
                      (by rw [List.length_drop, hy]; omega)
                      (by rw [List.length_drop, Heller86.xorWord_length, hzUL]; omega)
                      (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
                      (by simp) (by rw [List.length_replicate])
                  rw [← hfs] at hfLen
                  refine ⟨[false], if otmIsQueryW p (encOTMCfg (cfgAt (j + 1) 0 0))
                      then otmQueryWordW (encOTMCfg (cfgAt (j + 1) 0 0)) else [],
                    pairWord (pairWord (y.drop ((j + 1) * m'))
                      (pairWord ((Heller86.xorWord zU ((y.drop ((j + 1) * m')).take m')).drop (0 * rLen))
                        (pairWord (List.replicate (k - (j + 1)) true) (pairWord (List.replicate (T - 0) true)
                          (pairWord [] (pairWord (List.replicate F true) (encOTMCfg (cfgAt (j + 1) 0 0)))))))) consts,
                    by simp, ?_, hfLen, Or.inr ⟨rfl, by split_ifs; exact hQ_n; exact Nat.zero_le _,
                    ⟨j + 1, 0, F, [], hj1, h1T, h1F, le_rfl, hn'', ?_, rfl, by rw [Nat.sub_self]⟩⟩⟩
                  · rw [hfs]; dsimp only [otmAmpMkTrial]; rw [hxC, hrC, hcfgN, hfC, hfEq]
                  · intro j' hj'; by_cases hlt : j' < j
                    · exact hNoPrev j' hlt
                    · have : j' = j := by omega
                      subst this; exact hAmpF
            · have hi1 : i + 1 < T := by omega
              have hnz : ∃ n'', n' = n'' + 1 ∧
                  n'' = ((k - 1 - j) * T + (T - 1 - (i + 1))) * F + (F - 1) := by
                have hpos : 0 < n' := by
                  rw [hn_eq]; have : 1 ≤ T - 1 - i := by omega
                  exact Nat.mul_pos (by omega) h1F
                refine ⟨n' - 1, (Nat.sub_add_cancel hpos).symm, ?_⟩
                have hiSplit : T - 1 - i = (T - 1 - (i + 1)) + 1 := by omega
                rw [hn_eq, hiSplit, ← Nat.add_assoc, Nat.add_mul, Nat.one_mul]; omega
              obtain ⟨n'', rfl, hn''⟩ := hnz
              have hdropCJ :
                  ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen)).drop rU.length =
                  (Heller86.xorWord zU ((y.drop (j * m')).take m')).drop ((i + 1) * rLen) := by
                rw [hrUL]; exact drop_drop_mul_add _ i rLen
              have hiNonEmpty : (List.replicate (T - (i + 1)) true).isEmpty = false :=
                hisEmpty_rep_false (T - (i + 1)) (by omega)
              have hfs : otmAmpFStep p (A (if otmIsQueryW p cfg then otmQueryWordW cfg else []) ::
                  pairWord (pairWord (y.drop (j * m'))
                    (pairWord ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen))
                      (pairWord (List.replicate (k - j) true) (pairWord (List.replicate (T - i) true)
                        (pairWord accU (pairWord (List.replicate 1 true) cfg)))))) consts) =
                  otmAmpMkTrial p (y.drop (j * m'))
                    ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop ((i + 1) * rLen))
                    (List.replicate (k - j) true) (List.replicate (T - (i + 1)) true) newAcc consts := by
                dsimp only [otmAmpFStep]; simp only [List.headD_cons, List.tail_cons, fstWord_pairWord,
                  sndWord_pairWord, hrepF, List.isEmpty_nil, ↓reduceIte, hStepCfgF, hHaltEq]
                rw [hrepI, show T - i - 1 = T - (i + 1) by omega, hiNonEmpty]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hrC, hdropCJ]
              obtain ⟨_, _, hQ_n⟩ := hcfgLen_le j hj (i + 1) hi1 0 (Nat.zero_le _)
              have hcfgN : encOTMCfg (OracleTapeMachine.initial (pairWord x0
                  (((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop ((i + 1) * rLen)).take rU.length))) =
                  encOTMCfg (cfgAt j (i + 1) 0) := by rw [hrUL]; rfl
              have hfLen : (otmAmpMkTrial p (y.drop (j * m'))
                  ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop ((i + 1) * rLen))
                  (List.replicate (k - j) true) (List.replicate (T - (i + 1)) true) newAcc consts).length ≤ Lbd := by
                dsimp only [otmAmpMkTrial]; rw [hxC, hrC, hcfgN, hfC, hfEq]
                exact hmkTrial_len j hj (i + 1) hi1 (y.drop (j * m'))
                  ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop ((i + 1) * rLen))
                  (List.replicate (k - j) true) (List.replicate (T - (i + 1)) true) newAcc (List.replicate F true)
                  hyT_le (by rw [List.length_drop, Heller86.xorWord_length, hzUL]; omega)
                  (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
                  (by rw [hNewAccLen]; exact le_trans (haccCount_le j (i + 1)) (Nat.le_of_lt hi1))
                  (by rw [List.length_replicate])
              rw [← hfs] at hfLen
              refine ⟨[false], if otmIsQueryW p (encOTMCfg (cfgAt j (i + 1) 0))
                  then otmQueryWordW (encOTMCfg (cfgAt j (i + 1) 0)) else [],
                pairWord (pairWord (y.drop (j * m'))
                  (pairWord ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop ((i + 1) * rLen))
                    (pairWord (List.replicate (k - j) true) (pairWord (List.replicate (T - (i + 1)) true)
                      (pairWord newAcc (pairWord (List.replicate F true) (encOTMCfg (cfgAt j (i + 1) 0)))))))) consts,
                by simp, ?_, hfLen, Or.inr ⟨rfl, by split_ifs; exact hQ_n; exact Nat.zero_le _,
                ⟨j, i + 1, F, newAcc, hj, hi1, h1F, le_rfl, hn'', hNoPrev, hNewAccLen, by rw [Nat.sub_self]⟩⟩⟩
              · rw [hfs]; dsimp only [otmAmpMkTrial]; rw [hxC, hrC, hcfgN, hfC, hfEq]
        | succ r'' =>
            let n'' := ((k - 1 - j) * T + (T - 1 - i)) * F + r''
            have hn_succ : n' = n'' + 1 := by omega
            rw [hn_succ]
            obtain ⟨hCm1, _, hQm1⟩ := hcfgLen_le j hj i hi (m + 1) (by dsimp [m]; omega)
            have hrepR : (List.replicate (r'' + 2) true).tail = List.replicate (r'' + 1) true := rfl
            have hrNonEmpty : (List.replicate (r'' + 1) true).isEmpty = false := rfl
            have hfs : otmAmpFStep p (A (if otmIsQueryW p cfg then otmQueryWordW cfg else []) ::
                pairWord (pairWord (y.drop (j * m'))
                  (pairWord ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen))
                    (pairWord (List.replicate (k - j) true) (pairWord (List.replicate (T - i) true)
                      (pairWord accU (pairWord (List.replicate (r'' + 2) true) cfg)))))) consts) =
                pairWord [false] (pairWord
                  (if otmIsQueryW p (encOTMCfg (cfgAt j i (m + 1)))
                    then otmQueryWordW (encOTMCfg (cfgAt j i (m + 1))) else [])
                  (pairWord (pairWord (y.drop (j * m'))
                    (pairWord ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen))
                      (pairWord (List.replicate (k - j) true) (pairWord (List.replicate (T - i) true)
                        (pairWord accU (pairWord (List.replicate (r'' + 1) true)
                          (encOTMCfg (cfgAt j i (m + 1))))))))) consts)) := by
              dsimp only [otmAmpFStep]; simp only [List.headD_cons, List.tail_cons, fstWord_pairWord,
                sndWord_pairWord, hrepR, hrNonEmpty, Bool.false_eq_true, ↓reduceIte, hStepCfg]
            have hfLen' : (pairWord [false] (pairWord
                (if otmIsQueryW p (encOTMCfg (cfgAt j i (m + 1)))
                  then otmQueryWordW (encOTMCfg (cfgAt j i (m + 1))) else [])
                (pairWord (pairWord (y.drop (j * m'))
                  (pairWord ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen))
                    (pairWord (List.replicate (k - j) true) (pairWord (List.replicate (T - i) true)
                      (pairWord accU (pairWord (List.replicate (r'' + 1) true)
                        (encOTMCfg (cfgAt j i (m + 1))))))))) consts))).length ≤ Lbd :=
              hPktBd _ _ _ _ _ accU (List.replicate (r'' + 1) true) (encOTMCfg (cfgAt j i (m + 1)))
                (by split_ifs; exact hQm1; exact Nat.zero_le _)
                hyT_le hcjT_le (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
                haccU_le (by rw [List.length_replicate]; omega) (by omega)
            rw [← hfs] at hfLen'
            have hm_succ : F - (r'' + 1) = m + 1 := by dsimp only [m]; omega
            refine ⟨[false],
              if otmIsQueryW p (encOTMCfg (cfgAt j i (m + 1)))
                then otmQueryWordW (encOTMCfg (cfgAt j i (m + 1))) else [],
              pairWord (pairWord (y.drop (j * m'))
                (pairWord ((Heller86.xorWord zU ((y.drop (j * m')).take m')).drop (i * rLen))
                  (pairWord (List.replicate (k - j) true) (pairWord (List.replicate (T - i) true)
                    (pairWord accU (pairWord (List.replicate (r'' + 1) true) (encOTMCfg (cfgAt j i (m + 1)))))))))
                consts,
              by simp, hfs, hfLen', Or.inr ⟨rfl, by split_ifs; exact hQm1; exact Nat.zero_le _,
              ⟨j, i, r'' + 1, accU, hj, hi, by omega, by omega, rfl, hNoPrev, hAccEq, by rw [hm_succ]⟩⟩⟩
    obtain ⟨fuel, hf, he⟩ := hCW A inp bOut N Qbd Lbd Inv [false]
      (if otmIsQueryW p (encOTMCfg (cfgAt 0 0 0)) then otmQueryWordW (encOTMCfg (cfgAt 0 0 0)) else [])
      (pairWord (pairWord (y.drop (0 * m'))
        (pairWord ((Heller86.xorWord zU ((y.drop (0 * m')).take m')).drop (0 * rLen))
          (pairWord (List.replicate (k - 0) true) (pairWord (List.replicate (T - 0) true)
            (pairWord [] (pairWord (List.replicate F true) (encOTMCfg (cfgAt 0 0 0)))))))) consts)
      (by simp) hI0 hIL
      (Or.inr ⟨rfl, by split_ifs; exact hQ_0; exact Nat.zero_le _, hInv0⟩) hstep
    have hK0 : 1 ≤ K0 := by dsimp [K0]; omega
    have h1D : 1 ≤ D0 := le_trans (le_max_right kt 1) (Nat.le_add_left _ _)
    have hP1 : 1 ≤ (x.length + 2) ^ D0 := Nat.one_le_pow _ _ (by omega)
    have hxD : x.length + 2 ≤ (x.length + 2) ^ D0 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ x.length + 2) h1D
    have hmY_le : yLen ≤ yc * (x.length + 2) ^ D0 := by
      dsimp [yLen, Heller86.polyBound]
      exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (by omega) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
    have hmZ_le : zLen ≤ zc * (x.length + 2) ^ D0 := by
      dsimp [zLen, Heller86.polyBound]
      exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (by omega) (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))))
    have hr_le : rLen ≤ rc * (x.length + 2) ^ D0 :=
      le_trans hr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
        (le_trans (show rd ≤ yd by dsimp [yd]; omega) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
    have hT_leD : T ≤ (16 * rc + 160) * (x.length + 2) ^ D0 :=
      le_trans hT_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
        (le_trans (show rd ≤ yd by dsimp [yd]; omega) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
    have hF_kt : F ≤ ct * (x.length + 2) ^ kt :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have hF_le : F ≤ ct * (x.length + 2) ^ D0 := by
      dsimp [F, otmPolyFuel]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
        (le_trans (le_max_left _ _) (Nat.le_add_left _ _)))
    have ⟨hxK, hNK, hQK, hLK⟩ := otmAmpK0_bounds yc zc rc ct p.length
    have hxLen_bd : inp.length ≤ K0 * (x.length + 2) ^ D0 := by
      dsimp only [inp]; rw [pairWord_length, List.length_append, hy, hz]
      change 2 * x.length + (yLen + zLen) + 1 ≤ _
      have hx1 : 2 * x.length + (yLen + zLen) + 1 ≤ (2 + yc + zc) * (x.length + 2) ^ D0 := by
        nlinarith only [hxD, hmY_le, hmZ_le, hP1]
      exact le_trans hx1 (Nat.mul_le_mul_right _ hxK)
    have hN_bd : N ≤ K0 * (x.length + 2) ^ D0 := by
      have hk_leZ : k ≤ zc * (x.length + 2) ^ zd :=
        le_trans hk_le_z (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hktf : k * T * F ≤
          (zc * (16 * rc + 160) * ct) * (x.length + 2) ^ (zd + rd + kt) := by
        rw [Nat.pow_add, Nat.pow_add]
        calc k * T * F ≤ (zc * (x.length + 2) ^ zd) * ((16 * rc + 160) * (x.length + 2) ^ rd) *
              (ct * (x.length + 2) ^ kt) := Nat.mul_le_mul (Nat.mul_le_mul hk_leZ hT_le) hF_kt
          _ = (zc * (16 * rc + 160) * ct) *
              ((x.length + 2) ^ zd * (x.length + 2) ^ rd * (x.length + 2) ^ kt) := by ring
      have hdeg : zd + rd + kt ≤ D0 := by
        dsimp [D0, yd]; have := le_max_left kt 1; omega
      have hktfD : k * T * F ≤ (zc * (16 * rc + 160) * ct) * (x.length + 2) ^ D0 :=
        le_trans hktf (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hdeg))
      exact le_trans (Nat.sub_le _ _) (le_trans hktfD (Nat.mul_le_mul_right _ hNK))
    have hQ_bd : Qbd ≤ K0 * (x.length + 2) ^ D0 := by
      have hQ1 : Qbd ≤ (2 + rc + ct + 2) * (x.length + 2) ^ D0 := by
        dsimp [Qbd]; nlinarith only [hxD, hr_le, hF_le, hP1]
      exact le_trans hQ1 (Nat.mul_le_mul_right _ hQK)
    have hL_bd : Lbd ≤ K0 * (x.length + 2) ^ D0 := by
      have hs_le : s ≤ (8 * rc + 80) * (x.length + 2) ^ D0 := by dsimp [s]; nlinarith only [hr_le, hP1]
      have hm_leD : m' ≤ zc * (x.length + 2) ^ D0 := le_trans hm_le_z hmZ_le
      have hk_leD : k ≤ zc * (x.length + 2) ^ D0 := le_trans hk_le_z hmZ_le
      have hL1 : Lbd ≤ (60 * (1 + yc + zc + rc + (8 * rc + 80) + (16 * rc + 160) + zc + zc + ct +
          p.length + (2 + rc + ct + 2)) + 500) * (x.length + 2) ^ D0 := by
        dsimp [Lbd, Qbd]
        nlinarith only [hxD, hmY_le, hmZ_le, hr_le, hs_le, hT_leD, hm_leD, hk_leD, hF_le, hP1]
      exact le_trans hL1 (Nat.mul_le_mul_right _ hLK)
    have hBound := otmCore_le_polyFuel (c1 := c1) (d1 := d1) (c2 := c2) (d2 := d2)
      hK0 hxLen_bd hN_bd hQ_bd hL_bd
    exact ⟨bOut, hbOut_iff, otm_evaluate_mono Q A inp (le_trans hf hBound) he⟩

/-- **Relativized Sipser–Gács–Lautemann (`BPP^A ⊆ Σ_2^{P,A}`):**
Every language in step-charged `BPP^A` is verified in step-charged `Σ_2^{P,A}` by a single-loop
`otmCoreWhile_core` machine checking Lautemann shift covering over `y` and `z`. -/
theorem clockedHellerInBPPA_subset_inSigma2PA {A : Heller86.Oracle} {L : Word → Prop}
    (h : ClockedHellerInBPPA A L) : ClockedHellerInSigma2PA A L := by
  obtain ⟨p, rc, rd, ct₀, kt, htot₀, hYes₀, hNo₀⟩ := h
  let ct := ct₀ + 1
  have hFmono : ∀ n, otmPolyFuel ct₀ kt n ≤ otmPolyFuel ct kt n := fun n =>
    Nat.mul_le_mul_right _ (by dsimp [ct]; omega)
  have htot : ∀ x r : Word, r.length = Heller86.polyBound rc rd x.length →
      ∃ b : Bool, OracleTapeMachine.evaluate p A (pairWord x r) (otmPolyFuel ct kt x.length) = some b := by
    intro x r hr; obtain ⟨b, hb⟩ := htot₀ x r hr
    exact ⟨b, otm_evaluate_mono p A _ (hFmono x.length) hb⟩
  have hCntEq : ∀ x : Word, otmAcceptCount p A x (Heller86.polyBound rc rd x.length)
        (otmPolyFuel ct kt x.length) =
      otmAcceptCount p A x (Heller86.polyBound rc rd x.length) (otmPolyFuel ct₀ kt x.length) := by
    intro x; unfold otmAcceptCount; congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨b, hb⟩ := htot₀ x _ (Heller86.wordOfFin_length _ c)
    rw [otm_evaluate_mono p A _ (hFmono x.length) hb, hb]
  let M := otmToOracleMachine p ct kt
  have hProbEq : ∀ x : Word, Heller86.acceptProb M A x (Heller86.polyBound rc rd x.length) =
      otmAcceptProb p A x (Heller86.polyBound rc rd x.length) (otmPolyFuel ct₀ kt x.length) := by
    intro x; unfold Heller86.acceptProb otmAcceptProb; rw [← hCntEq x]
    have hEqCnt : Heller86.acceptCount M A x (Heller86.polyBound rc rd x.length) =
        otmAcceptCount p A x (Heller86.polyBound rc rd x.length) (otmPolyFuel ct kt x.length) := by
      unfold Heller86.acceptCount otmAcceptCount; congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨b, hb⟩ := htot x _ (Heller86.wordOfFin_length _ c)
      dsimp only [M]
      rw [otmToOracleMachine_spec p A ct kt x _ b hb, hb]; cases b <;> simp
    rw [hEqCnt]
  have hYes : ∀ x, L x → (2 : ℚ) / 3 ≤ Heller86.acceptProb M A x (Heller86.polyBound rc rd x.length) :=
    fun x hx => by rw [hProbEq]; exact hYes₀ x hx
  have hNo : ∀ x, ¬ L x → Heller86.acceptProb M A x (Heller86.polyBound rc rd x.length) ≤ (1 : ℚ) / 3 :=
    fun x hx => by rw [hProbEq]; exact hNo₀ x hx
  let zc := (16 * rc + 160) * rc + 1; let zd := 2 * rd
  let yc := zc * zc; let yd := 4 * rd
  obtain ⟨Q, K, D, hQ_all⟩ := otmAmpVerify_spec p rc rd ct kt (by dsimp [ct]; omega)
  have hQ_spec := hQ_all A htot
  refine ⟨Q, yc, yd, zc, zd, K, D, ?_, ?_⟩
  · intro x y z hy hz; obtain ⟨bOut, _, hbEv⟩ := hQ_spec x y z hy hz; exact ⟨bOut, hbEv⟩
  · intro x
    let rLen := Heller86.polyBound rc rd x.length
    let s := 8 * (rLen + 10); let T := 2 * s; let m' := T * rLen; let k := m' + 1
    let yLen := Heller86.polyBound yc yd x.length; let zLen := Heller86.polyBound zc zd x.length
    have hm_mul_z : m' ≤ ((16 * rc + 160) * rc) * (x.length + 1) ^ zd := by
      have hr' : rLen ≤ rc * (x.length + 1) ^ rd := le_rfl
      have hT' : T ≤ (16 * rc + 160) * (x.length + 1) ^ rd := by
        have hp1 : 1 ≤ (x.length + 1) ^ rd := Nat.one_le_pow _ _ (Nat.succ_pos _)
        dsimp [T, s, rLen, Heller86.polyBound]; nlinarith only [hp1]
      dsimp [m', zd]; rw [show 2 * rd = rd + rd by omega, Nat.pow_add]
      calc T * rLen ≤ ((16 * rc + 160) * (x.length + 1) ^ rd) * (rc * (x.length + 1) ^ rd) :=
            Nat.mul_le_mul hT' hr'
        _ = ((16 * rc + 160) * rc) * ((x.length + 1) ^ rd * (x.length + 1) ^ rd) := by ring
    have hm_le_z : m' ≤ zLen := by
      have hpz : 1 ≤ (x.length + 1) ^ zd := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp [zLen, Heller86.polyBound, zc]; nlinarith only [hm_mul_z, hpz]
    have hk_le_z : k ≤ zLen := by
      have hpz : 1 ≤ (x.length + 1) ^ zd := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp [k, zLen, Heller86.polyBound, zc]; nlinarith only [hm_mul_z, hpz]
    have hkm_le_y : k * m' ≤ yLen := by
      calc k * m' ≤ zLen * zLen := Nat.mul_le_mul hk_le_z hm_le_z
        _ = yLen := by
            dsimp [zLen, yLen, Heller86.polyBound, yc, yd]
            rw [show 4 * rd = zd + zd by omega, Nat.pow_add]; ring
    have hCov := Heller86.relativized_lautemann_shift_covering M A x rLen
    dsimp only at hCov
    change ((2 : ℚ) / 3 ≤ Heller86.acceptProb M A x rLen →
        ∃ shifts : Fin k → Word, (∀ j, (shifts j).length = m') ∧
          ∀ z ∈ Heller86.allWordsOfLen m', ∃ j,
            Heller86.ampAccept M A x rLen s (Heller86.xorWord z (shifts j)) = true) ∧
      (Heller86.acceptProb M A x rLen ≤ (1 : ℚ) / 3 →
        ∀ shifts : Fin k → Word, (∀ j, (shifts j).length = m') →
          ∃ z ∈ Heller86.allWordsOfLen m', ∀ j,
            Heller86.ampAccept M A x rLen s (Heller86.xorWord z (shifts j)) = false) at hCov
    constructor
    · intro hLx
      obtain ⟨shifts, hshLen, hshCov⟩ := hCov.1 (hYes x hLx)
      let y0 := (List.finRange k).flatMap (fun j => shifts j)
      have hy0Len : y0.length = k * m' := by
        dsimp [y0]; rw [List.length_flatMap]
        have hm : (List.finRange k).map (fun j => (shifts j).length) = List.replicate k m' := by
          apply List.ext_getElem <;> simp [hshLen]
        rw [hm, List.sum_replicate_nat]
      let y := y0 ++ List.replicate (yLen - k * m') false
      have hyLen' : y.length = yLen := by dsimp [y]; rw [List.length_append, hy0Len, List.length_replicate]; omega
      have hyBlk : ∀ j : Fin k, (y.drop (j.val * m')).take m' = shifts j := by
        intro j
        have hgen : ∀ (l : List (Fin k)) (t : Nat) (ht : t < l.length),
            ((l.flatMap (fun i => shifts i)).drop (t * m')).take m' = shifts (l[t]'ht) := by
          intro l; induction l with
          | nil => intro t ht; simp at ht
          | cons a as ih =>
              intro t ht; cases t with
              | zero =>
                  simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
                  exact List.take_left' (hshLen a)
              | succ t' =>
                  simp only [List.flatMap_cons, List.getElem_cons_succ, Nat.succ_mul, Nat.add_comm (t' * m') m']
                  rw [← List.drop_drop, List.drop_left' (hshLen a)]
                  exact ih t' (Nat.lt_of_succ_lt_succ ht)
        have h0blk : (y0.drop (j.val * m')).take m' = shifts j := by
          simpa [y0] using hgen (List.finRange k) j.val (by simp)
        have hTakeSub : ((y0 ++ List.replicate (yLen - k * m') false).drop (j.val * m')).take m' =
            (y0.drop (j.val * m')).take m' := by
          rw [List.drop_append_of_le_length
              (le_trans (Nat.mul_le_mul_right m' (Nat.le_succ j.val))
                (le_trans (Nat.mul_le_mul_right m' j.isLt) hy0Len.symm.le)),
            List.take_append_of_le_length]
          rw [List.length_drop, hy0Len]
          have : (j.val + 1) * m' ≤ k * m' := Nat.mul_le_mul_right m' j.isLt
          have : j.val * m' + m' = (j.val + 1) * m' := by ring
          omega
        exact hTakeSub.trans h0blk
      refine ⟨y, hyLen', fun z hz => ?_⟩
      have hzTakeLen : (z.take m').length = m' := by rw [List.length_take, hz]; exact min_eq_left hm_le_z
      obtain ⟨j, hj⟩ := hshCov (z.take m') ((Heller86.mem_allWordsOfLen m' _).mpr hzTakeLen)
      have hbEx : ∃ j : Fin k, Heller86.ampAccept M A x rLen s
          (Heller86.xorWord (z.take m') ((y.drop (j.val * m')).take m')) = true :=
        ⟨j, by rw [hyBlk j]; exact hj⟩
      obtain ⟨bOut, hbIff, hEv⟩ := hQ_spec x y z hyLen' hz
      have hbT : bOut = true := hbIff.mpr hbEx
      rw [hEv, hbT]
    · rintro ⟨y, hy, hAllZ⟩
      by_contra hnLx
      let shifts : Fin k → Word := fun j => (y.drop (j.val * m')).take m'
      have hshLen : ∀ j : Fin k, (shifts j).length = m' := fun j => by
        dsimp [shifts]; rw [List.length_take, List.length_drop, hy]
        have h1 : (j.val + 1) * m' ≤ k * m' := Nat.mul_le_mul_right m' j.isLt
        have h2 : j.val * m' + m' = (j.val + 1) * m' := by ring
        omega
      obtain ⟨z0, hz0Mem, hz0False⟩ := hCov.2 (hNo x hnLx) shifts hshLen
      have hz0Len : z0.length = m' := (Heller86.mem_allWordsOfLen m' z0).mp hz0Mem
      let z := z0 ++ List.replicate (zLen - m') false
      have hzLen' : z.length = zLen := by dsimp [z]; rw [List.length_append, hz0Len, List.length_replicate]; omega
      have hEvTrue := hAllZ z hzLen'
      have hzTake0 : z.take m' = z0 := by dsimp [z]; exact List.take_left' hz0Len
      obtain ⟨bOut, hbIff, hEv⟩ := hQ_spec x y z hy hzLen'
      rw [hEv] at hEvTrue
      have hbT : bOut = true := Option.some.inj hEvTrue
      obtain ⟨j, hj⟩ := hbIff.mp hbT
      rw [hzTake0] at hj
      exact absurd hj (by rw [hz0False j]; decide)

/-- **Relativized Sipser–Gács–Lautemann (`BPP^A ⊆ Π_2^{P,A}`):**
Every language in step-charged `BPP^A` lies in step-charged `Π_2^{P,A}` by complement closure
of `BPP^A` and `Π_2^{P,A} ↔ co-(Σ_2^{P,A})`. -/
theorem clockedHellerInBPPA_subset_inPi2PA {A : Heller86.Oracle} {L : Word → Prop}
    (h : ClockedHellerInBPPA A L) : ClockedHellerInPi2PA A L :=
  (clockedHellerInPi2PA_iff_compl_inSigma2PA A L).mpr
    (clockedHellerInBPPA_subset_inSigma2PA ((clockedHellerInBPPA_compl A L).mp h))

/-- **Step-Charged `Π_2^{P,A} ⊆ EXP^A`:** by complement closure of `EXP^A` and `Σ_2^{P,A} ⊆ EXP^A`. -/
theorem clockedHellerInPi2PA_subset_inEXPA {A : Heller86.Oracle} {L : Word → Prop}
    (h : ClockedHellerInPi2PA A L) : ClockedHellerInEXPA A L :=
  (clockedHellerInEXPA_compl A L).mpr
    (clockedHellerInSigma2PA_subset_inEXPA A (fun x => ¬ L x)
      ((clockedHellerInPi2PA_iff_compl_inSigma2PA A L).mp h))

/-- **Step-Charged `BPP^A ⊆ EXP^A`:** via `BPP^A ⊆ Σ_2^{P,A} ⊆ EXP^A`. -/
theorem clockedHellerInBPPA_subset_inEXPA {A : Heller86.Oracle} {L : Word → Prop}
    (h : ClockedHellerInBPPA A L) : ClockedHellerInEXPA A L :=
  clockedHellerInSigma2PA_subset_inEXPA A L (clockedHellerInBPPA_subset_inSigma2PA h)

/-! ### Section 2b-3: Heller (1986) Step-Charged Priority-Freezing Oracle `BPP^A = NEXP^A` -/

/-- Exact finite set of oracle queries issued by `OracleTapeMachine.Program p` on initial
input `xs` within `fuel` transitions under oracle `A`. -/
def otmQueriedStrings (p : OracleTapeMachine.Program) (A : Heller86.Oracle)
    (xs : Word) (fuel : Nat) : Finset Word :=
  (OracleTapeMachine.transcript p A fuel (OracleTapeMachine.initial xs)).toFinset

/-- Any `fuel`-step `OracleTapeMachine` computation queries at most `fuel` distinct strings. -/
theorem otmQueriedStrings_card_le (p : OracleTapeMachine.Program) (A : Heller86.Oracle)
    (xs : Word) (fuel : Nat) : (otmQueriedStrings p A xs fuel).card ≤ fuel := by
  calc (otmQueriedStrings p A xs fuel).card
      ≤ (OracleTapeMachine.transcript p A fuel (OracleTapeMachine.initial xs)).length :=
          List.toFinset_card_le _
    _ = (OracleFuel.transcript (OracleTapeMachine.machine p) A fuel
          (OracleTapeMachine.initial xs)).length := by
          rw [OracleTapeMachine.transcript_corresponds]
    _ ≤ fuel := OracleFuel.transcript_length_le _ _ _ _

/-- If oracles `A` and `B` agree on every string queried along `OracleTapeMachine.transcript p A t s`,
they drive `p` to the exact same configuration after `t` transitions. -/
theorem otm_run_eq_of_oracle_agree (p : OracleTapeMachine.Program) (A B : Heller86.Oracle) :
    ∀ (t : Nat) (s : OracleTapeMachine.Config),
      (∀ q ∈ OracleTapeMachine.transcript p A t s, A q = B q) →
      OracleTapeMachine.run p A t s = OracleTapeMachine.run p B t s
  | 0, _, _ => rfl
  | t + 1, s, hAgree => by
      cases hm : OracleTapeMachine.machine p s with
      | halt _ => simp only [OracleTapeMachine.run, hm]
      | step d =>
          simp only [OracleTapeMachine.run, OracleTapeMachine.transcript, hm] at hAgree ⊢
          exact otm_run_eq_of_oracle_agree p A B t d hAgree
      | query q next =>
          simp only [OracleTapeMachine.run, OracleTapeMachine.transcript, hm, List.mem_cons] at hAgree ⊢
          have hq : A q = B q := hAgree q (Or.inl rfl)
          have ih := otm_run_eq_of_oracle_agree p A B t (next (A q)) fun q' hq' => hAgree q' (Or.inr hq')
          calc OracleTapeMachine.run p A t (next (A q))
              = OracleTapeMachine.run p B t (next (A q)) := ih
            _ = OracleTapeMachine.run p B t (next (B q)) := by rw [hq]

/-- Evaluation agreement for `OracleTapeMachine.evaluate` when oracles agree on `otmQueriedStrings`. -/
theorem otm_evaluate_eq_of_oracle_agree (p : OracleTapeMachine.Program) (A B : Heller86.Oracle)
    (xs : Word) (fuel : Nat) (hAgree : ∀ q ∈ otmQueriedStrings p A xs fuel, A q = B q) :
    OracleTapeMachine.evaluate p A xs fuel = OracleTapeMachine.evaluate p B xs fuel := by
  have hrun := otm_run_eq_of_oracle_agree p A B fuel (OracleTapeMachine.initial xs) fun q hq =>
    hAgree q (List.mem_toFinset.mpr hq)
  unfold OracleTapeMachine.evaluate
  rw [hrun]

/-- Decode `e : ℕ` into an `OracleTapeMachine` diagonalization target `(p, wc, wd, ct, kt, isCo)`. -/
@[irreducible] def otmDecodeDiagTarget (e : Nat) :
    OracleTapeMachine.Program × Nat × Nat × Nat × Nat × Bool :=
  let (lhs, rhs) := e.unpair
  let (eP, wpair) := lhs.unpair
  let (wc, wd) := wpair.unpair
  let (ct, ktpar) := rhs.unpair
  let (kt, par) := ktpar.unpair
  (OracleTapeMachine.decodeProgram eP, wc, wd, ct, kt, decide (par % 2 = 1))

/-- Encode an `OracleTapeMachine` diagonalization target `(p, wc, wd, ct, kt, isCo)` into `ℕ`. -/
def otmEncodeDiagTarget (p : OracleTapeMachine.Program) (wc wd ct kt : Nat) (isCo : Bool) : Nat :=
  Nat.pair (Nat.pair (Encodable.encode p) (Nat.pair wc wd))
    (Nat.pair ct (Nat.pair kt (if isCo then 1 else 0)))

/-- Exact round-trip decoding for `otmEncodeDiagTarget`. -/
@[simp] theorem otmDecode_encodeDiagTarget (p : OracleTapeMachine.Program) (wc wd ct kt : Nat)
    (isCo : Bool) :
    otmDecodeDiagTarget (otmEncodeDiagTarget p wc wd ct kt isCo) = (p, wc, wd, ct, kt, isCo) := by
  unfold otmDecodeDiagTarget otmEncodeDiagTarget
  simp only [Nat.unpair_pair, OracleTapeMachine.decodeProgram_encode]
  cases isCo <;> rfl

private noncomputable def otmRawThreshold (ct kt : Nat) : Nat :=
  Classical.choose (Heller86.exists_exp_ge_poly (2 * ct) kt)

private theorem otmRawThreshold_spec (ct kt n : Nat) (hn : otmRawThreshold ct kt ≤ n) :
    otmPolyFuel ct kt n ≤ 2 ^ n := by
  have hW : otmRawThreshold ct kt ≤ n + 1 := Nat.le_trans hn (Nat.le_succ _)
  have hspec := Classical.choose_spec (Heller86.exists_exp_ge_poly (2 * ct) kt) (n + 1) hW
  have hpow : (2 : Nat) ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
  change Heller86.polyBound (2 * ct) kt (n + 1) ≤ 2 ^ (n + 1) at hspec
  unfold Heller86.polyBound at hspec
  rw [show n + 1 + 1 = n + 2 by omega] at hspec
  have hmul : (2 * ct) * (n + 2) ^ kt = 2 * (ct * (n + 2) ^ kt) := by ring
  unfold otmPolyFuel
  omega

/-- Threshold weight `W₀` above which target `e`'s polynomial step budget satisfies
`otmPolyFuel ct kt n ≤ 2 ^ n` for all `n ≥ W₀`. -/
noncomputable def otmDiagThreshold (e : Nat) : Nat :=
  let t := otmDecodeDiagTarget e
  otmRawThreshold t.2.2.2.1 t.2.2.2.2.1

/-- For all `n ≥ otmDiagThreshold e`, `otmPolyFuel ct kt n ≤ 2 ^ n`. -/
theorem otmDiagThreshold_spec (e n : Nat) (hn : otmDiagThreshold e ≤ n) :
    let t := otmDecodeDiagTarget e
    otmPolyFuel t.2.2.2.1 t.2.2.2.2.1 n ≤ 2 ^ n := by
  intro t
  exact otmRawThreshold_spec t.2.2.2.1 t.2.2.2.2.1 n hn

/-- Strictly increasing weight schedule assigning each `OracleTapeMachine` diagonalization
target `e : ℕ` a unique `diagBlock n`. -/
noncomputable def otmDiagWeight : Nat → Nat
  | 0 => otmDiagThreshold 0
  | e + 1 => max (otmDiagWeight e + 1) (otmDiagThreshold (e + 1))

/-- `otmDiagWeight` is strictly monotone in `e`. -/
theorem otmDiagWeight_strictMono : StrictMono otmDiagWeight :=
  strictMono_nat_of_lt_succ fun _ =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

/-- `otmDiagWeight e` dominates both `e` and `otmDiagThreshold e`. -/
theorem otmDiagWeight_ge (e : Nat) : e ≤ otmDiagWeight e ∧ otmDiagThreshold e ≤ otmDiagWeight e := by
  induction e with
  | zero => exact ⟨Nat.zero_le _, le_rfl⟩
  | succ e ih => exact ⟨le_trans (Nat.succ_le_succ ih.1) (le_max_left _ _), le_max_right _ _⟩

/-- Recover the unique diagonalization target index `e` assigned to `diagBlock n`, if any. -/
noncomputable def otmDiagAssign (n : Nat) : Option Nat :=
  letI := Classical.decPred (fun e => otmDiagWeight e = n)
  (List.range (n + 1)).find? (fun e => decide (otmDiagWeight e = n))

/-- Every target index `e` is assigned to weight `otmDiagWeight e`. -/
theorem otmDiagAssign_weight (e : Nat) : otmDiagAssign (otmDiagWeight e) = some e := by
  unfold otmDiagAssign
  have hmem : e ∈ List.range (otmDiagWeight e + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (otmDiagWeight_ge e).1)
  generalize hf : (List.range (otmDiagWeight e + 1)).find? _ = res
  cases res with
  | none =>
      have hnone := List.find?_eq_none.mp hf e hmem
      simp at hnone
  | some e' =>
      have hsome := List.find?_some hf
      simp only [decide_eq_true_eq] at hsome
      exact congrArg some (otmDiagWeight_strictMono.injective hsome)

/-- Inner diagonalization step on `diagBlock n` killing an `OracleTapeMachine` `NP` or
`co-NP` target `(p, wc, wd, ct, kt, isCo)`. -/
noncomputable def otmDiagStepCore (F : Heller86.PartialOracle) (n : Nat)
    (p : OracleTapeMachine.Program) (wc wd ct kt : Nat) (isCo : Bool) :
    Heller86.PartialOracle × Finset Word :=
  let x := Heller86.unaryWord n
  let fuel := otmPolyFuel ct kt n
  if isCo = false then
    letI := Classical.dec (∃ B : Heller86.Oracle, Heller86.Extends F B ∧
      ∃ w : Word, w.length = Heller86.polyBound wc wd n ∧
        OracleTapeMachine.evaluate p B (pairWord x w) fuel = some true)
    if h : ∃ B : Heller86.Oracle, Heller86.Extends F B ∧
        ∃ w : Word, w.length = Heller86.polyBound wc wd n ∧
          OracleTapeMachine.evaluate p B (pairWord x w) fuel = some true then
      let B := Classical.choose h
      let w := Classical.choose (Classical.choose_spec h).2
      let Q := otmQueriedStrings p B (pairWord x w) fuel
      (Heller86.freezeBlockDefault (Heller86.freezeSet F Q B) (Heller86.diagBlock n) false, Q)
    else
      (Heller86.freezeBlockDefault F (Heller86.diagBlock n) true, ∅)
  else
    letI := Classical.dec (∃ B : Heller86.Oracle, Heller86.Extends F B ∧
      ∃ w : Word, w.length = Heller86.polyBound wc wd n ∧
        OracleTapeMachine.evaluate p B (pairWord x w) fuel ≠ some true)
    if h : ∃ B : Heller86.Oracle, Heller86.Extends F B ∧
        ∃ w : Word, w.length = Heller86.polyBound wc wd n ∧
          OracleTapeMachine.evaluate p B (pairWord x w) fuel ≠ some true then
      let B := Classical.choose h
      let w := Classical.choose (Classical.choose_spec h).2
      let Q := otmQueriedStrings p B (pairWord x w) fuel
      (Heller86.freezeBlockDefault (Heller86.freezeSet F Q B) (Heller86.diagBlock n) true, Q)
    else
      (Heller86.freezeBlockDefault F (Heller86.diagBlock n) false, ∅)

/-- Priority-freezing diagonalization step on `diagBlock n` dispatching `otmDiagAssign n`. -/
noncomputable def otmDiagStep (F : Heller86.PartialOracle) (n : Nat) :
    Heller86.PartialOracle × Finset Word :=
  match otmDiagAssign n with
  | none => (Heller86.freezeBlockDefault F (Heller86.diagBlock n) false, ∅)
  | some e =>
      let t := otmDecodeDiagTarget e
      otmDiagStepCore F n t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2

/-- Refinement, query-count, and support invariants for `otmDiagStepCore`. -/
theorem otmDiagStepCore_refines_and_card (F : Heller86.PartialOracle) (n : Nat)
    (p : OracleTapeMachine.Program) (wc wd ct kt : Nat) (isCo : Bool)
    (hFuel : otmPolyFuel ct kt n ≤ 2 ^ n) :
    Heller86.Refines F (otmDiagStepCore F n p wc wd ct kt isCo).1 ∧
    (otmDiagStepCore F n p wc wd ct kt isCo).2.card ≤ 2 ^ n ∧
    (∀ w, ((otmDiagStepCore F n p wc wd ct kt isCo).1 w).isSome →
      (F w).isSome ∨ w ∈ (otmDiagStepCore F n p wc wd ct kt isCo).2 ∨ w ∈ Heller86.diagBlock n) := by
  unfold otmDiagStepCore
  cases isCo
  · simp only [↓reduceIte]
    by_cases h : ∃ B : Heller86.Oracle, Heller86.Extends F B ∧
        ∃ w : Word, w.length = Heller86.polyBound wc wd n ∧
          OracleTapeMachine.evaluate p B (pairWord (Heller86.unaryWord n) w)
            (otmPolyFuel ct kt n) = some true
    · simp only [h, ↓reduceDIte]
      set B := Classical.choose h; set w0 := Classical.choose (Classical.choose_spec h).2
      set Q := otmQueriedStrings p B (pairWord (Heller86.unaryWord n) w0) (otmPolyFuel ct kt n)
      refine ⟨Heller86.refines_trans (Heller86.freezeSet_refines F Q B)
          (Heller86.freezeBlockDefault_refines _ _ _),
        le_trans (otmQueriedStrings_card_le _ _ _ _) hFuel, fun w hw => ?_⟩
      rcases Heller86.freezeBlockDefault_isSome_mem hw with hfs | hb
      · rcases Heller86.freezeSet_isSome_mem hfs with hF | hq
        · exact Or.inl hF
        · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr hb)
    · simp only [h, ↓reduceDIte]
      refine ⟨Heller86.freezeBlockDefault_refines F (Heller86.diagBlock n) true, by simp, fun w hw => ?_⟩
      rcases Heller86.freezeBlockDefault_isSome_mem hw with hF | hb
      · exact Or.inl hF
      · exact Or.inr (Or.inr hb)
  · simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases h : ∃ B : Heller86.Oracle, Heller86.Extends F B ∧
        ∃ w : Word, w.length = Heller86.polyBound wc wd n ∧
          OracleTapeMachine.evaluate p B (pairWord (Heller86.unaryWord n) w)
            (otmPolyFuel ct kt n) ≠ some true
    · simp only [h, ↓reduceDIte]
      set B := Classical.choose h; set w0 := Classical.choose (Classical.choose_spec h).2
      set Q := otmQueriedStrings p B (pairWord (Heller86.unaryWord n) w0) (otmPolyFuel ct kt n)
      refine ⟨Heller86.refines_trans (Heller86.freezeSet_refines F Q B)
          (Heller86.freezeBlockDefault_refines _ _ _),
        le_trans (otmQueriedStrings_card_le _ _ _ _) hFuel, fun w hw => ?_⟩
      rcases Heller86.freezeBlockDefault_isSome_mem hw with hfs | hb
      · rcases Heller86.freezeSet_isSome_mem hfs with hF | hq
        · exact Or.inl hF
        · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr hb)
    · simp only [h, ↓reduceDIte]
      refine ⟨Heller86.freezeBlockDefault_refines F (Heller86.diagBlock n) false, by simp, fun w hw => ?_⟩
      rcases Heller86.freezeBlockDefault_isSome_mem hw with hF | hb
      · exact Or.inl hF
      · exact Or.inr (Or.inr hb)

/-- Refinement, query-count, and support invariants for `otmDiagStep`. -/
theorem otmDiagStep_refines_and_card (F : Heller86.PartialOracle) (n : Nat) :
    Heller86.Refines F (otmDiagStep F n).1 ∧
    (otmDiagStep F n).2.card ≤ 2 ^ n ∧
    (∀ w, ((otmDiagStep F n).1 w).isSome →
      (F w).isSome ∨ w ∈ (otmDiagStep F n).2 ∨ w ∈ Heller86.diagBlock n) := by
  unfold otmDiagStep
  cases hda : otmDiagAssign n with
  | none =>
      refine ⟨Heller86.freezeBlockDefault_refines F (Heller86.diagBlock n) false, by simp, fun w hw => ?_⟩
      rcases Heller86.freezeBlockDefault_isSome_mem hw with hF | hb
      · exact Or.inl hF
      · exact Or.inr (Or.inr hb)
  | some e =>
      have heq : otmDiagWeight e = n := by
        unfold otmDiagAssign at hda
        simpa using List.find?_some hda
      have hFuel := otmDiagThreshold_spec e n (heq ▸ (otmDiagWeight_ge e).2)
      exact otmDiagStepCore_refines_and_card F n _ _ _ _ _ _ hFuel

/-- Density promise and diagonalization outcome for any oracle `A` extending `otmDiagStep F n`. -/
theorem otmDiagStep_density_and_kill {F : Heller86.PartialOracle} {A : Heller86.Oracle}
    {S : Finset Word} {n : Nat}
    (hExt : Heller86.Extends (otmDiagStep F n).1 A)
    (hPre : ∀ w ∈ Heller86.diagBlock n, (F w).isSome → w ∈ S)
    (hBudget : 4 * (S.card + 2 ^ n) ≤ 2 ^ Heller86.blockCoins n) :
    (3 * 2 ^ Heller86.blockCoins n ≤
        4 * ((Heller86.allWordsOfLen (Heller86.blockCoins n)).filter (fun r => A (false :: r) = true)).card ∨
      4 * ((Heller86.allWordsOfLen (Heller86.blockCoins n)).filter (fun r => A (false :: r) = true)).card ≤
        2 ^ Heller86.blockCoins n) ∧
    (∀ e, otmDiagAssign n = some e →
      let t := otmDecodeDiagTarget e
      if t.2.2.2.2.2 = false then
        Heller86.MajLang A (Heller86.unaryWord n) ↔
          ¬ ∃ w : Word, w.length = Heller86.polyBound t.2.1 t.2.2.1 n ∧
            OracleTapeMachine.evaluate t.1 A (pairWord (Heller86.unaryWord n) w)
              (otmPolyFuel t.2.2.2.1 t.2.2.2.2.1 n) = some true
      else
        Heller86.MajLang A (Heller86.unaryWord n) ↔
          ¬ ∀ w : Word, w.length = Heller86.polyBound t.2.1 t.2.2.1 n →
            OracleTapeMachine.evaluate t.1 A (pairWord (Heller86.unaryWord n) w)
              (otmPolyFuel t.2.2.2.1 t.2.2.2.2.1 n) = some true) := by
  have hFiltEq := Heller86.card_diagBlock_filter_eq A n
  have hCardD : (Heller86.diagBlock n).card = 2 ^ Heller86.blockCoins n := Heller86.card_diagBlock n
  have hCase : ∀ e, otmDiagAssign n = some e →
      (3 * 2 ^ Heller86.blockCoins n ≤
          4 * ((Heller86.allWordsOfLen (Heller86.blockCoins n)).filter
            (fun r => A (false :: r) = true)).card ∨
        4 * ((Heller86.allWordsOfLen (Heller86.blockCoins n)).filter
            (fun r => A (false :: r) = true)).card ≤
          2 ^ Heller86.blockCoins n) ∧
      (let t := otmDecodeDiagTarget e
       if t.2.2.2.2.2 = false then
         Heller86.MajLang A (Heller86.unaryWord n) ↔
           ¬ ∃ w : Word, w.length = Heller86.polyBound t.2.1 t.2.2.1 n ∧
             OracleTapeMachine.evaluate t.1 A (pairWord (Heller86.unaryWord n) w)
               (otmPolyFuel t.2.2.2.1 t.2.2.2.2.1 n) = some true
       else
         Heller86.MajLang A (Heller86.unaryWord n) ↔
           ¬ ∀ w : Word, w.length = Heller86.polyBound t.2.1 t.2.2.1 n →
             OracleTapeMachine.evaluate t.1 A (pairWord (Heller86.unaryWord n) w)
               (otmPolyFuel t.2.2.2.1 t.2.2.2.2.1 n) = some true) := by
    intro e hda
    dsimp only
    have heq : otmDiagWeight e = n := by
      unfold otmDiagAssign at hda
      simpa using List.find?_some hda
    have hFuel := otmDiagThreshold_spec e n (heq ▸ (otmDiagWeight_ge e).2)
    set t := otmDecodeDiagTarget e; set p := t.1; set wc := t.2.1; set wd := t.2.2.1
    set ct := t.2.2.2.1; set kt := t.2.2.2.2.1
    have hExtCore : Heller86.Extends (otmDiagStepCore F n p wc wd ct kt t.2.2.2.2.2).1 A := by
      simpa [otmDiagStep, hda] using hExt
    have hExtF : Heller86.Extends F A :=
      Heller86.extends_of_refines
        (otmDiagStepCore_refines_and_card F n p wc wd ct kt t.2.2.2.2.2 hFuel).1 hExtCore
    cases hpar : t.2.2.2.2.2
    · simp only [↓reduceIte]
      have hExt1 := hExtCore
      rw [otmDiagStepCore, hpar] at hExt1
      simp only [↓reduceIte] at hExt1
      by_cases hex : ∃ B : Heller86.Oracle, Heller86.Extends F B ∧
          ∃ w : Word, w.length = Heller86.polyBound wc wd n ∧
            OracleTapeMachine.evaluate p B (pairWord (Heller86.unaryWord n) w)
              (otmPolyFuel ct kt n) = some true
      · set B := Classical.choose hex; have hB := Classical.choose_spec hex
        set w0 := Classical.choose hB.2; have hw0 := Classical.choose_spec hB.2
        set Q := otmQueriedStrings p B (pairWord (Heller86.unaryWord n) w0) (otmPolyFuel ct kt n)
        have hQle : Q.card ≤ 2 ^ n := le_trans (otmQueriedStrings_card_le _ _ _ _) hFuel
        simp only [hex, ↓reduceDIte] at hExt1
        have hEf : Heller86.Extends (Heller86.freezeBlockDefault (Heller86.freezeSet F Q B)
            (Heller86.diagBlock n) false) A := hExt1
        have hEfq : Heller86.Extends (Heller86.freezeSet F Q B) A :=
          Heller86.extends_of_refines (Heller86.freezeBlockDefault_refines _ _ _) hEf
        have hAgreeQ : ∀ u ∈ Q, A u = B u := Heller86.agree_on_freezeSet hB.1 hEfq
        have hRunA : OracleTapeMachine.evaluate p A (pairWord (Heller86.unaryWord n) w0)
            (otmPolyFuel ct kt n) = some true := by
          rw [← otm_evaluate_eq_of_oracle_agree p B A _ _ fun q hq => (hAgreeQ q hq).symm]
          exact hw0.2
        have hSubQ : ∀ w ∈ Heller86.diagBlock n, (Heller86.freezeSet F Q B w).isSome → w ∈ S ∪ Q := by
          intro w hw hs
          rcases Heller86.freezeSet_isSome_mem hs with hFw | hq
          · exact Finset.mem_union_left Q (hPre w hw hFw)
          · exact Finset.mem_union_right S hq
        have hDens : 4 * ((Heller86.allWordsOfLen (Heller86.blockCoins n)).filter
            (fun r => A (false :: r) = true)).card ≤ 2 ^ Heller86.blockCoins n := by
          rw [← hFiltEq]
          have hle := Heller86.card_true_le_of_freezeBlockDefault_false hEf hSubQ
          have hu := Finset.card_union_le S Q
          omega
        refine ⟨Or.inr hDens, ⟨fun hMaj => ?_, fun hnot => False.elim (hnot ⟨w0, hw0.1, hRunA⟩)⟩⟩
        have hpos : 1 ≤ 2 ^ Heller86.blockCoins n := Nat.one_le_two_pow
        have h34 := hMaj.2; simp only [Heller86.unaryWord_length] at h34; omega
      · simp only [hex, ↓reduceDIte] at hExt1
        have hEf : Heller86.Extends (Heller86.freezeBlockDefault F (Heller86.diagBlock n) true) A :=
          hExt1
        have hDens : 3 * 2 ^ Heller86.blockCoins n ≤
            4 * ((Heller86.allWordsOfLen (Heller86.blockCoins n)).filter
              (fun r => A (false :: r) = true)).card := by
          rw [← hFiltEq]
          have hge := Heller86.card_true_ge_of_freezeBlockDefault_true hEf hPre
          rw [hCardD] at hge; omega
        refine ⟨Or.inl hDens, ⟨fun _ hexA => hex ⟨A, hExtF, hexA⟩, fun _ => ?_⟩⟩
        exact ⟨(congrArg Heller86.unaryWord (Heller86.unaryWord_length n)).symm,
          by simpa [Heller86.unaryWord_length] using hDens⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hExt1 := hExtCore
      rw [otmDiagStepCore, hpar] at hExt1
      simp only [Bool.true_eq_false, ↓reduceIte] at hExt1
      by_cases hex : ∃ B : Heller86.Oracle, Heller86.Extends F B ∧
          ∃ w : Word, w.length = Heller86.polyBound wc wd n ∧
            OracleTapeMachine.evaluate p B (pairWord (Heller86.unaryWord n) w)
              (otmPolyFuel ct kt n) ≠ some true
      · set B := Classical.choose hex; have hB := Classical.choose_spec hex
        set w0 := Classical.choose hB.2; have hw0 := Classical.choose_spec hB.2
        set Q := otmQueriedStrings p B (pairWord (Heller86.unaryWord n) w0) (otmPolyFuel ct kt n)
        have hQle : Q.card ≤ 2 ^ n := le_trans (otmQueriedStrings_card_le _ _ _ _) hFuel
        simp only [hex, ↓reduceDIte] at hExt1
        have hEt : Heller86.Extends (Heller86.freezeBlockDefault (Heller86.freezeSet F Q B)
            (Heller86.diagBlock n) true) A := hExt1
        have hEfq : Heller86.Extends (Heller86.freezeSet F Q B) A :=
          Heller86.extends_of_refines (Heller86.freezeBlockDefault_refines _ _ _) hEt
        have hAgreeQ : ∀ u ∈ Q, A u = B u := Heller86.agree_on_freezeSet hB.1 hEfq
        have hRunA : OracleTapeMachine.evaluate p A (pairWord (Heller86.unaryWord n) w0)
            (otmPolyFuel ct kt n) ≠ some true := by
          rw [← otm_evaluate_eq_of_oracle_agree p B A _ _ fun q hq => (hAgreeQ q hq).symm]
          exact hw0.2
        have hSubQ : ∀ w ∈ Heller86.diagBlock n, (Heller86.freezeSet F Q B w).isSome → w ∈ S ∪ Q := by
          intro w hw hs
          rcases Heller86.freezeSet_isSome_mem hs with hFw | hq
          · exact Finset.mem_union_left Q (hPre w hw hFw)
          · exact Finset.mem_union_right S hq
        have hDens : 3 * 2 ^ Heller86.blockCoins n ≤
            4 * ((Heller86.allWordsOfLen (Heller86.blockCoins n)).filter
              (fun r => A (false :: r) = true)).card := by
          rw [← hFiltEq]
          have hge := Heller86.card_true_ge_of_freezeBlockDefault_true hEt hSubQ
          have hu := Finset.card_union_le S Q
          rw [hCardD] at hge; omega
        refine ⟨Or.inl hDens, ⟨fun _ hall => hRunA (hall w0 hw0.1), fun _ => ?_⟩⟩
        exact ⟨(congrArg Heller86.unaryWord (Heller86.unaryWord_length n)).symm,
          by simpa [Heller86.unaryWord_length] using hDens⟩
      · simp only [hex, ↓reduceDIte] at hExt1
        have hEf : Heller86.Extends (Heller86.freezeBlockDefault F (Heller86.diagBlock n) false) A :=
          hExt1
        have hDens : 4 * ((Heller86.allWordsOfLen (Heller86.blockCoins n)).filter
            (fun r => A (false :: r) = true)).card ≤ 2 ^ Heller86.blockCoins n := by
          rw [← hFiltEq]
          have hle := Heller86.card_true_le_of_freezeBlockDefault_false hEf hPre
          omega
        refine ⟨Or.inr hDens, ⟨fun hMaj => ?_, fun hnot => False.elim (hnot fun w hw => ?_)⟩⟩
        · have hpos : 1 ≤ 2 ^ Heller86.blockCoins n := Nat.one_le_two_pow
          have h34 := hMaj.2; simp only [Heller86.unaryWord_length] at h34; omega
        · by_contra hne; exact hex ⟨A, hExtF, w, hw, hne⟩
  constructor
  · cases hda : otmDiagAssign n with
    | none =>
        right; rw [← hFiltEq]
        have hE : Heller86.Extends (Heller86.freezeBlockDefault F (Heller86.diagBlock n) false) A := by
          simpa [otmDiagStep, hda] using hExt
        have hle := Heller86.card_true_le_of_freezeBlockDefault_false hE hPre
        have h4S : 4 * S.card ≤ 2 ^ Heller86.blockCoins n :=
          le_trans (Nat.mul_le_mul_left 4 (Nat.le_add_right S.card (2 ^ n))) hBudget
        omega
    | some e => exact (hCase e hda).1
  · exact fun e hda => (hCase e hda).2

/-- Universal step-charged `NEXP^A` query acceptance predicate for `u = (eP, x, wExp, tExp)`. -/
def OTMNExpAccepts (A : Heller86.Oracle) (u : Heller86.NExpQuery) : Prop :=
  ∃ w : Word, w.length = 2 ^ u.2.2.1 ∧
    OracleTapeMachine.evaluate (OracleTapeMachine.decodeProgram u.1) A
      (pairWord u.2.1 w) (2 ^ u.2.2.2) = some true

/-- Priority-freezing construction step for `clockedHellerOracle` at stage `k`. -/
noncomputable def clockedHellerStep (F : Heller86.PartialOracle) (k : Nat) :
    Heller86.PartialOracle × Finset Word :=
  match Heller86.stageTask k with
  | .encode u =>
      letI := Classical.dec (∃ B : Heller86.Oracle, Heller86.Extends F B ∧ OTMNExpAccepts B u)
      if h : ∃ B : Heller86.Oracle, Heller86.Extends F B ∧ OTMNExpAccepts B u then
        let B := Classical.choose h
        let w0 := Classical.choose (Classical.choose_spec h).2
        let Q := otmQueriedStrings (OracleTapeMachine.decodeProgram u.1) B
          (pairWord u.2.1 w0) (2 ^ u.2.2.2)
        (Heller86.freezeBlockDefault (Heller86.freezeSet F Q B) (Heller86.codeBlock u) true, Q)
      else
        (Heller86.freezeBlockDefault F (Heller86.codeBlock u) false, ∅)
  | .diag n => otmDiagStep F n

/-- Step invariants for `clockedHellerStep`. -/
theorem clockedHellerStep_refines_and_card (F : Heller86.PartialOracle) (k : Nat) :
    Heller86.Refines F (clockedHellerStep F k).1 ∧
    (clockedHellerStep F k).2.card ≤ 2 ^ (Heller86.stageTask k).weight ∧
    (∀ w, ((clockedHellerStep F k).1 w).isSome →
      (F w).isSome ∨ w ∈ (clockedHellerStep F k).2 ∨ w ∈ (Heller86.stageTask k).block) := by
  unfold clockedHellerStep
  cases ht : Heller86.stageTask k with
  | diag n => simpa [Heller86.StageTask.weight, Heller86.StageTask.block] using otmDiagStep_refines_and_card F n
  | encode u =>
      simp only [Heller86.StageTask.weight, Heller86.StageTask.block]
      by_cases h : ∃ B : Heller86.Oracle, Heller86.Extends F B ∧ OTMNExpAccepts B u
      · simp only [h, ↓reduceDIte]
        set B := Classical.choose h; set w0 := Classical.choose (Classical.choose_spec h).2
        set Q := otmQueriedStrings (OracleTapeMachine.decodeProgram u.1) B (pairWord u.2.1 w0) (2 ^ u.2.2.2)
        have hQle : Q.card ≤ 2 ^ Heller86.queryWeight u :=
          le_trans (otmQueriedStrings_card_le _ _ _ _)
            (Nat.pow_le_pow_right (by omega) (by unfold Heller86.queryWeight; omega))
        refine ⟨Heller86.refines_trans (Heller86.freezeSet_refines F Q B)
            (Heller86.freezeBlockDefault_refines _ _ _), hQle, fun w hw => ?_⟩
        rcases Heller86.freezeBlockDefault_isSome_mem hw with hfs | hb
        · rcases Heller86.freezeSet_isSome_mem hfs with hF | hq
          · exact Or.inl hF
          · exact Or.inr (Or.inl hq)
        · exact Or.inr (Or.inr hb)
      · simp only [h, ↓reduceDIte]
        refine ⟨Heller86.freezeBlockDefault_refines F (Heller86.codeBlock u) false, by simp, fun w hw => ?_⟩
        rcases Heller86.freezeBlockDefault_isSome_mem hw with hF | hb
        · exact Or.inl hF
        · exact Or.inr (Or.inr hb)

/-- Staged `(PartialOracle, ExtFrozen)` pair for `clockedHellerOracle`. -/
noncomputable def clockedHellerStagePair : Nat → Heller86.PartialOracle × Finset Word
  | 0 => (Heller86.emptyPartial, ∅)
  | k + 1 =>
      let prev := clockedHellerStagePair k
      let next := clockedHellerStep prev.1 k
      (next.1, prev.2 ∪ next.2)

/-- Stage `k` partial oracle of `clockedHellerOracle`. -/
noncomputable def clockedHellerStage (k : Nat) : Heller86.PartialOracle := (clockedHellerStagePair k).1

/-- Stage `k` accumulated external frozen queries of `clockedHellerOracle`. -/
noncomputable def clockedHellerExtFrozen (k : Nat) : Finset Word := (clockedHellerStagePair k).2

/-- Monotonicity of `clockedHellerStage`. -/
theorem clockedHellerStage_refines {k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    Heller86.Refines (clockedHellerStage k₁) (clockedHellerStage k₂) := by
  induction h with
  | refl => exact Heller86.refines_refl _
  | step _ ih => exact Heller86.refines_trans ih (clockedHellerStep_refines_and_card _ _).1

/-- Support and external-query budget invariants of `clockedHellerStage k`. -/
theorem clockedHellerStage_invariants (k : Nat) :
    (clockedHellerExtFrozen k).card ≤ ∑ j ∈ Finset.range k, 2 ^ (Heller86.stageTask j).weight ∧
    ∀ w, (clockedHellerStage k w).isSome →
      w ∈ clockedHellerExtFrozen k ∨ ∃ j < k, w ∈ (Heller86.stageTask j).block := by
  induction k with
  | zero =>
      refine ⟨by simp [clockedHellerExtFrozen, clockedHellerStagePair], fun w hw => ?_⟩
      simp [clockedHellerStage, clockedHellerStagePair, Heller86.emptyPartial] at hw
  | succ k ih =>
      have hst := clockedHellerStep_refines_and_card (clockedHellerStage k) k
      constructor
      · rw [Finset.sum_range_succ]
        exact le_trans (Finset.card_union_le (clockedHellerExtFrozen k) _)
          (Nat.add_le_add ih.1 hst.2.1)
      · intro w hw
        rcases hst.2.2 w hw with hprev | hq | hblk
        · rcases ih.2 w hprev with hext | ⟨j, hj, hbj⟩
          · exact Or.inl (Finset.mem_union_left _ hext)
          · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hbj⟩
        · exact Or.inl (Finset.mem_union_right _ hq)
        · exact Or.inr ⟨k, Nat.lt_succ_self k, hblk⟩

/-- Budget bound: prior external queries plus `2 ^ W` fit in at most `1/4` of `(stageTask k).block`. -/
theorem clockedHellerStage_budget (k : Nat) :
    4 * ((clockedHellerExtFrozen k).card + 2 ^ (Heller86.stageTask k).weight) ≤
      2 ^ Heller86.blockCoins (Heller86.stageTask k).weight := by
  set W := (Heller86.stageTask k).weight
  have hInv := (clockedHellerStage_invariants k).1
  have hSumLe : ∑ j ∈ Finset.range k, 2 ^ (Heller86.stageTask j).weight ≤ k * 2 ^ W := by
    have hgen : ∀ m, m ≤ k → ∑ j ∈ Finset.range m, 2 ^ (Heller86.stageTask j).weight ≤ m * 2 ^ W := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm; rw [Finset.sum_range_succ, Nat.succ_mul]
          exact Nat.add_le_add (ih (by omega))
            (Nat.pow_le_pow_right (by omega) (Heller86.stageTask_weight_mono (by omega)))
    exact hgen k le_rfl
  have hExtLe : (clockedHellerExtFrozen k).card ≤ 2 ^ (5 * W + 3) := calc
    (clockedHellerExtFrozen k).card ≤ k * 2 ^ W := le_trans hInv hSumLe
    _ ≤ 2 ^ (4 * W + 3) * 2 ^ W := Nat.mul_le_mul_right _ (le_of_lt (Heller86.stageIdx_lt_bound k))
    _ = 2 ^ (5 * W + 3) := by rw [← pow_add]; congr 1; omega
  have h2WLe : 2 ^ W ≤ 2 ^ (5 * W + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hAdd : (clockedHellerExtFrozen k).card + 2 ^ W ≤ 2 * 2 ^ (5 * W + 3) := by omega
  have hpow : 2 ^ (5 * W + 8) = 32 * 2 ^ (5 * W + 3) := by
    rw [show 5 * W + 8 = (5 * W + 3) + 5 by omega, Nat.pow_add]; ring
  have hMul : 4 * (2 * 2 ^ (5 * W + 3)) ≤ 2 ^ Heller86.blockCoins W := by
    unfold Heller86.blockCoins; rw [hpow]; omega
  exact le_trans (Nat.mul_le_mul_left 4 hAdd) hMul

/-- **Step-Charged Heller (1986) Priority-Freezing Oracle (`clockedHellerOracle`,
`https://doi.org/10.1016/s0019-9958(86)80012-2`):** limit oracle encoding all step-charged
`OracleTapeMachine` `NEXP^A` queries while diagonalizing against all step-charged `NP^A`
and `co-NP^A` verifiers over `MajLang`. -/
noncomputable def clockedHellerOracle : Heller86.Oracle := fun w =>
  letI := Classical.dec (∃ k, (clockedHellerStage k w).isSome)
  if h : ∃ k, (clockedHellerStage k w).isSome then
    (clockedHellerStage (Nat.find h) w).get (Nat.find_spec h)
  else false

/-- `clockedHellerOracle` extends every stage `clockedHellerStage k`. -/
theorem clockedHellerOracle_extends_stage (k : Nat) :
    Heller86.Extends (clockedHellerStage k) clockedHellerOracle := by
  intro w b hw
  classical
  have hex : ∃ j, (clockedHellerStage j w).isSome := ⟨k, by simp [hw]⟩
  unfold clockedHellerOracle; simp only [hex, ↓reduceDIte]
  set j0 := Nat.find hex
  have hj0Some : (clockedHellerStage j0 w).isSome := Nat.find_spec hex
  have h1 := clockedHellerStage_refines (le_max_left j0 k) w _ (Option.some_get hj0Some).symm
  have h2 := clockedHellerStage_refines (le_max_right j0 k) w b hw
  rw [h1] at h2; exact Option.some.inj h2

/-- Any pre-frozen string in `(stageTask k).block` lies in `clockedHellerExtFrozen k`. -/
theorem clockedHellerStage_prefrozen_in_ext (k : Nat) :
    ∀ w ∈ (Heller86.stageTask k).block, (clockedHellerStage k w).isSome →
      w ∈ clockedHellerExtFrozen k := by
  intro w hw hs
  rcases (clockedHellerStage_invariants k).2 w hs with hext | ⟨j, hj, hbj⟩
  · exact hext
  · have hne : Heller86.stageTask j ≠ Heller86.stageTask k :=
      fun h => (Nat.ne_of_lt hj) (Heller86.stageTask_injective h)
    exact False.elim (Finset.disjoint_left.mp (Heller86.StageTask.disjoint_block hne) hbj hw)

/-- `clockedHellerOracle` satisfies the `3/4`-vs-`1/4` promise on EVERY diagonal block `n`. -/
theorem clockedHellerOracle_diagBlock_promise (n : Nat) :
    3 * 2 ^ Heller86.blockCoins n ≤
      4 * ((Heller86.allWordsOfLen (Heller86.blockCoins n)).filter
        (fun r => clockedHellerOracle (false :: r) = true)).card ∨
    4 * ((Heller86.allWordsOfLen (Heller86.blockCoins n)).filter
        (fun r => clockedHellerOracle (false :: r) = true)).card ≤
      2 ^ Heller86.blockCoins n := by
  obtain ⟨k, _, htk⟩ := Heller86.exists_stageIdx (.diag n)
  have hExt : Heller86.Extends (otmDiagStep (clockedHellerStage k) n).1 clockedHellerOracle := by
    simpa [clockedHellerStage, clockedHellerStagePair, clockedHellerStep, htk] using
      clockedHellerOracle_extends_stage (k + 1)
  have hPre : ∀ w ∈ Heller86.diagBlock n, (clockedHellerStage k w).isSome →
      w ∈ clockedHellerExtFrozen k := fun w hw hs =>
    clockedHellerStage_prefrozen_in_ext k w (by simpa [htk, Heller86.StageTask.block] using hw) hs
  have hBud : 4 * ((clockedHellerExtFrozen k).card + 2 ^ n) ≤ 2 ^ Heller86.blockCoins n := by
    simpa [htk, Heller86.StageTask.weight] using clockedHellerStage_budget k
  exact (otmDiagStep_density_and_kill hExt hPre hBud).1

/-- **Coding Guarantee of `clockedHellerOracle`:** every `u : NExpQuery` has `≥ 3/4` YES density
in `codeBlock u` iff `OTMNExpAccepts clockedHellerOracle u` (and `≤ 1/4` otherwise). -/
theorem clockedHellerOracle_codeBlock_density (u : Heller86.NExpQuery) :
    (OTMNExpAccepts clockedHellerOracle u →
      3 * 2 ^ Heller86.blockCoins (Heller86.queryWeight u) ≤
        4 * ((Heller86.allWordsOfLen (Heller86.blockCoins (Heller86.queryWeight u))).filter
          (fun r => clockedHellerOracle (Heller86.codeTag u ++ r) = true)).card) ∧
    (¬ OTMNExpAccepts clockedHellerOracle u →
      4 * ((Heller86.allWordsOfLen (Heller86.blockCoins (Heller86.queryWeight u))).filter
        (fun r => clockedHellerOracle (Heller86.codeTag u ++ r) = true)).card ≤
          2 ^ Heller86.blockCoins (Heller86.queryWeight u)) := by
  obtain ⟨k, _, htk⟩ := Heller86.exists_stageIdx (.encode u)
  have hExtNext : Heller86.Extends (clockedHellerStep (clockedHellerStage k) k).1 clockedHellerOracle :=
    clockedHellerOracle_extends_stage (k + 1)
  have hExtCur : Heller86.Extends (clockedHellerStage k) clockedHellerOracle :=
    clockedHellerOracle_extends_stage k
  have hPre : ∀ w ∈ Heller86.codeBlock u, (clockedHellerStage k w).isSome →
      w ∈ clockedHellerExtFrozen k := fun w hw hs =>
    clockedHellerStage_prefrozen_in_ext k w (by simpa [htk, Heller86.StageTask.block] using hw) hs
  have hBud : 4 * ((clockedHellerExtFrozen k).card + 2 ^ Heller86.queryWeight u) ≤
      2 ^ Heller86.blockCoins (Heller86.queryWeight u) := by
    simpa [htk, Heller86.StageTask.weight] using clockedHellerStage_budget k
  have hCardEq : ((Heller86.codeBlock u).filter (fun w => clockedHellerOracle w = true)).card =
      ((Heller86.allWordsOfLen (Heller86.blockCoins (Heller86.queryWeight u))).filter
        (fun r => clockedHellerOracle (Heller86.codeTag u ++ r) = true)).card := by
    symm
    refine Finset.card_bij (fun r _ => Heller86.codeTag u ++ r) ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Heller86.mem_allWordsOfLen] at hr
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨r, (Heller86.mem_allWordsOfLen _ r).mpr hr.1, rfl⟩, hr.2⟩
    · intro _ _ _ _ h; exact List.append_cancel_left h
    · intro w hw
      simp only [Finset.mem_filter, Heller86.codeBlock, Finset.mem_image, Heller86.mem_allWordsOfLen] at hw
      obtain ⟨⟨r, hr, rfl⟩, hA⟩ := hw
      exact ⟨r, Finset.mem_filter.mpr ⟨(Heller86.mem_allWordsOfLen _ r).mpr hr, hA⟩, rfl⟩
  simp only [← hCardEq]
  by_cases hex : ∃ B : Heller86.Oracle, Heller86.Extends (clockedHellerStage k) B ∧ OTMNExpAccepts B u
  · set B := Classical.choose hex; set w0 := Classical.choose (Classical.choose_spec hex).2
    have hB := Classical.choose_spec hex; have hw0 := Classical.choose_spec hB.2
    set Q := otmQueriedStrings (OracleTapeMachine.decodeProgram u.1) B (pairWord u.2.1 w0) (2 ^ u.2.2.2)
    have hQle : Q.card ≤ 2 ^ Heller86.queryWeight u :=
      le_trans (otmQueriedStrings_card_le _ _ _ _)
        (Nat.pow_le_pow_right (by omega) (by unfold Heller86.queryWeight; omega))
    have hEt : Heller86.Extends (Heller86.freezeBlockDefault (Heller86.freezeSet (clockedHellerStage k) Q B)
        (Heller86.codeBlock u) true) clockedHellerOracle := by
      simpa [clockedHellerStep, htk, hex, B, w0, Q] using hExtNext
    have hEfq : Heller86.Extends (Heller86.freezeSet (clockedHellerStage k) Q B) clockedHellerOracle :=
      Heller86.extends_of_refines (Heller86.freezeBlockDefault_refines _ _ _) hEt
    have hAgree : ∀ q ∈ Q, clockedHellerOracle q = B q := Heller86.agree_on_freezeSet hB.1 hEfq
    have hEvEq := otm_evaluate_eq_of_oracle_agree (OracleTapeMachine.decodeProgram u.1) B
      clockedHellerOracle (pairWord u.2.1 w0) (2 ^ u.2.2.2) fun q hq => (hAgree q hq).symm
    have hAccH : OTMNExpAccepts clockedHellerOracle u := ⟨w0, hw0.1, by rw [← hEvEq]; exact hw0.2⟩
    have hSubQ : ∀ w ∈ Heller86.codeBlock u,
        (Heller86.freezeSet (clockedHellerStage k) Q B w).isSome →
        w ∈ clockedHellerExtFrozen k ∪ Q := by
      intro w hw hs
      rcases Heller86.freezeSet_isSome_mem hs with hFw | hq
      · exact Finset.mem_union_left Q (hPre w hw hFw)
      · exact Finset.mem_union_right _ hq
    have hGe := Heller86.card_true_ge_of_freezeBlockDefault_true hEt hSubQ
    rw [Heller86.card_codeBlock] at hGe
    have huCard := Finset.card_union_le (clockedHellerExtFrozen k) Q
    exact ⟨fun _ => by omega, fun hnot => False.elim (hnot hAccH)⟩
  · have hEf : Heller86.Extends (Heller86.freezeBlockDefault (clockedHellerStage k)
        (Heller86.codeBlock u) false) clockedHellerOracle := by
      simpa [clockedHellerStep, htk, hex] using hExtNext
    have hNoH : ¬ OTMNExpAccepts clockedHellerOracle u := fun hAcc => hex ⟨clockedHellerOracle, hExtCur, hAcc⟩
    have hLe := Heller86.card_true_le_of_freezeBlockDefault_false hEf hPre
    have h4E : 4 * (clockedHellerExtFrozen k).card ≤ 2 ^ Heller86.blockCoins (Heller86.queryWeight u) :=
      le_trans (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) hBud
    exact ⟨fun hAcc => False.elim (hNoH hAcc), fun _ => by omega⟩

/-- `clockedHellerOracle` kills EVERY step-charged `NP` verifier against `MajLang clockedHellerOracle`. -/
theorem clockedHellerOracle_majLang_not_in_np :
    ¬ ClockedHellerInNPA clockedHellerOracle (Heller86.MajLang clockedHellerOracle) := by
  rintro ⟨p, wc, wd, ct, kt, _, hL⟩
  let e := otmEncodeDiagTarget p wc wd ct kt false
  let n := otmDiagWeight e
  obtain ⟨k, _, htk⟩ := Heller86.exists_stageIdx (.diag n)
  have hExt : Heller86.Extends (otmDiagStep (clockedHellerStage k) n).1 clockedHellerOracle := by
    simpa [clockedHellerStage, clockedHellerStagePair, clockedHellerStep, htk] using
      clockedHellerOracle_extends_stage (k + 1)
  have hPre : ∀ w ∈ Heller86.diagBlock n, (clockedHellerStage k w).isSome →
      w ∈ clockedHellerExtFrozen k := fun w hw hs =>
    clockedHellerStage_prefrozen_in_ext k w (by simpa [htk, Heller86.StageTask.block] using hw) hs
  have hBud : 4 * ((clockedHellerExtFrozen k).card + 2 ^ n) ≤ 2 ^ Heller86.blockCoins n := by
    simpa [htk, Heller86.StageTask.weight] using clockedHellerStage_budget k
  have hKill := (otmDiagStep_density_and_kill hExt hPre hBud).2 e (otmDiagAssign_weight e)
  simp only [e, otmDecode_encodeDiagTarget, ↓reduceIte] at hKill
  have hMatch := hL (Heller86.unaryWord n)
  simp only [Heller86.unaryWord_length] at hMatch
  have hc := hMatch.symm.trans hKill
  exact (fun hp => (hc.mp hp) hp) (hc.mpr fun hp => (hc.mp hp) hp)

/-- `clockedHellerOracle` kills EVERY step-charged `co-NP` verifier against `MajLang clockedHellerOracle`. -/
theorem clockedHellerOracle_majLang_not_in_conp :
    ¬ ClockedHellerInCoNPA clockedHellerOracle (Heller86.MajLang clockedHellerOracle) := by
  rintro ⟨p, wc, wd, ct, kt, _, hL⟩
  let e := otmEncodeDiagTarget p wc wd ct kt true
  let n := otmDiagWeight e
  obtain ⟨k, _, htk⟩ := Heller86.exists_stageIdx (.diag n)
  have hExt : Heller86.Extends (otmDiagStep (clockedHellerStage k) n).1 clockedHellerOracle := by
    simpa [clockedHellerStage, clockedHellerStagePair, clockedHellerStep, htk] using
      clockedHellerOracle_extends_stage (k + 1)
  have hPre : ∀ w ∈ Heller86.diagBlock n, (clockedHellerStage k w).isSome →
      w ∈ clockedHellerExtFrozen k := fun w hw hs =>
    clockedHellerStage_prefrozen_in_ext k w (by simpa [htk, Heller86.StageTask.block] using hw) hs
  have hBud : 4 * ((clockedHellerExtFrozen k).card + 2 ^ n) ≤ 2 ^ Heller86.blockCoins n := by
    simpa [htk, Heller86.StageTask.weight] using clockedHellerStage_budget k
  have hKill := (otmDiagStep_density_and_kill hExt hPre hBud).2 e (otmDiagAssign_weight e)
  simp only [e, otmDecode_encodeDiagTarget, Bool.true_eq_false, ↓reduceIte] at hKill
  have hMatch := hL (Heller86.unaryWord n)
  simp only [Heller86.unaryWord_length] at hMatch
  have hc := hMatch.symm.trans hKill
  exact (fun hp => (hc.mp hp) hp) (hc.mpr fun hp => (hc.mp hp) hp)

private theorem otmCondSingleQuery_eval {condFn : Word → Bool} (condW qFn : Word → Word)
    (hcond : CorePolyTimeFn condW) (hcond_eq : ∀ inp, condW inp = [condFn inp])
    (hq : CorePolyTimeFn qFn) (cq dq : Nat)
    (hcq : ∀ inp : Word, (qFn inp).length ≤ Heller86.polyBound cq dq inp.length) :
    ∃ (p : OracleTapeMachine.Program) (K D : Nat), 1 ≤ K ∧ 1 ≤ D ∧
      ∀ (A : Heller86.Oracle) (inp : Word),
        OracleTapeMachine.evaluate p A inp (otmPolyFuel K D inp.length) =
          some (if condFn inp then A (qFn inp) else false) := by
  let fInit : Word → Word := fun inp =>
    if (condW inp).headD false then pairWord [false] (pairWord (qFn inp) [])
    else pairWord [] (pairWord [] [])
  let fStep : Word → Word := fun pkt =>
    if pkt.headD false then pairWord [true] (pairWord [] []) else pairWord [] (pairWord [] [])
  have hcond' : CorePolyTimeFn (fun inp => [condFn inp]) := hcond.of_eq hcond_eq
  have hfInit : CorePolyTimeFn fInit :=
    (core_iteBool hcond' (core_pair (core_const [false]) (core_pair hq (core_const [])))
      (core_const (pairWord [] (pairWord [] [])))).of_eq fun inp => by
      dsimp only [fInit]; rw [hcond_eq inp]; cases condFn inp <;> rfl
  have hfStep : CorePolyTimeFn fStep :=
    (core_ite core_id (core_const (pairWord [true] (pairWord [] [])))
      (core_const (pairWord [] (pairWord [] [])))).of_eq fun pkt => by
      dsimp only [fStep]; cases pkt with | nil => rfl | cons b _ => cases b <;> rfl
  obtain ⟨p, c1, d1, c2, d2, _, _, hCW⟩ := otmCoreWhile_core fInit fStep hfInit hfStep
  let K0 := 4 * cq + 20; let D0 := max dq 1
  refine ⟨p, (K0 + 3) * ((c1 + c2 + 8020) * (K0 + 10) ^ (max d1 d2 + 2)) + 2, D0 * (max d1 d2 + 3),
    by omega, Nat.mul_pos (by dsimp [D0]; omega) (by omega), fun A inp => ?_⟩
  let Qbd := Heller86.polyBound cq dq inp.length
  let Lbd := 4 * Qbd + 10
  let bOut := if condFn inp then A (qFn inp) else false
  let Inv : Nat → Word → Prop := fun _ pkt => pkt = [bOut]
  have hStepInv : ∀ (n' : Nat) (pkt : Word), Inv n' pkt → pkt.length ≤ Lbd ∧
      ∃ tag' q' nextPkt', tag'.length ≤ 1 ∧ fStep pkt = pairWord tag' (pairWord q' nextPkt') ∧
        (fStep pkt).length ≤ Lbd ∧ OTMWhileStep bOut Qbd Inv A n' tag' q' nextPkt' := by
    rintro n' _ rfl
    refine ⟨by simp [Lbd], if bOut then [true] else [], [], [], by cases bOut <;> simp, ?_, ?_, ?_⟩
    · cases bOut <;> simp [fStep]
    · cases bOut <;> simp [fStep, Lbd]
    · have hDone : OTMWhileDone bOut (if bOut then [true] else []) := by
        cases bOut
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      cases n' with | zero => exact hDone | succ _ => exact Or.inl hDone
  have h1D : 1 ≤ D0 := le_max_right dq 1
  have hK0 : 1 ≤ K0 := by dsimp [K0]; omega
  have hP1 : 1 ≤ (inp.length + 2) ^ D0 := Nat.one_le_pow _ _ (by omega)
  have hxD : inp.length + 2 ≤ (inp.length + 2) ^ D0 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ inp.length + 2) h1D
  have hQbd : Qbd ≤ K0 * (inp.length + 2) ^ D0 := by
    have hpow : (inp.length + 1) ^ dq ≤ (inp.length + 2) ^ D0 :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (le_max_left dq 1))
    have h1 : Qbd ≤ cq * (inp.length + 2) ^ D0 := Nat.mul_le_mul_left cq hpow
    exact le_trans h1 (Nat.mul_le_mul_right _ (by dsimp [K0]; omega))
  have hLbd : Lbd ≤ K0 * (inp.length + 2) ^ D0 := by
    have hpow : (inp.length + 1) ^ dq ≤ (inp.length + 2) ^ D0 :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (le_max_left dq 1))
    have h1 : Lbd ≤ (4 * cq + 10) * (inp.length + 2) ^ D0 := by dsimp [Lbd, Qbd, Heller86.polyBound]; nlinarith
    exact le_trans h1 (Nat.mul_le_mul_right _ (by dsimp [K0]; omega))
  have hBound := otmCore_le_polyFuel (c1 := c1) (d1 := d1) (c2 := c2) (d2 := d2)
    (K := K0) (D := D0) (n := inp.length) (xLen := inp.length) (N := 0) (Qbd := Qbd) (Lbd := Lbd)
    hK0 (le_trans (by omega : inp.length ≤ inp.length + 2) (le_trans hxD (Nat.le_mul_of_pos_left _ hK0)))
    (Nat.zero_le _) hQbd hLbd
  cases hC : condFn inp
  · obtain ⟨fuel, hf, he⟩ := hCW A inp bOut 0 Qbd Lbd Inv [] [] []
      (by simp) (by simp [fInit, hcond_eq, hC]) (by simp [fInit, hcond_eq, hC, Lbd])
      (Or.inl (Or.inl ⟨by simp [bOut, hC], rfl⟩)) hStepInv
    simpa [bOut, hC] using otm_evaluate_mono p A inp (le_trans hf hBound) he
  · have hqL : (qFn inp).length ≤ Qbd := hcq inp
    obtain ⟨fuel, hf, he⟩ := hCW A inp bOut 0 Qbd Lbd Inv [false] (qFn inp) []
      (by simp) (by simp [fInit, hcond_eq, hC])
      (by simp [fInit, hcond_eq, hC, pairWord_length, Lbd]; omega)
      (Or.inr ⟨rfl, hqL, by simp [bOut, hC, Inv]⟩) hStepInv
    simpa [bOut, hC] using otm_evaluate_mono p A inp (le_trans hf hBound) he

private theorem all_not_xor_unary_iff (x : Word) :
    (Heller86.xorWord x (List.replicate x.length true)).all (!·) = true ↔
      x = Heller86.unaryWord x.length := by
  induction x with
  | nil => simp [Heller86.xorWord, Heller86.unaryWord]
  | cons b bs ih =>
      cases b
      · simp [Heller86.xorWord, Heller86.unaryWord, List.replicate_succ]
      · change (Heller86.xorWord bs (List.replicate bs.length true)).all (!·) = true ↔
            true :: bs = true :: Heller86.unaryWord bs.length
        simp only [List.cons.injEq, true_and]
        exact ih

private theorem otmAcceptProb_eq_acceptProb (p : OracleTapeMachine.Program) (A : Heller86.Oracle)
    (x : Word) (m ct kt : Nat)
    (htot : ∀ r : Word, r.length = m →
      ∃ b : Bool, OracleTapeMachine.evaluate p A (pairWord x r) (otmPolyFuel ct kt x.length) = some b) :
    otmAcceptProb p A x m (otmPolyFuel ct kt x.length) =
      Heller86.acceptProb (otmToOracleMachine p ct kt) A x m := by
  have hEq : otmAcceptCount p A x m (otmPolyFuel ct kt x.length) =
      Heller86.acceptCount (otmToOracleMachine p ct kt) A x m := by
    unfold otmAcceptCount Heller86.acceptCount; congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨b, hb⟩ := htot _ (Heller86.wordOfFin_length _ c)
    rw [otmToOracleMachine_spec p A ct kt x _ b hb, hb]; cases b <;> simp
  unfold otmAcceptProb Heller86.acceptProb; rw [hEq]

private theorem otmAcceptProb_pad_coins (p : OracleTapeMachine.Program) (A : Heller86.Oracle)
    (x : Word) (m d ct kt : Nat)
    (htot : ∀ r : Word, (r.length = m ∨ r.length = m + d) →
      ∃ b : Bool, OracleTapeMachine.evaluate p A (pairWord x r) (otmPolyFuel ct kt x.length) = some b)
    (hIgnores : ∀ w : Word, w.length = m + d →
      OracleTapeMachine.evaluate p A (pairWord x w) (otmPolyFuel ct kt x.length) =
      OracleTapeMachine.evaluate p A (pairWord x (w.take m)) (otmPolyFuel ct kt x.length)) :
    otmAcceptProb p A x (m + d) (otmPolyFuel ct kt x.length) =
      otmAcceptProb p A x m (otmPolyFuel ct kt x.length) := by
  rw [otmAcceptProb_eq_acceptProb p A x (m + d) ct kt fun r hr => htot r (Or.inr hr),
    otmAcceptProb_eq_acceptProb p A x m ct kt fun r hr => htot r (Or.inl hr)]
  refine Heller86.acceptProb_pad_coins (otmToOracleMachine p ct kt)
    (otmToOracleMachine p ct kt) A x m d fun w hw => ?_
  have hwTake : (w.take m).length = m := by rw [List.length_take, hw]; omega
  obtain ⟨b, hb⟩ := htot (w.take m) (Or.inl hwTake)
  have hb' : OracleTapeMachine.evaluate p A (pairWord x w) (otmPolyFuel ct kt x.length) = some b := by
    rw [hIgnores w hw, hb]
  rw [otmToOracleMachine_spec p A ct kt x w b hb',
    otmToOracleMachine_spec p A ct kt x (w.take m) b hb]

/-- `MajLang clockedHellerOracle ∈ ClockedHellerInBPPA clockedHellerOracle`. -/
theorem clockedHellerOracle_majLang_in_bpp :
    ClockedHellerInBPPA clockedHellerOracle (Heller86.MajLang clockedHellerOracle) := by
  let condW : Word → Word := fun inp =>
    [(Heller86.xorWord (fstWord inp) (List.replicate (fstWord inp).length true)).all (!·)]
  let mLenFn : Word → Word := fun inp =>
    List.replicate (5 * (fstWord inp).length) true ++ List.replicate 8 true
  let qFn : Word → Word := fun inp => false :: (sndWord inp).take (mLenFn inp).length
  have hcondW : CorePolyTimeFn condW :=
    core_isZeroBin_of (core_xorWord_of core_fst (core_unaryLen core_fst))
  have hmLenW : CorePolyTimeFn mLenFn :=
    core_append (core_mulLenRep (core_const (List.replicate 5 true)) core_fst)
      (core_const (List.replicate 8 true))
  have hqFn : CorePolyTimeFn qFn :=
    core_consBit_of (core_takeW_of core_snd hmLenW) false
  have hcond_eq : ∀ inp, condW inp =
      [decide (fstWord inp = Heller86.unaryWord (fstWord inp).length)] := fun inp => by
    dsimp only [condW]
    congr 1; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]; exact all_not_xor_unary_iff (fstWord inp)
  have hqbd : ∀ inp : Word, (qFn inp).length ≤ Heller86.polyBound 10 1 inp.length := fun inp => by
    have hf := fstWord_length_le inp
    dsimp only [qFn, mLenFn, Heller86.polyBound]
    simp only [List.length_cons, List.length_take, List.length_append, List.length_replicate, pow_one]
    omega
  obtain ⟨p, K, D, _, _, hEval⟩ := otmCondSingleQuery_eval condW qFn hcondW hcond_eq hqFn 10 1 hqbd
  let ct := K * 13 ^ D; let kt := D
  have hEvalXR : ∀ (x r : Word),
      (r.length = Heller86.blockCoins x.length ∨ r.length = Heller86.polyBound 10 1 x.length) →
      OracleTapeMachine.evaluate p clockedHellerOracle (pairWord x r) (otmPolyFuel ct kt x.length) =
        some (if x = Heller86.unaryWord x.length then
          clockedHellerOracle (false :: r.take (Heller86.blockCoins x.length)) else false) := by
    intro x r hr
    have hrLe : r.length ≤ Heller86.polyBound 10 1 x.length := by
      rcases hr with h | h
      · rw [h]; simp [Heller86.blockCoins, Heller86.polyBound]; omega
      · rw [h]
    have hlen : (pairWord x r).length + 2 ≤ 13 * (x.length + 2) ^ 1 := by
      rw [pairWord_length]; simp only [Heller86.polyBound, pow_one] at hrLe ⊢; omega
    have hfl : otmPolyFuel K D (pairWord x r).length ≤ otmPolyFuel ct kt x.length := by
      dsimp only [otmPolyFuel, ct, kt]
      calc K * ((pairWord x r).length + 2) ^ D
          ≤ K * (13 * (x.length + 2) ^ 1) ^ D := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hlen D)
        _ = (K * 13 ^ D) * (x.length + 2) ^ D := by rw [Nat.mul_pow, pow_one]; ring
    have he := otm_evaluate_mono p clockedHellerOracle _ hfl (hEval clockedHellerOracle (pairWord x r))
    have hml : (mLenFn (pairWord x r)).length = Heller86.blockCoins x.length := by
      dsimp only [mLenFn, Heller86.blockCoins]
      rw [fstWord_pairWord, List.length_append, List.length_replicate, List.length_replicate]
    simpa [qFn, fstWord_pairWord, sndWord_pairWord, hml] using he
  have hPad : ∀ x : Word, otmAcceptProb p clockedHellerOracle x (Heller86.polyBound 10 1 x.length)
        (otmPolyFuel ct kt x.length) =
      otmAcceptProb p clockedHellerOracle x (Heller86.blockCoins x.length)
        (otmPolyFuel ct kt x.length) := fun x => by
    have hLe : Heller86.blockCoins x.length ≤ Heller86.polyBound 10 1 x.length := by
      unfold Heller86.blockCoins Heller86.polyBound; simp only [pow_one]; omega
    rw [show Heller86.polyBound 10 1 x.length =
      Heller86.blockCoins x.length + (Heller86.polyBound 10 1 x.length - Heller86.blockCoins x.length) by
      omega]
    refine otmAcceptProb_pad_coins p clockedHellerOracle x (Heller86.blockCoins x.length)
      (Heller86.polyBound 10 1 x.length - Heller86.blockCoins x.length) ct kt
      (fun r hr => ⟨_, hEvalXR x r (by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega))⟩)
      fun w hw => ?_
    have hwT : (w.take (Heller86.blockCoins x.length)).length = Heller86.blockCoins x.length := by
      rw [List.length_take, hw]; omega
    rw [hEvalXR x w (Or.inr (by omega)), hEvalXR x _ (Or.inl hwT), List.take_take, min_self]
  refine ⟨p, 10, 1, ct, kt, fun x r hr => ⟨_, hEvalXR x r (Or.inr hr)⟩, fun x hLx => ?_, fun x hNot => ?_⟩
  · rw [hPad x, otmAcceptProb_eq_acceptProb p clockedHellerOracle x _ ct kt
        fun r hr => ⟨_, hEvalXR x r (Or.inl hr)⟩,
      Heller86.two_thirds_le_acceptProb_iff, Heller86.acceptCount_eq_card_allWordsOfLen]
    have hFilt : ((Heller86.allWordsOfLen (Heller86.blockCoins x.length)).filter fun w =>
          Heller86.runMachine (otmToOracleMachine p ct kt) clockedHellerOracle x w = true) =
        ((Heller86.allWordsOfLen (Heller86.blockCoins x.length)).filter fun r =>
          clockedHellerOracle (false :: r) = true) := by
      ext r; simp only [Finset.mem_filter, Heller86.mem_allWordsOfLen]
      refine and_congr_right fun hr => ?_
      rw [otmToOracleMachine_spec p clockedHellerOracle ct kt x r _ (hEvalXR x r (Or.inl hr))]
      simp only [eq_true hLx.1, ↓reduceIte, ← hr, List.take_length]
    rw [hFilt]; have h34 := hLx.2; omega
  · rw [hPad x, otmAcceptProb_eq_acceptProb p clockedHellerOracle x _ ct kt
        fun r hr => ⟨_, hEvalXR x r (Or.inl hr)⟩,
      Heller86.acceptProb_le_one_third_iff, Heller86.acceptCount_eq_card_allWordsOfLen]
    by_cases hx : x = Heller86.unaryWord x.length
    · have hFilt : ((Heller86.allWordsOfLen (Heller86.blockCoins x.length)).filter fun w =>
            Heller86.runMachine (otmToOracleMachine p ct kt) clockedHellerOracle x w = true) =
          ((Heller86.allWordsOfLen (Heller86.blockCoins x.length)).filter fun r =>
            clockedHellerOracle (false :: r) = true) := by
        ext r; simp only [Finset.mem_filter, Heller86.mem_allWordsOfLen]
        refine and_congr_right fun hr => ?_
        rw [otmToOracleMachine_spec p clockedHellerOracle ct kt x r _ (hEvalXR x r (Or.inl hr))]
        simp only [eq_true hx, ↓reduceIte, ← hr, List.take_length]
      rw [hFilt]
      rcases clockedHellerOracle_diagBlock_promise x.length with hHi | hLo
      · exact False.elim (hNot ⟨hx, hHi⟩)
      · omega
    · have hFilt : ((Heller86.allWordsOfLen (Heller86.blockCoins x.length)).filter fun w =>
            Heller86.runMachine (otmToOracleMachine p ct kt) clockedHellerOracle x w = true) = ∅ := by
        ext r; simp only [Finset.mem_filter, Heller86.mem_allWordsOfLen, Finset.notMem_empty,
          iff_false, not_and]
        intro hr
        rw [otmToOracleMachine_spec p clockedHellerOracle ct kt x r _ (hEvalXR x r (Or.inl hr))]
        simp [hx]
      rw [hFilt, Finset.card_empty]; simp

/-- **Step-Charged Exponential Collapse (`NEXP^{clockedHellerOracle} ⊆ BPP^{clockedHellerOracle}`):**
Every language decided in `ClockedHellerInNEXPA clockedHellerOracle` lies in
`ClockedHellerInBPPA clockedHellerOracle` via a single-query prefix-free `codeBlock` reader. -/
theorem clockedHellerOracle_nexp_subset_bpp {L : Word → Prop}
    (h : ClockedHellerInNEXPA clockedHellerOracle L) :
    ClockedHellerInBPPA clockedHellerOracle L := by
  obtain ⟨p, wc, wd, sc, sd, _, hL⟩ := h
  let pIdx := Encodable.encode p
  let uFn : Word → Heller86.NExpQuery := fun x =>
    (pIdx, x, Heller86.polyBound wc wd x.length, sc * (x.length + 2) ^ sd)
  let pFn := core_const (Heller86.unaryWord pIdx ++ [false])
  let wU := core_hellerPolyBudget_of wc wd core_fst
  let tU := core_polyBudget_mul sc sd core_fst
  let xU := core_unaryLen core_fst
  let tagFn : Word → Word := fun inp => Heller86.codeTag (uFn (fstWord inp))
  have htag : CorePolyTimeFn tagFn := by
    let fz := core_const [false]
    let b1 := core_append pFn wU
    let b2 := core_append b1 fz
    let b3 := core_append b2 tU
    let b4 := core_append b3 fz
    let b5 := core_append b4 xU
    let b6 := core_append b5 fz
    let b7 := core_append b6 core_fst
    exact (core_consBit_of b7 true).of_eq fun inp => by
      simp only [tagFn, Heller86.codeTag, uFn, List.append_assoc]
      rfl
  let wLenFn : Word → Word := fun inp =>
    List.replicate (pIdx + (fstWord inp).length + Heller86.polyBound wc wd (fstWord inp).length +
      sc * ((fstWord inp).length + 2) ^ sd) true
  have hwLen : CorePolyTimeFn wLenFn :=
    (core_append (core_const (Heller86.unaryWord pIdx))
      (core_append xU (core_append wU tU))).of_eq fun inp => by
      simp only [wLenFn, Heller86.unaryWord, List.replicate_add, List.append_assoc]
  let mLenFn : Word → Word := fun inp =>
    List.replicate (5 * (wLenFn inp).length) true ++ List.replicate 8 true
  have hmLen : CorePolyTimeFn mLenFn :=
    core_append (core_mulLenRep (core_const (List.replicate 5 true)) hwLen)
      (core_const (List.replicate 8 true))
  let qFn : Word → Word := fun inp => tagFn inp ++ (sndWord inp).take (mLenFn inp).length
  have hqFn : CorePolyTimeFn qFn := core_append htag (core_takeW_of core_snd hmLen)
  let deg := max (max wd sd) 1
  let wC := pIdx + 1 + wc + sc * 2 ^ sd
  let rC := 5 * wC + 8
  let cq := 6 * wC + 14
  have hW_bd : ∀ n : Nat, pIdx + n + Heller86.polyBound wc wd n + sc * (n + 2) ^ sd ≤
      Heller86.polyBound wC deg n := fun n => by
    have hp1 : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hpn : n ≤ (n + 1) ^ deg := by
      have h1 : n + 1 ≤ (n + 1) ^ deg := by
        simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ 1)
      omega
    have hwd : (n + 1) ^ wd ≤ (n + 1) ^ deg :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ 1))
    have hsd : (n + 2) ^ sd ≤ 2 ^ sd * (n + 1) ^ deg := by
      have h2n : n + 2 ≤ 2 * (n + 1) := by omega
      have h1 : (n + 2) ^ sd ≤ 2 ^ sd * (n + 1) ^ sd := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h2n sd
      have h2 : (n + 1) ^ sd ≤ (n + 1) ^ deg :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ 1))
      exact le_trans h1 (Nat.mul_le_mul_left _ h2)
    have hp : pIdx ≤ pIdx * (n + 1) ^ deg := by simpa using Nat.mul_le_mul_left pIdx hp1
    have hwc : Heller86.polyBound wc wd n ≤ wc * (n + 1) ^ deg := Nat.mul_le_mul_left wc hwd
    have hsc : sc * (n + 2) ^ sd ≤ sc * 2 ^ sd * (n + 1) ^ deg := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left sc hsd
    have hexp : Heller86.polyBound wC deg n = pIdx * (n + 1) ^ deg + (n + 1) ^ deg +
        wc * (n + 1) ^ deg + sc * 2 ^ sd * (n + 1) ^ deg := by
      dsimp only [Heller86.polyBound, wC]; ring
    omega
  have hm_bd : ∀ n : Nat, Heller86.blockCoins (Heller86.polyBound wC deg n) ≤
      Heller86.polyBound rC deg n := fun n => by
    have hp1 : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    unfold Heller86.blockCoins Heller86.polyBound at *
    have hexp : rC * (n + 1) ^ deg = 5 * (wC * (n + 1) ^ deg) + 8 * (n + 1) ^ deg := by
      dsimp only [rC]; ring
    omega
  have hqbd : ∀ inp : Word, (qFn inp).length ≤ Heller86.polyBound cq deg inp.length := fun inp => by
    have hf := fstWord_length_le inp
    have hW : Heller86.queryWeight (uFn (fstWord inp)) ≤ Heller86.polyBound wC deg inp.length :=
      le_trans (hW_bd (fstWord inp).length) (Heller86.polyBound_mono hf)
    have hp1 : 1 ≤ (inp.length + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hpi : (fstWord inp).length ≤ (inp.length + 1) ^ deg := by
      have h1 : inp.length + 1 ≤ (inp.length + 1) ^ deg := by
        simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ 1)
      omega
    have htg : (tagFn inp).length ≤
        Heller86.polyBound wC deg inp.length + (fstWord inp).length + 5 := by
      dsimp only [tagFn]; rw [Heller86.codeTag_length]
      dsimp only [Heller86.queryWeight, uFn] at hW ⊢; omega
    have hml : (mLenFn inp).length ≤ 5 * Heller86.polyBound wC deg inp.length + 8 := by
      dsimp only [mLenFn, wLenFn]
      rw [List.length_append, List.length_replicate, List.length_replicate, List.length_replicate]
      dsimp only [Heller86.queryWeight, uFn] at hW; omega
    have htk : ((sndWord inp).take (mLenFn inp).length).length ≤
        5 * Heller86.polyBound wC deg inp.length + 8 :=
      le_trans (List.length_take_le _ _) hml
    rw [show (qFn inp).length = (tagFn inp).length + ((sndWord inp).take (mLenFn inp).length).length from
      List.length_append]
    have hexp : Heller86.polyBound cq deg inp.length =
        6 * Heller86.polyBound wC deg inp.length + (inp.length + 1) ^ deg +
          13 * (inp.length + 1) ^ deg := by
      dsimp only [Heller86.polyBound, cq]; ring
    nlinarith only [htg, htk, hp1, hpi, hexp]
  obtain ⟨qProg, K, D, _, _, hEval⟩ := otmCondSingleQuery_eval (condFn := fun _ => true) (fun _ => [true])
    qFn (core_const [true]) (fun _ => rfl) hqFn cq deg hqbd
  let ct := K * (rC + 3) ^ D; let kt := D * deg
  have hEvalXR : ∀ (x r : Word),
      (r.length = Heller86.blockCoins (Heller86.queryWeight (uFn x)) ∨
        r.length = Heller86.polyBound rC deg x.length) →
      OracleTapeMachine.evaluate qProg clockedHellerOracle (pairWord x r) (otmPolyFuel ct kt x.length) =
        some (clockedHellerOracle (Heller86.codeTag (uFn x) ++
          r.take (Heller86.blockCoins (Heller86.queryWeight (uFn x))))) := by
    intro x r hr
    have hrB : r.length ≤ Heller86.polyBound rC deg x.length := by
      rcases hr with h | h
      · rw [h]
        have hW := hW_bd x.length
        have hQW : Heller86.queryWeight (uFn x) ≤ Heller86.polyBound wC deg x.length := hW
        have hBC : Heller86.blockCoins (Heller86.queryWeight (uFn x)) ≤
            Heller86.blockCoins (Heller86.polyBound wC deg x.length) := by
          unfold Heller86.blockCoins; omega
        exact le_trans hBC (hm_bd x.length)
      · rw [h]
    have hp1 : 1 ≤ (x.length + 2) ^ deg := Nat.one_le_pow _ _ (by omega)
    have hlen : (pairWord x r).length + 2 ≤ (rC + 3) * (x.length + 2) ^ deg := by
      rw [pairWord_length]
      have h1 : x.length + 2 ≤ (x.length + 2) ^ deg := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ x.length + 2) (le_max_right _ 1)
      have hr2 : r.length ≤ rC * (x.length + 2) ^ deg := by
        refine le_trans hrB ?_
        unfold Heller86.polyBound
        exact Nat.mul_le_mul_left rC (Nat.pow_le_pow_left (by omega) _)
      nlinarith only [h1, hr2, hp1]
    have hfl : otmPolyFuel K D (pairWord x r).length ≤ otmPolyFuel ct kt x.length := by
      dsimp only [otmPolyFuel, ct, kt]
      calc K * ((pairWord x r).length + 2) ^ D
          ≤ K * ((rC + 3) * (x.length + 2) ^ deg) ^ D := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hlen D)
        _ = (K * (rC + 3) ^ D) * (x.length + 2) ^ (D * deg) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring
    have he := otm_evaluate_mono qProg clockedHellerOracle _ hfl (hEval clockedHellerOracle (pairWord x r))
    have hml : (mLenFn (pairWord x r)).length =
        Heller86.blockCoins (Heller86.queryWeight (uFn x)) := by
      dsimp only [mLenFn, wLenFn, Heller86.blockCoins, Heller86.queryWeight, uFn]
      rw [fstWord_pairWord, List.length_append, List.length_replicate, List.length_replicate,
        List.length_replicate]
    simpa [qFn, tagFn, fstWord_pairWord, sndWord_pairWord, hml] using he
  have hPad : ∀ x : Word, otmAcceptProb qProg clockedHellerOracle x (Heller86.polyBound rC deg x.length)
        (otmPolyFuel ct kt x.length) =
      otmAcceptProb qProg clockedHellerOracle x
        (Heller86.blockCoins (Heller86.queryWeight (uFn x))) (otmPolyFuel ct kt x.length) := fun x => by
    have hBC : Heller86.blockCoins (Heller86.queryWeight (uFn x)) ≤
        Heller86.polyBound rC deg x.length := by
      have h1 : Heller86.blockCoins (Heller86.queryWeight (uFn x)) ≤
          Heller86.blockCoins (Heller86.polyBound wC deg x.length) := by
        unfold Heller86.blockCoins; have := hW_bd x.length
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 5 this) 8
      exact le_trans h1 (hm_bd x.length)
    rw [show Heller86.polyBound rC deg x.length = Heller86.blockCoins (Heller86.queryWeight (uFn x)) +
      (Heller86.polyBound rC deg x.length - Heller86.blockCoins (Heller86.queryWeight (uFn x))) by omega]
    refine otmAcceptProb_pad_coins qProg clockedHellerOracle x
      (Heller86.blockCoins (Heller86.queryWeight (uFn x)))
      (Heller86.polyBound rC deg x.length - Heller86.blockCoins (Heller86.queryWeight (uFn x))) ct kt
      (fun r hr => ⟨_, hEvalXR x r (by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega))⟩)
      fun w hw => ?_
    have hwT : (w.take (Heller86.blockCoins (Heller86.queryWeight (uFn x)))).length =
        Heller86.blockCoins (Heller86.queryWeight (uFn x)) := by
      rw [List.length_take, hw]; omega
    rw [hEvalXR x w (Or.inr (by omega)), hEvalXR x _ (Or.inl hwT), List.take_take, min_self]
  refine ⟨qProg, rC, deg, ct, kt, fun x r hr => ⟨_, hEvalXR x r (Or.inr hr)⟩,
    fun x hLx => ?_, fun x hNot => ?_⟩
  · rw [hPad x, otmAcceptProb_eq_acceptProb qProg clockedHellerOracle x _ ct kt
        fun r hr => ⟨_, hEvalXR x r (Or.inl hr)⟩,
      Heller86.two_thirds_le_acceptProb_iff, Heller86.acceptCount_eq_card_allWordsOfLen]
    have hFilt : ((Heller86.allWordsOfLen (Heller86.blockCoins (Heller86.queryWeight (uFn x)))).filter
          fun w => Heller86.runMachine (otmToOracleMachine qProg ct kt) clockedHellerOracle x w = true) =
        ((Heller86.allWordsOfLen (Heller86.blockCoins (Heller86.queryWeight (uFn x)))).filter
          fun r => clockedHellerOracle (Heller86.codeTag (uFn x) ++ r) = true) := by
      ext r; simp only [Finset.mem_filter, Heller86.mem_allWordsOfLen]
      refine and_congr_right fun hr => ?_
      rw [otmToOracleMachine_spec qProg clockedHellerOracle ct kt x r _ (hEvalXR x r (Or.inl hr))]
      rw [← hr, List.take_length]
    rw [hFilt]
    have hAcc : OTMNExpAccepts clockedHellerOracle (uFn x) := by
      obtain ⟨w, hwLen, hwRun⟩ := (hL x).mp hLx
      refine ⟨w, hwLen, ?_⟩
      simpa [uFn, pIdx, OracleTapeMachine.decodeProgram_encode, otmExpFuel] using hwRun
    have h34 := (clockedHellerOracle_codeBlock_density (uFn x)).1 hAcc
    omega
  · rw [hPad x, otmAcceptProb_eq_acceptProb qProg clockedHellerOracle x _ ct kt
        fun r hr => ⟨_, hEvalXR x r (Or.inl hr)⟩,
      Heller86.acceptProb_le_one_third_iff, Heller86.acceptCount_eq_card_allWordsOfLen]
    have hFilt : ((Heller86.allWordsOfLen (Heller86.blockCoins (Heller86.queryWeight (uFn x)))).filter
          fun w => Heller86.runMachine (otmToOracleMachine qProg ct kt) clockedHellerOracle x w = true) =
        ((Heller86.allWordsOfLen (Heller86.blockCoins (Heller86.queryWeight (uFn x)))).filter
          fun r => clockedHellerOracle (Heller86.codeTag (uFn x) ++ r) = true) := by
      ext r; simp only [Finset.mem_filter, Heller86.mem_allWordsOfLen]
      refine and_congr_right fun hr => ?_
      rw [otmToOracleMachine_spec qProg clockedHellerOracle ct kt x r _ (hEvalXR x r (Or.inl hr))]
      rw [← hr, List.take_length]
    rw [hFilt]
    have hNo : ¬ OTMNExpAccepts clockedHellerOracle (uFn x) := by
      intro ⟨w, hwLen, hwRun⟩; apply hNot; rw [hL x]
      refine ⟨w, hwLen, ?_⟩
      simpa [uFn, pIdx, OracleTapeMachine.decodeProgram_encode, otmExpFuel] using hwRun
    have h14 := (clockedHellerOracle_codeBlock_density (uFn x)).2 hNo
    omega

/-- **Flagship Heller (1986) Step-Charged Exponential Collapse & Simultaneous Separation
(`https://doi.org/10.1016/s0019-9958(86)80012-2`):**
Relative to `clockedHellerOracle`:
1. `BPP^A = Σ_2^{P,A} = Π_2^{P,A} = EXP^A = NEXP^A` for step-charged `OracleTapeMachine` classes;
2. `MajLang A ∈ BPP^A \ (NP^A ∪ co-NP^A)`, separating `P^A`, `NP^A`, and `co-NP^A` from `BPP^A`. -/
theorem clocked_heller86_oracle_bpp_eq_nexp :
    ClockedHellerInBPPA clockedHellerOracle = ClockedHellerInSigma2PA clockedHellerOracle ∧
    ClockedHellerInSigma2PA clockedHellerOracle = ClockedHellerInPi2PA clockedHellerOracle ∧
    ClockedHellerInPi2PA clockedHellerOracle = ClockedHellerInEXPA clockedHellerOracle ∧
    ClockedHellerInEXPA clockedHellerOracle = ClockedHellerInNEXPA clockedHellerOracle ∧
    (ClockedHellerInBPPA clockedHellerOracle (Heller86.MajLang clockedHellerOracle) ∧
      ¬ ClockedHellerInNPA clockedHellerOracle (Heller86.MajLang clockedHellerOracle) ∧
      ¬ ClockedHellerInCoNPA clockedHellerOracle (Heller86.MajLang clockedHellerOracle)) ∧
    ClockedHellerInPA clockedHellerOracle ≠ ClockedHellerInBPPA clockedHellerOracle ∧
    ClockedHellerInNPA clockedHellerOracle ≠ ClockedHellerInBPPA clockedHellerOracle ∧
    ClockedHellerInCoNPA clockedHellerOracle ≠ ClockedHellerInBPPA clockedHellerOracle := by
  have h1 : ClockedHellerInBPPA clockedHellerOracle =
      ClockedHellerInSigma2PA clockedHellerOracle := by
    funext L; apply propext
    exact ⟨clockedHellerInBPPA_subset_inSigma2PA, fun h =>
      clockedHellerOracle_nexp_subset_bpp
        (clockedHellerInEXPA_subset_inNEXPA clockedHellerOracle L
          (clockedHellerInSigma2PA_subset_inEXPA clockedHellerOracle L h))⟩
  have h2 : ClockedHellerInSigma2PA clockedHellerOracle =
      ClockedHellerInPi2PA clockedHellerOracle := by
    funext L; apply propext
    exact ⟨fun h => clockedHellerInBPPA_subset_inPi2PA (h1.symm ▸ h), fun h =>
      clockedHellerInBPPA_subset_inSigma2PA
        (clockedHellerOracle_nexp_subset_bpp
          (clockedHellerInEXPA_subset_inNEXPA clockedHellerOracle L
            (clockedHellerInPi2PA_subset_inEXPA h)))⟩
  have h3 : ClockedHellerInPi2PA clockedHellerOracle =
      ClockedHellerInEXPA clockedHellerOracle := by
    funext L; apply propext
    exact ⟨clockedHellerInPi2PA_subset_inEXPA, fun h =>
      clockedHellerInBPPA_subset_inPi2PA
        (clockedHellerOracle_nexp_subset_bpp
          (clockedHellerInEXPA_subset_inNEXPA clockedHellerOracle L h))⟩
  have h4 : ClockedHellerInEXPA clockedHellerOracle =
      ClockedHellerInNEXPA clockedHellerOracle := by
    funext L; apply propext
    exact ⟨clockedHellerInEXPA_subset_inNEXPA clockedHellerOracle L,
      fun h => clockedHellerInBPPA_subset_inEXPA (clockedHellerOracle_nexp_subset_bpp h)⟩
  have hPne : ClockedHellerInPA clockedHellerOracle ≠
      ClockedHellerInBPPA clockedHellerOracle := by
    intro hEq
    have hP : ClockedHellerInPA clockedHellerOracle (Heller86.MajLang clockedHellerOracle) :=
      hEq ▸ clockedHellerOracle_majLang_in_bpp
    exact clockedHellerOracle_majLang_not_in_np (clockedHellerInPA_subset_inNPA _ _ hP)
  have hNPne : ClockedHellerInNPA clockedHellerOracle ≠
      ClockedHellerInBPPA clockedHellerOracle := fun hEq =>
    clockedHellerOracle_majLang_not_in_np (hEq ▸ clockedHellerOracle_majLang_in_bpp)
  have hCoNPne : ClockedHellerInCoNPA clockedHellerOracle ≠
      ClockedHellerInBPPA clockedHellerOracle := fun hEq =>
    clockedHellerOracle_majLang_not_in_conp (hEq ▸ clockedHellerOracle_majLang_in_bpp)
  exact ⟨h1, h2, h3, h4,
    ⟨clockedHellerOracle_majLang_in_bpp, clockedHellerOracle_majLang_not_in_np,
      clockedHellerOracle_majLang_not_in_conp⟩,
    hPne, hNPne, hCoNPne⟩

end ClockedHeller86

end PNP.ClockedHeller86OracleCollapseCore
