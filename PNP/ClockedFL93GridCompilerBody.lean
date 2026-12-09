/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedFL93GridVerifierCore

/-!
# Clocked Fortnow-Lund (1993) Grid Compiler Body and `UniformGridSpec` Compiler

This module completes the `WProg` operational and resource proofs for `gridLineRoundProg`,
`gridBaseCheckProg`, the full `gridVerifierBody` driver, and `compileGridToClockedIP`, compiling any
`UniformGridSpec` into a `ClockedPublicCoinIPVerifier` satisfying `RunsWithin` and
`InClockedPublicCoinIP_Perfect`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedFL93GridCompilerBody

open scoped BigOperators
open PNP.HeytingRefutationLattice (Word)
open PNP.FL93PublicCoinInteractiveCore
  (PublicCoinVerifier optProverProb bellmanVal AltMode AltGridMachine)
open PNP.FL93IPToAlternatingSimCore
  (lagrange1 layerLDE wiringAnd wiringOr gateComb fl93MsgDeg fl93LayerPred
    fl93ArithVerifier fl93ArithVerifier_completeness fl93ArithVerifier_soundness_le_third
    decodePoly coinToZMod gridEmbed)
open PNP.ClockedFL93InteractiveAndATISPRepair
  (WProg WRes maxRegVal regs_le_maxRegVal maxRegVal_le_iff WProg.mapReg)
open PNP.ClockedFL93LogSpaceArithCore
  (uL sL WRuns WRuns.mono WRuns.seq_true WRuns.seq_true_k WRuns.seq_step WRuns.seq_sub WRuns.seq_cut
    WRuns.seq_false WRuns.seq_bool
    NoHighScratch UserUpd UserPreserved
    wConstU wConstU_wf wConstU_nhs wConstU_runs
    wCopyU wCopyU_wf wCopyU_nhs wCopyU_runs
    wAddU wAddU_wf wAddU_nhs wAddU_runs
    wSubU wSubU_wf wSubU_nhs wSubU_runs
    wIfZeroU wIfZeroU_wf wIfZeroU_nhs wIfZeroU_runs
    wIfEqU wIfEqU_wf wIfEqU_nhs wIfEqU_runs
    wMulU wMulU_wf wMulU_nhs wMulU_runs
    wAddModU wAddModU_wf wAddModU_nhs wAddModU_runs
    wMulModU wMulModU_wf wMulModU_nhs wMulModU_runs
    wSubModU wSubModU_wf wSubModU_nhs wSubModU_runs
    wClog2U wClog2U_wf wClog2U_nhs wClog2U_runs
    wForLoopU wForLoopU_wf wForLoopU_nhs
    encInputPrefix encInputPrefix_length encBitsBE
    wSkipRightU wSkipRightU_wf wSkipRightU_nhs wSkipRightU_runs
    wRewindLeftU wRewindLeftU_wf wRewindLeftU_nhs wRewindLeftU_runs)
open PNP.ClockedFL93PublicCoinIPTheorem
  (uL_injective userUpd_self userUpd_ne userUpd_val_ne
    ParamExpr ParamExpr.eval ParamExpr.regNeed ParamExpr.regNeed_ge_two
    ParamExpr.peakBound ParamExpr.stepBound
    chunkBits lt_two_pow_chunkBits digitAt
    encIPTranscript encIPTranscript_length
    initABIRegs initABIRegs_0 initABIRegs_1 initABIRegs_2 initABIRegs_3
    extractCopyFin extractCopyFin_one
    ClockedPublicCoinIPVerifier InClockedPublicCoinIP InClockedPublicCoinIP_Perfect
    bellmanVal_equiv WProg.mapReg_wf wForLoopU_runs_pres
    wEvalParamExprU wEvalParamExprU_wf wEvalParamExprU_runs)
open PNP.ClockedFL93GridVerifierCore
  (radixToFL93Msg fl93PrimeExpr fl93PrimeExpr_spec zmod_val_add_mod zmod_val_mul_mod zmod_val_sub_mod
    fin_sum_range nhs_skip wLagrange1U wLagrange1U_wf wLagrange1U_nhs wLagrange1U_runs
    wReadChunkAtU wReadChunkAtU_wf wReadChunkAtU_nhs wReadChunkAtU_runs
    wEvalPolyAtU wEvalPolyAtU_wf wEvalPolyAtU_nhs wEvalPolyAtU_runs
    wCheckDegPolyU wCheckDegPolyU_wf wCheckDegPolyU_nhs wCheckDegPolyU_runs
    decodePoly_natDegree_le fl93MsgDeg_m1 wiringAnd_m1 wiringOr_m1 layerLDE_m1_zero
    fl93LayerStep fl93RunLayersFrom fl93LayerPred_m1_eq_runLayers
    UniformGridSpec UniformGridSpec.Valid gReg gReg_val embedGridReg embedGridReg_injective
    embedGridReg_abi0 embedGridReg_abi1 embedGridReg_abi2 embedGridReg_abi3
    embedGridReg_abi4 embedGridReg_abi5 embedGridReg_abi6 embedGridReg_nhs embedGridReg_runs
    GridConsts GridConsts.of_agree GridConsts.of_embedStep
    transcript_msg_bits transcript_coin_bits
    gridSumCheckRoundProg gridSumCheckRoundProg_wf gridSumCheckRoundProg_nhs gridSumCheckRoundProg_runs
    gridLineRoundProg gridLineRoundProg_wf gridLineRoundProg_nhs
    gridBaseCheckProg gridBaseCheckProg_wf gridBaseCheckProg_nhs
    evalPoly_steps_le gridConsts_upd23 gridConsts_updReg gReg_val_ne gReg_ne
    embedGridReg_agree maxRegVal_comp_le)

/-! ## Section 1: `gridLineRoundProg_runs` Operational Semantics -/

section GridLineSemantics

private theorem _root_.PNP.ClockedFL93LogSpaceArithCore.WRuns.monoSB
    {R : ℕ} {p : WProg R} {w : List Bool} {ip : ℕ} {regs : Fin R → ℕ}
    {ok' : Bool} {ip' : ℕ} {P : (Fin R → ℕ) → Prop} {S₁ S₂ K₁ K₂ : ℕ}
    (h : WRuns p w ip regs ok' ip' P S₁ K₁) (hS : S₁ ≤ S₂) (hK : K₁ ≤ K₂) :
    WRuns p w ip regs ok' ip' P S₂ K₂ :=
  h.mono (fun _ h => h) hS hK

private theorem clog2_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  PNP.FL93InteractiveAlternationTheorem.clog_two_le_self n

private theorem wProg_eval_seq_assoc {R : ℕ} (w : List Bool) (p q r : WProg R)
    (ip : ℕ) (regs : Fin R → ℕ) :
    ((p ;; q) ;; r).eval w ip regs = (p ;; (q ;; r)).eval w ip regs := by
  dsimp only [WProg.eval]
  by_cases h1 : (p.eval w ip regs).ok = true
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (q.eval w (p.eval w ip regs).inPos (p.eval w ip regs).regs).ok = true
    · simp [h2, Nat.add_assoc, max_assoc]
    · simp [h2]
  · simp [h1]

private theorem wProg_eval_seq_congr_right {R : ℕ} (w : List Bool) (a : WProg R)
    {p₁ p₂ : WProg R} (h : ∀ ip regs, p₁.eval w ip regs = p₂.eval w ip regs) :
    ∀ ip regs, (a ;; p₁).eval w ip regs = (a ;; p₂).eval w ip regs := by
  intro ip regs; dsimp only [WProg.eval]; cases (a.eval w ip regs).ok <;> simp [h]

private theorem wProg_eval_seq_peel {R : ℕ} (w : List Bool) (a : WProg R) {rest b target : WProg R}
    (h : ∀ ip regs, (rest ;; b).eval w ip regs = target.eval w ip regs) (ip : ℕ) (regs : Fin R → ℕ) :
    ((a ;; rest) ;; b).eval w ip regs = (a ;; target).eval w ip regs :=
  (wProg_eval_seq_assoc w a rest b ip regs).trans (wProg_eval_seq_congr_right w a h ip regs)

private theorem wProg_eval_seq_assoc11 {R : ℕ} (w : List Bool)
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b : WProg R) (ip : ℕ) (regs : Fin R → ℕ) :
    ((a1 ;; a2 ;; a3 ;; a4 ;; a5 ;; a6 ;; a7 ;; a8 ;; a9 ;; a10 ;; a11) ;; b).eval w ip regs =
      (a1 ;; a2 ;; a3 ;; a4 ;; a5 ;; a6 ;; a7 ;; a8 ;; a9 ;; a10 ;; a11 ;; b).eval w ip regs := by
  revert ip regs
  exact wProg_eval_seq_peel w a1 (wProg_eval_seq_peel w a2 (wProg_eval_seq_peel w a3
    (wProg_eval_seq_peel w a4 (wProg_eval_seq_peel w a5 (wProg_eval_seq_peel w a6
      (wProg_eval_seq_peel w a7 (wProg_eval_seq_peel w a8 (wProg_eval_seq_peel w a9
        (fun ip regs => wProg_eval_seq_assoc w a10 a11 b ip regs)))))))))

private theorem wRuns_of_eval_eq {R : ℕ} {p₁ p₂ : WProg R} {w : List Bool} {ip : ℕ}
    {regs : Fin R → ℕ} {ok' : Bool} {ip' : ℕ} {P : (Fin R → ℕ) → Prop} {S K : ℕ}
    (heq : p₁.eval w ip regs = p₂.eval w ip regs)
    (h : WRuns p₂ w ip regs ok' ip' P S K) : WRuns p₁ w ip regs ok' ip' P S K := by
  rcases h with ⟨hok, hip, hP, hst, hpk⟩
  exact ⟨heq ▸ hok, fun h' => heq ▸ hip h', fun h' => heq ▸ hP h', heq ▸ hst, heq ▸ hpk⟩

private theorem gridLine_loop_runs (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U)
    {L : Word → Bool} {gridOf : (x : Word) → AltGridMachine 1 (spec.sizeExpr.eval x.length)}
    {subSteps subPeak : ℕ → ℕ} (hValid : spec.Valid L gridOf subSteps subPeak)
    {x : Word} {c C off T p t wlen ipEnd rpVal msgBase K LoopB : ℕ} [Fact (Nat.Prime p)]
    (hBp : spec.sizeExpr.eval x.length ≤ p)
    (tail : List Bool) (htailLen : (encInputPrefix x ++ tail).length = wlen)
    (regs : Fin (U + 12) → ℕ) (acc : Bool) (rZ vZ wZ claim : ZMod p)
    (hC : GridConsts (by omega : 39 ≤ U) x.length c C off (spec.sizeExpr.eval x.length) T p regs)
    (hW28 : regs (uL (gReg (by omega) 28)) = 0)
    (hW29 : regs (uL (gReg (by omega) 29)) = 0)
    (hIp : regs (uL (gReg (by omega) 11)) = ipEnd)
    (hMB : regs (uL (gReg (by omega) 24)) = msgBase)
    (hRP : regs (uL (gReg (by omega) 15)) = rpVal)
    (hAcc : regs (uL (gReg (by omega) 16)) = if acc then 1 else 0)
    (hR : regs (uL (gReg (by omega) 17)) = rZ.val)
    (hCl : regs (uL (gReg (by omega) 18)) = claim.val)
    (hL : regs (uL (gReg (by omega) 19)) = t)
    (hV : regs (uL (gReg (by omega) 20)) = vZ.val)
    (hW : regs (uL (gReg (by omega) 21)) = wZ.val)
    (hIpLe : ipEnd ≤ wlen + 1)
    (hK0 : maxRegVal regs ≤ K)
    (hpK : p * (p + 1) + 2 * p + 4 ≤ K)
    (hSPK : subPeak x.length + 2 * x.length + 2 ≤ K)
    (hLoopB : spec.sizeExpr.eval x.length *
        (subSteps x.length * (wlen + 2) + 700 * (p + 2) ^ 6 + 7 * K + 15) +
      7 * spec.sizeExpr.eval x.length + 7 ≤ LoopB) :
    let hU39 : 39 ≤ U := by omega
    let B := spec.sizeExpr.eval x.length
    let w := encInputPrefix x ++ tail
    let G := gridOf x
    WRuns
      (wForLoopU (gReg hU39 23) (gReg hU39 4) 1
        (spec.stepProg.mapReg (embedGridReg spec hU) ;;
         wLagrange1U (gReg hU39 33) (gReg hU39 4) (gReg hU39 23) (gReg hU39 17) (gReg hU39 6)
           (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37) (gReg hU39 38) ;;
         wLagrange1U (gReg hU39 32) (gReg hU39 4) (gReg hU39 26) (gReg hU39 20) (gReg hU39 6)
           (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37) (gReg hU39 38) ;;
         wMulModU (gReg hU39 33) (gReg hU39 33) (gReg hU39 32) (gReg hU39 6) ;;
         wLagrange1U (gReg hU39 32) (gReg hU39 4) (gReg hU39 27) (gReg hU39 21) (gReg hU39 6)
           (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37) (gReg hU39 38) ;;
         wMulModU (gReg hU39 33) (gReg hU39 33) (gReg hU39 32) (gReg hU39 6) ;;
         wIfZeroU (gReg hU39 25)
           (wAddModU (gReg hU39 28) (gReg hU39 28) (gReg hU39 33) (gReg hU39 6))
           (wAddModU (gReg hU39 29) (gReg hU39 29) (gReg hU39 33) (gReg hU39 6))))
      w ipEnd regs true ipEnd
      (fun r' =>
        GridConsts hU39 x.length c C off B T p r' ∧
        r' (uL (gReg hU39 28)) = (wiringAnd p G t (fun _ => rZ) (fun _ => vZ) (fun _ => wZ)).val ∧
        r' (uL (gReg hU39 29)) = (wiringOr p G t (fun _ => rZ) (fun _ => vZ) (fun _ => wZ)).val ∧
        r' (uL (gReg hU39 11)) = ipEnd ∧
        r' (uL (gReg hU39 24)) = msgBase ∧
        r' (uL (gReg hU39 15)) = rpVal ∧
        r' (uL (gReg hU39 16)) = (if acc then 1 else 0) ∧
        r' (uL (gReg hU39 17)) = rZ.val ∧
        r' (uL (gReg hU39 18)) = claim.val ∧
        r' (uL (gReg hU39 19)) = t ∧
        r' (uL (gReg hU39 20)) = vZ.val ∧
        r' (uL (gReg hU39 21)) = wZ.val)
      LoopB K := by
  intro hU39 B w G
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hbn : NoHighScratch 10
      (spec.stepProg.mapReg (embedGridReg spec hU) ;;
       wLagrange1U (gReg hU39 33) (gReg hU39 4) (gReg hU39 23) (gReg hU39 17) (gReg hU39 6)
         (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37) (gReg hU39 38) ;;
       wLagrange1U (gReg hU39 32) (gReg hU39 4) (gReg hU39 26) (gReg hU39 20) (gReg hU39 6)
         (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37) (gReg hU39 38) ;;
       wMulModU (gReg hU39 33) (gReg hU39 33) (gReg hU39 32) (gReg hU39 6) ;;
       wLagrange1U (gReg hU39 32) (gReg hU39 4) (gReg hU39 27) (gReg hU39 21) (gReg hU39 6)
         (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37) (gReg hU39 38) ;;
       wMulModU (gReg hU39 33) (gReg hU39 33) (gReg hU39 32) (gReg hU39 6) ;;
       wIfZeroU (gReg hU39 25)
         (wAddModU (gReg hU39 28) (gReg hU39 28) (gReg hU39 33) (gReg hU39 6))
         (wAddModU (gReg hU39 29) (gReg hU39 29) (gReg hU39 33) (gReg hU39 6))) :=
    NoHighScratch.seq (embedGridReg_nhs spec hU hValid.step_nhs)
      (NoHighScratch.seq (wLagrange1U_nhs _ _ _ _ _ _ _ _ _ _)
        (NoHighScratch.seq (wLagrange1U_nhs _ _ _ _ _ _ _ _ _ _)
          (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
            (NoHighScratch.seq (wLagrange1U_nhs _ _ _ _ _ _ _ _ _ _)
              (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
                (wIfZeroU_nhs (by decide) _ ((wAddModU_nhs _ _ _ _).mono (by decide))
                  ((wAddModU_nhs _ _ _ _).mono (by decide))))))))
  set p6 := (p + 2) ^ 6 with hp6_def
  set ss := subSteps x.length * (wlen + 2) with hss_def
  have hp2_4 : 4 ≤ p + 2 := by omega
  have hp4_16 : 16 * (p + 2) ^ 4 ≤ p6 := by
    have h1 : 16 ≤ (p + 2) ^ 2 := by nlinarith only [hp2]
    have he : (p + 2) ^ 2 * (p + 2) ^ 4 = p6 := by rw [hp6_def]; ring
    have hm := Nat.mul_le_mul_right ((p + 2) ^ 4) h1
    omega
  have hp2_6 : 16 * (p + 2) ^ 2 ≤ (p + 2) ^ 4 := by
    have h1 : 16 ≤ (p + 2) ^ 2 := by nlinarith only [hp2]
    have he : (p + 2) ^ 2 * (p + 2) ^ 2 = (p + 2) ^ 4 := by ring
    have hm := Nat.mul_le_mul_right ((p + 2) ^ 2) h1
    omega
  have hp6_pos : 4096 ≤ p6 := by
    have := Nat.pow_le_pow_left hp2_4 6; rw [← hp6_def] at this; omega
  have hLagB : 200 * (B + 1) * (p + 2) ^ 5 + 400 ≤ 201 * p6 := by
    have hB2 : B + 1 ≤ p + 2 := by omega
    have h1 := Nat.mul_le_mul_right ((p + 2) ^ 5) (Nat.mul_le_mul_left 200 hB2)
    have he : 200 * (p + 2) * (p + 2) ^ 5 = 200 * p6 := by rw [hp6_def]; ring
    omega
  let fAnd (j : ℕ) : ZMod p :=
    if hj : j < B then
      (lagrange1 p B ⟨j, hj⟩).eval rZ *
        (if G.mode t (fun _ => ⟨j, hj⟩) = .forallMode then
          (lagrange1 p B (G.leftNext t (fun _ => ⟨j, hj⟩) 0)).eval vZ *
            (lagrange1 p B (G.rightNext t (fun _ => ⟨j, hj⟩) 0)).eval wZ
        else 0)
    else 0
  let fOr (j : ℕ) : ZMod p :=
    if hj : j < B then
      (lagrange1 p B ⟨j, hj⟩).eval rZ *
        (if G.mode t (fun _ => ⟨j, hj⟩) = .existsMode then
          (lagrange1 p B (G.leftNext t (fun _ => ⟨j, hj⟩) 0)).eval vZ *
            (lagrange1 p B (G.rightNext t (fun _ => ⟨j, hj⟩) 0)).eval wZ
        else 0)
    else 0
  let UInv (i : ℕ) (u : Fin U → ℕ) : Prop :=
    GridConsts hU39 x.length c C off B T p (fun r => if h : r.val < U then u ⟨r.val, h⟩ else 0) ∧
    u (gReg hU39 28) = (((List.range i).map fAnd).sum).val ∧
    u (gReg hU39 29) = (((List.range i).map fOr).sum).val ∧
    u (gReg hU39 11) = ipEnd ∧
    u (gReg hU39 24) = msgBase ∧
    u (gReg hU39 15) = rpVal ∧
    u (gReg hU39 16) = (if acc then 1 else 0) ∧
    u (gReg hU39 17) = rZ.val ∧
    u (gReg hU39 18) = claim.val ∧
    u (gReg hU39 19) = t ∧
    u (gReg hU39 20) = vZ.val ∧
    u (gReg hU39 21) = wZ.val
  have hGC_lift : ∀ (rg : Fin (U + 12) → ℕ),
      GridConsts hU39 x.length c C off B T p
        (fun r => if h : r.val < U then rg (uL ⟨r.val, h⟩) else 0) ↔
      GridConsts hU39 x.length c C off B T p rg := fun rg => by
    have heq : ∀ k : Fin U,
        (fun r : Fin (U + 12) => if h : r.val < U then rg (uL ⟨r.val, h⟩) else 0) (uL k) =
          rg (uL k) := fun k => by simp [uL, k.isLt]
    exact ⟨fun h => h.of_agree fun k _ _ => (heq k).symm, fun h => h.of_agree fun k _ _ => heq k⟩
  have hinit : UInv 0 (Function.update (regs ∘ uL) (gReg hU39 23) 0) := by
    refine ⟨gridConsts_upd23 hC 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hW28]; simp
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hW29]; simp
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hIp]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hMB]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hRP]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hAcc]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hR]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hCl]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hL]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hV]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hW]
  have hloop := wForLoopU_runs_pres (gReg hU39 23) (gReg hU39 4) 1 _ hbn
    (fun _ => true) (fun _ => ipEnd) UInv
    (S_body := ss + 700 * p6 + 7 * K + 12) (K := K) rfl hK0 hinit
    (fun i cur hilt _ hcuri hcurK
        ⟨hcC_i, h28_i, h29_i, hIp_i, hMB_i, hRP_i, hAcc_i, hR_i, hCl_i, hL_i, hV_i, hW_i⟩ => by
      dsimp only [Function.comp_apply] at h28_i h29_i hIp_i hMB_i hRP_i hAcc_i
      dsimp only [Function.comp_apply] at hR_i hCl_i hL_i hV_i hW_i
      have hcurC : GridConsts hU39 x.length c C off B T p cur := (hGC_lift cur).mp hcC_i
      rw [hC.rB_eq] at hilt
      have hs0 := embedGridReg_runs spec hU (hValid.step_runs x tail ipEnd i hilt
        (cur ∘ embedGridReg spec hU) (htailLen.symm ▸ hIpLe)
        (by dsimp only [Function.comp_apply]; rw [embedGridReg_abi0]; exact hcurC.rN_eq)
        (by dsimp only [Function.comp_apply]; rw [embedGridReg_abi1]; exact hIp_i)
        (by dsimp only [Function.comp_apply]; rw [embedGridReg_abi2]; exact hcuri)
        (by dsimp only [Function.comp_apply]; rw [embedGridReg_abi6]; exact hcurC.rB_eq))
      have s1 := hs0.monoSB (S₂ := ss) (by rw [hss_def, htailLen])
        (max_le hcurK (max_le (le_trans (maxRegVal_comp_le _ _) hcurK) hSPK))
      refine WRuns.seq_sub s1 (by omega) fun r3 ⟨⟨h3S, h3N, h3Ip, h3I, h3B⟩, h3oth⟩ h3K => ?_
      dsimp only [Function.comp_apply] at h3S h3N h3Ip h3I h3B
      rw [embedGridReg_abi0] at h3N; rw [embedGridReg_abi1] at h3Ip
      rw [embedGridReg_abi2] at h3I; rw [embedGridReg_abi6] at h3B
      rw [embedGridReg_abi3, embedGridReg_abi4, embedGridReg_abi5] at h3S
      have h3C : GridConsts hU39 x.length c C off B T p r3 := hcurC.of_embedStep h3N h3B h3oth
      have h3_25_iff : r3 (uL (gReg hU39 25)) = 0 ↔ G.mode t (fun _ => ⟨i, hilt⟩) = .forallMode :=
        (h3S t).1
      have h3_26 : r3 (uL (gReg hU39 26)) = (G.leftNext t (fun _ => ⟨i, hilt⟩) 0).val := (h3S t).2.1
      have h3_27 : r3 (uL (gReg hU39 27)) = (G.rightNext t (fun _ => ⟨i, hilt⟩) 0).val := (h3S t).2.2
      have h3_28 : r3 (uL (gReg hU39 28)) = (((List.range i).map fAnd).sum).val := by
        rw [embedGridReg_agree h3oth 28, h28_i]
      have h3_29 : r3 (uL (gReg hU39 29)) = (((List.range i).map fOr).sum).val := by
        rw [embedGridReg_agree h3oth 29, h29_i]
      have h3R : r3 (uL (gReg hU39 17)) = rZ.val := by
        rw [embedGridReg_agree h3oth 17, hR_i]
      have h3V : r3 (uL (gReg hU39 20)) = vZ.val := by
        rw [embedGridReg_agree h3oth 20, hV_i]
      have h3W : r3 (uL (gReg hU39 21)) = wZ.val := by
        rw [embedGridReg_agree h3oth 21, hW_i]
      have hNodLag1 : ([gReg hU39 33, gReg hU39 4, gReg hU39 23, gReg hU39 17, gReg hU39 6,
          gReg hU39 34, gReg hU39 35, gReg hU39 36, gReg hU39 37, gReg hU39 38] :
          List (Fin U)).Nodup := by simp [Fin.ext_iff]
      have s2 := (wLagrange1U_runs hNodLag1 w ipEnd r3 h3B h3I h3R h3C.rP_eq hBp hilt
        (ZMod.val_lt _)).monoSB (S₂ := 201 * p6) hLagB (max_le h3K hpK)
      refine WRuns.seq_sub s2 (by omega) fun r4 ⟨h4_33, h4oth⟩ h4K => ?_
      have h4C : GridConsts hU39 x.length c C off B T p r4 :=
        h3C.of_agree fun k hk _ => h4oth k (by simp [Fin.ext_iff]; omega)
      have h4_26 : r4 (uL (gReg hU39 26)) = (G.leftNext t (fun _ => ⟨i, hilt⟩) 0).val := by
        rw [h4oth _ (by simp [Fin.ext_iff]), h3_26]
      have h4V : r4 (uL (gReg hU39 20)) = vZ.val := by rw [h4oth _ (by simp [Fin.ext_iff]), h3V]
      have hNodLag2 : ([gReg hU39 32, gReg hU39 4, gReg hU39 26, gReg hU39 20, gReg hU39 6,
          gReg hU39 34, gReg hU39 35, gReg hU39 36, gReg hU39 37, gReg hU39 38] :
          List (Fin U)).Nodup := by simp [Fin.ext_iff]
      have s3 := (wLagrange1U_runs hNodLag2 w ipEnd r4 h4C.rB_eq h4_26 h4V h4C.rP_eq hBp
        (G.leftNext t (fun _ => ⟨i, hilt⟩) 0).isLt (ZMod.val_lt _)).monoSB
        (S₂ := 201 * p6) hLagB (max_le h4K hpK)
      refine WRuns.seq_sub s3 (by omega) fun r5 ⟨h5_32, h5oth⟩ h5K => ?_
      have h5C : GridConsts hU39 x.length c C off B T p r5 :=
        h4C.of_agree fun k hk _ => h5oth k (by simp [Fin.ext_iff]; omega)
      have h5_33 : r5 (uL (gReg hU39 33)) = ((lagrange1 p B ⟨i, hilt⟩).eval rZ).val := by
        rw [h5oth _ (by simp [Fin.ext_iff]), h4_33, ZMod.natCast_zmod_val]
      have h5_33_lt : r5 (uL (gReg hU39 33)) < p := by rw [h5_33]; exact ZMod.val_lt _
      have h5_32_lt : r5 (uL (gReg hU39 32)) < p := by rw [h5_32]; exact ZMod.val_lt _
      have s4 := (wMulModU_runs (gReg hU39 33) (gReg hU39 33) (gReg hU39 32) (gReg hU39 6)
        w ipEnd r5).monoSB (S₂ := 5 * p6) (by
          rw [h5C.rP_eq]
          have hm := Nat.mul_le_mul (le_of_lt h5_33_lt) (le_of_lt h5_32_lt)
          have h1 : r5 (uL (gReg hU39 33)) * r5 (uL (gReg hU39 32)) + r5 (uL (gReg hU39 33)) +
              r5 (uL (gReg hU39 32)) + p + 1 ≤ (p + 2) ^ 2 := by nlinarith only [h5_33_lt, h5_32_lt, hm]
          have h2 := Nat.pow_le_pow_left h1 2
          have he : ((p + 2) ^ 2) ^ 2 = (p + 2) ^ 4 := by ring
          nlinarith only [h2, he, hp4_16, hp6_pos])
        (max_le h5K (by nlinarith only [hpK, Nat.mul_le_mul (le_of_lt h5_33_lt) (le_of_lt h5_32_lt)]))
      refine WRuns.seq_sub s4 (by omega) fun r6 hr6 h6K => ?_
      have h6C := gridConsts_updReg h5C hr6
      have h6_33 : r6 (uL (gReg hU39 33)) =
          ((lagrange1 p B ⟨i, hilt⟩).eval rZ *
            (lagrange1 p B (G.leftNext t (fun _ => ⟨i, hilt⟩) 0)).eval vZ).val := by
        rw [userUpd_self hr6, h5_33, h5_32, h5C.rP_eq, ZMod.natCast_zmod_val,
          ← zmod_val_mul_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have h6_27 : r6 (uL (gReg hU39 27)) = (G.rightNext t (fun _ => ⟨i, hilt⟩) 0).val := by
        rw [userUpd_val_ne (u := gReg hU39 27) hr6 gReg_val_ne,
          h5oth _ (by simp [Fin.ext_iff]), h4oth _ (by simp [Fin.ext_iff]), h3_27]
      have h6W : r6 (uL (gReg hU39 21)) = wZ.val := by
        rw [userUpd_val_ne (u := gReg hU39 21) hr6 gReg_val_ne,
          h5oth _ (by simp [Fin.ext_iff]), h4oth _ (by simp [Fin.ext_iff]), h3W]
      have hNodLag3 : ([gReg hU39 32, gReg hU39 4, gReg hU39 27, gReg hU39 21, gReg hU39 6,
          gReg hU39 34, gReg hU39 35, gReg hU39 36, gReg hU39 37, gReg hU39 38] :
          List (Fin U)).Nodup := by simp [Fin.ext_iff]
      have s5 := (wLagrange1U_runs hNodLag3 w ipEnd r6 h6C.rB_eq h6_27 h6W h6C.rP_eq hBp
        (G.rightNext t (fun _ => ⟨i, hilt⟩) 0).isLt (ZMod.val_lt _)).monoSB
        (S₂ := 201 * p6) hLagB (max_le h6K hpK)
      refine WRuns.seq_sub s5 (by omega) fun r7 ⟨h7_32, h7oth⟩ h7K => ?_
      have h7C : GridConsts hU39 x.length c C off B T p r7 :=
        h6C.of_agree fun k hk _ => h7oth k (by simp [Fin.ext_iff]; omega)
      have h7_33 : r7 (uL (gReg hU39 33)) =
          ((lagrange1 p B ⟨i, hilt⟩).eval rZ *
            (lagrange1 p B (G.leftNext t (fun _ => ⟨i, hilt⟩) 0)).eval vZ).val := by
        rw [h7oth _ (by simp [Fin.ext_iff]), h6_33]
      have h7_33_lt : r7 (uL (gReg hU39 33)) < p := by rw [h7_33]; exact ZMod.val_lt _
      have h7_32_lt : r7 (uL (gReg hU39 32)) < p := by rw [h7_32]; exact ZMod.val_lt _
      have s6 := (wMulModU_runs (gReg hU39 33) (gReg hU39 33) (gReg hU39 32) (gReg hU39 6)
        w ipEnd r7).monoSB (S₂ := 5 * p6) (by
          rw [h7C.rP_eq]
          have hm := Nat.mul_le_mul (le_of_lt h7_33_lt) (le_of_lt h7_32_lt)
          have h1 : r7 (uL (gReg hU39 33)) * r7 (uL (gReg hU39 32)) + r7 (uL (gReg hU39 33)) +
              r7 (uL (gReg hU39 32)) + p + 1 ≤ (p + 2) ^ 2 := by nlinarith only [h7_33_lt, h7_32_lt, hm]
          have h2 := Nat.pow_le_pow_left h1 2
          have he : ((p + 2) ^ 2) ^ 2 = (p + 2) ^ 4 := by ring
          nlinarith only [h2, he, hp4_16, hp6_pos])
        (max_le h7K (by nlinarith only [hpK, Nat.mul_le_mul (le_of_lt h7_33_lt) (le_of_lt h7_32_lt)]))
      refine WRuns.seq_sub s6 (by omega) fun r8 hr8 h8K => ?_
      have h8C := gridConsts_updReg h7C hr8
      have h8_33 : r8 (uL (gReg hU39 33)) =
          ((lagrange1 p B ⟨i, hilt⟩).eval rZ *
            ((lagrange1 p B (G.leftNext t (fun _ => ⟨i, hilt⟩) 0)).eval vZ *
              (lagrange1 p B (G.rightNext t (fun _ => ⟨i, hilt⟩) 0)).eval wZ)).val := by
        rw [userUpd_self hr8, h7_33, h7_32, h7C.rP_eq, ZMod.natCast_zmod_val,
          ← zmod_val_mul_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_assoc]
      have h8_33_lt : r8 (uL (gReg hU39 33)) < p := by rw [h8_33]; exact ZMod.val_lt _
      have hpres_chain : ∀ {u : Fin U}, u.val ∈ ([25, 28, 29, 11, 24, 15, 16, 17, 18, 19, 20, 21, 23] :
          List ℕ) → r8 (uL u) = r3 (uL u) := by
        intro u hu
        have hne33 : u.val ≠ 33 := fun h => by simp [h] at hu
        have h7u : r7 (uL u) = r6 (uL u) := h7oth u (fun hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, gReg_val] at hm
          rcases hm with h | h | h | h | h | h <;> simp [h] at hu)
        have h6u : r6 (uL u) = r5 (uL u) := userUpd_val_ne hr6 hne33
        have h5u : r5 (uL u) = r4 (uL u) := h5oth u (fun hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, gReg_val] at hm
          rcases hm with h | h | h | h | h | h <;> simp [h] at hu)
        have h4u : r4 (uL u) = r3 (uL u) := h4oth u (fun hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, gReg_val] at hm
          rcases hm with h | h | h | h | h | h <;> simp [h] at hu)
        rw [userUpd_val_ne hr8 hne33, h7u, h6u, h5u, h4u]
      have h8_25_iff : r8 (uL (gReg hU39 25)) = 0 ↔
          G.mode t (fun _ => ⟨i, hilt⟩) = .forallMode := by
        rw [hpres_chain (u := gReg hU39 25) (by simp), h3_25_iff]
      have h8_28 : r8 (uL (gReg hU39 28)) = (((List.range i).map fAnd).sum).val := by
        rw [hpres_chain (u := gReg hU39 28) (by simp), h3_28]
      have h8_29 : r8 (uL (gReg hU39 29)) = (((List.range i).map fOr).sum).val := by
        rw [hpres_chain (u := gReg hU39 29) (by simp), h3_29]
      have h8_28_lt : r8 (uL (gReg hU39 28)) < p := by rw [h8_28]; exact ZMod.val_lt _
      have h8_29_lt : r8 (uL (gReg hU39 29)) < p := by rw [h8_29]; exact ZMod.val_lt _
      have h8_25_K : r8 (uL (gReg hU39 25)) ≤ K := le_trans (regs_le_maxRegVal _ _) h8K
      refine (wIfZeroU_runs (gReg hU39 25)
          (wAddModU (gReg hU39 28) (gReg hU39 28) (gReg hU39 33) (gReg hU39 6))
          (wAddModU (gReg hU39 29) (gReg hU39 29) (gReg hU39 33) (gReg hU39 6))
          w ipEnd r8 (S_br := 4 * p6) h8K (fun hz r9 hr9 h9K => ?_)
          (fun hnz r9 hr9 h9K => ?_)).monoSB (by omega) le_rfl
      · have hm : G.mode t (fun _ => ⟨i, hilt⟩) = .forallMode := h8_25_iff.mp hz
        have h9C : GridConsts hU39 x.length c C off B T p r9 := h8C.of_agree fun k _ _ => hr9 k
        have h9_28 : r9 (uL (gReg hU39 28)) = (((List.range i).map fAnd).sum).val :=
          (hr9 _).trans h8_28
        have h9_29 : r9 (uL (gReg hU39 29)) = (((List.range i).map fOr).sum).val :=
          (hr9 _).trans h8_29
        have h9_33 : r9 (uL (gReg hU39 33)) = r8 (uL (gReg hU39 33)) := hr9 _
        have hSt : 45 * (r9 (uL (gReg hU39 28)) + r9 (uL (gReg hU39 33)) + r9 (uL (gReg hU39 6)) + 1) ^ 2 +
            20 ≤ 4 * p6 := by
          rw [h9_28, h9_33, h9C.rP_eq, ← h8_28]
          have h1 : r8 (uL (gReg hU39 28)) + r8 (uL (gReg hU39 33)) + p + 1 ≤ 3 * (p + 2) := by omega
          have h2 : (r8 (uL (gReg hU39 28)) + r8 (uL (gReg hU39 33)) + p + 1) ^ 2 ≤ 9 * (p + 2) ^ 2 := by
            have := Nat.pow_le_pow_left h1 2; nlinarith only [this]
          nlinarith only [h2, hp2_6, hp4_16, hp6_pos]
        exact (wAddModU_runs (gReg hU39 28) (gReg hU39 28) (gReg hU39 33) (gReg hU39 6)
          w ipEnd r9).mono (fun r10 hr10 => ⟨⟨gridConsts_upd23 (gridConsts_updReg h9C hr10) (i + 1),
            by have hiTerm : fAnd i = (lagrange1 p B ⟨i, hilt⟩).eval rZ *
                   ((lagrange1 p B (G.leftNext t (fun _ => ⟨i, hilt⟩) 0)).eval vZ *
                     (lagrange1 p B (G.rightNext t (fun _ => ⟨i, hilt⟩) 0)).eval wZ) := by
                 dsimp only [fAnd, B]
                 simp only [hilt, ↓reduceDIte, hm, ↓reduceIte]
               rw [Function.update_of_ne gReg_ne, Function.comp_apply, userUpd_self hr10, h9_28,
                 h9_33, h8_33, h9C.rP_eq, List.range_succ, List.map_append, List.sum_append,
                 List.map_singleton, List.sum_singleton, hiTerm,
                 ← zmod_val_add_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
            by have hiOther : fOr i = 0 := by
                 dsimp only [fOr, B]
                 simp only [hilt, ↓reduceDIte, hm]; simp
               rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                 userUpd_val_ne (u := gReg hU39 29) hr10 gReg_val_ne, h9_29,
                 List.range_succ, List.map_append, List.sum_append,
                 List.map_singleton, List.sum_singleton, hiOther, add_zero],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 11) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 11) (by simp), h3Ip],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 24) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 24) (by simp), embedGridReg_agree h3oth 24, hMB_i],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 15) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 15) (by simp), embedGridReg_agree h3oth 15, hRP_i],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 16) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 16) (by simp), embedGridReg_agree h3oth 16, hAcc_i],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 17) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 17) (by simp), h3R],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 18) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 18) (by simp), embedGridReg_agree h3oth 18, hCl_i],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 19) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 19) (by simp), embedGridReg_agree h3oth 19, hL_i],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 20) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 20) (by simp), h3V],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 21) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 21) (by simp), h3W]⟩,
            by rw [userUpd_val_ne (u := gReg hU39 23) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 23) (by simp), h3I]⟩)
          hSt (max_le h9K
            (by rw [h9_28, h9_33, ← h8_28]; nlinarith only [hpK, h8_28_lt, h8_33_lt]))
      · have hne : G.mode t (fun _ => ⟨i, hilt⟩) ≠ .forallMode := fun hm => hnz (h8_25_iff.mpr hm)
        have hm : G.mode t (fun _ => ⟨i, hilt⟩) = .existsMode := by
          cases hm' : G.mode t (fun _ => ⟨i, hilt⟩) with
          | existsMode => rfl
          | forallMode => exact absurd hm' hne
        have h9C : GridConsts hU39 x.length c C off B T p r9 := h8C.of_agree fun k _ _ => hr9 k
        have h9_28 : r9 (uL (gReg hU39 28)) = (((List.range i).map fAnd).sum).val :=
          (hr9 _).trans h8_28
        have h9_29 : r9 (uL (gReg hU39 29)) = (((List.range i).map fOr).sum).val :=
          (hr9 _).trans h8_29
        have h9_33 : r9 (uL (gReg hU39 33)) = r8 (uL (gReg hU39 33)) := hr9 _
        have hSt : 45 * (r9 (uL (gReg hU39 29)) + r9 (uL (gReg hU39 33)) + r9 (uL (gReg hU39 6)) + 1) ^ 2 +
            20 ≤ 4 * p6 := by
          rw [h9_29, h9_33, h9C.rP_eq, ← h8_29]
          have h1 : r8 (uL (gReg hU39 29)) + r8 (uL (gReg hU39 33)) + p + 1 ≤ 3 * (p + 2) := by omega
          have h2 : (r8 (uL (gReg hU39 29)) + r8 (uL (gReg hU39 33)) + p + 1) ^ 2 ≤ 9 * (p + 2) ^ 2 := by
            have := Nat.pow_le_pow_left h1 2; nlinarith only [this]
          nlinarith only [h2, hp2_6, hp4_16, hp6_pos]
        exact (wAddModU_runs (gReg hU39 29) (gReg hU39 29) (gReg hU39 33) (gReg hU39 6)
          w ipEnd r9).mono (fun r10 hr10 => ⟨⟨gridConsts_upd23 (gridConsts_updReg h9C hr10) (i + 1),
            by have hiOther : fAnd i = 0 := by
                 dsimp only [fAnd, B]
                 simp only [hilt, ↓reduceDIte, hm]; simp
               rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                 userUpd_val_ne (u := gReg hU39 28) hr10 gReg_val_ne, h9_28,
                 List.range_succ, List.map_append, List.sum_append,
                 List.map_singleton, List.sum_singleton, hiOther, add_zero],
            by have hiTerm : fOr i = (lagrange1 p B ⟨i, hilt⟩).eval rZ *
                   ((lagrange1 p B (G.leftNext t (fun _ => ⟨i, hilt⟩) 0)).eval vZ *
                     (lagrange1 p B (G.rightNext t (fun _ => ⟨i, hilt⟩) 0)).eval wZ) := by
                 dsimp only [fOr, B]
                 simp only [hilt, ↓reduceDIte, hm, ↓reduceIte]
               rw [Function.update_of_ne gReg_ne, Function.comp_apply, userUpd_self hr10, h9_29,
                 h9_33, h8_33, h9C.rP_eq, List.range_succ, List.map_append, List.sum_append,
                 List.map_singleton, List.sum_singleton, hiTerm,
                 ← zmod_val_add_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 11) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 11) (by simp), h3Ip],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 24) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 24) (by simp), embedGridReg_agree h3oth 24, hMB_i],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 15) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 15) (by simp), embedGridReg_agree h3oth 15, hRP_i],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 16) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 16) (by simp), embedGridReg_agree h3oth 16, hAcc_i],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 17) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 17) (by simp), h3R],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 18) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 18) (by simp), embedGridReg_agree h3oth 18, hCl_i],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 19) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 19) (by simp), embedGridReg_agree h3oth 19, hL_i],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 20) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 20) (by simp), h3V],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 21) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 21) (by simp), h3W]⟩,
            by rw [userUpd_val_ne (u := gReg hU39 23) hr10 gReg_val_ne, hr9,
                hpres_chain (u := gReg hU39 23) (by simp), h3I]⟩)
          hSt (max_le h9K
            (by rw [h9_29, h9_33, ← h8_29]; nlinarith only [hpK, h8_29_lt, h8_33_lt])))
  dsimp only at hloop
  rw [hC.rB_eq, show (List.range B).all (fun _ => true) = true by simp] at hloop
  refine hloop.mono (fun r' ⟨⟨hc', h28', h29', hIp', hMB', hRP', hAcc', hR', hCl', hL', hV', hW'⟩, _⟩ => ?_)
    (by exact hLoopB) le_rfl
  dsimp only [Function.comp_apply] at h28' h29' hIp' hMB' hRP' hAcc' hR' hCl' hL' hV' hW'
  refine ⟨(hGC_lift r').mp hc', ?_, ?_, hIp', hMB', hRP', hAcc', hR', hCl', hL', hV', hW'⟩
  · rw [h28', ← fin_sum_range B fAnd]
    dsimp only [B, G]
    rw [wiringAnd_m1]
    congr 1; apply Finset.sum_congr rfl; intro u _
    dsimp only [fAnd, B, G]; simp [u.isLt, Fin.eta]
  · rw [h29', ← fin_sum_range B fOr]
    dsimp only [B, G]
    rw [wiringOr_m1]
    congr 1; apply Finset.sum_congr rfl; intro u _
    dsimp only [fOr, B, G]; simp [u.isLt, Fin.eta]

/-- Steps 6–15 helper for `gridLineRoundProg_runs`: evaluates `q(0), q(1)` and checks
`gateComb wand wor (q.eval 0) (q.eval 1) = claim`. -/
private theorem gridLine_gate_runs {U : ℕ} (hU : 39 ≤ U)
    {n c C off B T p D msgBase rpVal wlen K B5 : ℕ} [Fact (Nat.Prime p)]
    (hDle : D + 1 ≤ 2 * p) (hD : 2 * (B - 1) = D)
    (w : List Bool) (hwlen : w.length = wlen) (m : Fin (p ^ (D + 1)))
    (regs : Fin (U + 12) → ℕ) (acc : Bool) (wand wor claim : ZMod p) (rV tV vV wV : ℕ)
    (hC : GridConsts hU n c C off B T p regs)
    (h28 : regs (uL (gReg hU 28)) = wand.val)
    (h29 : regs (uL (gReg hU 29)) = wor.val)
    (hIp : regs (uL (gReg hU 11)) = msgBase + (D + 1) * chunkBits p)
    (hMB : regs (uL (gReg hU 24)) = msgBase)
    (hRP : regs (uL (gReg hU 15)) = rpVal)
    (hAcc : regs (uL (gReg hU 16)) = if acc then 1 else 0)
    (hCl : regs (uL (gReg hU 18)) = claim.val)
    (hR : regs (uL (gReg hU 17)) = rV)
    (hL : regs (uL (gReg hU 19)) = tV)
    (hV : regs (uL (gReg hU 20)) = vV)
    (hW : regs (uL (gReg hU 21)) = wV)
    (hmb1 : 1 ≤ msgBase)
    (hmsgEnd : msgBase + (D + 1) * chunkBits p ≤ wlen + 1)
    (hmsgBits : ∀ (j : Fin (D + 1)) (k : ℕ), k < chunkBits p →
      w[msgBase - 1 + j.val * chunkBits p + k]? =
        GetElem?.getElem? (encBitsBE (chunkBits p) (digitAt p m.val j.val)) k)
    (hK0 : maxRegVal regs ≤ K)
    (hpK : p * (p + 1) + 2 * p + 4 ≤ K)
    (hwK : wlen + 2 ≤ K)
    (hB5_pos : 32 ≤ B5)
    (hS_P5 : 750 * (p + 2) ^ 5 * (wlen + 2) ≤ 750 * B5)
    (hS_P4 : 50 * (p + 2) ^ 4 + 25 ≤ 20 * B5)
    (hS_S : 120 * (4 * (p + 2)) ^ 2 + 80 ≤ 40 * B5)
    (hS_eq : 32 * p + 25 ≤ 10 * B5) :
    let q := decodePoly p D (radixToFL93Msg p D m)
    let ipEnd := msgBase + (D + 1) * chunkBits p
    WRuns
      (wConstU (gReg hU 33) 0 ;;
       wEvalPolyAtU (gReg hU 30) (gReg hU 33) (gReg hU 24) (gReg hU 8) (gReg hU 7)
         (gReg hU 6) (gReg hU 11) (gReg hU 34) (gReg hU 35) (gReg hU 36) (gReg hU 37)
         (gReg hU 38) ;;
       wConstU (gReg hU 33) 1 ;;
       wEvalPolyAtU (gReg hU 31) (gReg hU 33) (gReg hU 24) (gReg hU 8) (gReg hU 7)
         (gReg hU 6) (gReg hU 11) (gReg hU 34) (gReg hU 35) (gReg hU 36) (gReg hU 37)
         (gReg hU 38) ;;
       wMulModU (gReg hU 33) (gReg hU 30) (gReg hU 31) (gReg hU 6) ;;
       wAddModU (gReg hU 34) (gReg hU 30) (gReg hU 31) (gReg hU 6) ;;
       wSubModU (gReg hU 34) (gReg hU 34) (gReg hU 33) (gReg hU 6) ;;
       wMulModU (gReg hU 33) (gReg hU 28) (gReg hU 33) (gReg hU 6) ;;
       wMulModU (gReg hU 34) (gReg hU 29) (gReg hU 34) (gReg hU 6) ;;
       wAddModU (gReg hU 32) (gReg hU 33) (gReg hU 34) (gReg hU 6) ;;
       wIfEqU (gReg hU 32) (gReg hU 18) .skip (wConstU (gReg hU 16) 0))
      w ipEnd regs true ipEnd
      (fun r' =>
        GridConsts hU n c C off B T p r' ∧
        r' (uL (gReg hU 11)) = ipEnd ∧
        r' (uL (gReg hU 24)) = msgBase ∧
        r' (uL (gReg hU 15)) = rpVal ∧
        r' (uL (gReg hU 16)) =
          (if acc && decide (gateComb wand wor (q.eval 0) (q.eval 1) = claim) then 1 else 0) ∧
        r' (uL (gReg hU 17)) = rV ∧
        r' (uL (gReg hU 19)) = tV ∧
        r' (uL (gReg hU 20)) = vV ∧
        r' (uL (gReg hU 21)) = wV)
      (2000 * B5) K := by
  intro q ipEnd
  have hmsgEndW : msgBase + (D + 1) * chunkBits p ≤ w.length + 1 := hwlen ▸ hmsgEnd
  have hwKW : w.length + 2 ≤ K := hwlen ▸ hwK
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have h0lt : (0 : ℕ) < p := hp_pos
  have h1lt : (1 : ℕ) < p := by omega
  have hMC_eq : regs (uL (gReg hU 8)) = D + 1 := by rw [hC.rMC_eq, hD]
  have s1 := (wConstU_runs (gReg hU 33) 0 w ipEnd regs).monoSB le_rfl (max_le hK0 (by omega))
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have h1C := gridConsts_updReg hC hr1
  have h1MC : r1 (uL (gReg hU 8)) = D + 1 := by rw [h1C.rMC_eq, hD]
  have hNod1 : ([gReg hU 30, gReg hU 33, gReg hU 24, gReg hU 8, gReg hU 7, gReg hU 6,
      gReg hU 11, gReg hU 34, gReg hU 35, gReg hU 36, gReg hU 37, gReg hU 38] :
      List (Fin U)).Nodup := by simp [Fin.ext_iff]
  have s2 := (wEvalPolyAtU_runs hNod1 w ipEnd msgBase D p 0 m r1
    (userUpd_self hr1) (by rw [userUpd_val_ne (u := gReg hU 24) hr1 gReg_val_ne, hMB]) h1MC
    h1C.rBP_eq h1C.rP_eq (by rw [userUpd_val_ne (u := gReg hU 11) hr1 gReg_val_ne, hIp])
    h0lt hmb1 hmsgEndW (by omega) hmsgBits).monoSB (S₂ := 750 * B5) (by
      have hst := evalPoly_steps_le hp2 hDle (wlen := w.length) (msgBase := msgBase) (by omega)
      refine le_trans ?_ hS_P5; rw [← hwlen]; exact hst)
    (max_le h1K (max_le (by nlinarith only [hpK]) hwKW))
  refine WRuns.seq_sub s2 (by omega) fun r2 ⟨h2Q0, h2Ip, h2oth⟩ h2K => ?_
  have h2C : GridConsts hU n c C off B T p r2 :=
    h1C.of_agree fun k hk _ => h2oth k (by simp [Fin.ext_iff]; omega)
  have h2MC : r2 (uL (gReg hU 8)) = D + 1 := by rw [h2C.rMC_eq, hD]
  have h2Q0' : r2 (uL (gReg hU 30)) = (q.eval 0).val := by rw [h2Q0]; simp [q]
  have h2MB : r2 (uL (gReg hU 24)) = msgBase := by
    rw [h2oth _ (by simp [Fin.ext_iff]), userUpd_val_ne (u := gReg hU 24) hr1 gReg_val_ne, hMB]
  have s3 := (wConstU_runs (gReg hU 33) 1 w ipEnd r2).monoSB le_rfl (max_le h2K (by omega))
  refine WRuns.seq_sub s3 (by omega) fun r3 hr3 h3K => ?_
  have h3C := gridConsts_updReg h2C hr3
  have h3MC : r3 (uL (gReg hU 8)) = D + 1 := by rw [h3C.rMC_eq, hD]
  have hNod2 : ([gReg hU 31, gReg hU 33, gReg hU 24, gReg hU 8, gReg hU 7, gReg hU 6,
      gReg hU 11, gReg hU 34, gReg hU 35, gReg hU 36, gReg hU 37, gReg hU 38] :
      List (Fin U)).Nodup := by simp [Fin.ext_iff]
  have s4 := (wEvalPolyAtU_runs hNod2 w ipEnd msgBase D p 1 m r3
    (userUpd_self hr3) (by rw [userUpd_val_ne (u := gReg hU 24) hr3 gReg_val_ne, h2MB]) h3MC
    h3C.rBP_eq h3C.rP_eq (by rw [userUpd_val_ne (u := gReg hU 11) hr3 gReg_val_ne, h2Ip])
    h1lt hmb1 hmsgEndW (by omega) hmsgBits).monoSB (S₂ := 750 * B5) (by
      have hst := evalPoly_steps_le hp2 hDle (wlen := w.length) (msgBase := msgBase) (by omega)
      refine le_trans ?_ hS_P5; rw [← hwlen]; exact hst)
    (max_le h3K (max_le (by nlinarith only [hpK]) hwKW))
  refine WRuns.seq_sub s4 (by omega) fun r4 ⟨h4Q1, h4Ip, h4oth⟩ h4K => ?_
  have h4C : GridConsts hU n c C off B T p r4 :=
    h3C.of_agree fun k hk _ => h4oth k (by simp [Fin.ext_iff]; omega)
  have h4Q1' : r4 (uL (gReg hU 31)) = (q.eval 1).val := by rw [h4Q1]; simp [q]
  have h4Q0 : r4 (uL (gReg hU 30)) = (q.eval 0).val := by
    rw [h4oth _ (by simp [Fin.ext_iff]), userUpd_val_ne (u := gReg hU 30) hr3 gReg_val_ne, h2Q0']
  have h4_chain : ∀ {u : Fin U}, u.val ∈ ([28, 29, 24, 15, 16, 17, 18, 19, 20, 21] : List ℕ) →
      r4 (uL u) = regs (uL u) := fun {u} hu => by
    have hne33 : u.val ≠ 33 := fun h => by simp [h] at hu
    have hu1 : r1 (uL u) = regs (uL u) := userUpd_val_ne hr1 hne33
    have hu2 : r2 (uL u) = r1 (uL u) := h2oth u (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, gReg_val] at hm
      rcases hm with h | h | h | h | h | h | h <;> simp [h] at hu)
    have hu3 : r3 (uL u) = r2 (uL u) := userUpd_val_ne hr3 hne33
    have hu4 : r4 (uL u) = r3 (uL u) := h4oth u (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, gReg_val] at hm
      rcases hm with h | h | h | h | h | h | h <;> simp [h] at hu)
    rw [hu4, hu3, hu2, hu1]
  have h4Q0_lt : r4 (uL (gReg hU 30)) < p := by rw [h4Q0]; exact ZMod.val_lt _
  have h4Q1_lt : r4 (uL (gReg hU 31)) < p := by rw [h4Q1']; exact ZMod.val_lt _
  have hMul45 : ∀ {a b : ℕ}, a < p → b < p → 50 * (a * b + a + b + p + 1) ^ 2 + 25 ≤ 20 * B5 := by
    intro a b ha hb
    have hm := Nat.mul_le_mul (le_of_lt ha) (le_of_lt hb)
    have h1 : a * b + a + b + p + 1 ≤ (p + 2) ^ 2 := by nlinarith only [ha, hb, hm]
    have h2 := Nat.pow_le_pow_left h1 2
    have he : ((p + 2) ^ 2) ^ 2 = (p + 2) ^ 4 := by ring
    exact le_trans (by omega) hS_P4
  have hAdd45 : ∀ {a b : ℕ}, a < p → b < p → 45 * (a + b + p + 1) ^ 2 + 20 ≤ 20 * B5 := by
    intro a b ha hb
    have h1 : a + b + p + 1 ≤ 4 * (p + 2) := by omega
    have h2 : (a + b + p + 1) ^ 2 ≤ (4 * (p + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 := le_trans (show 45 * (a + b + p + 1) ^ 2 + 20 ≤ 120 * (4 * (p + 2)) ^ 2 + 80 by omega) hS_S
    omega
  have s5 := (wMulModU_runs (gReg hU 33) (gReg hU 30) (gReg hU 31) (gReg hU 6) w ipEnd r4).monoSB
    (S₂ := 20 * B5) (by rw [h4C.rP_eq]; exact hMul45 h4Q0_lt h4Q1_lt)
    (max_le h4K (by nlinarith only [hpK, Nat.mul_le_mul (le_of_lt h4Q0_lt) (le_of_lt h4Q1_lt)]))
  refine WRuns.seq_sub s5 (by omega) fun r5 hr5 h5K => ?_
  have h5C := gridConsts_updReg h4C hr5
  have h5_33 : r5 (uL (gReg hU 33)) = (q.eval 0 * q.eval 1).val := by
    rw [userUpd_self hr5, h4Q0, h4Q1', h4C.rP_eq,
      ← zmod_val_mul_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h5_30 : r5 (uL (gReg hU 30)) = (q.eval 0).val := by
    rw [userUpd_val_ne (u := gReg hU 30) hr5 gReg_val_ne, h4Q0]
  have h5_31 : r5 (uL (gReg hU 31)) = (q.eval 1).val := by
    rw [userUpd_val_ne (u := gReg hU 31) hr5 gReg_val_ne, h4Q1']
  have h5_30_lt : r5 (uL (gReg hU 30)) < p := by rw [h5_30]; exact ZMod.val_lt _
  have h5_31_lt : r5 (uL (gReg hU 31)) < p := by rw [h5_31]; exact ZMod.val_lt _
  have h5_33_lt : r5 (uL (gReg hU 33)) < p := by rw [h5_33]; exact ZMod.val_lt _
  have s6 := (wAddModU_runs (gReg hU 34) (gReg hU 30) (gReg hU 31) (gReg hU 6) w ipEnd r5).monoSB
    (S₂ := 20 * B5) (by rw [h5C.rP_eq]; exact hAdd45 h5_30_lt h5_31_lt)
    (max_le h5K (by nlinarith only [hpK, h5_30_lt, h5_31_lt]))
  refine WRuns.seq_sub s6 (by omega) fun r6 hr6 h6K => ?_
  have h6C := gridConsts_updReg h5C hr6
  have h6_34 : r6 (uL (gReg hU 34)) = (q.eval 0 + q.eval 1).val := by
    rw [userUpd_self hr6, h5_30, h5_31, h5C.rP_eq,
      ← zmod_val_add_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h6_33 : r6 (uL (gReg hU 33)) = (q.eval 0 * q.eval 1).val := by
    rw [userUpd_val_ne (u := gReg hU 33) hr6 gReg_val_ne, h5_33]
  have h6_34_lt : r6 (uL (gReg hU 34)) < p := by rw [h6_34]; exact ZMod.val_lt _
  have h6_33_lt : r6 (uL (gReg hU 33)) < p := by rw [h6_33]; exact ZMod.val_lt _
  have s7 := (wSubModU_runs (gReg hU 34) (gReg hU 34) (gReg hU 33) (gReg hU 6) w ipEnd r6).monoSB
    (S₂ := 40 * B5)
    (by rw [h6C.rP_eq]
        have h1 : r6 (uL (gReg hU 34)) + r6 (uL (gReg hU 33)) + 2 * p + 1 ≤ 4 * (p + 2) := by omega
        have h2 := Nat.pow_le_pow_left h1 2
        exact le_trans (by nlinarith only [h2]) hS_S)
    (max_le h6K (by rw [h6C.rP_eq]; nlinarith only [hpK, h6_34_lt]))
  refine WRuns.seq_sub s7 (by omega) fun r7 hr7 h7K => ?_
  have h7C := gridConsts_updReg h6C hr7
  have h7_34 : r7 (uL (gReg hU 34)) = (q.eval 0 + q.eval 1 - q.eval 0 * q.eval 1).val := by
    rw [userUpd_self hr7, h6_34, h6_33, h6C.rP_eq,
      ← zmod_val_sub_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h7_33 : r7 (uL (gReg hU 33)) = (q.eval 0 * q.eval 1).val := by
    rw [userUpd_val_ne (u := gReg hU 33) hr7 gReg_val_ne, h6_33]
  have h7_28 : r7 (uL (gReg hU 28)) = wand.val := by
    rw [userUpd_val_ne (u := gReg hU 28) hr7 gReg_val_ne,
      userUpd_val_ne (u := gReg hU 28) hr6 gReg_val_ne,
      userUpd_val_ne (u := gReg hU 28) hr5 gReg_val_ne,
      h4_chain (u := gReg hU 28) (by simp), h28]
  have h7_29 : r7 (uL (gReg hU 29)) = wor.val := by
    rw [userUpd_val_ne (u := gReg hU 29) hr7 gReg_val_ne,
      userUpd_val_ne (u := gReg hU 29) hr6 gReg_val_ne,
      userUpd_val_ne (u := gReg hU 29) hr5 gReg_val_ne,
      h4_chain (u := gReg hU 29) (by simp), h29]
  have h7_34_lt : r7 (uL (gReg hU 34)) < p := by rw [h7_34]; exact ZMod.val_lt _
  have h7_33_lt : r7 (uL (gReg hU 33)) < p := by rw [h7_33]; exact ZMod.val_lt _
  have h7_28_lt : r7 (uL (gReg hU 28)) < p := by rw [h7_28]; exact ZMod.val_lt _
  have h7_29_lt : r7 (uL (gReg hU 29)) < p := by rw [h7_29]; exact ZMod.val_lt _
  have s8 := (wMulModU_runs (gReg hU 33) (gReg hU 28) (gReg hU 33) (gReg hU 6) w ipEnd r7).monoSB
    (S₂ := 20 * B5) (by rw [h7C.rP_eq]; exact hMul45 h7_28_lt h7_33_lt)
    (max_le h7K (by nlinarith only [hpK, Nat.mul_le_mul (le_of_lt h7_28_lt) (le_of_lt h7_33_lt)]))
  refine WRuns.seq_sub s8 (by omega) fun r8 hr8 h8K => ?_
  have h8C := gridConsts_updReg h7C hr8
  have h8_33 : r8 (uL (gReg hU 33)) = (wand * (q.eval 0 * q.eval 1)).val := by
    rw [userUpd_self hr8, h7_28, h7_33, h7C.rP_eq,
      ← zmod_val_mul_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h8_29 : r8 (uL (gReg hU 29)) = wor.val := by
    rw [userUpd_val_ne (u := gReg hU 29) hr8 gReg_val_ne, h7_29]
  have h8_34 : r8 (uL (gReg hU 34)) = (q.eval 0 + q.eval 1 - q.eval 0 * q.eval 1).val := by
    rw [userUpd_val_ne (u := gReg hU 34) hr8 gReg_val_ne, h7_34]
  have h8_33_lt : r8 (uL (gReg hU 33)) < p := by rw [h8_33]; exact ZMod.val_lt _
  have h8_29_lt : r8 (uL (gReg hU 29)) < p := by rw [h8_29]; exact ZMod.val_lt _
  have h8_34_lt : r8 (uL (gReg hU 34)) < p := by rw [h8_34]; exact ZMod.val_lt _
  have s9 := (wMulModU_runs (gReg hU 34) (gReg hU 29) (gReg hU 34) (gReg hU 6) w ipEnd r8).monoSB
    (S₂ := 20 * B5) (by rw [h8C.rP_eq]; exact hMul45 h8_29_lt h8_34_lt)
    (max_le h8K (by nlinarith only [hpK, Nat.mul_le_mul (le_of_lt h8_29_lt) (le_of_lt h8_34_lt)]))
  refine WRuns.seq_sub s9 (by omega) fun r9 hr9 h9K => ?_
  have h9C := gridConsts_updReg h8C hr9
  have h9_34 : r9 (uL (gReg hU 34)) = (wor * (q.eval 0 + q.eval 1 - q.eval 0 * q.eval 1)).val := by
    rw [userUpd_self hr9, h8_29, h8_34, h8C.rP_eq,
      ← zmod_val_mul_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h9_33 : r9 (uL (gReg hU 33)) = (wand * (q.eval 0 * q.eval 1)).val := by
    rw [userUpd_val_ne (u := gReg hU 33) hr9 gReg_val_ne, h8_33]
  have h9_34_lt : r9 (uL (gReg hU 34)) < p := by rw [h9_34]; exact ZMod.val_lt _
  have h9_33_lt : r9 (uL (gReg hU 33)) < p := by rw [h9_33]; exact ZMod.val_lt _
  have s10 := (wAddModU_runs (gReg hU 32) (gReg hU 33) (gReg hU 34) (gReg hU 6) w ipEnd r9).monoSB
    (S₂ := 20 * B5) (by rw [h9C.rP_eq]; exact hAdd45 h9_33_lt h9_34_lt)
    (max_le h9K (by nlinarith only [hpK, h9_33_lt, h9_34_lt]))
  refine WRuns.seq_sub s10 (by omega) fun r10 hr10 h10K => ?_
  have h10C := gridConsts_updReg h9C hr10
  have h10_32 : r10 (uL (gReg hU 32)) = (gateComb wand wor (q.eval 0) (q.eval 1)).val := by
    rw [userUpd_self hr10, h9_33, h9_34, h9C.rP_eq, gateComb,
      ← zmod_val_add_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h10_chain : ∀ {u : Fin U}, u.val ∈ ([11, 24, 15, 16, 17, 18, 19, 20, 21] : List ℕ) →
      r10 (uL u) = r4 (uL u) := fun {u} hu => by
    have hne33 : u.val ≠ 33 := fun h => by simp [h] at hu
    have hne34 : u.val ≠ 34 := fun h => by simp [h] at hu
    have hne32 : u.val ≠ 32 := fun h => by simp [h] at hu
    rw [userUpd_val_ne hr10 hne32, userUpd_val_ne hr9 hne34, userUpd_val_ne hr8 hne33,
      userUpd_val_ne hr7 hne34, userUpd_val_ne hr6 hne34, userUpd_val_ne hr5 hne33]
  have h10Ip : r10 (uL (gReg hU 11)) = ipEnd := by
    rw [h10_chain (u := gReg hU 11) (by simp), h4Ip]
  have h10MB : r10 (uL (gReg hU 24)) = msgBase := by
    rw [h10_chain (u := gReg hU 24) (by simp), h4_chain (u := gReg hU 24) (by simp), hMB]
  have h10RP : r10 (uL (gReg hU 15)) = rpVal := by
    rw [h10_chain (u := gReg hU 15) (by simp), h4_chain (u := gReg hU 15) (by simp), hRP]
  have h10Acc : r10 (uL (gReg hU 16)) = if acc then 1 else 0 := by
    rw [h10_chain (u := gReg hU 16) (by simp), h4_chain (u := gReg hU 16) (by simp), hAcc]
  have h10Cl : r10 (uL (gReg hU 18)) = claim.val := by
    rw [h10_chain (u := gReg hU 18) (by simp), h4_chain (u := gReg hU 18) (by simp), hCl]
  have h10R : r10 (uL (gReg hU 17)) = rV := by
    rw [h10_chain (u := gReg hU 17) (by simp), h4_chain (u := gReg hU 17) (by simp), hR]
  have h10L : r10 (uL (gReg hU 19)) = tV := by
    rw [h10_chain (u := gReg hU 19) (by simp), h4_chain (u := gReg hU 19) (by simp), hL]
  have h10V : r10 (uL (gReg hU 20)) = vV := by
    rw [h10_chain (u := gReg hU 20) (by simp), h4_chain (u := gReg hU 20) (by simp), hV]
  have h10W : r10 (uL (gReg hU 21)) = wV := by
    rw [h10_chain (u := gReg hU 21) (by simp), h4_chain (u := gReg hU 21) (by simp), hW]
  exact (wIfEqU_runs (gReg hU 32) (gReg hU 18) .skip (wConstU (gReg hU 16) 0) w ipEnd r10
    (ok' := true) (ip' := ipEnd)
    (P := fun r' => GridConsts hU n c C off B T p r' ∧ r' (uL (gReg hU 11)) = ipEnd ∧
      r' (uL (gReg hU 24)) = msgBase ∧ r' (uL (gReg hU 15)) = rpVal ∧
      r' (uL (gReg hU 16)) =
        (if acc && decide (gateComb wand wor (q.eval 0) (q.eval 1) = claim) then 1 else 0) ∧
      r' (uL (gReg hU 17)) = rV ∧ r' (uL (gReg hU 19)) = tV ∧
      r' (uL (gReg hU 20)) = vV ∧ r' (uL (gReg hU 21)) = wV)
    (S_br := 2) h10K
    (fun heq r11 hr11 h11K => by
      have hgEq : gateComb wand wor (q.eval 0) (q.eval 1) = claim := by
        rw [h10_32, h10Cl] at heq; exact ZMod.val_injective p heq
      refine ⟨rfl, fun _ => rfl, fun _ => ⟨h10C.of_agree fun k _ _ => hr11 k,
        (hr11 _).trans h10Ip, (hr11 _).trans h10MB, (hr11 _).trans h10RP,
        by dsimp only [WProg.eval]; rw [hr11, h10Acc, decide_eq_true hgEq, Bool.and_true],
        (hr11 _).trans h10R, (hr11 _).trans h10L, (hr11 _).trans h10V, (hr11 _).trans h10W⟩,
        by simp [WProg.eval], by dsimp only [WProg.eval]; exact h11K⟩)
    (fun hne r11 hr11 h11K => by
      have hgNe : gateComb wand wor (q.eval 0) (q.eval 1) ≠ claim := fun h => hne (by rw [h10_32, h10Cl, h])
      exact (wConstU_runs (gReg hU 16) 0 w ipEnd r11).mono
        (fun r12 hr12 => ⟨gridConsts_updReg (h10C.of_agree fun k _ _ => hr11 k) hr12,
          by rw [userUpd_val_ne (u := gReg hU 11) hr12 gReg_val_ne, hr11, h10Ip],
          by rw [userUpd_val_ne (u := gReg hU 24) hr12 gReg_val_ne, hr11, h10MB],
          by rw [userUpd_val_ne (u := gReg hU 15) hr12 gReg_val_ne, hr11, h10RP],
          by rw [userUpd_self hr12, decide_eq_false hgNe, Bool.and_false]; rfl,
          by rw [userUpd_val_ne (u := gReg hU 17) hr12 gReg_val_ne, hr11, h10R],
          by rw [userUpd_val_ne (u := gReg hU 19) hr12 gReg_val_ne, hr11, h10L],
          by rw [userUpd_val_ne (u := gReg hU 20) hr12 gReg_val_ne, hr11, h10V],
          by rw [userUpd_val_ne (u := gReg hU 21) hr12 gReg_val_ne, hr11, h10W]⟩)
        (by omega) (max_le h11K (by omega)))).monoSB (by
          have h1 : r10 (uL (gReg hU 32)) < p := by rw [h10_32]; exact ZMod.val_lt _
          have h2 : r10 (uL (gReg hU 18)) < p := by rw [h10Cl]; exact ZMod.val_lt _
          have hacc : (if acc then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : 16 * (r10 (uL (gReg hU 32)) + r10 (uL (gReg hU 18))) +
              (if acc then 1 else 0) + 22 ≤ 32 * p + 25 := by omega
          omega) le_rfl

/-- Steps 16–22 helper for `gridLineRoundProg_runs`: reads coin `τ` into `r22`, sets
`rR := v + τ · (w - v)`, `rClaim := q(τ)`, and advances `rRoundPos += rStride`. -/
private theorem gridLine_coin_runs {U : ℕ} (hU : 39 ≤ U)
    {n c C off B T p D msgBase coinPos rpVal stride wlen K B5 : ℕ} [Fact (Nat.Prime p)]
    (hDle : D + 1 ≤ 2 * p) (hD : 2 * (B - 1) = D)
    (hStride : C * (2 * (B - 1) + 2) * chunkBits p = stride)
    (w : List Bool) (hwlen : w.length = wlen) (m : Fin (p ^ (D + 1))) (cFin : Fin p)
    (regs : Fin (U + 12) → ℕ) (accVal tV : ℕ) (vZ wZ : ZMod p)
    (hC : GridConsts hU n c C off B T p regs)
    (hIp : regs (uL (gReg hU 11)) = msgBase + (D + 1) * chunkBits p)
    (hMB : regs (uL (gReg hU 24)) = msgBase)
    (hRP : regs (uL (gReg hU 15)) = rpVal)
    (hAcc : regs (uL (gReg hU 16)) = accVal)
    (hL : regs (uL (gReg hU 19)) = tV)
    (hV : regs (uL (gReg hU 20)) = vZ.val)
    (hW : regs (uL (gReg hU 21)) = wZ.val)
    (hCoinEq : rpVal + (C * (2 * (B - 1) + 1) + c) * chunkBits p = coinPos)
    (hmb1 : 1 ≤ msgBase) (hcp1 : 1 ≤ coinPos)
    (hmsgEnd : msgBase + (D + 1) * chunkBits p ≤ wlen + 1)
    (hcoinEnd : coinPos + chunkBits p ≤ wlen + 1)
    (hrpNext : rpVal + stride ≤ wlen + 1)
    (hmsgBits : ∀ (j : Fin (D + 1)) (k : ℕ), k < chunkBits p →
      w[msgBase - 1 + j.val * chunkBits p + k]? =
        GetElem?.getElem? (encBitsBE (chunkBits p) (digitAt p m.val j.val)) k)
    (hcoinBits : ∀ k < chunkBits p,
      w[coinPos - 1 + k]? = GetElem?.getElem? (encBitsBE (chunkBits p) cFin.val) k)
    (hK0 : maxRegVal regs ≤ K)
    (hpK : p * (p + 1) + 2 * p + 4 ≤ K)
    (hwK : wlen + 2 ≤ K)
    (hB5_pos : 32 ≤ B5)
    (hS_lin : 14 * (wlen + 1) + 14 ≤ 10 * B5)
    (hS_P5 : 750 * (p + 2) ^ 5 * (wlen + 2) ≤ 750 * B5)
    (hS_P4 : 50 * (p + 2) ^ 4 + 25 ≤ 20 * B5)
    (hS_S : 120 * (4 * (p + 2)) ^ 2 + 80 ≤ 40 * B5)
    (hS_RC : 40 * (msgBase + (D + 1) * chunkBits p + coinPos + chunkBits p + 2) * (cFin.val + 2) + 50 ≤
      100 * B5) :
    let q := decodePoly p D (radixToFL93Msg p D m)
    let τ := coinToZMod cFin
    let ipEnd := msgBase + (D + 1) * chunkBits p
    WRuns
      (wAddU (gReg hU 33) (gReg hU 15) (gReg hU 14) ;;
       wReadChunkAtU (gReg hU 22) (gReg hU 33) (gReg hU 7) (gReg hU 11) ;;
       wSubModU (gReg hU 33) (gReg hU 21) (gReg hU 20) (gReg hU 6) ;;
       wMulModU (gReg hU 33) (gReg hU 22) (gReg hU 33) (gReg hU 6) ;;
       wAddModU (gReg hU 17) (gReg hU 20) (gReg hU 33) (gReg hU 6) ;;
       wEvalPolyAtU (gReg hU 18) (gReg hU 22) (gReg hU 24) (gReg hU 8) (gReg hU 7)
         (gReg hU 6) (gReg hU 11) (gReg hU 34) (gReg hU 35) (gReg hU 36) (gReg hU 37)
         (gReg hU 38) ;;
       wAddU (gReg hU 15) (gReg hU 15) (gReg hU 12))
      w ipEnd regs true ipEnd
      (fun r' =>
        GridConsts hU n c C off B T p r' ∧
        r' (uL (gReg hU 11)) = ipEnd ∧
        r' (uL (gReg hU 15)) = rpVal + stride ∧
        r' (uL (gReg hU 16)) = accVal ∧
        r' (uL (gReg hU 17)) = (vZ + τ * (wZ - vZ)).val ∧
        r' (uL (gReg hU 18)) = (q.eval τ).val ∧
        r' (uL (gReg hU 19)) = tV)
      (1000 * B5) K := by
  intro q τ ipEnd
  have hmsgEndW : msgBase + (D + 1) * chunkBits p ≤ w.length + 1 := hwlen ▸ hmsgEnd
  have hcoinEndW : coinPos + chunkBits p ≤ w.length + 1 := hwlen ▸ hcoinEnd
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hτ_val : τ.val = cFin.val := ZMod.val_natCast_of_lt cFin.isLt
  have hcp_le : coinPos ≤ wlen + 1 := by omega
  have s1 := (wAddU_runs (gReg hU 33) (gReg hU 15) (gReg hU 14) w ipEnd regs).monoSB (S₂ := 10 * B5)
    (by rw [hRP, hC.rCoinOff_eq, hCoinEq]; nlinarith only [hS_lin, hcp_le])
    (max_le hK0 (by rw [hRP, hC.rCoinOff_eq, hCoinEq]; omega))
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have h1C := gridConsts_updReg hC hr1
  have h1CP : r1 (uL (gReg hU 33)) = coinPos := by rw [userUpd_self hr1, hRP, hC.rCoinOff_eq, hCoinEq]
  have h1Ip : r1 (uL (gReg hU 11)) = ipEnd := by
    rw [userUpd_val_ne (u := gReg hU 11) hr1 gReg_val_ne, hIp]
  have s2 := (wReadChunkAtU_runs (dst := gReg hU 22) (posReg := gReg hU 33) (bReg := gReg hU 7)
    (curIpReg := gReg hU 11) gReg_ne gReg_ne gReg_ne w ipEnd coinPos (chunkBits p) cFin.val r1
    h1Ip h1CP h1C.rBP_eq hcp1 (by omega) (lt_two_pow_chunkBits cFin.isLt) hcoinBits).monoSB
    (S₂ := 100 * B5) hS_RC (max_le h1K (by omega))
  refine WRuns.seq_sub s2 (by omega) fun r2 ⟨h2_22, h2Ip, h2oth⟩ h2K => ?_
  have h2C : GridConsts hU n c C off B T p r2 :=
    h1C.of_agree fun k hk _ => h2oth k (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
  have h2_chain : ∀ {u : Fin U}, u.val ∈ ([24, 15, 16, 19, 20, 21] : List ℕ) →
      r2 (uL u) = regs (uL u) := fun {u} hu => by
    have hne33 : u.val ≠ 33 := fun h => by simp [h] at hu
    have hne22 : u.val ≠ 22 := fun h => by simp [h] at hu
    have hne11 : u.val ≠ 11 := fun h => by simp [h] at hu
    have hu1 : r1 (uL u) = regs (uL u) := userUpd_val_ne hr1 hne33
    have hu2 : r2 (uL u) = r1 (uL u) := h2oth u (Fin.ne_of_val_ne hne22) (Fin.ne_of_val_ne hne11)
    rw [hu2, hu1]
  have h2V : r2 (uL (gReg hU 20)) = vZ.val := (h2_chain (u := gReg hU 20) (by simp)).trans hV
  have h2W : r2 (uL (gReg hU 21)) = wZ.val := (h2_chain (u := gReg hU 21) (by simp)).trans hW
  have h2V_lt : r2 (uL (gReg hU 20)) < p := by rw [h2V]; exact ZMod.val_lt _
  have h2W_lt : r2 (uL (gReg hU 21)) < p := by rw [h2W]; exact ZMod.val_lt _
  have h2_22_lt : r2 (uL (gReg hU 22)) < p := by rw [h2_22]; exact cFin.isLt
  have s3 := (wSubModU_runs (gReg hU 33) (gReg hU 21) (gReg hU 20) (gReg hU 6)
      w (coinPos + chunkBits p) r2).monoSB (S₂ := 40 * B5)
    (by rw [h2C.rP_eq]
        have h1 : r2 (uL (gReg hU 21)) + r2 (uL (gReg hU 20)) + 2 * p + 1 ≤ 4 * (p + 2) := by omega
        have h2 := Nat.pow_le_pow_left h1 2
        exact le_trans (by nlinarith only [h2]) hS_S)
    (max_le h2K (by rw [h2C.rP_eq]; nlinarith only [hpK, h2W_lt]))
  refine WRuns.seq_sub s3 (by omega) fun r3 hr3 h3K => ?_
  have h3C := gridConsts_updReg h2C hr3
  have h3_33 : r3 (uL (gReg hU 33)) = (wZ - vZ).val := by
    rw [userUpd_self hr3, h2W, h2V, h2C.rP_eq,
      ← zmod_val_sub_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h3_22 : r3 (uL (gReg hU 22)) = cFin.val := by
    rw [userUpd_val_ne (u := gReg hU 22) hr3 gReg_val_ne, h2_22]
  have h3_33_lt : r3 (uL (gReg hU 33)) < p := by rw [h3_33]; exact ZMod.val_lt _
  have h3_22_lt : r3 (uL (gReg hU 22)) < p := by rw [h3_22]; exact cFin.isLt
  have s4 := (wMulModU_runs (gReg hU 33) (gReg hU 22) (gReg hU 33) (gReg hU 6)
      w (coinPos + chunkBits p) r3).monoSB (S₂ := 20 * B5)
    (by rw [h3C.rP_eq]
        have hm := Nat.mul_le_mul (le_of_lt h3_22_lt) (le_of_lt h3_33_lt)
        have h1 : r3 (uL (gReg hU 22)) * r3 (uL (gReg hU 33)) + r3 (uL (gReg hU 22)) +
            r3 (uL (gReg hU 33)) + p + 1 ≤ (p + 2) ^ 2 := by nlinarith only [h3_22_lt, h3_33_lt, hm]
        have h2 := Nat.pow_le_pow_left h1 2
        have he : ((p + 2) ^ 2) ^ 2 = (p + 2) ^ 4 := by ring
        exact le_trans (by omega) hS_P4)
    (max_le h3K (by nlinarith only [hpK, Nat.mul_le_mul (le_of_lt h3_22_lt) (le_of_lt h3_33_lt)]))
  refine WRuns.seq_sub s4 (by omega) fun r4 hr4 h4K => ?_
  have h4C := gridConsts_updReg h3C hr4
  have h4_33 : r4 (uL (gReg hU 33)) = (τ * (wZ - vZ)).val := by
    rw [userUpd_self hr4, h3_22, h3_33, h3C.rP_eq, ← hτ_val,
      ← zmod_val_mul_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h4_20 : r4 (uL (gReg hU 20)) = vZ.val := by
    rw [userUpd_val_ne (u := gReg hU 20) hr4 gReg_val_ne,
      userUpd_val_ne (u := gReg hU 20) hr3 gReg_val_ne, h2V]
  have h4_33_lt : r4 (uL (gReg hU 33)) < p := by rw [h4_33]; exact ZMod.val_lt _
  have h4_20_lt : r4 (uL (gReg hU 20)) < p := by rw [h4_20]; exact ZMod.val_lt _
  have s5 := (wAddModU_runs (gReg hU 17) (gReg hU 20) (gReg hU 33) (gReg hU 6)
      w (coinPos + chunkBits p) r4).monoSB (S₂ := 40 * B5)
    (by rw [h4C.rP_eq]
        have h1 : r4 (uL (gReg hU 20)) + r4 (uL (gReg hU 33)) + p + 1 ≤ 4 * (p + 2) := by omega
        have h2 := Nat.pow_le_pow_left h1 2
        exact le_trans (by nlinarith only [h2]) hS_S)
    (max_le h4K (by nlinarith only [hpK, h4_20_lt, h4_33_lt]))
  refine WRuns.seq_sub s5 (by omega) fun r5 hr5 h5K => ?_
  have h5C := gridConsts_updReg h4C hr5
  have h5_chain : ∀ {u : Fin U}, u.val ∈ ([11, 24, 15, 16, 19, 22] : List ℕ) →
      r5 (uL u) = r2 (uL u) := fun {u} hu => by
    have hne33 : u.val ≠ 33 := fun h => by simp [h] at hu
    have hne17 : u.val ≠ 17 := fun h => by simp [h] at hu
    rw [userUpd_val_ne hr5 hne17, userUpd_val_ne hr4 hne33, userUpd_val_ne hr3 hne33]
  have h5R : r5 (uL (gReg hU 17)) = (vZ + τ * (wZ - vZ)).val := by
    rw [userUpd_self hr5, h4_20, h4_33, h4C.rP_eq,
      ← zmod_val_add_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h5MC : r5 (uL (gReg hU 8)) = D + 1 := by rw [h5C.rMC_eq, hD]
  have hNod3 : ([gReg hU 18, gReg hU 22, gReg hU 24, gReg hU 8, gReg hU 7, gReg hU 6,
      gReg hU 11, gReg hU 34, gReg hU 35, gReg hU 36, gReg hU 37, gReg hU 38] :
      List (Fin U)).Nodup := by simp [Fin.ext_iff]
  have s6 := (wEvalPolyAtU_runs hNod3 w (coinPos + chunkBits p) msgBase D p cFin.val m r5
    (by rw [h5_chain (u := gReg hU 22) (by simp), h2_22])
    (by rw [h5_chain (u := gReg hU 24) (by simp), h2_chain (u := gReg hU 24) (by simp), hMB])
    h5MC h5C.rBP_eq h5C.rP_eq (by rw [h5_chain (u := gReg hU 11) (by simp), h2Ip])
    cFin.isLt hmb1 hmsgEndW (by omega) hmsgBits).monoSB (S₂ := 750 * B5) (by
      have hst := evalPoly_steps_le hp2 hDle (wlen := w.length) (msgBase := msgBase) (by omega)
      refine le_trans ?_ hS_P5; rw [← hwlen]; exact hst)
    (max_le h5K (max_le (by nlinarith only [hpK]) (hwlen ▸ hwK)))
  refine WRuns.seq_sub s6 (by omega) fun r6 ⟨h6Cl, h6Ip, h6oth⟩ h6K => ?_
  have h6C : GridConsts hU n c C off B T p r6 :=
    h5C.of_agree fun k hk _ => h6oth k (by simp [Fin.ext_iff]; omega)
  have h6RP : r6 (uL (gReg hU 15)) = rpVal := by
    rw [h6oth _ (by simp [Fin.ext_iff]), h5_chain (u := gReg hU 15) (by simp),
      h2_chain (u := gReg hU 15) (by simp), hRP]
  have h6Acc : r6 (uL (gReg hU 16)) = accVal := by
    rw [h6oth _ (by simp [Fin.ext_iff]), h5_chain (u := gReg hU 16) (by simp),
      h2_chain (u := gReg hU 16) (by simp), hAcc]
  have h6R : r6 (uL (gReg hU 17)) = (vZ + τ * (wZ - vZ)).val := by
    rw [h6oth _ (by simp [Fin.ext_iff]), h5R]
  have h6L : r6 (uL (gReg hU 19)) = tV := by
    rw [h6oth _ (by simp [Fin.ext_iff]), h5_chain (u := gReg hU 19) (by simp),
      h2_chain (u := gReg hU 19) (by simp), hL]
  have h6Cl' : r6 (uL (gReg hU 18)) = (q.eval τ).val := by rw [h6Cl]; rfl
  exact (wAddU_runs (gReg hU 15) (gReg hU 15) (gReg hU 12) w ipEnd r6).mono
    (fun r7 hr7 => ⟨gridConsts_updReg h6C hr7,
      by rw [userUpd_val_ne (u := gReg hU 11) hr7 gReg_val_ne, h6Ip],
      by rw [userUpd_self hr7, h6RP, h6C.rStride_eq, hStride],
      by rw [userUpd_val_ne (u := gReg hU 16) hr7 gReg_val_ne, h6Acc],
      by rw [userUpd_val_ne (u := gReg hU 17) hr7 gReg_val_ne, h6R],
      by rw [userUpd_val_ne (u := gReg hU 18) hr7 gReg_val_ne, h6Cl'],
      by rw [userUpd_val_ne (u := gReg hU 19) hr7 gReg_val_ne, h6L]⟩)
    (by rw [h6RP, h6C.rStride_eq, hStride]
        have hstep : 14 * (rpVal + stride) + 14 ≤ 10 * B5 := by nlinarith only [hS_lin, hrpNext]
        omega)
    (max_le h6K (by rw [h6RP, h6C.rStride_eq, hStride]; omega))

/-- Operational semantics and resource specification of `gridLineRoundProg`. -/
theorem gridLineRoundProg_runs (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U)
    {L : Word → Bool} {gridOf : (x : Word) → AltGridMachine 1 (spec.sizeExpr.eval x.length)}
    {subSteps subPeak : ℕ → ℕ} (hValid : spec.Valid L gridOf subSteps subPeak)
    {x : Word} {R_tot C c off T p t : ℕ} [Fact (Nat.Prime p)]
    (hBp : spec.sizeExpr.eval x.length ≤ p) (hcC : c < C)
    (MS : Fin R_tot → Fin (p ^ (C * (2 * (spec.sizeExpr.eval x.length - 1) + 1))))
    (CS : Fin R_tot → Fin (p ^ (C * 1)))
    (rIdx : Fin R_tot) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    (acc : Bool) (rZ vZ wZ claim : ZMod p)
    (hC : GridConsts (by omega : 39 ≤ U) x.length c C off (spec.sizeExpr.eval x.length) T p regs)
    (hIp : regs (uL (gReg (by omega) 11)) = ip)
    (hRP : regs (uL (gReg (by omega) 15)) =
      (2 * x.length + 3) + rIdx.val * (C * (2 * (spec.sizeExpr.eval x.length - 1) + 2) * chunkBits p))
    (hAcc : regs (uL (gReg (by omega) 16)) = if acc then 1 else 0)
    (hR : regs (uL (gReg (by omega) 17)) = rZ.val)
    (hCl : regs (uL (gReg (by omega) 18)) = claim.val)
    (hL : regs (uL (gReg (by omega) 19)) = t)
    (hV : regs (uL (gReg (by omega) 20)) = vZ.val)
    (hW : regs (uL (gReg (by omega) 21)) = wZ.val) :
    let hU39 : 39 ≤ U := by omega
    let B := spec.sizeExpr.eval x.length
    let D := 2 * (B - 1)
    let stride := C * (D + 2) * chunkBits p
    let w := encInputPrefix x ++ encIPTranscript R_tot p (C * (D + 1)) p (C * 1) MS CS
    let msgBase := (2 * x.length + 3) + rIdx.val * stride + c * (D + 1) * chunkBits p
    let m := extractCopyFin (Fact.out : Nat.Prime p).pos C c hcC (MS rIdx)
    let cFin : Fin p := (extractCopyFin (Fact.out : Nat.Prime p).pos C c hcC (CS rIdx)).cast (pow_one p)
    let q := decodePoly p D (radixToFL93Msg p D m)
    let τ := coinToZMod cFin
    let wand := wiringAnd p (gridOf x) t (fun _ => rZ) (fun _ => vZ) (fun _ => wZ)
    let wor := wiringOr p (gridOf x) t (fun _ => rZ) (fun _ => vZ) (fun _ => wZ)
    let ipEnd := msgBase + (D + 1) * chunkBits p
    ip ≤ w.length + 1 →
    let K := max (maxRegVal regs)
      (max (p * (p + 1) + 2 * p + 4) (max (w.length + 2) (subPeak x.length + 2 * x.length + 2)))
    WRuns (gridLineRoundProg spec hU) w ip regs true ipEnd
      (fun r' =>
        GridConsts hU39 x.length c C off B T p r' ∧
        r' (uL (gReg hU39 11)) = ipEnd ∧
        r' (uL (gReg hU39 15)) = (2 * x.length + 3) + (rIdx.val + 1) * stride ∧
        r' (uL (gReg hU39 16)) =
          (if acc && decide (q.natDegree ≤ B - 1 ∧ gateComb wand wor (q.eval 0) (q.eval 1) = claim)
           then 1 else 0) ∧
        r' (uL (gReg hU39 17)) = (vZ + τ * (wZ - vZ)).val ∧
        r' (uL (gReg hU39 18)) = (q.eval τ).val ∧
        r' (uL (gReg hU39 19)) = t)
      (B * (subSteps x.length * (w.length + 2) + 7 * K) + 2000 * (p + 2) ^ 7 * (w.length + 2)) K := by
  intro hU39 B D stride w msgBase m cFin q τ wand wor ipEnd hIpLe K
  have hB1 : 1 ≤ B := hValid.size_pos x.length
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hbP_le : chunkBits p ≤ p := by unfold chunkBits; have := clog2_le_self p; omega
  have hDle : D + 1 ≤ 2 * p := by dsimp only [D]; omega
  have hwLen : w.length = 2 * x.length + 2 + R_tot * stride := by
    dsimp only [w, stride]
    rw [List.length_append, encInputPrefix_length, encIPTranscript_length]
    have h1 : C * (D + 1) * chunkBits p + C * 1 * chunkBits p = C * (D + 2) * chunkBits p := by ring
    rw [h1]
  have hrNext_le : (2 * x.length + 3) + (rIdx.val + 1) * stride ≤ w.length + 1 := by
    rw [hwLen]
    have hle := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt rIdx.isLt)
    rw [Nat.succ_eq_add_one] at hle; omega
  have hmsgEnd_le : msgBase + (D + 1) * chunkBits p ≤ w.length + 1 := by
    have h1 : (c + 1) * (D + 1) ≤ C * (D + 1) := Nat.mul_le_mul_right _ hcC
    have h2 : (c + 1) * (D + 1) * chunkBits p ≤ stride := by
      dsimp only [stride]; exact Nat.mul_le_mul_right _ (le_trans h1 (Nat.mul_le_mul_left C (by omega)))
    have h3 : msgBase + (D + 1) * chunkBits p =
        (2 * x.length + 3) + rIdx.val * stride + (c + 1) * (D + 1) * chunkBits p := by
      dsimp only [msgBase]; ring
    have h4 : (2 * x.length + 3) + (rIdx.val + 1) * stride =
        (2 * x.length + 3) + rIdx.val * stride + stride := by ring
    omega
  let coinPos := (2 * x.length + 3) + rIdx.val * stride + (C * (D + 1) + c) * chunkBits p
  have hcoinEnd : coinPos + chunkBits p ≤ w.length + 1 := by
    have h1 : C * (D + 1) + c + 1 ≤ C * (D + 2) := by
      have : C * (D + 2) = C * (D + 1) + C := by ring
      omega
    have h2 : (C * (D + 1) + c + 1) * chunkBits p ≤ stride := by
      dsimp only [stride]; exact Nat.mul_le_mul_right _ h1
    have h3 : coinPos + chunkBits p =
        (2 * x.length + 3) + rIdx.val * stride + (C * (D + 1) + c + 1) * chunkBits p := by
      dsimp only [coinPos]; ring
    have h4 : (2 * x.length + 3) + (rIdx.val + 1) * stride =
        (2 * x.length + 3) + rIdx.val * stride + stride := by ring
    omega
  set wlen := w.length with hwlen_def
  set rpVal := (2 * x.length + 3) + rIdx.val * stride with hrpVal_def
  set B5 := (p + 2) ^ 5 * (wlen + 2) with hB5_def
  have hp2_4 : 4 ≤ p + 2 := by omega
  have hp5_32 : 32 ≤ (p + 2) ^ 5 := by have := Nat.pow_le_pow_left hp2_4 5; omega
  have hB5_pos : 32 ≤ B5 := by nlinarith only [hp5_32, hB5_def]
  have hp2_sq16 : 16 ≤ (p + 2) ^ 2 := by nlinarith only [hp2]
  have h16B5_le7 : 16 * B5 ≤ (p + 2) ^ 7 * (wlen + 2) := by
    have he : (p + 2) ^ 2 * ((p + 2) ^ 5 * (wlen + 2)) = (p + 2) ^ 7 * (wlen + 2) := by ring
    have h1 := Nat.mul_le_mul_right B5 hp2_sq16
    rw [hB5_def] at h1 ⊢; omega
  have hS_lin : 14 * (wlen + 1) + 14 ≤ 10 * B5 := by
    have h1 := Nat.mul_le_mul_right (wlen + 2) hp5_32; rw [← hB5_def] at h1; omega
  have hS_P5 : 750 * (p + 2) ^ 5 * (wlen + 2) ≤ 750 * B5 := by rw [hB5_def]; nlinarith only [hp5_32]
  have hS_P4 : 50 * (p + 2) ^ 4 + 25 ≤ 20 * B5 := by
    have h1 : 4 * (p + 2) ^ 4 ≤ (p + 2) ^ 5 := by
      rw [show (p + 2) ^ 5 = (p + 2) * (p + 2) ^ 4 by ring]; exact Nat.mul_le_mul_right _ hp2_4
    have h2 : (p + 2) ^ 5 ≤ B5 := by rw [hB5_def]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hS_S : 120 * (4 * (p + 2)) ^ 2 + 80 ≤ 40 * B5 := by
    have h2 : 64 ≤ (p + 2) ^ 3 := by have := Nat.pow_le_pow_left hp2_4 3; omega
    have hm := Nat.mul_le_mul_right ((p + 2) ^ 2) h2
    have h3 : 64 * (p + 2) ^ 2 ≤ (p + 2) ^ 5 := by
      have : (p + 2) ^ 3 * (p + 2) ^ 2 = (p + 2) ^ 5 := by ring
      omega
    have h4 : (p + 2) ^ 5 ≤ B5 := by rw [hB5_def]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h120 : 120 * (4 * (p + 2)) ^ 2 = 30 * (64 * (p + 2) ^ 2) := by ring
    omega
  have hS_eq : 32 * p + 25 ≤ 10 * B5 := by
    have hp4 : 256 ≤ (p + 2) ^ 4 := by have := Nat.pow_le_pow_left hp2_4 4; omega
    have hm := Nat.mul_le_mul_right (p + 2) hp4
    have he : (p + 2) ^ 4 * (p + 2) = (p + 2) ^ 5 := by ring
    have h4 : (p + 2) ^ 5 ≤ B5 := by rw [hB5_def]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hS_RC : 40 * (msgBase + (D + 1) * chunkBits p + coinPos + chunkBits p + 2) * (cFin.val + 2) +
      50 ≤ 100 * B5 := by
    have h1 : msgBase + (D + 1) * chunkBits p + coinPos + chunkBits p + 2 ≤ 2 * (wlen + 2) := by omega
    have h2 : cFin.val + 2 ≤ p + 2 := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : p + 2 ≤ (p + 2) ^ 5 := Nat.le_self_pow (by decide : 5 ≠ 0) (p + 2)
    have h5 := Nat.mul_le_mul_left (wlen + 2) h4
    rw [hB5_def]; nlinarith only [h3, h5, hp5_32]
  have hS_chk : (D + 1) * (100 * (wlen + p + 4) * (p + 2) + 20 * (B - 1 + D + 2) + 120) +
      30 * (msgBase + 2) ≤ 500 * B5 := by
    have h1 : wlen + p + 4 ≤ (p + 2) * (wlen + 2) := by nlinarith only [hp2]
    have h2 : 100 * (wlen + p + 4) * (p + 2) ≤ 100 * (p + 2) ^ 2 * (wlen + 2) := by
      have hm := Nat.mul_le_mul_right (p + 2) h1; nlinarith only [hm]
    have h3 : 20 * (B - 1 + D + 2) + 120 ≤ 100 * (p + 2) ^ 2 * (wlen + 2) := by
      have h60 : 20 * (B - 1 + D + 2) ≤ 60 * (p + 2) := by dsimp only [D]; omega
      nlinarith only [h60, hp2_sq16]
    have h4 : (D + 1) * (100 * (wlen + p + 4) * (p + 2) + 20 * (B - 1 + D + 2) + 120) ≤
        400 * (p + 2) ^ 3 * (wlen + 2) := by
      have ha : D + 1 ≤ 2 * (p + 2) := by omega
      have hb : 100 * (wlen + p + 4) * (p + 2) + 20 * (B - 1 + D + 2) + 120 ≤
          200 * (p + 2) ^ 2 * (wlen + 2) := by nlinarith only [h2, h3]
      have hm := Nat.mul_le_mul ha hb
      have he : 2 * (p + 2) * (200 * (p + 2) ^ 2 * (wlen + 2)) = 400 * (p + 2) ^ 3 * (wlen + 2) := by
        ring
      nlinarith only [hm, he]
    have h35 : (p + 2) ^ 3 ≤ (p + 2) ^ 5 := by
      have hp3 : 1 ≤ (p + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
      have he : (p + 2) ^ 2 * (p + 2) ^ 3 = (p + 2) ^ 5 := by ring
      have hm := Nat.mul_le_mul_right ((p + 2) ^ 3) hp2_sq16
      omega
    have h5 : 400 * (p + 2) ^ 3 * (wlen + 2) ≤ 400 * B5 := by
      have hm := Nat.mul_le_mul_right (wlen + 2) h35
      rw [hB5_def]; nlinarith only [hm]
    have h6 : 30 * (msgBase + 2) ≤ 60 * (wlen + 2) := by omega
    have h7 : 60 * (wlen + 2) ≤ 100 * B5 := by
      have hm := Nat.mul_le_mul_right (wlen + 2) hp5_32
      rw [← hB5_def] at hm; nlinarith only [hm]
    nlinarith only [h4, h5, h6, h7]
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  have hpK : p * (p + 1) + 2 * p + 4 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hwK : wlen + 2 ≤ K :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hSPK : subPeak x.length + 2 * x.length + 2 ≤ K :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  set B7 := B * (subSteps x.length * (wlen + 2) + 7 * K) + 2000 * (p + 2) ^ 7 * (wlen + 2) with hB7_def
  have hLoopB : B * (subSteps x.length * (wlen + 2) + 700 * (p + 2) ^ 6 + 7 * K + 15) + 7 * B + 7 ≤
      B * (subSteps x.length * (wlen + 2) + 7 * K) + 800 * (p + 2) ^ 7 * (wlen + 2) := by
    have h1 : B * (subSteps x.length * (wlen + 2) + 700 * (p + 2) ^ 6 + 7 * K + 15) + 7 * B + 7 =
        B * (subSteps x.length * (wlen + 2) + 7 * K) + B * (700 * (p + 2) ^ 6 + 22) + 7 := by ring
    have h2 : B * (700 * (p + 2) ^ 6 + 22) ≤ (p + 2) * (701 * (p + 2) ^ 6) := by
      have hp6_22 : 22 ≤ (p + 2) ^ 6 := by
        have := Nat.pow_le_pow_left hp2_4 6; omega
      exact Nat.mul_le_mul (by omega) (by omega)
    have h3 : (p + 2) * (701 * (p + 2) ^ 6) = 701 * (p + 2) ^ 7 := by ring
    have h4 : 701 * (p + 2) ^ 7 + 7 ≤ 800 * (p + 2) ^ 7 * (wlen + 2) := by
      have hp7 : 1000 ≤ (p + 2) ^ 7 := by
        have := Nat.pow_le_pow_left hp2_4 7; omega
      have hwl : 1 ≤ wlen + 2 := by omega
      nlinarith only [hp7, hwl]
    omega
  set S_loop := B * (subSteps x.length * (wlen + 2) + 7 * K) + 800 * (p + 2) ^ 7 * (wlen + 2) with hS_loop_def
  unfold gridLineRoundProg; dsimp only
  have s1 := (wAddU_runs (gReg hU39 24) (gReg hU39 15) (gReg hU39 13) w ip regs).monoSB (S₂ := 10 * B5)
    (by rw [hRP, hC.rMsgOff_eq]; change 14 * msgBase + 14 ≤ 10 * B5
        have : msgBase ≤ wlen + 1 := by omega
        nlinarith only [hS_lin, this])
    (max_le hK0 (by rw [hRP, hC.rMsgOff_eq]; change msgBase ≤ K; omega))
  refine WRuns.seq_step s1 (S₂ := 3510 * B5 + S_loop) (fun r1 hr1 h1K => ?_)
    (by
      have hRem : 3520 * B5 ≤ 220 * (p + 2) ^ 7 * (wlen + 2) := by
        rw [Nat.mul_assoc]; nlinarith only [h16B5_le7]
      have h1020 : 220 * (p + 2) ^ 7 * (wlen + 2) + 800 * (p + 2) ^ 7 * (wlen + 2) ≤
          2000 * (p + 2) ^ 7 * (wlen + 2) := by
        calc 220 * (p + 2) ^ 7 * (wlen + 2) + 800 * (p + 2) ^ 7 * (wlen + 2)
            = 1020 * (p + 2) ^ 7 * (wlen + 2) := by ring
          _ ≤ 2000 * (p + 2) ^ 7 * (wlen + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      dsimp only [S_loop]; omega)
  have h1C := gridConsts_updReg hC hr1
  have h1MB : r1 (uL (gReg hU39 24)) = msgBase := by rw [userUpd_self hr1, hRP, hC.rMsgOff_eq]
  have h1MC : r1 (uL (gReg hU39 8)) = D + 1 := h1C.rMC_eq
  have h1_chain : ∀ k (hk : k < 39), k ∈ ([11, 15, 16, 17, 18, 19, 20, 21] : List ℕ) →
      r1 (uL (gReg hU39 k hk)) = regs (uL (gReg hU39 k hk)) := fun k hk hu =>
    userUpd_val_ne hr1 (fun h => by dsimp only [gReg] at h; simp [h] at hu)
  have hNodChk : ([gReg hU39 32, gReg hU39 9, gReg hU39 24, gReg hU39 8, gReg hU39 7, gReg hU39 11,
      gReg hU39 34, gReg hU39 36, gReg hU39 37] : List (Fin U)).Nodup := by simp [Fin.ext_iff]
  have s2 := (wCheckDegPolyU_runs hNodChk w ip msgBase D (B - 1) p m r1
    h1C.rDeg_eq h1MB h1MC h1C.rBP_eq (by rw [h1_chain 11 (by decide) (by decide), hIp])
    (by omega) (by omega) hIpLe
    (fun j k hk => transcript_msg_bits hp_pos hcC MS CS rIdx j k hk)).monoSB
    (S₂ := 500 * B5) (by rw [← hwlen_def]; exact hS_chk)
    (max_le h1K (max_le (by nlinarith only [hpK]) (by omega)))
  refine WRuns.seq_step s2 (S₂ := 3010 * B5 + S_loop) (fun r2 ⟨h2_32, h2Ip, h2oth⟩ h2K => ?_) (by omega)
  have h2C : GridConsts hU39 x.length c C off B T p r2 :=
    h1C.of_agree fun k hk _ => h2oth k (by simp [Fin.ext_iff]; omega)
  have h2_24 : r2 (uL (gReg hU39 24)) = msgBase :=
    (h2oth _ (by simp [Fin.ext_iff])).trans h1MB
  have h2_chain : ∀ k (hk : k < 39), k ∈ ([15, 16, 17, 18, 19, 20, 21] : List ℕ) →
      r2 (uL (gReg hU39 k hk)) = regs (uL (gReg hU39 k hk)) := fun k hk hu =>
    (h2oth _ (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, gReg_val] at hm
      rcases hm with h | h | h | h | h <;> simp [h] at hu)).trans
      (h1_chain k hk (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; exact Or.inr hu))
  have h2Acc : r2 (uL (gReg hU39 16)) = if acc then 1 else 0 :=
    (h2_chain 16 (by decide) (by decide)).trans hAcc
  have s3 := (wIfZeroU_runs (gReg hU39 32) (wConstU (gReg hU39 16) 0) .skip w ipEnd r2
    (ok' := true) (ip' := ipEnd)
    (P := fun r3 => GridConsts hU39 x.length c C off B T p r3 ∧ r3 (uL (gReg hU39 11)) = ipEnd ∧
      r3 (uL (gReg hU39 24)) = msgBase ∧ r3 (uL (gReg hU39 15)) = rpVal ∧
      r3 (uL (gReg hU39 16)) = (if acc && decide (q.natDegree ≤ B - 1) then 1 else 0) ∧
      r3 (uL (gReg hU39 17)) = rZ.val ∧ r3 (uL (gReg hU39 18)) = claim.val ∧
      r3 (uL (gReg hU39 19)) = t ∧ r3 (uL (gReg hU39 20)) = vZ.val ∧ r3 (uL (gReg hU39 21)) = wZ.val)
    (S_br := 2) h2K
    (fun hz r3 hr3 h3K => by
      have hnd : ¬ (q.natDegree ≤ B - 1) := by
        rw [h2_32] at hz
        dsimp only [q]
        by_cases hd : (decodePoly p D (radixToFL93Msg p D m)).natDegree ≤ B - 1
        · simp [hd] at hz
        · exact hd
      exact (wConstU_runs (gReg hU39 16) 0 w ipEnd r3).mono
        (fun r4 hr4 => ⟨gridConsts_updReg (h2C.of_agree fun k _ _ => hr3 k) hr4,
          by rw [userUpd_val_ne (u := gReg hU39 11) hr4 gReg_val_ne, hr3, h2Ip],
          by rw [userUpd_val_ne (u := gReg hU39 24) hr4 gReg_val_ne, hr3, h2_24],
          by rw [userUpd_val_ne (u := gReg hU39 15) hr4 gReg_val_ne, hr3,
              (h2_chain 15 (by decide) (by decide)).trans hRP],
          by rw [userUpd_self hr4, decide_eq_false hnd, Bool.and_false]; rfl,
          by rw [userUpd_val_ne (u := gReg hU39 17) hr4 gReg_val_ne, hr3,
              h2_chain 17 (by decide) (by decide), hR],
          by rw [userUpd_val_ne (u := gReg hU39 18) hr4 gReg_val_ne, hr3,
              h2_chain 18 (by decide) (by decide), hCl],
          by rw [userUpd_val_ne (u := gReg hU39 19) hr4 gReg_val_ne, hr3,
              h2_chain 19 (by decide) (by decide), hL],
          by rw [userUpd_val_ne (u := gReg hU39 20) hr4 gReg_val_ne, hr3,
              h2_chain 20 (by decide) (by decide), hV],
          by rw [userUpd_val_ne (u := gReg hU39 21) hr4 gReg_val_ne, hr3,
              h2_chain 21 (by decide) (by decide), hW]⟩)
        (by omega) (max_le h3K (by omega)))
    (fun hnz r3 hr3 h3K => by
      have hd : q.natDegree ≤ B - 1 := by
        rw [h2_32] at hnz
        dsimp only [q]
        by_cases hd' : (decodePoly p D (radixToFL93Msg p D m)).natDegree ≤ B - 1
        · exact hd'
        · simp [hd'] at hnz
      refine ⟨rfl, fun _ => rfl, fun _ => ⟨h2C.of_agree fun k _ _ => hr3 k,
        (hr3 _).trans h2Ip, (hr3 _).trans h2_24,
        (hr3 _).trans ((h2_chain 15 (by decide) (by decide)).trans hRP),
        by dsimp only [WProg.eval]; rw [hr3, h2Acc, decide_eq_true hd, Bool.and_true],
        (hr3 _).trans ((h2_chain 17 (by decide) (by decide)).trans hR),
        (hr3 _).trans ((h2_chain 18 (by decide) (by decide)).trans hCl),
        (hr3 _).trans ((h2_chain 19 (by decide) (by decide)).trans hL),
        (hr3 _).trans ((h2_chain 20 (by decide) (by decide)).trans hV),
        (hr3 _).trans ((h2_chain 21 (by decide) (by decide)).trans hW)⟩,
        by simp [WProg.eval], by dsimp only [WProg.eval]; exact h3K⟩)).monoSB (S₂ := 20)
    (by rw [h2_32]; split_ifs <;> omega) le_rfl
  refine WRuns.seq_step s3 (S₂ := 3005 * B5 + S_loop)
    (fun r3 ⟨h3C, h3Ip, h3MB, h3RP, h3Acc, h3R, h3Cl, h3L, h3V, h3W⟩ h3K => ?_)
    (by nlinarith only [hB5_pos])
  have s4 := (wConstU_runs (gReg hU39 28) 0 w ipEnd r3).monoSB le_rfl (max_le h3K (by omega))
  refine WRuns.seq_step s4 (S₂ := 3003 * B5 + S_loop) (fun r4 hr4 h4K => ?_) (by nlinarith only [hB5_pos])
  have s5 := (wConstU_runs (gReg hU39 29) 0 w ipEnd r4).monoSB le_rfl (max_le h4K (by omega))
  refine WRuns.seq_step s5 (S₂ := 3000 * B5 + S_loop) (fun r5 hr5 h5K => ?_) (by nlinarith only [hB5_pos])
  have h5C := gridConsts_updReg (gridConsts_updReg h3C hr4) hr5
  have h5_28 : r5 (uL (gReg hU39 28)) = 0 := by
    rw [userUpd_val_ne (u := gReg hU39 28) hr5 gReg_val_ne, userUpd_self hr4]
  have h5_29 : r5 (uL (gReg hU39 29)) = 0 := userUpd_self hr5
  have h5_chain : ∀ k (hk : k < 39), k ∈ ([11, 24, 15, 16, 17, 18, 19, 20, 21] : List ℕ) →
      r5 (uL (gReg hU39 k hk)) = r3 (uL (gReg hU39 k hk)) := fun k hk hu => by
    have hne28 : (gReg hU39 k hk).val ≠ 28 := fun h => by dsimp only [gReg] at h; simp [h] at hu
    have hne29 : (gReg hU39 k hk).val ≠ 29 := fun h => by dsimp only [gReg] at h; simp [h] at hu
    rw [userUpd_val_ne hr5 hne29, userUpd_val_ne hr4 hne28]
  have sLoop := gridLine_loop_runs spec hU hValid hBp _ hwlen_def r5 (acc && decide (q.natDegree ≤ B - 1))
    rZ vZ wZ claim h5C h5_28 h5_29
    (by rw [h5_chain 11 (by decide) (by decide), h3Ip])
    (by rw [h5_chain 24 (by decide) (by decide), h3MB])
    (by rw [h5_chain 15 (by decide) (by decide), h3RP])
    (by rw [h5_chain 16 (by decide) (by decide), h3Acc])
    (by rw [h5_chain 17 (by decide) (by decide), h3R])
    (by rw [h5_chain 18 (by decide) (by decide), h3Cl])
    (by rw [h5_chain 19 (by decide) (by decide), h3L])
    (by rw [h5_chain 20 (by decide) (by decide), h3V])
    (by rw [h5_chain 21 (by decide) (by decide), h3W])
    (by omega) h5K hpK hSPK hLoopB
  refine WRuns.seq_step (sLoop.monoSB (S₂ := S_loop) (by dsimp only [S_loop]; rfl) le_rfl)
    (S₂ := 3000 * B5) (fun r6 ⟨h6C, h6_28, h6_29, h6Ip, h6MB, h6RP, h6Acc, h6R, h6Cl, h6L, h6V, h6W⟩ h6K => ?_)
    (by omega)
  have sGate := gridLine_gate_runs hU39 hDle rfl w hwlen_def m r6
    (acc && decide (q.natDegree ≤ B - 1)) wand wor claim rZ.val t vZ.val wZ.val h6C
    h6_28 h6_29 h6Ip h6MB h6RP h6Acc h6Cl h6R h6L h6V h6W
    (by omega) hmsgEnd_le (fun j k hk => transcript_msg_bits hp_pos hcC MS CS rIdx j k hk)
    h6K hpK hwK hB5_pos hS_P5 hS_P4 hS_S hS_eq
  have sGateCoin :
      WRuns _ w ipEnd r6 true ipEnd
        (fun r8 =>
          GridConsts hU39 x.length c C off B T p r8 ∧
          r8 (uL (gReg hU39 11)) = ipEnd ∧
          r8 (uL (gReg hU39 15)) = (2 * x.length + 3) + (rIdx.val + 1) * stride ∧
          r8 (uL (gReg hU39 16)) =
            (if acc && decide (q.natDegree ≤ B - 1 ∧ gateComb wand wor (q.eval 0) (q.eval 1) = claim)
             then 1 else 0) ∧
          r8 (uL (gReg hU39 17)) = (vZ + τ * (wZ - vZ)).val ∧
          r8 (uL (gReg hU39 18)) = (q.eval τ).val ∧
          r8 (uL (gReg hU39 19)) = t)
        (3000 * B5) K := WRuns.seq_step sGate (S₂ := 1000 * B5)
    (fun r7 ⟨h7C, h7Ip, h7MB, h7RP, h7Acc, h7R, h7L, h7V, h7W⟩ h7K => by
      have sCoin := gridLine_coin_runs hU39 hDle rfl rfl w hwlen_def m cFin r7
        (if (acc && decide (q.natDegree ≤ B - 1)) &&
            decide (gateComb wand wor (q.eval 0) (q.eval 1) = claim)
         then 1 else 0) t vZ wZ h7C h7Ip h7MB h7RP h7Acc h7L h7V h7W rfl
        (by omega) (by omega) hmsgEnd_le hcoinEnd
        (by rw [hrpVal_def, show (2 * x.length + 3) + rIdx.val * stride + stride =
            (2 * x.length + 3) + (rIdx.val + 1) * stride by ring]; exact hrNext_le)
        (fun j k hk => transcript_msg_bits hp_pos hcC MS CS rIdx j k hk)
        (fun k hk => transcript_coin_bits hp_pos hcC MS CS rIdx k hk)
        h7K hpK hwK hB5_pos hS_lin hS_P5 hS_P4 hS_S hS_RC
      refine sCoin.mono (fun r8 ⟨h8C, h8Ip, h8RP, h8Acc, h8R, h8Cl, h8L⟩ => ?_) le_rfl le_rfl
      refine ⟨h8C, h8Ip, by rw [h8RP, hrpVal_def]; ring, ?_, h8R, h8Cl, h8L⟩
      rw [h8Acc]
      have hbEq : ((acc && decide (q.natDegree ≤ B - 1)) &&
            decide (gateComb wand wor (q.eval 0) (q.eval 1) = claim)) =
          (acc && decide (q.natDegree ≤ B - 1 ∧
            gateComb wand wor (q.eval 0) (q.eval 1) = claim)) := by
        cases acc <;> by_cases h1 : q.natDegree ≤ B - 1 <;>
          by_cases h2 : gateComb wand wor (q.eval 0) (q.eval 1) = claim <;> simp [h1, h2]
      rw [hbEq])
    (by omega)
  exact wRuns_of_eval_eq
    (wProg_eval_seq_assoc11 w _ _ _ _ _ _ _ _ _ _ _ _ ipEnd r6).symm sGateCoin

end GridLineSemantics

/-! ## Section 2: `gridBaseCheckProg_runs` and Layer Independence -/

section GridBaseAndLayerIndep

/-- Every `UniformGridSpec`'s `stepProg` defines transitions independent of layer `t`. -/
theorem gridSpec_layer_indep (spec : UniformGridSpec) {L : Word → Bool}
    {gridOf : (x : Word) → AltGridMachine 1 (spec.sizeExpr.eval x.length)}
    {subSteps subPeak : ℕ → ℕ} (hValid : spec.Valid L gridOf subSteps subPeak)
    (x : Word) (t₁ t₂ : ℕ) :
    (gridOf x).mode t₁ = (gridOf x).mode t₂ ∧
    (gridOf x).leftNext t₁ = (gridOf x).leftNext t₂ ∧
    (gridOf x).rightNext t₁ = (gridOf x).rightNext t₂ := by
  have step_probe : ∀ (u : Fin (spec.sizeExpr.eval x.length)),
      ((gridOf x).mode t₁ (fun _ => u) = .forallMode ↔
        (gridOf x).mode t₂ (fun _ => u) = .forallMode) ∧
      (gridOf x).leftNext t₁ (fun _ => u) 0 = (gridOf x).leftNext t₂ (fun _ => u) 0 ∧
      (gridOf x).rightNext t₁ (fun _ => u) 0 = (gridOf x).rightNext t₂ (fun _ => u) 0 := by
    intro u
    let rg : Fin (7 + spec.auxRegs + 12) → ℕ := fun r =>
      if r = uL ⟨0, by omega⟩ then x.length
      else if r = uL ⟨1, by omega⟩ then 0
      else if r = uL ⟨2, by omega⟩ then u.val
      else if r = uL ⟨6, by omega⟩ then spec.sizeExpr.eval x.length
      else 0
    have huL_eq : ∀ a b : Fin (7 + spec.auxRegs),
        (uL (U := 7 + spec.auxRegs) a = uL b) ↔ a.val = b.val := fun a b =>
      ⟨fun h => congrArg Fin.val (uL_injective h), fun h => congrArg uL (Fin.ext h)⟩
    have hrun := hValid.step_runs x [] 0 u.val u.isLt rg (by simp)
      (by simp [rg])
      (by simp [rg, huL_eq])
      (by simp [rg, huL_eq])
      (by simp [rg, huL_eq])
    have hS := hrun.regs_prop rfl
    exact ⟨(hS.1 t₁).1.symm.trans (hS.1 t₂).1,
      Fin.ext ((hS.1 t₁).2.1.symm.trans (hS.1 t₂).2.1),
      Fin.ext ((hS.1 t₁).2.2.symm.trans (hS.1 t₂).2.2)⟩
  have hmode : (gridOf x).mode t₁ = (gridOf x).mode t₂ := by
    funext uv
    have huv : uv = fun _ => uv 0 := funext fun i => by rw [Fin.eq_zero i]
    rw [huv]
    have hm := (step_probe (uv 0)).1
    cases h1 : (gridOf x).mode t₁ (fun _ => uv 0) <;>
      cases h2 : (gridOf x).mode t₂ (fun _ => uv 0) <;>
      simp [h1, h2] at hm ⊢
  have hleft : (gridOf x).leftNext t₁ = (gridOf x).leftNext t₂ := by
    funext uv i
    rw [Fin.eq_zero i]
    have huv : uv = fun _ => uv 0 := funext fun j => by rw [Fin.eq_zero j]
    rw [huv]
    exact (step_probe (uv 0)).2.1
  have hright : (gridOf x).rightNext t₁ = (gridOf x).rightNext t₂ := by
    funext uv i
    rw [Fin.eq_zero i]
    have huv : uv = fun _ => uv 0 := funext fun j => by rw [Fin.eq_zero j]
    rw [huv]
    exact (step_probe (uv 0)).2.2
  exact ⟨hmode, hleft, hright⟩

/-- Layer invariance of `fl93LayerStep` for grids generated by a `UniformGridSpec`. -/
theorem fl93LayerStep_layer_indep (spec : UniformGridSpec) {L : Word → Bool}
    {gridOf : (x : Word) → AltGridMachine 1 (spec.sizeExpr.eval x.length)}
    {subSteps subPeak : ℕ → ℕ} (hValid : spec.Valid L gridOf subSteps subPeak)
    (x : Word) {p : ℕ} [NeZero p] (t₁ t₂ : ℕ) (acc : Bool) (r claim : ZMod p)
    (m0 m1 m2 : Fin (p ^ (fl93MsgDeg 1 (spec.sizeExpr.eval x.length) + 1))) (c0 c1 c2 : Fin p) :
    fl93LayerStep p (gridOf x) t₁ acc r claim m0 m1 m2 c0 c1 c2 =
      fl93LayerStep p (gridOf x) t₂ acc r claim m0 m1 m2 c0 c1 c2 := by
  obtain ⟨hm, hl, hr⟩ := gridSpec_layer_indep spec hValid x t₁ t₂
  unfold fl93LayerStep
  have hwAnd : wiringAnd p (gridOf x) t₁ = wiringAnd p (gridOf x) t₂ := by
    funext r' v' w'; simp [wiringAnd, hm, hl, hr]
  have hwOr : wiringOr p (gridOf x) t₁ = wiringOr p (gridOf x) t₂ := by
    funext r' v' w'; simp [wiringOr, hm, hl, hr]
  rw [hwAnd, hwOr]

/-- Operational semantics and resource specification of `gridBaseCheckProg`. -/
theorem gridBaseCheckProg_runs (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U)
    {L : Word → Bool} {gridOf : (x : Word) → AltGridMachine 1 (spec.sizeExpr.eval x.length)}
    {subSteps subPeak : ℕ → ℕ} (hValid : spec.Valid L gridOf subSteps subPeak)
    {x : Word} {c C off T p ip : ℕ} [Fact (Nat.Prime p)]
    (hBp : spec.sizeExpr.eval x.length ≤ p)
    (tail : List Bool) (regs : Fin (U + 12) → ℕ)
    (acc : Bool) (rZ claim : ZMod p)
    (hC : GridConsts (by omega : 39 ≤ U) x.length c C off (spec.sizeExpr.eval x.length) T p regs)
    (hIp : regs (uL (gReg (by omega) 11)) = ip)
    (hAcc : regs (uL (gReg (by omega) 16)) = if acc then 1 else 0)
    (hR : regs (uL (gReg (by omega) 17)) = rZ.val)
    (hCl : regs (uL (gReg (by omega) 18)) = claim.val)
    (hIpLe : ip ≤ (encInputPrefix x ++ tail).length + 1) :
    let hU39 : 39 ≤ U := by omega
    let B := spec.sizeExpr.eval x.length
    let w := encInputPrefix x ++ tail
    let G := gridOf x
    let K := max (maxRegVal regs)
      (max (p * (p + 1) + 2 * p + 4) (max (w.length + 2) (subPeak x.length + 2 * x.length + 2)))
    WRuns (gridBaseCheckProg spec hU) w ip regs true ip
      (fun r' =>
        GridConsts hU39 x.length c C off B T p r' ∧
        r' (uL (gReg hU39 11)) = ip ∧
        r' (uL (gReg hU39 16)) =
          (if acc && decide (layerLDE p G 0 (fun _ => rZ) = claim) then 1 else 0))
      (B * (subSteps x.length * (w.length + 2)) + 400 * (p + 2) ^ 7) K := by
  intro hU39 B w G K
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hp2_4 : 4 ≤ p + 2 := by omega
  have hp4_16 : 16 * (p + 2) ^ 4 ≤ (p + 2) ^ 6 := by
    have h1 : 16 ≤ (p + 2) ^ 2 := by nlinarith only [hp2]
    have he : (p + 2) ^ 2 * (p + 2) ^ 4 = (p + 2) ^ 6 := by ring
    have hm := Nat.mul_le_mul_right ((p + 2) ^ 4) h1
    omega
  have hp2_6 : 16 * (p + 2) ^ 2 ≤ (p + 2) ^ 4 := by
    have h1 : 16 ≤ (p + 2) ^ 2 := by nlinarith only [hp2]
    have he : (p + 2) ^ 2 * (p + 2) ^ 2 = (p + 2) ^ 4 := by ring
    have hm := Nat.mul_le_mul_right ((p + 2) ^ 2) h1
    omega
  have hp6_pos : 4096 ≤ (p + 2) ^ 6 := by
    have := Nat.pow_le_pow_left hp2_4 6; omega
  have hp7_4 : 4096 ≤ (p + 2) ^ 7 := by
    have := Nat.pow_le_pow_left hp2_4 7; omega
  have hpK : p * (p + 1) + 2 * p + 4 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hSPK : subPeak x.length + 2 * x.length + 2 ≤ K :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  have hbn : NoHighScratch 10
      (spec.leafProg.mapReg (embedGridReg spec hU) ;;
       wLagrange1U (gReg hU39 32) (gReg hU39 4) (gReg hU39 23) (gReg hU39 17) (gReg hU39 6)
         (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37) (gReg hU39 38) ;;
       wIfZeroU (gReg hU39 25) .skip
         (wAddModU (gReg hU39 30) (gReg hU39 30) (gReg hU39 32) (gReg hU39 6))) :=
    NoHighScratch.seq (embedGridReg_nhs spec hU hValid.leaf_nhs)
      (NoHighScratch.seq (wLagrange1U_nhs _ _ _ _ _ _ _ _ _ _)
        (wIfZeroU_nhs (by decide) _ (nhs_skip 10) ((wAddModU_nhs _ _ _ _).mono (by decide))))
  unfold gridBaseCheckProg; dsimp only
  have s0 := (wConstU_runs (gReg hU39 30) 0 w ip regs).monoSB le_rfl (max_le hK0 (by omega))
  refine WRuns.seq_step s0 (S₂ := B * (subSteps x.length * (w.length + 2)) + 390 * (p + 2) ^ 7)
    (fun r0 hr0 h0K => ?_) (by nlinarith only [hp7_4])
  have h0C := gridConsts_updReg hC hr0
  have h0_30 : r0 (uL (gReg hU39 30)) = 0 := userUpd_self hr0
  have h0Ip : r0 (uL (gReg hU39 11)) = ip := by
    rw [userUpd_val_ne (u := gReg hU39 11) hr0 gReg_val_ne, hIp]
  have h0Acc : r0 (uL (gReg hU39 16)) = if acc then 1 else 0 := by
    rw [userUpd_val_ne (u := gReg hU39 16) hr0 gReg_val_ne, hAcc]
  have h0R : r0 (uL (gReg hU39 17)) = rZ.val := by
    rw [userUpd_val_ne (u := gReg hU39 17) hr0 gReg_val_ne, hR]
  have h0Cl : r0 (uL (gReg hU39 18)) = claim.val := by
    rw [userUpd_val_ne (u := gReg hU39 18) hr0 gReg_val_ne, hCl]
  let fLeaf (j : ℕ) : ZMod p :=
    if hj : j < B then
      (lagrange1 p B ⟨j, hj⟩).eval rZ * (if G.leafVal (fun _ => ⟨j, hj⟩) then 1 else 0)
    else 0
  let UInv (i : ℕ) (u : Fin U → ℕ) : Prop :=
    GridConsts hU39 x.length c C off B T p (fun r => if h : r.val < U then u ⟨r.val, h⟩ else 0) ∧
    u (gReg hU39 30) = (((List.range i).map fLeaf).sum).val ∧
    u (gReg hU39 11) = ip ∧
    u (gReg hU39 16) = (if acc then 1 else 0) ∧
    u (gReg hU39 17) = rZ.val ∧
    u (gReg hU39 18) = claim.val
  have hGC_lift : ∀ (rg : Fin (U + 12) → ℕ),
      GridConsts hU39 x.length c C off B T p
        (fun r => if h : r.val < U then rg (uL ⟨r.val, h⟩) else 0) ↔
      GridConsts hU39 x.length c C off B T p rg := fun rg => by
    have heq : ∀ k : Fin U,
        (fun r : Fin (U + 12) => if h : r.val < U then rg (uL ⟨r.val, h⟩) else 0) (uL k) =
          rg (uL k) := fun k => by simp [uL, k.isLt]
    exact ⟨fun h => h.of_agree fun k _ _ => (heq k).symm, fun h => h.of_agree fun k _ _ => heq k⟩
  have hinit : UInv 0 (Function.update (r0 ∘ uL) (gReg hU39 23) 0) := by
    refine ⟨gridConsts_upd23 h0C 0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, h0_30]; simp
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, h0Ip]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, h0Acc]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, h0R]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, h0Cl]
  have hLagB : 200 * (B + 1) * (p + 2) ^ 5 + 400 ≤ 201 * (p + 2) ^ 6 := by
    have hB2 : B + 1 ≤ p + 2 := by omega
    have h1 := Nat.mul_le_mul_right ((p + 2) ^ 5) (Nat.mul_le_mul_left 200 hB2)
    have he : 200 * (p + 2) * (p + 2) ^ 5 = 200 * (p + 2) ^ 6 := by ring
    omega
  have hloop := wForLoopU_runs_pres (gReg hU39 23) (gReg hU39 4) 1 _ hbn
    (fun _ => true) (fun _ => ip) UInv
    (S_body := subSteps x.length * (w.length + 2) + 210 * (p + 2) ^ 6) (K := K) rfl h0K hinit
    (fun i cur hilt _ hcuri hcurK ⟨hcC_i, h30_i, hIp_i, hAcc_i, hR_i, hCl_i⟩ => by
      dsimp only [Function.comp_apply] at h30_i hIp_i hAcc_i hR_i hCl_i
      have hcurC : GridConsts hU39 x.length c C off B T p cur := (hGC_lift cur).mp hcC_i
      rw [h0C.rB_eq] at hilt
      have hs0 := embedGridReg_runs spec hU (hValid.leaf_runs x tail ip i hilt
        (cur ∘ embedGridReg spec hU) hIpLe
        (by dsimp only [Function.comp_apply]; rw [embedGridReg_abi0]; exact hcurC.rN_eq)
        (by dsimp only [Function.comp_apply]; rw [embedGridReg_abi1]; exact hIp_i)
        (by dsimp only [Function.comp_apply]; rw [embedGridReg_abi2]; exact hcuri)
        (by dsimp only [Function.comp_apply]; rw [embedGridReg_abi6]; exact hcurC.rB_eq))
      have s1 := hs0.monoSB le_rfl (max_le hcurK (max_le (le_trans (maxRegVal_comp_le _ _) hcurK) hSPK))
      refine WRuns.seq_step s1 (S₂ := 210 * (p + 2) ^ 6)
        (fun r1 ⟨⟨h1Lv, h1N, h1Ip, h1I, h1B⟩, h1oth⟩ h1K => ?_) (by dsimp only [w]; omega)
      dsimp only [Function.comp_apply] at h1Lv h1N h1Ip h1I h1B
      rw [embedGridReg_abi0] at h1N; rw [embedGridReg_abi1] at h1Ip
      rw [embedGridReg_abi2] at h1I; rw [embedGridReg_abi6] at h1B
      rw [embedGridReg_abi3] at h1Lv
      have h1C : GridConsts hU39 x.length c C off B T p r1 := hcurC.of_embedStep h1N h1B h1oth
      have h1_30 : r1 (uL (gReg hU39 30)) = (((List.range i).map fLeaf).sum).val := by
        rw [embedGridReg_agree h1oth 30, h30_i]
      have h1R : r1 (uL (gReg hU39 17)) = rZ.val := by
        rw [embedGridReg_agree h1oth 17, hR_i]
      have hNodLag : ([gReg hU39 32, gReg hU39 4, gReg hU39 23, gReg hU39 17, gReg hU39 6,
          gReg hU39 34, gReg hU39 35, gReg hU39 36, gReg hU39 37, gReg hU39 38] :
          List (Fin U)).Nodup := by simp [Fin.ext_iff]
      have s2 := (wLagrange1U_runs hNodLag w ip r1 h1B h1I h1R h1C.rP_eq hBp hilt
        (ZMod.val_lt _)).monoSB (S₂ := 201 * (p + 2) ^ 6) hLagB (max_le h1K hpK)
      refine WRuns.seq_step s2 (S₂ := 5 * (p + 2) ^ 6) (fun r2 ⟨h2_32, h2oth⟩ h2K => ?_) (by omega)
      have h2C : GridConsts hU39 x.length c C off B T p r2 :=
        h1C.of_agree fun k hk _ => h2oth k (by simp [Fin.ext_iff]; omega)
      have h2_chain : ∀ {u : Fin U}, u.val ∈ ([25, 30, 11, 16, 17, 18, 23] : List ℕ) →
          r2 (uL u) = r1 (uL u) := fun {u} hu =>
        h2oth u (fun hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, gReg_val] at hm
          rcases hm with h | h | h | h | h | h <;> simp [h] at hu)
      have h2_25 : r2 (uL (gReg hU39 25)) = if G.leafVal (fun _ => ⟨i, hilt⟩) then 1 else 0 := by
        rw [h2_chain (u := gReg hU39 25) (by simp), h1Lv]
      have h2_30 : r2 (uL (gReg hU39 30)) = (((List.range i).map fLeaf).sum).val := by
        rw [h2_chain (u := gReg hU39 30) (by simp), h1_30]
      have h2_32' : r2 (uL (gReg hU39 32)) = ((lagrange1 p B ⟨i, hilt⟩).eval rZ).val := by
        rw [h2_32, ZMod.natCast_zmod_val]
      have h2_30_lt : r2 (uL (gReg hU39 30)) < p := by rw [h2_30]; exact ZMod.val_lt _
      have h2_32_lt : r2 (uL (gReg hU39 32)) < p := by rw [h2_32']; exact ZMod.val_lt _
      refine (wIfZeroU_runs (gReg hU39 25) .skip
          (wAddModU (gReg hU39 30) (gReg hU39 30) (gReg hU39 32) (gReg hU39 6))
          w ip r2 (S_br := 4 * (p + 2) ^ 6) h2K (fun hz r3 hr3 h3K => ?_)
          (fun hnz r3 hr3 h3K => ?_)).monoSB (by
            have h25_le : r2 (uL (gReg hU39 25)) ≤ 1 := by rw [h2_25]; split_ifs <;> omega
            have : 7 * r2 (uL (gReg hU39 25)) + 4 * (p + 2) ^ 6 + 7 ≤ 5 * (p + 2) ^ 6 := by omega
            omega) le_rfl
      · have hlv : G.leafVal (fun _ => ⟨i, hilt⟩) = false := by
          rw [h2_25] at hz; cases h : G.leafVal (fun _ => ⟨i, hilt⟩) <;> simp [h] at hz ⊢
        refine ⟨rfl, fun _ => rfl, fun _ => ⟨⟨gridConsts_upd23 (h2C.of_agree fun k _ _ => hr3 k) (i + 1),
          by have hiLeaf : fLeaf i = 0 := by
               dsimp only [fLeaf, B]; simp only [hilt, ↓reduceDIte, hlv]; simp
             dsimp only [WProg.eval]
             rw [Function.update_of_ne gReg_ne, Function.comp_apply, hr3, h2_30,
               List.range_succ, List.map_append, List.sum_append,
               List.map_singleton, List.sum_singleton, hiLeaf, add_zero],
          by dsimp only [WProg.eval]
             rw [Function.update_of_ne gReg_ne, Function.comp_apply, hr3,
               h2_chain (u := gReg hU39 11) (by simp), h1Ip],
          by dsimp only [WProg.eval]
             rw [Function.update_of_ne gReg_ne, Function.comp_apply, hr3,
               h2_chain (u := gReg hU39 16) (by simp), embedGridReg_agree h1oth 16, hAcc_i],
          by dsimp only [WProg.eval]
             rw [Function.update_of_ne gReg_ne, Function.comp_apply, hr3,
               h2_chain (u := gReg hU39 17) (by simp), h1R],
          by dsimp only [WProg.eval]
             rw [Function.update_of_ne gReg_ne, Function.comp_apply, hr3,
               h2_chain (u := gReg hU39 18) (by simp), embedGridReg_agree h1oth 18, hCl_i]⟩,
          by dsimp only [WProg.eval]
             rw [hr3, h2_chain (u := gReg hU39 23) (by simp), h1I]⟩,
          Nat.zero_le _, h3K⟩
      · have hlv : G.leafVal (fun _ => ⟨i, hilt⟩) = true := by
          rw [h2_25] at hnz; cases h : G.leafVal (fun _ => ⟨i, hilt⟩) <;> simp [h] at hnz ⊢
        have h3C : GridConsts hU39 x.length c C off B T p r3 := h2C.of_agree fun k _ _ => hr3 k
        have h3_30 : r3 (uL (gReg hU39 30)) = (((List.range i).map fLeaf).sum).val :=
          (hr3 _).trans h2_30
        have h3_32 : r3 (uL (gReg hU39 32)) = r2 (uL (gReg hU39 32)) := hr3 _
        have hSt : 45 * (r3 (uL (gReg hU39 30)) + r3 (uL (gReg hU39 32)) + r3 (uL (gReg hU39 6)) + 1) ^ 2 +
            20 ≤ 4 * (p + 2) ^ 6 := by
          rw [h3_30, h3_32, h3C.rP_eq, ← h2_30]
          have h1 : r2 (uL (gReg hU39 30)) + r2 (uL (gReg hU39 32)) + p + 1 ≤ 3 * (p + 2) := by omega
          have h2 : (r2 (uL (gReg hU39 30)) + r2 (uL (gReg hU39 32)) + p + 1) ^ 2 ≤ 9 * (p + 2) ^ 2 := by
            have := Nat.pow_le_pow_left h1 2; nlinarith only [this]
          nlinarith only [h2, hp2_6, hp4_16, hp6_pos]
        exact (wAddModU_runs (gReg hU39 30) (gReg hU39 30) (gReg hU39 32) (gReg hU39 6) w ip r3).mono
          (fun r4 hr4 => ⟨⟨gridConsts_upd23 (gridConsts_updReg h3C hr4) (i + 1),
            by have hiLeaf : fLeaf i = (lagrange1 p B ⟨i, hilt⟩).eval rZ := by
                 dsimp only [fLeaf, B]; simp only [hilt, ↓reduceDIte, hlv, ↓reduceIte, mul_one]
               rw [Function.update_of_ne gReg_ne, Function.comp_apply, userUpd_self hr4, h3_30,
                 h3_32, h2_32', h3C.rP_eq, List.range_succ, List.map_append, List.sum_append,
                 List.map_singleton, List.sum_singleton, hiLeaf,
                 ← zmod_val_add_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 11) hr4 gReg_val_ne, hr3,
                h2_chain (u := gReg hU39 11) (by simp), h1Ip],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 16) hr4 gReg_val_ne, hr3,
                h2_chain (u := gReg hU39 16) (by simp), embedGridReg_agree h1oth 16, hAcc_i],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 17) hr4 gReg_val_ne, hr3,
                h2_chain (u := gReg hU39 17) (by simp), h1R],
            by rw [Function.update_of_ne gReg_ne, Function.comp_apply,
                userUpd_val_ne (u := gReg hU39 18) hr4 gReg_val_ne, hr3,
                h2_chain (u := gReg hU39 18) (by simp), embedGridReg_agree h1oth 18, hCl_i]⟩,
            by rw [userUpd_val_ne (u := gReg hU39 23) hr4 gReg_val_ne, hr3,
                h2_chain (u := gReg hU39 23) (by simp), h1I]⟩)
          hSt (max_le h3K (by rw [h3_30, h3_32, ← h2_30]; nlinarith only [hpK, h2_30_lt, h2_32_lt])))
  dsimp only at hloop
  rw [h0C.rB_eq, show (List.range B).all (fun _ => true) = true by simp] at hloop
  have hLDE_eq : (((List.range B).map fLeaf).sum).val = (layerLDE p G 0 (fun _ => rZ)).val := by
    rw [← fin_sum_range B fLeaf]
    dsimp only [B, G]
    rw [layerLDE_m1_zero]
    congr 1; apply Finset.sum_congr rfl; intro u _
    dsimp only [fLeaf, B, G]; simp [u.isLt, Fin.eta]
  have hLoopSB : B * (subSteps x.length * (w.length + 2) + 210 * (p + 2) ^ 6 + 3) + 7 * B + 7 ≤
      B * (subSteps x.length * (w.length + 2)) + 300 * (p + 2) ^ 7 := by
    have h1 : B * (subSteps x.length * (w.length + 2) + 210 * (p + 2) ^ 6 + 3) + 7 * B + 7 =
        B * (subSteps x.length * (w.length + 2)) + B * (210 * (p + 2) ^ 6 + 10) + 7 := by ring
    have hp6_10 : 10 ≤ (p + 2) ^ 6 := by omega
    have h2 : B * (210 * (p + 2) ^ 6 + 10) ≤ (p + 2) * (211 * (p + 2) ^ 6) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (p + 2) * (211 * (p + 2) ^ 6) = 211 * (p + 2) ^ 7 := by ring
    have hp7 : 7 ≤ (p + 2) ^ 7 := by
      have := Nat.pow_le_pow_left hp2_4 7; omega
    omega
  refine WRuns.seq_step (hloop.monoSB hLoopSB le_rfl) (S₂ := 90 * (p + 2) ^ 7)
    (fun r1 ⟨⟨hc1, h1_30, h1Ip, h1Acc, h1R, h1Cl⟩, _⟩ h1K => ?_) (by omega)
  dsimp only [Function.comp_apply] at h1_30 h1Ip h1Acc h1R h1Cl
  have h1C : GridConsts hU39 x.length c C off B T p r1 := (hGC_lift r1).mp hc1
  rw [hLDE_eq] at h1_30
  have h1_30_lt : r1 (uL (gReg hU39 30)) < p := by rw [h1_30]; exact ZMod.val_lt _
  have h1_18_lt : r1 (uL (gReg hU39 18)) < p := by rw [h1Cl]; exact ZMod.val_lt _
  refine (wIfEqU_runs (gReg hU39 30) (gReg hU39 18) .skip (wConstU (gReg hU39 16) 0) w ip r1
    (ok' := true) (ip' := ip)
    (P := fun r' =>
      GridConsts hU39 x.length c C off B T p r' ∧
      r' (uL (gReg hU39 11)) = ip ∧
      r' (uL (gReg hU39 16)) = (if acc && decide (layerLDE p G 0 (fun _ => rZ) = claim) then 1 else 0))
    (S_br := 2) h1K
    (fun heq r2 hr2 h2K => by
      have hEq : layerLDE p G 0 (fun _ => rZ) = claim := by
        rw [h1_30, h1Cl] at heq; exact ZMod.val_injective p heq
      refine ⟨rfl, fun _ => rfl, fun _ => ⟨h1C.of_agree fun k _ _ => hr2 k,
        (hr2 _).trans h1Ip,
        by dsimp only [WProg.eval]; rw [hr2, h1Acc, decide_eq_true hEq, Bool.and_true]⟩,
        by simp [WProg.eval], by dsimp only [WProg.eval]; exact h2K⟩)
    (fun hne r2 hr2 h2K => by
      have hNe : layerLDE p G 0 (fun _ => rZ) ≠ claim := fun h => hne (by rw [h1_30, h1Cl, h])
      exact (wConstU_runs (gReg hU39 16) 0 w ip r2).mono
        (fun r3 hr3 => ⟨gridConsts_updReg (h1C.of_agree fun k _ _ => hr2 k) hr3,
          by rw [userUpd_val_ne (u := gReg hU39 11) hr3 gReg_val_ne, hr2, h1Ip],
          by rw [userUpd_self hr3, decide_eq_false hNe, Bool.and_false]; rfl⟩)
        (by omega) (max_le h2K (by omega)))).mono (fun _ h => h) (by
          have hp7_4 : 4096 ≤ (p + 2) ^ 7 := by
            have := Nat.pow_le_pow_left hp2_4 7; omega
          have hple : p ≤ (p + 2) ^ 7 :=
            le_trans (by omega) (Nat.le_self_pow (by decide : 7 ≠ 0) (p + 2))
          have hacc_le : (if acc then 1 else 0) ≤ 1 := by split_ifs <;> omega
          nlinarith only [h1_30_lt, h1_18_lt, hacc_le, hple, hp7_4]) le_rfl

end GridBaseAndLayerIndep

/-! ## Section 3: Complete Verifier `gridVerifierBody` and `compileGridToClockedIP` -/

section CompileGridToClockedIP

/-- Prime modulus `ParamExpr` selecting `p ≥ max 2 (max B (15 * T * (B - 1) + 1))`. -/
def compilerPrimeExpr (spec : UniformGridSpec) : ParamExpr :=
  fl93PrimeExpr spec.sizeExpr spec.depthExpr

/-- Total user register count allocated by `compileGridToClockedIP`: satisfies `39 + spec.auxRegs ≤ U`
and leaves enough registers above bases `4, 5, 6` to evaluate `sizeExpr`, `depthExpr`, and
`compilerPrimeExpr`. -/
def compilerUserRegs (spec : UniformGridSpec) : ℕ :=
  max (39 + spec.auxRegs)
    (max (4 + spec.sizeExpr.regNeed)
      (max (5 + spec.depthExpr.regNeed) (6 + (compilerPrimeExpr spec).regNeed)))

private theorem compilerUserRegs_ge_aux (spec : UniformGridSpec) :
    39 + spec.auxRegs ≤ compilerUserRegs spec :=
  le_max_left _ _

private theorem compilerUserRegs_ge39 (spec : UniformGridSpec) :
    39 ≤ compilerUserRegs spec :=
  le_trans (by omega) (compilerUserRegs_ge_aux spec)

private theorem compilerUserRegs_ge4 (spec : UniformGridSpec) :
    4 ≤ compilerUserRegs spec :=
  le_trans (by omega) (compilerUserRegs_ge39 spec)

/-- Stage 1 of `gridSetupProg`: evaluates `sizeExpr`, `depthExpr`, `compilerPrimeExpr`, and
`chunkBits p` into registers `4..7`. -/
def gridSetupParamsProg (spec : UniformGridSpec) : WProg (compilerUserRegs spec + 12) :=
  let hU39 : 39 ≤ compilerUserRegs spec := compilerUserRegs_ge39 spec
  let h4 : 4 + spec.sizeExpr.regNeed ≤ compilerUserRegs spec := by
    dsimp [compilerUserRegs]; omega
  let h5 : 5 + spec.depthExpr.regNeed ≤ compilerUserRegs spec := by
    dsimp [compilerUserRegs]; omega
  let h6 : 6 + (compilerPrimeExpr spec).regNeed ≤ compilerUserRegs spec := by
    dsimp [compilerUserRegs]; omega
  wEvalParamExprU (gReg hU39 0) spec.sizeExpr 4 h4 ;;
  wEvalParamExprU (gReg hU39 0) spec.depthExpr 5 h5 ;;
  wEvalParamExprU (gReg hU39 0) (compilerPrimeExpr spec) 6 h6 ;;
  wClog2U (gReg hU39 7) (gReg hU39 6)

/-- Stage 2 of `gridSetupProg`: computes `rDeg = B - 1`, `rMChunks = 2 * (B - 1) + 1`, and
`rStride = C * (2 * (B - 1) + 2) * chunkBits p` into registers `9, 8, 12`. -/
def gridSetupStrideProg (spec : UniformGridSpec) : WProg (compilerUserRegs spec + 12) :=
  let hU39 : 39 ≤ compilerUserRegs spec := compilerUserRegs_ge39 spec
  wConstU (gReg hU39 30) 1 ;;
  wSubU (gReg hU39 9) (gReg hU39 4) (gReg hU39 30) ;;
  wConstU (gReg hU39 31) 2 ;;
  wMulU (gReg hU39 8) (gReg hU39 31) (gReg hU39 9) ;;
  wAddU (gReg hU39 8) (gReg hU39 8) (gReg hU39 30) ;;
  wAddU (gReg hU39 31) (gReg hU39 8) (gReg hU39 30) ;;
  wMulU (gReg hU39 12) (gReg hU39 2) (gReg hU39 31) ;;
  wMulU (gReg hU39 12) (gReg hU39 12) (gReg hU39 7)

/-- Stage 3 of `gridSetupProg`: computes `rMsgOff` (`13`) and `rCoinOff` (`14`). -/
def gridSetupOffsProg (spec : UniformGridSpec) : WProg (compilerUserRegs spec + 12) :=
  let hU39 : 39 ≤ compilerUserRegs spec := compilerUserRegs_ge39 spec
  wMulU (gReg hU39 13) (gReg hU39 1) (gReg hU39 8) ;;
  wMulU (gReg hU39 13) (gReg hU39 13) (gReg hU39 7) ;;
  wMulU (gReg hU39 14) (gReg hU39 2) (gReg hU39 8) ;;
  wAddU (gReg hU39 14) (gReg hU39 14) (gReg hU39 1) ;;
  wMulU (gReg hU39 14) (gReg hU39 14) (gReg hU39 7)

/-- Stage 4 of `gridSetupProg`: computes `rInputEnd = 2 * n + 3`, `rCurIp = 2 * n + 3`, and
`rRoundPos = 2 * n + 3 + off * stride` into registers `10, 11, 15`. -/
def gridSetupTapeProg (spec : UniformGridSpec) : WProg (compilerUserRegs spec + 12) :=
  let hU39 : 39 ≤ compilerUserRegs spec := compilerUserRegs_ge39 spec
  wConstU (gReg hU39 30) 2 ;;
  wMulU (gReg hU39 10) (gReg hU39 30) (gReg hU39 0) ;;
  wConstU (gReg hU39 30) 3 ;;
  wAddU (gReg hU39 10) (gReg hU39 10) (gReg hU39 30) ;;
  wCopyU (gReg hU39 11) (gReg hU39 10) ;;
  wMulU (gReg hU39 30) (gReg hU39 3) (gReg hU39 12) ;;
  wAddU (gReg hU39 15) (gReg hU39 10) (gReg hU39 30)

/-- Setup prefix of `gridVerifierBody`: evaluates `sizeExpr`, `depthExpr`, `compilerPrimeExpr`,
precomputes protocol strides and transcript offsets, and invokes `spec.startProg`. -/
def gridSetupProg (spec : UniformGridSpec) : WProg (compilerUserRegs spec + 12) :=
  let hU : 39 + spec.auxRegs ≤ compilerUserRegs spec := compilerUserRegs_ge_aux spec
  let hU39 : 39 ≤ compilerUserRegs spec := compilerUserRegs_ge39 spec
  gridSetupParamsProg spec ;;
  gridSetupStrideProg spec ;;
  gridSetupOffsProg spec ;;
  gridSetupTapeProg spec ;;
  spec.startProg.mapReg (embedGridReg spec hU) ;;
  wCopyU (gReg hU39 17) (gReg hU39 25) ;;
  wConstU (gReg hU39 16) 1 ;;
  wConstU (gReg hU39 18) 1

private theorem gridSetupParamsProg_wf (spec : UniformGridSpec) :
    (gridSetupParamsProg spec).WF = true := by
  unfold gridSetupParamsProg; dsimp only
  simp [WProg.WF, wEvalParamExprU_wf, wClog2U_wf]

private theorem gridSetupStrideProg_wf (spec : UniformGridSpec) :
    (gridSetupStrideProg spec).WF = true := by
  unfold gridSetupStrideProg; dsimp only
  simp [WProg.WF, wConstU_wf, wSubU_wf, wMulU_wf, wAddU_wf]

private theorem gridSetupOffsProg_wf (spec : UniformGridSpec) :
    (gridSetupOffsProg spec).WF = true := by
  unfold gridSetupOffsProg; dsimp only
  simp [WProg.WF, wMulU_wf, wAddU_wf]

private theorem gridSetupTapeProg_wf (spec : UniformGridSpec) :
    (gridSetupTapeProg spec).WF = true := by
  unfold gridSetupTapeProg; dsimp only
  simp [WProg.WF, wConstU_wf, wMulU_wf, wAddU_wf, wCopyU_wf]

/-- `gridSetupProg` is always well-formed whenever `spec.startProg.WF = true`. -/
theorem gridSetupProg_wf (spec : UniformGridSpec) (hStart : spec.startProg.WF = true) :
    (gridSetupProg spec).WF = true := by
  unfold gridSetupProg; dsimp only
  simp [WProg.WF, gridSetupParamsProg_wf, gridSetupStrideProg_wf, gridSetupOffsProg_wf,
    gridSetupTapeProg_wf, wCopyU_wf, wConstU_wf,
    WProg.mapReg_wf (embedGridReg_injective spec (compilerUserRegs_ge_aux spec)), hStart]

/-- Complete `WProg` verifier body for any `UniformGridSpec`, obeying the 4-register ABI
`(rN, rCopy, rCopies, rRoundOff)`, executing `T` Fortnow-Lund layers and the base check, and
rewinding the read-only input head back to `2 * n + 3` before halting. -/
def gridVerifierBody (spec : UniformGridSpec) : WProg (compilerUserRegs spec + 12) :=
  let hU : 39 + spec.auxRegs ≤ compilerUserRegs spec := compilerUserRegs_ge_aux spec
  let hU39 : 39 ≤ compilerUserRegs spec := compilerUserRegs_ge39 spec
  gridSetupProg spec ;;
  wForLoopU (gReg hU39 19) (gReg hU39 5) 2
    (gridSumCheckRoundProg hU39 (gReg hU39 20) ;;
     gridSumCheckRoundProg hU39 (gReg hU39 21) ;;
     gridLineRoundProg spec hU) ;;
  gridBaseCheckProg spec hU ;;
  wRewindLeftU (gReg hU39 11) ;;
  wSkipRightU (gReg hU39 10) ;;
  wIfZeroU (gReg hU39 16) .fail .skip

/-- `gridVerifierBody` is always well-formed whenever `spec.Valid` holds. -/
theorem gridVerifierBody_wf (spec : UniformGridSpec) {L : Word → Bool}
    {gridOf : (x : Word) → AltGridMachine 1 (spec.sizeExpr.eval x.length)}
    {subSteps subPeak : ℕ → ℕ} (hValid : spec.Valid L gridOf subSteps subPeak) :
    (gridVerifierBody spec).WF = true := by
  unfold gridVerifierBody; dsimp only
  have hL_wf : (gridSumCheckRoundProg (compilerUserRegs_ge39 spec) (gReg (compilerUserRegs_ge39 spec) 20) ;;
      gridSumCheckRoundProg (compilerUserRegs_ge39 spec) (gReg (compilerUserRegs_ge39 spec) 21) ;;
      gridLineRoundProg spec (compilerUserRegs_ge_aux spec)).WF = true := by
    simp [WProg.WF, gridSumCheckRoundProg_wf,
      gridLineRoundProg_wf spec (compilerUserRegs_ge_aux spec) hValid.step_wf hValid.step_nhs]
  have hL_nhs : NoHighScratch (9 + 2)
      (gridSumCheckRoundProg (compilerUserRegs_ge39 spec) (gReg (compilerUserRegs_ge39 spec) 20) ;;
       gridSumCheckRoundProg (compilerUserRegs_ge39 spec) (gReg (compilerUserRegs_ge39 spec) 21) ;;
       gridLineRoundProg spec (compilerUserRegs_ge_aux spec)) :=
    NoHighScratch.seq (gridSumCheckRoundProg_nhs _ _)
      (NoHighScratch.seq (gridSumCheckRoundProg_nhs _ _)
        (gridLineRoundProg_nhs spec (compilerUserRegs_ge_aux spec) hValid.step_nhs))
  simp [WProg.WF, gridSetupProg_wf spec hValid.start_wf,
    wForLoopU_wf _ _ 2 hL_wf hL_nhs,
    gridBaseCheckProg_wf spec (compilerUserRegs_ge_aux spec) hValid.leaf_wf hValid.leaf_nhs,
    wRewindLeftU_wf, wSkipRightU_wf, wIfZeroU_wf _ (pZ := .fail) (pP := .skip) rfl rfl]

/-- Compiled `ClockedPublicCoinIPVerifier` for a univariate alternating grid specification `spec`. -/
def compileGridToClockedIP (spec : UniformGridSpec) : ClockedPublicCoinIPVerifier where
  numRegs := compilerUserRegs spec
  numRegs_ge := compilerUserRegs_ge4 spec
  roundsExpr := .mul spec.depthExpr (.const 3)
  msgBaseExpr := compilerPrimeExpr spec
  msgChunksExpr := .add (.mul (.const 2) (.sub spec.sizeExpr (.const 1))) (.const 1)
  coinBaseExpr := compilerPrimeExpr spec
  coinChunksExpr := .const 1
  body := gridVerifierBody spec

/-- Base peak register magnitude required during `gridVerifierBody` on inputs of length `n`. -/
noncomputable def gridPeakBase (spec : UniformGridSpec) (subPeak : ℕ → ℕ) (n : ℕ) : ℕ :=
  let T := spec.depthExpr.eval n
  let p := (compilerPrimeExpr spec).eval n
  max (spec.sizeExpr.peakBound n)
    (max (spec.depthExpr.peakBound n)
      (max ((compilerPrimeExpr spec).peakBound n)
        (max (4 * (p + 2) ^ 2)
          (max (subPeak n + 2 * n + 2)
            (max (2 * n + 6)
              (max (3 * T + 2) (max n 3 + 2)))))))

/-- Peak register bound for the direct `(C = 1, c = 0, R_tot = 3 * T, off = 0)` execution. -/
noncomputable def gridDirPeak (spec : UniformGridSpec) (subPeak : ℕ → ℕ) (n : ℕ) : ℕ :=
  let T := spec.depthExpr.eval n
  let p := (compilerPrimeExpr spec).eval n
  gridPeakBase spec subPeak n + 2 * n + 4 + 6 * T * p ^ 2 + 3 * T

/-- Minimum physical work-space exponent `S(|x|) = O(log B + log T + log subPeak + log |x|)` for
`compileGridToClockedIP spec`. -/
noncomputable def gridMinSpace (spec : UniformGridSpec) (subPeak : ℕ → ℕ) (n : ℕ) : ℕ :=
  max 2 (Nat.clog 2 (gridDirPeak spec subPeak n + 1) + 1)

/-- Polynomial step coefficient for `gridVerifierBody` on inputs of length `n`. -/
noncomputable def gridStepCoeff (spec : UniformGridSpec) (subSteps subPeak : ℕ → ℕ) (n : ℕ) : ℕ :=
  let B := spec.sizeExpr.eval n
  let T := spec.depthExpr.eval n
  let p := (compilerPrimeExpr spec).eval n
  let PK := gridPeakBase spec subPeak n
  spec.sizeExpr.stepBound n + spec.depthExpr.stepBound n +
    (compilerPrimeExpr spec).stepBound n +
    T * (B * subSteps n + 8 * B * (PK + 1) + 6000 * (p + 2) ^ 7 + 20) +
    2 * B * subSteps n + 500 * (p + 2) ^ 7 + 1500 * (PK + 2) ^ 2 + 500

/-- Minimum physical step bound `T(|x|) = poly(B, T, |x|, subSteps, subPeak)` for
`compileGridToClockedIP spec`. -/
noncomputable def gridMinTime (spec : UniformGridSpec) (subSteps subPeak : ℕ → ℕ) (n : ℕ) : ℕ :=
  let Wdir := 3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2
  (5 * n + 6 + gridStepCoeff spec subSteps subPeak n * Wdir ^ 2) *
    (2 * (gridMinSpace spec subPeak n - 1) + 5) + 2

private noncomputable def fl93CastMsg {p B : ℕ} (hp : 0 < p) (m : Fin (p ^ (2 * (B - 1) + 1))) :
    Fin (p ^ (fl93MsgDeg 1 B + 1)) :=
  letI : NeZero p := ⟨by omega⟩
  (radixToFL93Msg p (2 * (B - 1)) m).cast (by rw [fl93MsgDeg_m1])

private theorem decodePoly_cast {p : ℕ} [NeZero p] :
    ∀ (D₁ D₂ : ℕ) (hd : D₁ = D₂) (m : Fin (p ^ (D₁ + 1))),
      decodePoly p D₂ (m.cast (by rw [hd])) = decodePoly p D₁ m
  | _, _, rfl, _ => rfl

private theorem fl93CastMsg_decodePoly {p B : ℕ} (hp : 0 < p) [NeZero p]
    (m : Fin (p ^ (2 * (B - 1) + 1))) :
    decodePoly p (fl93MsgDeg 1 B) (fl93CastMsg hp m) =
      decodePoly p (2 * (B - 1)) (radixToFL93Msg p (2 * (B - 1)) m) := by
  unfold fl93CastMsg
  exact decodePoly_cast (2 * (B - 1)) (fl93MsgDeg 1 B) (fl93MsgDeg_m1 B).symm _

private theorem gridSetupParamsProg_runs (spec : UniformGridSpec)
    (w : List Bool) (ip n K Q : ℕ) (regs : Fin (compilerUserRegs spec + 12) → ℕ)
    (h0 : regs (uL (gReg (compilerUserRegs_ge39 spec) 0)) = n)
    (hK0 : maxRegVal regs ≤ K)
    (hszK : spec.sizeExpr.peakBound n ≤ K)
    (hdpK : spec.depthExpr.peakBound n ≤ K)
    (hprK : (compilerPrimeExpr spec).peakBound n ≤ K)
    (h2p1K : 2 * (compilerPrimeExpr spec).eval n + 1 ≤ K)
    (hpQ : 70 * ((compilerPrimeExpr spec).eval n + 1) ^ 2 + 30 ≤ 100 * Q) :
    let hU39 := compilerUserRegs_ge39 spec
    let B := spec.sizeExpr.eval n
    let T := spec.depthExpr.eval n
    let p := (compilerPrimeExpr spec).eval n
    WRuns (gridSetupParamsProg spec) w ip regs true ip
      (fun r' =>
        (∀ u : Fin (compilerUserRegs spec), u.val < 4 → r' (uL u) = regs (uL u)) ∧
        r' (uL (gReg hU39 4)) = B ∧
        r' (uL (gReg hU39 5)) = T ∧
        r' (uL (gReg hU39 6)) = p ∧
        r' (uL (gReg hU39 7)) = chunkBits p)
      (spec.sizeExpr.stepBound n + spec.depthExpr.stepBound n +
        (compilerPrimeExpr spec).stepBound n + 100 * Q) K := by
  intro hU39 B T p
  let U := compilerUserRegs spec
  have h0' : regs (uL (gReg hU39 0)) = n := h0
  have h4 : 4 + spec.sizeExpr.regNeed ≤ U := by dsimp [U, compilerUserRegs]; omega
  have h5 : 5 + spec.depthExpr.regNeed ≤ U := by dsimp [U, compilerUserRegs]; omega
  have h6 : 6 + (compilerPrimeExpr spec).regNeed ≤ U := by dsimp [U, compilerUserRegs]; omega
  unfold gridSetupParamsProg; dsimp only
  have s1_0 := wEvalParamExprU_runs (gReg hU39 0) spec.sizeExpr 4 h4 (by simp) w ip regs
  dsimp only at s1_0; rw [h0'] at s1_0
  have s1 := s1_0.monoSB (K₂ := K) le_rfl (max_le hK0 hszK)
  refine WRuns.seq_step s1
    (S₂ := spec.depthExpr.stepBound n + (compilerPrimeExpr spec).stepBound n + 100 * Q)
    (fun r1 ⟨h1_4, h1_p⟩ h1K => ?_) (by omega)
  have h1_0 : r1 (uL (gReg hU39 0)) = n := by rw [h1_p _ (by simp), h0]
  have s2_0 := wEvalParamExprU_runs (gReg hU39 0) spec.depthExpr 5 h5 (by simp) w ip r1
  dsimp only at s2_0; rw [h1_0] at s2_0
  have s2 := s2_0.monoSB (K₂ := K) le_rfl (max_le h1K hdpK)
  refine WRuns.seq_step s2 (S₂ := (compilerPrimeExpr spec).stepBound n + 100 * Q)
    (fun r2 ⟨h2_5, h2_p⟩ h2K => ?_) (by omega)
  have h2_0 : r2 (uL (gReg hU39 0)) = n := by rw [h2_p _ (by simp), h1_0]
  have h2_4 : r2 (uL (gReg hU39 4)) = B := by rw [h2_p _ (by simp)]; exact h1_4
  have s3_0 := wEvalParamExprU_runs (gReg hU39 0) (compilerPrimeExpr spec) 6 h6 (by simp) w ip r2
  dsimp only at s3_0; rw [h2_0] at s3_0
  have s3 := s3_0.monoSB (K₂ := K) le_rfl (max_le h2K hprK)
  refine WRuns.seq_step s3 (S₂ := 100 * Q) (fun r3 ⟨h3_6, h3_p⟩ h3K => ?_) (by omega)
  have h3_4 : r3 (uL (gReg hU39 4)) = B := by rw [h3_p _ (by simp)]; exact h2_4
  have h3_5 : r3 (uL (gReg hU39 5)) = T := by rw [h3_p _ (by simp)]; exact h2_5
  have h3_6' : r3 (uL (gReg hU39 6)) = p := h3_6
  exact (wClog2U_runs (gReg hU39 7) (gReg hU39 6) w ip r3).mono
    (fun r4 hr4 => ⟨fun u hu => by
        rw [userUpd_val_ne hr4 (by dsimp only [gReg]; omega),
          h3_p u (by omega), h2_p u (by omega), h1_p u hu],
      (userUpd_val_ne hr4 gReg_val_ne).trans h3_4,
      (userUpd_val_ne hr4 gReg_val_ne).trans h3_5,
      (userUpd_val_ne hr4 gReg_val_ne).trans h3_6',
      by rw [userUpd_self hr4, h3_6']; exact ((fl93PrimeExpr_spec spec.sizeExpr spec.depthExpr n).2.2.2.2.2).symm⟩)
    (by rw [h3_6']; exact hpQ) (max_le h3K (by rw [h3_6']; exact h2p1K))

private theorem gridSetupStrideProg_runs (spec : UniformGridSpec)
    (w : List Bool) (ip c C B chunkP K Q : ℕ)
    (regs : Fin (compilerUserRegs spec + 12) → ℕ)
    (_h1 : regs (uL (gReg (compilerUserRegs_ge39 spec) 1)) = c)
    (h2 : regs (uL (gReg (compilerUserRegs_ge39 spec) 2)) = C)
    (h4 : regs (uL (gReg (compilerUserRegs_ge39 spec) 4)) = B)
    (h7 : regs (uL (gReg (compilerUserRegs_ge39 spec) 7)) = chunkP)
    (hK0 : maxRegVal regs ≤ K) (h1K_pos : 2 ≤ K)
    (h2Bm1K : 2 * (B - 1) + 2 ≤ K) (hStrideK : C * (2 * (B - 1) + 2) * chunkP ≤ K)
    (hC31K : C * (2 * (B - 1) + 2) ≤ K)
    (hAddKW2 : ∀ a b, a ≤ K → b ≤ K → 14 * (a + b) + 14 ≤ 30 * Q)
    (hSubKW2 : ∀ a b, a ≤ K → b ≤ K → 14 * a + 8 * b + 14 ≤ 30 * Q)
    (hKW2 : ∀ a b, a ≤ K → b ≤ K → 22 * (a + 1) * (b + 1) + 16 ≤ 30 * Q)
    (h10Q : 1 ≤ Q) :
    let hU39 := compilerUserRegs_ge39 spec
    let stride := C * (2 * (B - 1) + 2) * chunkP
    WRuns (gridSetupStrideProg spec) w ip regs true ip
      (fun r' =>
        (∀ u : Fin (compilerUserRegs spec), u.val ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ) →
          r' (uL u) = regs (uL u)) ∧
        r' (uL (gReg hU39 9)) = B - 1 ∧
        r' (uL (gReg hU39 8)) = 2 * (B - 1) + 1 ∧
        r' (uL (gReg hU39 12)) = stride)
      (240 * Q) K := by
  intro hU39 stride
  unfold gridSetupStrideProg; dsimp only
  have s1 := (wConstU_runs (gReg hU39 30) 1 w ip regs).monoSB (S₂ := 30 * Q)
    (by omega) (max_le hK0 (by omega))
  refine WRuns.seq_step s1 (S₂ := 210 * Q) (fun r1 hr1 h1K => ?_) (by omega)
  have h1_30 : r1 (uL (gReg hU39 30)) = 1 := userUpd_self hr1
  have h1_4 : r1 (uL (gReg hU39 4)) = B := (userUpd_val_ne hr1 gReg_val_ne).trans h4
  have s2 := (wSubU_runs (gReg hU39 9) (gReg hU39 4) (gReg hU39 30) w ip r1).monoSB
    (S₂ := 30 * Q)
    (hSubKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h1K) (le_trans (regs_le_maxRegVal _ _) h1K))
    h1K
  refine WRuns.seq_step s2 (S₂ := 180 * Q) (fun r2 hr2 h2K => ?_) (by omega)
  have h2_9 : r2 (uL (gReg hU39 9)) = B - 1 := by rw [userUpd_self hr2, h1_4, h1_30]
  have h2_30 : r2 (uL (gReg hU39 30)) = 1 := (userUpd_val_ne hr2 gReg_val_ne).trans h1_30
  have s3 := (wConstU_runs (gReg hU39 31) 2 w ip r2).monoSB (S₂ := 30 * Q)
    (by omega) (max_le h2K (by omega))
  refine WRuns.seq_step s3 (S₂ := 150 * Q) (fun r3 hr3 h3K => ?_) (by omega)
  have h3_31 : r3 (uL (gReg hU39 31)) = 2 := userUpd_self hr3
  have h3_9 : r3 (uL (gReg hU39 9)) = B - 1 := (userUpd_val_ne hr3 gReg_val_ne).trans h2_9
  have h3_30 : r3 (uL (gReg hU39 30)) = 1 := (userUpd_val_ne hr3 gReg_val_ne).trans h2_30
  have s4 := (wMulU_runs (gReg hU39 8) (gReg hU39 31) (gReg hU39 9) w ip r3).monoSB
    (S₂ := 30 * Q)
    (hKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h3K) (le_trans (regs_le_maxRegVal _ _) h3K))
    (max_le h3K (by rw [h3_31, h3_9]; omega))
  refine WRuns.seq_step s4 (S₂ := 120 * Q) (fun r4 hr4 h4K => ?_) (by omega)
  have h4_8 : r4 (uL (gReg hU39 8)) = 2 * (B - 1) := by rw [userUpd_self hr4, h3_31, h3_9]
  have h4_30 : r4 (uL (gReg hU39 30)) = 1 := (userUpd_val_ne hr4 gReg_val_ne).trans h3_30
  have s5 := (wAddU_runs (gReg hU39 8) (gReg hU39 8) (gReg hU39 30) w ip r4).monoSB
    (S₂ := 30 * Q)
    (hAddKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h4K) (le_trans (regs_le_maxRegVal _ _) h4K))
    (max_le h4K (by rw [h4_8, h4_30]; omega))
  refine WRuns.seq_step s5 (S₂ := 90 * Q) (fun r5 hr5 h5K => ?_) (by omega)
  have h5_8 : r5 (uL (gReg hU39 8)) = 2 * (B - 1) + 1 := by rw [userUpd_self hr5, h4_8, h4_30]
  have h5_30 : r5 (uL (gReg hU39 30)) = 1 := (userUpd_val_ne hr5 gReg_val_ne).trans h4_30
  have s6 := (wAddU_runs (gReg hU39 31) (gReg hU39 8) (gReg hU39 30) w ip r5).monoSB
    (S₂ := 30 * Q)
    (hAddKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h5K) (le_trans (regs_le_maxRegVal _ _) h5K))
    (max_le h5K (by rw [h5_8, h5_30]; omega))
  refine WRuns.seq_step s6 (S₂ := 60 * Q) (fun r6 hr6 h6K => ?_) (by omega)
  have h6_31 : r6 (uL (gReg hU39 31)) = 2 * (B - 1) + 2 := by rw [userUpd_self hr6, h5_8, h5_30]
  have h6_8 : r6 (uL (gReg hU39 8)) = 2 * (B - 1) + 1 := (userUpd_val_ne hr6 gReg_val_ne).trans h5_8
  have h6_9 : r6 (uL (gReg hU39 9)) = B - 1 :=
    (userUpd_val_ne hr6 gReg_val_ne).trans ((userUpd_val_ne hr5 gReg_val_ne).trans
      ((userUpd_val_ne hr4 gReg_val_ne).trans h3_9))
  have h6_keep : ∀ u : Fin (compilerUserRegs spec),
      u.val ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ) → r6 (uL u) = regs (uL u) := fun u hu => by
    have hne : ∀ k : ℕ, k ∈ ([30, 9, 31, 8] : List ℕ) → u.val ≠ k := fun k hk eq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hk
      rcases hu with h | h | h | h | h | h | h | h <;>
        rcases hk with g | g | g | g <;> omega
    rw [userUpd_val_ne hr6 (hne 31 (by simp)), userUpd_val_ne hr5 (hne 8 (by simp)),
      userUpd_val_ne hr4 (hne 8 (by simp)), userUpd_val_ne hr3 (hne 31 (by simp)),
      userUpd_val_ne hr2 (hne 9 (by simp)), userUpd_val_ne hr1 (hne 30 (by simp))]
  have h6_2 : r6 (uL (gReg hU39 2)) = C := (h6_keep _ (by simp)).trans h2
  have h6_7 : r6 (uL (gReg hU39 7)) = chunkP := (h6_keep _ (by simp)).trans h7
  have s7 := (wMulU_runs (gReg hU39 12) (gReg hU39 2) (gReg hU39 31) w ip r6).monoSB
    (S₂ := 30 * Q)
    (hKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h6K) (le_trans (regs_le_maxRegVal _ _) h6K))
    (max_le h6K (by rw [h6_2, h6_31]; exact hC31K))
  refine WRuns.seq_step s7 (S₂ := 30 * Q) (fun r7 hr7 h7K => ?_) (by omega)
  have h7_12 : r7 (uL (gReg hU39 12)) = C * (2 * (B - 1) + 2) := by
    rw [userUpd_self hr7, h6_2, h6_31]
  have h7_7 : r7 (uL (gReg hU39 7)) = chunkP := (userUpd_val_ne hr7 gReg_val_ne).trans h6_7
  exact (wMulU_runs (gReg hU39 12) (gReg hU39 12) (gReg hU39 7) w ip r7).mono
    (fun r8 hr8 => ⟨fun u hu => by
        have hne12 : u.val ≠ 12 := fun eq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with h | h | h | h | h | h | h | h <;> omega
        rw [userUpd_val_ne hr8 hne12, userUpd_val_ne hr7 hne12, h6_keep u hu],
      (userUpd_val_ne hr8 gReg_val_ne).trans ((userUpd_val_ne hr7 gReg_val_ne).trans h6_9),
      (userUpd_val_ne hr8 gReg_val_ne).trans ((userUpd_val_ne hr7 gReg_val_ne).trans h6_8),
      by rw [userUpd_self hr8, h7_12, h7_7]⟩)
    (hKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h7K) (le_trans (regs_le_maxRegVal _ _) h7K))
    (max_le h7K (by rw [h7_12, h7_7]; exact hStrideK))

private theorem gridSetupOffsProg_runs (spec : UniformGridSpec)
    (w : List Bool) (ip c C B chunkP K Q : ℕ)
    (regs : Fin (compilerUserRegs spec + 12) → ℕ)
    (h1 : regs (uL (gReg (compilerUserRegs_ge39 spec) 1)) = c)
    (h2 : regs (uL (gReg (compilerUserRegs_ge39 spec) 2)) = C)
    (h7 : regs (uL (gReg (compilerUserRegs_ge39 spec) 7)) = chunkP)
    (h8 : regs (uL (gReg (compilerUserRegs_ge39 spec) 8)) = 2 * (B - 1) + 1)
    (hcC : c < C) (hK0 : maxRegVal regs ≤ K)
    (hC8cK : C * (2 * (B - 1) + 1) + c ≤ K)
    (hMsgOffK : c * (2 * (B - 1) + 1) * chunkP ≤ K)
    (hCoinOffK : (C * (2 * (B - 1) + 1) + c) * chunkP ≤ K)
    (hAddKW2 : ∀ a b, a ≤ K → b ≤ K → 14 * (a + b) + 14 ≤ 30 * Q)
    (hKW2 : ∀ a b, a ≤ K → b ≤ K → 22 * (a + 1) * (b + 1) + 16 ≤ 30 * Q) :
    let hU39 := compilerUserRegs_ge39 spec
    WRuns (gridSetupOffsProg spec) w ip regs true ip
      (fun r' =>
        (∀ u : Fin (compilerUserRegs spec),
          u.val ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12] : List ℕ) → r' (uL u) = regs (uL u)) ∧
        r' (uL (gReg hU39 13)) = c * (2 * (B - 1) + 1) * chunkP ∧
        r' (uL (gReg hU39 14)) = (C * (2 * (B - 1) + 1) + c) * chunkP)
      (150 * Q) K := by
  intro hU39
  have hc8K : c * (2 * (B - 1) + 1) ≤ K := by
    have : c * (2 * (B - 1) + 1) ≤ C * (2 * (B - 1) + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  unfold gridSetupOffsProg; dsimp only
  have s1 := (wMulU_runs (gReg hU39 13) (gReg hU39 1) (gReg hU39 8) w ip regs).monoSB
    (S₂ := 30 * Q)
    (hKW2 _ _ (le_trans (regs_le_maxRegVal _ _) hK0) (le_trans (regs_le_maxRegVal _ _) hK0))
    (max_le hK0 (by rw [h1, h8]; exact hc8K))
  refine WRuns.seq_step s1 (S₂ := 120 * Q) (fun r1 hr1 h1K => ?_) (by omega)
  have h1_13 : r1 (uL (gReg hU39 13)) = c * (2 * (B - 1) + 1) := by rw [userUpd_self hr1, h1, h8]
  have h1_7 : r1 (uL (gReg hU39 7)) = chunkP := (userUpd_val_ne hr1 gReg_val_ne).trans h7
  have s2 := (wMulU_runs (gReg hU39 13) (gReg hU39 13) (gReg hU39 7) w ip r1).monoSB
    (S₂ := 30 * Q)
    (hKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h1K) (le_trans (regs_le_maxRegVal _ _) h1K))
    (max_le h1K (by rw [h1_13, h1_7]; exact hMsgOffK))
  refine WRuns.seq_step s2 (S₂ := 90 * Q) (fun r2 hr2 h2K => ?_) (by omega)
  have h2_13 : r2 (uL (gReg hU39 13)) = c * (2 * (B - 1) + 1) * chunkP := by
    rw [userUpd_self hr2, h1_13, h1_7]
  have h2_1 : r2 (uL (gReg hU39 1)) = c :=
    (userUpd_val_ne hr2 gReg_val_ne).trans ((userUpd_val_ne hr1 gReg_val_ne).trans h1)
  have h2_2 : r2 (uL (gReg hU39 2)) = C :=
    (userUpd_val_ne hr2 gReg_val_ne).trans ((userUpd_val_ne hr1 gReg_val_ne).trans h2)
  have h2_7 : r2 (uL (gReg hU39 7)) = chunkP := (userUpd_val_ne hr2 gReg_val_ne).trans h1_7
  have h2_8 : r2 (uL (gReg hU39 8)) = 2 * (B - 1) + 1 :=
    (userUpd_val_ne hr2 gReg_val_ne).trans ((userUpd_val_ne hr1 gReg_val_ne).trans h8)
  have s3 := (wMulU_runs (gReg hU39 14) (gReg hU39 2) (gReg hU39 8) w ip r2).monoSB
    (S₂ := 30 * Q)
    (hKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h2K) (le_trans (regs_le_maxRegVal _ _) h2K))
    (max_le h2K (by rw [h2_2, h2_8]; omega))
  refine WRuns.seq_step s3 (S₂ := 60 * Q) (fun r3 hr3 h3K => ?_) (by omega)
  have h3_14 : r3 (uL (gReg hU39 14)) = C * (2 * (B - 1) + 1) := by rw [userUpd_self hr3, h2_2, h2_8]
  have h3_1 : r3 (uL (gReg hU39 1)) = c := (userUpd_val_ne hr3 gReg_val_ne).trans h2_1
  have h3_7 : r3 (uL (gReg hU39 7)) = chunkP := (userUpd_val_ne hr3 gReg_val_ne).trans h2_7
  have h3_13 : r3 (uL (gReg hU39 13)) = c * (2 * (B - 1) + 1) * chunkP :=
    (userUpd_val_ne hr3 gReg_val_ne).trans h2_13
  have s4 := (wAddU_runs (gReg hU39 14) (gReg hU39 14) (gReg hU39 1) w ip r3).monoSB
    (S₂ := 30 * Q)
    (hAddKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h3K) (le_trans (regs_le_maxRegVal _ _) h3K))
    (max_le h3K (by rw [h3_14, h3_1]; exact hC8cK))
  refine WRuns.seq_step s4 (S₂ := 30 * Q) (fun r4 hr4 h4K => ?_) (by omega)
  have h4_14 : r4 (uL (gReg hU39 14)) = C * (2 * (B - 1) + 1) + c := by
    rw [userUpd_self hr4, h3_14, h3_1]
  have h4_7 : r4 (uL (gReg hU39 7)) = chunkP := (userUpd_val_ne hr4 gReg_val_ne).trans h3_7
  have h4_13 : r4 (uL (gReg hU39 13)) = c * (2 * (B - 1) + 1) * chunkP :=
    (userUpd_val_ne hr4 gReg_val_ne).trans h3_13
  exact (wMulU_runs (gReg hU39 14) (gReg hU39 14) (gReg hU39 7) w ip r4).mono
    (fun r5 hr5 => ⟨fun u hu => by
        have hne : u.val ≠ 13 ∧ u.val ≠ 14 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with h | h | h | h | h | h | h | h | h | h | h <;> omega
        rw [userUpd_val_ne hr5 hne.2, userUpd_val_ne hr4 hne.2, userUpd_val_ne hr3 hne.2,
          userUpd_val_ne hr2 hne.1, userUpd_val_ne hr1 hne.1],
      (userUpd_val_ne hr5 gReg_val_ne).trans h4_13,
      by rw [userUpd_self hr5, h4_14, h4_7]⟩)
    (hKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h4K) (le_trans (regs_le_maxRegVal _ _) h4K))
    (max_le h4K (by rw [h4_14, h4_7]; exact hCoinOffK))

private theorem gridSetupTapeProg_runs (spec : UniformGridSpec)
    (w : List Bool) (ip n off stride K Q : ℕ)
    (regs : Fin (compilerUserRegs spec + 12) → ℕ)
    (h0 : regs (uL (gReg (compilerUserRegs_ge39 spec) 0)) = n)
    (h3 : regs (uL (gReg (compilerUserRegs_ge39 spec) 3)) = off)
    (h12 : regs (uL (gReg (compilerUserRegs_ge39 spec) 12)) = stride)
    (hK0 : maxRegVal regs ≤ K) (h2n3K : 2 * n + 3 ≤ K)
    (hrp0K : 2 * n + 3 + off * stride ≤ K)
    (hAddKW2 : ∀ a b, a ≤ K → b ≤ K → 14 * (a + b) + 14 ≤ 30 * Q)
    (hKW2 : ∀ a b, a ≤ K → b ≤ K → 22 * (a + 1) * (b + 1) + 16 ≤ 30 * Q)
    (hCopyKW2 : ∀ a, a ≤ K → 14 * a + 10 ≤ 30 * Q) (h1Q : 1 ≤ Q) :
    let hU39 := compilerUserRegs_ge39 spec
    WRuns (gridSetupTapeProg spec) w ip regs true ip
      (fun r' =>
        (∀ u : Fin (compilerUserRegs spec),
          u.val ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14] : List ℕ) →
            r' (uL u) = regs (uL u)) ∧
        r' (uL (gReg hU39 10)) = 2 * n + 3 ∧
        r' (uL (gReg hU39 11)) = 2 * n + 3 ∧
        r' (uL (gReg hU39 15)) = (2 * n + 3) + off * stride)
      (210 * Q) K := by
  intro hU39
  unfold gridSetupTapeProg; dsimp only
  have s1 := (wConstU_runs (gReg hU39 30) 2 w ip regs).monoSB (S₂ := 30 * Q)
    (by omega) (max_le hK0 (by omega))
  refine WRuns.seq_step s1 (S₂ := 180 * Q) (fun r1 hr1 h1K => ?_) (by omega)
  have h1_30 : r1 (uL (gReg hU39 30)) = 2 := userUpd_self hr1
  have h1_0 : r1 (uL (gReg hU39 0)) = n := (userUpd_val_ne hr1 gReg_val_ne).trans h0
  have s2 := (wMulU_runs (gReg hU39 10) (gReg hU39 30) (gReg hU39 0) w ip r1).monoSB
    (S₂ := 30 * Q)
    (hKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h1K) (le_trans (regs_le_maxRegVal _ _) h1K))
    (max_le h1K (by rw [h1_30, h1_0]; omega))
  refine WRuns.seq_step s2 (S₂ := 150 * Q) (fun r2 hr2 h2K => ?_) (by omega)
  have h2_10 : r2 (uL (gReg hU39 10)) = 2 * n := by rw [userUpd_self hr2, h1_30, h1_0]
  have s3 := (wConstU_runs (gReg hU39 30) 3 w ip r2).monoSB (S₂ := 30 * Q)
    (by omega) (max_le h2K (by omega))
  refine WRuns.seq_step s3 (S₂ := 120 * Q) (fun r3 hr3 h3K => ?_) (by omega)
  have h3_30 : r3 (uL (gReg hU39 30)) = 3 := userUpd_self hr3
  have h3_10 : r3 (uL (gReg hU39 10)) = 2 * n := (userUpd_val_ne hr3 gReg_val_ne).trans h2_10
  have s4 := (wAddU_runs (gReg hU39 10) (gReg hU39 10) (gReg hU39 30) w ip r3).monoSB
    (S₂ := 30 * Q)
    (hAddKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h3K) (le_trans (regs_le_maxRegVal _ _) h3K))
    (max_le h3K (by rw [h3_10, h3_30]; exact h2n3K))
  refine WRuns.seq_step s4 (S₂ := 90 * Q) (fun r4 hr4 h4K => ?_) (by omega)
  have h4_10 : r4 (uL (gReg hU39 10)) = 2 * n + 3 := by rw [userUpd_self hr4, h3_10, h3_30]
  have s5 := (wCopyU_runs (gReg hU39 11) (gReg hU39 10) w ip r4).monoSB (S₂ := 30 * Q)
    (hCopyKW2 _ (le_trans (regs_le_maxRegVal _ _) h4K)) h4K
  refine WRuns.seq_step s5 (S₂ := 60 * Q) (fun r5 hr5 h5K => ?_) (by omega)
  have h5_11 : r5 (uL (gReg hU39 11)) = 2 * n + 3 := by rw [userUpd_self hr5, h4_10]
  have h5_10 : r5 (uL (gReg hU39 10)) = 2 * n + 3 := (userUpd_val_ne hr5 gReg_val_ne).trans h4_10
  have h5_keep : ∀ u : Fin (compilerUserRegs spec),
      u.val ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14] : List ℕ) → r5 (uL u) = regs (uL u) :=
    fun u hu => by
      have hne : ∀ k : ℕ, k ∈ ([30, 10, 11] : List ℕ) → u.val ≠ k := fun k hk eq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hk
        rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases hk with g | g | g <;> omega
      rw [userUpd_val_ne hr5 (hne 11 (by simp)), userUpd_val_ne hr4 (hne 10 (by simp)),
        userUpd_val_ne hr3 (hne 30 (by simp)), userUpd_val_ne hr2 (hne 10 (by simp)),
        userUpd_val_ne hr1 (hne 30 (by simp))]
  have h5_3 : r5 (uL (gReg hU39 3)) = off := (h5_keep _ (by simp)).trans h3
  have h5_12 : r5 (uL (gReg hU39 12)) = stride := (h5_keep _ (by simp)).trans h12
  have s6 := (wMulU_runs (gReg hU39 30) (gReg hU39 3) (gReg hU39 12) w ip r5).monoSB
    (S₂ := 30 * Q)
    (hKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h5K) (le_trans (regs_le_maxRegVal _ _) h5K))
    (max_le h5K (by rw [h5_3, h5_12]; omega))
  refine WRuns.seq_step s6 (S₂ := 30 * Q) (fun r6 hr6 h6K => ?_) (by omega)
  have h6_30 : r6 (uL (gReg hU39 30)) = off * stride := by rw [userUpd_self hr6, h5_3, h5_12]
  have h6_10 : r6 (uL (gReg hU39 10)) = 2 * n + 3 := (userUpd_val_ne hr6 gReg_val_ne).trans h5_10
  have h6_11 : r6 (uL (gReg hU39 11)) = 2 * n + 3 := (userUpd_val_ne hr6 gReg_val_ne).trans h5_11
  exact (wAddU_runs (gReg hU39 15) (gReg hU39 10) (gReg hU39 30) w ip r6).mono
    (fun r7 hr7 => ⟨fun u hu => by
        have hne : u.val ≠ 15 ∧ u.val ≠ 30 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        rw [userUpd_val_ne hr7 hne.1, userUpd_val_ne hr6 hne.2, h5_keep u hu],
      (userUpd_val_ne hr7 gReg_val_ne).trans h6_10,
      (userUpd_val_ne hr7 gReg_val_ne).trans h6_11,
      by rw [userUpd_self hr7, h6_10, h6_30]⟩)
    (hAddKW2 _ _ (le_trans (regs_le_maxRegVal _ _) h6K) (le_trans (regs_le_maxRegVal _ _) h6K))
    (max_le h6K (by rw [h6_10, h6_30]; exact hrp0K))

private theorem gridVerifierSetup_runs (spec : UniformGridSpec) {L : Word → Bool}
    {gridOf : (x : Word) → AltGridMachine 1 (spec.sizeExpr.eval x.length)}
    {subSteps subPeak : ℕ → ℕ} (hValid : spec.Valid L gridOf subSteps subPeak)
    {x : Word} {R_tot C c off : ℕ} (_hC : 1 ≤ C) (hcC : c < C)
    (hoff : off + 3 * spec.depthExpr.eval x.length ≤ R_tot)
    (tail : List Bool)
    (htailLen : (encInputPrefix x ++ tail).length =
      2 * x.length + 2 + R_tot * (C * (2 * (spec.sizeExpr.eval x.length - 1) + 2) *
        chunkBits ((compilerPrimeExpr spec).eval x.length))) :
    let U := compilerUserRegs spec
    let hU39 : 39 ≤ U := compilerUserRegs_ge39 spec
    let hU4 : 4 ≤ U := compilerUserRegs_ge4 spec
    let n := x.length
    let B := spec.sizeExpr.eval n
    let T := spec.depthExpr.eval n
    let p := (compilerPrimeExpr spec).eval n
    let stride := C * (2 * (B - 1) + 2) * chunkBits p
    let PK := gridPeakBase spec subPeak n
    let W := C * (R_tot + 1) + (encInputPrefix x ++ tail).length + 2
    let K := PK * C + R_tot + (encInputPrefix x ++ tail).length + 2
    WRuns (gridSetupProg spec) (encInputPrefix x ++ tail) (2 * n + 3) (initABIRegs U hU4 n c C off)
      true (2 * n + 3)
      (fun r' =>
        GridConsts hU39 n c C off B T p r' ∧
        r' (uL (gReg hU39 11)) = 2 * n + 3 ∧
        r' (uL (gReg hU39 15)) = (2 * n + 3) + off * stride ∧
        r' (uL (gReg hU39 16)) = 1 ∧
        r' (uL (gReg hU39 17)) = ((gridOf x).startCfg 0).val ∧
        r' (uL (gReg hU39 18)) = 1)
      (spec.sizeExpr.stepBound n + spec.depthExpr.stepBound n +
        (compilerPrimeExpr spec).stepBound n +
        B * subSteps n * (encInputPrefix x ++ tail).length + 2 * B * subSteps n +
        1000 * (PK + 2) ^ 2 * W ^ 2)
      K := by
  intro U hU39 hU4 n B T p stride PK W K
  set w := encInputPrefix x ++ tail
  set Q := (PK + 2) ^ 2 * W ^ 2
  have hpsp := fl93PrimeExpr_spec spec.sizeExpr spec.depthExpr n
  have hpPrime : Nat.Prime p := hpsp.1
  have hp2 : 2 ≤ p := hpsp.2.1
  have hBp : B ≤ p := hpsp.2.2.1
  have hCBp : chunkBits p = Nat.clog 2 p := hpsp.2.2.2.2.2
  have hbP_le : chunkBits p ≤ p := by rw [hCBp]; exact clog2_le_self p
  have hB1 : 1 ≤ B := hValid.size_pos n
  have h2n6_le_PK : 2 * n + 6 ≤ PK := by
    dsimp only [PK, gridPeakBase]; repeat first | exact le_rfl | exact le_max_left _ _ | refine le_max_of_le_right ?_
  have hPK_ge : 6 ≤ PK := by omega
  have h4p2_le_PK : 4 * (p + 2) ^ 2 ≤ PK := by
    dsimp only [PK, gridPeakBase]; repeat first | exact le_rfl | exact le_max_left _ _ | refine le_max_of_le_right ?_
  have hSP_le_PK : subPeak n + 2 * n + 2 ≤ PK := by
    dsimp only [PK, gridPeakBase]; repeat first | exact le_rfl | exact le_max_left _ _ | refine le_max_of_le_right ?_
  have hszPK : spec.sizeExpr.peakBound n ≤ PK := le_max_left _ _
  have hdpPK : spec.depthExpr.peakBound n ≤ PK := le_trans (le_max_left _ _) (le_max_right _ _)
  have hprPK : (compilerPrimeExpr spec).peakBound n ≤ PK :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hPK_le_K : PK ≤ K := by
    have h1 : PK ≤ PK * C := Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [K]; omega
  have h1W : 1 ≤ W := by dsimp only [W]; omega
  have hCW : C ≤ W := by dsimp only [W]; nlinarith only [_hC]
  have hRW : R_tot ≤ C * (R_tot + 1) := by nlinarith only [_hC]
  have hK_W : K + 1 ≤ (PK + 2) * W := by
    have h1 : PK * C ≤ PK * W := Nat.mul_le_mul_left PK hCW
    have h2 : R_tot + w.length + 3 ≤ 2 * W := by dsimp only [w, W]; omega
    dsimp only [K]; nlinarith only [h1, h2]
  have h1PKW : 1 ≤ (PK + 2) * W := by nlinarith only [hPK_ge, h1W]
  have h1Q : 1 ≤ Q := by dsimp only [Q]; nlinarith only [h1PKW]
  have h2Q : 2 ≤ Q := by dsimp only [Q]; nlinarith only [h1PKW, hPK_ge, h1W]
  have hKW2 : ∀ a b, a ≤ K → b ≤ K → 22 * (a + 1) * (b + 1) + 16 ≤ 30 * Q := by
    intro a b ha hb
    have h1 : a + 1 ≤ (PK + 2) * W := by omega
    have h2 : b + 1 ≤ (PK + 2) * W := by omega
    have hm := Nat.mul_le_mul h1 h2
    have he : ((PK + 2) * W) * ((PK + 2) * W) = Q := by dsimp only [Q]; ring
    have h3 : (a + 1) * (b + 1) ≤ Q := le_trans hm (le_of_eq he)
    have h4 : 22 * ((a + 1) * (b + 1)) ≤ 22 * Q := Nat.mul_le_mul_left 22 h3
    have h5 : 22 * (a + 1) * (b + 1) = 22 * ((a + 1) * (b + 1)) := by ring
    nlinarith only [h4, h5, h2Q]
  have hAddKW2 : ∀ a b, a ≤ K → b ≤ K → 14 * (a + b) + 14 ≤ 30 * Q := by
    intro a b ha hb
    have hsq : (PK + 2) * W ≤ Q := by dsimp only [Q]; nlinarith only [h1PKW]
    nlinarith only [ha, hb, hK_W, hsq, h1Q]
  have hSubKW2 : ∀ a b, a ≤ K → b ≤ K → 14 * a + 8 * b + 14 ≤ 30 * Q := by
    intro a b ha hb
    have hsq : (PK + 2) * W ≤ Q := by dsimp only [Q]; nlinarith only [h1PKW]
    nlinarith only [ha, hb, hK_W, hsq, h1Q]
  have hCopyKW2 : ∀ a, a ≤ K → 14 * a + 10 ≤ 30 * Q := by
    intro a ha
    have hsq : (PK + 2) * W ≤ Q := by dsimp only [Q]; nlinarith only [h1PKW]
    nlinarith only [ha, hK_W, hsq, h1Q]
  have hStride_le : stride ≤ PK * C := by
    have h1 : 2 * (B - 1) + 2 ≤ 2 * (p + 2) := by omega
    have h2 : (2 * (B - 1) + 2) * chunkBits p ≤ 2 * (p + 2) * p := Nat.mul_le_mul h1 hbP_le
    have h3 : 2 * (p + 2) * p ≤ 4 * (p + 2) ^ 2 := by nlinarith only [hp2]
    have h4 : (2 * (B - 1) + 2) * chunkBits p ≤ PK := le_trans h2 (le_trans h3 h4p2_le_PK)
    have h5 : C * ((2 * (B - 1) + 2) * chunkBits p) ≤ C * PK := Nat.mul_le_mul_left C h4
    rw [← mul_assoc] at h5
    exact le_trans h5 (le_of_eq (mul_comm C PK))
  have hStride_K : stride ≤ K := by dsimp only [K]; omega
  have hMsgOff_le : c * (2 * (B - 1) + 1) * chunkBits p ≤ stride := by
    dsimp only [stride]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_of_lt hcC) (by omega))
  have hCoinOff_le : (C * (2 * (B - 1) + 1) + c) * chunkBits p ≤ stride := by
    dsimp only [stride]
    exact Nat.mul_le_mul_right _ (by
      have : C * (2 * (B - 1) + 2) = C * (2 * (B - 1) + 1) + C := by ring
      omega)
  have hOffStride_le : off * stride ≤ w.length := by
    have h1 : off ≤ R_tot := by omega
    have h2 : off * stride ≤ R_tot * stride := Nat.mul_le_mul_right stride h1
    dsimp only [w, stride, B, p, n] at htailLen h2 ⊢
    rw [htailLen]; omega
  have hCPK : C ≤ PK * C := Nat.le_mul_of_pos_left _ (by omega)
  have hr0_max : maxRegVal (initABIRegs U hU4 n c C off) ≤ K := by
    rw [maxRegVal_le_iff]; intro r; unfold initABIRegs
    split_ifs
    · exact le_trans (by omega : n ≤ 2 * n + 6) (le_trans h2n6_le_PK hPK_le_K)
    · have : c ≤ C := by omega
      dsimp only [K]; omega
    · dsimp only [K]; omega
    · have : off ≤ R_tot := by omega
      dsimp only [K]; omega
    · omega
  have hr0_0 : initABIRegs U hU4 n c C off (uL (gReg hU39 0)) = n := initABIRegs_0 hU4 n c C off
  have hr0_1 : initABIRegs U hU4 n c C off (uL (gReg hU39 1)) = c := initABIRegs_1 hU4 n c C off
  have hr0_2 : initABIRegs U hU4 n c C off (uL (gReg hU39 2)) = C := initABIRegs_2 hU4 n c C off
  have hr0_3 : initABIRegs U hU4 n c C off (uL (gReg hU39 3)) = off := initABIRegs_3 hU4 n c C off
  have hClogBd : 70 * (p + 1) ^ 2 + 30 ≤ 100 * Q := by
    have hpPK : p + 1 ≤ PK + 2 := by
      have : p ≤ 4 * (p + 2) ^ 2 := by nlinarith only [hp2]
      omega
    have hm := Nat.mul_le_mul hpPK hpPK
    have hsq : (p + 1) ^ 2 ≤ Q := by
      have h1 : (p + 1) ^ 2 ≤ (PK + 2) ^ 2 := by nlinarith only [hm]
      have h2 : 1 ≤ W ^ 2 := by nlinarith only [h1W]
      dsimp only [Q]; nlinarith only [h1, h2]
    nlinarith only [hsq, h1Q]
  have h2p1K : 2 * p + 1 ≤ K := by
    have : 2 * p + 1 ≤ 4 * (p + 2) ^ 2 := by nlinarith only [hp2]
    exact le_trans this (le_trans h4p2_le_PK hPK_le_K)
  have h2Bm2K : 2 * (B - 1) + 2 ≤ K := by
    have hB2p : 2 * (B - 1) + 2 ≤ 2 * p := by omega
    have : 2 * (B - 1) + 2 ≤ 4 * (p + 2) ^ 2 := by nlinarith only [hB2p, hp2]
    exact le_trans this (le_trans h4p2_le_PK hPK_le_K)
  have hC31K : C * (2 * (B - 1) + 2) ≤ K := by
    have h1 : 1 ≤ max 1 (chunkBits p) := le_max_left _ _
    have hbp1 : 1 ≤ chunkBits p := by unfold chunkBits; omega
    have hmul := Nat.mul_le_mul_left (C * (2 * (B - 1) + 2)) hbp1
    have he : C * (2 * (B - 1) + 2) * 1 = C * (2 * (B - 1) + 2) := by ring
    omega
  have hC8cK : C * (2 * (B - 1) + 1) + c ≤ K := by
    have : C * (2 * (B - 1) + 1) + c ≤ C * (2 * (B - 1) + 2) := by
      have he : C * (2 * (B - 1) + 2) = C * (2 * (B - 1) + 1) + C := by ring
      omega
    omega
  unfold gridSetupProg; dsimp only
  have sP := gridSetupParamsProg_runs spec w (2 * n + 3) n K Q (initABIRegs U hU4 n c C off)
    hr0_0 hr0_max (le_trans hszPK hPK_le_K) (le_trans hdpPK hPK_le_K)
    (le_trans hprPK hPK_le_K) h2p1K hClogBd
  refine WRuns.seq_step sP (S₂ := B * subSteps n * w.length + 2 * B * subSteps n + 900 * Q)
    (fun r1 ⟨h1_keep, h1_4, h1_5, h1_6, h1_7⟩ h1K => ?_)
    (by
      have hQ1000 : 100 * Q + 900 * Q = 1000 * (PK + 2) ^ 2 * W ^ 2 := by dsimp only [Q]; ring
      dsimp only [w] at *; omega)
  have h1_0 : r1 (uL (gReg hU39 0)) = n := (h1_keep _ (by simp)).trans hr0_0
  have h1_1 : r1 (uL (gReg hU39 1)) = c := (h1_keep _ (by simp)).trans hr0_1
  have h1_2 : r1 (uL (gReg hU39 2)) = C := (h1_keep _ (by simp)).trans hr0_2
  have h1_3 : r1 (uL (gReg hU39 3)) = off := (h1_keep _ (by simp)).trans hr0_3
  have sS := gridSetupStrideProg_runs spec w (2 * n + 3) c C B (chunkBits p) K Q r1
    h1_1 h1_2 h1_4 h1_7 h1K (by omega) h2Bm2K hStride_K hC31K hAddKW2 hSubKW2 hKW2 h1Q
  refine WRuns.seq_step sS (S₂ := B * subSteps n * w.length + 2 * B * subSteps n + 660 * Q)
    (fun r2 ⟨h2_keep, h2_9, h2_8, h2_12⟩ h2K => ?_) (by omega)
  have h2_0 : r2 (uL (gReg hU39 0)) = n := (h2_keep _ (by simp)).trans h1_0
  have h2_1 : r2 (uL (gReg hU39 1)) = c := (h2_keep _ (by simp)).trans h1_1
  have h2_2 : r2 (uL (gReg hU39 2)) = C := (h2_keep _ (by simp)).trans h1_2
  have h2_3 : r2 (uL (gReg hU39 3)) = off := (h2_keep _ (by simp)).trans h1_3
  have h2_4 : r2 (uL (gReg hU39 4)) = B := (h2_keep _ (by simp)).trans h1_4
  have h2_5 : r2 (uL (gReg hU39 5)) = T := (h2_keep _ (by simp)).trans h1_5
  have h2_6 : r2 (uL (gReg hU39 6)) = p := (h2_keep _ (by simp)).trans h1_6
  have h2_7 : r2 (uL (gReg hU39 7)) = chunkBits p := (h2_keep _ (by simp)).trans h1_7
  have sO := gridSetupOffsProg_runs spec w (2 * n + 3) c C B (chunkBits p) K Q r2
    h2_1 h2_2 h2_7 h2_8 hcC h2K hC8cK (le_trans hMsgOff_le hStride_K)
    (le_trans hCoinOff_le hStride_K) hAddKW2 hKW2
  refine WRuns.seq_step sO (S₂ := B * subSteps n * w.length + 2 * B * subSteps n + 510 * Q)
    (fun r3 ⟨h3_keep, h3_13, h3_14⟩ h3K => ?_) (by omega)
  have h3_0 : r3 (uL (gReg hU39 0)) = n := (h3_keep _ (by simp)).trans h2_0
  have h3_1 : r3 (uL (gReg hU39 1)) = c := (h3_keep _ (by simp)).trans h2_1
  have h3_2 : r3 (uL (gReg hU39 2)) = C := (h3_keep _ (by simp)).trans h2_2
  have h3_3 : r3 (uL (gReg hU39 3)) = off := (h3_keep _ (by simp)).trans h2_3
  have h3_4 : r3 (uL (gReg hU39 4)) = B := (h3_keep _ (by simp)).trans h2_4
  have h3_5 : r3 (uL (gReg hU39 5)) = T := (h3_keep _ (by simp)).trans h2_5
  have h3_6 : r3 (uL (gReg hU39 6)) = p := (h3_keep _ (by simp)).trans h2_6
  have h3_7 : r3 (uL (gReg hU39 7)) = chunkBits p := (h3_keep _ (by simp)).trans h2_7
  have h3_8 : r3 (uL (gReg hU39 8)) = 2 * (B - 1) + 1 := (h3_keep _ (by simp)).trans h2_8
  have h3_9 : r3 (uL (gReg hU39 9)) = B - 1 := (h3_keep _ (by simp)).trans h2_9
  have h3_12 : r3 (uL (gReg hU39 12)) = stride := (h3_keep _ (by simp)).trans h2_12
  have h2n3K : 2 * n + 3 ≤ K := le_trans (by omega) (le_trans h2n6_le_PK hPK_le_K)
  have hrp0K : (2 * n + 3) + off * stride ≤ K := by
    have hlen : 2 * n + 2 + off * stride ≤ (encInputPrefix x ++ tail).length := by
      have hw0 : 2 * n + 2 + R_tot * stride = (encInputPrefix x ++ tail).length := by
        dsimp only [stride, B, p, n]; rw [htailLen]
      have h1 : off * stride ≤ R_tot * stride := Nat.mul_le_mul_right stride (by omega)
      omega
    dsimp only [K]; omega
  have sT := gridSetupTapeProg_runs spec w (2 * n + 3) n off stride K Q r3
    h3_0 h3_3 h3_12 h3K h2n3K hrp0K hAddKW2 hKW2 hCopyKW2 h1Q
  refine WRuns.seq_step sT (S₂ := B * subSteps n * w.length + 2 * B * subSteps n + 300 * Q)
    (fun r4 ⟨h4_keep, h4_10, h4_11, h4_15⟩ h4K => ?_) (by omega)
  have h4C : GridConsts hU39 n c C off B T p r4 :=
    ⟨(h4_keep _ (by simp)).trans h3_0, (h4_keep _ (by simp)).trans h3_1,
      (h4_keep _ (by simp)).trans h3_2, (h4_keep _ (by simp)).trans h3_3,
      (h4_keep _ (by simp)).trans h3_4, (h4_keep _ (by simp)).trans h3_5,
      (h4_keep _ (by simp)).trans h3_6, (h4_keep _ (by simp)).trans h3_7,
      (h4_keep _ (by simp)).trans h3_8, (h4_keep _ (by simp)).trans h3_9,
      h4_10, (h4_keep _ (by simp)).trans h3_12, (h4_keep _ (by simp)).trans h3_13,
      (h4_keep _ (by simp)).trans h3_14⟩
  have hSt0 := embedGridReg_runs spec (compilerUserRegs_ge_aux spec)
    (hValid.start_runs x tail (2 * n + 3) (r4 ∘ embedGridReg spec (compilerUserRegs_ge_aux spec))
      (by simp [List.length_append, n])
      (by dsimp only [Function.comp_apply]; rw [embedGridReg_abi0]; exact h4C.rN_eq)
      (by dsimp only [Function.comp_apply]; rw [embedGridReg_abi1]; exact h4_11)
      (by dsimp only [Function.comp_apply]; rw [embedGridReg_abi6]; exact h4C.rB_eq))
  have sA22 := hSt0.monoSB (S₂ := B * subSteps n * w.length + 2 * B * subSteps n)
    (by
      have h1 : subSteps n * (w.length + 2) = subSteps n * w.length + 2 * subSteps n := by ring
      have h2 : subSteps n * w.length ≤ B * subSteps n * w.length := by
        calc subSteps n * w.length = 1 * (subSteps n * w.length) := (one_mul _).symm
          _ ≤ B * (subSteps n * w.length) := Nat.mul_le_mul_right _ hB1
          _ = B * subSteps n * w.length := by ring
      have h3 : 2 * subSteps n ≤ 2 * B * subSteps n := by
        calc 2 * subSteps n = 1 * (2 * subSteps n) := (one_mul _).symm
          _ ≤ B * (2 * subSteps n) := Nat.mul_le_mul_right _ hB1
          _ = 2 * B * subSteps n := by ring
      dsimp only [w, n] at h1 h2 h3 ⊢; omega)
    (max_le h4K (max_le (le_trans (maxRegVal_comp_le _ _) h4K) (le_trans hSP_le_PK hPK_le_K)))
  refine WRuns.seq_step sA22 (S₂ := 90 * Q)
    (fun r5 ⟨⟨h5S, h5N, h5Ip, h5B⟩, h5oth⟩ h5K => ?_) (by omega)
  dsimp only [Function.comp_apply] at h5S h5N h5Ip h5B
  rw [embedGridReg_abi0] at h5N; rw [embedGridReg_abi1] at h5Ip
  rw [embedGridReg_abi6] at h5B; rw [embedGridReg_abi3] at h5S
  have h5C := h4C.of_embedStep h5N h5B h5oth
  have h5_15 : r5 (uL (gReg hU39 15)) = (2 * n + 3) + off * stride := by
    rw [embedGridReg_agree h5oth 15, h4_15]
  have sA23 := (wCopyU_runs (gReg hU39 17) (gReg hU39 25) w (2 * n + 3) r5).monoSB (S₂ := 30 * Q)
    (hCopyKW2 _ (le_trans (regs_le_maxRegVal _ _) h5K)) h5K
  refine WRuns.seq_step sA23 (S₂ := 60 * Q) (fun r6 hr6 h6K => ?_) (by omega)
  have h6C := gridConsts_updReg h5C hr6
  have h6_17 : r6 (uL (gReg hU39 17)) = ((gridOf x).startCfg 0).val := by rw [userUpd_self hr6, h5S]
  have h6_15 : r6 (uL (gReg hU39 15)) = (2 * n + 3) + off * stride :=
    (userUpd_val_ne hr6 gReg_val_ne).trans h5_15
  have h6_11 : r6 (uL (gReg hU39 11)) = 2 * n + 3 :=
    (userUpd_val_ne hr6 gReg_val_ne).trans h5Ip
  have sA24 := (wConstU_runs (gReg hU39 16) 1 w (2 * n + 3) r6).monoSB (S₂ := 30 * Q)
    (by omega) (max_le h6K (by omega))
  refine WRuns.seq_step sA24 (S₂ := 30 * Q) (fun r7 hr7 h7K => ?_) (by omega)
  have h7C := gridConsts_updReg h6C hr7
  have h7_16 : r7 (uL (gReg hU39 16)) = 1 := userUpd_self hr7
  have h7_17 : r7 (uL (gReg hU39 17)) = ((gridOf x).startCfg 0).val :=
    (userUpd_val_ne hr7 gReg_val_ne).trans h6_17
  have h7_15 : r7 (uL (gReg hU39 15)) = (2 * n + 3) + off * stride :=
    (userUpd_val_ne hr7 gReg_val_ne).trans h6_15
  have h7_11 : r7 (uL (gReg hU39 11)) = 2 * n + 3 :=
    (userUpd_val_ne hr7 gReg_val_ne).trans h6_11
  exact (wConstU_runs (gReg hU39 18) 1 w (2 * n + 3) r7).mono
    (fun r8 hr8 => ⟨gridConsts_updReg h7C hr8,
      (userUpd_val_ne hr8 gReg_val_ne).trans h7_11,
      (userUpd_val_ne hr8 gReg_val_ne).trans h7_15,
      (userUpd_val_ne hr8 gReg_val_ne).trans h7_16,
      (userUpd_val_ne hr8 gReg_val_ne).trans h7_17,
      userUpd_self hr8⟩)
    (by omega) (max_le h7K (by omega))

private theorem gridVerifier_loopSB_le (p B T subSteps wlen PK K W : ℕ)
    (hp : 2 ≤ p) (hw : wlen + 2 ≤ W) (hW : 1 ≤ W) (hW2 : W ≤ W ^ 2) (hKW : K ≤ (PK + 1) * W) :
    let S_sc := 2000 * (p + 2) ^ 6 * (wlen + 2)
    let S_ln := B * (subSteps * (wlen + 2) + 7 * K) + 2000 * (p + 2) ^ 7 * (wlen + 2)
    T * ((S_sc + S_sc + S_ln) + 3) + 7 * T + 7 ≤
      (T * (B * subSteps + 8 * B * (PK + 1) + 6000 * (p + 2) ^ 7 + 20)) * W ^ 2 + 7 * W ^ 2 := by
  intro S_sc S_ln
  have hScW : S_sc ≤ 2000 * (p + 2) ^ 7 * W := by
    dsimp only [S_sc]
    have h1 : (p + 2) ^ 6 ≤ (p + 2) ^ 7 := by
      rw [show (p + 2) ^ 7 = (p + 2) * (p + 2) ^ 6 by ring]; exact Nat.le_mul_of_pos_left _ (by omega)
    nlinarith only [Nat.mul_le_mul h1 hw]
  have hLnW : S_ln ≤ (B * subSteps + 7 * B * (PK + 1) + 2000 * (p + 2) ^ 7) * W := by
    dsimp only [S_ln]
    have h1 : subSteps * (wlen + 2) ≤ subSteps * W := Nat.mul_le_mul_left _ hw
    have hb : subSteps * (wlen + 2) + 7 * K ≤ (subSteps + 7 * (PK + 1)) * W := by
      nlinarith only [h1, hKW]
    have h2 : B * (subSteps * (wlen + 2) + 7 * K) ≤ (B * subSteps + 7 * B * (PK + 1)) * W := by
      nlinarith only [Nat.mul_le_mul_left B hb]
    have h3 : 2000 * (p + 2) ^ 7 * (wlen + 2) ≤ 2000 * (p + 2) ^ 7 * W :=
      Nat.mul_le_mul_left _ hw
    nlinarith only [h2, h3]
  have hLayW : S_sc + S_sc + S_ln + 10 ≤
      (B * subSteps + 8 * B * (PK + 1) + 6000 * (p + 2) ^ 7 + 20) * W := by
    have h78 : 7 * B * (PK + 1) ≤ 8 * B * (PK + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    nlinarith only [hScW, hLnW, hW, h78]
  have hTLay := Nat.mul_le_mul_right T hLayW
  have h7 : 7 ≤ 7 * W ^ 2 := by nlinarith only [hW]
  have hLin : T * (B * subSteps + 8 * B * (PK + 1) + 6000 * (p + 2) ^ 7 + 20) * W ≤
      T * (B * subSteps + 8 * B * (PK + 1) + 6000 * (p + 2) ^ 7 + 20) * W ^ 2 :=
    Nat.mul_le_mul_left _ hW2
  nlinarith only [hTLay, h7, hLin]

/-- End-to-end operational semantics and resource bounds of `gridVerifierBody spec`. -/
theorem gridVerifierBody_runs (spec : UniformGridSpec) {L : Word → Bool}
    {gridOf : (x : Word) → AltGridMachine 1 (spec.sizeExpr.eval x.length)}
    {subSteps subPeak : ℕ → ℕ} (hValid : spec.Valid L gridOf subSteps subPeak)
    {x : Word} {C c R_tot off : ℕ} (hC : 1 ≤ C) (hcC : c < C)
    (hoff : off + 3 * spec.depthExpr.eval x.length ≤ R_tot)
    (MS : Fin R_tot → Fin (((compilerPrimeExpr spec).eval x.length) ^
      (C * (2 * (spec.sizeExpr.eval x.length - 1) + 1))))
    (CS : Fin R_tot → Fin (((compilerPrimeExpr spec).eval x.length) ^ (C * 1))) :
    let V := compileGridToClockedIP spec
    let n := x.length
    let B := spec.sizeExpr.eval n
    let T := spec.depthExpr.eval n
    let p := (compilerPrimeExpr spec).eval n
    let w := encInputPrefix x ++ encIPTranscript R_tot p (C * (2 * (B - 1) + 1)) p (C * 1) MS CS
    let res := (gridVerifierBody spec).eval w (2 * n + 3) (initABIRegs V.numRegs V.numRegs_ge n c C off)
    let hpPos : 0 < p := (fl93PrimeExpr_spec spec.sizeExpr spec.depthExpr n).1.pos
    let msFL : Fin (T * 3) → Fin (p ^ (fl93MsgDeg 1 B + 1)) := fun i =>
      fl93CastMsg hpPos (extractCopyFin hpPos C c hcC
        (MS ⟨off + i.val, by
          have hi : i.val < T * 3 := i.isLt
          have hcm : T * 3 = 3 * spec.depthExpr.eval x.length := Nat.mul_comm _ 3
          omega⟩))
    let csFL : Fin (T * 3) → Fin p := fun i =>
      (extractCopyFin hpPos C c hcC
        (CS ⟨off + i.val, by
          have hi : i.val < T * 3 := i.isLt
          have hcm : T * 3 = 3 * spec.depthExpr.eval x.length := Nat.mul_comm _ 3
          omega⟩)).cast (pow_one p)
    res.ok = @fl93LayerPred 1 _ p ⟨hpPos.ne'⟩ (gridOf x) T (gridEmbed (gridOf x).startCfg) 1 msFL csFL ∧
    (res.ok = true → res.inPos = 2 * n + 3) ∧
    res.peak ≤ gridPeakBase spec subPeak n * C + R_tot + w.length + 2 ∧
    res.steps ≤ gridStepCoeff spec subSteps subPeak n * (C * (R_tot + 1) + w.length + 2) ^ 2 := by
  intro V n B T p w res hpPos msFL csFL
  have hpsp := fl93PrimeExpr_spec spec.sizeExpr spec.depthExpr n
  have hpPrime : Nat.Prime p := hpsp.1
  have : Fact (Nat.Prime p) := ⟨hpPrime⟩
  have hp2 : 2 ≤ p := hpsp.2.1
  have hBp : B ≤ p := hpsp.2.2.1
  have hB1 : 1 ≤ B := hValid.size_pos n
  have hCBp : chunkBits p = Nat.clog 2 p := hpsp.2.2.2.2.2
  have hbP_le : chunkBits p ≤ p := by rw [hCBp]; exact clog2_le_self p
  let U := compilerUserRegs spec
  have hU : 39 + spec.auxRegs ≤ U := compilerUserRegs_ge_aux spec
  have hU39 : 39 ≤ U := compilerUserRegs_ge39 spec
  have hU4 : 4 ≤ U := compilerUserRegs_ge4 spec
  let D := 2 * (B - 1)
  let stride := C * (D + 2) * chunkBits p
  let PK := gridPeakBase spec subPeak n
  let W := C * (R_tot + 1) + w.length + 2
  let K := PK * C + R_tot + w.length + 2
  have hwLen : w.length = 2 * n + 2 + R_tot * stride := by
    dsimp only [w, stride, D]
    rw [List.length_append, encInputPrefix_length, encIPTranscript_length]
    have h1 : C * (2 * (B - 1) + 1) * chunkBits p + C * 1 * chunkBits p =
        C * (2 * (B - 1) + 2) * chunkBits p := by ring
    rw [h1]
  have h2n6_le_PK : 2 * n + 6 ≤ PK := by
    dsimp only [PK, gridPeakBase]; repeat first | exact le_rfl | exact le_max_left _ _ | refine le_max_of_le_right ?_
  have hPK_ge : 6 ≤ PK := by omega
  have h4p2_le_PK : 4 * (p + 2) ^ 2 ≤ PK := by
    dsimp only [PK, gridPeakBase]; repeat first | exact le_rfl | exact le_max_left _ _ | refine le_max_of_le_right ?_
  have hSP_le_PK : subPeak n + 2 * n + 2 ≤ PK := by
    dsimp only [PK, gridPeakBase]; repeat first | exact le_rfl | exact le_max_left _ _ | refine le_max_of_le_right ?_
  have hpK : p * (p + 1) + 2 * p + 4 ≤ K := by
    have h1 : p * (p + 1) + 2 * p + 4 ≤ 4 * (p + 2) ^ 2 := by nlinarith only [hp2]
    have h2 : PK ≤ PK * C := Nat.le_mul_of_pos_right _ hC
    dsimp only [K]; omega
  have hwK : w.length + 2 ≤ K := by dsimp only [K]; omega
  have hSPK : subPeak n + 2 * n + 2 ≤ K := by
    have h2 : PK ≤ PK * C := Nat.le_mul_of_pos_right _ hC
    dsimp only [K]; omega
  have h1W : 1 ≤ W := by dsimp only [W]; omega
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [h1W]
  have hCW : C ≤ W := by dsimp only [W]; nlinarith only [hC]
  have hRW : R_tot ≤ C * (R_tot + 1) := by nlinarith only [hC]
  have hK_W : K ≤ (PK + 1) * W := by
    have h1 : PK * C ≤ PK * W := Nat.mul_le_mul_left PK hCW
    have h2 : R_tot + w.length + 2 ≤ W := by dsimp only [W]; omega
    dsimp only [K]; nlinarith only [h1, h2]
  have h1PKW : 1 ≤ (PK + 2) * W := by nlinarith only [hPK_ge, h1W]
  have hSetup := gridVerifierSetup_runs spec hValid hC hcC hoff
    (encIPTranscript R_tot p (C * (2 * (B - 1) + 1)) p (C * 1) MS CS)
    (by change w.length = _; rw [hwLen])
  dsimp only at hSetup
  let r0 := ((gridOf x).startCfg 0).val
  let r0Z : ZMod p := (r0 : ZMod p)
  have hr0_lt : r0 < p := lt_of_lt_of_le ((gridOf x).startCfg 0).isLt hBp
  have hr0_val : r0Z.val = r0 := ZMod.val_natCast_of_lt hr0_lt
  have h1Z : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hGridEmbed_eq : (fun _ : Fin 1 => r0Z) = gridEmbed (gridOf x).startCfg := by
    funext i; rw [Fin.eq_zero i]; rfl
  let ipAfter : ℕ → ℕ := fun k =>
    if hk0 : k = 0 then 2 * n + 3
    else
      let rIdx := off + (3 * (k - 1) + 2)
      (2 * n + 3) + rIdx * stride + c * (D + 1) * chunkBits p + (D + 1) * chunkBits p
  have hipAfter_le : ∀ k ≤ T, ipAfter k ≤ w.length + 1 := by
    intro k hk
    dsimp only [ipAfter]
    split_ifs with hk0
    · rw [hwLen]; omega
    · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have h3k1 : 3 * (k - 1 + 1) ≤ 3 * T := Nat.mul_le_mul_left 3 (by omega)
      dsimp only [T, n] at hk h3k1 hoff
      have hr : off + (3 * (k - 1) + 2) < R_tot := by omega
      have h1 : (c + 1) * (D + 1) * chunkBits p ≤ stride := by
        have hm1 : (c + 1) * (D + 1) ≤ C * (D + 1) := Nat.mul_le_mul_right _ hcC
        dsimp only [stride]; exact Nat.mul_le_mul_right _ (le_trans hm1 (Nat.mul_le_mul_left C (by omega)))
      have h2 : (off + (3 * (k - 1) + 2)) * stride + (c + 1) * (D + 1) * chunkBits p ≤ R_tot * stride := by
        have hlt : off + (3 * (k - 1) + 2) + 1 ≤ R_tot := hr
        have hm2 := Nat.mul_le_mul_right stride hlt
        rw [Nat.add_mul, Nat.one_mul] at hm2
        omega
      have he : (2 * n + 3) + (off + (3 * (k - 1) + 2)) * stride + c * (D + 1) * chunkBits p +
          (D + 1) * chunkBits p =
          (2 * n + 3) + ((off + (3 * (k - 1) + 2)) * stride + (c + 1) * (D + 1) * chunkBits p) := by
        ring
      rw [he, hwLen]; omega
  let LoopInv (k : ℕ) (u : Fin U → ℕ) : Prop :=
    GridConsts hU39 n c C off B T p (fun r => if h : r.val < U then u ⟨r.val, h⟩ else 0) ∧
    (∃ hk : k ≤ T,
      let st := fl93RunLayersFrom p (gridOf x) T true r0Z 1 msFL csFL k hk
      u (gReg hU39 11) = ipAfter k ∧
      u (gReg hU39 15) = (2 * n + 3) + (off + 3 * k) * stride ∧
      u (gReg hU39 16) = (if st.1 then 1 else 0) ∧
      u (gReg hU39 17) = st.2.1.val ∧
      u (gReg hU39 18) = st.2.2.val)
  have hGC_lift : ∀ (rg : Fin (U + 12) → ℕ),
      GridConsts hU39 n c C off B T p
        (fun r => if h : r.val < U then rg (uL ⟨r.val, h⟩) else 0) ↔
      GridConsts hU39 n c C off B T p rg := fun rg => by
    have heq : ∀ k : Fin U,
        (fun r : Fin (U + 12) => if h : r.val < U then rg (uL ⟨r.val, h⟩) else 0) (uL k) =
          rg (uL k) := fun k => by simp [uL, k.isLt]
    exact ⟨fun h => h.of_agree fun k _ _ => (heq k).symm, fun h => h.of_agree fun k _ _ => heq k⟩
  let S_sc : ℕ := 2000 * (p + 2) ^ 6 * (w.length + 2)
  let S_ln : ℕ := B * (subSteps n * (w.length + 2) + 7 * K) + 2000 * (p + 2) ^ 7 * (w.length + 2)
  let S_layer : ℕ := S_sc + S_sc + S_ln
  have h_layer_runs : ∀ (k : ℕ) (cur : Fin (U + 12) → ℕ),
      k < T → (∀ j < k, true = true) → cur (uL (gReg hU39 19)) = k →
      maxRegVal cur ≤ K → LoopInv k (cur ∘ uL) →
      WRuns (gridSumCheckRoundProg hU39 (gReg hU39 20) ;;
             gridSumCheckRoundProg hU39 (gReg hU39 21) ;;
             gridLineRoundProg spec hU)
        w (ipAfter k) cur true (ipAfter (k + 1))
        (fun nxt => LoopInv (k + 1) (Function.update (nxt ∘ uL) (gReg hU39 19) (k + 1)) ∧
          nxt (uL (gReg hU39 19)) = k)
        S_layer K := by
    intro k cur hk _ h19_k hcurK ⟨hGC_c, hkT, h11_k, h15_k, h16_k, h17_k, h18_k⟩
    dsimp only [Function.comp_apply] at h11_k h15_k h16_k h17_k h18_k
    have hcurC : GridConsts hU39 n c C off B T p cur := (hGC_lift cur).mp hGC_c
    have hk1T : k + 1 ≤ T := hk
    have hkT_lt : k < T := hk1T
    have h3k0 : 3 * k < T * 3 := by
      rw [Nat.mul_comm T 3]; exact Nat.mul_lt_mul_of_pos_left hkT_lt (by decide)
    have h3k1 : 3 * k + 1 < T * 3 := by
      have : 3 * k + 1 < 3 * T := by omega
      rw [Nat.mul_comm T 3]; exact this
    have h3k2 : 3 * k + 2 < T * 3 := by
      have : 3 * k + 2 < 3 * T := by omega
      rw [Nat.mul_comm T 3]; exact this
    let st := fl93RunLayersFrom p (gridOf x) T true r0Z 1 msFL csFL k hkT
    have h3k_le : 3 * (k + 1) ≤ 3 * T := Nat.mul_le_mul_left 3 hk1T
    dsimp only [T, n] at hk1T h3k_le hoff
    have hkLe : off + 3 * k + 2 < R_tot := by omega
    let idx0 : Fin R_tot := ⟨off + 3 * k, by omega⟩
    let idx1 : Fin R_tot := ⟨off + 3 * k + 1, by omega⟩
    let idx2 : Fin R_tot := ⟨off + 3 * k + 2, by omega⟩
    have h15_0 : cur (uL (gReg hU39 15)) = (2 * n + 3) + idx0.val * (C * (2 * (B - 1) + 2) * chunkBits p) := by
      dsimp only [idx0, stride, D] at h15_k ⊢
      exact h15_k
    have hsc1 := (@gridSumCheckRoundProg_runs U hU39 (gReg hU39 20) (Or.inl rfl) x R_tot C c off
      B T p _ hB1 hBp hcC MS CS idx0 (ipAfter k) cur st.1 st.2.2 hcurC h11_k h15_0 h16_k h18_k
      (hipAfter_le k hkT)).monoSB
      (S₂ := S_sc) (K₂ := K) (by rfl) (max_le hcurK (max_le hpK hwK))
    refine WRuns.seq_step hsc1 (S₂ := S_sc + S_ln)
      (fun rA ⟨hAC, hA11, hA15, hA16, hA20, hA18, hA17, hA19, _⟩ hAK => ?_)
      (by dsimp only [S_layer]; omega)
    have hA15' : rA (uL (gReg hU39 15)) =
        (2 * n + 3) + idx1.val * (C * (2 * (B - 1) + 2) * chunkBits p) := by
      rw [hA15]
    have hA17' : rA (uL (gReg hU39 17)) = st.2.1.val := by rw [hA17, h17_k]
    have hA19' : rA (uL (gReg hU39 19)) = k := by rw [hA19, h19_k]
    let g0 := decodePoly p D (radixToFL93Msg p D (extractCopyFin hpPos C c hcC (MS idx0)))
    let vZ := coinToZMod ((extractCopyFin hpPos C c hcC (CS idx0)).cast (pow_one p))
    let acc1 := st.1 && decide ((∑ a : Fin B, g0.eval (a.val : ZMod p)) = st.2.2)
    let claim1 := g0.eval vZ
    have hsc2 := (@gridSumCheckRoundProg_runs U hU39 (gReg hU39 21) (Or.inr rfl) x R_tot C c off
      B T p _ hB1 hBp hcC MS CS idx1 _ rA acc1 claim1 hAC hA11 hA15' hA16 hA18
      (by
        have hlt1 : idx0.val < R_tot := idx0.isLt
        have hmsgEnd1 : ((2 * n + 3) + idx0.val * stride + c * (D + 1) * chunkBits p) +
            (D + 1) * chunkBits p ≤ w.length + 1 := by
          have h1 : (c + 1) * (D + 1) * chunkBits p ≤ stride := by
            dsimp only [stride]
            exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_right _ hcC)
              (Nat.mul_le_mul_left C (by omega)))
          have h2 : idx0.val * stride + stride ≤ R_tot * stride := by
            have := Nat.mul_le_mul_right stride hlt1
            rw [Nat.succ_mul] at this; exact this
          have he : ((2 * n + 3) + idx0.val * stride + c * (D + 1) * chunkBits p) +
              (D + 1) * chunkBits p =
              (2 * n + 3) + (idx0.val * stride + (c + 1) * (D + 1) * chunkBits p) := by ring
          rw [he, hwLen]; omega
        exact hmsgEnd1)).monoSB
      (S₂ := S_sc) (K₂ := K) (by rfl) (max_le hAK (max_le hpK hwK))
    refine WRuns.seq_step hsc2 (S₂ := S_ln)
      (fun rB ⟨hBC, hB11, hB15, hB16, hB21, hB18, hB17, hB19, hB20⟩ hBK => ?_) (by omega)
    have hB15' : rB (uL (gReg hU39 15)) =
        (2 * n + 3) + idx2.val * (C * (2 * (B - 1) + 2) * chunkBits p) := by
      rw [hB15]
    have hB17' : rB (uL (gReg hU39 17)) = st.2.1.val := by rw [hB17, hA17']
    have hB19' : rB (uL (gReg hU39 19)) = k := by rw [hB19, hA19']
    have hB20' : rB (uL (gReg hU39 20)) = vZ.val := by rw [hB20 rfl, hA20]
    let g1 := decodePoly p D (radixToFL93Msg p D (extractCopyFin hpPos C c hcC (MS idx1)))
    let wZ := coinToZMod ((extractCopyFin hpPos C c hcC (CS idx1)).cast (pow_one p))
    let acc2 := acc1 && decide ((∑ a : Fin B, g1.eval (a.val : ZMod p)) = claim1)
    let claim2 := g1.eval wZ
    have hln := @gridLineRoundProg_runs spec U hU L gridOf subSteps subPeak hValid x R_tot C c off
      T p k _ hBp hcC MS CS idx2 _ rB acc2 st.2.1 vZ wZ claim2
      hBC hB11 hB15' hB16 hB17' hB18 hB19' hB20' hB21 (by
        have hlt2 : idx1.val < R_tot := idx1.isLt
        have hmsgEnd2 : ((2 * n + 3) + idx1.val * stride + c * (D + 1) * chunkBits p) +
            (D + 1) * chunkBits p ≤ w.length + 1 := by
          have h1 : (c + 1) * (D + 1) * chunkBits p ≤ stride := by
            dsimp only [stride]
            exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_right _ hcC)
              (Nat.mul_le_mul_left C (by omega)))
          have h2 : idx1.val * stride + stride ≤ R_tot * stride := by
            have := Nat.mul_le_mul_right stride hlt2
            rw [Nat.succ_mul] at this; exact this
          have he : ((2 * n + 3) + idx1.val * stride + c * (D + 1) * chunkBits p) +
              (D + 1) * chunkBits p =
              (2 * n + 3) + (idx1.val * stride + (c + 1) * (D + 1) * chunkBits p) := by ring
          rw [he, hwLen]; omega
        dsimp only [D, stride] at hmsgEnd2; exact hmsgEnd2)
    have hIpNext_eq : (2 * n + 3) + idx2.val * (C * (2 * (B - 1) + 2) * chunkBits p) +
        c * (2 * (B - 1) + 1) * chunkBits p + (2 * (B - 1) + 1) * chunkBits p = ipAfter (k + 1) := by
      simp only [ipAfter, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, idx2, D, stride]
      ring
    rw [hIpNext_eq] at hln
    have hKln : max (maxRegVal rB)
        (max (p * (p + 1) + 2 * p + 4) (max (w.length + 2) (subPeak n + 2 * n + 2))) ≤ K :=
      max_le hBK (max_le hpK (max_le hwK hSPK))
    have hBssLn : B * (subSteps n * (w.length + 2) +
        7 * max (maxRegVal rB)
          (max (p * (p + 1) + 2 * p + 4) (max (w.length + 2) (subPeak n + 2 * n + 2)))) ≤
        B * (subSteps n * (w.length + 2) + 7 * K) :=
      Nat.mul_le_mul_left B (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hKln) _)
    refine hln.mono (fun rC ⟨hCC, hC11, hC15, hC16, hC17, hC18, hC19⟩ => ?_)
      (by dsimp only [S_layer, S_ln, w, B, n] at hBssLn ⊢; omega)
      hKln
    have hflStep :
        fl93RunLayersFrom p (gridOf x) T true r0Z 1 msFL csFL (k + 1) hk1T =
          fl93LayerStep p (gridOf x) k st.1 st.2.1 st.2.2
            (msFL ⟨3 * k, h3k0⟩) (msFL ⟨3 * k + 1, h3k1⟩) (msFL ⟨3 * k + 2, h3k2⟩)
            (csFL ⟨3 * k, h3k0⟩) (csFL ⟨3 * k + 1, h3k1⟩) (csFL ⟨3 * k + 2, h3k2⟩) := by
      unfold fl93RunLayersFrom
      exact fl93LayerStep_layer_indep spec hValid x (T - 1 - k) k st.1 st.2.1 st.2.2
        (msFL ⟨3 * k, h3k0⟩) (msFL ⟨3 * k + 1, h3k1⟩) (msFL ⟨3 * k + 2, h3k2⟩)
        (csFL ⟨3 * k, h3k0⟩) (csFL ⟨3 * k + 1, h3k1⟩) (csFL ⟨3 * k + 2, h3k2⟩)
    have hm0eq : decodePoly p (fl93MsgDeg 1 B) (msFL ⟨3 * k, h3k0⟩) = g0 :=
      fl93CastMsg_decodePoly hpPos _
    have hm1eq : decodePoly p (fl93MsgDeg 1 B) (msFL ⟨3 * k + 1, h3k1⟩) = g1 :=
      fl93CastMsg_decodePoly hpPos _
    have hm2eq : decodePoly p (fl93MsgDeg 1 B) (msFL ⟨3 * k + 2, h3k2⟩) =
        decodePoly p D (radixToFL93Msg p D (extractCopyFin hpPos C c hcC (MS idx2))) :=
      fl93CastMsg_decodePoly hpPos _
    have hU19_upd : ∀ j : Fin U, j.val ≠ 19 →
        Function.update (rC ∘ uL) (gReg hU39 19) (k + 1) j = rC (uL j) := fun j hj =>
      Function.update_of_ne (Fin.ne_of_val_ne hj) _ _
    have hGC_upd : GridConsts hU39 n c C off B T p
        (fun r => if h : r.val < U then Function.update (rC ∘ uL) (gReg hU39 19) (k + 1) ⟨r.val, h⟩
          else 0) :=
      hCC.of_agree fun j _ _ => by
        have hju : (uL j).val < U := j.isLt
        simp only [hju, ↓reduceDIte]
        exact hU19_upd j (by omega)
    refine ⟨⟨hGC_upd, hk1T, ?_, ?_, ?_, ?_, ?_⟩, hC19⟩
    · rw [hU19_upd _ (by simp), hC11]
    · rw [hU19_upd _ (by simp), hC15]; dsimp only [idx2, stride, D]; ring
    · rw [hU19_upd _ (by simp), hC16, hflStep]
      unfold fl93LayerStep
      dsimp only [st]
      refine congrArg (fun b : Bool => if b then (1 : ℕ) else 0) ?_
      dsimp only [B, n] at hm0eq hm1eq hm2eq ⊢
      rw [hm0eq, hm1eq, hm2eq]
      rfl
    · rw [hU19_upd _ (by simp), hC17, hflStep]
      unfold fl93LayerStep
      dsimp only [st]
      rfl
    · rw [hU19_upd _ (by simp), hC18, hflStep]
      unfold fl93LayerStep
      dsimp only [st]
      dsimp only [B, n] at hm2eq ⊢
      rw [hm2eq]
      rfl
  have hBodyRuns :
      WRuns (gridVerifierBody spec) w (2 * n + 3) (initABIRegs U hU4 n c C off)
        (fl93LayerPred p (gridOf x) T (gridEmbed (gridOf x).startCfg) 1 msFL csFL)
        (2 * n + 3)
        (fun _ => True)
        (gridStepCoeff spec subSteps subPeak n * W ^ 2) K := by
    unfold gridVerifierBody
    dsimp only
    have hwW : w.length + 2 ≤ W := by dsimp only [W]; omega
    have h1W2 : 1 ≤ W ^ 2 := by nlinarith only [h1W]
    let S_setup : ℕ :=
      spec.sizeExpr.stepBound n + spec.depthExpr.stepBound n +
        (compilerPrimeExpr spec).stepBound n +
        B * subSteps n * w.length + 2 * B * subSteps n +
        1000 * (PK + 2) ^ 2 * W ^ 2
    let S_loop : ℕ :=
      (T * (B * subSteps n + 8 * B * (PK + 1) + 6000 * (p + 2) ^ 7 + 20)) * W ^ 2 +
        7 * W ^ 2
    let S_base : ℕ := (B * subSteps n + 400 * (p + 2) ^ 7) * W ^ 2
    have hTotalStep :
        S_setup + (S_loop + (S_base + (20 * W ^ 2 + (20 * W ^ 2 + 50 * W ^ 2)))) ≤
          gridStepCoeff spec subSteps subPeak n * W ^ 2 := by
      have hS1 : spec.sizeExpr.stepBound n + spec.depthExpr.stepBound n +
          (compilerPrimeExpr spec).stepBound n ≤
          (spec.sizeExpr.stepBound n + spec.depthExpr.stepBound n +
            (compilerPrimeExpr spec).stepBound n) * W ^ 2 := Nat.le_mul_of_pos_right _ h1W2
      have hBss_setup : B * subSteps n * w.length + 2 * B * subSteps n ≤ B * subSteps n * W ^ 2 := by
        have he : B * subSteps n * w.length + 2 * B * subSteps n =
            B * subSteps n * (w.length + 2) := by ring
        rw [he]
        exact le_trans (Nat.mul_le_mul_left _ hwW) (Nat.mul_le_mul_left _ hW_sq)
      have hExpand : gridStepCoeff spec subSteps subPeak n * W ^ 2 =
          (spec.sizeExpr.stepBound n + spec.depthExpr.stepBound n +
            (compilerPrimeExpr spec).stepBound n) * W ^ 2 +
          T * (B * subSteps n + 8 * B * (PK + 1) + 6000 * (p + 2) ^ 7 + 20) * W ^ 2 +
          2 * B * subSteps n * W ^ 2 + 500 * (p + 2) ^ 7 * W ^ 2 +
          1500 * (PK + 2) ^ 2 * W ^ 2 + 500 * W ^ 2 := by
        dsimp only [gridStepCoeff]; ring
      have hSbase : S_base = B * subSteps n * W ^ 2 + 400 * (p + 2) ^ 7 * W ^ 2 := by
        dsimp only [S_base]; ring
      have h2B : B * subSteps n * W ^ 2 + B * subSteps n * W ^ 2 = 2 * B * subSteps n * W ^ 2 := by ring
      have h500p : 400 * (p + 2) ^ 7 * W ^ 2 ≤ 500 * (p + 2) ^ 7 * W ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have h1500p : 1000 * (PK + 2) ^ 2 * W ^ 2 ≤ 1500 * (PK + 2) ^ 2 * W ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have hT_assoc : (T * (B * subSteps n + 8 * B * (PK + 1) + 6000 * (p + 2) ^ 7 + 20)) * W ^ 2 =
          T * (B * subSteps n + 8 * B * (PK + 1) + 6000 * (p + 2) ^ 7 + 20) * W ^ 2 := rfl
      rw [hExpand, hSbase]
      dsimp only [S_setup, S_loop]
      omega
    refine WRuns.seq_step hSetup
      (S₂ := S_loop + (S_base + (20 * W ^ 2 + (20 * W ^ 2 + 50 * W ^ 2))))
      (fun rS ⟨hSC, hS11, hS15, hS16, hS17, hS18⟩ hSK => ?_) hTotalStep
    have hinitLoop : LoopInv 0 (Function.update (rS ∘ uL) (gReg hU39 19) 0) := by
      have hGC0 : GridConsts hU39 n c C off B T p
          (fun r => if h : r.val < U then Function.update (rS ∘ uL) (gReg hU39 19) 0 ⟨r.val, h⟩
            else 0) :=
        hSC.of_agree fun j hj _ => by
          have hju : (uL j).val < U := j.isLt
          simp only [hju, ↓reduceDIte]
          change Function.update (rS ∘ uL) (gReg hU39 19) 0 j = (rS ∘ uL) j
          exact Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [gReg]; omega)) _ _
      refine ⟨hGC0, Nat.zero_le T, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hS11]; rfl
      · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hS15]; ring
      · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hS16]; rfl
      · dsimp only [fl93RunLayersFrom]; rw [Function.update_of_ne gReg_ne, Function.comp_apply, hS17]
        dsimp only [r0] at hr0_val; rw [hr0_val]
      · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hS18, ← h1Z]; rfl
    have hLoopNhs : NoHighScratch (9 + 2)
        (gridSumCheckRoundProg hU39 (gReg hU39 20) ;;
         gridSumCheckRoundProg hU39 (gReg hU39 21) ;;
         gridLineRoundProg spec hU) :=
      NoHighScratch.seq (gridSumCheckRoundProg_nhs _ _)
        (NoHighScratch.seq (gridSumCheckRoundProg_nhs _ _) (gridLineRoundProg_nhs spec hU hValid.step_nhs))
    have hloop := wForLoopU_runs_pres (gReg hU39 19) (gReg hU39 5) 2 _ hLoopNhs
      (fun _ => true) ipAfter LoopInv (S_body := S_layer) (K := K) rfl hSK hinitLoop
      (fun k cur hk => h_layer_runs k cur (by dsimp only [T, n]; rw [← hSC.rT_eq]; exact hk))
    dsimp only at hloop
    rw [hSC.rT_eq, show (List.range T).all (fun _ => true) = true by simp] at hloop
    have hLoopSB : T * (S_layer + 3) + 7 * T + 7 ≤ S_loop :=
      gridVerifier_loopSB_le p B T (subSteps n) w.length PK K W hp2 hwW h1W hW_sq hK_W
    refine WRuns.seq_step (hloop.monoSB hLoopSB le_rfl)
      (S₂ := S_base + (20 * W ^ 2 + (20 * W ^ 2 + 50 * W ^ 2)))
      (fun rL ⟨⟨hLC, hkT, hL11, _, hL16, hL17, hL18⟩, _⟩ hLK => ?_) le_rfl
    dsimp only [Function.comp_apply] at hL11 hL16 hL17 hL18
    have hLConst : GridConsts hU39 n c C off B T p rL := (hGC_lift rL).mp hLC
    let stT := fl93RunLayersFrom p (gridOf x) T true r0Z 1 msFL csFL T hkT
    have hL16' : rL (uL (gReg hU39 16)) = if stT.1 then 1 else 0 := hL16
    have hL17' : rL (uL (gReg hU39 17)) = stT.2.1.val := hL17
    have hL18' : rL (uL (gReg hU39 18)) = stT.2.2.val := hL18
    have hIpT : ipAfter T ≤ w.length + 1 := hipAfter_le T hkT
    have sBase := (gridBaseCheckProg_runs spec hU hValid hBp _ rL stT.1 stT.2.1 stT.2.2
      hLConst hL11 hL16' hL17' hL18' hIpT).monoSB
      (S₂ := S_base)
      (by
        dsimp only [S_base]
        have h1 : B * (subSteps n * (w.length + 2)) ≤ B * subSteps n * W := by
          have := Nat.mul_le_mul_left (B * subSteps n) hwW; nlinarith only [this]
        have h2 : 400 * (p + 2) ^ 7 ≤ 400 * (p + 2) ^ 7 * W := Nat.le_mul_of_pos_right _ h1W
        have h3 : (B * subSteps n + 400 * (p + 2) ^ 7) * W ≤
            (B * subSteps n + 400 * (p + 2) ^ 7) * W ^ 2 := Nat.mul_le_mul_left _ hW_sq
        nlinarith only [h1, h2, h3])
      (max_le hLK (max_le hpK (max_le hwK hSPK)))
    refine WRuns.seq_step sBase (S₂ := 20 * W ^ 2 + (20 * W ^ 2 + 50 * W ^ 2))
      (fun rB ⟨hBC, hB11, hB16⟩ hBK => ?_) le_rfl
    have hPredEq : (stT.1 && decide (layerLDE p (gridOf x) 0 (fun _ => stT.2.1) = stT.2.2)) =
        fl93LayerPred p (gridOf x) T (gridEmbed (gridOf x).startCfg) 1 msFL csFL := by
      have h := fl93LayerPred_m1_eq_runLayers (gridOf x) T r0Z 1 msFL csFL
      rw [hGridEmbed_eq] at h
      exact h.symm
    rw [hPredEq] at hB16
    have hIpTW : ipAfter T ≤ W := by dsimp only [W]; omega
    have sRw := (wRewindLeftU_runs (gReg hU39 11) w (ipAfter T) rB (by rw [hB11])).monoSB
      (S₂ := 20 * W ^ 2) (by rw [hB11]; nlinarith only [hIpTW, h1W, hW_sq]) hBK
    refine WRuns.seq_step sRw (S₂ := 20 * W ^ 2 + 50 * W ^ 2)
      (fun rW hrW hWK => ?_) le_rfl
    have hW10 : rW (uL (gReg hU39 10)) = 2 * n + 3 := (hrW _).trans hBC.rStartIp_eq
    have hW16 : rW (uL (gReg hU39 16)) =
        if fl93LayerPred p (gridOf x) T (gridEmbed (gridOf x).startCfg) 1 msFL csFL then 1 else 0 :=
      (hrW _).trans hB16
    have hSkipLe : 0 + rW (uL (gReg hU39 10)) ≤ w.length + 1 := by
      rw [hW10, hwLen]; omega
    have h2n3W : 2 * n + 3 ≤ W := by dsimp only [W]; rw [hwLen]; omega
    have sSk := (wSkipRightU_runs (gReg hU39 10) w 0 rW hSkipLe).monoSB
      (S₂ := 20 * W ^ 2) (by rw [hW10]; nlinarith only [h2n3W, h1W, hW_sq]) hWK
    have h0_2n3 : 0 + rW (uL (gReg hU39 10)) = 2 * n + 3 := by rw [hW10, Nat.zero_add]
    rw [h0_2n3] at sSk
    refine WRuns.seq_step sSk (S₂ := 50 * W ^ 2) (fun rF hrF hFK => ?_) le_rfl
    have hF16 : rF (uL (gReg hU39 16)) =
        if fl93LayerPred p (gridOf x) T (gridEmbed (gridOf x).startCfg) 1 msFL csFL then 1 else 0 :=
      (hrF _).trans hW16
    refine (wIfZeroU_runs (gReg hU39 16) .fail .skip w (2 * n + 3) rF
      (ok' := fl93LayerPred p (gridOf x) T (gridEmbed (gridOf x).startCfg) 1 msFL csFL)
      (ip' := 2 * n + 3) (P := fun _ => True) (S_br := 1) hFK
      (fun hz _ _ hK' => by
        have hfalse : fl93LayerPred p (gridOf x) T (gridEmbed (gridOf x).startCfg) 1 msFL csFL = false := by
          rw [hF16] at hz
          cases hf : fl93LayerPred p (gridOf x) T (gridEmbed (gridOf x).startCfg) 1 msFL csFL
          · rfl
          · simp [hf] at hz
        rw [hfalse]
        exact ⟨rfl, fun _ => rfl, fun _ => trivial, Nat.zero_le 1, hK'⟩)
      (fun hnz _ _ hK' => by
        have htrue : fl93LayerPred p (gridOf x) T (gridEmbed (gridOf x).startCfg) 1 msFL csFL = true := by
          rw [hF16] at hnz
          cases ht : fl93LayerPred p (gridOf x) T (gridEmbed (gridOf x).startCfg) 1 msFL csFL
          · simp [ht] at hnz
          · rfl
        rw [htrue]
        exact ⟨rfl, fun _ => rfl, fun _ => trivial, Nat.zero_le 1, hK'⟩)).mono (fun _ h => h) (by
          have h16le : rF (uL (gReg hU39 16)) ≤ 1 := by rw [hF16]; split_ifs <;> omega
          nlinarith only [h16le, h1W2]) le_rfl
  exact ⟨hBodyRuns.ok_eq, fun h => hBodyRuns.inPos_eq (hBodyRuns.ok_eq.symm.trans h),
    hBodyRuns.peak_le, hBodyRuns.steps_le⟩

private theorem encIPTranscript_cast (r mB cB : ℕ) :
    ∀ {mC₁ mC₂ cC₁ cC₂ : ℕ} (hm : mC₁ = mC₂) (hc : cC₁ = cC₂)
      (ms : Fin r → Fin (mB ^ mC₁)) (cs : Fin r → Fin (cB ^ cC₁)),
      encIPTranscript r mB mC₂ cB cC₂
        (fun i => (ms i).cast (congrArg (mB ^ ·) hm))
        (fun i => (cs i).cast (congrArg (cB ^ ·) hc)) =
        encIPTranscript r mB mC₁ cB cC₁ ms cs
  | _, _, _, _, rfl, rfl, _, _ => rfl

/-- `RunsWithin` certificate proving that `compileGridToClockedIP spec` executes in physical
`SHL65.OfflineSpaceTM` time `gridMinTime` and work space `gridMinSpace` while respecting the
4-register parallel-repetition ABI. -/
theorem compileGridToClockedIP_runsWithin (spec : UniformGridSpec) {L : Word → Bool}
    {gridOf : (x : Word) → AltGridMachine 1 (spec.sizeExpr.eval x.length)}
    {subSteps subPeak : ℕ → ℕ} (hValid : spec.Valid L gridOf subSteps subPeak) :
    (compileGridToClockedIP spec).RunsWithin
      (gridMinTime spec subSteps subPeak) (gridMinSpace spec subPeak) := by
  let V := compileGridToClockedIP spec
  refine ⟨gridVerifierBody_wf spec hValid, fun n => ?_, gridMinSpace spec subPeak,
    fun n => ⟨le_max_left 2 _, le_rfl⟩, fun n => ?_, ?_, ?_⟩
  · have hp2 := (fl93PrimeExpr_spec spec.sizeExpr spec.depthExpr n).2.1
    dsimp only [V, compileGridToClockedIP, ClockedPublicCoinIPVerifier.msgBase,
      ClockedPublicCoinIPVerifier.coinBase, compilerPrimeExpr]
    exact ⟨by omega, by omega⟩
  · have hS0_lt : gridDirPeak spec subPeak n < 2 ^ (gridMinSpace spec subPeak n - 1) := by
      have hclog := Nat.le_pow_clog Nat.one_lt_two (gridDirPeak spec subPeak n + 1)
      have hpow : 2 ^ Nat.clog 2 (gridDirPeak spec subPeak n + 1) ≤
          2 ^ (gridMinSpace spec subPeak n - 1) := by
        apply Nat.pow_le_pow_right (by decide)
        dsimp only [gridMinSpace]
        omega
      omega
    have hPK_le_Dir : gridPeakBase spec subPeak n ≤ gridDirPeak spec subPeak n := by
      dsimp only [gridDirPeak]; omega
    have hDepthPK : spec.depthExpr.peakBound n ≤ gridPeakBase spec subPeak n := by
      dsimp only [gridPeakBase]
      repeat first | exact le_rfl | exact le_max_left _ _ | refine le_max_of_le_right ?_
    have h3T_PK : 3 * spec.depthExpr.eval n + 2 ≤ gridPeakBase spec subPeak n := by
      dsimp only [gridPeakBase]
      repeat first | exact le_rfl | exact le_max_left _ _ | refine le_max_of_le_right ?_
    have hn3_PK : max n 3 + 2 ≤ gridPeakBase spec subPeak n := by
      dsimp only [gridPeakBase]
      repeat first | exact le_rfl | exact le_max_left _ _ | refine le_max_of_le_right ?_
    refine ⟨?_, ?_⟩
    · dsimp only [V, compileGridToClockedIP, ParamExpr.peakBound, ParamExpr.eval]
      omega
    · have hp2 : 2 ≤ (compilerPrimeExpr spec).eval n :=
        (fl93PrimeExpr_spec spec.sizeExpr spec.depthExpr n).2.1
      have hp7 : 16384 ≤ ((compilerPrimeExpr spec).eval n + 2) ^ 7 := by
        have := Nat.pow_le_pow_left (show 4 ≤ (compilerPrimeExpr spec).eval n + 2 by omega) 7
        omega
      have hStep_le : V.roundsExpr.stepBound n ≤ gridStepCoeff spec subSteps subPeak n := by
        have hT_mul : 22 * (spec.depthExpr.eval n + 1) * (3 + 1) + 20 ≤
            spec.depthExpr.eval n * (6000 * ((compilerPrimeExpr spec).eval n + 2) ^ 7) + 500 := by
          nlinarith only [hp7]
        have hT_split : spec.depthExpr.eval n * (spec.sizeExpr.eval n * subSteps n +
            8 * spec.sizeExpr.eval n * (gridPeakBase spec subPeak n + 1) +
            6000 * ((compilerPrimeExpr spec).eval n + 2) ^ 7 + 20) =
            spec.depthExpr.eval n * (spec.sizeExpr.eval n * subSteps n +
              8 * spec.sizeExpr.eval n * (gridPeakBase spec subPeak n + 1) + 20) +
            spec.depthExpr.eval n * (6000 * ((compilerPrimeExpr spec).eval n + 2) ^ 7) := by ring
        dsimp only [V, compileGridToClockedIP, ParamExpr.stepBound, ParamExpr.eval, gridStepCoeff]
        omega
      have hWdir : 1 ≤ 3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2 := by omega
      have hWdir2 : 1 ≤ (3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2) ^ 2 := by
        nlinarith only [hWdir]
      have hS0m : 1 ≤ 2 * (gridMinSpace spec subPeak n - 1) + 5 := by omega
      dsimp only [gridMinTime]
      calc (compileGridToClockedIP spec).roundsExpr.stepBound n
          ≤ gridStepCoeff spec subSteps subPeak n := hStep_le
        _ ≤ gridStepCoeff spec subSteps subPeak n *
              (3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2) ^ 2 :=
            Nat.le_mul_of_pos_right _ hWdir2
        _ ≤ (5 * n + 6 + gridStepCoeff spec subSteps subPeak n *
              (3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2) ^ 2) *
              (2 * (gridMinSpace spec subPeak n - 1) + 5) + 2 + 1 := by
            have hM := Nat.le_mul_of_pos_right
              (5 * n + 6 + gridStepCoeff spec subSteps subPeak n *
                (3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2) ^ 2) hS0m
            omega
  · intro x hMB hCB C c R_tot off hC hc hoff MS CS
    let n := x.length
    let B := spec.sizeExpr.eval n
    let T := spec.depthExpr.eval n
    let p := (compilerPrimeExpr spec).eval n
    have hpPos : 0 < p := (fl93PrimeExpr_spec spec.sizeExpr spec.depthExpr n).1.pos
    have hRoundsComm : V.rounds x.length = 3 * T := by
      dsimp only [V, compileGridToClockedIP, ClockedPublicCoinIPVerifier.rounds, ParamExpr.eval, T, n]
      exact Nat.mul_comm _ 3
    have hoff' : off + 3 * T ≤ R_tot := by rw [← hRoundsComm]; exact hoff
    have hGen := gridVerifierBody_runs spec hValid hC hc hoff' MS CS
    dsimp only at hGen
    let ms : Fin (V.rounds n) → Fin (V.msgCard n) :=
      fun i => extractCopyFin hMB C c hc
        (MS ⟨off + i.val, by have := i.isLt; exact lt_of_lt_of_le (Nat.add_lt_add_left this off) hoff⟩)
    let cs : Fin (V.rounds n) → Fin (V.coinCard n) :=
      fun i => extractCopyFin hCB C c hc
        (CS ⟨off + i.val, by have := i.isLt; exact lt_of_lt_of_le (Nat.add_lt_add_left this off) hoff⟩)
    let ms' : Fin (T * 3) → Fin (p ^ (1 * (2 * (B - 1) + 1))) :=
      fun i => (ms i).cast (congrArg (p ^ ·) (one_mul _).symm)
    let cs' : Fin (T * 3) → Fin (p ^ (1 * 1)) :=
      fun i => (cs i).cast (congrArg (p ^ ·) (one_mul _).symm)
    have hDir := gridVerifierBody_runs spec hValid (C := 1) (c := 0) (R_tot := T * 3) (off := 0)
      le_rfl (by decide) (by rw [Nat.zero_add, Nat.mul_comm]) ms' cs'
    dsimp only at hDir
    have hwEq : encInputPrefix x ++
        encIPTranscript (T * 3) p (1 * (2 * (B - 1) + 1)) p (1 * 1) ms' cs' =
        encInputPrefix x ++
          encIPTranscript (V.rounds n) (V.msgBase n) (V.msgChunks n)
            (V.coinBase n) (V.coinChunks n) ms cs := by
      congr 1
      exact encIPTranscript_cast (T * 3) p p (one_mul _).symm (one_mul _).symm ms cs
    have hDecOk : V.decideAt x ms cs =
        @fl93LayerPred 1 _ p ⟨hpPos.ne'⟩ (gridOf x) T (gridEmbed (gridOf x).startCfg) 1
          (fun i => fl93CastMsg hpPos
            (extractCopyFin hpPos 1 0 (by decide) (ms' ⟨0 + i.val, by omega⟩)))
          (fun i => (extractCopyFin hpPos 1 0 (by decide)
            (cs' ⟨0 + i.val, by omega⟩)).cast (pow_one p)) := by
      unfold ClockedPublicCoinIPVerifier.decideAt
      change ((gridVerifierBody spec).eval _ (2 * n + 3)
        (initABIRegs V.numRegs V.numRegs_ge n 0 1 0)).ok = _
      rw [← hwEq]
      exact hDir.1
    have hmsEq :
        (fun i : Fin (T * 3) =>
          fl93CastMsg hpPos (extractCopyFin hpPos 1 0 (by decide) (ms' ⟨0 + i.val, by omega⟩))) =
        (fun i : Fin (T * 3) =>
          fl93CastMsg hpPos (extractCopyFin hpPos C c hc
            (MS ⟨off + i.val, by have := i.isLt; have := Nat.mul_comm T 3; omega⟩))) := by
      funext i
      congr 1
      rw [extractCopyFin_one]
      apply Fin.ext
      simp only [ms', Fin.val_cast, ms, Nat.zero_add]
      rfl
    have hcsEq :
        (fun i : Fin (T * 3) =>
          (extractCopyFin hpPos 1 0 (by decide) (cs' ⟨0 + i.val, by omega⟩)).cast (pow_one p)) =
        (fun i : Fin (T * 3) =>
          (extractCopyFin hpPos C c hc
            (CS ⟨off + i.val, by have := i.isLt; have := Nat.mul_comm T 3; omega⟩)).cast
            (pow_one p)) := by
      funext i
      rw [extractCopyFin_one]
      apply Fin.ext
      simp only [cs', Fin.val_cast, cs, Nat.zero_add]
      rfl
    rw [hmsEq, hcsEq] at hDecOk
    have hS0_lt : gridDirPeak spec subPeak n < 2 ^ (gridMinSpace spec subPeak n - 1) := by
      have hclog := Nat.le_pow_clog Nat.one_lt_two (gridDirPeak spec subPeak n + 1)
      have hpow : 2 ^ Nat.clog 2 (gridDirPeak spec subPeak n + 1) ≤
          2 ^ (gridMinSpace spec subPeak n - 1) := by
        apply Nat.pow_le_pow_right (by decide)
        dsimp only [gridMinSpace]
        omega
      omega
    have hPK_lt : gridPeakBase spec subPeak n ≤ 2 ^ (gridMinSpace spec subPeak n - 1) := by
      have : gridPeakBase spec subPeak n ≤ gridDirPeak spec subPeak n := by
        dsimp only [gridDirPeak]; omega
      omega
    have hStep_lt : gridStepCoeff spec subSteps subPeak n ≤ gridMinTime spec subSteps subPeak n + 1 := by
      have hWdir : 1 ≤ 3 * T + 1 + gridDirPeak spec subPeak n + 2 := by omega
      have hWdir2 : 1 ≤ (3 * T + 1 + gridDirPeak spec subPeak n + 2) ^ 2 := by
        nlinarith only [hWdir]
      have hS0m : 1 ≤ 2 * (gridMinSpace spec subPeak n - 1) + 5 := by omega
      dsimp only [gridMinTime]
      calc gridStepCoeff spec subSteps subPeak n
          ≤ gridStepCoeff spec subSteps subPeak n *
              (3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2) ^ 2 := by
            simpa [T] using Nat.le_mul_of_pos_right (gridStepCoeff spec subSteps subPeak n) hWdir2
        _ ≤ (5 * n + 6 + gridStepCoeff spec subSteps subPeak n *
              (3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2) ^ 2) *
              (2 * (gridMinSpace spec subPeak n - 1) + 5) + 2 + 1 := by
            have hM := Nat.le_mul_of_pos_right
              (5 * n + 6 + gridStepCoeff spec subSteps subPeak n *
                (3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2) ^ 2) hS0m
            omega
    refine ⟨hGen.1.trans hDecOk.symm, hGen.2.1, ?_, ?_⟩
    · refine le_trans hGen.2.2.1 ?_
      have hPK_ge1 : 1 ≤ gridPeakBase spec subPeak n := by
        dsimp only [gridPeakBase]
        have : 2 * n + 6 ≤ gridPeakBase spec subPeak n := by
          dsimp only [gridPeakBase]
          repeat first | exact le_rfl | exact le_max_left _ _ | refine le_max_of_le_right ?_
        omega
      have hCR : gridPeakBase spec subPeak n * C + R_tot ≤
          2 ^ (gridMinSpace spec subPeak n - 1) * (C * (R_tot + 1) + 1) := by
        have hCR' : C + R_tot ≤ C * (R_tot + 1) + 1 := by nlinarith only [hC]
        calc gridPeakBase spec subPeak n * C + R_tot
            ≤ gridPeakBase spec subPeak n * C + gridPeakBase spec subPeak n * R_tot := by
              nlinarith only [hPK_ge1]
          _ = gridPeakBase spec subPeak n * (C + R_tot) := by ring
          _ ≤ gridPeakBase spec subPeak n * (C * (R_tot + 1) + 1) := Nat.mul_le_mul_left _ hCR'
          _ ≤ 2 ^ (gridMinSpace spec subPeak n - 1) * (C * (R_tot + 1) + 1) :=
              Nat.mul_le_mul_right _ hPK_lt
      dsimp only [V, compileGridToClockedIP, ClockedPublicCoinIPVerifier.msgBase,
        ClockedPublicCoinIPVerifier.msgChunks, ClockedPublicCoinIPVerifier.coinBase,
        ClockedPublicCoinIPVerifier.coinChunks, ParamExpr.eval, n] at hGen hCR ⊢
      omega
    · exact le_trans hGen.2.2.2 (Nat.mul_le_mul_right _ hStep_lt)
  · intro x ms cs
    let n := x.length
    let B := spec.sizeExpr.eval n
    let T := spec.depthExpr.eval n
    let p := (compilerPrimeExpr spec).eval n
    let ms' : Fin (T * 3) → Fin (p ^ (1 * (2 * (B - 1) + 1))) :=
      fun i => (ms i).cast (congrArg (p ^ ·) (one_mul _).symm)
    let cs' : Fin (T * 3) → Fin (p ^ (1 * 1)) :=
      fun i => (cs i).cast (congrArg (p ^ ·) (one_mul _).symm)
    have hDir := gridVerifierBody_runs spec hValid (C := 1) (c := 0) (R_tot := T * 3) (off := 0)
      le_rfl (by decide) (by rw [Nat.zero_add, Nat.mul_comm]) ms' cs'
    dsimp only at hDir
    have hwEq : encInputPrefix x ++
        encIPTranscript (T * 3) p (1 * (2 * (B - 1) + 1)) p (1 * 1) ms' cs' =
        encInputPrefix x ++
          encIPTranscript (V.rounds n) (V.msgBase n) (V.msgChunks n)
            (V.coinBase n) (V.coinChunks n) ms cs := by
      congr 1
      exact encIPTranscript_cast (T * 3) p p (one_mul _).symm (one_mul _).symm ms cs
    let w := encInputPrefix x ++
      encIPTranscript (V.rounds n) (V.msgBase n) (V.msgChunks n)
        (V.coinBase n) (V.coinChunks n) ms cs
    have hwLen : w.length ≤ 2 * n + 2 + 6 * T * p ^ 2 := by
      dsimp only [w]
      have hTrLen := encIPTranscript_length (V.rounds n) (V.msgBase n) (V.msgChunks n)
        (V.coinBase n) (V.coinChunks n) ms cs
      rw [List.length_append, encInputPrefix_length, hTrLen]
      dsimp only [V, compileGridToClockedIP, ClockedPublicCoinIPVerifier.rounds,
        ClockedPublicCoinIPVerifier.msgBase, ClockedPublicCoinIPVerifier.msgChunks,
        ClockedPublicCoinIPVerifier.coinBase, ClockedPublicCoinIPVerifier.coinChunks, ParamExpr.eval]
      have hpsp := fl93PrimeExpr_spec spec.sizeExpr spec.depthExpr n
      have hBp : B ≤ p := hpsp.2.2.1
      have hB1 : 1 ≤ B := hValid.size_pos n
      have hCBp : chunkBits p ≤ p := by
        dsimp only [p, compilerPrimeExpr]; rw [hpsp.2.2.2.2.2]; exact clog2_le_self _
      have hchk1 : ((2 * (B - 1) + 1) * chunkBits p + 1 * chunkBits p) =
          (2 * (B - 1) + 2) * chunkBits p := by ring
      have hchk2 : (2 * (B - 1) + 2) * chunkBits p ≤ (2 * p) * p :=
        Nat.mul_le_mul (by dsimp only [B] at hBp hB1 ⊢; omega) hCBp
      have hmul : T * 3 * ((2 * (B - 1) + 2) * chunkBits p) ≤ T * 3 * (2 * p * p) :=
        Nat.mul_le_mul_left (T * 3) hchk2
      have heq : T * 3 * (2 * p * p) = 6 * T * p ^ 2 := by ring
      have hTot : T * 3 * ((2 * (B - 1) + 2) * chunkBits p) ≤ 6 * T * p ^ 2 := by
        rw [← heq]; exact hmul
      dsimp only [B, T, p] at hchk1 hTot ⊢
      rw [hchk1]; omega
    have hS0_lt : gridDirPeak spec subPeak n < 2 ^ (gridMinSpace spec subPeak n - 1) := by
      have hclog := Nat.le_pow_clog Nat.one_lt_two (gridDirPeak spec subPeak n + 1)
      have hpow : 2 ^ Nat.clog 2 (gridDirPeak spec subPeak n + 1) ≤
          2 ^ (gridMinSpace spec subPeak n - 1) := by
        apply Nat.pow_le_pow_right (by decide)
        dsimp only [gridMinSpace]
        omega
      omega
    have hn_le_Dir : n ≤ gridDirPeak spec subPeak n := by
      have h2n6 : 2 * n + 6 ≤ gridPeakBase spec subPeak n := by
        dsimp only [gridPeakBase]
        exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
      dsimp only [gridDirPeak]; omega
    have hPK_ge6 : 6 ≤ gridPeakBase spec subPeak n := by
      have h2n6 : 2 * n + 6 ≤ gridPeakBase spec subPeak n := by
        dsimp only [gridPeakBase]
        exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
      omega
    have hW_le : 1 * (T * 3 + 1) + w.length + 2 ≤
        3 * T + 1 + gridDirPeak spec subPeak n + 2 := by
      dsimp only [gridDirPeak, n, T, p] at hwLen ⊢
      omega
    have hStep_le : ((gridVerifierBody spec).eval w (2 * n + 3)
        (initABIRegs V.numRegs V.numRegs_ge n 0 1 0)).steps ≤
        gridStepCoeff spec subSteps subPeak n * (3 * T + 1 + gridDirPeak spec subPeak n + 2) ^ 2 := by
      have hDsteps := hDir.2.2.2
      rw [hwEq] at hDsteps
      exact le_trans hDsteps (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW_le 2))
    refine ⟨?_, ?_⟩
    · have hDpeak := hDir.2.2.1
      rw [hwEq] at hDpeak
      have hpk_le : ((gridVerifierBody spec).eval w (2 * n + 3)
          (initABIRegs V.numRegs V.numRegs_ge n 0 1 0)).peak ≤ gridDirPeak spec subPeak n := by
        dsimp only [gridDirPeak, n, B, T, p, V, w, compileGridToClockedIP] at hwLen hDpeak ⊢
        omega
      dsimp only [n, B, T, p, V, w, compileGridToClockedIP] at hpk_le hS0_lt hn_le_Dir ⊢
      omega
    · dsimp only [gridMinTime, n, T] at hStep_le ⊢
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left hStep_le _)) 2

/-- **Stage-2 Core Flagship Compilation Theorem (`compileGridToClockedIP_inClockedIP`):**
Every language `L` decided by a valid univariate alternating grid specification `spec : UniformGridSpec`
with evaluation hooks in `NoHighScratch 10` belongs to `InClockedPublicCoinIP_Perfect` backed by a
single uniform physical `SHL65.OfflineSpaceTM` verifier running in time `gridMinTime` and work space
`gridMinSpace`. -/
theorem compileGridToClockedIP_inClockedIP (spec : UniformGridSpec) {L : Word → Bool}
    {gridOf : (x : Word) → AltGridMachine 1 (spec.sizeExpr.eval x.length)}
    {subSteps subPeak : ℕ → ℕ} (hValid : spec.Valid L gridOf subSteps subPeak) :
    InClockedPublicCoinIP_Perfect
      (gridMinTime spec subSteps subPeak)
      (gridMinSpace spec subPeak)
      (fun n => 3 * spec.depthExpr.eval n)
      (fun n => (2 * (spec.sizeExpr.eval n - 1) + 1) * chunkBits ((compilerPrimeExpr spec).eval n))
      (fun n => chunkBits ((compilerPrimeExpr spec).eval n))
      L := by
  let V := compileGridToClockedIP spec
  have hRuns := compileGridToClockedIP_runsWithin spec hValid
  refine ⟨V, hRuns, fun n => ?_, fun x => ?_⟩
  · dsimp only [V, compileGridToClockedIP, ClockedPublicCoinIPVerifier.rounds,
      ClockedPublicCoinIPVerifier.msgBase, ClockedPublicCoinIPVerifier.msgChunks,
      ClockedPublicCoinIPVerifier.coinBase, ClockedPublicCoinIPVerifier.coinChunks, ParamExpr.eval]
    refine ⟨by omega, le_rfl, by rw [one_mul]⟩
  · let n := x.length
    let B := spec.sizeExpr.eval n
    let T := spec.depthExpr.eval n
    let p := (compilerPrimeExpr spec).eval n
    have hpsp := fl93PrimeExpr_spec spec.sizeExpr spec.depthExpr n
    have hpPrime : Nat.Prime p := hpsp.1
    have : Fact (Nat.Prime p) := ⟨hpPrime⟩
    have hpPos : 0 < p := hpPrime.pos
    have hB1 : 1 ≤ B := hValid.size_pos n
    have hBp : B ≤ p := hpsp.2.2.1
    have hT_eq : (gridOf x).timeBound = T := hValid.time_eq x
    let eM : Fin (V.msgCard n) ≃ Fin (p ^ (fl93MsgDeg 1 B + 1)) :=
      (finCongr (by
        dsimp only [V, compileGridToClockedIP, ClockedPublicCoinIPVerifier.msgCard,
          ClockedPublicCoinIPVerifier.msgBase, ClockedPublicCoinIPVerifier.msgChunks, ParamExpr.eval])).trans
        ((radixToFL93Msg p (2 * (B - 1))).trans (finCongr (by rw [fl93MsgDeg_m1])))
    let eC : Fin (V.coinCard n) ≃ Fin p :=
      finCongr (by
        dsimp only [V, compileGridToClockedIP, ClockedPublicCoinIPVerifier.coinCard,
          ClockedPublicCoinIPVerifier.coinBase, ClockedPublicCoinIPVerifier.coinChunks, ParamExpr.eval]
        rw [pow_one])
    have hProbEq : optProverProb (V.toPublicCoinVerifier hRuns x) =
        optProverProb (fl93ArithVerifier (gridOf x) p) := by
      unfold optProverProb ClockedPublicCoinIPVerifier.toPublicCoinVerifier fl93ArithVerifier
      dsimp only
      have hRounds : V.rounds n = (gridOf x).timeBound * (2 * 1 + 1) := by
        dsimp only [V, compileGridToClockedIP, ClockedPublicCoinIPVerifier.rounds, ParamExpr.eval]
        rw [hT_eq]
      have hPredEq : ∀ (ms : Fin (V.rounds n) → Fin (V.msgCard n))
          (cs : Fin (V.rounds n) → Fin (V.coinCard n)),
          V.decideAt x ms cs =
            fl93LayerPred p (gridOf x) (gridOf x).timeBound (gridEmbed (gridOf x).startCfg) 1
              (fun i => eM (ms (i.cast hRounds.symm)))
              (fun i => eC (cs (i.cast hRounds.symm))) := by
        intro ms cs
        let ms' : Fin (T * 3) → Fin (p ^ (1 * (2 * (B - 1) + 1))) :=
          fun i => (ms i).cast (congrArg (p ^ ·) (one_mul _).symm)
        let cs' : Fin (T * 3) → Fin (p ^ (1 * 1)) :=
          fun i => (cs i).cast (congrArg (p ^ ·) (one_mul _).symm)
        have hDir := gridVerifierBody_runs spec hValid (C := 1) (c := 0) (R_tot := T * 3) (off := 0)
          le_rfl (by decide) (by rw [Nat.zero_add, Nat.mul_comm]) ms' cs'
        dsimp only at hDir
        have hwEq : encInputPrefix x ++
            encIPTranscript (T * 3) p (1 * (2 * (B - 1) + 1)) p (1 * 1) ms' cs' =
            encInputPrefix x ++
              encIPTranscript (V.rounds n) (V.msgBase n) (V.msgChunks n)
                (V.coinBase n) (V.coinChunks n) ms cs := by
          congr 1
          exact encIPTranscript_cast (T * 3) p p (one_mul _).symm (one_mul _).symm ms cs
        have hDec : V.decideAt x ms cs =
            fl93LayerPred p (gridOf x) T (gridEmbed (gridOf x).startCfg) 1
              (fun i => fl93CastMsg hpPos
                (extractCopyFin hpPos 1 0 (by decide) (ms' ⟨0 + i.val, by omega⟩)))
              (fun i => (extractCopyFin hpPos 1 0 (by decide)
                (cs' ⟨0 + i.val, by omega⟩)).cast (pow_one p)) := by
          unfold ClockedPublicCoinIPVerifier.decideAt
          change ((gridVerifierBody spec).eval _ (2 * n + 3)
            (initABIRegs V.numRegs V.numRegs_ge n 0 1 0)).ok = _
          rw [← hwEq]
          exact hDir.1
        rw [hDec]
        have hmCast : ∀ i : Fin (T * 3),
            fl93CastMsg hpPos (extractCopyFin hpPos 1 0 (by decide) (ms' ⟨0 + i.val, by omega⟩)) =
              eM (ms ((i.cast (congrArg (· * 3) hT_eq.symm)).cast hRounds.symm)) := by
          intro i
          rw [extractCopyFin_one]
          unfold fl93CastMsg eM
          simp only [Equiv.trans_apply, finCongr, Equiv.coe_fn_mk]
          apply congrArg (fun z => Fin.cast _ (radixToFL93Msg p (2 * (B - 1)) z))
          apply Fin.ext
          simp only [Fin.val_cast, ms', Nat.zero_add]
          exact congrArg (fun j => (ms j).val) (Fin.ext rfl)
        have hcCast : ∀ i : Fin (T * 3),
            (extractCopyFin hpPos 1 0 (by decide) (cs' ⟨0 + i.val, by omega⟩)).cast (pow_one p) =
              eC (cs ((i.cast (congrArg (· * 3) hT_eq.symm)).cast hRounds.symm)) := by
          intro i
          rw [extractCopyFin_one]
          apply Fin.ext
          simp only [eC, finCongr, Equiv.coe_fn_mk, cs', Fin.val_cast, Nat.zero_add]
          exact congrArg (fun j => (cs j).val) (Fin.ext rfl)
        have hPredCongr : ∀ (T₁ T₂ : ℕ) (hT12 : T₁ = T₂)
            (fM₁ : Fin (T₁ * 3) → Fin (p ^ (fl93MsgDeg 1 B + 1)))
            (fC₁ : Fin (T₁ * 3) → Fin p)
            (fM₂ : Fin (T₂ * 3) → Fin (p ^ (fl93MsgDeg 1 B + 1)))
            (fC₂ : Fin (T₂ * 3) → Fin p),
            (∀ i : Fin (T₁ * 3), fM₁ i = fM₂ (i.cast (by rw [hT12]))) →
            (∀ i : Fin (T₁ * 3), fC₁ i = fC₂ (i.cast (by rw [hT12]))) →
            fl93LayerPred p (gridOf x) T₁ (gridEmbed (gridOf x).startCfg) 1 fM₁ fC₁ =
              fl93LayerPred p (gridOf x) T₂ (gridEmbed (gridOf x).startCfg) 1 fM₂ fC₂ := by
          rintro T₁ _ rfl fM₁ fC₁ fM₂ fC₂ hm hc
          have h1 : fM₁ = fM₂ := funext hm
          have h2 : fC₁ = fC₂ := funext hc
          rw [h1, h2]
        exact hPredCongr T (gridOf x).timeBound hT_eq.symm _ _ _ _
          hmCast hcCast
      have hEq1 : bellmanVal (V.msgCard n) (V.coinCard n)
            (Nat.pow_pos (hRuns.2.1 n).1) (V.rounds n) (V.decideAt x) =
          bellmanVal (V.msgCard n) (V.coinCard n) (Nat.pow_pos (hRuns.2.1 n).1) (V.rounds n)
            (fun ms cs => fl93LayerPred p (gridOf x) (gridOf x).timeBound
              (gridEmbed (gridOf x).startCfg) 1
              (fun i => eM (ms (i.cast hRounds.symm)))
              (fun i => eC (cs (i.cast hRounds.symm)))) := by
        congr 1; funext ms cs; exact hPredEq ms cs
      rw [hEq1]
      clear hEq1 hPredEq
      generalize V.rounds n = R₁ at *
      subst hRounds
      exact bellmanVal_equiv (Nat.pow_pos (hRuns.2.1 n).1) (Nat.pow_pos hpPos) eM eC _ _
    rw [hProbEq]
    cases hLx : L x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrej : (gridOf x).accepts = false := by rw [hValid.accepts_eq x, hLx]
      have hpB : 15 * (gridOf x).timeBound * 1 * (B - 1) < p := by
        rw [hT_eq]; exact hpsp.2.2.2.1
      exact fl93ArithVerifier_soundness_le_third hB1 hBp (gridOf x) hpB hrej
    | true =>
      simp only [↓reduceIte]
      have hacc : (gridOf x).accepts = true := by rw [hValid.accepts_eq x, hLx]
      rw [fl93ArithVerifier_completeness hB1 hBp (gridOf x) hacc]

end CompileGridToClockedIP

end PNP.ClockedFL93GridCompilerBody
