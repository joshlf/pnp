/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedFL93TapeATMToGridCore
import PNP.ClockedFL93RuzzoATISPToIPCore

/-!
# Clocked Fortnow-Lund (1993) `ATISP` and `U_E^*-NC^k` to `IP` Compilers

This module completes the clocked Fortnow-Lund (1993) interactive-alternation simulation by
compiling both canonical uniform alternating Turing machines (`ClockedTapeATM` in
`InClockedATISP` / `InClockedNC`) and Ruzzo (1981) random-access alternating bit-register
machines (`RuzzoATM` in `InClockedRuzzoNCk` / `InATISP`) into `UniformGridSpec` specifications
backed by `compileGridToClockedIP_inClockedIP` and `uniformGridSpec_atisp_ip` /
`uniformGridSpec_poly_logspace_ip` from `PNP.ClockedFL93TapeATMToGridCore`.

Primary archival references:
- Lance Fortnow and Carsten Lund, *"Interactive proof systems and alternating time-space
  complexity"*, *Theoret. Comput. Sci.* **113**(1):55-73 (1993),
  `doi:10.1016/0304-3975(93)90210-k`.
- Walter L. Ruzzo, *"On uniform circuit complexity"*, *J. Comput. System Sci.* **22**(3):365-383
  (1981), `doi:10.1016/0022-0000(81)90038-6`.
- Ashok K. Chandra, Dexter C. Kozen, and Larry J. Stockmeyer, *"Alternation"*,
  *J. ACM* **28**(1):114-133 (1981), `doi:10.1145/322234.322243`.

## Main Theorems

1. **Clocked `TapeATM` `ATISP` and `NC` Compilers (`Section 1`):**
   - `tapeATMGrid` & `tapeATMGridSpec` (`tapeATMGridSpec_valid`): compiles any `ClockedTapeATM`
     via base-`2 ^ d_γ` two-stack `(leftNat, rightNat)` work-tape encoding and a `D_M`-layer
     branch-expansion tree using strictly `NoHighScratch 10` register operations.
   - `clocked_fl93_atisp_to_ip`: `InClockedATISP tExpr.eval sExpr.eval L → InClockedPublicCoinIP_Perfect`.
   - `clocked_fl93_nc_in_ip_poly_logspace`: `InClockedNC k c L` lies in `poly(n)`-time,
     `O(log n)`-space, `O((log n)^k)`-round `InClockedPublicCoinIP_Perfect`.
2. **Ruzzo (1981) `U_E^*-NC^k` and `RuzzoATM` `ATISP` Compilers (`Section 2`):**
   - `ruzzoATMGrid` & `ruzzoATMGridSpec` (`ruzzoATMGridSpec_valid`): compiles any `RuzzoATM`
     via mixed-radix `2 ^ S_eff` bit-register packing and `wReadInputBitU` leaf evaluation.
   - `clocked_fl93_ruzzo_atisp_to_ip` and `clocked_fl93_ruzzo_nc_in_ip_poly_logspace` (`1 ≤ k`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedFL93ATISPToIPTheorem

open scoped BigOperators
open PNP.HeytingRefutationLattice (Word)
open PNP.CKSAlternatingTMCore
  (ATM Mode Dir Dir.move TapeATM TCfg TCfg.size writeAt writeAt_length)
open PNP.Ruzzo81UniformCircuitCore
  (bitWidth bitWidth_pos lt_two_pow_bitWidth Instr StepKind Cfg updateReg updateReg_same updateReg_ne
    RuzzoATM RuzzoATM.stepNext RuzzoATM.eval RuzzoATM.HaltsIn RuzzoATM.SpaceBoundedRun initWordCfg
    RuzzoATM.haltsIn_mono RuzzoATM.eval_eq_of_haltsIn RuzzoATM.spaceBoundedRun_mono_space InATISP)
open PNP.FL93PublicCoinInteractiveCore (AltMode AltGridMachine)
open PNP.FL93InteractiveAlternationTheorem
  (logLen logLen_ge_two clog_two_mono clog_two_mul_le clog_two_pow_le clog_two_le_self)
open PNP.ClockedFL93InteractiveAndATISPRepair
  (WProg WRes maxRegVal regs_le_maxRegVal maxRegVal_le_iff
    ClockedTapeATM ClockedTapeATM.DecidesInATISP InClockedATISP InClockedNC InClockedRuzzoNCk)
open PNP.ClockedFL93LogSpaceArithCore
  (uL sL WRuns WRuns.mono WRuns.seq_true WRuns.seq_true_k WRuns.seq_step WRuns.seq_sub
    NoHighScratch NoHighScratch.mono NoHighScratch.seq UserUpd UserPreserved
    wConstU wConstU_wf wConstU_nhs wConstU_runs
    wCopyU wCopyU_wf wCopyU_nhs wCopyU_runs
    wAddU wAddU_wf wAddU_nhs wAddU_runs
    wSubU wSubU_wf wSubU_nhs wSubU_runs
    wMulU wMulU_wf wMulU_nhs wMulU_runs
    wDivModU wDivModU_wf wDivModU_nhs wDivModU_runs
    wClog2U wClog2U_wf wClog2U_nhs wClog2U_runs
    wIfZeroU wIfZeroU_wf wIfZeroU_nhs wIfZeroU_runs
    wIfLtU wIfLtU_wf wIfLtU_nhs wIfLtU_runs
    wIfEqU wIfEqU_wf wIfEqU_nhs wIfEqU_runs
    wSwitchU wSwitchU_wf wSwitchU_nhs wSwitchU_runs
    encInputPrefix encInputPrefix_length optBoolCode
    wReadInputBitU wReadInputBitU_wf wReadInputBitU_nhs wReadInputBitU_runs)
open PNP.ClockedFL93PublicCoinIPTheorem
  (uL_ne_sL sL_ne_uL uL_injective userUpd_self userUpd_ne userUpd_val_ne
    ParamExpr ParamExpr.eval ParamExpr.peakBound ParamExpr.stepBound
    logLenExpr logLenExpr_eval chunkBits
    wPowU wPowU_wf wPowU_nhs wPowU_runs
    InClockedPublicCoinIP InClockedPublicCoinIP_Perfect inClockedPublicCoinIP_mono)
open PNP.ClockedFL93GridVerifierCore
  (UniformGridSpec UniformGridSpec.Valid fl93PrimeExpr fl93PrimeExpr_spec)
open PNP.ClockedFL93GridCompilerBody
  (gridPeakBase gridDirPeak gridMinSpace gridStepCoeff gridMinTime compilerPrimeExpr
    compileGridToClockedIP_inClockedIP)
open PNP.UniformCircuitComplexityRuzzo81Atlas (uniform_nck_uEStar_subset_atisp)
open PNP.ClockedFL93TapeATMToGridCore
  (rU_val rU_ne WRuns.monoSB PresBelow presBelow_refl presBelow_trans presBelow_mono
    presBelow_of_userUpd presBelow_of_userPreserved presBelow_eq
    wConstU_below wCopyU_below wAddU_below wSubU_below wMulU_below wDivModU_below wClog2U_below
    wDivModConstU wDivModConstU_wf wDivModConstU_nhs wDivModConstU_runs wDivModConstU_runs_keep
    wMulConstU wMulConstU_wf wMulConstU_nhs wMulConstU_runs wMulConstU_runs_keep
    wAddConstU wAddConstU_wf wAddConstU_nhs wAddConstU_runs
    wPow2U wPow2U_wf wPow2U_nhs wPow2U_runs
    RadixSpec RadixSpec.val wUnpackList wUnpackList_wf wUnpackList_nhs wUnpackList_runs unpackVals
    wPackList wPackList_wf wPackList_nhs wPackList_runs packFoldVal packFoldVal_pos_mono
    clog2_two_pow logLen_le two_pow_logLen_le bitWidth_le_logLen clog2_poly_le_logLen
    logLenExpr_bounds mul_logLenExpr_bounds mul_pow_logLenExpr_bounds
    uniformGridSpec_poly_logspace_ip atispPowExpr atispPowExpr_bounds
    atispSizeExpr atispSizeExpr_bounds mulConstExpr_bounds uniformGridSpec_atisp_ip
    div_mod_pack_step swapNat swapNat_invol swapNat_lt getD_writeAt
    tapePowVal tapePowVal_zero tapePowVal_succ tapePowVal_congr tapePowVal_lt tapePowVal_mod
    tapePowVal_div atmSymExp atmSymExp_pos atmGamma_le_symBase
    atmDeltaAt atmDeltaAt_optBoolCode atmDeltaAt_length_le_pow
    atmBranchDepth atmBranchDepth_pos atmSizeCoeff atmSizeCoeff_pos
    tapePackState tapePackState_lt TapeGState tapeUnpackState tapeUnpack_pack tapeUnpack_bounds
    dirCode applyDirMove applyDirMove_dirCode tapeChildParams tapeApplyAction
    tapeStepPure tapeLeafPure tapeApplyAction_lt tapeStepPure_lt tapeATMGrid
    tapeCell tapeCell_lt leftNatOf rightNatOf leftNatOf_lt rightNatOf_lt
    whead_lt_B_s tapeATMGrid_eval_eq)

/-! ## Section 1: Clocked `TapeATM` (`ATISP` and `NC`) to `UniformGridSpec` Compiler -/

section TapeATMToGrid
/-! ### 2C. Log-Space `WProg` Subroutines, `tapeATMGridSpec_valid`, and Flagships -/

local macro "tapeAuxRegs" : term => `(36)

private abbrev rU (k : ℕ) (hk : k < 7 + 36 := by decide) : Fin (7 + 36) :=
  PNP.ClockedFL93TapeATMToGridCore.rU (A := 36) k hk

private theorem keepABI_of_presBelow {A : ℕ} {r0 r1 : Fin (7 + A + 12) → ℕ}
    (h : PresBelow 7 r0 r1) :
    let ru := @PNP.ClockedFL93TapeATMToGridCore.rU A
    r1 (uL (ru 0 (by omega))) = r0 (uL (ru 0 (by omega))) ∧
    r1 (uL (ru 1 (by omega))) = r0 (uL (ru 1 (by omega))) ∧
    r1 (uL (ru 2 (by omega))) = r0 (uL (ru 2 (by omega))) ∧
    r1 (uL (ru 6 (by omega))) = r0 (uL (ru 6 (by omega))) :=
  ⟨h _ (by simp [PNP.ClockedFL93TapeATMToGridCore.rU]),
   h _ (by simp [PNP.ClockedFL93TapeATMToGridCore.rU]),
   h _ (by simp [PNP.ClockedFL93TapeATMToGridCore.rU]),
   h _ (by simp [PNP.ClockedFL93TapeATMToGridCore.rU])⟩

private theorem tapeStride_bounds (M : ClockedTapeATM) (n S_eff : ℕ) :
    let B_s := 2 ^ (atmSymExp M * max 1 S_eff)
    let B := atmSizeCoeff M * ((n + 1) * B_s ^ 3)
    2 ≤ B_s ∧ 1 ≤ B ∧ n + 1 ≤ B ∧ atmSizeCoeff M * (n + 1) ≤ B ∧ B_s ^ 3 ≤ B ∧ B_s ≤ B ∧
    M.q + 1 ≤ B ∧ atmBranchDepth M ≤ B ∧ 2 ^ atmBranchDepth M ≤ B ∧ 2 ^ atmSymExp M ≤ B_s := by
  intro B_s B
  have hBs : 2 ≤ B_s :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_pos (atmSymExp_pos M) (le_max_left 1 S_eff))
  have hCM := atmSizeCoeff_pos M
  have hB3 : 8 ≤ B_s ^ 3 := by have : 2 ^ 3 ≤ B_s ^ 3 := Nat.pow_le_pow_left hBs 3; omega
  have h1 : 1 ≤ (n + 1) * B_s ^ 3 := Nat.mul_pos (Nat.succ_pos n) (by omega)
  have hBs_le : B_s ≤ B_s ^ 3 := Nat.le_self_pow (by decide) _
  have hCM_B : atmSizeCoeff M ≤ B := Nat.le_mul_of_pos_right _ h1
  have h3p : 1 ≤ 3 * 2 ^ atmBranchDepth M := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have hD : atmBranchDepth M ≤ atmSizeCoeff M := by
    have hmul : 1 * atmBranchDepth M * 1 ≤ (3 * 2 ^ atmBranchDepth M) * atmBranchDepth M * (M.q + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ h3p) (Nat.succ_pos _)
    have heq : (3 * 2 ^ atmBranchDepth M) * atmBranchDepth M * (M.q + 1) = atmSizeCoeff M := by
      dsimp [atmSizeCoeff]
    omega
  have hBb : 2 ^ atmBranchDepth M ≤ atmSizeCoeff M := by
    have hDq : 1 ≤ atmBranchDepth M * (M.q + 1) := Nat.mul_pos (atmBranchDepth_pos M) (Nat.succ_pos _)
    have hmul := Nat.le_mul_of_pos_right (3 * 2 ^ atmBranchDepth M) hDq
    have heq : 3 * 2 ^ atmBranchDepth M * (atmBranchDepth M * (M.q + 1)) = atmSizeCoeff M := by
      dsimp [atmSizeCoeff]; ring
    omega
  have hq : M.q + 1 ≤ atmSizeCoeff M := by
    have h3D : 1 ≤ 3 * 2 ^ atmBranchDepth M * atmBranchDepth M := Nat.mul_pos h3p (atmBranchDepth_pos M)
    have hmul : 1 * (M.q + 1) ≤ (3 * 2 ^ atmBranchDepth M * atmBranchDepth M) * (M.q + 1) :=
      Nat.mul_le_mul_right _ h3D
    have heq : 3 * 2 ^ atmBranchDepth M * atmBranchDepth M * (M.q + 1) = atmSizeCoeff M := by
      dsimp [atmSizeCoeff]
    omega
  have hBsym : 2 ^ atmSymExp M ≤ B_s :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_right _ (le_max_left 1 S_eff))
  have hB1 : 1 ≤ B := Nat.mul_pos (by omega) h1
  have hnB : n + 1 ≤ B := by
    calc n + 1 = 1 * ((n + 1) * 1) := by ring
      _ ≤ atmSizeCoeff M * ((n + 1) * B_s ^ 3) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  have hCMn : atmSizeCoeff M * (n + 1) ≤ B := by
    calc atmSizeCoeff M * (n + 1) = atmSizeCoeff M * ((n + 1) * 1) := by ring
      _ ≤ atmSizeCoeff M * ((n + 1) * B_s ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hB3B : B_s ^ 3 ≤ B := by
    calc B_s ^ 3 = 1 * (1 * B_s ^ 3) := by ring
      _ ≤ atmSizeCoeff M * ((n + 1) * B_s ^ 3) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.succ_pos _))
  exact ⟨hBs, hB1, hnB, hCMn, hB3B, le_trans hBs_le hB3B,
    le_trans hq hCM_B, le_trans hD hCM_B, le_trans hBb hCM_B, hBsym⟩

private def tapeStrideProg (M : ClockedTapeATM) : WProg (7 + tapeAuxRegs + 12) :=
  wAddConstU (rU 7) (rU 0) (rU 8) 1 ;;
  wMulConstU (rU 8) (rU 7) (rU 9) (atmSizeCoeff M) ;;
  wDivModU false (rU 9) (rU 6) (rU 8) ;;
  wMulU (rU 10) (rU 7) (rU 9)

private theorem tapeStrideProg_wf (M : ClockedTapeATM) : (tapeStrideProg M).WF = true := by
  simp [tapeStrideProg, WProg.WF, wAddConstU_wf, wMulConstU_wf, wDivModU_wf, wMulU_wf]

private theorem tapeStrideProg_nhs (M : ClockedTapeATM) : NoHighScratch 10 (tapeStrideProg M) :=
  NoHighScratch.seq (wAddConstU_nhs (by decide : 2 ≤ 10) _ _ _ _)
    (NoHighScratch.seq (wMulConstU_nhs (by decide : 4 ≤ 10) _ _ _ _)
      (NoHighScratch.seq ((wDivModU_nhs false _ _ _).mono (by decide : 6 ≤ 10))
        ((wMulU_nhs _ _ _).mono (by decide : 4 ≤ 10))))

private theorem tapeStrideProg_runs (M : ClockedTapeATM) (n S_eff : ℕ) (w : List Bool) (ip : ℕ)
    (rg : Fin (7 + tapeAuxRegs + 12) → ℕ)
    (h0 : rg (uL (rU 0)) = n)
    (h6 : rg (uL (rU 6)) = atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3))
    {K Pcap : ℕ} (hK : maxRegVal rg ≤ K)
    (hBK : atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3) ≤ K)
    (hBP : atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3) ≤ Pcap) :
    let B_s := 2 ^ (atmSymExp M * max 1 S_eff); let _B := atmSizeCoeff M * ((n + 1) * B_s ^ 3)
    WRuns (tapeStrideProg M) w ip rg true ip
      (fun r' => r' (uL (rU 7)) = n + 1 ∧ r' (uL (rU 9)) = B_s ^ 3 ∧
        r' (uL (rU 10)) = (n + 1) * B_s ^ 3 ∧ PresBelow 7 rg r')
      (200 * (Pcap + 5) ^ 2) K := by
  intro B_s B
  change B ≤ K at hBK; change B ≤ Pcap at hBP
  obtain ⟨hBs2, h1B, hnB, hCMB, hB3B, _, _, _, _, _⟩ := tapeStride_bounds M n S_eff
  change 2 ≤ B_s at hBs2; change 1 ≤ B at h1B; change n + 1 ≤ B at hnB
  change atmSizeCoeff M * (n + 1) ≤ B at hCMB; change B_s ^ 3 ≤ B at hB3B
  have hCM_le_B : atmSizeCoeff M ≤ B :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) hCMB
  have s1 := wAddConstU_runs 7 (rU 7) (rU 0) (rU 8) (by decide) (by decide) (rU_ne (by decide)) 1
    w ip rg hK (by omega) (by rw [h0]; omega)
  refine WRuns.seq_step s1 (S₂ := 180 * (Pcap + 5) ^ 2) (fun r1 ⟨h1_7, h1p⟩ h1K => ?_)
    (by rw [h0]; nlinarith only [hnB, hBP])
  have h1_n1 : r1 (uL (rU 7)) = n + 1 := by rw [h1_7, h0]
  have s2 := wMulConstU_runs 8 (rU 8) (rU 7) (rU 9) (by decide) (by decide) (rU_ne (by decide))
    (atmSizeCoeff M) w ip r1 h1K (le_trans hCM_le_B hBK)
    (by rw [h1_n1, mul_comm]; exact le_trans hCMB hBK)
  refine WRuns.seq_step s2 (S₂ := 140 * (Pcap + 5) ^ 2) (fun r2 ⟨h2_8, h2p⟩ h2K => ?_)
    (by
      rw [h1_n1]
      have hB3_8 : 8 ≤ B_s ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hBs2 3)
      have hcm2 : 2 * atmSizeCoeff M ≤ B := by
        calc 2 * atmSizeCoeff M ≤ atmSizeCoeff M * (1 * 8) := by omega
          _ ≤ atmSizeCoeff M * ((n + 1) * B_s ^ 3) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.succ_pos n) hB3_8)
      have hn2 : 2 * (n + 1) ≤ B := by
        have := atmSizeCoeff_pos M
        calc 2 * (n + 1) ≤ 1 * ((n + 1) * 8) := by omega
          _ ≤ atmSizeCoeff M * ((n + 1) * B_s ^ 3) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hB3_8)
      have hsq := Nat.pow_le_pow_left (by omega : n + 1 + atmSizeCoeff M + 2 ≤ Pcap + 5) 2
      nlinarith only [hsq])
  have h2_7 : r2 (uL (rU 7)) = n + 1 := (presBelow_eq h2p (rU 7) (by decide)).trans h1_n1
  have h2_6 : r2 (uL (rU 6)) = B := (presBelow_eq h2p (rU 6) (by decide)).trans
    ((presBelow_eq h1p (rU 6) (by decide)).trans h6)
  have h2_cm : r2 (uL (rU 8)) = (n + 1) * atmSizeCoeff M := by rw [h2_8, h1_n1]
  have s3 := (wDivModU_below false 9 (rU 9) (rU 6) (rU 8) (by decide) w ip r2).mono
    (fun _ h => h) le_rfl h2K
  refine WRuns.seq_step s3 (S₂ := 40 * (Pcap + 5) ^ 2) (fun r3 ⟨h3_9, h3p⟩ h3K => ?_)
    (by
      rw [h2_6, h2_cm, mul_comm (n + 1)]
      have h2p' : atmSizeCoeff M * (n + 1) ≤ Pcap := le_trans hCMB hBP
      have hmul := Nat.mul_le_mul (by omega : B + 1 ≤ Pcap + 1)
        (by omega : B + atmSizeCoeff M * (n + 1) + 1 ≤ 2 * Pcap + 1)
      nlinarith only [hmul])
  have h3_7 : r3 (uL (rU 7)) = n + 1 := (presBelow_eq h3p (rU 7) (by decide)).trans h2_7
  have h3_b3 : r3 (uL (rU 9)) = B_s ^ 3 := by
    simp only [Bool.false_eq_true, ↓reduceIte] at h3_9
    rw [h3_9, h2_6, h2_cm, mul_comm (n + 1),
      show B = atmSizeCoeff M * (n + 1) * B_s ^ 3 by dsimp [B]; ring,
      Nat.mul_div_cancel_left _ (Nat.mul_pos (by have := atmSizeCoeff_pos M; omega) (Nat.succ_pos n))]
  exact (wMulU_below 10 (rU 10) (rU 7) (rU 9) (by decide) w ip r3).mono
    (fun r4 ⟨h4_10, h4p⟩ => ⟨(presBelow_eq h4p (rU 7) (by decide)).trans h3_7,
      (presBelow_eq h4p (rU 9) (by decide)).trans h3_b3,
      by rw [h4_10, h3_7, h3_b3],
      presBelow_trans (presBelow_mono (by decide) h4p)
        (presBelow_trans (presBelow_mono (by decide) h3p)
          (presBelow_trans (presBelow_mono (by decide) h2p) h1p))⟩)
    (by rw [h3_7, h3_b3]; nlinarith only [hBP, hnB, hB3B])
    (max_le h3K (by rw [h3_7, h3_b3]; exact le_trans (by
      calc (n + 1) * B_s ^ 3 ≤ atmSizeCoeff M * ((n + 1) * B_s ^ 3) :=
        Nat.le_mul_of_pos_left _ (by have := atmSizeCoeff_pos M; omega)) hBK))

private def tapeStartProg (M : ClockedTapeATM) : WProg (7 + tapeAuxRegs + 12) :=
  tapeStrideProg M ;; wMulConstU (rU 3) (rU 10) (rU 11) M.tm.start.val

private theorem tapeStartProg_wf (M : ClockedTapeATM) : (tapeStartProg M).WF = true := by
  simp [tapeStartProg, WProg.WF, tapeStrideProg_wf, wMulConstU_wf]

private theorem tapeStartProg_nhs (M : ClockedTapeATM) : NoHighScratch 10 (tapeStartProg M) :=
  NoHighScratch.seq (tapeStrideProg_nhs M) (wMulConstU_nhs (by decide : 4 ≤ 10) _ _ _ _)

private theorem tapeStartProg_runs (M : ClockedTapeATM) (n S_eff : ℕ) (w : List Bool) (ip : ℕ)
    (rg : Fin (7 + tapeAuxRegs + 12) → ℕ)
    (h0 : rg (uL (rU 0)) = n)
    (h6 : rg (uL (rU 6)) = atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3)) :
    let B_s := 2 ^ (atmSymExp M * max 1 S_eff); let B := atmSizeCoeff M * ((n + 1) * B_s ^ 3)
    WRuns (tapeStartProg M) w ip rg true ip
      (fun r' => r' (uL (rU 3)) = M.tm.start.val * ((n + 1) * B_s ^ 3) ∧
        r' (uL (rU 0)) = n ∧ r' (uL (rU 1)) = rg (uL (rU 1)) ∧ r' (uL (rU 6)) = B)
      (400 * (B + 5) ^ 2) (max (maxRegVal rg) (B + 20)) := by
  intro B_s B
  obtain ⟨_, h1B, _, _, _, _, hqB, _, _, _⟩ := tapeStride_bounds M n S_eff
  have hB_K : B ≤ max (maxRegVal rg) (B + 20) := le_trans (Nat.le_add_right B 20) (le_max_right _ _)
  have hs1 := tapeStrideProg_runs M n S_eff w ip rg h0 h6 (K := max (maxRegVal rg) (B + 20))
    (Pcap := B) (le_max_left _ _) hB_K le_rfl
  refine WRuns.seq_step hs1 (S₂ := 200 * (B + 5) ^ 2) (fun r1 ⟨_, _, h1_st, h1p⟩ h1K => ?_) (by nlinarith)
  have hst_le : (n + 1) * B_s ^ 3 ≤ B := Nat.le_mul_of_pos_left _ (by have := atmSizeCoeff_pos M; omega)
  have hm_le : M.tm.start.val ≤ B := (lt_of_lt_of_le M.tm.start.isLt hqB).le
  have hprod : ((n + 1) * B_s ^ 3) * M.tm.start.val ≤ B := by
    have hq : M.tm.start.val ≤ atmSizeCoeff M := by
      have hlt := M.tm.start.isLt
      have h1' : 1 ≤ 3 * 2 ^ atmBranchDepth M * atmBranchDepth M :=
        Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (atmBranchDepth_pos M)
      calc M.tm.start.val ≤ 1 * (M.q + 1) := by omega
        _ ≤ (3 * 2 ^ atmBranchDepth M * atmBranchDepth M) * (M.q + 1) := Nat.mul_le_mul_right _ h1'
        _ = atmSizeCoeff M := rfl
    calc ((n + 1) * B_s ^ 3) * M.tm.start.val ≤ ((n + 1) * B_s ^ 3) * atmSizeCoeff M := Nat.mul_le_mul_left _ hq
      _ = B := by ring
  exact (wMulConstU_runs_keep (rU 3) (rU 10) (rU 11) (rU_ne (by decide)) (rU_ne (by decide))
    M.tm.start.val w ip r1 h1K (le_trans hm_le hB_K) (by rw [h1_st]; exact le_trans hprod hB_K)).mono
    (fun r2 ⟨h2_3, h2k⟩ =>
      ⟨by rw [h2_3, h1_st, mul_comm],
       (h2k (rU 0) (rU_ne (by decide)) (rU_ne (by decide))).trans
         ((presBelow_eq h1p (rU 0) (by decide)).trans h0),
       (h2k (rU 1) (rU_ne (by decide)) (rU_ne (by decide))).trans
         (presBelow_eq h1p (rU 1) (by decide)),
       (h2k (rU 6) (rU_ne (by decide)) (rU_ne (by decide))).trans
         ((presBelow_eq h1p (rU 6) (by decide)).trans h6)⟩)
    (by
      rw [h1_st]
      have hsum : (n + 1) * B_s ^ 3 + M.tm.start.val + 2 ≤ 2 * (B + 1) := by omega
      have hsq := Nat.pow_le_pow_left hsum 2
      dsimp only [B_s] at hsq
      have h1p : (B + 1) ^ 2 ≤ (B + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2e : (2 * (B + 1)) ^ 2 = 4 * (B + 1) ^ 2 := by ring
      nlinarith only [hsq, h1p, h2e]) le_rfl

private def tapeLeafProg (M : ClockedTapeATM) : WProg (7 + tapeAuxRegs + 12) :=
  tapeStrideProg M ;;
  wDivModU false (rU 21) (rU 2) (rU 10) ;;
  wDivModConstU true (rU 17) (rU 21) (rU 22) (M.q + 1) ;;
  wDivModConstU false (rU 11) (rU 21) (rU 22) ((M.q + 1) * atmBranchDepth M * 2 ^ atmBranchDepth M) ;;
  wSwitchU (rU 11) 3
    (fun hf =>
      if hf = 1 then wConstU (rU 3) 1
      else if hf = 2 then wConstU (rU 3) 0
      else wSwitchU (rU 17) (M.q + 1)
        (fun q => wConstU (rU 3) (if hq : q < M.q + 1 then (if M.tm.mode ⟨q, hq⟩ = .acc then 1 else 0) else 0))
        (wConstU (rU 3) 0))
    (wConstU (rU 3) 0)

private theorem tapeLeafProg_wf (M : ClockedTapeATM) : (tapeLeafProg M).WF = true := by
  refine Bool.and_eq_true_iff.mpr ⟨tapeStrideProg_wf M, ?_⟩
  simp only [WProg.WF, Bool.and_eq_true, wDivModU_wf, wDivModConstU_wf, true_and]
  apply wSwitchU_wf _ _ _ (wConstU_wf _ _)
  intro hf _; split_ifs
  · exact wConstU_wf _ _
  · exact wConstU_wf _ _
  · exact wSwitchU_wf _ _ (fun _ _ => wConstU_wf _ _) (wConstU_wf _ _)

private theorem tapeLeafProg_nhs (M : ClockedTapeATM) : NoHighScratch 10 (tapeLeafProg M) := by
  refine NoHighScratch.seq (tapeStrideProg_nhs M) (NoHighScratch.seq ((wDivModU_nhs false _ _ _).mono (by decide))
    (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
      (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _) ?_)))
  apply wSwitchU_nhs (by decide : 8 ≤ 10) _ _ _ ((wConstU_nhs _ _).mono (by decide))
  intro hf _; split_ifs
  · exact (wConstU_nhs _ _).mono (by decide)
  · exact (wConstU_nhs _ _).mono (by decide)
  · exact wSwitchU_nhs (by decide : 8 ≤ 10) _ _ (fun _ _ => (wConstU_nhs _ _).mono (by decide))
      ((wConstU_nhs _ _).mono (by decide))

private theorem tapeLeafProg_runs (M : ClockedTapeATM) (n S_eff u : ℕ) (w : List Bool) (ip : ℕ)
    (rg : Fin (7 + tapeAuxRegs + 12) → ℕ)
    (hu : u < atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3))
    (h0 : rg (uL (rU 0)) = n) (h2 : rg (uL (rU 2)) = u)
    (h6 : rg (uL (rU 6)) = atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3)) :
    let B_s := 2 ^ (atmSymExp M * max 1 S_eff); let B := atmSizeCoeff M * ((n + 1) * B_s ^ 3)
    WRuns (tapeLeafProg M) w ip rg true ip
      (fun r' => r' (uL (rU 3)) = (if tapeLeafPure M n B_s u then 1 else 0) ∧
        r' (uL (rU 0)) = n ∧ r' (uL (rU 1)) = rg (uL (rU 1)) ∧ r' (uL (rU 2)) = u ∧ r' (uL (rU 6)) = B)
      (600 * (B + 5) ^ 2) (max (maxRegVal rg) (B + 20)) := by
  intro B_s B
  change u < B at hu; change rg (uL (rU 6)) = B at h6
  have hB_K : B ≤ max (maxRegVal rg) (B + 20) := le_trans (Nat.le_add_right B 20) (le_max_right _ _)
  have hs1 := tapeStrideProg_runs M n S_eff w ip rg h0 h6 (K := max (maxRegVal rg) (B + 20))
    (Pcap := B) (le_max_left _ _) hB_K le_rfl
  refine WRuns.seq_step hs1 (S₂ := 400 * (B + 5) ^ 2) (fun r1 ⟨_, _, h1_st, h1p⟩ h1K => ?_) (by nlinarith)
  have h1_u : r1 (uL (rU 2)) = u := (presBelow_eq h1p (rU 2) (by decide)).trans h2
  have hs2 := (wDivModU_below false 11 (rU 21) (rU 2) (rU 10) (by decide) w ip r1).mono
    (fun _ h => h) le_rfl h1K
  have h1_st_B : (n + 1) * B_s ^ 3 ≤ B := Nat.le_mul_of_pos_left _ (by have := atmSizeCoeff_pos M; omega)
  refine WRuns.seq_step hs2 (S₂ := 300 * (B + 5) ^ 2) (fun r2 ⟨h2_21, h2p⟩ h2K => ?_)
    (by
      rw [h1_u, h1_st]
      have hu_le : u + 1 ≤ B + 1 := by linarith only [hu]
      have hst_le2 : u + (n + 1) * B_s ^ 3 + 1 ≤ 2 * B + 1 := by linarith only [hu, h1_st_B]
      have hmul := Nat.mul_le_mul hu_le hst_le2
      dsimp only [B_s] at hmul
      nlinarith only [hmul])
  have hp12 : PresBelow 7 rg r2 := presBelow_trans (presBelow_mono (by decide) h2p) h1p
  have h2_u4 : r2 (uL (rU 21)) = u / ((n + 1) * B_s ^ 3) := by
    simp only [Bool.false_eq_true, ↓reduceIte] at h2_21
    rw [h2_21, h1_u, h1_st]
  have h2_u4_B : r2 (uL (rU 21)) ≤ B := by rw [h2_u4]; exact le_trans (Nat.div_le_self _ _) hu.le
  have hCM := atmSizeCoeff_pos M
  have h1s : 1 ≤ (B + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hqB : M.q + 1 ≤ B := (tapeStride_bounds M n S_eff).2.2.2.2.2.2.1
  have hC3_cm : (M.q + 1) * atmBranchDepth M * 2 ^ atmBranchDepth M ≤ atmSizeCoeff M := by
    have h3 : 1 * 2 ^ atmBranchDepth M * atmBranchDepth M * (M.q + 1) ≤
        3 * 2 ^ atmBranchDepth M * atmBranchDepth M * (M.q + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1 ≤ 3)))
    have heq1 : (M.q + 1) * atmBranchDepth M * 2 ^ atmBranchDepth M =
        1 * 2 ^ atmBranchDepth M * atmBranchDepth M * (M.q + 1) := by ring
    have heq2 : 3 * 2 ^ atmBranchDepth M * atmBranchDepth M * (M.q + 1) = atmSizeCoeff M := rfl
    omega
  have hq_cm : M.q + 1 ≤ atmSizeCoeff M := by
    have h1p : 1 ≤ atmBranchDepth M * 2 ^ atmBranchDepth M :=
      Nat.mul_pos (atmBranchDepth_pos M) (Nat.two_pow_pos _)
    calc M.q + 1 = (M.q + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (M.q + 1) * (atmBranchDepth M * 2 ^ atmBranchDepth M) := Nat.mul_le_mul_left _ h1p
      _ = (M.q + 1) * atmBranchDepth M * 2 ^ atmBranchDepth M := by ring
      _ ≤ atmSizeCoeff M := hC3_cm
  have hC3B : (M.q + 1) * atmBranchDepth M * 2 ^ atmBranchDepth M ≤ B :=
    le_trans hC3_cm (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 3 _ Nat.one_le_two_pow)))
  have h8cm : 8 * atmSizeCoeff M ≤ B := by
    have hBs2 := (tapeStride_bounds M n S_eff).1
    have hB8 : 8 ≤ (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3 :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hBs2 3)
    have h8p : 8 ≤ (n + 1) * B_s ^ 3 :=
      calc 8 = 1 * 8 := (Nat.one_mul _).symm
        _ ≤ (n + 1) * B_s ^ 3 := Nat.mul_le_mul (Nat.succ_pos n) hB8
    exact le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left (atmSizeCoeff M) h8p) le_rfl
  have hu4_lt : u / ((n + 1) * B_s ^ 3) < atmSizeCoeff M := by
    have hpos : 0 < (n + 1) * B_s ^ 3 :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 3 _ Nat.one_le_two_pow)
    exact (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [B, mul_comm] using hu)
  have hs3 := wDivModConstU_runs_keep true (rU 17) (rU 21) (rU 22)
    (rU_ne (by decide)) (rU_ne (by decide)) (M.q + 1) w ip r2 h2K (le_trans hqB hB_K)
  refine WRuns.seq_step hs3 (S₂ := 250 * (B + 5) ^ 2) (fun r3 ⟨h3_17, h3k⟩ h3K => ?_)
    (by
      rw [h2_u4]
      have h2l : 2 * (u / ((n + 1) * B_s ^ 3) + (M.q + 1) + 2) ≤ B + 5 := by omega
      have hsq := Nat.pow_le_pow_left h2l 2
      have h2e : (2 * (u / ((n + 1) * B_s ^ 3) + (M.q + 1) + 2)) ^ 2 =
          4 * (u / ((n + 1) * B_s ^ 3) + (M.q + 1) + 2) ^ 2 := by ring
      nlinarith only [hsq, h2e, h1s])
  have h3_u4 : r3 (uL (rU 21)) = u / ((n + 1) * B_s ^ 3) :=
    (h3k (rU 21) (rU_ne (by decide)) (rU_ne (by decide))).trans h2_u4
  have h3_q : r3 (uL (rU 17)) = (u / ((n + 1) * B_s ^ 3)) % (M.q + 1) := by
    simp only [↓reduceIte] at h3_17
    rw [h3_17, h2_u4]
  have hp13 : PresBelow 7 rg r3 := presBelow_trans
    (fun v hv => h3k v (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega))) hp12
  have hs4 := wDivModConstU_runs_keep false (rU 11) (rU 21) (rU 22)
    (rU_ne (by decide)) (rU_ne (by decide))
    ((M.q + 1) * atmBranchDepth M * 2 ^ atmBranchDepth M) w ip r3 h3K (le_trans hC3B hB_K)
  refine WRuns.seq_step hs4 (S₂ := 200 * (B + 5) ^ 2) (fun r4 ⟨h4_11, h4k⟩ h4K => ?_)
    (by
      rw [h3_u4]
      have h2l : 2 * (u / ((n + 1) * B_s ^ 3) + (M.q + 1) * atmBranchDepth M * 2 ^ atmBranchDepth M + 2) ≤
          B + 5 := by omega
      have hsq := Nat.pow_le_pow_left h2l 2
      have h2e : (2 * (u / ((n + 1) * B_s ^ 3) +
          (M.q + 1) * atmBranchDepth M * 2 ^ atmBranchDepth M + 2)) ^ 2 =
          4 * (u / ((n + 1) * B_s ^ 3) +
            (M.q + 1) * atmBranchDepth M * 2 ^ atmBranchDepth M + 2) ^ 2 := by ring
      nlinarith only [hsq, h2e, h1s])
  have h4_q : r4 (uL (rU 17)) = (u / ((n + 1) * B_s ^ 3)) % (M.q + 1) :=
    (h4k (rU 17) (rU_ne (by decide)) (rU_ne (by decide))).trans h3_q
  have hp14 : PresBelow 7 rg r4 := presBelow_trans
    (fun v hv => h4k v (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega))) hp13
  have hst := tapeUnpack_bounds M (Nat.two_pow_pos _) hu
  set st := tapeUnpackState M n B_s u
  have h4_hf_eq : r4 (uL (rU 11)) = st.hf := by
    simp only [Bool.false_eq_true, ↓reduceIte] at h4_11
    rw [h4_11, h3_u4]; dsimp [st, tapeUnpackState]
    repeat rw [Nat.div_div_eq_div_mul]
    rw [show (n + 1) * B_s ^ 3 * ((M.q + 1) * atmBranchDepth M * 2 ^ atmBranchDepth M) =
      B_s * (B_s * (B_s * ((n + 1) * ((M.q + 1) * (atmBranchDepth M * 2 ^ atmBranchDepth M))))) by ring]
  have h4_q_eq : r4 (uL (rU 17)) = st.q := by
    rw [h4_q]; dsimp [st, tapeUnpackState]
    repeat rw [Nat.div_div_eq_div_mul]
    rw [show (n + 1) * B_s ^ 3 = B_s * (B_s * (B_s * (n + 1))) by ring]
  have h1B : 1 ≤ B := (tapeStride_bounds M n S_eff).2.1
  have hBsq : B ≤ (B + 5) ^ 2 := by nlinarith only [h1B]
  refine (wSwitchU_runs (rU 11) 3 _ (wConstU (rU 3) 0) w ip r4
    (S_br := 10 * (M.q + 1) + 20) (K := max (maxRegVal rg) (B + 20)) h4K
    (fun r5 hr5 h5K => ?_)).mono (fun _ h => h) ?_ le_rfl
  · have h5_hf : r5 (uL (rU 11)) = st.hf := (hr5 (rU 11)).trans h4_hf_eq
    have h5_q : r5 (uL (rU 17)) = st.q := (hr5 (rU 17)).trans h4_q_eq
    have hlt3 : r4 (uL (rU 11)) < 3 := by rw [h4_hf_eq]; exact hst.2.2.2.2.2.2.2.1
    simp only [hlt3, ↓reduceIte]
    have finishPost : ∀ (bVal : Bool) (rb : Fin (7 + tapeAuxRegs + 12) → ℕ),
        UserUpd r5 (rU 3) (if bVal then 1 else 0) rb →
        rb (uL (rU 3)) = (if bVal then 1 else 0) ∧
        rb (uL (rU 0)) = n ∧ rb (uL (rU 1)) = rg (uL (rU 1)) ∧ rb (uL (rU 2)) = u ∧ rb (uL (rU 6)) = B := by
      intro bVal rb hrb
      have hpr5 : PresBelow 7 rg r5 := presBelow_trans (presBelow_of_userPreserved 7 hr5) hp14
      exact ⟨userUpd_self hrb,
        ((userUpd_ne hrb (rU_ne (by decide))).trans (hpr5 (rU 0) (by decide))).trans h0,
        (userUpd_ne hrb (rU_ne (by decide))).trans (hpr5 (rU 1) (by decide)),
        ((userUpd_ne hrb (rU_ne (by decide))).trans (hpr5 (rU 2) (by decide))).trans h2,
        ((userUpd_ne hrb (rU_ne (by decide))).trans (hpr5 (rU 6) (by decide))).trans h6⟩
    by_cases h1 : r4 (uL (rU 11)) = 1
    · have hst1 : (tapeUnpackState M n B_s u).hf = 1 := by rw [← h4_hf_eq, h1]
      have hlp : tapeLeafPure M n B_s u = true := by unfold tapeLeafPure; simp [hst1]
      simp only [h1, ↓reduceIte, hlp]
      exact (wConstU_runs (rU 3) 1 w ip r5).mono (fun _ hr => finishPost true _ hr) (by omega)
        (max_le h5K (by omega))
    · by_cases h2' : r4 (uL (rU 11)) = 2
      · have hst2 : (tapeUnpackState M n B_s u).hf = 2 := by rw [← h4_hf_eq, h2']
        have hst1' : (tapeUnpackState M n B_s u).hf ≠ 1 := by omega
        have hlp : tapeLeafPure M n B_s u = false := by unfold tapeLeafPure; simp [hst1', hst2]
        simp only [h1, h2', ↓reduceIte, hlp]
        exact (wConstU_runs (rU 3) 0 w ip r5).mono (fun _ hr => finishPost false _ hr) (by omega)
          (max_le h5K (by omega))
      · have hst0 : (tapeUnpackState M n B_s u).hf ≠ 1 ∧ (tapeUnpackState M n B_s u).hf ≠ 2 := by
          rw [← h4_hf_eq]; exact ⟨h1, h2'⟩
        simp only [h1, h2', ↓reduceIte]
        refine (wSwitchU_runs (rU 17) (M.q + 1) _ (wConstU (rU 3) 0) w ip r5
          (S_br := 2) (K := max (maxRegVal rg) (B + 20)) h5K (fun r6 hr6 h6K => ?_)).mono
          (fun _ h => h) ?_ le_rfl
        · have hql : r5 (uL (rU 17)) < M.q + 1 := by rw [h5_q]; exact hst.2.2.2.2.1
          have hqst : (tapeUnpackState M n B_s u).q < M.q + 1 := hst.2.2.2.2.1
          have hlp_eq : tapeLeafPure M n B_s u = (M.tm.mode ⟨(tapeUnpackState M n B_s u).q, hqst⟩ == .acc) := by
            unfold tapeLeafPure
            simp only [hst0.1, hst0.2, ↓reduceIte, hqst, ↓reduceDIte]
          rw [hlp_eq]
          have h5q' : r5 (uL (rU 17)) = st.q := h5_q
          have hcond : (if hq : r5 (uL (rU 17)) < M.q + 1 then
              (if M.tm.mode ⟨r5 (uL (rU 17)), hq⟩ = .acc then 1 else 0) else 0) =
              (if (M.tm.mode ⟨(tapeUnpackState M n B_s u).q, hqst⟩ == .acc) then 1 else 0) := by
            simp only [hql, ↓reduceDIte]
            have hf : (⟨r5 (uL (rU 17)), hql⟩ : Fin (M.q + 1)) = ⟨st.q, hqst⟩ := by ext; exact h5q'
            rw [hf]; cases M.tm.mode ⟨st.q, hqst⟩ <;> rfl
          have hif : (if r5 (uL (rU 17)) < M.q + 1 then
              wConstU (rU 3) (if hq : r5 (uL (rU 17)) < M.q + 1 then
                (if M.tm.mode ⟨r5 (uL (rU 17)), hq⟩ = .acc then 1 else 0) else 0)
              else wConstU (rU 3) 0) =
              wConstU (rU 3) (if (M.tm.mode ⟨(tapeUnpackState M n B_s u).q, hqst⟩ == .acc) then 1 else 0) := by
            rw [ite_eq_left_iff.mpr (fun h => absurd hql h), hcond]
          rw [hif]
          refine (wConstU_runs (rU 3) _ w ip r6).mono ?_ (by split_ifs <;> omega)
            (max_le h6K (by split_ifs <;> omega))
          intro r7 hr7
          have hpr5 : PresBelow 7 rg r5 := presBelow_trans (presBelow_of_userPreserved 7 hr5) hp14
          have hpr6 : PresBelow 7 rg r6 := presBelow_trans (presBelow_of_userPreserved 7 hr6) hpr5
          exact ⟨userUpd_self hr7,
            ((userUpd_ne hr7 (rU_ne (by decide))).trans (hpr6 (rU 0) (by decide))).trans h0,
            (userUpd_ne hr7 (rU_ne (by decide))).trans (hpr6 (rU 1) (by decide)),
            ((userUpd_ne hr7 (rU_ne (by decide))).trans (hpr6 (rU 2) (by decide))).trans h2,
            ((userUpd_ne hr7 (rU_ne (by decide))).trans (hpr6 (rU 6) (by decide))).trans h6⟩
        · rw [h5_q]; have := hst.2.2.2.2.1; omega
  · rw [h4_hf_eq]; have := hst.2.2.2.2.2.2.2.1; nlinarith only [this, hqB, hBsq, h1s]

private def tapeRecoverBsProg (M : ClockedTapeATM) : WProg (7 + tapeAuxRegs + 12) :=
  tapeStrideProg M ;;
  wClog2U (rU 11) (rU 9) ;;
  wDivModConstU false (rU 12) (rU 11) (rU 41) 3 ;;
  wPow2U (rU 13) (rU 12) (rU 41) (rU 42)

private theorem tapeRecoverBsProg_wf (M : ClockedTapeATM) : (tapeRecoverBsProg M).WF = true := by
  simp [tapeRecoverBsProg, WProg.WF, tapeStrideProg_wf, wClog2U_wf, wDivModConstU_wf, wPow2U_wf]

private theorem tapeRecoverBsProg_nhs (M : ClockedTapeATM) : NoHighScratch 10 (tapeRecoverBsProg M) :=
  NoHighScratch.seq (tapeStrideProg_nhs M)
    (NoHighScratch.seq ((wClog2U_nhs _ _).mono (by decide))
      (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
        (wPow2U_nhs (by decide : 10 ≤ 10) _ _ _ _)))

private theorem tapeRecoverBsProg_runs (M : ClockedTapeATM) (n S_eff : ℕ) (w : List Bool) (ip : ℕ)
    (rg : Fin (7 + tapeAuxRegs + 12) → ℕ)
    (h0 : rg (uL (rU 0)) = n)
    (h6 : rg (uL (rU 6)) = atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3))
    {K Pcap : ℕ} (hK : maxRegVal rg ≤ K)
    (hPK : 2 * (atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3)) + 20 ≤ Pcap)
    (hPK_K : Pcap ≤ K) :
    let B_s := 2 ^ (atmSymExp M * max 1 S_eff)
    WRuns (tapeRecoverBsProg M) w ip rg true ip
      (fun r' => r' (uL (rU 7)) = n + 1 ∧ r' (uL (rU 13)) = B_s ∧ PresBelow 7 rg r')
      (1200 * (Pcap + 5) ^ 2) K := by
  intro B_s
  set B := atmSizeCoeff M * ((n + 1) * B_s ^ 3)
  obtain ⟨_, _, _, _, hB3B, hBsB, _, _, _, _⟩ := tapeStride_bounds M n S_eff
  change B_s ^ 3 ≤ B at hB3B; change B_s ≤ B at hBsB
  have hBP : B ≤ Pcap := by dsimp [B]; omega
  have hBK : B ≤ K := le_trans hBP hPK_K
  have hs1 := tapeStrideProg_runs M n S_eff w ip rg h0 h6 hK hBK hBP
  refine WRuns.seq_step hs1 (S₂ := 1000 * (Pcap + 5) ^ 2) (fun r1 ⟨h1_7, h1_9, _, h1p⟩ h1K => ?_) (by nlinarith)
  have hs2 := (wClog2U_below 11 (rU 11) (rU 9) (by decide) w ip r1).mono (fun _ h => h) le_rfl
    (max_le h1K (by
      rw [h1_9]
      have hle : 2 * B_s ^ 3 + 1 ≤ 2 * B + 20 := by linarith only [hB3B]
      exact le_trans hle (le_trans hPK hPK_K)))
  refine WRuns.seq_step hs2 (S₂ := 800 * (Pcap + 5) ^ 2) (fun r2 ⟨h2_11, h2p⟩ h2K => ?_)
    (by
      rw [h1_9]
      have hB3P : B_s ^ 3 ≤ Pcap := le_trans hB3B hBP
      have hsq := Nat.pow_le_pow_left (by omega : B_s ^ 3 + 1 ≤ Pcap + 1) 2
      have hsq2 := Nat.pow_le_pow_left (by omega : Pcap + 1 ≤ Pcap + 5) 2
      have h1p := Nat.one_le_pow 2 (Pcap + 5) (by omega)
      dsimp only [B_s] at hsq
      nlinarith only [hsq, hsq2, h1p])
  have h2_7 : r2 (uL (rU 7)) = n + 1 := (presBelow_eq h2p (rU 7) (by decide)).trans h1_7
  have h2_cl : r2 (uL (rU 11)) = 3 * (atmSymExp M * max 1 S_eff) := by
    rw [h2_11, h1_9, ← pow_mul, clog2_two_pow]; ring
  have hcl_P : 3 * (atmSymExp M * max 1 S_eff) ≤ Pcap := by
    have hlt := Nat.lt_two_pow_self (n := 3 * (atmSymExp M * max 1 S_eff))
    have hpow : 2 ^ (3 * (atmSymExp M * max 1 S_eff)) = B_s ^ 3 := by dsimp [B_s]; rw [← pow_mul]; congr 1; ring
    have hB3P : B_s ^ 3 ≤ Pcap := le_trans hB3B hBP
    omega
  have hs3 := wDivModConstU_runs false 12 (rU 12) (rU 11) (rU 41) (by decide) (by decide) (rU_ne (by decide))
    3 w ip r2 h2K (by omega)
  refine WRuns.seq_step hs3 (S₂ := 400 * (Pcap + 5) ^ 2) (fun r3 ⟨h3_12, h3p⟩ h3K => ?_)
    (by
      rw [h2_cl]
      have hsq := Nat.pow_le_pow_left (by omega : 3 * (atmSymExp M * max 1 S_eff) + 3 + 2 ≤ Pcap + 5) 2
      nlinarith only [hsq])
  have h3_7 : r3 (uL (rU 7)) = n + 1 := (presBelow_eq h3p (rU 7) (by decide)).trans h2_7
  have h3_exp : r3 (uL (rU 12)) = atmSymExp M * max 1 S_eff := by
    rw [h3_12, h2_cl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.mul_div_right _ (by decide)
  have hexp_le : atmSymExp M * max 1 S_eff ≤ B_s := Nat.lt_two_pow_self.le
  have hp4 := wPow2U_runs 13 (rU 13) (rU 12) (rU 41) (rU 42) (by decide) (by decide) (by decide)
    (rU_ne (by decide)) (rU_ne (by decide)) (rU_ne (by decide)) (rU_ne (by decide)) (rU_ne (by decide))
    w ip r3 h3K (by
      rw [h3_exp]
      have h1_le : B_s + atmSymExp M * max 1 S_eff + 3 ≤ 2 * B + 20 := by linarith only [hBsB, hexp_le]
      exact le_trans (le_trans h1_le hPK) hPK_K)
  exact hp4.mono (fun r4 ⟨h4_13, h4p⟩ => ⟨(presBelow_eq h4p (rU 7) (by decide)).trans h3_7,
    by rw [h4_13, h3_exp],
    presBelow_trans (presBelow_mono (by decide) h4p)
      (presBelow_trans (presBelow_mono (by decide) h3p)
        (presBelow_trans (presBelow_mono (by decide) h2p) h1p))⟩)
    (by
      rw [h3_exp]
      have hB_P : B_s ≤ Pcap := le_trans hBsB hBP
      have he_P : atmSymExp M * max 1 S_eff ≤ Pcap := le_trans hexp_le hB_P
      change atmSymExp M * max 1 S_eff * (66 * (B_s + 1) + 30) + 18 ≤ 400 * (Pcap + 5) ^ 2
      have hm := Nat.mul_le_mul he_P (by omega : 66 * (B_s + 1) + 30 ≤ 66 * (Pcap + 1) + 30)
      have h1p := Nat.one_le_pow 2 (Pcap + 5) (by omega)
      nlinarith only [hm, h1p]) le_rfl

private def tapeWriteParamsProg (prm : ℕ × ℕ × ℕ × ℕ × ℕ) : WProg (7 + tapeAuxRegs + 12) :=
  wConstU (rU 28) prm.1 ;; wConstU (rU 29) prm.2.1 ;; wConstU (rU 30) prm.2.2.1 ;;
  wConstU (rU 31) prm.2.2.2.1 ;; wConstU (rU 32) prm.2.2.2.2

private def tapeTableU (M : ClockedTapeATM) : WProg (7 + tapeAuxRegs + 12) :=
  wSwitchU (rU 18) (M.q + 1) (fun q =>
    wSwitchU (rU 24) 3 (fun a =>
      wSwitchU (rU 26) (2 ^ atmSymExp M) (fun g =>
        wSwitchU (rU 27) (2 ^ atmBranchDepth M)
          (fun idx => tapeWriteParamsProg (tapeChildParams M q a g idx))
          (tapeWriteParamsProg (0, 0, 0, 1, 1)))
      (tapeWriteParamsProg (0, 0, 0, 1, 1)))
    (tapeWriteParamsProg (0, 0, 0, 1, 1)))
    (tapeWriteParamsProg (0, 0, 0, 1, 1))

private theorem tapeTableU_wf (M : ClockedTapeATM) : (tapeTableU M).WF = true := by
  have hwp : ∀ prm, (tapeWriteParamsProg prm).WF = true := fun _ => by
    simp [tapeWriteParamsProg, WProg.WF, wConstU_wf]
  exact wSwitchU_wf _ _ (fun _ _ => wSwitchU_wf _ _ (fun _ _ =>
    wSwitchU_wf _ _ (fun _ _ => wSwitchU_wf _ _ (fun _ _ => hwp _) (hwp _)) (hwp _)) (hwp _)) (hwp _)

private theorem tapeTableU_nhs (M : ClockedTapeATM) : NoHighScratch 10 (tapeTableU M) := by
  have hwp : ∀ prm, NoHighScratch 10 (tapeWriteParamsProg prm) := fun _ => by
    unfold tapeWriteParamsProg
    repeat' (with_reducible apply NoHighScratch.seq)
    all_goals exact (wConstU_nhs _ _).mono (by decide)
  exact wSwitchU_nhs (by decide : 8 ≤ 10) _ _ (fun _ _ => wSwitchU_nhs (by decide : 8 ≤ 10) _ _
    (fun _ _ => wSwitchU_nhs (by decide : 8 ≤ 10) _ _
      (fun _ _ => wSwitchU_nhs (by decide : 8 ≤ 10) _ _ (fun _ _ => hwp _) (hwp _))
      (hwp _)) (hwp _)) (hwp _)

private theorem tapeTableU_runs (M : ClockedTapeATM) (w : List Bool) (ip : ℕ)
    (rg : Fin (7 + tapeAuxRegs + 12) → ℕ)
    (hq : rg (uL (rU 18)) < M.q + 1) (ha : rg (uL (rU 24)) < 3)
    (hg : rg (uL (rU 26)) < 2 ^ atmSymExp M) (hidx : rg (uL (rU 27)) < 2 ^ atmBranchDepth M)
    {Pcap K : ℕ} (hK : maxRegVal rg ≤ K) (hqP : M.q + 1 ≤ Pcap) (hgP : 2 ^ atmSymExp M ≤ Pcap)
    (hbP : 2 ^ atmBranchDepth M ≤ Pcap) (hPK : Pcap ≤ K) :
    let prm := tapeChildParams M (rg (uL (rU 18))) (rg (uL (rU 24))) (rg (uL (rU 26))) (rg (uL (rU 27)))
    WRuns (tapeTableU M) w ip rg true ip
      (fun r' => r' (uL (rU 28)) = prm.1 ∧ r' (uL (rU 29)) = prm.2.1 ∧ r' (uL (rU 30)) = prm.2.2.1 ∧
        r' (uL (rU 31)) = prm.2.2.2.1 ∧ r' (uL (rU 32)) = prm.2.2.2.2 ∧
        PresBelow 28 rg r' ∧ r' (uL (rU 33)) = rg (uL (rU 33)))
      (50 * (Pcap + 5)) K := by
  intro prm
  have h2P : 2 ≤ Pcap := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (atmSymExp_pos M)) hgP
  have hdir : ∀ d : Dir, dirCode d ≤ 2 := fun d => by cases d <;> decide
  have hwp_bnd : prm.1 ≤ 2 ∧ prm.2.1 ≤ M.q ∧ prm.2.2.1 < 2 ^ atmSymExp M ∧ prm.2.2.2.1 ≤ 2 ∧ prm.2.2.2.2 ≤ 2 := by
    dsimp only [prm, tapeChildParams]
    by_cases h0 : (atmDeltaAt M (rg (uL (rU 18))) (rg (uL (rU 24))) (rg (uL (rU 26)))).length = 0
    · simp only [h0, ↓reduceDIte]
      refine ⟨?_, Nat.zero_le _, Nat.two_pow_pos _, by decide, by decide⟩
      split_ifs <;> decide
    · simp only [h0, ↓reduceDIte]
      exact ⟨by decide, Nat.lt_succ_iff.mp (Fin.isLt _),
        swapNat_lt (lt_of_lt_of_le M.tm.blank.isLt (atmGamma_le_symBase M))
          (lt_of_lt_of_le (Fin.isLt _) (atmGamma_le_symBase M)),
        hdir _, hdir _⟩
  have hwp_le : ∀ prm' : ℕ × ℕ × ℕ × ℕ × ℕ,
      prm'.1 ≤ 2 → prm'.2.1 ≤ M.q → prm'.2.2.1 < 2 ^ atmSymExp M → prm'.2.2.2.1 ≤ 2 → prm'.2.2.2.2 ≤ 2 →
      ∀ r0 : Fin (7 + tapeAuxRegs + 12) → ℕ, maxRegVal r0 ≤ K →
      WRuns (tapeWriteParamsProg prm') w ip r0 true ip
        (fun r' => r' (uL (rU 28)) = prm'.1 ∧ r' (uL (rU 29)) = prm'.2.1 ∧
          r' (uL (rU 30)) = prm'.2.2.1 ∧ r' (uL (rU 31)) = prm'.2.2.2.1 ∧
          r' (uL (rU 32)) = prm'.2.2.2.2 ∧ PresBelow 28 r0 r' ∧ r' (uL (rU 33)) = r0 (uL (rU 33)))
        (2 * Pcap + 15) K := by
    intro prm' b1 b2 b3 b4 b5 r0 hr0
    have s1 := (wConstU_runs (rU 28) prm'.1 w ip r0).mono (fun _ h => h) le_rfl (max_le hr0 (by omega))
    refine WRuns.seq_step s1 (S₂ := 2 * Pcap + 12) (fun r1 h1 h1K => ?_) (by omega)
    have s2 := (wConstU_runs (rU 29) prm'.2.1 w ip r1).mono (fun _ h => h) le_rfl (max_le h1K (by omega))
    refine WRuns.seq_step s2 (S₂ := Pcap + 10) (fun r2 h2 h2K => ?_) (by omega)
    have s3 := (wConstU_runs (rU 30) prm'.2.2.1 w ip r2).mono (fun _ h => h) le_rfl (max_le h2K (by omega))
    refine WRuns.seq_step s3 (S₂ := 10) (fun r3 h3 h3K => ?_) (by omega)
    have s4 := (wConstU_runs (rU 31) prm'.2.2.2.1 w ip r3).mono (fun _ h => h) le_rfl (max_le h3K (by omega))
    refine WRuns.seq_step s4 (S₂ := 5) (fun r4 h4 h4K => ?_) (by omega)
    have s5 := (wConstU_runs (rU 32) prm'.2.2.2.2 w ip r4).mono (fun _ h => h) le_rfl (max_le h4K (by omega))
    exact s5.mono (fun r5 h5 =>
      ⟨(userUpd_ne h5 (rU_ne (by decide))).trans ((userUpd_ne h4 (rU_ne (by decide))).trans
        ((userUpd_ne h3 (rU_ne (by decide))).trans ((userUpd_ne h2 (rU_ne (by decide))).trans (userUpd_self h1)))),
       (userUpd_ne h5 (rU_ne (by decide))).trans ((userUpd_ne h4 (rU_ne (by decide))).trans
        ((userUpd_ne h3 (rU_ne (by decide))).trans (userUpd_self h2))),
       (userUpd_ne h5 (rU_ne (by decide))).trans ((userUpd_ne h4 (rU_ne (by decide))).trans (userUpd_self h3)),
       (userUpd_ne h5 (rU_ne (by decide))).trans (userUpd_self h4), userUpd_self h5,
       presBelow_trans (presBelow_of_userUpd h5 (by decide)) (presBelow_trans (presBelow_of_userUpd h4 (by decide))
        (presBelow_trans (presBelow_of_userUpd h3 (by decide))
          (presBelow_trans (presBelow_of_userUpd h2 (by decide)) (presBelow_of_userUpd h1 (by decide))))),
       (userUpd_ne h5 (rU_ne (by decide))).trans ((userUpd_ne h4 (rU_ne (by decide))).trans
        ((userUpd_ne h3 (rU_ne (by decide))).trans ((userUpd_ne h2 (rU_ne (by decide))).trans
          (userUpd_ne h1 (rU_ne (by decide))))))⟩)
      (by omega) le_rfl
  unfold tapeTableU
  refine (wSwitchU_runs (rU 18) (M.q + 1) _ _ w ip rg (S_br := 40 * (Pcap + 5)) hK
    (fun r1 hr1 h1K => ?_)).mono (fun _ h => h) (by omega) le_rfl
  have h1q := hr1 (rU 18); have h1a := hr1 (rU 24); have h1g := hr1 (rU 26); have h1i := hr1 (rU 27)
  simp only [hq, ↓reduceIte]
  refine (wSwitchU_runs (rU 24) 3 _ _ w ip r1 (S_br := 30 * (Pcap + 5)) h1K (fun r2 hr2 h2K => ?_)).mono
    (fun _ h => h) (by rw [h1a]; omega) le_rfl
  have h2g := (hr2 (rU 26)).trans h1g; have h2i := (hr2 (rU 27)).trans h1i
  simp only [show r1 (uL (rU 24)) < 3 by rw [h1a]; exact ha, ↓reduceIte]
  refine (wSwitchU_runs (rU 26) (2 ^ atmSymExp M) _ _ w ip r2 (S_br := 20 * (Pcap + 5)) h2K
    (fun r3 hr3 h3K => ?_)).mono (fun _ h => h) (by rw [h2g]; omega) le_rfl
  have h3i := (hr3 (rU 27)).trans h2i
  simp only [show r2 (uL (rU 26)) < 2 ^ atmSymExp M by rw [h2g]; exact hg, ↓reduceIte]
  refine (wSwitchU_runs (rU 27) (2 ^ atmBranchDepth M) _ _ w ip r3 (S_br := 3 * (Pcap + 5)) h3K
    (fun r4 hr4 h4K => ?_)).mono (fun _ h => h) (by rw [h3i]; omega) le_rfl
  simp only [show r3 (uL (rU 27)) < 2 ^ atmBranchDepth M by rw [h3i]; exact hidx, ↓reduceIte]
  rw [h3i, h2g, h1a]
  exact (hwp_le prm hwp_bnd.1 hwp_bnd.2.1 hwp_bnd.2.2.1 hwp_bnd.2.2.2.1 hwp_bnd.2.2.2.2 r4 h4K).mono
    (fun r5 ⟨a1, a2, a3, a4, a5, hp5, h33⟩ => ⟨a1, a2, a3, a4, a5,
      presBelow_trans hp5 (presBelow_trans (presBelow_of_userPreserved 28 hr4)
        (presBelow_trans (presBelow_of_userPreserved 28 hr3)
          (presBelow_trans (presBelow_of_userPreserved 28 hr2) (presBelow_of_userPreserved 28 hr1)))),
      h33.trans ((hr4 (rU 33)).trans ((hr3 (rU 33)).trans ((hr2 (rU 33)).trans (hr1 (rU 33)))))⟩)
    (by omega) le_rfl

private def tapePackItems (M : ClockedTapeATM) (rR rL rWh rIh rQ rPh rB rBs rN1 : Fin (7 + tapeAuxRegs)) :
    List (RadixSpec (7 + tapeAuxRegs) × Fin (7 + tapeAuxRegs)) :=
  [(.const (2 ^ atmBranchDepth M), rB), (.const (atmBranchDepth M), rPh), (.const (M.q + 1), rQ),
   (.reg rN1, rIh), (.reg rBs, rWh), (.reg rBs, rL), (.reg rBs, rR)]

private def tapePackCallProg (M : ClockedTapeATM) (outReg rHf rR rL rWh rIh rQ rPh rB : Fin (7 + tapeAuxRegs)) :
    WProg (7 + tapeAuxRegs + 12) :=
  wCopyU outReg rHf ;; wPackList outReg (rU 41) (tapePackItems M rR rL rWh rIh rQ rPh rB (rU 13) (rU 7))

private theorem tapePackCallProg_wf (M : ClockedTapeATM)
    (outReg rHf rR rL rWh rIh rQ rPh rB : Fin (7 + tapeAuxRegs)) :
    (tapePackCallProg M outReg rHf rR rL rWh rIh rQ rPh rB).WF = true := by
  simp [tapePackCallProg, WProg.WF, wCopyU_wf, wPackList_wf]

private theorem tapePackCallProg_nhs (M : ClockedTapeATM)
    (outReg rHf rR rL rWh rIh rQ rPh rB : Fin (7 + tapeAuxRegs)) :
    NoHighScratch 10 (tapePackCallProg M outReg rHf rR rL rWh rIh rQ rPh rB) :=
  NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide)) (wPackList_nhs (by decide) _ _ _)

private theorem tapePackCallProg_runs (M : ClockedTapeATM) (n S_eff : ℕ)
    (outReg rHf rR rL rWh rIh rQ rPh rB : Fin (7 + tapeAuxRegs))
    (hout : 33 ≤ outReg.val ∧ outReg.val < 35)
    (hneR : rR ≠ outReg ∧ rR ≠ rU 41) (hneL : rL ≠ outReg ∧ rL ≠ rU 41)
    (hneWh : rWh ≠ outReg ∧ rWh ≠ rU 41) (hneIh : rIh ≠ outReg ∧ rIh ≠ rU 41)
    (hneQ : rQ ≠ outReg ∧ rQ ≠ rU 41) (hnePh : rPh ≠ outReg ∧ rPh ≠ rU 41)
    (hneB : rB ≠ outReg ∧ rB ≠ rU 41) (_hneHf : rHf ≠ outReg ∧ rHf ≠ rU 41)
    (w : List Bool) (ip : ℕ) (rg : Fin (7 + tapeAuxRegs + 12) → ℕ)
    {K : ℕ} (hK : maxRegVal rg ≤ K)
    (hBs : rg (uL (rU 13)) = 2 ^ (atmSymExp M * max 1 S_eff))
    (hN1 : rg (uL (rU 7)) = n + 1)
    (hBK : atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3) ≤ K)
    (hr : rg (uL rR) < 2 ^ (atmSymExp M * max 1 S_eff))
    (hl : rg (uL rL) < 2 ^ (atmSymExp M * max 1 S_eff))
    (hwh : rg (uL rWh) < 2 ^ (atmSymExp M * max 1 S_eff))
    (hih : rg (uL rIh) < n + 1) (hq : rg (uL rQ) < M.q + 1)
    (hph : rg (uL rPh) < atmBranchDepth M) (hb : rg (uL rB) < 2 ^ atmBranchDepth M)
    (hhf : rg (uL rHf) < 3) :
    let B_s := 2 ^ (atmSymExp M * max 1 S_eff); let B := atmSizeCoeff M * ((n + 1) * B_s ^ 3)
    WRuns (tapePackCallProg M outReg rHf rR rL rWh rIh rQ rPh rB) w ip rg true ip
      (fun r' => r' (uL outReg) = tapePackState M n B_s (rg (uL rR)) (rg (uL rL))
        (rg (uL rWh)) (rg (uL rIh)) (rg (uL rQ)) (rg (uL rPh)) (rg (uL rB)) (rg (uL rHf)) ∧
        PresBelow outReg.val rg r')
      (2000 * (B + 5) ^ 2) K := by
  intro B_s B
  obtain ⟨hBs2, h1B, hnB, _, _, hBsB, hqB, hDB, hBbB, _⟩ := tapeStride_bounds M n S_eff
  have h1s : 1 ≤ (B + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have s1 := (wCopyU_runs outReg rHf w ip rg).mono (fun _ h => h) le_rfl hK
  refine WRuns.seq_step s1 (S₂ := 560 * (B + 5) ^ 2) (fun r1 hr1 h1K => ?_)
    (by
      have h38 : 14 * rg (uL rHf) + 10 ≤ 38 := by omega
      nlinarith only [h38, h1s])
  have hpres : ∀ u : Fin (7 + tapeAuxRegs), u ≠ outReg → r1 (uL u) = rg (uL u) :=
    fun _ hu => userUpd_ne hr1 hu
  have h1_out : r1 (uL outReg) = rg (uL rHf) := userUpd_self hr1
  have s2 := wPackList_runs outReg (rU 41) (Fin.ne_of_val_ne (by rw [rU_val]; omega))
    (tapePackItems M rR rL rWh rIh rQ rPh rB (rU 13) (rU 7)) w ip r1 h1K hBK
    (fun p hp => by
      simp only [tapePackItems, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.two_pow_pos _
      · exact atmBranchDepth_pos M
      · exact Nat.succ_pos _
      · rw [RadixSpec.val, hpres (rU 7) (Fin.ne_of_val_ne (by rw [rU_val]; omega)), hN1]; exact Nat.succ_pos _
      · rw [RadixSpec.val, hpres (rU 13) (Fin.ne_of_val_ne (by rw [rU_val]; omega)), hBs]; omega
      · rw [RadixSpec.val, hpres (rU 13) (Fin.ne_of_val_ne (by rw [rU_val]; omega)), hBs]; omega
      · rw [RadixSpec.val, hpres (rU 13) (Fin.ne_of_val_ne (by rw [rU_val]; omega)), hBs]; omega)
    (fun p hp => by
      simp only [tapePackItems, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hneB.1, hneB.2, by rw [hpres rB hneB.1]; omega, fun r h => by cases h⟩
      · exact ⟨hnePh.1, hnePh.2, by rw [hpres rPh hnePh.1]; omega, fun r h => by cases h⟩
      · exact ⟨hneQ.1, hneQ.2, by rw [hpres rQ hneQ.1]; omega, fun r h => by cases h⟩
      · refine ⟨hneIh.1, hneIh.2, by rw [hpres rIh hneIh.1]; omega, fun r h => ?_⟩
        cases h; exact ⟨Fin.ne_of_val_ne (by rw [rU_val]; omega), Fin.ne_of_val_ne (by decide),
          by rw [hpres (rU 7) (Fin.ne_of_val_ne (by rw [rU_val]; omega)), hN1]; exact hnB⟩
      · refine ⟨hneWh.1, hneWh.2, by rw [hpres rWh hneWh.1]; omega, fun r h => ?_⟩
        cases h; exact ⟨Fin.ne_of_val_ne (by rw [rU_val]; omega), Fin.ne_of_val_ne (by decide),
          by rw [hpres (rU 13) (Fin.ne_of_val_ne (by rw [rU_val]; omega)), hBs]; exact hBsB⟩
      · refine ⟨hneL.1, hneL.2, by rw [hpres rL hneL.1]; omega, fun r h => ?_⟩
        cases h; exact ⟨Fin.ne_of_val_ne (by rw [rU_val]; omega), Fin.ne_of_val_ne (by decide),
          by rw [hpres (rU 13) (Fin.ne_of_val_ne (by rw [rU_val]; omega)), hBs]; exact hBsB⟩
      · refine ⟨hneR.1, hneR.2, by rw [hpres rR hneR.1]; omega, fun r h => ?_⟩
        cases h; exact ⟨Fin.ne_of_val_ne (by rw [rU_val]; omega), Fin.ne_of_val_ne (by decide),
          by rw [hpres (rU 13) (Fin.ne_of_val_ne (by rw [rU_val]; omega)), hBs]; exact hBsB⟩)
    (fun p hp c hc => by
      simp only [tapePackItems, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hc <;> omega)
    (by
      have hfold : packFoldVal r1 (r1 (uL outReg)) (tapePackItems M rR rL rWh rIh rQ rPh rB (rU 13) (rU 7)) =
          tapePackState M n B_s (rg (uL rR)) (rg (uL rL)) (rg (uL rWh)) (rg (uL rIh))
            (rg (uL rQ)) (rg (uL rPh)) (rg (uL rB)) (rg (uL rHf)) := by
        simp only [tapePackItems, packFoldVal, RadixSpec.val, h1_out, hpres _ hneB.1, hpres _ hnePh.1,
          hpres _ hneQ.1, hpres _ hneIh.1, hpres _ hneWh.1, hpres _ hneL.1, hpres _ hneR.1,
          hpres (rU 13) (Fin.ne_of_val_ne (by rw [rU_val]; omega)),
          hpres (rU 7) (Fin.ne_of_val_ne (by rw [rU_val]; omega)), hN1, hBs]
        dsimp [tapePackState, B_s]; ring
      rw [hfold]
      exact (tapePackState_lt M hr hl hwh hih hq hph hb hhf).le)
  exact s2.mono (fun r2 ⟨h2o, h2p⟩ => ⟨by
    simp only [tapePackItems, packFoldVal, RadixSpec.val, h1_out, hpres _ hneB.1, hpres _ hnePh.1,
      hpres _ hneQ.1, hpres _ hneIh.1, hpres _ hneWh.1, hpres _ hneL.1, hpres _ hneR.1,
      hpres (rU 13) (Fin.ne_of_val_ne (by rw [rU_val]; omega)),
      hpres (rU 7) (Fin.ne_of_val_ne (by rw [rU_val]; omega)), hN1, hBs] at h2o
    rw [h2o]; dsimp [tapePackState, B_s]; ring,
    fun u hu => (h2p u (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega))).trans
      (hpres u (Fin.ne_of_val_ne (by omega)))⟩)
    (by
      dsimp only [B, B_s]
      simp only [tapePackItems, List.length_cons, List.length_nil]
      have h1s' : 1 ≤ (atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3) + 5) ^ 2 := by
        dsimp only [B, B_s] at h1s; exact h1s
      nlinarith only [h1s']) le_rfl

private def tapeDirMoveProg (dReg srcReg : Fin (7 + tapeAuxRegs)) : WProg (7 + tapeAuxRegs + 12) :=
  wIfZeroU dReg (wConstU (rU 41) 1 ;; wSubU (rU 42) srcReg (rU 41))
    (wConstU (rU 41) 2 ;; wIfEqU dReg (rU 41) (wAddConstU (rU 42) srcReg (rU 41) 1) (wCopyU (rU 42) srcReg))

private theorem tapeDirMoveProg_wf (dReg srcReg : Fin (7 + tapeAuxRegs)) :
    (tapeDirMoveProg dReg srcReg).WF = true := by
  simp [tapeDirMoveProg, WProg.WF, wIfZeroU_wf, wIfEqU_wf, wConstU_wf, wSubU_wf, wAddConstU_wf, wCopyU_wf]

private theorem tapeDirMoveProg_nhs (dReg srcReg : Fin (7 + tapeAuxRegs)) :
    NoHighScratch 10 (tapeDirMoveProg dReg srcReg) :=
  wIfZeroU_nhs (by decide : 3 ≤ 10) _ (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
    ((wSubU_nhs _ _ _).mono (by decide))) (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
    (wIfEqU_nhs (by decide : 4 ≤ 10) _ _ (wAddConstU_nhs (by decide : 2 ≤ 10) _ _ _ _)
      ((wCopyU_nhs _ _).mono (by decide))))

private theorem tapeDirMoveProg_runs (dReg srcReg : Fin (7 + tapeAuxRegs))
    (hd : dReg.val < 41) (hs : srcReg.val < 41) (w : List Bool) (ip : ℕ)
    (rg : Fin (7 + tapeAuxRegs + 12) → ℕ) {B K : ℕ} (hK : maxRegVal rg ≤ K)
    (h2B : 2 ≤ B) (hdp : rg (uL dReg) ≤ B) (hsp : rg (uL srcReg) + 1 ≤ B) (hBK : B ≤ K) :
    WRuns (tapeDirMoveProg dReg srcReg) w ip rg true ip
      (fun r' => r' (uL (rU 42)) = applyDirMove (rg (uL dReg)) (rg (uL srcReg)) ∧ PresBelow 41 rg r')
      (80 * (B + 5)) K := by
  unfold tapeDirMoveProg
  refine (wIfZeroU_runs dReg _ _ w ip rg (S_br := 70 * (B + 5)) hK
    (fun h0 r1 hr1 h1K => ?_) (fun hne r1 hr1 h1K => ?_)).mono
    (fun _ h => h) (by omega) le_rfl
  · have hs1 := (wConstU_below 41 (rU 41) (by decide) 1 w ip r1).mono (fun _ h => h) le_rfl (max_le h1K (by omega))
    refine WRuns.seq_step hs1 (S₂ := 25 * (B + 5)) (fun r2 ⟨h2_41, h2p⟩ h2K => ?_) (by omega)
    have hp := presBelow_trans h2p (presBelow_of_userPreserved 41 hr1)
    exact (wSubU_below 41 (rU 42) srcReg (rU 41) (by decide) w ip r2).mono
      (fun r3 ⟨h3, h3p⟩ => ⟨by rw [h3, presBelow_eq hp srcReg hs, h2_41]; simp only [applyDirMove, h0, ↓reduceIte],
        presBelow_trans h3p hp⟩)
      (by rw [presBelow_eq hp srcReg hs, h2_41]; omega) h2K
  · have hs1 := (wConstU_below 41 (rU 41) (by decide) 2 w ip r1).mono (fun _ h => h) le_rfl (max_le h1K (by omega))
    refine WRuns.seq_step hs1 (S₂ := 60 * (B + 5)) (fun r2 ⟨h2_41, h2p⟩ h2K => ?_) (by omega)
    have hp := presBelow_trans h2p (presBelow_of_userPreserved 41 hr1)
    have hd_eq : r2 (uL dReg) = rg (uL dReg) := presBelow_eq hp dReg hd
    have hs_eq : r2 (uL srcReg) = rg (uL srcReg) := presBelow_eq hp srcReg hs
    refine (wIfEqU_runs dReg (rU 41) _ _ w ip r2 (S_br := 25 * (B + 5)) h2K (fun heq r3 hr3 h3K => ?_)
      (fun hne2 r3 hr3 h3K => ?_)).mono (fun _ h => h) (by rw [hd_eq, h2_41]; omega) le_rfl
    · have hp3 := presBelow_trans (presBelow_of_userPreserved 41 hr3) hp
      rw [hd_eq, h2_41] at heq
      exact (wAddConstU_runs 41 (rU 42) srcReg (rU 41) (by decide) (by decide)
          (Fin.ne_of_val_ne (by rw [rU_val]; omega)) 1
          w ip r3 h3K (by omega) (by rw [presBelow_eq hp3 srcReg hs]; omega)).mono
        (fun r4 ⟨h4, h4p⟩ => ⟨by rw [h4, presBelow_eq hp3 srcReg hs]; simp [applyDirMove, hne, heq],
          presBelow_trans h4p hp3⟩)
        (by rw [presBelow_eq hp3 srcReg hs]; omega) le_rfl
    · have hp3 := presBelow_trans (presBelow_of_userPreserved 41 hr3) hp
      rw [hd_eq, h2_41] at hne2
      exact (wCopyU_below 41 (rU 42) srcReg (by decide) w ip r3).mono
        (fun r4 ⟨h4, h4p⟩ => ⟨by rw [h4, presBelow_eq hp3 srcReg hs]; simp [applyDirMove, hne, hne2],
          presBelow_trans h4p hp3⟩)
        (by rw [presBelow_eq hp3 srcReg hs]; omega) h3K

private def tapePushTailProg (M : ClockedTapeATM) : WProg (7 + tapeAuxRegs + 12) :=
  let B_sym := 2 ^ atmSymExp M
  wDivModConstU false (rU 41) (rU 14) (rU 42) B_sym ;;
  wMulConstU (rU 42) (rU 41) (rU 36) B_sym ;;
  wAddU (rU 41) (rU 42) (rU 30)

private theorem tapePushTailProg_wf (M : ClockedTapeATM) : (tapePushTailProg M).WF = true := by
  simp [tapePushTailProg, WProg.WF, wDivModConstU_wf, wMulConstU_wf, wAddU_wf]

private theorem tapePushTailProg_nhs (M : ClockedTapeATM) : NoHighScratch 10 (tapePushTailProg M) :=
  NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
    (NoHighScratch.seq (wMulConstU_nhs (by decide : 4 ≤ 10) _ _ _ _)
      ((wAddU_nhs _ _ _).mono (by decide : 2 ≤ 10)))

private def tapeApplyRLProg (M : ClockedTapeATM) : WProg (7 + tapeAuxRegs + 12) :=
  let B_sym := 2 ^ atmSymExp M
  wIfZeroU (rU 32)
    (wIfZeroU (rU 16)
      (tapePushTailProg M ;; wDivModU true (rU 35) (rU 41) (rU 13) ;; wConstU (rU 36) 0)
      (tapePushTailProg M ;; wMulConstU (rU 42) (rU 41) (rU 36) B_sym ;;
       wDivModConstU true (rU 41) (rU 15) (rU 36) B_sym ;; wAddU (rU 36) (rU 42) (rU 41) ;;
       wDivModU true (rU 35) (rU 36) (rU 13) ;; wDivModConstU false (rU 41) (rU 15) (rU 42) B_sym ;;
       wDivModU true (rU 36) (rU 41) (rU 13)))
    (wConstU (rU 42) 2 ;; wIfEqU (rU 32) (rU 42)
      (wDivModConstU false (rU 41) (rU 14) (rU 42) B_sym ;; wDivModU true (rU 35) (rU 41) (rU 13) ;;
       wMulConstU (rU 41) (rU 15) (rU 42) B_sym ;; wAddU (rU 42) (rU 41) (rU 30) ;;
       wDivModU true (rU 36) (rU 42) (rU 13))
      (tapePushTailProg M ;; wDivModU true (rU 35) (rU 41) (rU 13) ;;
       wDivModU true (rU 36) (rU 15) (rU 13)))

private theorem tapeApplyRLProg_wf (M : ClockedTapeATM) : (tapeApplyRLProg M).WF = true := by
  simp [tapeApplyRLProg, WProg.WF, tapePushTailProg_wf, wIfZeroU_wf, wIfEqU_wf, wDivModConstU_wf,
    wMulConstU_wf, wAddU_wf, wDivModU_wf, wConstU_wf]

private theorem tapeApplyRLProg_nhs (M : ClockedTapeATM) : NoHighScratch 10 (tapeApplyRLProg M) := by
  unfold tapeApplyRLProg
  apply wIfZeroU_nhs (by decide : 3 ≤ 10)
  · apply wIfZeroU_nhs (by decide : 3 ≤ 10)
    · exact NoHighScratch.seq (tapePushTailProg_nhs M)
        (NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono (by decide : 6 ≤ 10))
          ((wConstU_nhs _ _).mono (by decide)))
    · exact NoHighScratch.seq (tapePushTailProg_nhs M)
        (NoHighScratch.seq (wMulConstU_nhs (by decide : 4 ≤ 10) _ _ _ _)
          (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
            (NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by decide : 2 ≤ 10))
              (NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono (by decide : 6 ≤ 10))
                (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
                  ((wDivModU_nhs _ _ _ _).mono (by decide : 6 ≤ 10)))))))
  · apply NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
    apply wIfEqU_nhs (by decide : 4 ≤ 10) _
    · exact NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
        (NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono (by decide : 6 ≤ 10))
          (NoHighScratch.seq (wMulConstU_nhs (by decide : 4 ≤ 10) _ _ _ _)
            (NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by decide : 2 ≤ 10))
              ((wDivModU_nhs _ _ _ _).mono (by decide : 6 ≤ 10)))))
    · exact NoHighScratch.seq (tapePushTailProg_nhs M)
        (NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono (by decide : 6 ≤ 10))
          ((wDivModU_nhs _ _ _ _).mono (by decide : 6 ≤ 10)))

private theorem tapeApplyRLProg_runs (M : ClockedTapeATM) (n S_eff : ℕ) (w : List Bool) (ip : ℕ)
    (rg : Fin (7 + tapeAuxRegs + 12) → ℕ) {K : ℕ} (hK : maxRegVal rg ≤ K)
    (hBs : rg (uL (rU 13)) = 2 ^ (atmSymExp M * max 1 S_eff))
    (hr : rg (uL (rU 14)) < 2 ^ (atmSymExp M * max 1 S_eff))
    (hl : rg (uL (rU 15)) < 2 ^ (atmSymExp M * max 1 S_eff))
    (hwh : rg (uL (rU 16)) < 2 ^ (atmSymExp M * max 1 S_eff))
    (hv : rg (uL (rU 30)) < 2 ^ atmSymExp M)
    (hdw : rg (uL (rU 32)) ≤ 2)
    (hBK : atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3) ≤ K) :
    let B_s := 2 ^ (atmSymExp M * max 1 S_eff); let B := atmSizeCoeff M * ((n + 1) * B_s ^ 3)
    let B_sym := 2 ^ atmSymExp M; let dw := rg (uL (rU 32)); let wh := rg (uL (rU 16))
    let r := rg (uL (rU 14)); let l := rg (uL (rU 15)); let v := rg (uL (rU 30))
    let tailR := r / B_sym
    WRuns (tapeApplyRLProg M) w ip rg true ip
      (fun r' =>
        r' (uL (rU 35)) = (if dw = 0 then
          (if wh = 0 then tailR * B_sym + v else (tailR * B_sym + v) * B_sym + l % B_sym)
          else if dw = 2 then tailR else tailR * B_sym + v) % B_s ∧
        r' (uL (rU 36)) = (if dw = 0 then (if wh = 0 then 0 else l / B_sym)
          else if dw = 2 then l * B_sym + v else l) % B_s ∧
        PresBelow 35 rg r')
      (2000 * (B + 5) ^ 2) K := by
  intro B_s B B_sym dw wh r l v tailR
  change r < B_s at hr; change l < B_s at hl; change wh < B_s at hwh; change B ≤ K at hBK
  obtain ⟨hBs2, h1B, _, _, hB3B, hBsB, _, _, _, hBsymBs⟩ := tapeStride_bounds M n S_eff
  change 2 ≤ B_s at hBs2; change 1 ≤ B at h1B; change B_s ^ 3 ≤ B at hB3B
  change B_s ≤ B at hBsB; change B_sym ≤ B_s at hBsymBs
  have hBsymB : B_sym ≤ B := le_trans hBsymBs hBsB
  have h1Bsym : 1 ≤ B_sym := Nat.two_pow_pos _
  have hpow3 : B_s ^ 3 = B_s * B_s ^ 2 := by ring
  have htr : tailR ≤ r := Nat.div_le_self _ _
  have htv : tailR * B_sym + v < B_s + B_sym := by
    have := Nat.div_mul_le_self r B_sym; dsimp [tailR]; omega
  have htvB : tailR * B_sym + v ≤ B := by
    have : B_s + B_sym ≤ 2 * B_s := by omega
    have h6cm : 6 ≤ atmSizeCoeff M := atmSizeCoeff_pos M
    have hBs_le_prod : B_s ≤ (n + 1) * B_s ^ 3 := by
      calc B_s = 1 * B_s := (Nat.one_mul _).symm
        _ ≤ (n + 1) * B_s ^ 3 := Nat.mul_le_mul (Nat.succ_pos n) (Nat.le_self_pow (by decide) _)
    have h6 : 6 * B_s ≤ B := Nat.mul_le_mul h6cm hBs_le_prod
    omega
  have hBsq_3 : B_s ^ 2 ≤ B_s ^ 3 := by nlinarith only [hBs2, hpow3]
  have hBs_3 : B_s ≤ B_s ^ 3 := le_trans (by nlinarith only [hBs2]) hBsq_3
  have h6B3 : 6 * B_s ^ 3 ≤ B := by
    have hcm : 6 ≤ atmSizeCoeff M := atmSizeCoeff_pos M
    calc 6 * B_s ^ 3 ≤ atmSizeCoeff M * (1 * B_s ^ 3) := by
          simpa using Nat.mul_le_mul_right (B_s ^ 3) hcm
      _ ≤ atmSizeCoeff M * ((n + 1) * B_s ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_pos n))
  have htriB : (tailR * B_sym + v) * B_sym + l % B_sym ≤ B := by
    have h1 : (tailR * B_sym + v) * B_sym ≤ 2 * B_s ^ 2 := by
      have : (tailR * B_sym + v) * B_sym ≤ (2 * B_s) * B_s :=
        Nat.mul_le_mul (by omega : tailR * B_sym + v ≤ 2 * B_s) hBsymBs
      nlinarith only [this]
    have h2 : l % B_sym < B_sym := Nat.mod_lt _ h1Bsym
    have h3 : 2 * B_s ^ 2 + B_sym ≤ 3 * B_s ^ 3 := by omega
    calc (tailR * B_sym + v) * B_sym + l % B_sym ≤ 2 * B_s ^ 2 + B_sym := by omega
      _ ≤ 3 * B_s ^ 3 := h3
      _ ≤ B := by omega
  have hlvB : l * B_sym + v ≤ B := by
    have h1 : l * B_sym ≤ B_s ^ 2 := by
      have := Nat.mul_le_mul hl.le hBsymBs
      nlinarith only [this]
    calc l * B_sym + v ≤ B_s ^ 2 + B_sym := by omega
      _ ≤ 2 * B_s ^ 3 := by omega
      _ ≤ B := by omega
  have h1s : 1 ≤ (B + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hPush_ok : ∀ (r0 : Fin (7 + tapeAuxRegs + 12) → ℕ),
      maxRegVal r0 ≤ K → r0 (uL (rU 14)) = r → r0 (uL (rU 30)) = v →
      WRuns (tapePushTailProg M)
        w ip r0 true ip (fun r' => r' (uL (rU 41)) = tailR * B_sym + v ∧ PresBelow 35 r0 r')
        (300 * (B + 5) ^ 2) K := by
    intro r0 hr0 h0r h0v
    unfold tapePushTailProg
    have s1 := wDivModConstU_runs_keep false (rU 41) (rU 14) (rU 42)
      (rU_ne (by decide)) (rU_ne (by decide)) B_sym w ip r0 hr0 (le_trans hBsymB hBK)
    refine WRuns.seq_step s1 (S₂ := 120 * (B + 5) ^ 2) (fun r1 ⟨h1_41, h1k⟩ h1K => ?_)
      (by
        rw [h0r]
        have hrB : r ≤ B := le_trans hr.le hBsB
        have hsum : r + B_sym + 2 ≤ 2 * (B + 5) := by omega
        have hsq := Nat.pow_le_pow_left hsum 2
        nlinarith only [hsq, h1s])
    have h1t : r1 (uL (rU 41)) = tailR := by
      simp only [Bool.false_eq_true, ↓reduceIte] at h1_41
      rw [h1_41, h0r]
    have h1v : r1 (uL (rU 30)) = v := (h1k (rU 30) (rU_ne (by decide)) (rU_ne (by decide))).trans h0v
    have s2 := wMulConstU_runs_keep (rU 42) (rU 41) (rU 36)
      (rU_ne (by decide)) (rU_ne (by decide)) B_sym w ip r1 h1K (le_trans hBsymB hBK)
      (by rw [h1t]; exact le_trans (Nat.le_add_right _ _) (le_trans htvB hBK))
    refine WRuns.seq_step s2 (S₂ := 25 * (B + 5) ^ 2) (fun r2 ⟨h2_42, h2k⟩ h2K => ?_)
      (by
        rw [h1t]
        have htrB : tailR ≤ B := le_trans htr (le_trans hr.le hBsB)
        have hsum : tailR + B_sym + 2 ≤ 2 * (B + 5) := by omega
        have hsq := Nat.pow_le_pow_left hsum 2
        nlinarith only [hsq, h1s])
    have h2_42' : r2 (uL (rU 42)) = tailR * B_sym := by rw [h2_42, h1t]
    have h2v : r2 (uL (rU 30)) = v := (h2k (rU 30) (rU_ne (by decide)) (rU_ne (by decide))).trans h1v
    exact (wAddU_runs (rU 41) (rU 42) (rU 30) w ip r2).mono
      (fun r3 h3 => ⟨by rw [userUpd_self h3, h2_42', h2v],
        fun u hu => (userUpd_ne h3 (Fin.ne_of_val_ne (by rw [rU_val]; omega))).trans
          ((h2k u (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega))).trans
            (h1k u (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega))))⟩)
      (by rw [h2_42', h2v]; nlinarith only [htvB, h1B])
      (max_le h2K (by rw [h2_42', h2v]; exact le_trans htvB hBK))
  unfold tapeApplyRLProg
  refine (wIfZeroU_runs (rU 32) _ _ w ip rg (S_br := 1950 * (B + 5) ^ 2) hK
    (fun h0 r1 hr1 h1K => ?_) (fun hne r1 hr1 h1K => ?_)).mono
    (fun _ h => h)
    (by
      have h21 : 7 * rg (uL (rU 32)) + 7 ≤ 21 := by omega
      nlinarith only [h21, h1s])
    le_rfl
  · have h1p := presBelow_of_userPreserved 35 hr1
    have h1_16 : r1 (uL (rU 16)) = wh := h1p (rU 16) (by decide)
    have hBsq : B ≤ (B + 5) ^ 2 := by nlinarith only [h1B]
    refine (wIfZeroU_runs (rU 16) _ _ w ip r1 (S_br := 1800 * (B + 5) ^ 2) h1K
      (fun hwh0 r2 hr2 h2K => ?_) (fun hwhn r2 hr2 h2K => ?_)).mono
      (fun _ h => h)
      (by
        rw [h1_16]
        have hwhB : wh ≤ B := le_trans hwh.le hBsB
        nlinarith only [hwhB, hBsq, h1s])
      le_rfl
    · have hp2 := presBelow_trans (presBelow_of_userPreserved 35 hr2) h1p
      have hp_o := hPush_ok r2 h2K (hp2 (rU 14) (by decide)) (hp2 (rU 30) (by decide))
      refine WRuns.seq_step hp_o (S₂ := 1450 * (B + 5) ^ 2) (fun r3 ⟨h3_41, h3p⟩ h3K => ?_)
        (by nlinarith only [h1s])
      have hp3 := presBelow_trans h3p hp2
      have h3_13 : r3 (uL (rU 13)) = B_s := (hp3 (rU 13) (by decide)).trans hBs
      have s4 := (wDivModU_below true 35 (rU 35) (rU 41) (rU 13) (by decide) w ip r3).mono
        (fun _ h => h) le_rfl h3K
      refine WRuns.seq_step s4 (S₂ := 20 * (B + 5) ^ 2) (fun r4 ⟨h4_35, h4p⟩ h4K => ?_)
        (by
          rw [h3_41, h3_13]
          have hmul := Nat.mul_le_mul (by omega : tailR * B_sym + v + 1 ≤ B + 1)
            (by omega : tailR * B_sym + v + B_s + 1 ≤ 2 * B + 1)
          nlinarith only [hmul, h1s])
      have hp4 := presBelow_trans (presBelow_mono (by decide) h4p) hp3
      have hdw0 : dw = 0 := h0
      have hwh0' : wh = 0 := (h1p (rU 16) (by decide)).symm.trans hwh0
      exact (wConstU_runs (rU 36) 0 w ip r4).mono (fun r5 h5 =>
        ⟨by have h5_35 : r5 (uL (rU 35)) = r4 (uL (rU 35)) := userUpd_ne h5 (rU_ne (by decide))
            simp [hdw0, hwh0', h5_35, h4_35, h3_41, h3_13],
         by have h5_36 : r5 (uL (rU 36)) = 0 := userUpd_self h5
            simp [hdw0, hwh0', h5_36],
         presBelow_trans (presBelow_of_userUpd h5 (by decide)) hp4⟩)
        (by nlinarith only [h1s])
        (max_le h4K (Nat.zero_le _))
    · have hp2 := presBelow_trans (presBelow_of_userPreserved 35 hr2) h1p
      have hp_o := hPush_ok r2 h2K (hp2 (rU 14) (by decide)) (hp2 (rU 30) (by decide))
      refine WRuns.seq_step hp_o (S₂ := 1500 * (B + 5) ^ 2) (fun r3 ⟨h3_41, h3p⟩ h3K => ?_)
        (by nlinarith only [h1s])
      have hp3 := presBelow_trans h3p hp2
      have h3_15 : r3 (uL (rU 15)) = l := hp3 (rU 15) (by decide)
      have s4 := wMulConstU_runs_keep (rU 42) (rU 41) (rU 36) (rU_ne (by decide)) (rU_ne (by decide))
        B_sym w ip r3 h3K (le_trans hBsymB hBK)
        (by rw [h3_41]; exact le_trans (le_trans (Nat.le_add_right _ _) htriB) hBK)
      refine WRuns.seq_step s4 (S₂ := 1350 * (B + 5) ^ 2) (fun r4 ⟨h4_42, h4k⟩ h4K => ?_)
        (by
          rw [h3_41]
          have hsum : tailR * B_sym + v + B_sym + 2 ≤ 2 * (B + 5) := by omega
          have hsq := Nat.pow_le_pow_left hsum 2
          nlinarith only [hsq, h1s])
      have hp4 := presBelow_trans (fun u hu => h4k u (Fin.ne_of_val_ne (by rw [rU_val]; omega))
        (Fin.ne_of_val_ne (by rw [rU_val]; omega))) hp3
      have h4_15 : r4 (uL (rU 15)) = l := (h4k (rU 15) (rU_ne (by decide)) (rU_ne (by decide))).trans h3_15
      have s5 := wDivModConstU_runs_keep true (rU 41) (rU 15) (rU 36) (rU_ne (by decide)) (rU_ne (by decide))
        B_sym w ip r4 h4K (le_trans hBsymB hBK)
      refine WRuns.seq_step s5 (S₂ := 1150 * (B + 5) ^ 2) (fun r5 ⟨h5_41, h5k⟩ h5K => ?_)
        (by
          rw [h4_15]
          have hlB : l ≤ B := le_trans hl.le hBsB
          have hsum : l + B_sym + 2 ≤ 2 * (B + 5) := by omega
          have hsq := Nat.pow_le_pow_left hsum 2
          nlinarith only [hsq, h1s])
      have hp5 := presBelow_trans (fun u hu => h5k u (Fin.ne_of_val_ne (by rw [rU_val]; omega))
        (Fin.ne_of_val_ne (by rw [rU_val]; omega))) hp4
      have h5_42 : r5 (uL (rU 42)) = (tailR * B_sym + v) * B_sym := by
        rw [h5k (rU 42) (rU_ne (by decide)) (rU_ne (by decide)), h4_42, h3_41]
      have h5_41' : r5 (uL (rU 41)) = l % B_sym := by
        simp only [↓reduceIte] at h5_41
        rw [h5_41, h4_15]
      have s6 := (wAddU_runs (rU 36) (rU 42) (rU 41) w ip r5).mono (fun _ h => h) le_rfl
        (max_le h5K (by rw [h5_42, h5_41']; exact le_trans htriB hBK))
      refine WRuns.seq_step s6 (S₂ := 1050 * (B + 5) ^ 2) (fun r6 h6 h6K => ?_)
        (by rw [h5_42, h5_41']; nlinarith only [htriB, h1B])
      have hp6 := presBelow_trans (presBelow_of_userUpd h6 (by decide)) hp5
      have h6_36 : r6 (uL (rU 36)) = (tailR * B_sym + v) * B_sym + l % B_sym := by rw [userUpd_self h6, h5_42, h5_41']
      have h6_13 : r6 (uL (rU 13)) = B_s := (hp6 (rU 13) (by decide)).trans hBs
      have s7 := (wDivModU_runs true (rU 35) (rU 36) (rU 13) w ip r6).mono (fun _ h => h) le_rfl h6K
      refine WRuns.seq_step s7 (S₂ := 850 * (B + 5) ^ 2) (fun r7 h7 h7K => ?_)
        (by
          rw [h6_36, h6_13]
          have hmul := Nat.mul_le_mul (by omega : (tailR * B_sym + v) * B_sym + l % B_sym + 1 ≤ B + 1)
            (by omega : (tailR * B_sym + v) * B_sym + l % B_sym + B_s + 1 ≤ 2 * B + 1)
          nlinarith only [hmul, h1s])
      have hp7 := presBelow_trans (presBelow_of_userUpd h7 (by decide)) hp6
      have h7_35 : r7 (uL (rU 35)) = ((tailR * B_sym + v) * B_sym + l % B_sym) % B_s := by
        rw [userUpd_self h7, h6_36, h6_13]; rfl
      have h7_15 : r7 (uL (rU 15)) = l := hp7 (rU 15) (by decide)
      have s8 := wDivModConstU_runs_keep false (rU 41) (rU 15) (rU 42) (rU_ne (by decide)) (rU_ne (by decide))
        B_sym w ip r7 h7K (le_trans hBsymB hBK)
      refine WRuns.seq_step s8 (S₂ := 650 * (B + 5) ^ 2) (fun r8 ⟨h8_41, h8k⟩ h8K => ?_)
        (by
          rw [h7_15]
          have hlB : l ≤ B := le_trans hl.le hBsB
          have hsum : l + B_sym + 2 ≤ 2 * (B + 5) := by omega
          have hsq := Nat.pow_le_pow_left hsum 2
          nlinarith only [hsq, h1s])
      have hp8 := presBelow_trans (fun u hu => h8k u (Fin.ne_of_val_ne (by rw [rU_val]; omega))
        (Fin.ne_of_val_ne (by rw [rU_val]; omega))) hp7
      have h8_35 : r8 (uL (rU 35)) = r7 (uL (rU 35)) := h8k (rU 35) (rU_ne (by decide)) (rU_ne (by decide))
      have h8_41' : r8 (uL (rU 41)) = l / B_sym := by
        simp only [Bool.false_eq_true, ↓reduceIte] at h8_41
        rw [h8_41, h7_15]
      have h8_13 : r8 (uL (rU 13)) = B_s := (hp8 (rU 13) (by decide)).trans hBs
      have hdw0 : dw = 0 := h0
      have hwhn' : wh ≠ 0 := fun hz => hwhn ((h1p (rU 16) (by decide)).trans hz)
      exact (wDivModU_runs true (rU 36) (rU 41) (rU 13) w ip r8).mono (fun r9 h9 =>
        ⟨by have h9_35 : r9 (uL (rU 35)) = r8 (uL (rU 35)) := userUpd_ne h9 (rU_ne (by decide))
            simp [hdw0, hwhn', h9_35, h8_35, h7_35],
         by have h9_36 : r9 (uL (rU 36)) = _ := userUpd_self h9
            simp [hdw0, hwhn', h9_36, h8_41', h8_13],
         presBelow_trans (presBelow_of_userUpd h9 (by decide)) hp8⟩)
        (by
          rw [h8_41', h8_13]
          have hldiv : l / B_sym ≤ B := le_trans (Nat.div_le_self _ _) (le_trans hl.le hBsB)
          have hmul := Nat.mul_le_mul (by omega : l / B_sym + 1 ≤ B + 1)
            (by omega : l / B_sym + B_s + 1 ≤ 2 * B + 1)
          nlinarith only [hmul, h1s]) h8K
  · have h1p := presBelow_of_userPreserved 35 hr1
    have s0 := (wConstU_below 35 (rU 42) (by decide) 2 w ip r1).mono (fun _ h => h) le_rfl (max_le h1K (by omega))
    refine WRuns.seq_step s0 (S₂ := 1920 * (B + 5) ^ 2) (fun r2 ⟨h2_42, h2p⟩ h2K => ?_) (by nlinarith only [h1s])
    have hp2 := presBelow_trans h2p h1p
    have h2_32 : r2 (uL (rU 32)) = dw := hp2 (rU 32) (by decide)
    have hBsq : B ≤ (B + 5) ^ 2 := by nlinarith only [h1B]
    refine (wIfEqU_runs (rU 32) (rU 42) _ _ w ip r2 (S_br := 1880 * (B + 5) ^ 2) h2K
      (fun heq r3 hr3 h3K => ?_) (fun hne2 r3 hr3 h3K => ?_)).mono (fun _ h => h)
      (by
        rw [h2_32, h2_42]
        have hdwB : dw ≤ B := by omega
        nlinarith only [hdwB, hBsq, h1s])
      le_rfl
    · rw [h2_32, h2_42] at heq
      have hp3 := presBelow_trans (presBelow_of_userPreserved 35 hr3) hp2
      have h3_14 : r3 (uL (rU 14)) = r := hp3 (rU 14) (by decide)
      have s1 := wDivModConstU_runs_keep false (rU 41) (rU 14) (rU 42) (rU_ne (by decide)) (rU_ne (by decide))
        B_sym w ip r3 h3K (le_trans hBsymB hBK)
      refine WRuns.seq_step s1 (S₂ := 1700 * (B + 5) ^ 2) (fun r4 ⟨h4_41, h4k⟩ h4K => ?_)
        (by
          rw [h3_14]
          have hrB : r ≤ B := le_trans hr.le hBsB
          have hsum : r + B_sym + 2 ≤ 2 * (B + 5) := by omega
          have hsq := Nat.pow_le_pow_left hsum 2
          nlinarith only [hsq, h1s])
      have hp4 := presBelow_trans (fun u hu => h4k u (Fin.ne_of_val_ne (by rw [rU_val]; omega))
        (Fin.ne_of_val_ne (by rw [rU_val]; omega))) hp3
      have h4_41' : r4 (uL (rU 41)) = tailR := by
        simp only [Bool.false_eq_true, ↓reduceIte] at h4_41
        rw [h4_41, h3_14]
      have h4_13 : r4 (uL (rU 13)) = B_s := (hp4 (rU 13) (by decide)).trans hBs
      have s2 := (wDivModU_below true 35 (rU 35) (rU 41) (rU 13) (by decide) w ip r4).mono
        (fun _ h => h) le_rfl h4K
      refine WRuns.seq_step s2 (S₂ := 1500 * (B + 5) ^ 2) (fun r5 ⟨h5_35, h5p⟩ h5K => ?_)
        (by
          rw [h4_41', h4_13]
          have htrB : tailR ≤ B := le_trans htr (le_trans hr.le hBsB)
          have hmul := Nat.mul_le_mul (by omega : tailR + 1 ≤ B + 1) (by omega : tailR + B_s + 1 ≤ 2 * B + 1)
          nlinarith only [hmul, h1s])
      have hp5 := presBelow_trans (presBelow_mono (by decide) h5p) hp4
      have h5_35' : r5 (uL (rU 35)) = tailR % B_s := by
        simp only [↓reduceIte] at h5_35
        rw [h5_35, h4_41', h4_13]
      have h5_15 : r5 (uL (rU 15)) = l := hp5 (rU 15) (by decide)
      have s3 := wMulConstU_runs_keep (rU 41) (rU 15) (rU 42) (rU_ne (by decide)) (rU_ne (by decide))
        B_sym w ip r5 h5K (le_trans hBsymB hBK)
        (by rw [h5_15]; exact le_trans (Nat.le_add_right _ _) (le_trans hlvB hBK))
      refine WRuns.seq_step s3 (S₂ := 1350 * (B + 5) ^ 2) (fun r6 ⟨h6_41, h6k⟩ h6K => ?_)
        (by
          rw [h5_15]
          have hlB : l ≤ B := le_trans hl.le hBsB
          have hsum : l + B_sym + 2 ≤ 2 * (B + 5) := by omega
          have hsq := Nat.pow_le_pow_left hsum 2
          nlinarith only [hsq, h1s])
      have hp6 := presBelow_trans (fun u hu => h6k u (Fin.ne_of_val_ne (by rw [rU_val]; omega))
        (Fin.ne_of_val_ne (by rw [rU_val]; omega))) hp5
      have h6_35 : r6 (uL (rU 35)) = tailR % B_s := (h6k (rU 35) (rU_ne (by decide)) (rU_ne (by decide))).trans h5_35'
      have h6_41' : r6 (uL (rU 41)) = l * B_sym := by rw [h6_41, h5_15]
      have h6_30 : r6 (uL (rU 30)) = v := hp6 (rU 30) (by decide)
      have s4 := (wAddU_runs (rU 42) (rU 41) (rU 30) w ip r6).mono (fun _ h => h) le_rfl
        (max_le h6K (by rw [h6_41', h6_30]; exact le_trans hlvB hBK))
      refine WRuns.seq_step s4 (S₂ := 1200 * (B + 5) ^ 2) (fun r7 h7 h7K => ?_)
        (by rw [h6_41', h6_30]; nlinarith only [hlvB, h1B])
      have hp7 := presBelow_trans (presBelow_of_userUpd h7 (by decide)) hp6
      have h7_35 : r7 (uL (rU 35)) = tailR % B_s := (userUpd_ne h7 (rU_ne (by decide))).trans h6_35
      have h7_42 : r7 (uL (rU 42)) = l * B_sym + v := by rw [userUpd_self h7, h6_41', h6_30]
      have h7_13 : r7 (uL (rU 13)) = B_s := (hp7 (rU 13) (by decide)).trans hBs
      exact (wDivModU_below true (cut := 36) (rU 36) (rU 42) (rU 13) (by decide) w ip r7).mono
        (fun r8 ⟨h8_36, h8p⟩ =>
          ⟨by simp [hne, heq, presBelow_eq h8p (rU 35) (by decide), h7_35],
           by simp [hne, heq, h8_36, h7_42, h7_13],
           presBelow_trans (presBelow_mono (by decide) h8p) hp7⟩)
        (by
          rw [h7_42, h7_13]
          have hmul := Nat.mul_le_mul (by omega : l * B_sym + v + 1 ≤ B + 1)
            (by omega : l * B_sym + v + B_s + 1 ≤ 2 * B + 1)
          nlinarith only [hmul, h1s]) h7K
    · rw [h2_32, h2_42] at hne2
      have hp3 := presBelow_trans (presBelow_of_userPreserved 35 hr3) hp2
      have hp_o := hPush_ok r3 h3K (hp3 (rU 14) (by decide)) (hp3 (rU 30) (by decide))
      refine WRuns.seq_step hp_o (S₂ := 1500 * (B + 5) ^ 2) (fun r4 ⟨h4_41, h4p⟩ h4K => ?_)
        (by nlinarith only [h1s])
      have hp4 := presBelow_trans h4p hp3
      have h4_13 : r4 (uL (rU 13)) = B_s := (hp4 (rU 13) (by decide)).trans hBs
      have s5 := (wDivModU_below true 35 (rU 35) (rU 41) (rU 13) (by decide) w ip r4).mono
        (fun _ h => h) le_rfl h4K
      refine WRuns.seq_step s5 (S₂ := 1300 * (B + 5) ^ 2) (fun r5 ⟨h5_35, h5p⟩ h5K => ?_)
        (by
          rw [h4_41, h4_13]
          have hmul := Nat.mul_le_mul (by omega : tailR * B_sym + v + 1 ≤ B + 1)
            (by omega : tailR * B_sym + v + B_s + 1 ≤ 2 * B + 1)
          nlinarith only [hmul, h1s])
      have hp5 := presBelow_trans (presBelow_mono (by decide) h5p) hp4
      have h5_13 : r5 (uL (rU 13)) = B_s := (hp5 (rU 13) (by decide)).trans hBs
      have h5_15 : r5 (uL (rU 15)) = l := hp5 (rU 15) (by decide)
      have hdw0 : dw ≠ 0 := hne
      exact (wDivModU_below true (cut := 36) (rU 36) (rU 15) (rU 13) (by decide) w ip r5).mono
        (fun r6 ⟨h6_36, h6p⟩ =>
          ⟨by simp [hdw0, hne2, presBelow_eq h6p (rU 35) (by decide), h5_35, h4_41, h4_13],
           by simp [hdw0, hne2, h6_36, h5_15, h5_13],
           presBelow_trans (presBelow_mono (by decide) h6p) hp5⟩)
        (by
          rw [h5_15, h5_13]
          have hlB : l ≤ B := le_trans hl.le hBsB
          have hmul := Nat.mul_le_mul (by omega : l + 1 ≤ B + 1) (by omega : l + B_s + 1 ≤ 2 * B + 1)
          nlinarith only [hmul, h1s]) h5K

private def tapeApplyActionU (M : ClockedTapeATM) (outReg : Fin (7 + tapeAuxRegs)) :
    WProg (7 + tapeAuxRegs + 12) :=
  wIfZeroU (rU 28)
    (tapeApplyRLProg M ;;
     tapeDirMoveProg (rU 32) (rU 16) ;; wDivModU true (rU 37) (rU 42) (rU 13) ;;
     tapeDirMoveProg (rU 31) (rU 17) ;;
     wIfLtU (rU 42) (rU 0) (wCopyU (rU 38) (rU 42)) (wCopyU (rU 38) (rU 0)) ;;
     wDivModConstU true (rU 39) (rU 29) (rU 42) (M.q + 1) ;; wConstU (rU 40) 0 ;;
     tapePackCallProg M outReg (rU 40) (rU 35) (rU 36) (rU 37) (rU 38) (rU 39) (rU 40) (rU 40))
    (wConstU (rU 40) 0 ;; wConstU (rU 39) 2 ;;
     wIfLtU (rU 28) (rU 39) (wCopyU (rU 39) (rU 28)) (wConstU (rU 39) 2) ;;
     tapePackCallProg M outReg (rU 39) (rU 40) (rU 40) (rU 40) (rU 40) (rU 40) (rU 40) (rU 40))

private theorem tapeApplyActionU_wf (M : ClockedTapeATM) (outReg : Fin (7 + tapeAuxRegs)) :
    (tapeApplyActionU M outReg).WF = true := by
  simp [tapeApplyActionU, WProg.WF, wIfZeroU_wf, tapeApplyRLProg_wf, tapeDirMoveProg_wf, wDivModU_wf,
    wIfLtU_wf, wCopyU_wf, wDivModConstU_wf, wConstU_wf, tapePackCallProg_wf]

private theorem tapeApplyActionU_nhs (M : ClockedTapeATM) (outReg : Fin (7 + tapeAuxRegs)) :
    NoHighScratch 10 (tapeApplyActionU M outReg) := by
  unfold tapeApplyActionU
  refine wIfZeroU_nhs (by decide : 3 ≤ 10) _ ?_ ?_
  · refine NoHighScratch.seq (tapeApplyRLProg_nhs M)
      (NoHighScratch.seq (tapeDirMoveProg_nhs _ _)
        (NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono (by decide : 6 ≤ 10))
          (NoHighScratch.seq (tapeDirMoveProg_nhs _ _)
            (NoHighScratch.seq (wIfLtU_nhs (by decide : 4 ≤ 10) _ _
                ((wCopyU_nhs _ _).mono (by decide)) ((wCopyU_nhs _ _).mono (by decide)))
              (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
                (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
                  (tapePackCallProg_nhs M outReg _ _ _ _ _ _ _ _)))))))
  · refine NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
      (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
        (NoHighScratch.seq (wIfLtU_nhs (by decide : 4 ≤ 10) _ _
            ((wCopyU_nhs _ _).mono (by decide)) ((wConstU_nhs _ _).mono (by decide)))
          (tapePackCallProg_nhs M outReg _ _ _ _ _ _ _ _)))

private theorem tapeApplyActionU_runs (M : ClockedTapeATM) (n S_eff : ℕ) (outReg : Fin (7 + tapeAuxRegs))
    (hout : 33 ≤ outReg.val ∧ outReg.val < 35) (w : List Bool) (ip : ℕ)
    (rg : Fin (7 + tapeAuxRegs + 12) → ℕ) {K : ℕ} (hK : maxRegVal rg ≤ K)
    (h0 : rg (uL (rU 0)) = n) (h7 : rg (uL (rU 7)) = n + 1)
    (h13 : rg (uL (rU 13)) = 2 ^ (atmSymExp M * max 1 S_eff))
    (hr : rg (uL (rU 14)) < 2 ^ (atmSymExp M * max 1 S_eff))
    (hl : rg (uL (rU 15)) < 2 ^ (atmSymExp M * max 1 S_eff))
    (hwh : rg (uL (rU 16)) < 2 ^ (atmSymExp M * max 1 S_eff))
    (hih : rg (uL (rU 17)) < n + 1)
    (hh : rg (uL (rU 28)) ≤ 2) (hq : rg (uL (rU 29)) ≤ M.q)
    (hv : rg (uL (rU 30)) < 2 ^ atmSymExp M)
    (hdi : rg (uL (rU 31)) ≤ 2) (hdw : rg (uL (rU 32)) ≤ 2)
    (hBK : atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3) ≤ K) :
    let B_s := 2 ^ (atmSymExp M * max 1 S_eff); let B := atmSizeCoeff M * ((n + 1) * B_s ^ 3)
    let prm := (rg (uL (rU 28)), rg (uL (rU 29)), rg (uL (rU 30)), rg (uL (rU 31)), rg (uL (rU 32)))
    WRuns (tapeApplyActionU M outReg) w ip rg true ip
      (fun r' =>
        r' (uL outReg) = tapeApplyAction M n B_s (rg (uL (rU 14))) (rg (uL (rU 15)))
          (rg (uL (rU 16))) (rg (uL (rU 17))) (2 ^ atmSymExp M) prm ∧
        PresBelow outReg.val rg r')
      (4700 * (B + 5) ^ 2) K := by
  intro B_s B prm
  obtain ⟨hBs2, h1B, hnB, _, _, hBsB, hqB, hDB, hBbB, _⟩ := tapeStride_bounds M n S_eff
  change 2 ≤ B_s at hBs2; change 1 ≤ B at h1B; change n + 1 ≤ B at hnB
  change B_s ≤ B at hBsB; change M.q + 1 ≤ B at hqB; change atmBranchDepth M ≤ B at hDB
  change 2 ^ atmBranchDepth M ≤ B at hBbB
  change B ≤ K at hBK; change rg (uL (rU 14)) < B_s at hr; change rg (uL (rU 15)) < B_s at hl
  change rg (uL (rU 16)) < B_s at hwh; change rg (uL (rU 13)) = B_s at h13
  have h2B : 2 ≤ B := le_trans hBs2 hBsB
  have h1s : 1 ≤ (B + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  unfold tapeApplyActionU
  refine (wIfZeroU_runs (rU 28) _ _ w ip rg (S_br := 4600 * (B + 5) ^ 2) hK
    (fun h28_0 r1 hr1 h1K => ?_) (fun h28_n r1 hr1 h1K => ?_)).mono
    (fun _ h => h)
    (by
      have h14_7 : 7 * rg (uL (rU 28)) + 7 ≤ 21 := by omega
      nlinarith only [h14_7, h1s])
    le_rfl
  · have hp1 := presBelow_of_userPreserved 35 hr1
    have s1 : WRuns (tapeApplyRLProg M) w ip r1 true ip _ (2000 * (B + 5) ^ 2) K :=
      tapeApplyRLProg_runs M n S_eff w ip r1 h1K ((hp1 (rU 13) (by decide)).trans h13)
        ((hp1 (rU 14) (by decide)).symm ▸ hr) ((hp1 (rU 15) (by decide)).symm ▸ hl)
        ((hp1 (rU 16) (by decide)).symm ▸ hwh) ((hp1 (rU 30) (by decide)).symm ▸ hv)
        ((hp1 (rU 32) (by decide)).symm ▸ hdw) hBK
    refine WRuns.seq_step s1 (S₂ := 2550 * (B + 5) ^ 2) (fun r2 ⟨h2_35, h2_36, h2p⟩ h2K => ?_)
      (by nlinarith only [h1s])
    have hp2 := presBelow_trans h2p hp1
    have h2_32 : r2 (uL (rU 32)) = rg (uL (rU 32)) := hp2 (rU 32) (by decide)
    have h2_16 : r2 (uL (rU 16)) = rg (uL (rU 16)) := hp2 (rU 16) (by decide)
    have s2 := tapeDirMoveProg_runs (rU 32) (rU 16) (by decide) (by decide) w ip r2 h2K h2B
      (by rw [h2_32]; omega) (by rw [h2_16]; exact le_trans hwh hBsB) hBK
    refine WRuns.seq_step s2 (S₂ := 2450 * (B + 5) ^ 2) (fun r3 ⟨h3_42, h3p⟩ h3K => ?_) (by nlinarith only [h1s])
    have hp3 := presBelow_trans (presBelow_mono (by decide : 35 ≤ 41) h3p) hp2
    have h3_35 : r3 (uL (rU 35)) = r2 (uL (rU 35)) := h3p (rU 35) (by decide)
    have h3_36 : r3 (uL (rU 36)) = r2 (uL (rU 36)) := h3p (rU 36) (by decide)
    have h3_13 : r3 (uL (rU 13)) = B_s := (hp3 (rU 13) (by decide)).trans h13
    have h3_42' : r3 (uL (rU 42)) ≤ B := by
      rw [h3_42, h2_32, h2_16]
      have hwhB : rg (uL (rU 16)) ≤ B := le_trans hwh.le hBsB
      unfold applyDirMove
      split_ifs <;> omega
    have s3 := (wDivModU_below true 37 (rU 37) (rU 42) (rU 13) (by decide) w ip r3).mono
      (fun _ h => h) le_rfl h3K
    refine WRuns.seq_step s3 (S₂ := 2350 * (B + 5) ^ 2) (fun r4 ⟨h4_37, h4p⟩ h4K => ?_)
      (by
        rw [h3_13]
        have hmul := Nat.mul_le_mul (by omega : r3 (uL (rU 42)) + 1 ≤ B + 1)
          (by omega : r3 (uL (rU 42)) + B_s + 1 ≤ 2 * B + 1)
        nlinarith only [hmul, h1s])
    have hp4 := presBelow_trans (presBelow_mono (by decide : 35 ≤ 37) h4p) hp3
    have h4_35 : r4 (uL (rU 35)) = r2 (uL (rU 35)) := (h4p (rU 35) (by decide)).trans h3_35
    have h4_36 : r4 (uL (rU 36)) = r2 (uL (rU 36)) := (h4p (rU 36) (by decide)).trans h3_36
    have h4_31 : r4 (uL (rU 31)) = rg (uL (rU 31)) := hp4 (rU 31) (by decide)
    have h4_17 : r4 (uL (rU 17)) = rg (uL (rU 17)) := hp4 (rU 17) (by decide)
    have s4 := tapeDirMoveProg_runs (rU 31) (rU 17) (by decide) (by decide) w ip r4 h4K h2B
      (by rw [h4_31]; omega) (by rw [h4_17]; exact le_trans hih hnB) hBK
    refine WRuns.seq_step s4 (S₂ := 2250 * (B + 5) ^ 2) (fun r5 ⟨h5_42, h5p⟩ h5K => ?_) (by nlinarith only [h1s])
    have hp5 := presBelow_trans (presBelow_mono (by decide : 35 ≤ 41) h5p) hp4
    have h5_35 : r5 (uL (rU 35)) = r2 (uL (rU 35)) := (h5p (rU 35) (by decide)).trans h4_35
    have h5_36 : r5 (uL (rU 36)) = r2 (uL (rU 36)) := (h5p (rU 36) (by decide)).trans h4_36
    have h5_37 : r5 (uL (rU 37)) = r4 (uL (rU 37)) := h5p (rU 37) (by decide)
    have h5_0 : r5 (uL (rU 0)) = n := (hp5 (rU 0) (by decide)).trans h0
    have h5_42' : r5 (uL (rU 42)) ≤ B := by
      rw [h5_42, h4_31, h4_17]
      have hadm : applyDirMove (rg (uL (rU 31))) (rg (uL (rU 17))) ≤ n + 1 := by
        unfold applyDirMove
        split_ifs <;> omega
      exact le_trans hadm hnB
    have s5 : WRuns (wIfLtU (rU 42) (rU 0) (wCopyU (rU 38) (rU 42)) (wCopyU (rU 38) (rU 0))) w ip r5 true ip
        (fun r6 => r6 (uL (rU 38)) = min n (applyDirMove (rg (uL (rU 31))) (rg (uL (rU 17)))) ∧
          r6 (uL (rU 35)) = r2 (uL (rU 35)) ∧ r6 (uL (rU 36)) = r2 (uL (rU 36)) ∧
          r6 (uL (rU 37)) = r4 (uL (rU 37)) ∧ PresBelow 35 rg r6) (35 * (B + 5)) K := by
      refine (wIfLtU_runs (rU 42) (rU 0) _ _ w ip r5 h5K
        (fun hlt r6 hr6 h6K => (wCopyU_runs (rU 38) (rU 42) w ip r6).mono
          (fun r7 h7 => ⟨by
              rw [userUpd_self h7, hr6 _, h5_42, h4_31, h4_17]
              rw [h5_42, h4_31, h4_17, h5_0] at hlt
              omega,
            (userUpd_ne h7 (rU_ne (by decide))).trans ((hr6 _).trans h5_35),
            (userUpd_ne h7 (rU_ne (by decide))).trans ((hr6 _).trans h5_36),
            (userUpd_ne h7 (rU_ne (by decide))).trans ((hr6 _).trans h5_37),
            presBelow_trans (presBelow_of_userUpd h7 (by decide))
              (presBelow_trans (presBelow_of_userPreserved 35 hr6) hp5)⟩)
          (by rw [hr6 _]) h6K)
        (fun hge r6 hr6 h6K => (wCopyU_runs (rU 38) (rU 0) w ip r6).mono
          (fun r7 h7 => ⟨by
              rw [userUpd_self h7, hr6 _, h5_0]
              rw [h5_0, h5_42, h4_31, h4_17] at hge
              omega,
            (userUpd_ne h7 (rU_ne (by decide))).trans ((hr6 _).trans h5_35),
            (userUpd_ne h7 (rU_ne (by decide))).trans ((hr6 _).trans h5_36),
            (userUpd_ne h7 (rU_ne (by decide))).trans ((hr6 _).trans h5_37),
            presBelow_trans (presBelow_of_userUpd h7 (by decide))
              (presBelow_trans (presBelow_of_userPreserved 35 hr6) hp5)⟩)
          (by rw [hr6 _, h5_0]; omega) h6K)).mono
        (fun _ h => h) (by rw [h5_0]; omega) le_rfl
    refine WRuns.seq_step s5 (S₂ := 2200 * (B + 5) ^ 2) (fun r6 ⟨h6_38, h6_35, h6_36, h6_37, hp6⟩ h6K => ?_)
      (by nlinarith only [h1s])
    have h6_29 : r6 (uL (rU 29)) = rg (uL (rU 29)) := hp6 (rU 29) (by decide)
    have s6 := wDivModConstU_runs true 39 (rU 39) (rU 29) (rU 42) (by decide) (by decide)
      (rU_ne (by decide)) (M.q + 1) w ip r6 h6K (le_trans hqB hBK)
    refine WRuns.seq_step s6 (S₂ := 2010 * (B + 5) ^ 2) (fun r7 ⟨h7_39, h7p⟩ h7K => ?_)
      (by
        rw [h6_29]
        have hrgq : rg (uL (rU 29)) ≤ B := by omega
        have hsum : rg (uL (rU 29)) + (M.q + 1) + 2 ≤ 2 * (B + 5) := by omega
        have hsq := Nat.pow_le_pow_left hsum 2
        have h2e : (2 * (B + 5)) ^ 2 = 4 * (B + 5) ^ 2 := by ring
        nlinarith only [hsq, h2e, h1s])
    have hp7 := presBelow_trans (presBelow_mono (by decide : 35 ≤ 39) h7p) hp6
    have h7_35 : r7 (uL (rU 35)) = r2 (uL (rU 35)) := (h7p (rU 35) (by decide)).trans h6_35
    have h7_36 : r7 (uL (rU 36)) = r2 (uL (rU 36)) := (h7p (rU 36) (by decide)).trans h6_36
    have h7_37 : r7 (uL (rU 37)) = r4 (uL (rU 37)) := (h7p (rU 37) (by decide)).trans h6_37
    have h7_38 : r7 (uL (rU 38)) = min n (applyDirMove (rg (uL (rU 31))) (rg (uL (rU 17)))) :=
      (h7p (rU 38) (by decide)).trans h6_38
    have s7 := (wConstU_below 40 (rU 40) (by decide) 0 w ip r7).mono (fun _ h => h) le_rfl (max_le h7K (Nat.zero_le _))
    refine WRuns.seq_step s7 (S₂ := 2000 * (B + 5) ^ 2) (fun r8 ⟨h8_40, h8p⟩ h8K => ?_) (by nlinarith only [h1s])
    have hp8 := presBelow_trans (presBelow_mono (by decide : 35 ≤ 40) h8p) hp7
    have h8_35 : r8 (uL (rU 35)) = r2 (uL (rU 35)) := (h8p (rU 35) (by decide)).trans h7_35
    have h8_36 : r8 (uL (rU 36)) = r2 (uL (rU 36)) := (h8p (rU 36) (by decide)).trans h7_36
    have h8_37 : r8 (uL (rU 37)) = r4 (uL (rU 37)) := (h8p (rU 37) (by decide)).trans h7_37
    have h8_38 : r8 (uL (rU 38)) = min n (applyDirMove (rg (uL (rU 31))) (rg (uL (rU 17)))) :=
      (h8p (rU 38) (by decide)).trans h7_38
    have h8_39 : r8 (uL (rU 39)) = rg (uL (rU 29)) % (M.q + 1) := by
      simp only [↓reduceIte] at h7_39
      rw [h8p (rU 39) (by decide), h7_39, h6_29]
    have h8_13 : r8 (uL (rU 13)) = B_s := (hp8 (rU 13) (by decide)).trans h13
    have h8_7 : r8 (uL (rU 7)) = n + 1 := (hp8 (rU 7) (by decide)).trans h7
    have s8 : WRuns (tapePackCallProg M outReg (rU 40) (rU 35) (rU 36) (rU 37) (rU 38) (rU 39) (rU 40) (rU 40))
        w ip r8 true ip _ (2000 * (B + 5) ^ 2) K :=
      tapePackCallProg_runs M n S_eff outReg (rU 40) (rU 35) (rU 36) (rU 37) (rU 38) (rU 39) (rU 40) (rU 40)
        hout ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        w ip r8 h8K h8_13 h8_7 hBK
        (by rw [h8_35, h2_35]; exact Nat.mod_lt _ (by omega))
        (by rw [h8_36, h2_36]; exact Nat.mod_lt _ (by omega))
        (by rw [h8_37, h4_37, h3_13]; exact Nat.mod_lt _ (by omega))
        (by rw [h8_38]; omega) (by rw [h8_39]; exact Nat.mod_lt _ (Nat.succ_pos _))
        (by rw [h8_40]; exact atmBranchDepth_pos M) (by rw [h8_40]; exact Nat.two_pow_pos _) (by rw [h8_40]; decide)
    exact s8.mono (fun r9 ⟨h9o, h9p⟩ =>
      ⟨by rw [h9o, h8_35, h8_36, h8_37, h8_38, h8_39, h8_40, h2_35, h2_36, h4_37, h3_42, h3_13,
          hp1 (rU 14) (by decide), hp1 (rU 15) (by decide), hp1 (rU 16) (by decide),
          hp1 (rU 30) (by decide), hp1 (rU 32) (by decide), h2_32, h2_16]
          dsimp only [B_s, prm]; simp [tapeApplyAction, h28_0],
       presBelow_trans h9p (presBelow_mono (by omega : outReg.val ≤ 35) hp8)⟩)
      (by nlinarith only [h1s]) le_rfl
  · have hp1 := presBelow_of_userPreserved 35 hr1
    have s1 := (wConstU_runs (rU 40) 0 w ip r1).mono (fun _ h => h) le_rfl (max_le h1K (Nat.zero_le _))
    refine WRuns.seq_step s1 (S₂ := 3400 * (B + 5) ^ 2) (fun r2 h2 h2K => ?_) (by nlinarith only [h1s])
    have hp2 := presBelow_trans (presBelow_of_userUpd h2 (by decide)) hp1
    have h2_40 : r2 (uL (rU 40)) = 0 := userUpd_self h2
    have s2 := (wConstU_runs (rU 39) 2 w ip r2).mono (fun _ h => h) le_rfl (max_le h2K (le_trans h2B hBK))
    refine WRuns.seq_step s2 (S₂ := 3300 * (B + 5) ^ 2) (fun r3 h3 h3K => ?_) (by nlinarith only [h1s])
    have hp3 := presBelow_trans (presBelow_of_userUpd h3 (by decide)) hp2
    have h3_40 : r3 (uL (rU 40)) = 0 := (userUpd_ne h3 (rU_ne (by decide))).trans h2_40
    have h3_39 : r3 (uL (rU 39)) = 2 := userUpd_self h3
    have h3_28 : r3 (uL (rU 28)) = rg (uL (rU 28)) := hp3 (rU 28) (by decide)
    have s3 : WRuns (wIfLtU (rU 28) (rU 39) (wCopyU (rU 39) (rU 28)) (wConstU (rU 39) 2)) w ip r3 true ip
        (fun r4 => r4 (uL (rU 39)) = min (rg (uL (rU 28))) 2 ∧ r4 (uL (rU 40)) = 0 ∧ PresBelow 35 rg r4)
        (100 * (B + 5)) K :=
      (wIfLtU_runs (rU 28) (rU 39) _ _ w ip r3 h3K
        (fun hlt r4 hr4 h4K => (wCopyU_runs (rU 39) (rU 28) w ip r4).mono
          (fun r5 h5 => ⟨by
              rw [userUpd_self h5, hr4 _, h3_28]
              rw [h3_28, h3_39] at hlt
              omega,
            (userUpd_ne h5 (rU_ne (by decide))).trans ((hr4 _).trans h3_40),
            presBelow_trans (presBelow_of_userUpd h5 (by decide))
              (presBelow_trans (presBelow_of_userPreserved 35 hr4) hp3)⟩)
          (by rw [hr4 _, h3_28]) h4K)
        (fun hge r4 hr4 h4K => (wConstU_runs (rU 39) 2 w ip r4).mono
          (fun r5 h5 => ⟨by
              rw [userUpd_self h5]
              rw [h3_28, h3_39] at hge
              omega,
            (userUpd_ne h5 (rU_ne (by decide))).trans ((hr4 _).trans h3_40),
            presBelow_trans (presBelow_of_userUpd h5 (by decide))
              (presBelow_trans (presBelow_of_userPreserved 35 hr4) hp3)⟩)
          (by omega) (max_le h4K (le_trans h2B hBK)))).mono (fun _ h => h) (by rw [h3_28, h3_39]; omega) le_rfl
    refine WRuns.seq_step s3 (S₂ := 2100 * (B + 5) ^ 2) (fun r4 ⟨h4_39, h4_40, hp4⟩ h4K => ?_)
      (by nlinarith only [h1s])
    have s4 : WRuns (tapePackCallProg M outReg (rU 39) (rU 40) (rU 40) (rU 40) (rU 40) (rU 40) (rU 40) (rU 40))
        w ip r4 true ip _ (2000 * (B + 5) ^ 2) K :=
      tapePackCallProg_runs M n S_eff outReg (rU 39) (rU 40) (rU 40) (rU 40) (rU 40) (rU 40) (rU 40) (rU 40)
        hout ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        ⟨Fin.ne_of_val_ne (by simp only [rU_val]; omega), Fin.ne_of_val_ne (by simp only [rU_val]; omega)⟩
        w ip r4 h4K ((hp4 (rU 13) (by decide)).trans h13) ((hp4 (rU 7) (by decide)).trans h7) hBK
        (by rw [h4_40]; omega) (by rw [h4_40]; omega) (by rw [h4_40]; omega)
        (by rw [h4_40]; exact Nat.succ_pos _) (by rw [h4_40]; exact Nat.succ_pos _)
        (by rw [h4_40]; exact atmBranchDepth_pos M) (by rw [h4_40]; exact Nat.two_pow_pos _) (by rw [h4_39]; omega)
    exact s4.mono (fun r5 ⟨h5o, h5p⟩ =>
      ⟨by rw [h5o, h4_40, h4_39]; dsimp only [B_s, prm]; simp [tapeApplyAction, h28_n],
       presBelow_trans h5p (presBelow_mono (by omega : outReg.val ≤ 35) hp4)⟩)
      (by nlinarith only [h1s]) le_rfl

/-! ### 2D. `tapeStepProg`, `tapeATMGridSpec_valid`, and Flagship `ATISP`/`NC` to `IP` Theorems -/

private theorem wAddConstU_runs_keep {U : ℕ} (dst a tmp : Fin U)
    (hat : a ≠ tmp) (c : ℕ) (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    {K : ℕ} (hK : maxRegVal regs ≤ K) (hcK : c ≤ K) (hsK : regs (uL a) + c ≤ K) :
    WRuns (wAddConstU dst a tmp c) w ip regs true ip
      (fun r' => r' (uL dst) = regs (uL a) + c ∧
        ∀ u : Fin U, u ≠ dst → u ≠ tmp → r' (uL u) = regs (uL u))
      (15 * (regs (uL a) + c + 2)) K := by
  have s1 := (wConstU_runs tmp c w ip regs).mono (fun _ h => h) le_rfl (max_le hK hcK)
  have hBnd : (c + 1) + (14 * (regs (uL a) + c) + 14) ≤ 15 * (regs (uL a) + c + 2) := by omega
  refine WRuns.seq_step s1 (S₂ := 14 * (regs (uL a) + c) + 14) (fun r1 h1 h1K => ?_) hBnd
  have h1t : r1 (uL tmp) = c := userUpd_self h1
  have h1a : r1 (uL a) = regs (uL a) := userUpd_ne h1 hat
  exact (wAddU_runs dst a tmp w ip r1).mono
    (fun r2 h2 => ⟨by rw [userUpd_self h2, h1a, h1t],
      fun u hud hut => (userUpd_ne h2 hud).trans (userUpd_ne h1 hut)⟩)
    (by rw [h1a, h1t]) (max_le h1K (by rw [h1a, h1t]; exact hsK))

private def tapeStepUnpackItems (M : ClockedTapeATM) :
    List (Fin (7 + tapeAuxRegs) × RadixSpec (7 + tapeAuxRegs)) :=
  [(rU 14, .reg (rU 13)), (rU 15, .reg (rU 13)), (rU 16, .reg (rU 13)),
   (rU 17, .reg (rU 7)), (rU 18, .const (M.q + 1)), (rU 19, .const (atmBranchDepth M)),
   (rU 20, .const (2 ^ atmBranchDepth M)), (rU 21, .const 3)]

private def tapeSwapProg (M : ClockedTapeATM) : WProg (7 + tapeAuxRegs + 12) :=
  wSwitchU (rU 25) (2 ^ atmSymExp M)
    (fun g => wConstU (rU 26) (swapNat M.tm.blank.val g)) (wConstU (rU 26) 0)

private theorem tapeSwapProg_wf (M : ClockedTapeATM) : (tapeSwapProg M).WF = true :=
  wSwitchU_wf _ _ (fun _ _ => wConstU_wf _ _) (wConstU_wf _ _)

private theorem tapeSwapProg_nhs (M : ClockedTapeATM) : NoHighScratch 10 (tapeSwapProg M) :=
  wSwitchU_nhs (by decide) _ _ (fun _ _ => (wConstU_nhs _ _).mono (by decide))
    ((wConstU_nhs _ _).mono (by decide))

private theorem tapeSwapProg_runs (M : ClockedTapeATM) (w : List Bool) (ip : ℕ)
    (rg : Fin (7 + tapeAuxRegs + 12) → ℕ)
    (hg : rg (uL (rU 25)) < 2 ^ atmSymExp M) {B K : ℕ}
    (hK : maxRegVal rg ≤ K) (hBK : 2 ^ atmSymExp M ≤ B) (hPK : B ≤ K) :
    WRuns (tapeSwapProg M) w ip rg true ip
      (fun r' => r' (uL (rU 26)) = swapNat M.tm.blank.val (rg (uL (rU 25))) ∧
        ∀ u : Fin (7 + tapeAuxRegs), u ≠ rU 26 → r' (uL u) = rg (uL u))
      (15 * (B + 5)) K := by
  refine (wSwitchU_runs (rU 25) (2 ^ atmSymExp M) _ _ w ip rg (S_br := B + 5) hK
    (fun r1 hr1 h1K => ?_)).mono (fun _ h => h) (by omega) le_rfl
  have h25 : r1 (uL (rU 25)) = rg (uL (rU 25)) := hr1 (rU 25)
  have hlt : r1 (uL (rU 25)) < 2 ^ atmSymExp M := h25.symm ▸ hg
  simp only [hg, ↓reduceIte]
  have hsw : swapNat M.tm.blank.val (r1 (uL (rU 25))) < 2 ^ atmSymExp M :=
    swapNat_lt (lt_of_lt_of_le M.tm.blank.isLt (atmGamma_le_symBase M)) hlt
  have hsw0 : swapNat M.tm.blank.val (rg (uL (rU 25))) < B :=
    lt_of_lt_of_le (h25 ▸ hsw) hBK
  exact (wConstU_runs (rU 26) _ w ip r1).mono
    (fun r2 h2 => ⟨userUpd_self h2,
      fun u hu => (userUpd_ne h2 hu).trans (hr1 u)⟩)
    (le_trans (Nat.succ_le_of_lt hsw0) (by omega)) (max_le h1K (le_trans hsw0.le hPK))

private def tapeHaltRetProg : WProg (7 + tapeAuxRegs + 12) :=
  wConstU (rU 3) 1 ;; wCopyU (rU 4) (rU 2) ;; wCopyU (rU 5) (rU 2)

private def tapeStepOutProg (isUniv : Bool) : WProg (7 + tapeAuxRegs + 12) :=
  wConstU (rU 3) (if isUniv then 0 else 1) ;; wCopyU (rU 4) (rU 33) ;; wCopyU (rU 5) (rU 34)

private def tapeBranchNonLeafProg (M : ClockedTapeATM) (isUniv : Bool) :
    WProg (7 + tapeAuxRegs + 12) :=
  wAddConstU (rU 24) (rU 19) (rU 25) 1 ;;
  wMulConstU (rU 25) (rU 20) (rU 26) 2 ;;
  wDivModConstU true (rU 26) (rU 25) (rU 27) (2 ^ atmBranchDepth M) ;;
  tapePackCallProg M (rU 33) (rU 21) (rU 14) (rU 15) (rU 16) (rU 17) (rU 18) (rU 24) (rU 26) ;;
  wAddConstU (rU 25) (rU 25) (rU 27) 1 ;;
  wDivModConstU true (rU 26) (rU 25) (rU 27) (2 ^ atmBranchDepth M) ;;
  tapePackCallProg M (rU 34) (rU 21) (rU 14) (rU 15) (rU 16) (rU 17) (rU 18) (rU 24) (rU 26) ;;
  tapeStepOutProg isUniv

private def tapeBranchLeafProg (M : ClockedTapeATM) (isUniv : Bool) :
    WProg (7 + tapeAuxRegs + 12) :=
  wReadInputBitU (rU 24) (rU 17) (rU 0) (rU 1) ;;
  wDivModConstU true (rU 25) (rU 14) (rU 26) (2 ^ atmSymExp M) ;;
  tapeSwapProg M ;;
  wMulConstU (rU 25) (rU 20) (rU 27) 2 ;;
  wDivModConstU true (rU 27) (rU 25) (rU 41) (2 ^ atmBranchDepth M) ;;
  tapeTableU M ;;
  tapeApplyActionU M (rU 33) ;;
  wAddConstU (rU 25) (rU 25) (rU 27) 1 ;;
  wDivModConstU true (rU 27) (rU 25) (rU 41) (2 ^ atmBranchDepth M) ;;
  tapeTableU M ;;
  tapeApplyActionU M (rU 34) ;;
  tapeStepOutProg isUniv

private def tapeActiveQProg (M : ClockedTapeATM) (isUniv : Bool) :
    WProg (7 + tapeAuxRegs + 12) :=
  wAddConstU (rU 24) (rU 19) (rU 25) 1 ;;
  wConstU (rU 25) (atmBranchDepth M) ;;
  wIfLtU (rU 24) (rU 25) (tapeBranchNonLeafProg M isUniv) (tapeBranchLeafProg M isUniv)

private def tapeStepProg (M : ClockedTapeATM) : WProg (7 + tapeAuxRegs + 12) :=
  tapeRecoverBsProg M ;;
  wCopyU (rU 22) (rU 2) ;;
  wUnpackList (rU 22) (rU 23) (tapeStepUnpackItems M) ;;
  wConstU (rU 24) 1 ;;
  wIfEqU (rU 21) (rU 24) tapeHaltRetProg
    (wConstU (rU 24) 2 ;;
     wIfEqU (rU 21) (rU 24) tapeHaltRetProg
       (wSwitchU (rU 18) (M.q + 1)
         (fun q =>
           if hq : q < M.q + 1 then
             match M.tm.mode ⟨q, hq⟩ with
             | .acc | .rej => tapeHaltRetProg
             | .exist => tapeActiveQProg M false
             | .univ => tapeActiveQProg M true
           else tapeHaltRetProg)
         tapeHaltRetProg))

private theorem tapeHaltRetProg_wf : tapeHaltRetProg.WF = true := by
  simp [tapeHaltRetProg, WProg.WF, wConstU_wf, wCopyU_wf]

private theorem tapeStepOutProg_wf (b : Bool) : (tapeStepOutProg b).WF = true := by
  simp [tapeStepOutProg, WProg.WF, wConstU_wf, wCopyU_wf]

private theorem tapeStepProg_wf (M : ClockedTapeATM) : (tapeStepProg M).WF = true := by
  have hnl : ∀ b, (tapeBranchNonLeafProg M b).WF = true := fun b => by
    simp [tapeBranchNonLeafProg, WProg.WF, wAddConstU_wf, wMulConstU_wf, wDivModConstU_wf,
      tapePackCallProg_wf, tapeStepOutProg_wf]
  have hlf : ∀ b, (tapeBranchLeafProg M b).WF = true := fun b => by
    simp [tapeBranchLeafProg, WProg.WF, wReadInputBitU_wf, wDivModConstU_wf, tapeSwapProg_wf,
      wMulConstU_wf, tapeTableU_wf, tapeApplyActionU_wf, wAddConstU_wf, tapeStepOutProg_wf]
  have haq : ∀ b, (tapeActiveQProg M b).WF = true := fun b => by
    simp [tapeActiveQProg, WProg.WF, wAddConstU_wf, wConstU_wf, wIfLtU_wf, hnl, hlf]
  refine Bool.and_eq_true_iff.mpr ⟨tapeRecoverBsProg_wf M, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨wCopyU_wf _ _, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨wUnpackList_wf _ _ _, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨wConstU_wf _ _, ?_⟩
  refine wIfEqU_wf _ _ tapeHaltRetProg_wf
    (Bool.and_eq_true_iff.mpr ⟨wConstU_wf _ _, wIfEqU_wf _ _ tapeHaltRetProg_wf ?_⟩)
  refine wSwitchU_wf _ _ (fun q _ => ?_) tapeHaltRetProg_wf
  split_ifs
  · cases M.tm.mode _ <;> simp [tapeHaltRetProg_wf, haq]

private theorem tapeHaltRetProg_nhs : NoHighScratch 10 tapeHaltRetProg :=
  NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
    (NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide)) ((wCopyU_nhs _ _).mono (by decide)))

private theorem tapeStepOutProg_nhs (b : Bool) : NoHighScratch 10 (tapeStepOutProg b) :=
  NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
    (NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide)) ((wCopyU_nhs _ _).mono (by decide)))

private theorem tapeStepProg_nhs (M : ClockedTapeATM) : NoHighScratch 10 (tapeStepProg M) := by
  have hnl : ∀ b, NoHighScratch 10 (tapeBranchNonLeafProg M b) := fun b =>
    NoHighScratch.seq (wAddConstU_nhs (by decide : 2 ≤ 10) _ _ _ _)
      (NoHighScratch.seq (wMulConstU_nhs (by decide : 4 ≤ 10) _ _ _ _)
        (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
          (NoHighScratch.seq (tapePackCallProg_nhs M _ _ _ _ _ _ _ _ _)
            (NoHighScratch.seq (wAddConstU_nhs (by decide : 2 ≤ 10) _ _ _ _)
              (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
                (NoHighScratch.seq (tapePackCallProg_nhs M _ _ _ _ _ _ _ _ _)
                  (tapeStepOutProg_nhs b)))))))
  have hlf : ∀ b, NoHighScratch 10 (tapeBranchLeafProg M b) := fun b =>
    NoHighScratch.seq ((wReadInputBitU_nhs _ _ _ _).mono (by decide))
      (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
        (NoHighScratch.seq (tapeSwapProg_nhs M)
          (NoHighScratch.seq (wMulConstU_nhs (by decide : 4 ≤ 10) _ _ _ _)
            (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
              (NoHighScratch.seq (tapeTableU_nhs M)
                (NoHighScratch.seq (tapeApplyActionU_nhs M _)
                  (NoHighScratch.seq (wAddConstU_nhs (by decide : 2 ≤ 10) _ _ _ _)
                    (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
                      (NoHighScratch.seq (tapeTableU_nhs M)
                        (NoHighScratch.seq (tapeApplyActionU_nhs M _)
                          (tapeStepOutProg_nhs b)))))))))))
  have haq : ∀ b, NoHighScratch 10 (tapeActiveQProg M b) := fun b =>
    NoHighScratch.seq (wAddConstU_nhs (by decide : 2 ≤ 10) _ _ _ _)
      (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
        (wIfLtU_nhs (by decide : 4 ≤ 10) _ _ (hnl b) (hlf b)))
  unfold tapeStepProg
  refine NoHighScratch.seq (tapeRecoverBsProg_nhs M)
    (NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide))
      (NoHighScratch.seq (wUnpackList_nhs (by decide : 6 ≤ 10) _ _ _)
        (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
          (wIfEqU_nhs (by decide : 4 ≤ 10) _ _ tapeHaltRetProg_nhs
            (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
              (wIfEqU_nhs (by decide : 4 ≤ 10) _ _ tapeHaltRetProg_nhs
                (wSwitchU_nhs (by decide : 8 ≤ 10) _ _ (fun q _ => ?_) tapeHaltRetProg_nhs)))))))
  split_ifs
  · cases M.tm.mode _ <;> simp [tapeHaltRetProg_nhs, haq]

private theorem tapeHaltRetProg_runs (n u : ℕ) (w : List Bool) (ip : ℕ)
    (rg rg0 : Fin (7 + tapeAuxRegs + 12) → ℕ)
    (hp7 : PresBelow 7 rg0 rg) (h2 : rg (uL (rU 2)) = u)
    {B K : ℕ} (hu : u ≤ B) (hK : maxRegVal rg ≤ K) (h1B : 1 ≤ B)
    (h0 : rg0 (uL (rU 0)) = n) (h6 : rg0 (uL (rU 6)) = B) :
    WRuns tapeHaltRetProg w ip rg true ip
      (fun r' =>
        r' (uL (rU 3)) = 1 ∧ r' (uL (rU 4)) = u ∧ r' (uL (rU 5)) = u ∧
        r' (uL (rU 0)) = n ∧ r' (uL (rU 1)) = rg0 (uL (rU 1)) ∧
        r' (uL (rU 2)) = u ∧ r' (uL (rU 6)) = B)
      (40 * (B + 5)) K := by
  have hBK : B ≤ K := by
    have := regs_le_maxRegVal rg (uL (rU 6))
    rw [hp7 (rU 6) (by decide), h6] at this
    exact le_trans this hK
  have s1 := (wConstU_runs (rU 3) 1 w ip rg).mono (fun _ h => h) le_rfl (max_le hK (by omega))
  refine WRuns.seq_step s1 (S₂ := 35 * (B + 5)) (fun r1 h1 h1K => ?_) (by omega)
  have h1_3 : r1 (uL (rU 3)) = 1 := userUpd_self h1
  have h1_2 : r1 (uL (rU 2)) = u := (userUpd_ne h1 (rU_ne (by decide))).trans h2
  have s2 := (wCopyU_runs (rU 4) (rU 2) w ip r1).mono (fun _ h => h) le_rfl h1K
  refine WRuns.seq_step s2 (S₂ := 18 * (B + 5)) (fun r2 h2' h2K => ?_) (by rw [h1_2]; omega)
  have h2_3 : r2 (uL (rU 3)) = 1 := (userUpd_ne h2' (rU_ne (by decide))).trans h1_3
  have h2_2 : r2 (uL (rU 2)) = u := (userUpd_ne h2' (rU_ne (by decide))).trans h1_2
  have h2_4 : r2 (uL (rU 4)) = u := by rw [userUpd_self h2', h1_2]
  exact (wCopyU_runs (rU 5) (rU 2) w ip r2).mono (fun r3 h3 => by
    have hpr : ∀ v : Fin (7 + tapeAuxRegs), v.val < 7 → v ≠ rU 3 → v ≠ rU 4 → v ≠ rU 5 →
        r3 (uL v) = rg0 (uL v) := fun v hv h3n h4n h5n =>
      (userUpd_ne h3 h5n).trans ((userUpd_ne h2' h4n).trans ((userUpd_ne h1 h3n).trans (hp7 v hv)))
    exact ⟨(userUpd_ne h3 (rU_ne (by decide))).trans h2_3,
      (userUpd_ne h3 (rU_ne (by decide))).trans h2_4,
      by rw [userUpd_self h3, h2_2],
      (hpr (rU 0) (by decide) (rU_ne (by decide)) (rU_ne (by decide)) (rU_ne (by decide))).trans h0,
      hpr (rU 1) (by decide) (rU_ne (by decide)) (rU_ne (by decide)) (rU_ne (by decide)),
      (hpr (rU 2) (by decide) (rU_ne (by decide)) (rU_ne (by decide)) (rU_ne (by decide))).trans
        (by rw [← hp7 (rU 2) (by decide), h2]),
      (hpr (rU 6) (by decide) (rU_ne (by decide)) (rU_ne (by decide)) (rU_ne (by decide))).trans h6⟩)
    (by rw [h2_2]; omega) h2K

private theorem tapeStepOutProg_runs (isUniv : Bool) (n u vL vR : ℕ) (w : List Bool) (ip : ℕ)
    (rg rg0 : Fin (7 + tapeAuxRegs + 12) → ℕ)
    (hp7 : PresBelow 7 rg0 rg) (h33 : rg (uL (rU 33)) = vL) (h34 : rg (uL (rU 34)) = vR)
    {B K : ℕ} (hvL : vL ≤ B) (hvR : vR ≤ B) (hK : maxRegVal rg ≤ K) (h1B : 1 ≤ B)
    (h0 : rg0 (uL (rU 0)) = n) (h2 : rg0 (uL (rU 2)) = u) (h6 : rg0 (uL (rU 6)) = B) :
    WRuns (tapeStepOutProg isUniv) w ip rg true ip
      (fun r' =>
        r' (uL (rU 3)) = (if isUniv then 0 else 1) ∧ r' (uL (rU 4)) = vL ∧ r' (uL (rU 5)) = vR ∧
        r' (uL (rU 0)) = n ∧ r' (uL (rU 1)) = rg0 (uL (rU 1)) ∧
        r' (uL (rU 2)) = u ∧ r' (uL (rU 6)) = B)
      (40 * (B + 5)) K := by
  have hBK : B ≤ K := by
    have := regs_le_maxRegVal rg (uL (rU 6))
    rw [hp7 (rU 6) (by decide), h6] at this
    exact le_trans this hK
  have hif1 : (if isUniv then 0 else 1) ≤ K := by split_ifs <;> omega
  have s1 := (wConstU_runs (rU 3) _ w ip rg).mono (fun _ h => h) le_rfl (max_le hK hif1)
  refine WRuns.seq_step s1 (S₂ := 35 * (B + 5)) (fun r1 h1 h1K => ?_)
    (by split_ifs <;> omega)
  have h1_3 : r1 (uL (rU 3)) = (if isUniv then 0 else 1) := userUpd_self h1
  have h1_33 : r1 (uL (rU 33)) = vL := (userUpd_ne h1 (rU_ne (by decide))).trans h33
  have h1_34 : r1 (uL (rU 34)) = vR := (userUpd_ne h1 (rU_ne (by decide))).trans h34
  have s2 := (wCopyU_runs (rU 4) (rU 33) w ip r1).mono (fun _ h => h) le_rfl h1K
  refine WRuns.seq_step s2 (S₂ := 18 * (B + 5)) (fun r2 h2' h2K => ?_) (by rw [h1_33]; omega)
  have h2_3 : r2 (uL (rU 3)) = (if isUniv then 0 else 1) :=
    (userUpd_ne h2' (rU_ne (by decide))).trans h1_3
  have h2_34 : r2 (uL (rU 34)) = vR := (userUpd_ne h2' (rU_ne (by decide))).trans h1_34
  have h2_4 : r2 (uL (rU 4)) = vL := by rw [userUpd_self h2', h1_33]
  exact (wCopyU_runs (rU 5) (rU 34) w ip r2).mono (fun r3 h3 => by
    have hpr : ∀ v : Fin (7 + tapeAuxRegs), v.val < 7 → v ≠ rU 3 → v ≠ rU 4 → v ≠ rU 5 →
        r3 (uL v) = rg0 (uL v) := fun v hv h3n h4n h5n =>
      (userUpd_ne h3 h5n).trans ((userUpd_ne h2' h4n).trans ((userUpd_ne h1 h3n).trans (hp7 v hv)))
    exact ⟨(userUpd_ne h3 (rU_ne (by decide))).trans h2_3,
      (userUpd_ne h3 (rU_ne (by decide))).trans h2_4,
      by rw [userUpd_self h3, h2_34],
      (hpr (rU 0) (by decide) (rU_ne (by decide)) (rU_ne (by decide)) (rU_ne (by decide))).trans h0,
      hpr (rU 1) (by decide) (rU_ne (by decide)) (rU_ne (by decide)) (rU_ne (by decide)),
      (hpr (rU 2) (by decide) (rU_ne (by decide)) (rU_ne (by decide)) (rU_ne (by decide))).trans h2,
      (hpr (rU 6) (by decide) (rU_ne (by decide)) (rU_ne (by decide)) (rU_ne (by decide))).trans h6⟩)
    (by rw [h2_34]; omega) h2K

private theorem tapeBranchNonLeafProg_runs (M : ClockedTapeATM) (isUniv : Bool)
    (n S_eff u : ℕ) (st : TapeGState) (w : List Bool) (ip : ℕ)
    (rg rg0 : Fin (7 + tapeAuxRegs + 12) → ℕ)
    (hp7 : PresBelow 7 rg0 rg)
    (h0_rg0 : rg0 (uL (rU 0)) = n) (h2_rg0 : rg0 (uL (rU 2)) = u)
    (h6_rg0 : rg0 (uL (rU 6)) = atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3))
    (h7 : rg (uL (rU 7)) = n + 1) (h13 : rg (uL (rU 13)) = 2 ^ (atmSymExp M * max 1 S_eff))
    (h14 : rg (uL (rU 14)) = st.r) (h15 : rg (uL (rU 15)) = st.l)
    (h16 : rg (uL (rU 16)) = st.wh) (h17 : rg (uL (rU 17)) = st.ih)
    (h18 : rg (uL (rU 18)) = st.q) (h19 : rg (uL (rU 19)) = st.ph)
    (h20 : rg (uL (rU 20)) = st.b) (h21 : rg (uL (rU 21)) = st.hf)
    (hr : st.r < 2 ^ (atmSymExp M * max 1 S_eff)) (hl : st.l < 2 ^ (atmSymExp M * max 1 S_eff))
    (hwh : st.wh < 2 ^ (atmSymExp M * max 1 S_eff)) (hih : st.ih < n + 1)
    (hq : st.q < M.q + 1) (hph1 : st.ph + 1 < atmBranchDepth M)
    (hb : st.b < 2 ^ atmBranchDepth M) (hhf : st.hf = 0)
    {K : ℕ} (hK : maxRegVal rg ≤ K)
    (hBK : 2 * (atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3)) + 20 ≤ K) :
    let B_s := 2 ^ (atmSymExp M * max 1 S_eff); let B := atmSizeCoeff M * ((n + 1) * B_s ^ 3)
    WRuns (tapeBranchNonLeafProg M isUniv) w ip rg true ip
      (fun r' =>
        r' (uL (rU 3)) = (if isUniv then 0 else 1) ∧
        r' (uL (rU 4)) = tapePackState M n B_s st.r st.l st.wh st.ih st.q (st.ph + 1)
          ((2 * st.b) % 2 ^ atmBranchDepth M) 0 ∧
        r' (uL (rU 5)) = tapePackState M n B_s st.r st.l st.wh st.ih st.q (st.ph + 1)
          ((2 * st.b + 1) % 2 ^ atmBranchDepth M) 0 ∧
        r' (uL (rU 0)) = n ∧ r' (uL (rU 1)) = rg0 (uL (rU 1)) ∧
        r' (uL (rU 2)) = u ∧ r' (uL (rU 6)) = B)
      (5000 * (B + 5) ^ 2) K := by
  intro B_s B
  change 2 * B + 20 ≤ K at hBK
  obtain ⟨_, h1B, _, _, _, _, _, hDB, hBbB, _⟩ := tapeStride_bounds M n S_eff
  change 1 ≤ B at h1B; change atmBranchDepth M ≤ B at hDB; change 2 ^ atmBranchDepth M ≤ B at hBbB
  have hCM := atmSizeCoeff_pos M
  have h1s : 1 ≤ (B + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2b_le : 2 * st.b + 1 ≤ B := by
    have hD : 2 * 2 ^ atmBranchDepth M ≤ atmSizeCoeff M := by
      have h1d := atmBranchDepth_pos M; have h1q : 1 ≤ M.q + 1 := Nat.succ_pos _
      have h2d : 2 * 2 ^ atmBranchDepth M ≤ 3 * 2 ^ atmBranchDepth M * 1 * 1 := by omega
      have hmul : 3 * 2 ^ atmBranchDepth M * 1 * 1 ≤
          3 * 2 ^ atmBranchDepth M * atmBranchDepth M * (M.q + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1d) h1q
      exact le_trans h2d hmul
    have h1p : 1 ≤ (n + 1) * B_s ^ 3 :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 3 _ Nat.one_le_two_pow)
    have hcmB : atmSizeCoeff M ≤ B := Nat.le_mul_of_pos_right _ h1p
    omega
  have hB_K : B ≤ K := by omega
  have h14_21_B : ∀ (ra : Fin (7 + tapeAuxRegs + 12) → ℕ), PresBelow 22 rg ra →
      ra (uL (rU 7)) = n + 1 ∧ ra (uL (rU 13)) = B_s ∧ ra (uL (rU 14)) = st.r ∧
      ra (uL (rU 15)) = st.l ∧ ra (uL (rU 16)) = st.wh ∧ ra (uL (rU 17)) = st.ih ∧
      ra (uL (rU 18)) = st.q ∧ ra (uL (rU 19)) = st.ph ∧ ra (uL (rU 20)) = st.b := fun ra hp =>
    ⟨(hp (rU 7) (by decide)).trans h7, (hp (rU 13) (by decide)).trans h13,
     (hp (rU 14) (by decide)).trans h14, (hp (rU 15) (by decide)).trans h15,
     (hp (rU 16) (by decide)).trans h16, (hp (rU 17) (by decide)).trans h17,
     (hp (rU 18) (by decide)).trans h18, (hp (rU 19) (by decide)).trans h19,
     (hp (rU 20) (by decide)).trans h20⟩
  unfold tapeBranchNonLeafProg
  have s1 := wAddConstU_runs 24 (rU 24) (rU 19) (rU 25) (by decide) (by decide) (rU_ne (by decide))
    1 w ip rg hK (by omega) (by rw [h19]; omega)
  refine WRuns.seq_step s1 (S₂ := 4850 * (B + 5) ^ 2) (fun r1 ⟨h1_24, h1p⟩ h1K => ?_)
    (by rw [h19]; nlinarith only [hph1, hDB, h1s])
  have hp1 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 24) h1p) hp7
  have h1e := h14_21_B r1 (presBelow_mono (by decide) h1p)
  have s2 := wMulConstU_runs 25 (rU 25) (rU 20) (rU 26) (by decide) (by decide) (rU_ne (by decide))
    2 w ip r1 h1K (by omega) (by rw [h1e.2.2.2.2.2.2.2.2]; omega)
  refine WRuns.seq_step s2 (S₂ := 4700 * (B + 5) ^ 2) (fun r2 ⟨h2_25, h2p⟩ h2K => ?_)
    (by rw [h1e.2.2.2.2.2.2.2.2]; nlinarith only [h2b_le, h1B])
  have hp2 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 25) h2p) hp1
  have hp2_22 := presBelow_trans (presBelow_mono (by decide : 22 ≤ 25) h2p) (presBelow_mono (by decide) h1p)
  have h2e := h14_21_B r2 hp2_22
  have h2_24 : r2 (uL (rU 24)) = st.ph + 1 := (h2p (rU 24) (by decide)).trans (by rw [h1_24, h19])
  have h2_25' : r2 (uL (rU 25)) = 2 * st.b := by rw [h2_25, h1e.2.2.2.2.2.2.2.2]; ring
  have s3 := wDivModConstU_runs true 26 (rU 26) (rU 25) (rU 27) (by decide) (by decide)
    (rU_ne (by decide)) (2 ^ atmBranchDepth M) w ip r2 h2K (by omega)
  refine WRuns.seq_step s3 (S₂ := 4450 * (B + 5) ^ 2) (fun r3 ⟨h3_26, h3p⟩ h3K => ?_)
    (by
      rw [h2_25']
      have hsum : 2 * st.b + 2 ^ atmBranchDepth M + 2 ≤ 2 * (B + 5) := by omega
      have hsq := Nat.pow_le_pow_left hsum 2
      have h2e : (2 * (B + 5)) ^ 2 = 4 * (B + 5) ^ 2 := by ring
      nlinarith only [hsq, h2e, h1s])
  have hp3 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 26) h3p) hp2
  have hp3_22 := presBelow_trans (presBelow_mono (by decide : 22 ≤ 26) h3p) hp2_22
  have h3e := h14_21_B r3 hp3_22
  have h3_24 : r3 (uL (rU 24)) = st.ph + 1 := (h3p (rU 24) (by decide)).trans h2_24
  have h3_25 : r3 (uL (rU 25)) = 2 * st.b := (h3p (rU 25) (by decide)).trans h2_25'
  have h3_26' : r3 (uL (rU 26)) = (2 * st.b) % 2 ^ atmBranchDepth M := by
    simp only [↓reduceIte] at h3_26
    rw [h3_26, h2_25']
  have h3_21 : r3 (uL (rU 21)) = 0 := (hp3_22 (rU 21) (by decide)).trans (by rw [h21, hhf])
  have s4 : WRuns (tapePackCallProg M (rU 33) (rU 21) (rU 14) (rU 15) (rU 16) (rU 17)
      (rU 18) (rU 24) (rU 26)) w ip r3 true ip
      (fun r' => r' (uL (rU 33)) = tapePackState M n B_s (r3 (uL (rU 14))) (r3 (uL (rU 15)))
        (r3 (uL (rU 16))) (r3 (uL (rU 17))) (r3 (uL (rU 18))) (r3 (uL (rU 24))) (r3 (uL (rU 26)))
        (r3 (uL (rU 21))) ∧ PresBelow 33 r3 r') (2000 * (B + 5) ^ 2) K :=
    tapePackCallProg_runs M n S_eff (rU 33) (rU 21) (rU 14) (rU 15) (rU 16) (rU 17)
      (rU 18) (rU 24) (rU 26) (by decide)
      ⟨rU_ne (by decide), rU_ne (by decide)⟩ ⟨rU_ne (by decide), rU_ne (by decide)⟩
      ⟨rU_ne (by decide), rU_ne (by decide)⟩ ⟨rU_ne (by decide), rU_ne (by decide)⟩
      ⟨rU_ne (by decide), rU_ne (by decide)⟩ ⟨rU_ne (by decide), rU_ne (by decide)⟩
      ⟨rU_ne (by decide), rU_ne (by decide)⟩ ⟨rU_ne (by decide), rU_ne (by decide)⟩
      w ip r3 h3K h3e.2.1 h3e.1 hB_K (h3e.2.2.1 ▸ hr) (h3e.2.2.2.1 ▸ hl)
      (h3e.2.2.2.2.1 ▸ hwh) (h3e.2.2.2.2.2.1 ▸ hih) (h3e.2.2.2.2.2.2.1 ▸ hq)
      (h3_24 ▸ hph1) (h3_26' ▸ Nat.mod_lt _ (Nat.two_pow_pos _)) (by rw [h3_21]; decide)
  refine WRuns.seq_step s4 (S₂ := 2400 * (B + 5) ^ 2) (fun r4 ⟨h4_33, h4p⟩ h4K => ?_)
    (by nlinarith only [h1s])
  have hp4 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 33) h4p) hp3
  have hp4_22 := presBelow_trans (presBelow_mono (by decide : 22 ≤ 33) h4p) hp3_22
  have h4e := h14_21_B r4 hp4_22
  have h4_21 : r4 (uL (rU 21)) = 0 := (hp4_22 (rU 21) (by decide)).trans (by rw [h21, hhf])
  have h4_24 : r4 (uL (rU 24)) = st.ph + 1 := (h4p (rU 24) (by decide)).trans h3_24
  have h4_25 : r4 (uL (rU 25)) = 2 * st.b := (h4p (rU 25) (by decide)).trans h3_25
  have s5 := wAddConstU_runs_keep (rU 25) (rU 25) (rU 27) (rU_ne (by decide)) 1 w ip r4 h4K
    (by omega) (by rw [h4_25]; omega)
  refine WRuns.seq_step s5 (S₂ := 2300 * (B + 5) ^ 2) (fun r5 ⟨h5_25, h5k⟩ h5K => ?_)
    (by rw [h4_25]; nlinarith only [h2b_le, h1s])
  have h5_pres34 : ∀ u : Fin (7 + tapeAuxRegs), u.val < 34 → u ≠ rU 25 → u ≠ rU 27 →
      r5 (uL u) = r4 (uL u) := fun u _ h25 h27 => h5k u h25 h27
  have hp5 := presBelow_trans (fun u hu => h5_pres34 u (by omega)
    (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega))) hp4
  have hp5_22 := presBelow_trans (fun u hu => h5_pres34 u (by omega)
    (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega))) hp4_22
  have h5e := h14_21_B r5 hp5_22
  have h5_21 : r5 (uL (rU 21)) = 0 := (hp5_22 (rU 21) (by decide)).trans (by rw [h21, hhf])
  have h5_24 : r5 (uL (rU 24)) = st.ph + 1 :=
    (h5k (rU 24) (rU_ne (by decide)) (rU_ne (by decide))).trans h4_24
  have h5_25' : r5 (uL (rU 25)) = 2 * st.b + 1 := by rw [h5_25, h4_25]
  have h5_33 : r5 (uL (rU 33)) = r4 (uL (rU 33)) :=
    h5k (rU 33) (rU_ne (by decide)) (rU_ne (by decide))
  have s6 := wDivModConstU_runs_keep true (rU 26) (rU 25) (rU 27) (rU_ne (by decide))
    (rU_ne (by decide)) (2 ^ atmBranchDepth M) w ip r5 h5K (by omega)
  refine WRuns.seq_step s6 (S₂ := 2100 * (B + 5) ^ 2) (fun r6 ⟨h6_26, h6k⟩ h6K => ?_)
    (by
      rw [h5_25']
      have hsum : 2 * st.b + 1 + 2 ^ atmBranchDepth M + 2 ≤ 2 * (B + 5) := by omega
      have hsq := Nat.pow_le_pow_left hsum 2
      have h2e : (2 * (B + 5)) ^ 2 = 4 * (B + 5) ^ 2 := by ring
      nlinarith only [hsq, h2e, h1s])
  have h6_pres34 : ∀ u : Fin (7 + tapeAuxRegs), u.val < 34 → u ≠ rU 26 → u ≠ rU 27 →
      r6 (uL u) = r5 (uL u) := fun u _ h26 h27 => h6k u h26 h27
  have hp6 := presBelow_trans (fun u hu => h6_pres34 u (by omega)
    (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega))) hp5
  have hp6_22 := presBelow_trans (fun u hu => h6_pres34 u (by omega)
    (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega))) hp5_22
  have h6e := h14_21_B r6 hp6_22
  have h6_21 : r6 (uL (rU 21)) = 0 := (hp6_22 (rU 21) (by decide)).trans (by rw [h21, hhf])
  have h6_24 : r6 (uL (rU 24)) = st.ph + 1 :=
    (h6k (rU 24) (rU_ne (by decide)) (rU_ne (by decide))).trans h5_24
  have h6_26' : r6 (uL (rU 26)) = (2 * st.b + 1) % 2 ^ atmBranchDepth M := by
    simp only [↓reduceIte] at h6_26
    rw [h6_26, h5_25']
  have h6_33 : r6 (uL (rU 33)) = r4 (uL (rU 33)) :=
    (h6k (rU 33) (rU_ne (by decide)) (rU_ne (by decide))).trans h5_33
  have s7 : WRuns (tapePackCallProg M (rU 34) (rU 21) (rU 14) (rU 15) (rU 16) (rU 17)
      (rU 18) (rU 24) (rU 26)) w ip r6 true ip
      (fun r' => r' (uL (rU 34)) = tapePackState M n B_s (r6 (uL (rU 14))) (r6 (uL (rU 15)))
        (r6 (uL (rU 16))) (r6 (uL (rU 17))) (r6 (uL (rU 18))) (r6 (uL (rU 24))) (r6 (uL (rU 26)))
        (r6 (uL (rU 21))) ∧ PresBelow 34 r6 r') (2000 * (B + 5) ^ 2) K :=
    tapePackCallProg_runs M n S_eff (rU 34) (rU 21) (rU 14) (rU 15) (rU 16) (rU 17)
      (rU 18) (rU 24) (rU 26) (by decide)
      ⟨rU_ne (by decide), rU_ne (by decide)⟩ ⟨rU_ne (by decide), rU_ne (by decide)⟩
      ⟨rU_ne (by decide), rU_ne (by decide)⟩ ⟨rU_ne (by decide), rU_ne (by decide)⟩
      ⟨rU_ne (by decide), rU_ne (by decide)⟩ ⟨rU_ne (by decide), rU_ne (by decide)⟩
      ⟨rU_ne (by decide), rU_ne (by decide)⟩ ⟨rU_ne (by decide), rU_ne (by decide)⟩
      w ip r6 h6K h6e.2.1 h6e.1 hB_K (h6e.2.2.1 ▸ hr) (h6e.2.2.2.1 ▸ hl)
      (h6e.2.2.2.2.1 ▸ hwh) (h6e.2.2.2.2.2.1 ▸ hih) (h6e.2.2.2.2.2.2.1 ▸ hq)
      (h6_24 ▸ hph1) (h6_26' ▸ Nat.mod_lt _ (Nat.two_pow_pos _)) (by rw [h6_21]; decide)
  refine WRuns.seq_step s7 (S₂ := 100 * (B + 5) ^ 2) (fun r7 ⟨h7_34, h7p⟩ h7K => ?_)
    (by nlinarith only [h1s])
  have hp7' := presBelow_trans (presBelow_mono (by decide : 7 ≤ 34) h7p) hp6
  have h7_33 : r7 (uL (rU 33)) = r4 (uL (rU 33)) := (h7p (rU 33) (by decide)).trans h6_33
  have hvL_eq : r4 (uL (rU 33)) = tapePackState M n B_s st.r st.l st.wh st.ih st.q (st.ph + 1)
      ((2 * st.b) % 2 ^ atmBranchDepth M) 0 := by
    rw [h4_33, h3e.2.2.1, h3e.2.2.2.1, h3e.2.2.2.2.1, h3e.2.2.2.2.2.1, h3e.2.2.2.2.2.2.1,
      h3_24, h3_26', h3_21]
  have hvR_eq : r7 (uL (rU 34)) = tapePackState M n B_s st.r st.l st.wh st.ih st.q (st.ph + 1)
      ((2 * st.b + 1) % 2 ^ atmBranchDepth M) 0 := by
    rw [h7_34, h6e.2.2.1, h6e.2.2.2.1, h6e.2.2.2.2.1, h6e.2.2.2.2.2.1, h6e.2.2.2.2.2.2.1,
      h6_24, h6_26', h6_21]
  have hvL_lt : r4 (uL (rU 33)) < B := by
    dsimp only [B]; rw [hvL_eq]
    exact tapePackState_lt M hr hl hwh hih hq hph1 (Nat.mod_lt _ (Nat.two_pow_pos _)) (by decide)
  have hvR_lt : r7 (uL (rU 34)) < B := by
    dsimp only [B]; rw [hvR_eq]
    exact tapePackState_lt M hr hl hwh hih hq hph1 (Nat.mod_lt _ (Nat.two_pow_pos _)) (by decide)
  exact (tapeStepOutProg_runs isUniv n u (r4 (uL (rU 33))) (r7 (uL (rU 34))) w ip r7 rg0
    hp7' h7_33 rfl hvL_lt.le hvR_lt.le h7K h1B h0_rg0 h2_rg0 h6_rg0).mono
    (fun r8 ⟨o3, o4, o5, o0, o1, o2, o6⟩ =>
      ⟨o3, by rw [o4, hvL_eq], by rw [o5, hvR_eq], o0, o1, o2, o6⟩)
    (by nlinarith only [h1s]) le_rfl

private theorem tapeBranchLeafProg_runs (M : ClockedTapeATM) (isUniv : Bool)
    (x : Word) (tail : List Bool) (ip u : ℕ) (st : TapeGState)
    (rg rg0 : Fin (7 + tapeAuxRegs + 12) → ℕ)
    (hp7 : PresBelow 7 rg0 rg)
    (hip_le : ip ≤ (encInputPrefix x ++ tail).length + 1)
    {S_eff K : ℕ}
    (h0_rg0 : rg0 (uL (rU 0)) = x.length) (h1_rg0 : rg0 (uL (rU 1)) = ip)
    (h2_rg0 : rg0 (uL (rU 2)) = u)
    (h6_rg0 : rg0 (uL (rU 6)) =
      atmSizeCoeff M * ((x.length + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3))
    (h7 : rg (uL (rU 7)) = x.length + 1) (h13 : rg (uL (rU 13)) = 2 ^ (atmSymExp M * max 1 S_eff))
    (h14 : rg (uL (rU 14)) = st.r) (h15 : rg (uL (rU 15)) = st.l)
    (h16 : rg (uL (rU 16)) = st.wh) (h17 : rg (uL (rU 17)) = st.ih)
    (h18 : rg (uL (rU 18)) = st.q) (h20 : rg (uL (rU 20)) = st.b)
    (hr : st.r < 2 ^ (atmSymExp M * max 1 S_eff)) (hl : st.l < 2 ^ (atmSymExp M * max 1 S_eff))
    (hwh : st.wh < 2 ^ (atmSymExp M * max 1 S_eff)) (hih : st.ih < x.length + 1)
    (hq : st.q < M.q + 1) (hb : st.b < 2 ^ atmBranchDepth M)
    (hK : maxRegVal rg ≤ K) (hxK : 2 * x.length + 2 ≤ K)
    (hBK : 2 * (atmSizeCoeff M * ((x.length + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3)) + 20 ≤ K) :
    let w := encInputPrefix x ++ tail
    let B_s := 2 ^ (atmSymExp M * max 1 S_eff); let B := atmSizeCoeff M * ((x.length + 1) * B_s ^ 3)
    let aCode := optBoolCode x[st.ih]?
    let gCode := swapNat M.tm.blank.val (st.r % 2 ^ atmSymExp M)
    let childFn (idx : ℕ) := tapeApplyAction M x.length B_s st.r st.l st.wh st.ih
      (2 ^ atmSymExp M) (tapeChildParams M st.q aCode gCode idx)
    WRuns (tapeBranchLeafProg M isUniv) w ip rg true ip
      (fun r' =>
        r' (uL (rU 3)) = (if isUniv then 0 else 1) ∧
        r' (uL (rU 4)) = childFn ((2 * st.b) % 2 ^ atmBranchDepth M) ∧
        r' (uL (rU 5)) = childFn ((2 * st.b + 1) % 2 ^ atmBranchDepth M) ∧
        r' (uL (rU 0)) = x.length ∧ r' (uL (rU 1)) = ip ∧
        r' (uL (rU 2)) = u ∧ r' (uL (rU 6)) = B)
      (12000 * (B + 5) ^ 2 * (w.length + 2)) K := by
  intro w B_s B aCode gCode childFn
  change 2 * B + 20 ≤ K at hBK
  obtain ⟨_, h1B, _, _, _, hBsB, hqB, _, hBbB, hBsymBs⟩ := tapeStride_bounds M x.length S_eff
  change 1 ≤ B at h1B; change B_s ≤ B at hBsB; change M.q + 1 ≤ B at hqB
  change 2 ^ atmBranchDepth M ≤ B at hBbB; change 2 ^ atmSymExp M ≤ B_s at hBsymBs
  have hBsymB : 2 ^ atmSymExp M ≤ B := le_trans hBsymBs hBsB
  have h1s : 1 ≤ (B + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hB5 : B + 5 ≤ (B + 5) ^ 2 := Nat.le_self_pow (by decide) _
  have h1w : 1 ≤ w.length + 2 := by omega
  have h2b_le : 2 * st.b + 1 ≤ B := by
    have hD : 2 * 2 ^ atmBranchDepth M ≤ atmSizeCoeff M := by
      have h1d := atmBranchDepth_pos M; have h1q : 1 ≤ M.q + 1 := Nat.succ_pos _
      have h2d : 2 * 2 ^ atmBranchDepth M ≤ 3 * 2 ^ atmBranchDepth M * 1 * 1 := by omega
      have hmul : 3 * 2 ^ atmBranchDepth M * 1 * 1 ≤
          3 * 2 ^ atmBranchDepth M * atmBranchDepth M * (M.q + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1d) h1q
      exact le_trans h2d hmul
    have h1p : 1 ≤ (x.length + 1) * B_s ^ 3 :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 3 _ Nat.one_le_two_pow)
    exact le_trans (by omega) (le_trans hD (Nat.le_mul_of_pos_right _ h1p))
  have hB_K : B ≤ K := by omega
  have h0_rg : rg (uL (rU 0)) = x.length := (hp7 (rU 0) (by decide)).trans h0_rg0
  have h1_rg : rg (uL (rU 1)) = ip := (hp7 (rU 1) (by decide)).trans h1_rg0
  have h14_21 : ∀ (ra : Fin (7 + tapeAuxRegs + 12) → ℕ), PresBelow 22 rg ra →
      ra (uL (rU 7)) = x.length + 1 ∧ ra (uL (rU 13)) = B_s ∧ ra (uL (rU 14)) = st.r ∧
      ra (uL (rU 15)) = st.l ∧ ra (uL (rU 16)) = st.wh ∧ ra (uL (rU 17)) = st.ih ∧
      ra (uL (rU 18)) = st.q ∧ ra (uL (rU 20)) = st.b := fun ra hp =>
    ⟨(hp (rU 7) (by decide)).trans h7, (hp (rU 13) (by decide)).trans h13,
     (hp (rU 14) (by decide)).trans h14, (hp (rU 15) (by decide)).trans h15,
     (hp (rU 16) (by decide)).trans h16, (hp (rU 17) (by decide)).trans h17,
     (hp (rU 18) (by decide)).trans h18, (hp (rU 20) (by decide)).trans h20⟩
  have hPrm_bnds : ∀ (r' : Fin (7 + tapeAuxRegs + 12) → ℕ) (idx : ℕ),
      r' (uL (rU 28)) = (tapeChildParams M st.q aCode gCode idx).1 →
      r' (uL (rU 29)) = (tapeChildParams M st.q aCode gCode idx).2.1 →
      r' (uL (rU 30)) = (tapeChildParams M st.q aCode gCode idx).2.2.1 →
      r' (uL (rU 31)) = (tapeChildParams M st.q aCode gCode idx).2.2.2.1 →
      r' (uL (rU 32)) = (tapeChildParams M st.q aCode gCode idx).2.2.2.2 →
      r' (uL (rU 28)) ≤ 2 ∧ r' (uL (rU 29)) ≤ M.q ∧ r' (uL (rU 30)) < 2 ^ atmSymExp M ∧
      r' (uL (rU 31)) ≤ 2 ∧ r' (uL (rU 32)) ≤ 2 := by
    have hdir : ∀ d : Dir, dirCode d ≤ 2 := fun d => by cases d <;> decide
    intro r' idx b1 b2 b3 b4 b5
    rw [b1, b2, b3, b4, b5]; dsimp only [tapeChildParams]
    by_cases h0 : (atmDeltaAt M st.q aCode gCode).length = 0
    · simp only [h0, ↓reduceDIte]
      refine ⟨by split_ifs <;> decide, Nat.zero_le _, Nat.two_pow_pos _, by decide, by decide⟩
    · simp only [h0, ↓reduceDIte]
      exact ⟨by decide, Nat.lt_succ_iff.mp (Fin.isLt _),
        swapNat_lt (lt_of_lt_of_le M.tm.blank.isLt (atmGamma_le_symBase M))
          (lt_of_lt_of_le (Fin.isLt _) (atmGamma_le_symBase M)),
        hdir _, hdir _⟩
  have hChild_lt : ∀ idx, childFn idx < B := fun idx => tapeApplyAction_lt M (Nat.two_pow_pos _) _
  unfold tapeBranchLeafProg
  have s1 := (wReadInputBitU_runs (dst := rU 24) (idxReg := rU 17) (nReg := rU 0) (savedIpReg := rU 1)
    (rU_ne (by decide)) (rU_ne (by decide)) x tail ip rg h0_rg h1_rg hip_le).mono
    (fun _ h => h) le_rfl (max_le hK hxK)
  have hs1_bnd : 80 * (x.length + rg (uL (rU 17)) + ip + 2) + 11500 * (B + 5) ^ 2 ≤
      12000 * (B + 5) ^ 2 * (w.length + 2) := by
    have hwl : 2 * x.length + 2 ≤ w.length := by simp [w, List.length_append]
    change ip ≤ w.length + 1 at hip_le
    have h80 : 80 * (x.length + rg (uL (rU 17)) + ip + 2) ≤ 240 * (w.length + 2) := by
      rw [h17]; omega
    nlinarith only [h80, h1s, h1w]
  refine WRuns.seq_step s1 (S₂ := 11500 * (B + 5) ^ 2) (fun r1 hr1 h1K => ?_) hs1_bnd
  have hp1_22 : PresBelow 22 rg r1 := presBelow_of_userUpd hr1 (by decide)
  have hp1 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 22) hp1_22) hp7
  have h1e := h14_21 r1 hp1_22
  have h1_24 : r1 (uL (rU 24)) = aCode := by rw [userUpd_self hr1, h17]
  have s2 := wDivModConstU_runs_keep true (rU 25) (rU 14) (rU 26)
    (rU_ne (by decide)) (rU_ne (by decide)) (2 ^ atmSymExp M) w ip r1 h1K (by omega)
  refine WRuns.seq_step s2 (S₂ := 11200 * (B + 5) ^ 2) (fun r2 ⟨h2_25, h2k⟩ h2K => ?_)
    (by
      rw [h1e.2.2.1]
      have hst_B : st.r ≤ B := le_trans hr.le hBsB
      have hsum : st.r + 2 ^ atmSymExp M + 2 ≤ 2 * (B + 5) := by omega
      have hsq := Nat.pow_le_pow_left hsum 2
      have h2e : (2 * (B + 5)) ^ 2 = 4 * (B + 5) ^ 2 := by ring
      nlinarith only [hsq, h2e, h1s])
  have hp2_22 := presBelow_trans
    (fun v hv => h2k v (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega)))
    hp1_22
  have hp2 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 22) hp2_22) hp7
  have h2e := h14_21 r2 hp2_22
  have h2_24 : r2 (uL (rU 24)) = aCode :=
    (h2k (rU 24) (rU_ne (by decide)) (rU_ne (by decide))).trans h1_24
  have h2_25' : r2 (uL (rU 25)) = st.r % 2 ^ atmSymExp M := by
    simp only [↓reduceIte] at h2_25
    rw [h2_25, h1e.2.2.1]
  have s3 := tapeSwapProg_runs M w ip r2 (by rw [h2_25']; exact Nat.mod_lt _ (Nat.two_pow_pos _))
    h2K hBsymB hB_K
  refine WRuns.seq_step s3 (S₂ := 11000 * (B + 5) ^ 2) (fun r3 ⟨h3_26, h3k⟩ h3K => ?_)
    (by nlinarith only [hB5, h1s])
  have hp3_22 := presBelow_trans
    (fun v hv => h3k v (Fin.ne_of_val_ne (by rw [rU_val]; omega))) hp2_22
  have hp3 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 22) hp3_22) hp7
  have h3e := h14_21 r3 hp3_22
  have h3_24 : r3 (uL (rU 24)) = aCode := (h3k (rU 24) (rU_ne (by decide))).trans h2_24
  have h3_26' : r3 (uL (rU 26)) = gCode := by rw [h3_26, h2_25']
  have s4 := wMulConstU_runs_keep (rU 25) (rU 20) (rU 27) (rU_ne (by decide))
    (rU_ne (by decide)) 2 w ip r3 h3K (by omega) (by rw [h3e.2.2.2.2.2.2.2]; omega)
  refine WRuns.seq_step s4 (S₂ := 10800 * (B + 5) ^ 2) (fun r4 ⟨h4_25, h4k⟩ h4K => ?_)
    (by rw [h3e.2.2.2.2.2.2.2]; nlinarith only [h2b_le, h1B, hB5, h1s])
  have hp4_22 := presBelow_trans
    (fun v hv => h4k v (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega)))
    hp3_22
  have hp4 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 22) hp4_22) hp7
  have h4e := h14_21 r4 hp4_22
  have h4_24 : r4 (uL (rU 24)) = aCode :=
    (h4k (rU 24) (rU_ne (by decide)) (rU_ne (by decide))).trans h3_24
  have h4_25' : r4 (uL (rU 25)) = 2 * st.b := by rw [h4_25, h3e.2.2.2.2.2.2.2]; ring
  have h4_26 : r4 (uL (rU 26)) = gCode :=
    (h4k (rU 26) (rU_ne (by decide)) (rU_ne (by decide))).trans h3_26'
  have s5 := wDivModConstU_runs_keep true (rU 27) (rU 25) (rU 41) (rU_ne (by decide))
    (rU_ne (by decide)) (2 ^ atmBranchDepth M) w ip r4 h4K (by omega)
  refine WRuns.seq_step s5 (S₂ := 10500 * (B + 5) ^ 2) (fun r5 ⟨h5_27, h5k⟩ h5K => ?_)
    (by
      rw [h4_25']
      have hsum : 2 * st.b + 2 ^ atmBranchDepth M + 2 ≤ 2 * (B + 5) := by omega
      have hsq := Nat.pow_le_pow_left hsum 2
      have h2e : (2 * (B + 5)) ^ 2 = 4 * (B + 5) ^ 2 := by ring
      nlinarith only [hsq, h2e, h1s])
  have hp5_22 := presBelow_trans
    (fun v hv => h5k v (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega)))
    hp4_22
  have hp5 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 22) hp5_22) hp7
  have h5e := h14_21 r5 hp5_22
  have h5_24 : r5 (uL (rU 24)) = aCode :=
    (h5k (rU 24) (rU_ne (by decide)) (rU_ne (by decide))).trans h4_24
  have h5_25 : r5 (uL (rU 25)) = 2 * st.b :=
    (h5k (rU 25) (rU_ne (by decide)) (rU_ne (by decide))).trans h4_25'
  have h5_26 : r5 (uL (rU 26)) = gCode :=
    (h5k (rU 26) (rU_ne (by decide)) (rU_ne (by decide))).trans h4_26
  have h5_27' : r5 (uL (rU 27)) = (2 * st.b) % 2 ^ atmBranchDepth M := by
    simp only [↓reduceIte] at h5_27
    rw [h5_27, h4_25']
  have hopt_lt : ∀ o, optBoolCode o < 3 := fun o => by rcases o with _ | ⟨_ | _⟩ <;> decide
  have h5_a : r5 (uL (rU 24)) < 3 := by rw [h5_24]; exact hopt_lt _
  have h5_g : r5 (uL (rU 26)) < 2 ^ atmSymExp M := by
    rw [h5_26]; exact swapNat_lt (lt_of_lt_of_le M.tm.blank.isLt (atmGamma_le_symBase M))
      (Nat.mod_lt _ (Nat.two_pow_pos _))
  have s6 : let prm := tapeChildParams M (r5 (uL (rU 18))) (r5 (uL (rU 24))) (r5 (uL (rU 26))) (r5 (uL (rU 27)))
      WRuns (tapeTableU M) w ip r5 true ip
        (fun r' => r' (uL (rU 28)) = prm.1 ∧ r' (uL (rU 29)) = prm.2.1 ∧ r' (uL (rU 30)) = prm.2.2.1 ∧
          r' (uL (rU 31)) = prm.2.2.2.1 ∧ r' (uL (rU 32)) = prm.2.2.2.2 ∧
          PresBelow 28 r5 r' ∧ r' (uL (rU 33)) = r5 (uL (rU 33)))
        (50 * (B + 5)) K :=
    tapeTableU_runs M w ip r5 (h5e.2.2.2.2.2.2.1 ▸ hq) h5_a h5_g
      (h5_27' ▸ Nat.mod_lt _ (Nat.two_pow_pos _)) h5K hqB hBsymB hBbB hB_K
  refine WRuns.seq_step s6 (S₂ := 10400 * (B + 5) ^ 2) (fun r6 h6 h6K => ?_)
    (by nlinarith only [hB5, h1s])
  obtain ⟨h6_28, h6_29, h6_30, h6_31, h6_32, h6p, _⟩ := h6
  rw [h5e.2.2.2.2.2.2.1, h5_24, h5_26, h5_27'] at h6_28 h6_29 h6_30 h6_31 h6_32
  have hp6_22 := presBelow_trans (presBelow_mono (by decide : 22 ≤ 28) h6p) hp5_22
  have hp6 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 28) h6p) hp5
  have h6e := h14_21 r6 hp6_22
  have h6_24 : r6 (uL (rU 24)) = aCode := (h6p (rU 24) (by decide)).trans h5_24
  have h6_25 : r6 (uL (rU 25)) = 2 * st.b := (h6p (rU 25) (by decide)).trans h5_25
  have h6_26 : r6 (uL (rU 26)) = gCode := (h6p (rU 26) (by decide)).trans h5_26
  have hb6 := hPrm_bnds r6 ((2 * st.b) % 2 ^ atmBranchDepth M) h6_28 h6_29 h6_30 h6_31 h6_32
  have s7 : WRuns (tapeApplyActionU M (rU 33)) w ip r6 true ip
      (fun r' =>
        r' (uL (rU 33)) = tapeApplyAction M x.length B_s (r6 (uL (rU 14))) (r6 (uL (rU 15)))
          (r6 (uL (rU 16))) (r6 (uL (rU 17))) (2 ^ atmSymExp M)
          (r6 (uL (rU 28)), r6 (uL (rU 29)), r6 (uL (rU 30)), r6 (uL (rU 31)), r6 (uL (rU 32))) ∧
        PresBelow 33 r6 r') (4700 * (B + 5) ^ 2) K :=
    tapeApplyActionU_runs M x.length S_eff (rU 33) (by decide) w ip r6 h6K
      ((hp6 (rU 0) (by decide)).trans h0_rg0) h6e.1 h6e.2.1
      (h6e.2.2.1 ▸ hr) (h6e.2.2.2.1 ▸ hl) (h6e.2.2.2.2.1 ▸ hwh) (h6e.2.2.2.2.2.1 ▸ hih)
      hb6.1 hb6.2.1 hb6.2.2.1 hb6.2.2.2.1 hb6.2.2.2.2 hB_K
  refine WRuns.seq_step s7 (S₂ := 5700 * (B + 5) ^ 2) (fun r7 ⟨h7_33, h7p⟩ h7K => ?_)
    (by nlinarith only [h1s])
  have hp7_22 := presBelow_trans (presBelow_mono (by decide : 22 ≤ 33) h7p) hp6_22
  have hp7' := presBelow_trans (presBelow_mono (by decide : 7 ≤ 33) h7p) hp6
  have h7e := h14_21 r7 hp7_22
  have h7_24 : r7 (uL (rU 24)) = aCode := (h7p (rU 24) (by decide)).trans h6_24
  have h7_25 : r7 (uL (rU 25)) = 2 * st.b := (h7p (rU 25) (by decide)).trans h6_25
  have h7_26 : r7 (uL (rU 26)) = gCode := (h7p (rU 26) (by decide)).trans h6_26
  have hvL : r7 (uL (rU 33)) = childFn ((2 * st.b) % 2 ^ atmBranchDepth M) := by
    rw [h7_33, h6e.2.2.1, h6e.2.2.2.1, h6e.2.2.2.2.1, h6e.2.2.2.2.2.1,
      h6_28, h6_29, h6_30, h6_31, h6_32]
  have s8 := wAddConstU_runs_keep (rU 25) (rU 25) (rU 27) (rU_ne (by decide)) 1 w ip r7 h7K
    (by omega) (by rw [h7_25]; omega)
  refine WRuns.seq_step s8 (S₂ := 5600 * (B + 5) ^ 2) (fun r8 ⟨h8_25, h8k⟩ h8K => ?_)
    (by rw [h7_25]; nlinarith only [h2b_le, h1B, hB5, h1s])
  have hp8_22 := presBelow_trans
    (fun v hv => h8k v (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega)))
    hp7_22
  have hp8 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 22) hp8_22) hp7
  have h8e := h14_21 r8 hp8_22
  have h8_24 : r8 (uL (rU 24)) = aCode :=
    (h8k (rU 24) (rU_ne (by decide)) (rU_ne (by decide))).trans h7_24
  have h8_25' : r8 (uL (rU 25)) = 2 * st.b + 1 := by rw [h8_25, h7_25]
  have h8_26 : r8 (uL (rU 26)) = gCode :=
    (h8k (rU 26) (rU_ne (by decide)) (rU_ne (by decide))).trans h7_26
  have h8_33 : r8 (uL (rU 33)) = childFn ((2 * st.b) % 2 ^ atmBranchDepth M) :=
    (h8k (rU 33) (rU_ne (by decide)) (rU_ne (by decide))).trans hvL
  have s9 := wDivModConstU_runs_keep true (rU 27) (rU 25) (rU 41) (rU_ne (by decide))
    (rU_ne (by decide)) (2 ^ atmBranchDepth M) w ip r8 h8K (by omega)
  refine WRuns.seq_step s9 (S₂ := 5300 * (B + 5) ^ 2) (fun r9 ⟨h9_27, h9k⟩ h9K => ?_)
    (by
      rw [h8_25']
      have hsum : 2 * st.b + 1 + 2 ^ atmBranchDepth M + 2 ≤ 2 * (B + 5) := by omega
      have hsq := Nat.pow_le_pow_left hsum 2
      have h2e : (2 * (B + 5)) ^ 2 = 4 * (B + 5) ^ 2 := by ring
      nlinarith only [hsq, h2e, h1s])
  have hp9_22 := presBelow_trans
    (fun v hv => h9k v (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega)))
    hp8_22
  have hp9 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 22) hp9_22) hp7
  have h9e := h14_21 r9 hp9_22
  have h9_24 : r9 (uL (rU 24)) = aCode :=
    (h9k (rU 24) (rU_ne (by decide)) (rU_ne (by decide))).trans h8_24
  have h9_26 : r9 (uL (rU 26)) = gCode :=
    (h9k (rU 26) (rU_ne (by decide)) (rU_ne (by decide))).trans h8_26
  have h9_27' : r9 (uL (rU 27)) = (2 * st.b + 1) % 2 ^ atmBranchDepth M := by
    simp only [↓reduceIte] at h9_27
    rw [h9_27, h8_25']
  have h9_33 : r9 (uL (rU 33)) = childFn ((2 * st.b) % 2 ^ atmBranchDepth M) :=
    (h9k (rU 33) (rU_ne (by decide)) (rU_ne (by decide))).trans h8_33
  have h9_a : r9 (uL (rU 24)) < 3 := by rw [h9_24]; exact hopt_lt _
  have h9_g : r9 (uL (rU 26)) < 2 ^ atmSymExp M := by
    rw [h9_26]; exact swapNat_lt (lt_of_lt_of_le M.tm.blank.isLt (atmGamma_le_symBase M))
      (Nat.mod_lt _ (Nat.two_pow_pos _))
  have s10 : let prm := tapeChildParams M (r9 (uL (rU 18))) (r9 (uL (rU 24))) (r9 (uL (rU 26))) (r9 (uL (rU 27)))
      WRuns (tapeTableU M) w ip r9 true ip
        (fun r' => r' (uL (rU 28)) = prm.1 ∧ r' (uL (rU 29)) = prm.2.1 ∧ r' (uL (rU 30)) = prm.2.2.1 ∧
          r' (uL (rU 31)) = prm.2.2.2.1 ∧ r' (uL (rU 32)) = prm.2.2.2.2 ∧
          PresBelow 28 r9 r' ∧ r' (uL (rU 33)) = r9 (uL (rU 33)))
        (50 * (B + 5)) K :=
    tapeTableU_runs M w ip r9 (h9e.2.2.2.2.2.2.1 ▸ hq) h9_a h9_g
      (h9_27' ▸ Nat.mod_lt _ (Nat.two_pow_pos _)) h9K hqB hBsymB hBbB hB_K
  refine WRuns.seq_step s10 (S₂ := 5100 * (B + 5) ^ 2) (fun r10 h10 h10K => ?_)
    (by nlinarith only [hB5, h1s])
  obtain ⟨h10_28, h10_29, h10_30, h10_31, h10_32, h10p, h10_33⟩ := h10
  rw [h9e.2.2.2.2.2.2.1, h9_24, h9_26, h9_27'] at h10_28 h10_29 h10_30 h10_31 h10_32
  have hp10_22 := presBelow_trans (presBelow_mono (by decide : 22 ≤ 28) h10p) hp9_22
  have hp10 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 28) h10p) hp9
  have h10e := h14_21 r10 hp10_22
  have h10_33' : r10 (uL (rU 33)) = childFn ((2 * st.b) % 2 ^ atmBranchDepth M) := h10_33.trans h9_33
  have hb10 := hPrm_bnds r10 ((2 * st.b + 1) % 2 ^ atmBranchDepth M) h10_28 h10_29 h10_30 h10_31 h10_32
  have s11 : WRuns (tapeApplyActionU M (rU 34)) w ip r10 true ip
      (fun r' =>
        r' (uL (rU 34)) = tapeApplyAction M x.length B_s (r10 (uL (rU 14))) (r10 (uL (rU 15)))
          (r10 (uL (rU 16))) (r10 (uL (rU 17))) (2 ^ atmSymExp M)
          (r10 (uL (rU 28)), r10 (uL (rU 29)), r10 (uL (rU 30)), r10 (uL (rU 31)), r10 (uL (rU 32))) ∧
        PresBelow 34 r10 r') (4700 * (B + 5) ^ 2) K :=
    tapeApplyActionU_runs M x.length S_eff (rU 34) (by decide) w ip r10 h10K
      ((hp10 (rU 0) (by decide)).trans h0_rg0) h10e.1 h10e.2.1
      (h10e.2.2.1 ▸ hr) (h10e.2.2.2.1 ▸ hl) (h10e.2.2.2.2.1 ▸ hwh) (h10e.2.2.2.2.2.1 ▸ hih)
      hb10.1 hb10.2.1 hb10.2.2.1 hb10.2.2.2.1 hb10.2.2.2.2 hB_K
  refine WRuns.seq_step s11 (S₂ := 200 * (B + 5) ^ 2) (fun r11 ⟨h11_34, h11p⟩ h11K => ?_)
    (by nlinarith only [h1s])
  have hp11 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 34) h11p) hp10
  have h11_33 : r11 (uL (rU 33)) = childFn ((2 * st.b) % 2 ^ atmBranchDepth M) :=
    (h11p (rU 33) (by decide)).trans h10_33'
  have hvR : r11 (uL (rU 34)) = childFn ((2 * st.b + 1) % 2 ^ atmBranchDepth M) := by
    rw [h11_34, h10e.2.2.1, h10e.2.2.2.1, h10e.2.2.2.2.1, h10e.2.2.2.2.2.1,
      h10_28, h10_29, h10_30, h10_31, h10_32]
  exact (tapeStepOutProg_runs isUniv x.length u (r11 (uL (rU 33))) (r11 (uL (rU 34))) w ip r11 rg0
    hp11 rfl rfl (h11_33 ▸ (hChild_lt _).le) (hvR ▸ (hChild_lt _).le)
    h11K h1B h0_rg0 h2_rg0 h6_rg0).mono
    (fun r12 ⟨o3, o4, o5, o0, o1, o2, o6⟩ =>
      ⟨o3, by rw [o4, h11_33], by rw [o5, hvR], o0, o1.trans h1_rg0, o2, o6⟩)
    (by nlinarith only [hB5, h1s]) le_rfl

private theorem tapeStepProg_runs (M : ClockedTapeATM) (S_eff : ℕ) (x : Word)
    (tail : List Bool) (ip u : ℕ)
    (hu : u < atmSizeCoeff M * ((x.length + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3))
    (rg : Fin (7 + tapeAuxRegs + 12) → ℕ)
    (hip_le : ip ≤ (encInputPrefix x ++ tail).length + 1)
    (h0 : rg (uL (rU 0)) = x.length) (h1 : rg (uL (rU 1)) = ip)
    (h2 : rg (uL (rU 2)) = u)
    (h6 : rg (uL (rU 6)) =
      atmSizeCoeff M * ((x.length + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3)) :
    let w := encInputPrefix x ++ tail
    let B_s := 2 ^ (atmSymExp M * max 1 S_eff); let B := atmSizeCoeff M * ((x.length + 1) * B_s ^ 3)
    WRuns (tapeStepProg M) w ip rg true ip
      (fun r' =>
        (r' (uL (rU 3)) = 0 ↔ (tapeStepPure M x B_s u).1 = true) ∧
        r' (uL (rU 4)) = (tapeStepPure M x B_s u).2.1 ∧
        r' (uL (rU 5)) = (tapeStepPure M x B_s u).2.2 ∧
        r' (uL (rU 0)) = x.length ∧ r' (uL (rU 1)) = ip ∧
        r' (uL (rU 2)) = u ∧ r' (uL (rU 6)) = B)
      (15000 * (2 * B + 25) ^ 2 * (w.length + 2))
      (max (maxRegVal rg) ((2 * B + 50) + 2 * x.length + 2)) := by
  intro w B_s B
  set Pcap := 2 * B + 20
  set K := max (maxRegVal rg) ((2 * B + 50) + 2 * x.length + 2)
  have h1B : 1 ≤ B := (tapeStride_bounds M x.length S_eff).2.1
  have hDB : atmBranchDepth M ≤ B := (tapeStride_bounds M x.length S_eff).2.2.2.2.2.2.2.1
  have hBbB : 2 ^ atmBranchDepth M ≤ B := (tapeStride_bounds M x.length S_eff).2.2.2.2.2.2.2.2.1
  have hqB : M.q + 1 ≤ B := (tapeStride_bounds M x.length S_eff).2.2.2.2.2.2.1
  have hBsB : B_s ≤ B := (tapeStride_bounds M x.length S_eff).2.2.2.2.2.1
  have h1w : 1 ≤ w.length + 2 := by omega
  have h1P : 1 ≤ (Pcap + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h1s : 1 ≤ (B + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hBP : B ≤ Pcap := by dsimp [Pcap]; omega
  have hPK : Pcap ≤ K := by dsimp [Pcap, K]; exact le_trans (by omega) (le_max_right _ _)
  have hxK : 2 * x.length + 2 ≤ K := by dsimp [K]; exact le_trans (by omega) (le_max_right _ _)
  have hPeq : Pcap + 5 = 2 * B + 25 := rfl
  have hB4P : 4 * (B + 5) ^ 2 ≤ (Pcap + 5) ^ 2 := by
    have : 2 * (B + 5) ≤ Pcap + 5 := by dsimp [Pcap]; omega
    have hsq := Nat.pow_le_pow_left this 2
    nlinarith only [hsq]
  have hBP2 : (B + 5) ^ 2 ≤ (Pcap + 5) ^ 2 := by nlinarith only [hB4P]
  have hB5_P2 : B + 5 ≤ (Pcap + 5) ^ 2 := by
    have hle : B + 5 ≤ (B + 5) ^ 2 := Nat.le_self_pow (by decide) _
    exact le_trans hle hBP2
  have hB5_P2' : atmSizeCoeff M * ((x.length + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3) + 5 ≤
      (Pcap + 5) ^ 2 := hB5_P2
  have huP : u ≤ (Pcap + 5) ^ 2 := le_trans hu.le (le_trans (Nat.le_add_right _ 5) hB5_P2')
  have hst := tapeUnpack_bounds M (Nat.two_pow_pos _) hu
  set st := tapeUnpackState M x.length B_s u
  unfold tapeStepProg
  have s1 : WRuns (tapeRecoverBsProg M) w ip rg true ip
      (fun r' => r' (uL (rU 7)) = x.length + 1 ∧ r' (uL (rU 13)) = B_s ∧ PresBelow 7 rg r')
      (1200 * (Pcap + 5) ^ 2) K :=
    tapeRecoverBsProg_runs M x.length S_eff w ip rg h0 h6 (K := K) (Pcap := Pcap)
      (le_max_left _ _) le_rfl hPK
  refine WRuns.seq_step s1 (S₂ := 13500 * (Pcap + 5) ^ 2 * (w.length + 2))
    (fun r1 ⟨h1_7, h1_13, h1p⟩ h1K => ?_) (by rw [← hPeq]; nlinarith only [h1w, h1P])
  have h1_2 : r1 (uL (rU 2)) = u := (presBelow_eq h1p (rU 2) (by decide)).trans h2
  have s2 := (wCopyU_below 22 (rU 22) (rU 2) (by decide) w ip r1).mono (fun _ h => h) le_rfl h1K
  refine WRuns.seq_step s2 (S₂ := 13300 * (Pcap + 5) ^ 2 * (w.length + 2))
    (fun r2 ⟨h2_22, h2p⟩ h2K => ?_) (by rw [h1_2]; nlinarith only [huP, h1w, h1P])
  have hp2 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 22) h2p) h1p
  have h2_7 : r2 (uL (rU 7)) = x.length + 1 := (h2p (rU 7) (by decide)).trans h1_7
  have h2_13 : r2 (uL (rU 13)) = B_s := (h2p (rU 13) (by decide)).trans h1_13
  have h2_22' : r2 (uL (rU 22)) = u := by rw [h2_22, h1_2]
  have hNodup : ((tapeStepUnpackItems M).map Prod.fst).Nodup := by
    simp only [tapeStepUnpackItems, List.map_cons, List.map_nil]
    decide
  have hhu_P : u ≤ Pcap := by change u < B at hu; dsimp only [Pcap]; omega
  have hx1_P : x.length + 1 ≤ Pcap := by
    have hxB : x.length + 1 ≤ B := (tapeStride_bounds M x.length S_eff).2.2.1
    dsimp only [Pcap]; omega
  have hBs_P : B_s ≤ Pcap := by dsimp only [Pcap]; omega
  have s3 := wUnpackList_runs (rU 22) (rU 23) (rU_ne (by decide)) (tapeStepUnpackItems M)
    w ip r2 h2K (by rw [h2_22']; exact hhu_P) hPK hNodup
    (fun p hp => by
      simp only [tapeStepUnpackItems, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rU_ne (by decide), rU_ne (by decide), fun r hr => by
          cases hr <;> first
          | exact ⟨rU_ne (by decide), rU_ne (by decide), by rw [h2_13]; exact hBs_P,
              fun q hq => by
                simp only [tapeStepUnpackItems, List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact rU_ne (by decide)⟩
          | exact ⟨rU_ne (by decide), rU_ne (by decide), by rw [h2_7]; exact hx1_P,
              fun q hq => by
                simp only [tapeStepUnpackItems, List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact rU_ne (by decide)⟩⟩)
    (fun p hp c hc => by
      simp only [tapeStepUnpackItems, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hc <;> omega)
  refine WRuns.seq_step s3 (S₂ := 11500 * (Pcap + 5) ^ 2 * (w.length + 2))
    (fun r3 ⟨h3_vals, h3_pres⟩ h3K => ?_)
    (by simp only [tapeStepUnpackItems, List.length_cons, List.length_nil]; nlinarith only [h1w, h1P])
  have hp3_14 : PresBelow 14 r2 r3 := fun v hv =>
    h3_pres v (Fin.ne_of_val_ne (by rw [rU_val]; omega)) (Fin.ne_of_val_ne (by rw [rU_val]; omega))
      fun q hq => by
        simp only [tapeStepUnpackItems, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact Fin.ne_of_val_ne (by rw [rU_val]; omega)
  have hp3 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 14) hp3_14) hp2
  have h3_7 : r3 (uL (rU 7)) = x.length + 1 := (hp3_14 (rU 7) (by decide)).trans h2_7
  have h3_13 : r3 (uL (rU 13)) = B_s := (hp3_14 (rU 13) (by decide)).trans h2_13
  have h3_unp :
      r3 (uL (rU 14)) = st.r ∧ r3 (uL (rU 15)) = st.l ∧ r3 (uL (rU 16)) = st.wh ∧
      r3 (uL (rU 17)) = st.ih ∧ r3 (uL (rU 18)) = st.q ∧ r3 (uL (rU 19)) = st.ph ∧
      r3 (uL (rU 20)) = st.b ∧ r3 (uL (rU 21)) = st.hf := by
    have hun := h3_vals
    rw [h2_22'] at hun
    simp only [tapeStepUnpackItems, unpackVals, RadixSpec.val, h2_13, h2_7,
      List.mem_cons, List.not_mem_nil, or_false] at hun
    have hst_div :
        ((((((u / B_s / B_s / B_s / (x.length + 1)) / (M.q + 1)) / atmBranchDepth M) /
          2 ^ atmBranchDepth M) % 3) = st.hf) :=
      Nat.mod_eq_of_lt hst.2.2.2.2.2.2.2.1
    refine ⟨hun _ (Or.inl rfl), hun _ (Or.inr (Or.inl rfl)), hun _ (Or.inr (Or.inr (Or.inl rfl))),
      hun _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hun _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      hun _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
      hun _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
      (hun _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).trans hst_div⟩
  obtain ⟨h3_14, h3_15, h3_16, h3_17, h3_18, h3_19, h3_20, h3_21⟩ := h3_unp
  have s4 := (wConstU_below 24 (rU 24) (by decide) 1 w ip r3).mono (fun _ h => h) le_rfl (max_le h3K (by omega))
  refine WRuns.seq_step s4 (S₂ := 11400 * (Pcap + 5) ^ 2 * (w.length + 2))
    (fun r4 ⟨h4_24, h4p⟩ h4K => ?_) (by nlinarith only [h1w, h1P])
  have hp4 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 24) h4p) hp3
  have hp4_22 := presBelow_mono (by decide : 22 ≤ 24) h4p
  have h4_21 : r4 (uL (rU 21)) = st.hf := (hp4_22 (rU 21) (by decide)).trans h3_21
  have h4_2 : r4 (uL (rU 2)) = u := (hp4 (rU 2) (by decide)).trans h2
  refine (wIfEqU_runs (rU 21) (rU 24) _ _ w ip r4
    (S_br := 11300 * (Pcap + 5) ^ 2 * (w.length + 2)) h4K
    (fun heq r5 hr5 h5K => by
      rw [h4_21, h4_24] at heq
      have hstp : tapeStepPure M x B_s u = (false, u, u) := by unfold tapeStepPure; simp [st, heq]
      have hp5 := presBelow_trans (presBelow_of_userPreserved 7 hr5) hp4
      exact (tapeHaltRetProg_runs x.length u w ip r5 rg hp5 ((hr5 (rU 2)).trans h4_2) hu.le h5K h1B h0 h6).mono
        (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ => ⟨by rw [o3, hstp]; simp, by rw [o4, hstp],
          by rw [o5, hstp], o0, o1'.trans h1, o2, o6⟩)
        (by nlinarith only [hB5_P2', h1P, h1w]) le_rfl)
    (fun hne1 r5 hr5 h5K => by
      rw [h4_21, h4_24] at hne1
      have hp5 := presBelow_trans (presBelow_of_userPreserved 7 hr5) hp4
      have hp5_22 := presBelow_trans (presBelow_of_userPreserved 22 hr5) hp4_22
      have h5_21 : r5 (uL (rU 21)) = st.hf := (hp5_22 (rU 21) (by decide)).trans h3_21
      have h5_2 : r5 (uL (rU 2)) = u := (hp5 (rU 2) (by decide)).trans h2
      have s6 := (wConstU_below 24 (rU 24) (by decide) 2 w ip r5).mono (fun _ h => h) le_rfl (max_le h5K (by omega))
      refine WRuns.seq_step s6 (S₂ := 11200 * (Pcap + 5) ^ 2 * (w.length + 2))
        (fun r6 ⟨h6_24, h6p⟩ h6K => ?_) (by nlinarith only [h1w, h1P])
      have hp6 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 24) h6p) hp5
      have hp6_22 := presBelow_trans (presBelow_mono (by decide : 22 ≤ 24) h6p) hp5_22
      have h6_21 : r6 (uL (rU 21)) = st.hf := (hp6_22 (rU 21) (by decide)).trans h3_21
      have h6_2 : r6 (uL (rU 2)) = u := (hp6 (rU 2) (by decide)).trans h2
      refine (wIfEqU_runs (rU 21) (rU 24) _ _ w ip r6
        (S_br := 11100 * (Pcap + 5) ^ 2 * (w.length + 2)) h6K
        (fun heq2 r7 hr7 h7K => by
          rw [h6_21, h6_24] at heq2
          have hstp : tapeStepPure M x B_s u = (false, u, u) := by unfold tapeStepPure; simp [st, heq2]
          have hp7 := presBelow_trans (presBelow_of_userPreserved 7 hr7) hp6
          exact (tapeHaltRetProg_runs x.length u w ip r7 rg hp7 ((hr7 (rU 2)).trans h6_2)
            hu.le h7K h1B h0 h6).mono
            (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ => ⟨by rw [o3, hstp]; simp,
              by rw [o4, hstp], by rw [o5, hstp], o0, o1'.trans h1, o2, o6⟩)
            (by nlinarith only [hB5_P2', h1P, h1w]) le_rfl)
        (fun hne2 r7 hr7 h7K => by
          rw [h6_21, h6_24] at hne2
          have hhf0 : st.hf = 0 := by have := hst.2.2.2.2.2.2.2.1; omega
          have hp7 := presBelow_trans (presBelow_of_userPreserved 7 hr7) hp6
          have hp7_22 := presBelow_trans (presBelow_of_userPreserved 22 hr7) hp6_22
          have h7_18 : r7 (uL (rU 18)) = st.q := (hp7_22 (rU 18) (by decide)).trans h3_18
          refine (wSwitchU_runs (rU 18) (M.q + 1) _ _ w ip r7
            (S_br := 11000 * (Pcap + 5) ^ 2 * (w.length + 2)) h7K (fun r8 hr8 h8K => by
              have hp8 := presBelow_trans (presBelow_of_userPreserved 7 hr8) hp7
              have hp8_22 := presBelow_trans (presBelow_of_userPreserved 22 hr8) hp7_22
              have h8q : r7 (uL (rU 18)) < M.q + 1 := by rw [h7_18]; exact hst.2.2.2.2.1
              have h8_18' : r8 (uL (rU 18)) = st.q := (hp8_22 (rU 18) (by decide)).trans h3_18
              simp only [h8q, ↓reduceIte]
              have hqr7 : (⟨r7 (uL (rU 18)), h8q⟩ : Fin (M.q + 1)) = ⟨st.q, hst.2.2.2.2.1⟩ := by
                ext; exact h7_18
              simp only [h8q, ↓reduceDIte, hqr7]
              have runActive : ∀ (isUniv : Bool)
                  (hm_eq : M.tm.mode ⟨st.q, hst.2.2.2.2.1⟩ = if isUniv then .univ else .exist),
                  WRuns (tapeActiveQProg M isUniv) w ip r8 true ip
                    (fun r' =>
                      (r' (uL (rU 3)) = 0 ↔ (tapeStepPure M x B_s u).1 = true) ∧
                      r' (uL (rU 4)) = (tapeStepPure M x B_s u).2.1 ∧
                      r' (uL (rU 5)) = (tapeStepPure M x B_s u).2.2 ∧
                      r' (uL (rU 0)) = x.length ∧ r' (uL (rU 1)) = ip ∧
                      r' (uL (rU 2)) = u ∧ r' (uL (rU 6)) = B)
                    (11000 * (Pcap + 5) ^ 2 * (w.length + 2)) K := fun isUniv hm_eq => by
                have h8_7 : r8 (uL (rU 7)) = x.length + 1 := (hp8_22 (rU 7) (by decide)).trans h3_7
                have h8_13 : r8 (uL (rU 13)) = B_s := (hp8_22 (rU 13) (by decide)).trans h3_13
                have h8_14 : r8 (uL (rU 14)) = st.r := (hp8_22 (rU 14) (by decide)).trans h3_14
                have h8_15 : r8 (uL (rU 15)) = st.l := (hp8_22 (rU 15) (by decide)).trans h3_15
                have h8_16 : r8 (uL (rU 16)) = st.wh := (hp8_22 (rU 16) (by decide)).trans h3_16
                have h8_17 : r8 (uL (rU 17)) = st.ih := (hp8_22 (rU 17) (by decide)).trans h3_17
                have h8_19 : r8 (uL (rU 19)) = st.ph := (hp8_22 (rU 19) (by decide)).trans h3_19
                have h8_20 : r8 (uL (rU 20)) = st.b := (hp8_22 (rU 20) (by decide)).trans h3_20
                have h8_21 : r8 (uL (rU 21)) = st.hf := (hp8_22 (rU 21) (by decide)).trans h3_21
                have sa1 := wAddConstU_runs 24 (rU 24) (rU 19) (rU 25) (by decide) (by decide)
                  (rU_ne (by decide)) 1 w ip r8 h8K (by omega)
                  (by rw [h8_19]; have := hst.2.2.2.2.2.1; omega)
                refine WRuns.seq_step sa1 (S₂ := 10500 * (Pcap + 5) ^ 2 * (w.length + 2))
                  (fun ra1 ⟨ha1_24, ha1p⟩ ha1K => ?_)
                  (by
                    rw [h8_19]
                    have hph_B : st.ph ≤ B := le_trans (LT.lt.le hst.2.2.2.2.2.1) hDB
                    nlinarith only [hph_B, hB5_P2, h1w, h1P])
                have hpa1 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 24) ha1p) hp8
                have hpa1_22 := presBelow_trans (presBelow_mono (by decide : 22 ≤ 24) ha1p) hp8_22
                have ha1_24' : ra1 (uL (rU 24)) = st.ph + 1 := by rw [ha1_24, h8_19]
                have sa2 := (wConstU_below 25 (rU 25) (by decide) (atmBranchDepth M) w ip ra1).mono
                  (fun _ h => h) le_rfl (max_le ha1K (by omega))
                refine WRuns.seq_step sa2 (S₂ := 10300 * (Pcap + 5) ^ 2 * (w.length + 2))
                  (fun ra2 ⟨ha2_25, ha2p⟩ ha2K => ?_)
                  (by nlinarith only [hDB, hB5_P2, h1w, h1P])
                have hpa2 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 25) ha2p) hpa1
                have hpa2_22 := presBelow_trans (presBelow_mono (by decide : 22 ≤ 25) ha2p) hpa1_22
                have ha2_24 : ra2 (uL (rU 24)) = st.ph + 1 := (ha2p (rU 24) (by decide)).trans ha1_24'
                refine (wIfLtU_runs (rU 24) (rU 25) _ _ w ip ra2
                  (S_br := 10200 * (Pcap + 5) ^ 2 * (w.length + 2)) ha2K
                  (fun hlt ra3 hra3 ha3K => by
                    rw [ha2_24, ha2_25] at hlt
                    have hph_ne : st.ph + 1 ≠ atmBranchDepth M := by omega
                    have hpa3 := presBelow_trans (presBelow_of_userPreserved 7 hra3) hpa2
                    have hpa3_22 := presBelow_trans (presBelow_of_userPreserved 22 hra3) hpa2_22
                    have hstp : tapeStepPure M x B_s u = (isUniv,
                        tapePackState M x.length B_s st.r st.l st.wh st.ih st.q (st.ph + 1)
                          ((2 * st.b) % 2 ^ atmBranchDepth M) 0,
                        tapePackState M x.length B_s st.r st.l st.wh st.ih st.q (st.ph + 1)
                          ((2 * st.b + 1) % 2 ^ atmBranchDepth M) 0) := by
                      unfold tapeStepPure
                      simp [st, hhf0, hst.2.2.2.2.1, hm_eq, hph_ne]; cases isUniv <;> rfl
                    exact (tapeBranchNonLeafProg_runs M isUniv x.length S_eff u st w ip ra3 rg hpa3
                      h0 h2 h6 ((hpa3_22 (rU 7) (by decide)).trans h3_7)
                      ((hpa3_22 (rU 13) (by decide)).trans h3_13)
                      ((hpa3_22 (rU 14) (by decide)).trans h3_14)
                      ((hpa3_22 (rU 15) (by decide)).trans h3_15)
                      ((hpa3_22 (rU 16) (by decide)).trans h3_16)
                      ((hpa3_22 (rU 17) (by decide)).trans h3_17)
                      ((hpa3_22 (rU 18) (by decide)).trans h3_18)
                      ((hpa3_22 (rU 19) (by decide)).trans h3_19)
                      ((hpa3_22 (rU 20) (by decide)).trans h3_20)
                      ((hpa3_22 (rU 21) (by decide)).trans h3_21)
                      hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1 hlt
                      hst.2.2.2.2.2.2.1 hhf0 ha3K hPK).mono
                      (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
                        ⟨by rw [o3, hstp]; cases isUniv <;> simp,
                         by rw [o4, hstp], by rw [o5, hstp], o0, o1'.trans h1, o2, o6⟩)
                      (by have hBP2' : (atmSizeCoeff M *
                            ((x.length + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3) + 5) ^ 2 ≤
                            (Pcap + 5) ^ 2 := hBP2
                          nlinarith only [hBP2', h1w]) le_rfl)
                  (fun hge ra3 hra3 ha3K => by
                    rw [ha2_24, ha2_25] at hge
                    have hph_eq : st.ph + 1 = atmBranchDepth M := by have := hst.2.2.2.2.2.1; omega
                    have hpa3 := presBelow_trans (presBelow_of_userPreserved 7 hra3) hpa2
                    have hpa3_22 := presBelow_trans (presBelow_of_userPreserved 22 hra3) hpa2_22
                    have hstp : tapeStepPure M x B_s u = (isUniv,
                        tapeApplyAction M x.length B_s st.r st.l st.wh st.ih (2 ^ atmSymExp M)
                          (tapeChildParams M st.q (optBoolCode x[st.ih]?)
                            (swapNat M.tm.blank.val (st.r % 2 ^ atmSymExp M))
                            ((2 * st.b) % 2 ^ atmBranchDepth M)),
                        tapeApplyAction M x.length B_s st.r st.l st.wh st.ih (2 ^ atmSymExp M)
                          (tapeChildParams M st.q (optBoolCode x[st.ih]?)
                            (swapNat M.tm.blank.val (st.r % 2 ^ atmSymExp M))
                            ((2 * st.b + 1) % 2 ^ atmBranchDepth M))) := by
                      unfold tapeStepPure
                      simp [st, hhf0, hst.2.2.2.2.1, hm_eq, hph_eq]; cases isUniv <;> rfl
                    exact (tapeBranchLeafProg_runs M isUniv x tail ip u st ra3 rg hpa3 hip_le
                      h0 h1 h2 h6 ((hpa3_22 (rU 7) (by decide)).trans h3_7)
                      ((hpa3_22 (rU 13) (by decide)).trans h3_13)
                      ((hpa3_22 (rU 14) (by decide)).trans h3_14)
                      ((hpa3_22 (rU 15) (by decide)).trans h3_15)
                      ((hpa3_22 (rU 16) (by decide)).trans h3_16)
                      ((hpa3_22 (rU 17) (by decide)).trans h3_17)
                      ((hpa3_22 (rU 18) (by decide)).trans h3_18)
                      ((hpa3_22 (rU 20) (by decide)).trans h3_20)
                      hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1 hst.2.2.2.2.2.2.1
                      ha3K hxK hPK).mono
                      (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
                        ⟨by rw [o3, hstp]; cases isUniv <;> simp,
                         by rw [o4, hstp], by rw [o5, hstp], o0, o1', o2, o6⟩)
                      (by have hB4P' : 4 * (atmSizeCoeff M * ((x.length + 1) *
                            (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3) + 5) ^ 2 ≤ (Pcap + 5) ^ 2 := hB4P
                          nlinarith only [hB4P', h1w]) le_rfl)).mono
                  (fun _ h => h)
                  (by rw [ha2_24, ha2_25]; have hph_lt := hst.2.2.2.2.2.1
                      have hph_B : st.ph ≤ B := le_trans hph_lt.le hDB
                      nlinarith only [hph_B, hDB, hB5_P2, h1w, h1P]) le_rfl
              cases hm_mode : M.tm.mode ⟨st.q, hst.2.2.2.2.1⟩
              · exact runActive false hm_mode
              · exact runActive true hm_mode
              · have hstp : tapeStepPure M x B_s u = (false, u, u) := by
                  unfold tapeStepPure; simp [st, hhf0, hst.2.2.2.2.1, hm_mode]
                exact (tapeHaltRetProg_runs x.length u w ip r8 rg hp8 ((hr8 (rU 2)).trans ((hr7 (rU 2)).trans h6_2))
                  hu.le h8K h1B h0 h6).mono
                  (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
                    ⟨by rw [o3, hstp]; simp, by rw [o4, hstp], by rw [o5, hstp], o0, o1'.trans h1, o2, o6⟩)
                  (by nlinarith only [hB5_P2', h1P, h1w]) le_rfl
              · have hstp : tapeStepPure M x B_s u = (false, u, u) := by
                  unfold tapeStepPure; simp [st, hhf0, hst.2.2.2.2.1, hm_mode]
                exact (tapeHaltRetProg_runs x.length u w ip r8 rg hp8 ((hr8 (rU 2)).trans ((hr7 (rU 2)).trans h6_2))
                  hu.le h8K h1B h0 h6).mono
                  (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
                    ⟨by rw [o3, hstp]; simp, by rw [o4, hstp], by rw [o5, hstp], o0, o1'.trans h1, o2, o6⟩)
                  (by nlinarith only [hB5_P2', h1P, h1w]) le_rfl)).mono
            (fun _ h => h)
            (by rw [h7_18]; have := hst.2.2.2.2.1; nlinarith only [this, hqB, hB5_P2, h1w, h1P]) le_rfl)).mono
        (fun _ h => h) (by rw [h6_21, h6_24]; nlinarith only [hst.2.2.2.2.2.2.2.1, h1w, h1P]) le_rfl)).mono
    (fun _ h => h) (by rw [h4_21, h4_24]; nlinarith only [hst.2.2.2.2.2.2.2.1, h1w, h1P]) le_rfl

private noncomputable def tapeSizeExpr (M : ClockedTapeATM) (sExpr : ParamExpr) : ParamExpr :=
  atispSizeExpr (atmSizeCoeff M) (atmSymExp M) 3 sExpr

private noncomputable def tapeDepthExpr (M : ClockedTapeATM) (tExpr : ParamExpr) : ParamExpr :=
  .mul (.const (atmBranchDepth M)) tExpr

/-- Canonical `UniformGridSpec` compiling `M : ClockedTapeATM` with time/space expressions
`tExpr` and `sExpr`. -/
noncomputable def tapeATMGridSpec (M : ClockedTapeATM) (tExpr sExpr : ParamExpr) :
    UniformGridSpec where
  auxRegs := tapeAuxRegs
  sizeExpr := tapeSizeExpr M sExpr
  depthExpr := tapeDepthExpr M tExpr
  startProg := tapeStartProg M
  leafProg := tapeLeafProg M
  stepProg := tapeStepProg M

private noncomputable def tapeSubSteps (M : ClockedTapeATM) (sExpr : ParamExpr) (n : ℕ) : ℕ :=
  let B := atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval n))) ^ 3)
  15000 * (2 * B + 25) ^ 2

private noncomputable def tapeSubPeak (M : ClockedTapeATM) (sExpr : ParamExpr) (n : ℕ) : ℕ :=
  let B := atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval n))) ^ 3)
  2 * B + 50

/-- Semantic validity certificate for `tapeATMGridSpec M tExpr sExpr` when
`M.DecidesInATISP tExpr.eval sExpr.eval L`. -/
theorem tapeATMGridSpec_valid (M : ClockedTapeATM) (tExpr sExpr : ParamExpr)
    {L : Word → Bool} (hM : M.DecidesInATISP tExpr.eval sExpr.eval L) :
    (tapeATMGridSpec M tExpr sExpr).Valid L
      (fun x => tapeATMGrid M (tExpr.eval x.length) (sExpr.eval x.length) x)
      (tapeSubSteps M sExpr) (tapeSubPeak M sExpr) where
  start_wf := tapeStartProg_wf M
  leaf_wf := tapeLeafProg_wf M
  step_wf := tapeStepProg_wf M
  start_nhs := tapeStartProg_nhs M
  leaf_nhs := tapeLeafProg_nhs M
  step_nhs := tapeStepProg_nhs M
  size_pos n := (tapeStride_bounds M n (sExpr.eval n)).2.1
  time_eq _ := rfl
  accepts_eq x := by
    obtain ⟨hH, hSp, hEv⟩ := hM x
    have hSp' : (M.tm.toATM x).SpaceBound TCfg.size (max 1 (sExpr.eval x.length)) M.tm.init :=
      fun k d hr => le_trans (hSp k d hr) (le_max_right _ _)
    have h0_left : leftNatOf M M.tm.init = 0 := rfl
    have h0_right : rightNatOf M (max 1 (sExpr.eval x.length)) M.tm.init = 0 := by
      unfold rightNatOf
      suffices h : ∀ k j,
          tapePowVal (fun i => tapeCell M M.tm.init (j + i)) (2 ^ atmSymExp M) k = 0 from h _ _
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro j
        have hc0 : tapeCell M M.tm.init j = 0 := by
          simp [tapeCell, TapeATM.init, swapNat]
        rw [tapePowVal_succ, Nat.add_zero j, hc0, Nat.zero_add]
        have hcong : tapePowVal (fun j_1 => tapeCell M M.tm.init (j + (j_1 + 1))) (2 ^ atmSymExp M) k =
            tapePowVal (fun i => tapeCell M M.tm.init (j + 1 + i)) (2 ^ atmSymExp M) k :=
          tapePowVal_congr fun i _ => by rw [Nat.add_assoc, Nat.add_comm i 1]
        rw [hcong, ih (j + 1), Nat.mul_zero]
    have hInit : (tapeATMGrid M (tExpr.eval x.length) (sExpr.eval x.length) x).startCfg =
        fun _ => ⟨tapePackState M x.length (2 ^ (atmSymExp M * max 1 (sExpr.eval x.length)))
          (rightNatOf M (max 1 (sExpr.eval x.length)) M.tm.init)
          (leftNatOf M M.tm.init) M.tm.init.whead M.tm.init.ihead M.tm.init.state.val 0 0 0,
          tapePackState_lt M
            (rightNatOf_lt M _ M.tm.init (hSp' 0 M.tm.init (.refl _)))
            (leftNatOf_lt M _ M.tm.init (hSp' 0 M.tm.init (.refl _)))
            (whead_lt_B_s M (S := max 1 (sExpr.eval x.length)) (w := M.tm.init.whead)
              (by have hc0 := hSp' 0 M.tm.init (.refl _); unfold TCfg.size at hc0; omega))
            (Nat.succ_pos _) M.tm.init.state.isLt (atmBranchDepth_pos M)
            (Nat.two_pow_pos _) (by decide)⟩ := by
      funext _; ext; simp only [tapeATMGrid]; rw [h0_left, h0_right]; simp [TapeATM.init]
    have hEq := tapeATMGrid_eval_eq M (tExpr.eval x.length) (sExpr.eval x.length) x hSp'
      (tExpr.eval x.length) 0 M.tm.init (.refl _) (by simp [TapeATM.init]) hH
    change (tapeATMGrid M (tExpr.eval x.length) (sExpr.eval x.length) x).eval
      (atmBranchDepth M * tExpr.eval x.length) _ = L x
    rw [hInit, hEq, hEv]
  start_runs x tail ip rg _ h0 h1 h6 := by
    have hsz : (tapeATMGridSpec M tExpr sExpr).sizeExpr.eval x.length =
        atmSizeCoeff M * ((x.length + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval x.length))) ^ 3) :=
      (atispSizeExpr_bounds (C_M := atmSizeCoeff M)
        (by have := atmSizeCoeff_pos M; omega) (atmSymExp_pos M) (by decide)
        sExpr x.length).1
    rw [hsz] at h6
    have h1w : 1 ≤ (encInputPrefix x ++ tail).length + 2 := by omega
    set B := atmSizeCoeff M * ((x.length + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval x.length))) ^ 3)
    have h1s : 1 ≤ (B + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hStepB : 400 * (B + 5) ^ 2 ≤
        15000 * (2 * B + 25) ^ 2 * ((encInputPrefix x ++ tail).length + 2) := by
      have : (B + 5) ^ 2 ≤ (2 * B + 25) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith only [this, h1w, h1s]
    have hPeakB : B + 20 ≤ tapeSubPeak M sExpr x.length + 2 * x.length + 2 := by
      dsimp only [tapeSubPeak, B]; omega
    exact (tapeStartProg_runs M x.length (sExpr.eval x.length) _ ip rg h0 h6).mono
      (fun r' ⟨o3, o0, o1, o6⟩ =>
        ⟨by change r' (uL (rU 3)) =
                ((tapeATMGrid M (tExpr.eval x.length) (sExpr.eval x.length) x).startCfg 0).val
            rw [o3]; simp only [tapeATMGrid, tapePackState]; ring,
         o0, o1.trans h1, o6.trans hsz.symm⟩)
      hStepB (max_le (le_max_left _ _) (le_trans hPeakB (le_max_right _ _)))
  leaf_runs x tail ip u hu rg _ h0 h1 h2 h6 := by
    have hsz : (tapeATMGridSpec M tExpr sExpr).sizeExpr.eval x.length =
        atmSizeCoeff M * ((x.length + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval x.length))) ^ 3) :=
      (atispSizeExpr_bounds (C_M := atmSizeCoeff M)
        (by have := atmSizeCoeff_pos M; omega) (atmSymExp_pos M) (by decide)
        sExpr x.length).1
    rw [hsz] at hu h6
    have h1w : 1 ≤ (encInputPrefix x ++ tail).length + 2 := by omega
    set B := atmSizeCoeff M * ((x.length + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval x.length))) ^ 3)
    have h1s : 1 ≤ (B + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hStepB : 600 * (B + 5) ^ 2 ≤ tapeSubSteps M sExpr x.length * ((encInputPrefix x ++ tail).length + 2) := by
      have hsq : (B + 5) ^ 2 ≤ (2 * B + 25) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hsub : 15000 * (2 * B + 25) ^ 2 = tapeSubSteps M sExpr x.length := rfl
      rw [← hsub]
      nlinarith only [hsq, h1w, h1s]
    have hPeakB : B + 20 ≤ tapeSubPeak M sExpr x.length + 2 * x.length + 2 := by
      dsimp only [tapeSubPeak, B]; omega
    exact (tapeLeafProg_runs M x.length (sExpr.eval x.length) u _ ip rg hu h0 h2 h6).mono
      (fun r' ⟨o3, o0, o1, o2, o6⟩ => ⟨o3, o0, o1.trans h1, o2, o6.trans hsz.symm⟩)
      hStepB (max_le (le_max_left _ _) (le_trans hPeakB (le_max_right _ _)))
  step_runs x tail ip u hu rg hip h0 h1 h2 h6 := by
    have hsz : (tapeATMGridSpec M tExpr sExpr).sizeExpr.eval x.length =
        atmSizeCoeff M * ((x.length + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval x.length))) ^ 3) :=
      (atispSizeExpr_bounds (C_M := atmSizeCoeff M)
        (by have := atmSizeCoeff_pos M; omega) (atmSymExp_pos M) (by decide) sExpr x.length).1
    rw [hsz] at hu h6
    have hst_eq : 15000 * (2 * atmSizeCoeff M * ((x.length + 1) *
        (2 ^ (atmSymExp M * max 1 (sExpr.eval x.length))) ^ 3) + 25) ^ 2 =
        tapeSubSteps M sExpr x.length := by
      dsimp only [tapeSubSteps]; ring_nf
    exact (tapeStepProg_runs M (sExpr.eval x.length) x tail ip u hu rg hip h0 h1 h2 h6).mono
      (fun r' ⟨o3, o4, o5, o0, o1, o2, o6⟩ =>
        ⟨fun _ =>
          ⟨by change r' (uL (rU 3)) = 0 ↔
                  ((tapeATMGrid M (tExpr.eval x.length) (sExpr.eval x.length) x).mode 0 fun _ => ⟨u, hu⟩) =
                    .forallMode
              simpa [tapeATMGrid] using o3,
           by change r' (uL (rU 4)) =
                  ((tapeATMGrid M (tExpr.eval x.length) (sExpr.eval x.length) x).leftNext 0 (fun _ => ⟨u, hu⟩) 0).val
              simpa [tapeATMGrid] using o4,
           by change r' (uL (rU 5)) =
                  ((tapeATMGrid M (tExpr.eval x.length) (sExpr.eval x.length) x).rightNext 0 (fun _ => ⟨u, hu⟩) 0).val
              simpa [tapeATMGrid] using o5⟩,
         o0, o1, o2, o6.trans hsz.symm⟩)
      (by
        dsimp only [tapeSubSteps]
        exact le_rfl)
      (by
        dsimp only [tapeSubPeak]
        exact le_rfl)

private theorem tapeATMGrid_atisp_bounds (M : ClockedTapeATM) (tExpr sExpr : ParamExpr) :
    let D_exp := 3 * atmSymExp M
    let C_sz := 1200 * (atmSizeCoeff M + 2) * 5
    let C_0 := max C_sz (15000 * (2 * atmSizeCoeff M + 25) ^ 2)
    let D_T := 30 * (atmBranchDepth M + 4)
    1 ≤ C_0 ∧ 1 ≤ D_exp ∧ 1 ≤ D_T ∧
    (∀ n, (tapeDepthExpr M tExpr).eval n ≤ D_T * (tExpr.eval n + 1)) ∧
    (∀ n, (tapeDepthExpr M tExpr).peakBound n ≤ D_T * (tExpr.peakBound n + tExpr.eval n + n + 4)) ∧
    (∀ n, (tapeDepthExpr M tExpr).stepBound n ≤ D_T * (tExpr.stepBound n + tExpr.eval n + n + 4)) ∧
    (∀ n, (tapeSizeExpr M sExpr).eval n ≤ C_0 * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1))) ∧
    (∀ n, (tapeSizeExpr M sExpr).peakBound n ≤
      C_0 * (sExpr.peakBound n + (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)))) ∧
    (∀ n, (tapeSizeExpr M sExpr).stepBound n ≤
      C_0 * (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1)))) ∧
    (∀ n, tapeSubPeak M sExpr n ≤ C_0 * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1))) ∧
    (∀ n, tapeSubSteps M sExpr n ≤ C_0 * (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) := by
  intro D_exp C_sz C_0 D_T
  have hBnd : ∀ n,
      (tapeSizeExpr M sExpr).eval n ≤ C_sz * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)) ∧
      (tapeSizeExpr M sExpr).peakBound n ≤
        C_sz * (sExpr.peakBound n + (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1))) ∧
      (tapeSizeExpr M sExpr).stepBound n ≤
        C_sz * (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) := fun n => by
    have hb := atispSizeExpr_bounds (C_M := atmSizeCoeff M)
      (by have := atmSizeCoeff_pos M; omega) (atmSymExp_pos M) (by decide : 1 ≤ 3) sExpr n
    have hCs : atmSizeCoeff M ≤ C_sz := by dsimp [C_sz]; have := atmSizeCoeff_pos M; omega
    have hCpk : 40 * (atmSizeCoeff M + 2) * (3 + 2) ≤ C_sz := by dsimp [C_sz]; omega
    have hCst : 1200 * (atmSizeCoeff M + 2) * (3 + 2) ≤ C_sz := by dsimp [C_sz]; omega
    exact ⟨le_trans hb.2.1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCs)),
      le_trans hb.2.2.1 (Nat.mul_le_mul_right _ hCpk),
      le_trans hb.2.2.2 (Nat.mul_le_mul_right _ hCst)⟩
  have hSzC : ∀ n,
      atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval n))) ^ 3) ≤
        atmSizeCoeff M * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)) := fun n => by
    have h1 := (atispSizeExpr_bounds (C_M := atmSizeCoeff M)
      (by have := atmSizeCoeff_pos M; omega) (atmSymExp_pos M) (by decide : 1 ≤ 3) sExpr n).1
    have h2 := (atispSizeExpr_bounds (C_M := atmSizeCoeff M)
      (by have := atmSizeCoeff_pos M; omega) (atmSymExp_pos M) (by decide : 1 ≤ 3) sExpr n).2.1
    dsimp [atispSizeExpr, ParamExpr.eval, atispPowExpr] at h1 h2; rw [← h1]; exact h2
  have hSub_pk : ∀ n, tapeSubPeak M sExpr n ≤ C_0 * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)) := fun n => by
    have hP : 1 ≤ (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)) :=
      Nat.mul_pos (by omega) Nat.one_le_two_pow
    have hC : 2 * atmSizeCoeff M + 50 ≤ C_0 := by
      dsimp [C_0, C_sz]; have := atmSizeCoeff_pos M; omega
    have hb := hSzC n
    dsimp [tapeSubPeak]
    nlinarith only [hb, hP, hC]
  have hSub_st : ∀ n,
      tapeSubSteps M sExpr n ≤ C_0 * (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1)) := fun n => by
    have hb := hSzC n
    have hP2 : 1 ≤ (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)) :=
      Nat.mul_pos (by omega) Nat.one_le_two_pow
    have hcm := atmSizeCoeff_pos M
    have hlin : 2 * (atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval n))) ^ 3)) + 25 ≤
        (2 * atmSizeCoeff M + 25) * ((n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1))) := by
      nlinarith only [hb, hP2]
    have hsq := Nat.pow_le_pow_left hlin 2
    have hsq_eq : ((2 * atmSizeCoeff M + 25) * ((n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)))) ^ 2 =
        (2 * atmSizeCoeff M + 25) ^ 2 * ((n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) := by
      rw [mul_pow, mul_pow, ← pow_mul]; ring
    have hC : 15000 * (2 * atmSizeCoeff M + 25) ^ 2 ≤ C_0 := le_max_right _ _
    dsimp [tapeSubSteps]
    calc 15000 * (2 * (atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval n))) ^ 3)) + 25) ^ 2
        ≤ 15000 * ((2 * atmSizeCoeff M + 25) ^ 2 *
          ((n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1)))) := Nat.mul_le_mul_left _ (hsq_eq ▸ hsq)
      _ = (15000 * (2 * atmSizeCoeff M + 25) ^ 2) * (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1)) := by
          ring
      _ ≤ C_0 * (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)
  have hT_ev : ∀ n, (tapeDepthExpr M tExpr).eval n ≤ D_T * (tExpr.eval n + 1) := fun n => by
    have hdt : atmBranchDepth M ≤ D_T := by dsimp [D_T]; omega
    change atmBranchDepth M * tExpr.eval n ≤ D_T * (tExpr.eval n + 1)
    nlinarith only [hdt]
  have hT_pk : ∀ n, (tapeDepthExpr M tExpr).peakBound n ≤
      D_T * (tExpr.peakBound n + tExpr.eval n + n + 4) := fun n =>
    le_trans (mulConstExpr_bounds (atmBranchDepth M) tExpr n).2.1
      (Nat.mul_le_mul_right _ (by dsimp [D_T]; omega))
  have hT_st : ∀ n, (tapeDepthExpr M tExpr).stepBound n ≤
      D_T * (tExpr.stepBound n + tExpr.eval n + n + 4) := fun n =>
    (mulConstExpr_bounds (atmBranchDepth M) tExpr n).2.2
  refine ⟨by dsimp [C_0, C_sz]; omega, by dsimp [D_exp]; have := atmSymExp_pos M; omega,
    by dsimp [D_T]; omega, hT_ev, hT_pk, hT_st,
    fun n => le_trans (hBnd n).1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))),
    fun n => le_trans (hBnd n).2.1 (Nat.mul_le_mul_right _ (le_max_left _ _)),
    fun n => le_trans (hBnd n).2.2 (Nat.mul_le_mul_right _ (le_max_left _ _)),
    hSub_pk, hSub_st⟩

/-- **Clocked Fortnow–Lund (`1993`) `ATISP` to Public-Coin `IP` Simulation
(`clocked_fl93_atisp_to_ip`):**
Any language decided by a single uniform finite `ClockedTapeATM` in alternating time
`tExpr.eval |x|` and work-tape space `sExpr.eval |x|` belongs to perfect-completeness
`InClockedPublicCoinIP_Perfect`. -/
theorem clocked_fl93_atisp_to_ip (tExpr sExpr : ParamExpr) {L : Word → Bool}
    (h : InClockedATISP tExpr.eval sExpr.eval L) :
    ∃ c d : ℕ,
      InClockedPublicCoinIP_Perfect
        (fun n => c * (tExpr.stepBound n + sExpr.stepBound n +
          tExpr.peakBound n + sExpr.peakBound n + 2) ^ 5 *
          (n + 2) ^ 13 * (tExpr.eval n + 1) ^ 16 * 2 ^ (d * (sExpr.eval n + 1)))
        (fun n => c * (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) +
          Nat.clog 2 (tExpr.peakBound n + sExpr.peakBound n + 2) + Nat.clog 2 (n + 2) + 1))
        (fun n => c * (tExpr.eval n + 1))
        (fun n => c * (n + 2) * 2 ^ (d * (sExpr.eval n + 1)) *
          (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) + Nat.clog 2 (n + 2) + 1))
        (fun n => c * (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) + Nat.clog 2 (n + 2) + 1)) L := by
  obtain ⟨M, hM⟩ := h
  have hb := tapeATMGrid_atisp_bounds M tExpr sExpr
  exact uniformGridSpec_atisp_ip (tapeATMGridSpec M tExpr sExpr)
    (tapeATMGridSpec_valid M tExpr sExpr hM) tExpr sExpr
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
    hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1
    hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2

private theorem tapeATMGrid_nc_bounds (M : ClockedTapeATM) (k c : ℕ) :
    let tExpr := ParamExpr.mul (.const c) (.powE logLenExpr (.const k))
    let sExpr := ParamExpr.mul (.const c) logLenExpr
    let C_p := 2 ^ (3 * atmSymExp M) * 4 ^ (3 * atmSymExp M * c)
    let C_B := 1200 * (atmSizeCoeff M + 2) * 5 * (c + 50 * c + 1200 + 2) * C_p ^ 2 +
      15000 * (2 * atmSizeCoeff M + 25) ^ 2 * C_p ^ 2
    let D_B := 2 * (3 * atmSymExp M * c) + 4
    let C_T := atmBranchDepth M * c + 1
    let C_T2 := 30 * (atmBranchDepth M + 4) * (100 * c + 200 * (k + 1) + 1500 + c + 10 + 10)
    1 ≤ C_B ∧ 1 ≤ C_T ∧
    (∀ n, (tapeDepthExpr M tExpr).eval n ≤ C_T * (logLen n) ^ k) ∧
    (∀ n, (tapeSizeExpr M sExpr).eval n ≤ C_B * (n + 2) ^ D_B) ∧
    (∀ n, (tapeSizeExpr M sExpr).peakBound n ≤ C_B * (n + 2) ^ D_B) ∧
    (∀ n, (tapeSizeExpr M sExpr).stepBound n ≤ C_B * (n + 2) ^ D_B) ∧
    (∀ n, (tapeDepthExpr M tExpr).peakBound n ≤ C_T2 * (n + 2) ^ (k + 2)) ∧
    (∀ n, (tapeDepthExpr M tExpr).stepBound n ≤ C_T2 * (n + 2) ^ (k + 2)) ∧
    (∀ n, tapeSubSteps M sExpr n ≤ C_B * (n + 2) ^ D_B) ∧
    (∀ n, tapeSubPeak M sExpr n ≤ C_B * (n + 2) ^ D_B) := by
  intro tExpr sExpr C_p C_B D_B C_T C_T2
  have h2pow : ∀ n, 2 ^ (3 * atmSymExp M * (c * logLen n + 1)) ≤
      2 ^ (3 * atmSymExp M) * 4 ^ (3 * atmSymExp M * c) * (n + 2) ^ (3 * atmSymExp M * c) := fun n => by
    have hadd : 3 * atmSymExp M * (c * logLen n + 1) =
        3 * atmSymExp M + logLen n * (3 * atmSymExp M * c) := by ring
    rw [hadd, pow_add, pow_mul 2 (logLen n)]
    have hp := Nat.pow_le_pow_left (two_pow_logLen_le n) (3 * atmSymExp M * c)
    rw [mul_pow] at hp
    exact le_trans (Nat.mul_le_mul_left _ hp) (le_of_eq (by ring))
  have hP_pos : ∀ n, 1 ≤ (n + 2) ^ D_B := fun n => Nat.one_le_pow _ _ (by omega)
  have hP2 : ∀ {n E : ℕ}, E ≤ D_B → (n + 2) ^ E ≤ (n + 2) ^ D_B :=
    fun hE => Nat.pow_le_pow_right (by omega) hE
  have hBndSz : ∀ n,
      (tapeSizeExpr M sExpr).eval n ≤ C_B * (n + 2) ^ D_B ∧
      (tapeSizeExpr M sExpr).peakBound n ≤ C_B * (n + 2) ^ D_B ∧
      (tapeSizeExpr M sExpr).stepBound n ≤ C_B * (n + 2) ^ D_B ∧
      tapeSubPeak M sExpr n ≤ C_B * (n + 2) ^ D_B ∧
      tapeSubSteps M sExpr n ≤ C_B * (n + 2) ^ D_B := fun n => by
    have hb := atispSizeExpr_bounds (C_M := atmSizeCoeff M)
      (by have := atmSizeCoeff_pos M; omega) (atmSymExp_pos M) (by decide : 1 ≤ 3) sExpr n
    obtain ⟨_, hs_pk, hs_st⟩ := mul_logLenExpr_bounds c n
    have h1Cp : 1 ≤ C_p := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ 4 (by decide))
    have hP_le : 2 ^ (3 * atmSymExp M * (c * logLen n + 1)) ≤ C_p * (n + 2) ^ (3 * atmSymExp M * c) :=
      h2pow n
    have hP2_le : 2 ^ (2 * (3 * atmSymExp M) * (c * logLen n + 1)) ≤
        C_p ^ 2 * (n + 2) ^ (2 * (3 * atmSymExp M * c)) := by
      rw [show 2 * (3 * atmSymExp M) * (c * logLen n + 1) =
          3 * atmSymExp M * (c * logLen n + 1) * 2 by ring, pow_mul]
      exact le_trans (Nat.pow_le_pow_left hP_le 2) (by rw [mul_pow, ← pow_mul, mul_comm (3 * atmSymExp M * c) 2])
    have hDB1 : 3 * atmSymExp M * c + 1 ≤ D_B := by dsimp [D_B]; omega
    have hn2_D : (n + 2) ^ 2 * (n + 2) ^ (2 * (3 * atmSymExp M * c)) ≤ (n + 2) ^ D_B := by
      rw [← pow_add]; exact hP2 (n := n) (E := 2 + 2 * (3 * atmSymExp M * c)) (by dsimp [D_B]; omega)
    have hn1_D : (n + 2) * (n + 2) ^ (3 * atmSymExp M * c) ≤ (n + 2) ^ D_B := by
      rw [← pow_succ']; exact hP2 (n := n) (E := 3 * atmSymExp M * c + 1) hDB1
    have hCp2 : C_p ≤ C_p ^ 2 := Nat.le_self_pow (by decide) _
    have hCsz1 : 1200 * (atmSizeCoeff M + 2) * 5 * (c + 50 * c + 1200 + 2) * C_p ≤ C_B := by
      dsimp [C_B]
      have hsub : 1200 * (atmSizeCoeff M + 2) * 5 * (c + 50 * c + 1200 + 2) * C_p ≤
          1200 * (atmSizeCoeff M + 2) * 5 * (c + 50 * c + 1200 + 2) * C_p ^ 2 :=
        Nat.mul_le_mul_left _ hCp2
      exact le_trans hsub (Nat.le_add_right _ _)
    have hCsz2 : 1200 * (atmSizeCoeff M + 2) * 5 * (c + 50 * c + 1200 + 2) * C_p ^ 2 ≤ C_B := by
      dsimp [C_B]; exact Nat.le_add_right _ _
    have hev : (tapeSizeExpr M sExpr).eval n ≤ C_B * (n + 2) ^ D_B := by
      have h1 := hb.2.1; dsimp [sExpr] at h1
      have hm : atmSizeCoeff M * (n + 2) * 2 ^ (3 * atmSymExp M * (c * logLen n + 1)) ≤
          atmSizeCoeff M * C_p * ((n + 2) * (n + 2) ^ (3 * atmSymExp M * c)) := by
        calc atmSizeCoeff M * (n + 2) * 2 ^ (3 * atmSymExp M * (c * logLen n + 1))
            ≤ atmSizeCoeff M * (n + 2) * (C_p * (n + 2) ^ (3 * atmSymExp M * c)) :=
              Nat.mul_le_mul_left _ hP_le
          _ = atmSizeCoeff M * C_p * ((n + 2) * (n + 2) ^ (3 * atmSymExp M * c)) := by ring
      have hC : atmSizeCoeff M * C_p ≤ C_B := by
        have hk : 1 ≤ 1200 * 5 * (c + 50 * c + 1200 + 2) := by omega
        have ha := atmSizeCoeff_pos M
        have hcm : atmSizeCoeff M ≤ 1200 * (atmSizeCoeff M + 2) * 5 * (c + 50 * c + 1200 + 2) := by
          nlinarith only [hk, ha]
        exact le_trans (Nat.mul_le_mul_right _ hcm) hCsz1
      exact le_trans h1 (le_trans hm (Nat.mul_le_mul hC hn1_D))
    have hpk : (tapeSizeExpr M sExpr).peakBound n ≤ C_B * (n + 2) ^ D_B := by
      have h1 := hb.2.2.1; dsimp [sExpr] at h1
      have hsp : sExpr.peakBound n + (n + 2) * 2 ^ (3 * atmSymExp M * (c * logLen n + 1)) ≤
          (c + 10 + C_p) * (n + 2) ^ D_B := by
        have hpk1 : sExpr.peakBound n ≤ (c + 10) * (n + 2) ^ D_B :=
          le_trans hs_pk (Nat.mul_le_mul_left _ (Nat.le_self_pow (by dsimp [D_B]; omega) (n + 2)))
        have hpk2 : (n + 2) * 2 ^ (3 * atmSymExp M * (c * logLen n + 1)) ≤ C_p * (n + 2) ^ D_B := by
          calc (n + 2) * 2 ^ (3 * atmSymExp M * (c * logLen n + 1))
              ≤ (n + 2) * (C_p * (n + 2) ^ (3 * atmSymExp M * c)) := Nat.mul_le_mul_left _ hP_le
            _ = C_p * ((n + 2) * (n + 2) ^ (3 * atmSymExp M * c)) := by ring
            _ ≤ C_p * (n + 2) ^ D_B := Nat.mul_le_mul_left _ hn1_D
        have hsum := Nat.add_le_add hpk1 hpk2
        rw [← Nat.add_mul] at hsum; exact hsum
      have hc0 : 40 * (atmSizeCoeff M + 2) * (3 + 2) * (c + 10 + C_p) ≤ C_B := by
        have h10 : 40 * (atmSizeCoeff M + 2) * (3 + 2) ≤ 1200 * (atmSizeCoeff M + 2) * 5 := by omega
        have hcp : c + 10 + C_p ≤ (c + 50 * c + 1200 + 2) * C_p ^ 2 := by
          have h1Cp2 : 1 ≤ C_p ^ 2 := Nat.one_le_pow _ _ h1Cp
          have hadd := Nat.add_le_add (Nat.le_mul_of_pos_right (c + 10) h1Cp2) hCp2
          rw [show (c + 10) * C_p ^ 2 + C_p ^ 2 = (c + 11) * C_p ^ 2 by ring] at hadd
          exact le_trans hadd (Nat.mul_le_mul_right _ (by omega))
        have hmul := Nat.mul_le_mul h10 hcp
        rw [← mul_assoc] at hmul
        exact le_trans hmul hCsz2
      have hm1 := Nat.mul_le_mul_left (40 * (atmSizeCoeff M + 2) * (3 + 2)) hsp
      have hm2 : 40 * (atmSizeCoeff M + 2) * (3 + 2) * ((c + 10 + C_p) * (n + 2) ^ D_B) ≤
          C_B * (n + 2) ^ D_B := by
        calc 40 * (atmSizeCoeff M + 2) * (3 + 2) * ((c + 10 + C_p) * (n + 2) ^ D_B)
            = (40 * (atmSizeCoeff M + 2) * (3 + 2) * (c + 10 + C_p)) * (n + 2) ^ D_B := by ring
          _ ≤ C_B * (n + 2) ^ D_B := Nat.mul_le_mul_right _ hc0
      exact le_trans h1 (le_trans hm1 hm2)
    have hst : (tapeSizeExpr M sExpr).stepBound n ≤ C_B * (n + 2) ^ D_B := by
      have h1 := hb.2.2.2; dsimp [sExpr] at h1
      have hss : sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * (3 * atmSymExp M) * (c * logLen n + 1)) ≤
          (50 * c + 1200 + C_p ^ 2) * (n + 2) ^ D_B := by
        have hst1 : sExpr.stepBound n ≤ (50 * c + 1200) * (n + 2) ^ D_B :=
          le_trans hs_st (Nat.mul_le_mul_left _ (hP2 (n := n) (E := 2) (by dsimp [D_B]; omega)))
        have hst2 : (n + 2) ^ 2 * 2 ^ (2 * (3 * atmSymExp M) * (c * logLen n + 1)) ≤
            C_p ^ 2 * (n + 2) ^ D_B := by
          calc (n + 2) ^ 2 * 2 ^ (2 * (3 * atmSymExp M) * (c * logLen n + 1))
              ≤ (n + 2) ^ 2 * (C_p ^ 2 * (n + 2) ^ (2 * (3 * atmSymExp M * c))) :=
                Nat.mul_le_mul_left _ hP2_le
            _ = C_p ^ 2 * ((n + 2) ^ 2 * (n + 2) ^ (2 * (3 * atmSymExp M * c))) := by ring
            _ ≤ C_p ^ 2 * (n + 2) ^ D_B := Nat.mul_le_mul_left _ hn2_D
        have hsum := Nat.add_le_add hst1 hst2
        rw [← Nat.add_mul] at hsum; exact hsum
      have hc0 : 1200 * (atmSizeCoeff M + 2) * (3 + 2) * (50 * c + 1200 + C_p ^ 2) ≤ C_B := by
        have h1Cp2 : 1 ≤ C_p ^ 2 := Nat.one_le_pow _ _ h1Cp
        have hsub : 50 * c + 1200 + C_p ^ 2 ≤ (c + 50 * c + 1200 + 2) * C_p ^ 2 := by
          have hadd := Nat.add_le_add (Nat.le_mul_of_pos_right (50 * c + 1200) h1Cp2) (le_rfl : C_p ^ 2 ≤ C_p ^ 2)
          rw [show (50 * c + 1200) * C_p ^ 2 + C_p ^ 2 = (50 * c + 1200 + 1) * C_p ^ 2 by ring] at hadd
          exact le_trans hadd (Nat.mul_le_mul_right _ (by omega))
        have hmul := Nat.mul_le_mul
          (le_rfl : 1200 * (atmSizeCoeff M + 2) * (3 + 2) ≤ 1200 * (atmSizeCoeff M + 2) * 5) hsub
        rw [← mul_assoc] at hmul
        exact le_trans hmul hCsz2
      have hm1 := Nat.mul_le_mul_left (1200 * (atmSizeCoeff M + 2) * (3 + 2)) hss
      have hm2 : 1200 * (atmSizeCoeff M + 2) * (3 + 2) * ((50 * c + 1200 + C_p ^ 2) * (n + 2) ^ D_B) ≤
          C_B * (n + 2) ^ D_B := by
        calc 1200 * (atmSizeCoeff M + 2) * (3 + 2) * ((50 * c + 1200 + C_p ^ 2) * (n + 2) ^ D_B)
            = (1200 * (atmSizeCoeff M + 2) * (3 + 2) * (50 * c + 1200 + C_p ^ 2)) * (n + 2) ^ D_B := by ring
          _ ≤ C_B * (n + 2) ^ D_B := Nat.mul_le_mul_right _ hc0
      exact le_trans h1 (le_trans hm1 hm2)
    have hsb_pk : tapeSubPeak M sExpr n ≤ C_B * (n + 2) ^ D_B := by
      dsimp [tapeSubPeak]
      have h1P' := hP_pos n
      have h2cb : 2 * atmSizeCoeff M * C_p + 50 ≤ C_B := by
        have h2a : 2 * atmSizeCoeff M * C_p ≤ 1200 * (atmSizeCoeff M + 2) * 5 * (c + 50 * c + 1200 + 2) * C_p ^ 2 := by
          have hk : 1 ≤ 1200 * 5 * (c + 50 * c + 1200 + 2) := by omega
          have ha := atmSizeCoeff_pos M
          have hmul2 : 2 * atmSizeCoeff M ≤ 1200 * (atmSizeCoeff M + 2) * 5 * (c + 50 * c + 1200 + 2) := by
            nlinarith only [hk, ha]
          exact Nat.mul_le_mul hmul2 hCp2
        have h1Cp2 : 1 ≤ C_p ^ 2 := Nat.one_le_pow _ _ h1Cp
        have h50_tail : 50 ≤ 15000 * (2 * atmSizeCoeff M + 25) ^ 2 * C_p ^ 2 := by
          have h25 : 25 ≤ 2 * atmSizeCoeff M + 25 := by omega
          have h625 : 50 ≤ 15000 * (2 * atmSizeCoeff M + 25) ^ 2 :=
            le_trans (by decide : 50 ≤ 15000 * 25 ^ 2) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h25 2))
          exact le_trans h625 (Nat.le_mul_of_pos_right _ h1Cp2)
        dsimp [C_B]; exact Nat.add_le_add h2a h50_tail
      have hsz1 : atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval n))) ^ 3) ≤
          atmSizeCoeff M * C_p * (n + 2) ^ D_B := by
        have h1 := hb.1; have h2 := hb.2.1; rw [h1] at h2; dsimp [sExpr] at h2
        have hm := Nat.mul_le_mul_left (atmSizeCoeff M * (n + 2)) hP_le
        have hmul : atmSizeCoeff M * (n + 2) * (C_p * (n + 2) ^ (3 * atmSymExp M * c)) ≤
            atmSizeCoeff M * C_p * (n + 2) ^ D_B := by
          calc atmSizeCoeff M * (n + 2) * (C_p * (n + 2) ^ (3 * atmSymExp M * c))
              = atmSizeCoeff M * C_p * ((n + 2) * (n + 2) ^ (3 * atmSymExp M * c)) := by ring
            _ ≤ atmSizeCoeff M * C_p * (n + 2) ^ D_B := Nat.mul_le_mul_left _ hn1_D
        exact le_trans h2 (le_trans hm hmul)
      calc 2 * (atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval n))) ^ 3)) + 50
          ≤ 2 * (atmSizeCoeff M * C_p * (n + 2) ^ D_B) + 50 := by omega
        _ ≤ (2 * atmSizeCoeff M * C_p + 50) * (n + 2) ^ D_B := by
            have h50p : 50 ≤ 50 * (n + 2) ^ D_B := Nat.le_mul_of_pos_right _ h1P'
            have hassoc : 2 * (atmSizeCoeff M * C_p * (n + 2) ^ D_B) =
                (2 * atmSizeCoeff M * C_p) * (n + 2) ^ D_B := by ring
            calc 2 * (atmSizeCoeff M * C_p * (n + 2) ^ D_B) + 50
                ≤ (2 * atmSizeCoeff M * C_p) * (n + 2) ^ D_B + 50 * (n + 2) ^ D_B := by
                  rw [hassoc]; exact Nat.add_le_add_left h50p _
              _ = (2 * atmSizeCoeff M * C_p + 50) * (n + 2) ^ D_B := by ring
        _ ≤ C_B * (n + 2) ^ D_B := Nat.mul_le_mul_right _ h2cb
    have hsb_st : tapeSubSteps M sExpr n ≤ C_B * (n + 2) ^ D_B := by
      have hsz1 : atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval n))) ^ 3) ≤
          atmSizeCoeff M * C_p * (n + 2) ^ (3 * atmSymExp M * c + 1) := by
        have h1 := hb.1; have h2 := hb.2.1; rw [h1] at h2
        dsimp [sExpr] at h2
        have hm := Nat.mul_le_mul_left (atmSizeCoeff M * (n + 2)) hP_le
        rw [show atmSizeCoeff M * (n + 2) * (C_p * (n + 2) ^ (3 * atmSymExp M * c)) =
          atmSizeCoeff M * C_p * ((n + 2) * (n + 2) ^ (3 * atmSymExp M * c)) by ring, ← pow_succ'] at hm
        exact le_trans h2 hm
      have hn_ge : 1 ≤ (n + 2) ^ (3 * atmSymExp M * c + 1) := Nat.one_le_pow _ _ (by omega)
      have hlin : 2 * (atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval n))) ^ 3)) + 25 ≤
          (2 * atmSizeCoeff M + 25) * C_p * (n + 2) ^ (3 * atmSymExp M * c + 1) := by
        nlinarith only [hsz1, h1Cp, hn_ge]
      have hsq := Nat.pow_le_pow_left hlin 2
      have hsq_eq : ((2 * atmSizeCoeff M + 25) * C_p * (n + 2) ^ (3 * atmSymExp M * c + 1)) ^ 2 =
          (2 * atmSizeCoeff M + 25) ^ 2 * C_p ^ 2 * (n + 2) ^ (2 * (3 * atmSymExp M * c + 1)) := by
        rw [mul_pow, mul_pow, ← pow_mul]; ring
      dsimp [tapeSubSteps]
      calc 15000 * (2 * (atmSizeCoeff M * ((n + 1) * (2 ^ (atmSymExp M * max 1 (sExpr.eval n))) ^ 3)) + 25) ^ 2
          ≤ 15000 * ((2 * atmSizeCoeff M + 25) ^ 2 * C_p ^ 2 *
            (n + 2) ^ (2 * (3 * atmSymExp M * c + 1))) := Nat.mul_le_mul_left _ (hsq_eq ▸ hsq)
        _ ≤ C_B * (n + 2) ^ D_B := by
            have hC : 15000 * (2 * atmSizeCoeff M + 25) ^ 2 * C_p ^ 2 ≤ C_B := by
              dsimp [C_B]; exact Nat.le_add_left _ _
            have hE := hP2 (n := n) (by dsimp [D_B]; omega : 2 * (3 * atmSymExp M * c + 1) ≤ D_B)
            calc 15000 * ((2 * atmSizeCoeff M + 25) ^ 2 * C_p ^ 2 *
                (n + 2) ^ (2 * (3 * atmSymExp M * c + 1)))
                = (15000 * (2 * atmSizeCoeff M + 25) ^ 2 * C_p ^ 2) *
                  (n + 2) ^ (2 * (3 * atmSymExp M * c + 1)) := by ring
              _ ≤ C_B * (n + 2) ^ D_B := Nat.mul_le_mul hC hE
    exact ⟨hev, hpk, hst, hsb_pk, hsb_st⟩
  have hBndT : ∀ n,
      (tapeDepthExpr M tExpr).eval n ≤ C_T * (logLen n) ^ k ∧
      (tapeDepthExpr M tExpr).peakBound n ≤ C_T2 * (n + 2) ^ (k + 2) ∧
      (tapeDepthExpr M tExpr).stepBound n ≤ C_T2 * (n + 2) ^ (k + 2) := fun n => by
    obtain ⟨ht_ev, ht_pk, ht_st⟩ := mul_pow_logLenExpr_bounds c k n
    have ht_b := mulConstExpr_bounds (atmBranchDepth M) tExpr n
    have hl := logLen_le n
    have h1n : 1 ≤ n + 2 := by omega
    have hpow_le : (n + 2) ^ (k + 1) ≤ (n + 2) ^ (k + 2) := by
      rw [pow_succ _ (k + 1)]; exact Nat.le_mul_of_pos_right _ h1n
    have hn_le : n + 4 ≤ 4 * (n + 2) ^ (k + 2) := by
      have : n + 2 ≤ (n + 2) ^ (k + 2) := Nat.le_self_pow (by omega) _
      have : 1 ≤ (n + 2) ^ (k + 2) := Nat.one_le_pow _ _ h1n
      omega
    have ht_ev_le : tExpr.eval n ≤ c * (n + 2) ^ (k + 2) := by
      rw [ht_ev]
      exact Nat.mul_le_mul_left c (le_trans (Nat.pow_le_pow_left hl k)
        (Nat.pow_le_pow_right h1n (by omega)))
    refine ⟨?_, ?_, ?_⟩
    · change atmBranchDepth M * (c * (logLen n) ^ k) ≤ (atmBranchDepth M * c + 1) * (logLen n) ^ k
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · have hpk' : tExpr.peakBound n + tExpr.eval n + n + 4 ≤
          (100 * c + 200 * (k + 1) + 1500 + c + 10 + 10) * (n + 2) ^ (k + 2) := by
        have hp' := le_trans ht_pk (Nat.mul_le_mul_left _ hpow_le)
        nlinarith only [hp', ht_ev_le, hn_le]
      have h1 := le_trans ht_b.2.1 (Nat.mul_le_mul_left _ hpk')
      have hc' : atmBranchDepth M + 4 ≤ 30 * (atmBranchDepth M + 4) := by omega
      have h1' := Nat.mul_le_mul_right
        ((100 * c + 200 * (k + 1) + 1500 + c + 10 + 10) * (n + 2) ^ (k + 2)) hc'
      calc (tapeDepthExpr M tExpr).peakBound n
          ≤ (atmBranchDepth M + 4) *
              ((100 * c + 200 * (k + 1) + 1500 + c + 10 + 10) * (n + 2) ^ (k + 2)) := h1
        _ ≤ (30 * (atmBranchDepth M + 4)) *
              ((100 * c + 200 * (k + 1) + 1500 + c + 10 + 10) * (n + 2) ^ (k + 2)) := h1'
        _ = C_T2 * (n + 2) ^ (k + 2) := by dsimp only [C_T2]; ring
    · have hst' : tExpr.stepBound n + tExpr.eval n + n + 4 ≤
          (100 * c + 200 * (k + 1) + 1500 + c + 10 + 10) * (n + 2) ^ (k + 2) := by
        nlinarith only [ht_st, ht_ev_le, hn_le]
      have hm := Nat.mul_le_mul_left (30 * (atmBranchDepth M + 4)) hst'
      calc (tapeDepthExpr M tExpr).stepBound n
          ≤ (30 * (atmBranchDepth M + 4)) *
              ((100 * c + 200 * (k + 1) + 1500 + c + 10 + 10) * (n + 2) ^ (k + 2)) :=
            le_trans ht_b.2.2 hm
        _ = C_T2 * (n + 2) ^ (k + 2) := by dsimp only [C_T2]; ring
  refine ⟨by have h1Cp : 1 ≤ C_p := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ (by decide))
             have h1Cp2 : 1 ≤ C_p ^ 2 := Nat.one_le_pow _ _ h1Cp
             have := atmSizeCoeff_pos M
             have h1k : 1 ≤ 15000 * (2 * atmSizeCoeff M + 25) ^ 2 * C_p ^ 2 :=
               Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) h1Cp2
             dsimp only [C_B]; exact le_trans h1k (Nat.le_add_left _ _),
    by dsimp [C_T]; exact Nat.le_add_left _ _,
    fun n => (hBndT n).1, fun n => (hBndSz n).1, fun n => (hBndSz n).2.1,
    fun n => (hBndSz n).2.2.1, fun n => (hBndT n).2.1, fun n => (hBndT n).2.2,
    fun n => (hBndSz n).2.2.2.2, fun n => (hBndSz n).2.2.2.1⟩

/-- **Clocked Fortnow–Lund (`1993`) `NC^k ⊆ IP` (`clocked_fl93_nc_in_ip_poly_logspace`):**
Every language in uniform clocked `InClockedNC k c` is decided in `InClockedPublicCoinIP_Perfect`
by a `ClockedPublicCoinIPVerifier` running in polynomial time `O((n + 2)^d)`, `O(log n)` space,
`O((log n)^k)` rounds, polynomial message bits, and `O(log n)` coin bits. -/
theorem clocked_fl93_nc_in_ip_poly_logspace (k c : ℕ) {L : Word → Bool}
    (h : InClockedNC k c L) :
    ∃ cT dT cS cR cM dM cC : ℕ,
      InClockedPublicCoinIP_Perfect
        (fun n => cT * (n + 2) ^ dT) (fun n => cS * logLen n)
        (fun n => cR * (logLen n) ^ k) (fun n => cM * (n + 2) ^ dM)
        (fun n => cC * logLen n) L := by
  obtain ⟨M, hM⟩ := h
  let tExpr := ParamExpr.mul (.const c) (.powE logLenExpr (.const k))
  let sExpr := ParamExpr.mul (.const c) logLenExpr
  have hb := tapeATMGrid_nc_bounds M k c
  exact uniformGridSpec_poly_logspace_ip (tapeATMGridSpec M tExpr sExpr)
    (tapeATMGridSpec_valid M tExpr sExpr hM)
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
    hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2

end TapeATMToGrid

/-! ## Ruzzo `RuzzoATM` Flagship Re-Exports -/

section RuzzoReExports

/-- **Clocked Fortnow–Lund (`1993`) Ruzzo `ATISP ⊆ IP` (`clocked_fl93_ruzzo_atisp_to_ip`):**
Re-export of `PNP.ClockedFL93RuzzoATISPToIPCore.clocked_fl93_ruzzo_atisp_to_ip`: every language
decided by a random-access alternating bit-register machine (`RuzzoATM`) within
`InATISP tExpr.eval sExpr.eval` lies in perfect-completeness `InClockedPublicCoinIP_Perfect`. -/
theorem clocked_fl93_ruzzo_atisp_to_ip (tExpr sExpr : ParamExpr) {L : Word → Bool}
    (h : InATISP tExpr.eval sExpr.eval L) :
    ∃ c d : ℕ,
      InClockedPublicCoinIP_Perfect
        (fun n => c * (tExpr.stepBound n + sExpr.stepBound n +
          tExpr.peakBound n + sExpr.peakBound n + 2) ^ 5 *
          (n + 2) ^ 13 * (tExpr.eval n + 1) ^ 16 * 2 ^ (d * (sExpr.eval n + 1)))
        (fun n => c * (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) +
          Nat.clog 2 (tExpr.peakBound n + sExpr.peakBound n + 2) + Nat.clog 2 (n + 2) + 1))
        (fun n => c * (tExpr.eval n + 1))
        (fun n => c * (n + 2) * 2 ^ (d * (sExpr.eval n + 1)) *
          (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) + Nat.clog 2 (n + 2) + 1))
        (fun n => c * (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) + Nat.clog 2 (n + 2) + 1)) L :=
  PNP.ClockedFL93RuzzoATISPToIPCore.clocked_fl93_ruzzo_atisp_to_ip tExpr sExpr h

/-- **Clocked Fortnow–Lund (`1993`) Ruzzo `U_E^*-NC^k ⊆ IP`
(`clocked_fl93_ruzzo_nc_in_ip_poly_logspace`):** Re-export of
`PNP.ClockedFL93RuzzoATISPToIPCore.clocked_fl93_ruzzo_nc_in_ip_poly_logspace`: for `1 ≤ k`, every
language in `InClockedRuzzoNCk k` lies in polynomial-time, `O(log n)`-space,
`O((log n)^k)`-round perfect-completeness `InClockedPublicCoinIP_Perfect`. -/
theorem clocked_fl93_ruzzo_nc_in_ip_poly_logspace (k : ℕ) (hk : 1 ≤ k) {L : Word → Bool}
    (h : InClockedRuzzoNCk k L) :
    ∃ cT dT cS cR cM dM cC : ℕ,
      InClockedPublicCoinIP_Perfect
        (fun n => cT * (n + 2) ^ dT) (fun n => cS * logLen n)
        (fun n => cR * (logLen n) ^ k) (fun n => cM * (n + 2) ^ dM)
        (fun n => cC * logLen n) L :=
  PNP.ClockedFL93RuzzoATISPToIPCore.clocked_fl93_ruzzo_nc_in_ip_poly_logspace k hk h

end RuzzoReExports

end PNP.ClockedFL93ATISPToIPTheorem
