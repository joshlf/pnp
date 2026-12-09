/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedFL93RuzzoATMGridCore

/-!
# Clocked Fortnow-Lund (1993) `RuzzoATM` `ATISP` and `U_E^*-NC^k` to `IP` Compiler

This module compiles random-access alternating bit-register machines (`RuzzoATM` in `InATISP`
and `InClockedRuzzoNCk k` for `1 ≤ k`) into `UniformGridSpec` specifications backed by
`compileGridToClockedIP_inClockedIP` and `uniformGridSpec_atisp_ip` /
`uniformGridSpec_poly_logspace_ip` from `PNP.ClockedFL93TapeATMToGridCore`, re-exported by
`PNP.ClockedFL93ATISPToIPTheorem`.

Primary archival references:
- Lance Fortnow and Carsten Lund, *"Interactive proof systems and alternating time-space
  complexity"*, *Theoret. Comput. Sci.* **113**(1):55-73 (1993),
  `doi:10.1016/0304-3975(93)90210-k`.
- Walter L. Ruzzo, *"On uniform circuit complexity"*, *J. Comput. System Sci.* **22**(3):365-383
  (1981), `doi:10.1016/0022-0000(81)90038-6`.

## Main Results

The pure register-packed grid `ruzzoATMGrid` and its exact correspondence `ruzzoATMGrid_eval_eq`
are imported from `PNP.ClockedFL93RuzzoATMGridCore`. This module adds:

1. **Verified `UniformGridSpec`:** `ruzzoATMGridSpec` and `ruzzoATMGridSpec_valid` (strictly
   `NoHighScratch 10` with `wClog2U`, `wPow2U`, `wUnpackList`, `wPackList`, and
   `wReadInputBitU`).
2. **Flagships:**
   - `clocked_fl93_ruzzo_atisp_to_ip`: `RuzzoATM` `InATISP tExpr.eval sExpr.eval L →
     InClockedPublicCoinIP_Perfect`.
   - `clocked_fl93_ruzzo_nc_in_ip_poly_logspace`: for `1 ≤ k`, every `L ∈ InClockedRuzzoNCk k L`
     lies in `poly(n)`-time, `O(log n)`-space, `O((log n)^k)`-round `InClockedPublicCoinIP_Perfect`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedFL93RuzzoATISPToIPCore

open scoped BigOperators
open PNP.HeytingRefutationLattice (Word)
open PNP.Ruzzo81UniformCircuitCore
  (bitWidth bitWidth_pos lt_two_pow_bitWidth Instr StepKind Cfg updateReg updateReg_same updateReg_ne
    RuzzoATM RuzzoATM.stepNext RuzzoATM.eval RuzzoATM.HaltsIn RuzzoATM.SpaceBoundedRun initWordCfg
    RuzzoATM.haltsIn_mono RuzzoATM.eval_eq_of_haltsIn RuzzoATM.spaceBoundedRun_mono_space
    RuzzoATM.spaceBoundedRun_mono_fuel_of_haltsIn InATISP)
open PNP.FL93PublicCoinInteractiveCore (AltMode AltGridMachine)
open PNP.FL93InteractiveAlternationTheorem
  (logLen logLen_ge_two clog_two_mono clog_two_mul_le clog_two_pow_le clog_two_le_self)
open PNP.ClockedFL93InteractiveAndATISPRepair
  (WProg WRes maxRegVal regs_le_maxRegVal maxRegVal_le_iff InClockedRuzzoNCk)
open PNP.ClockedFL93LogSpaceArithCore
  (uL sL WRuns WRuns.mono WRuns.seq_step NoHighScratch NoHighScratch.mono NoHighScratch.seq
    UserUpd UserPreserved
    wConstU wConstU_wf wConstU_nhs wConstU_runs
    wCopyU wCopyU_wf wCopyU_nhs wCopyU_runs
    wAddU wAddU_wf wAddU_nhs wAddU_runs
    wSubU wSubU_wf wSubU_nhs wSubU_runs
    wMulU wMulU_wf wMulU_nhs wMulU_runs
    wDivModU wDivModU_wf wDivModU_nhs wDivModU_runs
    wClog2U wClog2U_wf wClog2U_nhs wClog2U_runs
    wIfZeroU wIfZeroU_wf wIfZeroU_nhs wIfZeroU_runs
    wIfEqU wIfEqU_wf wIfEqU_nhs wIfEqU_runs
    wSwitchU wSwitchU_wf wSwitchU_nhs wSwitchU_runs
    encInputPrefix encInputPrefix_length optBoolCode
    wReadInputBitU wReadInputBitU_wf wReadInputBitU_nhs wReadInputBitU_runs)
open PNP.ClockedFL93PublicCoinIPTheorem
  (uL_ne_sL sL_ne_uL uL_injective userUpd_self userUpd_ne userUpd_val_ne
    ParamExpr ParamExpr.eval ParamExpr.peakBound ParamExpr.stepBound
    logLenExpr logLenExpr_eval chunkBits
    InClockedPublicCoinIP InClockedPublicCoinIP_Perfect inClockedPublicCoinIP_mono)
open PNP.ClockedFL93GridVerifierCore (UniformGridSpec UniformGridSpec.Valid)
open PNP.UniformCircuitComplexityRuzzo81Atlas (uniform_nck_uEStar_subset_atisp)
open PNP.ClockedFL93TapeATMToGridCore
  (WRuns.monoSB PresBelow presBelow_refl presBelow_trans presBelow_mono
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
    div_mod_pack_step)
open PNP.ClockedFL93RuzzoATMGridCore

/-! ## Section 2: Log-Space `WProg` Subroutines, `ruzzoATMGridSpec_valid`, and Flagships -/

section RuzzoATMToGrid

/-- Auxiliary user register count allocated for `ruzzoATMGridSpec M`. -/
abbrev ruzzoAuxRegs (M : RuzzoATM) : ℕ := 12 + max 1 M.numRegs

private abbrev rzU {M : RuzzoATM} (k : ℕ)
    (hk : k < 7 + ruzzoAuxRegs M := by dsimp [ruzzoAuxRegs]; omega) :
    Fin (7 + ruzzoAuxRegs M) :=
  ⟨k, hk⟩

@[simp] private theorem rzU_val {M : RuzzoATM} (k : ℕ) (hk : k < 7 + ruzzoAuxRegs M) :
    (rzU k hk).val = k := rfl

private theorem rzU_ne {M : RuzzoATM} {j k : ℕ}
    {hj : j < 7 + ruzzoAuxRegs M} {hk : k < 7 + ruzzoAuxRegs M}
    (hjk : j ≠ k := by omega) : rzU j hj ≠ rzU k hk :=
  fun h => hjk (congrArg Fin.val h)

private theorem fin_rzU_ne {M : RuzzoATM} {v : Fin (7 + ruzzoAuxRegs M)} {k : ℕ}
    {hk : k < 7 + ruzzoAuxRegs M} (h : v.val ≠ k) : v ≠ rzU k hk :=
  Fin.ne_of_val_ne h

private theorem wAddConstU_runs_keep {U : ℕ} (dst a tmp : Fin U) (hat : a ≠ tmp) (c : ℕ) (w : List Bool)
    (ip : ℕ) (regs : Fin (U + 12) → ℕ) {K : ℕ} (hK : maxRegVal regs ≤ K) (hcK : c ≤ K) (hsK : regs (uL a) + c ≤ K) :
    WRuns (wAddConstU dst a tmp c) w ip regs true ip
      (fun r' => r' (uL dst) = regs (uL a) + c ∧ ∀ v : Fin U, v ≠ dst → v ≠ tmp → r' (uL v) = regs (uL v))
      (15 * (regs (uL a) + c + 2)) K := by
  have s1 := (wConstU_runs tmp c w ip regs).mono (fun _ h => h) le_rfl (max_le hK hcK)
  refine WRuns.seq_step s1 (S₂ := 14 * (regs (uL a) + c) + 14) (fun r1 h1 h1K => ?_) (by omega)
  have h1t : r1 (uL tmp) = c := userUpd_self h1
  have h1a : r1 (uL a) = regs (uL a) := userUpd_ne h1 hat
  exact (wAddU_runs dst a tmp w ip r1).mono (fun r2 h2 =>
    ⟨by rw [userUpd_self h2, h1a, h1t], fun v hvd hvt => (userUpd_ne h2 hvd).trans (userUpd_ne h1 hvt)⟩)
    (by rw [h1a, h1t]) (max_le h1K (by rw [h1a, h1t]; exact hsK))

private theorem rzU_lt {M : RuzzoATM} {k c : ℕ} {hk : k < 7 + ruzzoAuxRegs M}
    (h : k < c := by omega) : (rzU k hk).val < c := h

private theorem le_rzU {M : RuzzoATM} {c k : ℕ} {hk : k < 7 + ruzzoAuxRegs M}
    (h : c ≤ k := by omega) : c ≤ (rzU k hk).val := h

private theorem presBelow_rzU {M : RuzzoATM} {cut : ℕ}
    {r0 r1 : Fin (7 + ruzzoAuxRegs M + 12) → ℕ} (h : PresBelow cut r0 r1)
    (k : ℕ) (hk : k < 7 + ruzzoAuxRegs M := by dsimp [ruzzoAuxRegs]; omega)
    (hcut : k < cut := by omega) :
    r1 (uL (rzU k hk)) = r0 (uL (rzU k hk)) :=
  h (rzU k hk) hcut

private theorem ruzzoStride_bounds (M : RuzzoATM) (n S_eff : ℕ) :
    let B_s := 2 ^ max 1 S_eff; let m := max 1 M.numRegs
    let B := ruzzoSizeCoeff M * ((n + 1) * B_s ^ m)
    2 ≤ B_s ∧ 1 ≤ B ∧ n + 1 ≤ B ∧ ruzzoSizeCoeff M * (n + 1) ≤ B ∧ B_s ^ m ≤ B ∧ B_s ≤ B ∧
    m ≤ ruzzoSizeCoeff M ∧ M.prog.length + 1 ≤ ruzzoSizeCoeff M ∧
    2 * (M.prog.length + 1) ≤ ruzzoSizeCoeff M ∧
    3 * (M.prog.length + 1) ≤ ruzzoSizeCoeff M ∧
    2 ^ M.constBound ≤ ruzzoSizeCoeff M := by
  intro B_s m B
  have hBs : 2 ≤ B_s := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left 1 S_eff)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hBsm1 : 1 ≤ B_s ^ m := Nat.one_le_pow _ _ (by omega)
  have hBs_le : B_s ≤ B_s ^ m := Nat.le_self_pow (by omega) B_s
  have hCM := ruzzoSizeCoeff_pos M
  have h2cb : 1 ≤ 2 ^ M.constBound := Nat.one_le_two_pow
  have hm_cm : m ≤ ruzzoSizeCoeff M := by unfold ruzzoSizeCoeff; dsimp only [m]; omega
  have hp1_cm : M.prog.length + 1 ≤ ruzzoSizeCoeff M := by unfold ruzzoSizeCoeff; omega
  have hp2_cm : 2 * (M.prog.length + 1) ≤ ruzzoSizeCoeff M := by unfold ruzzoSizeCoeff; omega
  have hp3_cm : 3 * (M.prog.length + 1) ≤ ruzzoSizeCoeff M := by unfold ruzzoSizeCoeff; omega
  have hc_cm : 2 ^ M.constBound ≤ ruzzoSizeCoeff M := by unfold ruzzoSizeCoeff; omega
  have hn1 : 1 ≤ (n + 1) * B_s ^ m := Nat.mul_pos (Nat.succ_pos n) hBsm1
  refine ⟨hBs, Nat.mul_pos (by omega) hn1, ?_, ?_, ?_, ?_, hm_cm, hp1_cm, hp2_cm, hp3_cm, hc_cm⟩
  · calc n + 1 = 1 * ((n + 1) * 1) := by ring
      _ ≤ ruzzoSizeCoeff M * ((n + 1) * B_s ^ m) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hBsm1)
  · calc ruzzoSizeCoeff M * (n + 1) = ruzzoSizeCoeff M * ((n + 1) * 1) := by ring
      _ ≤ ruzzoSizeCoeff M * ((n + 1) * B_s ^ m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBsm1)
  · calc B_s ^ m = 1 * (1 * B_s ^ m) := by ring
      _ ≤ ruzzoSizeCoeff M * ((n + 1) * B_s ^ m) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.succ_pos n))
  · calc B_s ≤ 1 * (1 * B_s ^ m) := by simpa using hBs_le
      _ ≤ ruzzoSizeCoeff M * ((n + 1) * B_s ^ m) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.succ_pos n))

private theorem add_le_mul_of_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b ≤ a * b := by
  nlinarith only [ha, hb]

private def ruzzoStrideProg (M : RuzzoATM) : WProg (7 + ruzzoAuxRegs M + 12) :=
  let m := max 1 M.numRegs
  wAddConstU (rzU 7) (rzU 0) (rzU 8) 1 ;;
  wMulConstU (rzU 8) (rzU 7) (rzU 9) (ruzzoSizeCoeff M) ;;
  wDivModU false (rzU 9) (rzU 6) (rzU 8) ;;
  wClog2U (rzU 10) (rzU 9) ;;
  wDivModConstU false (rzU 11) (rzU 10) (rzU 12) m ;;
  wPow2U (rzU 10) (rzU 11) (rzU 12) (rzU 13) ;;
  wCopyU (rzU 8) (rzU 10) ;;
  wMulU (rzU 10) (rzU 7) (rzU 9)

private theorem ruzzoStrideProg_wf (M : RuzzoATM) : (ruzzoStrideProg M).WF = true := by
  simp [ruzzoStrideProg, WProg.WF, wAddConstU_wf, wMulConstU_wf, wDivModU_wf, wClog2U_wf,
    wDivModConstU_wf, wPow2U_wf, wCopyU_wf, wMulU_wf]

private theorem ruzzoStrideProg_nhs (M : RuzzoATM) : NoHighScratch 10 (ruzzoStrideProg M) :=
  NoHighScratch.seq (wAddConstU_nhs (by decide : 2 ≤ 10) _ _ _ _)
    (NoHighScratch.seq (wMulConstU_nhs (by decide : 4 ≤ 10) _ _ _ _)
      (NoHighScratch.seq ((wDivModU_nhs false _ _ _).mono (by decide : 6 ≤ 10))
        (NoHighScratch.seq ((wClog2U_nhs _ _).mono (by decide : 6 ≤ 10))
          (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
            (NoHighScratch.seq (wPow2U_nhs (by decide : 10 ≤ 10) _ _ _ _)
              (NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide : 2 ≤ 10))
                ((wMulU_nhs _ _ _).mono (by decide : 4 ≤ 10))))))))

private theorem ruzzoStrideProg_runs (M : RuzzoATM) (n S_eff : ℕ) (w : List Bool) (ip : ℕ)
    (rg : Fin (7 + ruzzoAuxRegs M + 12) → ℕ)
    (h0 : rg (uL (rzU 0)) = n)
    (h6 : rg (uL (rzU 6)) = ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    {K Pcap : ℕ} (hK : maxRegVal rg ≤ K)
    (hBK : 2 * (ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)) + 1 ≤ K)
    (hBP : ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs) ≤ Pcap) :
    let B_s := 2 ^ max 1 S_eff; let m := max 1 M.numRegs
    WRuns (ruzzoStrideProg M) w ip rg true ip
      (fun r' => r' (uL (rzU 7)) = n + 1 ∧ r' (uL (rzU 8)) = B_s ∧
        r' (uL (rzU 9)) = B_s ^ m ∧ r' (uL (rzU 10)) = (n + 1) * B_s ^ m ∧ PresBelow 7 rg r')
      (600 * (Pcap + 5) ^ 2) K := by
  intro B_s m
  set B := ruzzoSizeCoeff M * ((n + 1) * B_s ^ m)
  change 2 * B + 1 ≤ K at hBK
  change B ≤ Pcap at hBP
  have ⟨hBs2, h1B, hnB, hCMB, hBmB, hBsB, hmCM, _, _, _, _⟩ := ruzzoStride_bounds M n S_eff
  change 2 ≤ B_s at hBs2; change 1 ≤ B at h1B; change n + 1 ≤ B at hnB
  change ruzzoSizeCoeff M * (n + 1) ≤ B at hCMB; change B_s ^ m ≤ B at hBmB
  change B_s ≤ B at hBsB; change m ≤ ruzzoSizeCoeff M at hmCM
  have hnP : n + 1 ≤ Pcap := le_trans hnB hBP
  have hBmP : B_s ^ m ≤ Pcap := le_trans hBmB hBP
  have hBsP : B_s ≤ Pcap := le_trans hBsB hBP
  have hCM_pos : 6 ≤ ruzzoSizeCoeff M := ruzzoSizeCoeff_pos M
  have hCM_le_B : ruzzoSizeCoeff M ≤ B :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) hCMB
  have hmB : m ≤ B := le_trans hmCM hCM_le_B
  have hBsm_K : B_s ^ m ≤ K := le_trans hBmB (by omega)
  have h1S_pos : 1 ≤ max 1 S_eff := le_max_left _ _
  have hm_pos : 1 ≤ m := le_max_left _ _
  have hBsm2 : 2 ≤ B_s ^ m := le_trans hBs2 (Nat.le_self_pow (by omega) _)
  have hBs6_B : 6 * B_s ≤ B := by
    have h1 : 6 * B_s ≤ ruzzoSizeCoeff M * B_s := Nat.mul_le_mul_right _ hCM_pos
    have h2 : B_s ≤ (n + 1) * B_s ^ m :=
      le_trans (Nat.le_self_pow (by omega) _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
    exact le_trans h1 (Nat.mul_le_mul_left _ h2)
  have h2Bm_B : 2 * B_s ^ m ≤ B := by
    have h1 : 2 * B_s ^ m ≤ ruzzoSizeCoeff M * B_s ^ m := Nat.mul_le_mul_right _ (by omega)
    exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))
  have h2BmP : 2 * B_s ^ m ≤ Pcap := le_trans h2Bm_B hBP
  have hm_Bm : m ≤ B_s ^ m := by
    calc m ≤ 2 ^ m := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (m * max 1 S_eff) := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ h1S_pos)
      _ = B_s ^ m := by dsimp [B_s]; rw [← pow_mul]; ring
  have hcm_nP : n + 1 + ruzzoSizeCoeff M ≤ Pcap := by
    rcases n with _ | n'
    · calc 0 + 1 + ruzzoSizeCoeff M ≤ 2 * ruzzoSizeCoeff M := by omega
        _ ≤ ruzzoSizeCoeff M * ((0 + 1) * B_s ^ m) := by
            rw [Nat.one_mul, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hBsm2
        _ ≤ Pcap := hBP
    · have hmul : (n' + 2) + ruzzoSizeCoeff M ≤ ruzzoSizeCoeff M * (n' + 2) := by
        rw [Nat.mul_comm]; exact add_le_mul_of_two (by omega) (by omega)
      exact le_trans hmul (le_trans hCMB hBP)
  have hcl_eq : Nat.clog 2 (B_s ^ m) = m * max 1 S_eff := by
    rw [show B_s ^ m = 2 ^ (m * max 1 S_eff) by dsimp [B_s]; rw [← pow_mul]; ring, clog2_two_pow]
  have hcl_le : m * max 1 S_eff ≤ B_s ^ m := by
    rw [show B_s ^ m = 2 ^ (m * max 1 S_eff) by dsimp [B_s]; rw [← pow_mul]; ring]
    exact Nat.lt_two_pow_self.le
  have h1p2 : 1 ≤ (Pcap + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hP2 : Pcap + 5 ≤ (Pcap + 5) ^ 2 := Nat.le_self_pow (by decide) _
  unfold ruzzoStrideProg
  have s1 := wAddConstU_runs 7 (rzU 7) (rzU 0) (rzU 8) le_rzU le_rzU (rzU_ne) 1
    w ip rg hK (by omega) (by rw [h0]; omega)
  refine WRuns.seq_step s1 (S₂ := 550 * (Pcap + 5) ^ 2) (fun r1 ⟨h1_7, h1p⟩ h1K => ?_)
    (by rw [h0]; nlinarith only [hnP, hP2])
  have h1_n1 : r1 (uL (rzU 7)) = n + 1 := by rw [h1_7, h0]
  have s2 := wMulConstU_runs 8 (rzU 8) (rzU 7) (rzU 9) le_rzU le_rzU (rzU_ne)
    (ruzzoSizeCoeff M) w ip r1 h1K (by omega) (by rw [h1_n1, mul_comm]; omega)
  refine WRuns.seq_step s2 (S₂ := 500 * (Pcap + 5) ^ 2) (fun r2 ⟨h2_8, h2p⟩ h2K => ?_)
    (by rw [h1_n1]; have hsq := Nat.pow_le_pow_left (by omega : n + 1 + ruzzoSizeCoeff M + 2 ≤ Pcap + 5) 2
        nlinarith only [hsq, h1p2])
  have h2_7 : r2 (uL (rzU 7)) = n + 1 := (presBelow_rzU h2p 7).trans h1_n1
  have h2_6 : r2 (uL (rzU 6)) = B := (presBelow_rzU h2p 6).trans
    ((presBelow_rzU h1p 6).trans h6)
  have h2_cm : r2 (uL (rzU 8)) = (n + 1) * ruzzoSizeCoeff M := by rw [h2_8, h1_n1]
  have s3 := (wDivModU_below false 9 (rzU 9) (rzU 6) (rzU 8) le_rzU w ip r2).mono
    (fun _ h => h) le_rfl h2K
  refine WRuns.seq_step s3 (S₂ := 400 * (Pcap + 5) ^ 2) (fun r3 ⟨h3_9, h3p⟩ h3K => ?_)
    (by rw [h2_6, h2_cm, mul_comm (n + 1)]
        have hmul := Nat.mul_le_mul (by omega : B + 1 ≤ Pcap + 1)
          (by omega : B + ruzzoSizeCoeff M * (n + 1) + 1 ≤ 2 * Pcap + 1)
        nlinarith only [hmul, h1p2])
  have h3_7 : r3 (uL (rzU 7)) = n + 1 := (presBelow_rzU h3p 7).trans h2_7
  have h3_bm : r3 (uL (rzU 9)) = B_s ^ m := by
    simp only [Bool.false_eq_true, ↓reduceIte] at h3_9
    rw [h3_9, h2_6, h2_cm, mul_comm (n + 1),
      show B = ruzzoSizeCoeff M * (n + 1) * B_s ^ m by dsimp [B]; ring,
      Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) (Nat.succ_pos n))]
  have hp3 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 9) h3p)
    (presBelow_trans (presBelow_mono (by decide : 7 ≤ 8) h2p) h1p)
  have s4 := (wClog2U_below 10 (rzU 10) (rzU 9) le_rzU w ip r3).mono
    (fun _ h => h) le_rfl (max_le h3K (by rw [h3_bm]; omega))
  refine WRuns.seq_step s4 (S₂ := 300 * (Pcap + 5) ^ 2) (fun r4 ⟨h4_10, h4p⟩ h4K => ?_)
    (by rw [h3_bm]; have hsq := Nat.pow_le_pow_left (by omega : B_s ^ m + 1 ≤ Pcap + 5) 2
        nlinarith only [hsq, h1p2])
  have h4_7 : r4 (uL (rzU 7)) = n + 1 := (presBelow_rzU h4p 7).trans h3_7
  have h4_9 : r4 (uL (rzU 9)) = B_s ^ m := (presBelow_rzU h4p 9).trans h3_bm
  have h4_cl : r4 (uL (rzU 10)) = m * max 1 S_eff := by rw [h4_10, h3_bm, hcl_eq]
  have hp4 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 10) h4p) hp3
  have s5 := wDivModConstU_runs false 11 (rzU 11) (rzU 10) (rzU 12) le_rzU le_rzU
    (rzU_ne) m w ip r4 h4K (by omega)
  refine WRuns.seq_step s5 (S₂ := 220 * (Pcap + 5) ^ 2) (fun r5 ⟨h5_11, h5p⟩ h5K => ?_)
    (by rw [h4_cl]
        have hsq := Nat.pow_le_pow_left (by omega : m * max 1 S_eff + m + 2 ≤ Pcap + 5) 2
        nlinarith only [hsq, h1p2])
  have h5_7 : r5 (uL (rzU 7)) = n + 1 := (presBelow_rzU h5p 7).trans h4_7
  have h5_9 : r5 (uL (rzU 9)) = B_s ^ m := (presBelow_rzU h5p 9).trans h4_9
  have h5_se : r5 (uL (rzU 11)) = max 1 S_eff := by
    simp only [Bool.false_eq_true, ↓reduceIte] at h5_11
    rw [h5_11, h4_cl, Nat.mul_div_right _ hm_pos]
  have hp5 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 11) h5p) hp4
  have hse_lt_Bs : max 1 S_eff ≤ B_s := Nat.lt_two_pow_self.le
  have s6 := wPow2U_runs 10 (rzU 10) (rzU 11) (rzU 12) (rzU 13) le_rzU le_rzU le_rzU
    (rzU_ne) (rzU_ne) (rzU_ne) (rzU_ne) (rzU_ne)
    w ip r5 h5K (by rw [h5_se]; change B_s + max 1 S_eff + 3 ≤ K; omega)
  refine WRuns.seq_step s6 (S₂ := 100 * (Pcap + 5) ^ 2) (fun r6 ⟨h6_10, h6p⟩ h6K => ?_)
    (by rw [h5_se]; change max 1 S_eff * (66 * (B_s + 1) + 30) + 18 + 100 * (Pcap + 5) ^ 2 ≤ 220 * (Pcap + 5) ^ 2
        have hmul : max 1 S_eff * (66 * (B_s + 1) + 30) ≤ B_s * (66 * (B_s + 1) + 30) :=
          Nat.mul_le_mul_right _ hse_lt_Bs
        nlinarith only [hmul, hBsP, h1p2])
  have h6_7 : r6 (uL (rzU 7)) = n + 1 := (presBelow_rzU h6p 7).trans h5_7
  have h6_9 : r6 (uL (rzU 9)) = B_s ^ m := (presBelow_rzU h6p 9).trans h5_9
  have h6_bs : r6 (uL (rzU 10)) = B_s := by rw [h6_10, h5_se]
  have hp6 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 10) h6p) hp5
  have s6b := (wCopyU_runs (rzU 8) (rzU 10) w ip r6).mono (fun _ h => h) le_rfl h6K
  refine WRuns.seq_step s6b (S₂ := 40 * (Pcap + 5) ^ 2) (fun r6b h6b h6bK => ?_)
    (by rw [h6_bs]; nlinarith only [hBsP, hP2, h1p2])
  have h6b_7 : r6b (uL (rzU 7)) = n + 1 := (userUpd_ne h6b (rzU_ne)).trans h6_7
  have h6b_8 : r6b (uL (rzU 8)) = B_s := by rw [userUpd_self h6b, h6_bs]
  have h6b_9 : r6b (uL (rzU 9)) = B_s ^ m := (userUpd_ne h6b (rzU_ne)).trans h6_9
  have hp6b : PresBelow 7 rg r6b := fun v hv =>
    (userUpd_ne h6b (Fin.ne_of_val_ne (by simp only [rzU_val]; omega))).trans (hp6 v hv)
  have hnBm_le : (n + 1) * B_s ^ m ≤ B := by
    calc (n + 1) * B_s ^ m ≤ 1 * ((n + 1) * B_s ^ m) := by ring_nf; rfl
      _ ≤ ruzzoSizeCoeff M * ((n + 1) * B_s ^ m) := Nat.mul_le_mul_right _ (by omega)
  exact (wMulU_below 10 (rzU 10) (rzU 7) (rzU 9) le_rzU w ip r6b).mono
    (fun r7 ⟨h7_10, h7p⟩ =>
      ⟨(presBelow_rzU h7p 7).trans h6b_7,
       (presBelow_rzU h7p 8).trans h6b_8,
       (presBelow_rzU h7p 9).trans h6b_9,
       by rw [h7_10, h6b_7, h6b_9],
       presBelow_trans (presBelow_mono (by decide : 7 ≤ 10) h7p) hp6b⟩)
    (by rw [h6b_7, h6b_9]; nlinarith only [hnP, hBmP, h1p2])
    (max_le h6bK (by rw [h6b_7, h6b_9]; omega))

private def ruzzoStartProg (M : RuzzoATM) : WProg (7 + ruzzoAuxRegs M + 12) :=
  wConstU (rzU 3) 0

private theorem ruzzoStartProg_wf (M : RuzzoATM) : (ruzzoStartProg M).WF = true :=
  wConstU_wf _ _

private theorem ruzzoStartProg_nhs (M : RuzzoATM) : NoHighScratch 10 (ruzzoStartProg M) :=
  (wConstU_nhs _ _).mono (by decide)

private def ruzzoLeafProg (M : RuzzoATM) : WProg (7 + ruzzoAuxRegs M + 12) :=
  ruzzoStrideProg M ;;
  wDivModU false (rzU 11) (rzU 2) (rzU 10) ;;
  wDivModConstU false (rzU 12) (rzU 11) (rzU 13) (M.prog.length + 1) ;;
  wConstU (rzU 13) 1 ;;
  wIfEqU (rzU 12) (rzU 13) (wConstU (rzU 3) 1) (wConstU (rzU 3) 0)

private theorem ruzzoLeafProg_wf (M : RuzzoATM) : (ruzzoLeafProg M).WF = true := by
  simp [ruzzoLeafProg, WProg.WF, ruzzoStrideProg_wf, wDivModU_wf, wDivModConstU_wf,
    wConstU_wf, wIfEqU_wf]

private theorem ruzzoLeafProg_nhs (M : RuzzoATM) : NoHighScratch 10 (ruzzoLeafProg M) :=
  NoHighScratch.seq (ruzzoStrideProg_nhs M)
    (NoHighScratch.seq ((wDivModU_nhs false _ _ _).mono (by decide))
      (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
        (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
          (wIfEqU_nhs (by decide : 4 ≤ 10) _ _ ((wConstU_nhs _ _).mono (by decide))
            ((wConstU_nhs _ _).mono (by decide))))))

private theorem ruzzoLeafProg_runs (M : RuzzoATM) (n S_eff u : ℕ) (w : List Bool) (ip : ℕ)
    (rg : Fin (7 + ruzzoAuxRegs M + 12) → ℕ)
    (hu : u < ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    (h0 : rg (uL (rzU 0)) = n) (h2 : rg (uL (rzU 2)) = u)
    (h6 : rg (uL (rzU 6)) = ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)) :
    let B_s := 2 ^ max 1 S_eff; let m := max 1 M.numRegs
    let B := ruzzoSizeCoeff M * ((n + 1) * B_s ^ m)
    WRuns (ruzzoLeafProg M) w ip rg true ip
      (fun r' => r' (uL (rzU 3)) = (if ruzzoLeafPure M n B_s u then 1 else 0) ∧
        r' (uL (rzU 0)) = n ∧ r' (uL (rzU 1)) = rg (uL (rzU 1)) ∧ r' (uL (rzU 2)) = u ∧ r' (uL (rzU 6)) = B)
      (1200 * (B + 5) ^ 2) (max (maxRegVal rg) (2 * B + 100)) := by
  intro B_s m B
  set B := ruzzoSizeCoeff M * ((n + 1) * B_s ^ m)
  change u < B at hu; change rg (uL (rzU 6)) = B at h6
  set K := max (maxRegVal rg) (2 * B + 100)
  have ⟨hBs2, h1B, hnB, hCMB, hBmB, _, _, hp1, _, _, _⟩ := ruzzoStride_bounds M n S_eff
  change 2 ≤ B_s at hBs2; change 1 ≤ B at h1B; change n + 1 ≤ B at hnB
  change ruzzoSizeCoeff M * (n + 1) ≤ B at hCMB; change B_s ^ m ≤ B at hBmB
  have hCM_pos : 6 ≤ ruzzoSizeCoeff M := ruzzoSizeCoeff_pos M
  have hBsm2 : 2 ≤ B_s ^ m := le_trans hBs2 (Nat.le_self_pow (by omega) _)
  have h1CM : ruzzoSizeCoeff M ≤ B := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) hCMB
  have h2CM : 2 * ruzzoSizeCoeff M ≤ B := by
    have h1 : 2 * ruzzoSizeCoeff M ≤ ruzzoSizeCoeff M * B_s ^ m := by
      rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hBsm2
    exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))
  have hq_lt_CM : u / ((n + 1) * B_s ^ m) < ruzzoSizeCoeff M := by
    refine (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.succ_pos n) (Nat.one_le_pow _ _ (by omega)))).mpr ?_
    simpa [B, mul_assoc, mul_comm, mul_left_comm] using hu
  have hp1_B : M.prog.length + 1 ≤ B := le_trans hp1 h1CM
  have hB_K : B ≤ K := le_trans (by omega) (le_max_right _ _)
  have h2BK : 2 * B + 1 ≤ K := le_trans (by omega) (le_max_right _ _)
  have h1p : 1 ≤ (B + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have s1 := ruzzoStrideProg_runs M n S_eff w ip rg h0 h6 (K := K) (Pcap := B)
    (le_max_left _ _) h2BK le_rfl
  refine WRuns.seq_step s1 (S₂ := 550 * (B + 5) ^ 2)
    (fun r1 ⟨_, _, _, h1_10, h1p7⟩ h1K => ?_) (by nlinarith only [h1p])
  have h1_u : r1 (uL (rzU 2)) = u := (presBelow_rzU h1p7 2).trans h2
  have h1_10' : r1 (uL (rzU 10)) = (n + 1) * B_s ^ m := h1_10
  have hst_B : (n + 1) * B_s ^ m ≤ B :=
    Nat.le_mul_of_pos_left _ (by omega)
  have s2' := (wDivModU_below false 11 (rzU 11) (rzU 2) (rzU 10) le_rzU w ip r1).mono
    (fun _ h => h) le_rfl h1K
  refine WRuns.seq_step s2' (S₂ := 400 * (B + 5) ^ 2) (fun r2 ⟨h2_11, h2p⟩ h2K => ?_)
    (by rw [h1_u, h1_10']; nlinarith only [hu, hst_B, h1p])
  have hp2 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 11) h2p) h1p7
  have h2_qpc : r2 (uL (rzU 11)) = u / ((n + 1) * B_s ^ m) := by
    simp only [Bool.false_eq_true, ↓reduceIte] at h2_11; rw [h2_11, h1_u, h1_10']
  have h2_qpc_B : r2 (uL (rzU 11)) ≤ B := by
    rw [h2_qpc]; exact le_trans (Nat.div_le_self _ _) hu.le
  have s3 := wDivModConstU_runs false 12 (rzU 12) (rzU 11) (rzU 13) le_rzU le_rzU
    (rzU_ne) (M.prog.length + 1) w ip r2 h2K (le_trans hp1_B hB_K)
  refine WRuns.seq_step s3 (S₂ := 200 * (B + 5) ^ 2) (fun r3 ⟨h3_12, h3p⟩ h3K => ?_)
    (by rw [h2_qpc]
        have hsq := Nat.pow_le_pow_left
          (by omega : u / ((n + 1) * B_s ^ m) + (M.prog.length + 1) + 2 ≤ B + 5) 2
        nlinarith only [hsq, h1p])
  have hp3 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 12) h3p) hp2
  have hdiv_gen : ∀ k v, (unpackListNat B_s k v).2 = v / B_s ^ k := fun k => by
    induction k with
    | zero => intro v; simp [unpackListNat]
    | succ k ih =>
      intro v; dsimp [unpackListNat]
      rw [ih (v / B_s), Nat.div_div_eq_div_mul, pow_succ, mul_comm B_s]
  have h3_hf : r3 (uL (rzU 12)) = (ruzzoUnpackState M n B_s u).hf := by
    simp only [Bool.false_eq_true, ↓reduceIte] at h3_12
    rw [h3_12, h2_qpc]
    dsimp [ruzzoUnpackState]
    have hlhs : (u / ((n + 1) * B_s ^ m)) / (M.prog.length + 1) =
        u / (((n + 1) * B_s ^ m) * (M.prog.length + 1)) := Nat.div_div_eq_div_mul _ _ _
    have hrhs : ((u / B_s ^ m) / (n + 1)) / (M.prog.length + 1) =
        u / ((B_s ^ m * (n + 1)) * (M.prog.length + 1)) := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_assoc]
    rw [hdiv_gen m u, hlhs, hrhs]; exact congrArg (u / ·) (by dsimp [m]; ring)
  have s4 := (wConstU_below 13 (rzU 13) le_rzU 1 w ip r3).mono (fun _ h => h) le_rfl (max_le h3K (by omega))
  refine WRuns.seq_step s4 (S₂ := 150 * (B + 5) ^ 2) (fun r4 ⟨h4_13, h4p⟩ h4K => ?_)
    (by nlinarith only [h1p])
  have hp4 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 13) h4p) hp3
  have h4_hf : r4 (uL (rzU 12)) = (ruzzoUnpackState M n B_s u).hf :=
    (presBelow_rzU h4p 12).trans h3_hf
  have hFin_wrap : ∀ (c : ℕ) (r5 : Fin (7 + ruzzoAuxRegs M + 12) → ℕ), UserPreserved r4 r5 →
      maxRegVal r5 ≤ K → c ≤ 1 →
      WRuns (wConstU (rzU 3) c) w ip r5 true ip
        (fun r' => r' (uL (rzU 3)) = c ∧
          r' (uL (rzU 0)) = n ∧ r' (uL (rzU 1)) = rg (uL (rzU 1)) ∧ r' (uL (rzU 2)) = u ∧ r' (uL (rzU 6)) = B)
        10 K := fun c r5 h5u h5K hc =>
    (wConstU_runs (rzU 3) c w ip r5).mono (fun r6 hr6 =>
      ⟨userUpd_self hr6,
       (userUpd_ne hr6 (rzU_ne)).trans ((h5u (rzU 0)).trans ((presBelow_rzU hp4 0).trans h0)),
       (userUpd_ne hr6 (rzU_ne)).trans ((h5u (rzU 1)).trans (presBelow_rzU hp4 1)),
       (userUpd_ne hr6 (rzU_ne)).trans ((h5u (rzU 2)).trans ((presBelow_rzU hp4 2).trans h2)),
       (userUpd_ne hr6 (rzU_ne)).trans
         ((h5u (rzU 6)).trans ((presBelow_rzU hp4 6).trans h6))⟩)
      (by omega) (max_le h5K (by omega))
  refine (wIfEqU_runs (rzU 12) (rzU 13) _ _ w ip r4 (S_br := 10) h4K
    (fun heq r5 h5u h5K => ?_) (fun hne r5 h5u h5K => ?_)).mono
    (fun r' h => h)
    (by
      rw [h4_hf, h4_13]
      have hlt_r := (ruzzoUnpack_bounds M (Nat.two_pow_pos _) hu).2.2.2.2
      have : (ruzzoUnpackState M n B_s u).hf ≤ B := le_trans hlt_r.le h1CM
      nlinarith only [this, h1p])
    le_rfl
  · rw [h4_hf, h4_13] at heq
    simpa [ruzzoLeafPure, heq] using hFin_wrap 1 r5 h5u h5K le_rfl
  · rw [h4_hf, h4_13] at hne
    simpa [ruzzoLeafPure, hne] using hFin_wrap 0 r5 h5u h5K (Nat.zero_le _)

private def ruzzoUnpackItems (M : RuzzoATM) :
    List (Fin (7 + ruzzoAuxRegs M) × RadixSpec (7 + ruzzoAuxRegs M)) :=
  (List.finRange (max 1 M.numRegs)).map fun i =>
    (rzU (19 + i.val), .reg (rzU 8))

private def ruzzoPackItems (M : RuzzoATM) :
    List (RadixSpec (7 + ruzzoAuxRegs M) × Fin (7 + ruzzoAuxRegs M)) :=
  (List.finRange (max 1 M.numRegs)).reverse.map fun i =>
    (.reg (rzU 8), rzU (19 + i.val))

private def ruzzoHaltStayProg (M : RuzzoATM) : WProg (7 + ruzzoAuxRegs M + 12) :=
  wConstU (rzU 3) 1 ;; wCopyU (rzU 4) (rzU 2) ;; wCopyU (rzU 5) (rzU 2)

private def ruzzoConstHaltProg (M : RuzzoATM) (hfVal : ℕ) : WProg (7 + ruzzoAuxRegs M + 12) :=
  wConstU (rzU 3) 1 ;;
  wMulConstU (rzU 4) (rzU 10) (rzU 15) ((M.prog.length + 1) * hfVal) ;;
  wCopyU (rzU 5) (rzU 4)

private def ruzzoPackSameProg (M : RuzzoATM) : WProg (7 + ruzzoAuxRegs M + 12) :=
  wConstU (rzU 3) 1 ;;
  wMulU (rzU 14) (rzU 7) (rzU 16) ;;
  wPackList (rzU 14) (rzU 15) (ruzzoPackItems M) ;;
  wCopyU (rzU 4) (rzU 14) ;;
  wCopyU (rzU 5) (rzU 14)

private def ruzzoBranchProg (M : RuzzoATM) (isUniv : Bool) (q₀ q₁ : ℕ) :
    WProg (7 + ruzzoAuxRegs M + 12) :=
  wConstU (rzU 3) (if isUniv then 0 else 1) ;;
  (wMulConstU (rzU 14) (rzU 7) (rzU 15) (clampPC M q₀) ;;
   wPackList (rzU 14) (rzU 15) (ruzzoPackItems M) ;;
   wCopyU (rzU 4) (rzU 14)) ;;
  (wMulConstU (rzU 14) (rzU 7) (rzU 15) (clampPC M q₁) ;;
   wPackList (rzU 14) (rzU 15) (ruzzoPackItems M) ;;
   wCopyU (rzU 5) (rzU 14))

private def ruzzoInstrProg (M : RuzzoATM) : Instr M.numRegs → WProg (7 + ruzzoAuxRegs M + 12)
  | .accept => ruzzoConstHaltProg M 1
  | .reject => ruzzoConstHaltProg M 2
  | .checkInputBit idxReg expBit oob =>
    wReadInputBitU (rzU 15) (rzU (19 + idxReg.val)) (rzU 0) (rzU 1) ;;
    wSwitchU (rzU 15) 3
      (fun aCode => ruzzoConstHaltProg M (if checkInputBitBool expBit oob aCode then 1 else 2))
      (ruzzoConstHaltProg M (if oob then 1 else 2))
  | .branchExist q₀ q₁ => ruzzoBranchProg M false q₀ q₁
  | .branchUniv q₀ q₁ => ruzzoBranchProg M true q₀ q₁
  | .goto q => wConstU (rzU 16) (clampPC M q) ;; ruzzoPackSameProg M
  | .branchZero r qZ qP =>
    wIfZeroU (rzU (19 + r.val))
      (wConstU (rzU 16) (clampPC M qZ)) (wConstU (rzU 16) (clampPC M qP)) ;;
    ruzzoPackSameProg M
  | .branchOdd r qE qO =>
    wDivModConstU true (rzU 15) (rzU (19 + r.val)) (rzU 16) 2 ;;
    wConstU (rzU 16) 1 ;;
    wIfEqU (rzU 15) (rzU 16) (wConstU (rzU 16) (clampPC M qO)) (wConstU (rzU 16) (clampPC M qE)) ;;
    ruzzoPackSameProg M
  | .setConst dst v q =>
    wConstU (rzU 15) v ;;
    wDivModU true (rzU (19 + dst.val)) (rzU 15) (rzU 8) ;;
    wConstU (rzU 16) (clampPC M q) ;; ruzzoPackSameProg M
  | .copy dst src q =>
    wCopyU (rzU 15) (rzU (19 + src.val)) ;;
    wCopyU (rzU (19 + dst.val)) (rzU 15) ;;
    wConstU (rzU 16) (clampPC M q) ;; ruzzoPackSameProg M
  | .loadLen dst q =>
    wDivModU true (rzU (19 + dst.val)) (rzU 0) (rzU 8) ;;
    wConstU (rzU 16) (clampPC M q) ;; ruzzoPackSameProg M
  | .shlBit dst b q =>
    wMulConstU (rzU 15) (rzU (19 + dst.val)) (rzU 16) 2 ;;
    wAddConstU (rzU 16) (rzU 15) (rzU 17) b.toNat ;;
    wDivModU true (rzU (19 + dst.val)) (rzU 16) (rzU 8) ;;
    wConstU (rzU 16) (clampPC M q) ;; ruzzoPackSameProg M
  | .shr dst q =>
    wDivModConstU false (rzU 15) (rzU (19 + dst.val)) (rzU 16) 2 ;;
    wCopyU (rzU (19 + dst.val)) (rzU 15) ;;
    wConstU (rzU 16) (clampPC M q) ;; ruzzoPackSameProg M
  | .inc dst q =>
    wAddConstU (rzU 15) (rzU (19 + dst.val)) (rzU 16) 1 ;;
    wDivModU true (rzU (19 + dst.val)) (rzU 15) (rzU 8) ;;
    wConstU (rzU 16) (clampPC M q) ;; ruzzoPackSameProg M
  | .dec dst q =>
    wCopyU (rzU 15) (rzU (19 + dst.val)) ;;
    wConstU (rzU 16) 1 ;;
    wSubU (rzU (19 + dst.val)) (rzU 15) (rzU 16) ;;
    wConstU (rzU 16) (clampPC M q) ;; ruzzoPackSameProg M

private def ruzzoStepProg (M : RuzzoATM) : WProg (7 + ruzzoAuxRegs M + 12) :=
  ruzzoStrideProg M ;;
  wDivModU false (rzU 11) (rzU 2) (rzU 10) ;;
  wDivModConstU true (rzU 13) (rzU 11) (rzU 14) (M.prog.length + 1) ;;
  wDivModConstU false (rzU 12) (rzU 11) (rzU 14) (M.prog.length + 1) ;;
  wConstU (rzU 14) 1 ;;
  wIfEqU (rzU 12) (rzU 14) (ruzzoHaltStayProg M)
    (wConstU (rzU 14) 2 ;;
     wIfEqU (rzU 12) (rzU 14) (ruzzoHaltStayProg M)
       (wCopyU (rzU 14) (rzU 2) ;;
        wUnpackList (rzU 14) (rzU 15) (ruzzoUnpackItems M) ;;
        wSwitchU (rzU 13) M.prog.length
          (fun q => if hq : q < M.prog.length then ruzzoInstrProg M M.prog[q] else ruzzoConstHaltProg M 2)
          (ruzzoConstHaltProg M 2)))

private theorem ruzzoStepProg_wf (M : RuzzoATM) : (ruzzoStepProg M).WF = true := by
  have h1 : (ruzzoHaltStayProg M).WF = true := by
    simp [ruzzoHaltStayProg, WProg.WF, wConstU_wf, wCopyU_wf]
  have h2 : ∀ hf, (ruzzoConstHaltProg M hf).WF = true := fun hf => by
    simp [ruzzoConstHaltProg, WProg.WF, wConstU_wf, wMulConstU_wf, wCopyU_wf]
  have h3 : (ruzzoPackSameProg M).WF = true := by
    simp [ruzzoPackSameProg, WProg.WF, wConstU_wf, wMulU_wf, wPackList_wf, wCopyU_wf]
  have h4 : ∀ ins, (ruzzoInstrProg M ins).WF = true := fun ins => by
    cases ins with
    | accept => exact h2 1
    | reject => exact h2 2
    | checkInputBit _ _ _ =>
      simp only [ruzzoInstrProg, WProg.WF, Bool.and_eq_true, wReadInputBitU_wf, true_and]
      exact wSwitchU_wf _ _ (fun _ _ => h2 _) (h2 _)
    | branchExist _ _ | branchUniv _ _ =>
      simp [ruzzoInstrProg, ruzzoBranchProg, WProg.WF, wConstU_wf, wMulConstU_wf, wPackList_wf, wCopyU_wf]
    | goto _ | loadLen _ _ =>
      simp [ruzzoInstrProg, WProg.WF, wDivModU_wf, wConstU_wf, h3]
    | branchZero _ _ _ =>
      simp [ruzzoInstrProg, WProg.WF, wIfZeroU_wf, wConstU_wf, h3]
    | branchOdd _ _ _ =>
      simp [ruzzoInstrProg, WProg.WF, wDivModConstU_wf, wConstU_wf, wIfEqU_wf, h3]
    | setConst _ _ _ | copy _ _ _ | shr _ _ | inc _ _ | dec _ _ =>
      simp [ruzzoInstrProg, WProg.WF, wConstU_wf, wDivModU_wf, wCopyU_wf, wDivModConstU_wf,
        wAddConstU_wf, wSubU_wf, h3]
    | shlBit _ _ _ =>
      simp [ruzzoInstrProg, WProg.WF, wMulConstU_wf, wAddConstU_wf, wDivModU_wf, wConstU_wf, h3]
  refine Bool.and_eq_true_iff.mpr ⟨ruzzoStrideProg_wf M, ?_⟩
  simp only [WProg.WF, Bool.and_eq_true, wDivModU_wf, wDivModConstU_wf, wConstU_wf, true_and]
  refine wIfEqU_wf _ _ h1 (Bool.and_eq_true_iff.mpr ⟨wConstU_wf _ _,
    wIfEqU_wf _ _ h1 (Bool.and_eq_true_iff.mpr ⟨wCopyU_wf _ _,
      Bool.and_eq_true_iff.mpr
        ⟨wUnpackList_wf _ _ _,
          wSwitchU_wf _ _ (fun q hq => by simp only [hq, ↓reduceDIte]; exact h4 _) (h2 2)⟩⟩)⟩)

private theorem ruzzoStepProg_nhs (M : RuzzoATM) : NoHighScratch 10 (ruzzoStepProg M) := by
  have h1 : NoHighScratch 10 (ruzzoHaltStayProg M) :=
    NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
      (NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide)) ((wCopyU_nhs _ _).mono (by decide)))
  have h2 : ∀ hf, NoHighScratch 10 (ruzzoConstHaltProg M hf) := fun hf =>
    NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
      (NoHighScratch.seq (wMulConstU_nhs (by decide : 4 ≤ 10) _ _ _ _) ((wCopyU_nhs _ _).mono (by decide)))
  have h3 : NoHighScratch 10 (ruzzoPackSameProg M) :=
    NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
      (NoHighScratch.seq ((wMulU_nhs _ _ _).mono (by decide))
        (NoHighScratch.seq (wPackList_nhs (by decide : 4 ≤ 10) _ _ _)
          (NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide)) ((wCopyU_nhs _ _).mono (by decide)))))
  have hbr : ∀ b q₀ q₁, NoHighScratch 10 (ruzzoBranchProg M b q₀ q₁) := fun _ _ _ =>
    NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
      (NoHighScratch.seq
        (NoHighScratch.seq (wMulConstU_nhs (by decide : 4 ≤ 10) _ _ _ _)
          (NoHighScratch.seq (wPackList_nhs (by decide : 4 ≤ 10) _ _ _)
            ((wCopyU_nhs _ _).mono (by decide))))
        (NoHighScratch.seq (wMulConstU_nhs (by decide : 4 ≤ 10) _ _ _ _)
          (NoHighScratch.seq (wPackList_nhs (by decide : 4 ≤ 10) _ _ _)
            ((wCopyU_nhs _ _).mono (by decide)))))
  have h4 : ∀ ins, NoHighScratch 10 (ruzzoInstrProg M ins) := fun ins => by
    cases ins with
    | accept => exact h2 1
    | reject => exact h2 2
    | checkInputBit _ _ _ =>
      exact NoHighScratch.seq ((wReadInputBitU_nhs _ _ _ _).mono (by decide))
        (wSwitchU_nhs (by decide : 8 ≤ 10) _ _ (fun _ _ => h2 _) (h2 _))
    | branchExist q₀ q₁ => exact hbr false q₀ q₁
    | branchUniv q₀ q₁ => exact hbr true q₀ q₁
    | goto _ => exact NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide)) h3
    | branchZero _ _ _ =>
      exact NoHighScratch.seq
        (wIfZeroU_nhs (by decide : 3 ≤ 10) _ ((wConstU_nhs _ _).mono (by decide))
          ((wConstU_nhs _ _).mono (by decide))) h3
    | branchOdd _ _ _ =>
      exact NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
        (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
          (NoHighScratch.seq (wIfEqU_nhs (by decide : 4 ≤ 10) _ _
            ((wConstU_nhs _ _).mono (by decide)) ((wConstU_nhs _ _).mono (by decide))) h3))
    | setConst _ _ _ =>
      exact NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
        (NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono (by decide))
          (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide)) h3))
    | copy _ _ _ =>
      exact NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide))
        (NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide))
          (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide)) h3))
    | loadLen _ _ =>
      exact NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono (by decide))
        (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide)) h3)
    | shlBit _ _ _ =>
      exact NoHighScratch.seq (wMulConstU_nhs (by decide : 4 ≤ 10) _ _ _ _)
        (NoHighScratch.seq (wAddConstU_nhs (by decide : 2 ≤ 10) _ _ _ _)
          (NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono (by decide))
            (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide)) h3)))
    | shr _ _ =>
      exact NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
        (NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide))
          (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide)) h3))
    | inc _ _ =>
      exact NoHighScratch.seq (wAddConstU_nhs (by decide : 2 ≤ 10) _ _ _ _)
        (NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono (by decide))
          (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide)) h3))
    | dec _ _ =>
      exact NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide))
        (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
          (NoHighScratch.seq ((wSubU_nhs _ _ _).mono (by decide))
            (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide)) h3)))
  unfold ruzzoStepProg
  refine NoHighScratch.seq (ruzzoStrideProg_nhs M)
    (NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono (by decide))
      (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
        (NoHighScratch.seq (wDivModConstU_nhs (by decide : 6 ≤ 10) _ _ _ _ _)
          (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
            (wIfEqU_nhs (by decide : 4 ≤ 10) _ _ h1
              (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
                (wIfEqU_nhs (by decide : 4 ≤ 10) _ _ h1
                  (NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide))
                    (NoHighScratch.seq (wUnpackList_nhs (by decide : 6 ≤ 10) _ _ _)
                      (wSwitchU_nhs (by decide : 8 ≤ 10) _ _
                        (fun q hq => by simp only [hq, ↓reduceDIte]; exact h4 _) (h2 2)))))))))))

private theorem ruzzoHaltStayProg_runs (M : RuzzoATM) (n u B K : ℕ) (w : List Bool) (ip : ℕ)
    (rg rg0 : Fin (7 + ruzzoAuxRegs M + 12) → ℕ) (hp7 : PresBelow 7 rg0 rg)
    (h2 : rg (uL (rzU 2)) = u) (hu : u ≤ B) (hK : maxRegVal rg ≤ K) (h1B : 1 ≤ B) (h1K : 1 ≤ K)
    (h0 : rg0 (uL (rzU 0)) = n) (h6 : rg0 (uL (rzU 6)) = B) :
    WRuns (ruzzoHaltStayProg M) w ip rg true ip
      (fun r' => r' (uL (rzU 3)) = 1 ∧ r' (uL (rzU 4)) = u ∧ r' (uL (rzU 5)) = u ∧
        r' (uL (rzU 0)) = n ∧ r' (uL (rzU 1)) = rg0 (uL (rzU 1)) ∧ r' (uL (rzU 2)) = u ∧ r' (uL (rzU 6)) = B)
      (40 * (B + 5)) K := by
  have s1 := (wConstU_runs (rzU 3) 1 w ip rg).mono (fun _ h => h) le_rfl (max_le hK h1K)
  refine WRuns.seq_step s1 (S₂ := 35 * (B + 5)) (fun r1 h1 h1K => ?_) (by omega)
  have h1_3 : r1 (uL (rzU 3)) = 1 := userUpd_self h1
  have h1_2 : r1 (uL (rzU 2)) = u := (userUpd_ne h1 (rzU_ne)).trans h2
  have s2 := (wCopyU_runs (rzU 4) (rzU 2) w ip r1).mono (fun _ h => h) le_rfl h1K
  refine WRuns.seq_step s2 (S₂ := 18 * (B + 5)) (fun r2 h2' h2K => ?_) (by rw [h1_2]; omega)
  have h2_3 : r2 (uL (rzU 3)) = 1 := (userUpd_ne h2' (rzU_ne)).trans h1_3
  have h2_2 : r2 (uL (rzU 2)) = u := (userUpd_ne h2' (rzU_ne)).trans h1_2
  have h2_4 : r2 (uL (rzU 4)) = u := by rw [userUpd_self h2', h1_2]
  exact (wCopyU_runs (rzU 5) (rzU 2) w ip r2).mono (fun r3 h3 => by
    have hpr : ∀ v : Fin (7 + ruzzoAuxRegs M), v.val < 7 → v ≠ rzU 3 → v ≠ rzU 4 → v ≠ rzU 5 →
        r3 (uL v) = rg0 (uL v) := fun v hv h3n h4n h5n =>
      (userUpd_ne h3 h5n).trans ((userUpd_ne h2' h4n).trans ((userUpd_ne h1 h3n).trans (hp7 v hv)))
    exact ⟨(userUpd_ne h3 (rzU_ne)).trans h2_3, (userUpd_ne h3 (rzU_ne)).trans h2_4,
      by rw [userUpd_self h3, h2_2], (hpr (rzU 0) rzU_lt (rzU_ne) (rzU_ne) (rzU_ne)).trans h0,
      hpr (rzU 1) rzU_lt (rzU_ne) (rzU_ne) (rzU_ne),
      (hpr (rzU 2) rzU_lt (rzU_ne) (rzU_ne) (rzU_ne)).trans (by rw [← hp7 (rzU 2) rzU_lt, h2]),
      (hpr (rzU 6) rzU_lt (rzU_ne) (rzU_ne) (rzU_ne)).trans h6⟩)
    (by rw [h2_2]; omega) h2K

private theorem ruzzoConstHaltProg_runs (M : RuzzoATM) (n S_eff u hfVal : ℕ) (hhf : hfVal = 1 ∨ hfVal = 2)
    (w : List Bool) (ip : ℕ) (rg rg0 : Fin (7 + ruzzoAuxRegs M + 12) → ℕ)
    (hp7 : PresBelow 7 rg0 rg) (h10 : rg (uL (rzU 10)) = (n + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)
    {K : ℕ} (hK : maxRegVal rg ≤ K)
    (hBK : ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs) ≤ K)
    (h0 : rg0 (uL (rzU 0)) = n) (h2 : rg0 (uL (rzU 2)) = u)
    (h6 : rg0 (uL (rzU 6)) = ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)) :
    let B_s := 2 ^ max 1 S_eff; let m := max 1 M.numRegs
    let B := ruzzoSizeCoeff M * ((n + 1) * B_s ^ m)
    let outU := ruzzoPackState M n B_s [] 0 hfVal
    WRuns (ruzzoConstHaltProg M hfVal) w ip rg true ip
      (fun r' => r' (uL (rzU 3)) = 1 ∧ r' (uL (rzU 4)) = outU ∧ r' (uL (rzU 5)) = outU ∧
        r' (uL (rzU 0)) = n ∧ r' (uL (rzU 1)) = rg0 (uL (rzU 1)) ∧ r' (uL (rzU 2)) = u ∧ r' (uL (rzU 6)) = B)
      (40 * (B + 5) ^ 2) K := by
  intro B_s m B outU
  change ruzzoSizeCoeff M * ((n + 1) * B_s ^ m) ≤ K at hBK
  change rg (uL (rzU 10)) = (n + 1) * B_s ^ m at h10
  have ⟨hBs2, h1B, _, _, _, _, _, hp1, hp2, hp3, _⟩ := ruzzoStride_bounds M n S_eff
  change 2 ≤ B_s at hBs2; change 1 ≤ B at h1B
  have hBsm2 : 2 ≤ B_s ^ m := le_trans hBs2 (Nat.le_self_pow (by have := le_max_left 1 M.numRegs; omega) _)
  have hCM6 : 6 ≤ ruzzoSizeCoeff M := ruzzoSizeCoeff_pos M
  have hcB : (M.prog.length + 1) * hfVal ≤ ruzzoSizeCoeff M := by rcases hhf with rfl | rfl <;> omega
  have hcmB : ruzzoSizeCoeff M ≤ B := by
    calc ruzzoSizeCoeff M = ruzzoSizeCoeff M * (1 * 1) := by ring
      _ ≤ B := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.succ_pos n) (Nat.one_le_pow _ _ (by omega)))
  have hstB : (n + 1) * B_s ^ m ≤ B :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hAdd_B : (n + 1) * B_s ^ m + ruzzoSizeCoeff M ≤ B := by
    have hge2 : 2 ≤ (n + 1) * B_s ^ m := le_trans hBsm2 (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
    exact le_trans (add_le_mul_of_two hge2 (by omega : 2 ≤ ruzzoSizeCoeff M))
      (by dsimp [B]; rw [Nat.mul_comm])
  have h25p : 25 ≤ (B + 5) ^ 2 := by nlinarith
  have h1p : 1 ≤ (B + 5) ^ 2 := by omega
  have hout_eq : (n + 1) * B_s ^ m * ((M.prog.length + 1) * hfVal) = outU :=
    (ruzzoPackState_nil M n B_s hfVal).symm
  have hout_B : outU ≤ B := by
    dsimp only [outU]; rw [ruzzoPackState_nil]
    calc (n + 1) * B_s ^ m * ((M.prog.length + 1) * hfVal)
        ≤ (n + 1) * B_s ^ m * ruzzoSizeCoeff M := Nat.mul_le_mul_left _ hcB
      _ = B := by dsimp [B]; ring
  have s1 := (wConstU_runs (rzU 3) 1 w ip rg).mono (fun _ h => h) le_rfl (max_le hK (le_trans h1B hBK))
  refine WRuns.seq_step s1 (S₂ := 39 * (B + 5) ^ 2) (fun r1 h1 h1K => ?_) (by nlinarith only [h25p])
  have h1_3 : r1 (uL (rzU 3)) = 1 := userUpd_self h1
  have h1_10 : r1 (uL (rzU 10)) = (n + 1) * B_s ^ m :=
    (userUpd_ne h1 (rzU_ne)).trans h10
  have s2 := (wMulConstU_runs_keep (rzU 4) (rzU 10) (rzU 15) (rzU_ne) (rzU_ne)
    ((M.prog.length + 1) * hfVal) w ip r1 h1K (by omega)
    (by rw [h1_10, hout_eq]; exact le_trans hout_B hBK)).mono (fun _ h => h) le_rfl le_rfl
  refine WRuns.seq_step s2 (S₂ := 15 * (B + 5)) (fun r2 ⟨h2_4, h2k⟩ h2K => ?_)
    (by rw [h1_10]
        have hsq := Nat.pow_le_pow_left
          (by omega : (n + 1) * B_s ^ m + (M.prog.length + 1) * hfVal + 2 ≤ B + 5) 2
        nlinarith only [hsq, h1p])
  have h2_3 : r2 (uL (rzU 3)) = 1 := (h2k (rzU 3) (rzU_ne) (rzU_ne)).trans h1_3
  have h2_4' : r2 (uL (rzU 4)) = outU := by rw [h2_4, h1_10, hout_eq]
  exact (wCopyU_runs (rzU 5) (rzU 4) w ip r2).mono (fun r3 h3 => by
    have hpr : ∀ v : Fin (7 + ruzzoAuxRegs M), v.val < 7 → v ≠ rzU 3 → v ≠ rzU 4 → v ≠ rzU 5 →
        r3 (uL v) = rg0 (uL v) := fun v hv h3n h4n h5n =>
      (userUpd_ne h3 h5n).trans ((h2k v h4n (rzU_ne)).trans ((userUpd_ne h1 h3n).trans (hp7 v hv)))
    exact ⟨(userUpd_ne h3 (rzU_ne)).trans h2_3,
      (userUpd_ne h3 (rzU_ne)).trans h2_4',
      by rw [userUpd_self h3, h2_4'],
      (hpr (rzU 0) rzU_lt (rzU_ne) (rzU_ne) (rzU_ne)).trans h0,
      hpr (rzU 1) rzU_lt (rzU_ne) (rzU_ne) (rzU_ne),
      (hpr (rzU 2) rzU_lt (rzU_ne) (rzU_ne) (rzU_ne)).trans h2,
      (hpr (rzU 6) rzU_lt (rzU_ne) (rzU_ne) (rzU_ne)).trans h6⟩)
    (by rw [h2_4']; omega) h2K

private theorem ruzzoPackSlice_runs (M : RuzzoATM) (n S_eff q : ℕ) (hq : q < M.prog.length + 1)
    (ds : List ℕ) (hds : ∀ i < max 1 M.numRegs, ds.getD i 0 < 2 ^ max 1 S_eff)
    (outReg : Fin (7 + ruzzoAuxRegs M)) (_hout : outReg = rzU 4 ∨ outReg = rzU 5)
    (w : List Bool) (ip : ℕ) (rg : Fin (7 + ruzzoAuxRegs M + 12) → ℕ)
    (h7 : rg (uL (rzU 7)) = n + 1) (h8 : rg (uL (rzU 8)) = 2 ^ max 1 S_eff)
    (hregs : ∀ i : Fin (max 1 M.numRegs),
      rg (uL (rzU (19 + i.val))) = ds.getD i.val 0)
    {Pcap K : ℕ} (hK : maxRegVal rg ≤ K) (hPK : Pcap ≤ K)
    (hBP : ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs) ≤ Pcap) :
    let B_s := 2 ^ max 1 S_eff
    let prog : WProg (7 + ruzzoAuxRegs M + 12) :=
      wMulConstU (rzU 14) (rzU 7) (rzU 15) q ;;
      wPackList (rzU 14) (rzU 15) (ruzzoPackItems M) ;;
      wCopyU outReg (rzU 14)
    WRuns prog w ip rg true ip
      (fun r' => r' (uL outReg) = ruzzoPackState M n B_s ds q 0 ∧
        ∀ v : Fin (7 + ruzzoAuxRegs M), v ≠ outReg → v ≠ rzU 14 → v ≠ rzU 15 → r' (uL v) = rg (uL v))
      ((max 1 M.numRegs + 2) * 70 * (Pcap + 5) ^ 2 + 40 * (Pcap + 5) ^ 2) K := by
  intro B_s prog
  set m := max 1 M.numRegs
  set B := ruzzoSizeCoeff M * ((n + 1) * B_s ^ m)
  change ruzzoSizeCoeff M * ((n + 1) * B_s ^ m) ≤ Pcap at hBP
  change rg (uL (rzU 8)) = B_s at h8
  have ⟨hBs2, _, hnB, hCMB, _, hBsB, hmCM, hp1, _, _, _⟩ := ruzzoStride_bounds M n S_eff
  change 2 ≤ B_s at hBs2; change n + 1 ≤ B at hnB
  change ruzzoSizeCoeff M * (n + 1) ≤ B at hCMB; change B_s ≤ B at hBsB
  have hCM_pos : 6 ≤ ruzzoSizeCoeff M := ruzzoSizeCoeff_pos M
  have hcmB : ruzzoSizeCoeff M ≤ B := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) hCMB
  have h1p : 1 ≤ (Pcap + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hP2 : Pcap + 5 ≤ (Pcap + 5) ^ 2 := Nat.le_self_pow (by decide) _
  have hqB : q ≤ B := by
    have := Nat.le_mul_of_pos_right (ruzzoSizeCoeff M)
      (Nat.mul_pos (Nat.succ_pos n) (Nat.one_le_pow m B_s (by omega)))
    omega
  have hnq_B : (n + 1) * q ≤ B := by
    have hcm : q ≤ ruzzoSizeCoeff M := by omega
    calc (n + 1) * q ≤ (n + 1) * ruzzoSizeCoeff M := Nat.mul_le_mul_left _ hcm
      _ = ruzzoSizeCoeff M * ((n + 1) * 1) := by ring
      _ ≤ B := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega)))
  have hn_q_P : n + 1 + q ≤ Pcap := by
    have hqm : q ≤ ruzzoSizeCoeff M := by omega
    rcases n with _ | n'
    · have hBsm2 : 2 ≤ B_s ^ m := le_trans hBs2 (Nat.le_self_pow (by dsimp [m]; omega) _)
      calc 0 + 1 + q ≤ 2 * ruzzoSizeCoeff M := by omega
        _ ≤ B := by
            dsimp [B]; rw [Nat.one_mul, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hBsm2
        _ ≤ Pcap := hBP
    · have hadd : (n' + 2) + q ≤ ruzzoSizeCoeff M * (n' + 2) := by
        have hmul := add_le_mul_of_two (by omega : 2 ≤ ruzzoSizeCoeff M) (by omega : 2 ≤ n' + 2)
        omega
      exact le_trans hadd (le_trans hCMB hBP)
  have hpack_lt : ruzzoPackState M n B_s ds q 0 < B := ruzzoPackState_lt M hds hq (by decide)
  have s1 := (wMulConstU_runs_keep (rzU 14) (rzU 7) (rzU 15) (rzU_ne) (rzU_ne)
    q w ip rg hK (le_trans hqB (le_trans hBP hPK))
    (by rw [h7]; exact le_trans hnq_B (le_trans hBP hPK))).mono (fun _ h => h) le_rfl le_rfl
  refine WRuns.seq_step s1 (S₂ := (m + 1) * 70 * (Pcap + 5) ^ 2 + 15 * (Pcap + 5))
    (fun r1 ⟨h1_14, h1k⟩ h1K => ?_)
    (by rw [h7]
        have hsq := Nat.pow_le_pow_left (by omega : n + 1 + q + 2 ≤ Pcap + 5) 2
        have h1' := Nat.mul_le_mul_left 23 hsq
        have h2' := Nat.mul_le_mul_left 15 hP2
        dsimp only [m]
        have hm_eq : (max 1 M.numRegs + 2) * 70 * (Pcap + 5) ^ 2 =
            (max 1 M.numRegs + 1) * 70 * (Pcap + 5) ^ 2 + 70 * (Pcap + 5) ^ 2 := by ring
        linarith only [h1', h2', h1p, hm_eq])
  have h1_14' : r1 (uL (rzU 14)) = (n + 1) * q := by rw [h1_14, h7]
  have h1_8 : r1 (uL (rzU 8)) = B_s := (h1k (rzU 8) (rzU_ne) (rzU_ne)).trans h8
  have h1_regs : ∀ i : Fin m, r1 (uL (rzU (19 + i.val))) = ds.getD i.val 0 :=
    fun i => (h1k _ (rzU_ne (by omega)) (rzU_ne (by omega))).trans (hregs i)
  have hfold_eq : packFoldVal r1 (r1 (uL (rzU 14))) (ruzzoPackItems M) = ruzzoPackState M n B_s ds q 0 := by
    dsimp only [ruzzoPackItems]
    rw [packFoldVal_constReg_reverse r1 (rzU 8) (fun i : Fin m => rzU (19 + i.val)),
      h1_14', h1_8]
    simp_rw [h1_regs]; rfl
  have s2 := wPackList_runs (rzU 14) (rzU 15) (rzU_ne) (ruzzoPackItems M) w ip r1 (Pcap := Pcap)
    h1K hPK
    (fun p hp => by
      simp only [ruzzoPackItems, List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hp
      rcases hp with ⟨_, rfl⟩; simp only [RadixSpec.val, h1_8]; omega)
    (fun p hp => by
      simp only [ruzzoPackItems, List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hp
      rcases hp with ⟨i, rfl⟩
      refine ⟨rzU_ne (by omega), rzU_ne (by omega), ?_, fun r hr => by
        cases hr; exact ⟨rzU_ne, rzU_ne, by rw [h1_8]; exact le_trans hBsB hBP⟩⟩
      rw [h1_regs i]; exact le_trans (hds i.val i.isLt).le (le_trans hBsB hBP))
    (fun p hp c hc => by
      simp only [ruzzoPackItems, List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hp
      rcases hp with ⟨_, rfl⟩; cases hc)
    (by rw [hfold_eq]; exact le_trans hpack_lt.le hBP)
  have hLen2 : (ruzzoPackItems M).length = m := by simp [ruzzoPackItems, m]
  refine WRuns.seq_step s2 (S₂ := 15 * (Pcap + 5)) (fun r2 ⟨h2_14, h2k⟩ h2K => ?_)
    (by rw [hLen2])
  have h2_14' : r2 (uL (rzU 14)) = ruzzoPackState M n B_s ds q 0 := h2_14.trans hfold_eq
  exact (wCopyU_runs outReg (rzU 14) w ip r2).mono (fun r3 h3 =>
    ⟨by rw [userUpd_self h3, h2_14'], fun v hvo hv14 hv15 =>
      (userUpd_ne h3 hvo).trans ((h2k v hv14 hv15).trans (h1k v hv14 hv15))⟩)
    (by rw [h2_14']; have : ruzzoPackState M n B_s ds q 0 ≤ Pcap := le_trans hpack_lt.le hBP; omega) h2K

/-- Explicit sub-program step bound `ruzzoSubSteps M sExpr n`. -/
noncomputable def ruzzoSubSteps (M : RuzzoATM) (sExpr : ParamExpr) (n : ℕ) : ℕ :=
  2000 * (max 1 M.numRegs + 20) *
    (2 * (ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 (sExpr.eval n)) ^ max 1 M.numRegs)) + 50) ^ 2

/-- Explicit sub-program register-peak bound `ruzzoSubPeak M sExpr n`. -/
noncomputable def ruzzoSubPeak (M : RuzzoATM) (sExpr : ParamExpr) (n : ℕ) : ℕ :=
  2 * (ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 (sExpr.eval n)) ^ max 1 M.numRegs)) + 100

private theorem unpackListNat_snd_eq (B_s m u : ℕ) :
    (unpackListNat B_s m u).2 = u / B_s ^ m := by
  induction m generalizing u with
  | zero => simp [unpackListNat]
  | succ k ih => dsimp [unpackListNat]; rw [ih (u / B_s), Nat.div_div_eq_div_mul, pow_succ, mul_comm B_s]

private theorem ruzzoPackSameProg_runs (M : RuzzoATM) (n S_eff u : ℕ)
    (w : List Bool) (ip : ℕ) (rA : Fin (7 + ruzzoAuxRegs M + 12) → ℕ)
    (ds' : List ℕ) (pc' : ℕ)
    {Pcap K : ℕ} (hrAK : maxRegVal rA ≤ K) (hPK : Pcap ≤ K)
    (hBP : ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs) ≤ Pcap)
    (hA0 : rA (uL (rzU 0)) = n) (hA1 : rA (uL (rzU 1)) = ip) (hA2 : rA (uL (rzU 2)) = u)
    (hA6 : rA (uL (rzU 6)) = ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    (hA7 : rA (uL (rzU 7)) = n + 1) (hA8 : rA (uL (rzU 8)) = 2 ^ max 1 S_eff)
    (hA16 : rA (uL (rzU 16)) = pc') (hpc'lt : pc' < M.prog.length + 1)
    (hds' : ∀ i < max 1 M.numRegs, ds'.getD i 0 < 2 ^ max 1 S_eff)
    (hAregs : ∀ i : Fin (max 1 M.numRegs), rA (uL (rzU (19 + i.val))) = ds'.getD i.val 0) :
    let B_s := 2 ^ max 1 S_eff; let m := max 1 M.numRegs
    let B := ruzzoSizeCoeff M * ((n + 1) * B_s ^ m)
    WRuns (ruzzoPackSameProg M) w ip rA true ip
      (fun r' => r' (uL (rzU 3)) = 1 ∧
        r' (uL (rzU 4)) = ruzzoPackState M n B_s ds' pc' 0 ∧
        r' (uL (rzU 5)) = ruzzoPackState M n B_s ds' pc' 0 ∧
        r' (uL (rzU 0)) = n ∧ r' (uL (rzU 1)) = ip ∧ r' (uL (rzU 2)) = u ∧ r' (uL (rzU 6)) = B)
      ((m + 5) * 70 * (Pcap + 5) ^ 2) K := by
  intro B_s m B
  change ruzzoSizeCoeff M * ((n + 1) * B_s ^ m) ≤ Pcap at hBP
  change rA (uL (rzU 8)) = B_s at hA8
  obtain ⟨hBs2, h1B, hnB, hCMB, _, hBsB, _, hp1, _, _, _⟩ := ruzzoStride_bounds M n S_eff
  change 2 ≤ B_s at hBs2; change 1 ≤ B at h1B; change n + 1 ≤ B at hnB
  change ruzzoSizeCoeff M * (n + 1) ≤ B at hCMB; change B_s ≤ B at hBsB
  have hCM6 : 6 ≤ ruzzoSizeCoeff M := ruzzoSizeCoeff_pos M
  have h1p : 1 ≤ (Pcap + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hP2_le : Pcap + 5 ≤ (Pcap + 5) ^ 2 := Nat.le_self_pow (by decide) _
  have hpc'B : pc' ≤ B := by
    have h1' : pc' ≤ ruzzoSizeCoeff M := by omega
    calc pc' ≤ ruzzoSizeCoeff M := h1'
      _ = ruzzoSizeCoeff M * (1 * 1) := by ring
      _ ≤ B := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.succ_pos n) (Nat.one_le_pow _ _ (by omega)))
  have hn_pc'_B : (n + 1) * pc' ≤ B := by
    have : pc' ≤ ruzzoSizeCoeff M := by omega
    calc (n + 1) * pc' ≤ (n + 1) * ruzzoSizeCoeff M := Nat.mul_le_mul_left _ this
      _ = ruzzoSizeCoeff M * ((n + 1) * 1) := by ring
      _ ≤ B := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega)))
  have hn_pc_add : n + 1 + pc' ≤ B := by
    rcases n with _ | n'
    · have hBsm2 : 2 ≤ B_s ^ m := le_trans hBs2 (Nat.le_self_pow (by dsimp [m]; omega) _)
      calc 0 + 1 + pc' ≤ 2 * ruzzoSizeCoeff M := by omega
        _ ≤ B := by dsimp [B]; rw [Nat.one_mul, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hBsm2
    · exact le_trans (by omega : n' + 1 + 1 + pc' ≤ (n' + 2) + ruzzoSizeCoeff M)
        (le_trans (add_le_mul_of_two (by omega : 2 ≤ n' + 2) (by omega : 2 ≤ ruzzoSizeCoeff M))
          (by rw [Nat.mul_comm]; exact hCMB))
  have hpk_lt : ruzzoPackState M n B_s ds' pc' 0 < B := ruzzoPackState_lt M hds' hpc'lt (by decide)
  unfold ruzzoPackSameProg
  have q1 := (wConstU_runs (rzU 3) 1 w ip rA).mono (fun _ h => h) le_rfl
    (max_le hrAK (le_trans h1B (le_trans hBP hPK)))
  refine WRuns.seq_step q1 (S₂ := (m + 4) * 70 * (Pcap + 5) ^ 2)
    (fun rB hB hBK => ?_) (by nlinarith only [h1p])
  have hB0 : rB (uL (rzU 0)) = n := (userUpd_ne hB (rzU_ne)).trans hA0
  have hB1 : rB (uL (rzU 1)) = ip := (userUpd_ne hB (rzU_ne)).trans hA1
  have hB2 : rB (uL (rzU 2)) = u := (userUpd_ne hB (rzU_ne)).trans hA2
  have hB3 : rB (uL (rzU 3)) = 1 := userUpd_self hB
  have hB6 : rB (uL (rzU 6)) = B := (userUpd_ne hB (rzU_ne)).trans hA6
  have hB7 : rB (uL (rzU 7)) = n + 1 := (userUpd_ne hB (rzU_ne)).trans hA7
  have hB8 : rB (uL (rzU 8)) = B_s := (userUpd_ne hB (rzU_ne)).trans hA8
  have hB16 : rB (uL (rzU 16)) = pc' := (userUpd_ne hB (rzU_ne)).trans hA16
  have hBregs : ∀ i : Fin m, rB (uL (rzU (19 + i.val))) = ds'.getD i.val 0 :=
    fun i => (userUpd_ne hB (rzU_ne (by omega))).trans (hAregs i)
  have q2 := (wMulU_runs (rzU 14) (rzU 7) (rzU 16) w ip rB).mono (fun _ h => h) le_rfl
    (max_le hBK (by rw [hB7, hB16]; exact le_trans hn_pc'_B (le_trans hBP hPK)))
  refine WRuns.seq_step q2 (S₂ := (m + 3) * 70 * (Pcap + 5) ^ 2) (fun rC hC hCK => ?_)
    (by rw [hB7, hB16]; have hnP : n + 1 ≤ Pcap := le_trans hnB hBP
        have hpcP : pc' ≤ Pcap := le_trans hpc'B hBP; nlinarith only [hnP, hpcP, h1p])
  have hC0 : rC (uL (rzU 0)) = n := (userUpd_ne hC (rzU_ne)).trans hB0
  have hC1 : rC (uL (rzU 1)) = ip := (userUpd_ne hC (rzU_ne)).trans hB1
  have hC2 : rC (uL (rzU 2)) = u := (userUpd_ne hC (rzU_ne)).trans hB2
  have hC3 : rC (uL (rzU 3)) = 1 := (userUpd_ne hC (rzU_ne)).trans hB3
  have hC6 : rC (uL (rzU 6)) = B := (userUpd_ne hC (rzU_ne)).trans hB6
  have hC8 : rC (uL (rzU 8)) = B_s := (userUpd_ne hC (rzU_ne)).trans hB8
  have hC14 : rC (uL (rzU 14)) = (n + 1) * pc' := by rw [userUpd_self hC, hB7, hB16]
  have hCregs : ∀ i : Fin m, rC (uL (rzU (19 + i.val))) = ds'.getD i.val 0 :=
    fun i => (userUpd_ne hC (rzU_ne (by omega))).trans (hBregs i)
  have hfold : packFoldVal rC (rC (uL (rzU 14))) (ruzzoPackItems M) = ruzzoPackState M n B_s ds' pc' 0 := by
    dsimp only [ruzzoPackItems]
    rw [packFoldVal_constReg_reverse rC (rzU 8) (fun i : Fin m => rzU (19 + i.val)), hC14, hC8]
    simp_rw [hCregs]; rfl
  have q3 := wPackList_runs (rzU 14) (rzU 15) (rzU_ne) (ruzzoPackItems M) w ip rC (Pcap := Pcap)
    hCK hPK
    (fun p hp => by
      simp only [ruzzoPackItems, List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hp
      rcases hp with ⟨_, rfl⟩; simp only [RadixSpec.val, hC8]; exact le_trans (by decide : 1 ≤ 2) hBs2)
    (fun p hp => by
      simp only [ruzzoPackItems, List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hp
      rcases hp with ⟨i, rfl⟩
      refine ⟨rzU_ne (by omega), rzU_ne (by omega), ?_, fun r hr => by
        cases hr; exact ⟨rzU_ne, rzU_ne, by rw [hC8]; exact le_trans hBsB hBP⟩⟩
      rw [hCregs i]; exact le_trans (hds' i.val i.isLt).le (le_trans hBsB hBP))
    (fun p hp c hc => by
      simp only [ruzzoPackItems, List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hp
      rcases hp with ⟨_, rfl⟩; cases hc)
    (by rw [hfold]; exact le_trans hpk_lt.le hBP)
  have hLenP : (ruzzoPackItems M).length = m := by simp [ruzzoPackItems, m]
  refine WRuns.seq_step q3 (S₂ := 40 * (Pcap + 5)) (fun rD ⟨hD14, hDk⟩ hDK => ?_)
    (by rw [hLenP]; nlinarith only [hP2_le, h1p])
  have hD0 : rD (uL (rzU 0)) = n := (hDk (rzU 0) (rzU_ne) (rzU_ne)).trans hC0
  have hD1 : rD (uL (rzU 1)) = ip := (hDk (rzU 1) (rzU_ne) (rzU_ne)).trans hC1
  have hD2 : rD (uL (rzU 2)) = u := (hDk (rzU 2) (rzU_ne) (rzU_ne)).trans hC2
  have hD3 : rD (uL (rzU 3)) = 1 := (hDk (rzU 3) (rzU_ne) (rzU_ne)).trans hC3
  have hD6 : rD (uL (rzU 6)) = B := (hDk (rzU 6) (rzU_ne) (rzU_ne)).trans hC6
  have hD14' : rD (uL (rzU 14)) = ruzzoPackState M n B_s ds' pc' 0 := hD14.trans hfold
  have q4 := (wCopyU_runs (rzU 4) (rzU 14) w ip rD).mono (fun _ h => h) le_rfl hDK
  refine WRuns.seq_step q4 (S₂ := 20 * (Pcap + 5)) (fun rE hE hEK => ?_)
    (by rw [hD14']; have : ruzzoPackState M n B_s ds' pc' 0 ≤ Pcap := le_trans hpk_lt.le hBP; omega)
  have hE0 : rE (uL (rzU 0)) = n := (userUpd_ne hE (rzU_ne)).trans hD0
  have hE1 : rE (uL (rzU 1)) = ip := (userUpd_ne hE (rzU_ne)).trans hD1
  have hE2 : rE (uL (rzU 2)) = u := (userUpd_ne hE (rzU_ne)).trans hD2
  have hE3 : rE (uL (rzU 3)) = 1 := (userUpd_ne hE (rzU_ne)).trans hD3
  have hE4 : rE (uL (rzU 4)) = ruzzoPackState M n B_s ds' pc' 0 := by rw [userUpd_self hE, hD14']
  have hE6 : rE (uL (rzU 6)) = B := (userUpd_ne hE (rzU_ne)).trans hD6
  have hE14 : rE (uL (rzU 14)) = ruzzoPackState M n B_s ds' pc' 0 := (userUpd_ne hE (rzU_ne)).trans hD14'
  exact (wCopyU_runs (rzU 5) (rzU 14) w ip rE).mono (fun r' hF =>
    ⟨(userUpd_ne hF (rzU_ne)).trans hE3, (userUpd_ne hF (rzU_ne)).trans hE4,
     by rw [userUpd_self hF, hE14], (userUpd_ne hF (rzU_ne)).trans hE0,
     (userUpd_ne hF (rzU_ne)).trans hE1, (userUpd_ne hF (rzU_ne)).trans hE2,
     (userUpd_ne hF (rzU_ne)).trans hE6⟩)
    (by rw [hE14]; have : ruzzoPackState M n B_s ds' pc' 0 ≤ Pcap := le_trans hpk_lt.le hBP; omega) hEK

private theorem ruzzoFinishDet_runs (M : RuzzoATM) (S_eff u : ℕ) (x w : List Bool) (ip : ℕ)
    (rA : Fin (7 + ruzzoAuxRegs M + 12) → ℕ)
    (ds' : List ℕ) (pc' : ℕ)
    (hstp : ruzzoStepPure M x (2 ^ max 1 S_eff) u =
      (false, ruzzoPackState M x.length (2 ^ max 1 S_eff) ds' pc' 0,
        ruzzoPackState M x.length (2 ^ max 1 S_eff) ds' pc' 0))
    (hpc'lt : pc' < M.prog.length + 1)
    (hds' : ∀ i < max 1 M.numRegs, ds'.getD i 0 < 2 ^ max 1 S_eff)
    {Pcap K : ℕ} (hrAK : maxRegVal rA ≤ K) (hPK : Pcap ≤ K)
    (hBP : ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs) ≤ Pcap)
    (hA0 : rA (uL (rzU 0)) = x.length) (hA1 : rA (uL (rzU 1)) = ip) (hA2 : rA (uL (rzU 2)) = u)
    (hA6 : rA (uL (rzU 6)) = ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    (hA7 : rA (uL (rzU 7)) = x.length + 1) (hA8 : rA (uL (rzU 8)) = 2 ^ max 1 S_eff)
    (hAregs : ∀ i : Fin (max 1 M.numRegs), rA (uL (rzU (19 + i.val))) = ds'.getD i.val 0) :
    let B_s := 2 ^ max 1 S_eff; let m := max 1 M.numRegs
    let B := ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ m)
    WRuns (wConstU (rzU 16) pc' ;; ruzzoPackSameProg M) w ip rA true ip
      (fun r' => (r' (uL (rzU 3)) = 0 ↔ (ruzzoStepPure M x B_s u).1 = true) ∧
        r' (uL (rzU 4)) = (ruzzoStepPure M x B_s u).2.1 ∧
        r' (uL (rzU 5)) = (ruzzoStepPure M x B_s u).2.2 ∧
        r' (uL (rzU 0)) = x.length ∧ r' (uL (rzU 1)) = ip ∧ r' (uL (rzU 2)) = u ∧ r' (uL (rzU 6)) = B)
      ((m + 6) * 70 * (Pcap + 5) ^ 2) K := by
  intro B_s m B
  obtain ⟨_, h1B, _, _, _, _, _, hp1, _, _, _⟩ := ruzzoStride_bounds M x.length S_eff
  have h1p : 1 ≤ (Pcap + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hpc'B : pc' ≤ B := by
    have h1' : pc' ≤ ruzzoSizeCoeff M := by omega
    calc pc' ≤ ruzzoSizeCoeff M := h1'
      _ = ruzzoSizeCoeff M * (1 * 1) := by ring
      _ ≤ B := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.succ_pos x.length) (Nat.one_le_pow _ _ (by omega)))
  have hpc'P : pc' ≤ Pcap := le_trans hpc'B hBP
  have q0 := (wConstU_runs (rzU 16) pc' w ip rA).mono (fun _ h => h) le_rfl
    (max_le hrAK (le_trans hpc'P hPK))
  refine WRuns.seq_step q0 (S₂ := (m + 5) * 70 * (Pcap + 5) ^ 2)
    (fun rB hB hBK => ?_) (by nlinarith only [hpc'P, h1p])
  refine (ruzzoPackSameProg_runs M x.length S_eff u w ip rB ds' pc' hBK hPK hBP
    ((userUpd_ne hB (rzU_ne)).trans hA0) ((userUpd_ne hB (rzU_ne)).trans hA1)
    ((userUpd_ne hB (rzU_ne)).trans hA2) ((userUpd_ne hB (rzU_ne)).trans hA6)
    ((userUpd_ne hB (rzU_ne)).trans hA7) ((userUpd_ne hB (rzU_ne)).trans hA8) (userUpd_self hB)
    hpc'lt hds' (fun i => (userUpd_ne hB (rzU_ne (by omega))).trans (hAregs i))).mono
    (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
      ⟨by rw [o3, hstp]; simp, by rw [o4, hstp], by rw [o5, hstp], o0, o1', o2, o6⟩) le_rfl le_rfl

private theorem ruzzoSetReg_eq (M : RuzzoATM) (ds : List ℕ) (hlen : ds.length = max 1 M.numRegs)
    (dst : Fin M.numRegs) (val : ℕ) (rA : Fin (7 + ruzzoAuxRegs M + 12) → ℕ)
    (hne : ∀ i : Fin (max 1 M.numRegs), i.val ≠ dst.val →
      rA (uL (rzU (19 + i.val))) = ds.getD i.val 0)
    (heq : rA (uL (rzU (19 + dst.val))) = val) :
    ∀ i : Fin (max 1 M.numRegs), rA (uL (rzU (19 + i.val))) =
      (ds.set dst.val val).getD i.val 0 := by
  intro i
  have hdst : dst.val < ds.length := by have := dst.isLt; omega
  by_cases hid : i.val = dst.val
  · have hi : i.val < max 1 M.numRegs := i.isLt
    have hdl : dst.val < M.numRegs := dst.isLt
    have hfi : rzU (M := M) (19 + i.val) (hk := by dsimp [ruzzoAuxRegs]; omega) =
        rzU (M := M) (19 + dst.val) (hk := by dsimp [ruzzoAuxRegs]; omega) := Fin.ext (by simp [hid])
    rw [hfi, heq, hid, List.getD_eq_getElem?_getD, List.getElem?_set_self hdst, Option.getD_some]
  · rw [hne i hid]; simp_rw [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (Ne.symm hid)]

private theorem ruzzoStepModFinish_runs (M : RuzzoATM) (S_eff u : ℕ) (x w : List Bool) (ip : ℕ)
    (rA : Fin (7 + ruzzoAuxRegs M + 12) → ℕ)
    (dst : Fin M.numRegs) (srcReg : Fin (7 + ruzzoAuxRegs M))
    (_hsN : srcReg ≠ rzU (19 + dst.val)) (rawVal q : ℕ)
    {Pcap K : ℕ} (hsrc : rA (uL srcReg) = rawVal) (hrawP : rawVal ≤ Pcap)
    (hrAK : maxRegVal rA ≤ K) (hPK : Pcap ≤ K)
    (hBP : ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs) ≤ Pcap)
    (hA0 : rA (uL (rzU 0)) = x.length) (hA1 : rA (uL (rzU 1)) = ip) (hA2 : rA (uL (rzU 2)) = u)
    (hA6 : rA (uL (rzU 6)) = ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    (hA7 : rA (uL (rzU 7)) = x.length + 1) (hA8 : rA (uL (rzU 8)) = 2 ^ max 1 S_eff)
    (hAregs : ∀ i : Fin (max 1 M.numRegs), rA (uL (rzU (19 + i.val))) =
      (ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).ds.getD i.val 0)
    (hstLen : (ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).ds.length = max 1 M.numRegs)
    (hstDs : ∀ i < max 1 M.numRegs,
      (ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).ds.getD i 0 < 2 ^ max 1 S_eff)
    (hstp : ruzzoStepPure M x (2 ^ max 1 S_eff) u =
      (false,
        ruzzoPackState M x.length (2 ^ max 1 S_eff)
          ((ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).ds.set dst.val (rawVal % 2 ^ max 1 S_eff))
          (clampPC M q) 0,
        ruzzoPackState M x.length (2 ^ max 1 S_eff)
          ((ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).ds.set dst.val (rawVal % 2 ^ max 1 S_eff))
          (clampPC M q) 0)) :
    let B_s := 2 ^ max 1 S_eff; let m := max 1 M.numRegs
    let B := ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ m)
    WRuns (wDivModU true (rzU (19 + dst.val)) srcReg (rzU 8) ;;
        wConstU (rzU 16) (clampPC M q) ;; ruzzoPackSameProg M) w ip rA true ip
      (fun r' => (r' (uL (rzU 3)) = 0 ↔ (ruzzoStepPure M x B_s u).1 = true) ∧
        r' (uL (rzU 4)) = (ruzzoStepPure M x B_s u).2.1 ∧
        r' (uL (rzU 5)) = (ruzzoStepPure M x B_s u).2.2 ∧
        r' (uL (rzU 0)) = x.length ∧ r' (uL (rzU 1)) = ip ∧ r' (uL (rzU 2)) = u ∧ r' (uL (rzU 6)) = B)
      ((m + 6) * 70 * (Pcap + 5) ^ 2 + 90 * (Pcap + 5) ^ 2) K := by
  intro B_s m B
  set st := ruzzoUnpackState M x.length B_s u
  obtain ⟨_, _, _, _, _, hBsB, _, _, _, _, _⟩ := ruzzoStride_bounds M x.length S_eff
  have hBsP : B_s ≤ Pcap := le_trans hBsB hBP
  have qm := (wDivModU_runs true (rzU (19 + dst.val)) srcReg (rzU 8) w ip rA).mono
    (fun _ h => h) le_rfl hrAK
  refine WRuns.seq_step qm (S₂ := (m + 6) * 70 * (Pcap + 5) ^ 2) (fun rB hB hBK => ?_)
    (by rw [hsrc, hA8]
        change 40 * (rawVal + 1) * (rawVal + B_s + 1) + 20 + (m + 6) * 70 * (Pcap + 5) ^ 2 ≤
          (m + 6) * 70 * (Pcap + 5) ^ 2 + 90 * (Pcap + 5) ^ 2
        have hmul : (rawVal + 1) * (rawVal + B_s + 1) ≤ (Pcap + 5) * (2 * (Pcap + 5)) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h40 : 40 * (rawVal + 1) * (rawVal + B_s + 1) ≤ 80 * (Pcap + 5) ^ 2 := by
          rw [Nat.mul_assoc]; nlinarith only [hmul]
        have h5p : 5 ≤ Pcap + 5 := Nat.le_add_left 5 Pcap
        have h25p : 25 ≤ (Pcap + 5) ^ 2 := by nlinarith only [h5p]
        linarith only [h40, h25p])
  have hBval : rB (uL (rzU (19 + dst.val))) = rawVal % B_s := by
    rw [userUpd_self hB, hsrc, hA8]; rfl
  have hdstDs : ∀ i < m, (st.ds.set dst.val (rawVal % B_s)).getD i 0 < B_s := by
    intro i hi
    rw [getD_set_nat]
    have hdst : dst.val < st.ds.length := by have := dst.isLt; omega
    split_ifs with hif
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact hstDs i hi
  refine ruzzoFinishDet_runs M S_eff u x w ip rB (st.ds.set dst.val (rawVal % B_s)) (clampPC M q)
    hstp (by dsimp [clampPC]; omega) hdstDs hBK hPK hBP
    ((userUpd_ne hB (rzU_ne (by omega))).trans hA0) ((userUpd_ne hB (rzU_ne (by omega))).trans hA1)
    ((userUpd_ne hB (rzU_ne (by omega))).trans hA2) ((userUpd_ne hB (rzU_ne (by omega))).trans hA6)
    ((userUpd_ne hB (rzU_ne (by omega))).trans hA7) ((userUpd_ne hB (rzU_ne (by omega))).trans hA8)
    (ruzzoSetReg_eq M st.ds hstLen dst (rawVal % B_s) rB
      (fun i hid => (userUpd_ne hB (rzU_ne (by omega))).trans (hAregs i)) hBval)

private theorem rz_step_add_le (c1 c2 cout : ℕ) {x m P2 W : ℕ}
    (hx : x ≤ c1 * P2) (hPm : P2 ≤ (m + 20) * P2 * W) (hc : c1 + c2 ≤ cout := by decide) :
    x + c2 * (m + 20) * P2 * W ≤ cout * (m + 20) * P2 * W := by
  have hx' : x ≤ c1 * (m + 20) * P2 * W :=
    le_trans hx (le_trans (Nat.mul_le_mul_left c1 hPm) (le_of_eq (by ring)))
  calc x + c2 * (m + 20) * P2 * W
      ≤ c1 * (m + 20) * P2 * W + c2 * (m + 20) * P2 * W := Nat.add_le_add_right hx' _
    _ = (c1 + c2) * (m + 20) * P2 * W := by ring
    _ ≤ cout * (m + 20) * P2 * W :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))

private theorem rz_branch_step_le {x k cM c1 cout m P2 W : ℕ} (hk : k ≤ m + 20)
    (h1W : 1 ≤ W) (hPm : P2 ≤ (m + 20) * P2 * W) (hx : x ≤ c1 * P2) (hc : cM + c1 ≤ cout) :
    x + k * cM * P2 ≤ cout * (m + 20) * P2 * W := by
  have hm : k * cM * P2 ≤ cM * (m + 20) * P2 * W :=
    calc k * cM * P2 ≤ (m + 20) * cM * P2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
      _ = cM * ((m + 20) * P2) := by ring
      _ ≤ cM * ((m + 20) * P2 * W) := Nat.mul_le_mul_left cM (Nat.le_mul_of_pos_right _ h1W)
      _ = cM * (m + 20) * P2 * W := by ring
  have hx' : x ≤ c1 * (m + 20) * P2 * W :=
    le_trans hx (le_trans (Nat.mul_le_mul_left c1 hPm) (le_of_eq (by ring)))
  calc x + k * cM * P2
      ≤ c1 * (m + 20) * P2 * W + cM * (m + 20) * P2 * W := Nat.add_le_add hx' hm
    _ = (cM + c1) * (m + 20) * P2 * W := by ring
    _ ≤ cout * (m + 20) * P2 * W :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))

private theorem rz_two_m_step_le {k cout m P2 W : ℕ} (hk : k ≤ 2 * (m + 20))
    (h1W : 1 ≤ W) (hc : 140 ≤ cout) :
    k * 70 * P2 ≤ cout * (m + 20) * P2 * W := by
  have hm_mw : (m + 20) * P2 ≤ (m + 20) * P2 * W := Nat.le_mul_of_pos_right _ h1W
  calc k * 70 * P2 ≤ 2 * (m + 20) * 70 * P2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 70 hk)
    _ = 140 * ((m + 20) * P2) := by ring
    _ ≤ 140 * ((m + 20) * P2 * W) := Nat.mul_le_mul_left 140 hm_mw
    _ = 140 * (m + 20) * P2 * W := by ring
    _ ≤ cout * (m + 20) * P2 * W :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))

private theorem ruzzoBranchProg_runs (M : RuzzoATM) (S_eff u : ℕ) (isUniv : Bool)
    (q₀ q₁ : ℕ) (x w : List Bool) (ip : ℕ)
    (r11 rg : Fin (7 + ruzzoAuxRegs M + 12) → ℕ) (hp11 : PresBelow 7 rg r11)
    (ds : List ℕ) (hds : ∀ i < max 1 M.numRegs, ds.getD i 0 < 2 ^ max 1 S_eff)
    {Pcap K : ℕ} (hr11K : maxRegVal r11 ≤ K) (hPK : Pcap ≤ K) (hKpos : 1 ≤ K)
    (hBP : ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs) ≤ Pcap)
    (h0 : rg (uL (rzU 0)) = x.length) (h1 : rg (uL (rzU 1)) = ip)
    (h2 : rg (uL (rzU 2)) = u)
    (h6 : rg (uL (rzU 6)) = ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    (h11_7 : r11 (uL (rzU 7)) = x.length + 1) (h11_8 : r11 (uL (rzU 8)) = 2 ^ max 1 S_eff)
    (h11_regs : ∀ i : Fin (max 1 M.numRegs), r11 (uL (rzU (19 + i.val))) = ds.getD i.val 0) :
    let B_s := 2 ^ max 1 S_eff; let m := max 1 M.numRegs
    let B := ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ m)
    WRuns (ruzzoBranchProg M isUniv q₀ q₁) w ip r11 true ip
      (fun r' => (r' (uL (rzU 3)) = 0 ↔ isUniv = true) ∧
        r' (uL (rzU 4)) = ruzzoPackState M x.length B_s ds (clampPC M q₀) 0 ∧
        r' (uL (rzU 5)) = ruzzoPackState M x.length B_s ds (clampPC M q₁) 0 ∧
        r' (uL (rzU 0)) = x.length ∧ r' (uL (rzU 1)) = ip ∧ r' (uL (rzU 2)) = u ∧ r' (uL (rzU 6)) = B)
      ((2 * m + 7) * 70 * (Pcap + 5) ^ 2) K := by
  intro B_s m B
  change ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ m) ≤ Pcap at hBP
  have h1p : 1 ≤ (Pcap + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h11_0 : r11 (uL (rzU 0)) = x.length := (presBelow_rzU hp11 0).trans h0
  have h11_1 : r11 (uL (rzU 1)) = ip := (presBelow_rzU hp11 1).trans h1
  have h11_2 : r11 (uL (rzU 2)) = u := (presBelow_rzU hp11 2).trans h2
  have h11_6 : r11 (uL (rzU 6)) = B := (presBelow_rzU hp11 6).trans h6
  unfold ruzzoBranchProg
  have q1 := (wConstU_runs (rzU 3) (if isUniv then 0 else 1) w ip r11).mono
    (fun _ h => h) le_rfl (max_le hr11K (by split_ifs <;> omega))
  refine WRuns.seq_step q1 (S₂ := (2 * m + 6) * 70 * (Pcap + 5) ^ 2) (fun r12 hr12 h12K => ?_)
    (by have hm_eq : (2 * m + 7) * 70 * (Pcap + 5) ^ 2 =
            (2 * m + 6) * 70 * (Pcap + 5) ^ 2 + 70 * (Pcap + 5) ^ 2 := by ring
        split_ifs <;> nlinarith only [h1p, hm_eq])
  have h12_3 : r12 (uL (rzU 3)) = if isUniv then 0 else 1 := userUpd_self hr12
  have h12_0 : r12 (uL (rzU 0)) = x.length := (userUpd_ne hr12 rzU_ne).trans h11_0
  have h12_1 : r12 (uL (rzU 1)) = ip := (userUpd_ne hr12 rzU_ne).trans h11_1
  have h12_2 : r12 (uL (rzU 2)) = u := (userUpd_ne hr12 rzU_ne).trans h11_2
  have h12_6 : r12 (uL (rzU 6)) = B := (userUpd_ne hr12 rzU_ne).trans h11_6
  have h12_7 : r12 (uL (rzU 7)) = x.length + 1 := (userUpd_ne hr12 (rzU_ne)).trans h11_7
  have h12_8 : r12 (uL (rzU 8)) = B_s := (userUpd_ne hr12 (rzU_ne)).trans h11_8
  have h12_regs : ∀ i : Fin m, r12 (uL (rzU (19 + i.val))) = ds.getD i.val 0 :=
    fun i => (userUpd_ne hr12 (rzU_ne (by omega))).trans (h11_regs i)
  have hq0 : clampPC M q₀ < M.prog.length + 1 := by dsimp [clampPC]; omega
  have hq1 : clampPC M q₁ < M.prog.length + 1 := by dsimp [clampPC]; omega
  have q2 := ruzzoPackSlice_runs M x.length S_eff (clampPC M q₀) hq0 ds hds (rzU 4) (Or.inl rfl)
    w ip r12 h12_7 h12_8 h12_regs h12K hPK hBP
  refine WRuns.seq_step q2 (S₂ := (m + 3) * 70 * (Pcap + 5) ^ 2) (fun r13 ⟨h13_4, h13k⟩ h13K => ?_)
    (by dsimp only [m]; nlinarith only [h1p])
  have h13_0 : r13 (uL (rzU 0)) = x.length := (h13k (rzU 0) rzU_ne rzU_ne rzU_ne).trans h12_0
  have h13_1 : r13 (uL (rzU 1)) = ip := (h13k (rzU 1) rzU_ne rzU_ne rzU_ne).trans h12_1
  have h13_2 : r13 (uL (rzU 2)) = u := (h13k (rzU 2) rzU_ne rzU_ne rzU_ne).trans h12_2
  have h13_3 : r13 (uL (rzU 3)) = if isUniv then 0 else 1 :=
    (h13k (rzU 3) rzU_ne rzU_ne rzU_ne).trans h12_3
  have h13_6 : r13 (uL (rzU 6)) = B := (h13k (rzU 6) rzU_ne rzU_ne rzU_ne).trans h12_6
  have h13_7 : r13 (uL (rzU 7)) = x.length + 1 := (h13k (rzU 7) rzU_ne rzU_ne rzU_ne).trans h12_7
  have h13_8 : r13 (uL (rzU 8)) = B_s := (h13k (rzU 8) rzU_ne rzU_ne rzU_ne).trans h12_8
  have h13_regs : ∀ i : Fin m, r13 (uL (rzU (19 + i.val))) = ds.getD i.val 0 :=
    fun i => (h13k _ (rzU_ne (by omega)) (rzU_ne (by omega)) (rzU_ne (by omega))).trans (h12_regs i)
  exact (ruzzoPackSlice_runs M x.length S_eff (clampPC M q₁) hq1 ds hds (rzU 5) (Or.inr rfl)
    w ip r13 h13_7 h13_8 h13_regs h13K hPK hBP).mono (fun r' ⟨h14_5, h14k⟩ =>
      ⟨by rw [h14k (rzU 3) rzU_ne rzU_ne rzU_ne, h13_3]; cases isUniv <;> simp,
       by rw [h14k (rzU 4) rzU_ne rzU_ne rzU_ne, h13_4], h14_5,
       (h14k (rzU 0) rzU_ne rzU_ne rzU_ne).trans h13_0, (h14k (rzU 1) rzU_ne rzU_ne rzU_ne).trans h13_1,
       (h14k (rzU 2) rzU_ne rzU_ne rzU_ne).trans h13_2, (h14k (rzU 6) rzU_ne rzU_ne rzU_ne).trans h13_6⟩)
    (by dsimp only [m]; nlinarith only [h1p]) le_rfl

private def ruzzoIsDet {R : ℕ} : Instr R → Bool
  | .setConst _ _ _ | .copy _ _ _ | .loadLen _ _ | .shlBit _ _ _ | .shr _ _ | .inc _ _ | .dec _ _ => true
  | _ => false

private theorem ruzzoDetInstrProg_runs (M : RuzzoATM) (S_eff u : ℕ) (x : Word) (tail : List Bool) (ip : ℕ)
    (hu : u < ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    (r11 rg : Fin (7 + ruzzoAuxRegs M + 12) → ℕ)
    (h0 : rg (uL (rzU 0)) = x.length) (h1 : rg (uL (rzU 1)) = ip) (h2 : rg (uL (rzU 2)) = u)
    (h6 : rg (uL (rzU 6)) = ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    (hp11 : PresBelow 7 rg r11) (h11_7 : r11 (uL (rzU 7)) = x.length + 1)
    (h11_8 : r11 (uL (rzU 8)) = 2 ^ max 1 S_eff)
    (h11_regs : ∀ i : Fin (max 1 M.numRegs), r11 (uL (rzU (19 + i.val))) =
      (ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).ds.getD i.val 0)
    (hhf_ne : ¬ ((ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).hf = 1 ∨
      (ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).hf = 2))
    {K : ℕ} (h11K : maxRegVal r11 ≤ K)
    (hK_B : 2 * (ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)) +
      100 + 2 * x.length + 2 ≤ K) :
    let w := encInputPrefix x ++ tail; let B_s := 2 ^ max 1 S_eff; let m := max 1 M.numRegs
    let B := ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ m)
    let Pcap := 2 * B + 20; let st := ruzzoUnpackState M x.length B_s u
    ∀ (hpcLt : st.pc < M.prog.length) (ins : Instr M.numRegs), M.prog[st.pc] = ins →
      ruzzoIsDet ins = true →
      WRuns (ruzzoInstrProg M ins) w ip r11 true ip
        (fun r' => (r' (uL (rzU 3)) = 0 ↔ (ruzzoStepPure M x B_s u).1 = true) ∧
          r' (uL (rzU 4)) = (ruzzoStepPure M x B_s u).2.1 ∧ r' (uL (rzU 5)) = (ruzzoStepPure M x B_s u).2.2 ∧
          r' (uL (rzU 0)) = x.length ∧ r' (uL (rzU 1)) = ip ∧ r' (uL (rzU 2)) = u ∧ r' (uL (rzU 6)) = B)
        (920 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2)) K := by
  intro w B_s m B Pcap st hpcLt ins hins hdet
  have hhf_st : ¬ ((ruzzoUnpackState M x.length B_s u).hf = 1 ∨
    (ruzzoUnpackState M x.length B_s u).hf = 2) := hhf_ne
  obtain ⟨hBs2, h1B, hnB, hCMB, _, hBsB, hmCM, hp1, _, _, hc2B⟩ := ruzzoStride_bounds M x.length S_eff
  have h1CM : ruzzoSizeCoeff M ≤ B := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos x.length)) hCMB
  have hmB : m ≤ B := le_trans hmCM h1CM
  have hp1_B : M.prog.length + 1 ≤ B := le_trans hp1 h1CM
  have h1w : 1 ≤ w.length + 2 := by omega
  have h1p : 1 ≤ (Pcap + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h25p : 25 ≤ (Pcap + 5) ^ 2 := by nlinarith only [Nat.le_add_left 5 Pcap]
  have hP_sq : Pcap + 5 ≤ (Pcap + 5) ^ 2 := Nat.le_self_pow (by decide) _
  have hP2_leB : (B + 5) ^ 2 ≤ (Pcap + 5) ^ 2 := Nat.pow_le_pow_left (by dsimp [Pcap]; omega) 2
  have hm1 : 1 ≤ m + 20 := by omega
  have hP_mw : (Pcap + 5) ^ 2 ≤ (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hm1 h1w)) (le_of_eq (by ring))
  have hPw_mw : (Pcap + 5) ^ 2 * (w.length + 2) ≤ (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    le_trans (Nat.le_mul_of_pos_left _ hm1) (le_of_eq (by ring))
  have scale_mw : ∀ c : ℕ, c * (Pcap + 5) ^ 2 ≤ c * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    fun c => le_trans (Nat.mul_le_mul_left c hP_mw) (le_of_eq (by ring))
  have scale_B : ∀ c : ℕ, c * (B + 5) ^ 2 ≤ c * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    fun c => le_trans (Nat.mul_le_mul_left c hP2_leB) (scale_mw c)
  have scale_m : ∀ k c : ℕ, k ≤ m + 20 →
      k * c * (Pcap + 5) ^ 2 ≤ c * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) := fun k c hk =>
    calc k * c * (Pcap + 5) ^ 2 ≤ (m + 20) * c * (Pcap + 5) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
      _ = c * ((m + 20) * (Pcap + 5) ^ 2) := by ring
      _ ≤ c * ((m + 20) * (Pcap + 5) ^ 2 * (w.length + 2)) :=
          Nat.mul_le_mul_left c (Nat.le_mul_of_pos_right _ h1w)
      _ = c * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) := by ring
  have scale_coef : ∀ a b : ℕ, a ≤ b →
      a * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) ≤ b * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    fun _ _ hab => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hab))
  have h40_920 : 40 * (B + 5) ^ 2 ≤ 920 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    le_trans (scale_B 40) (scale_coef 40 920 (by decide))
  have hBP : B ≤ Pcap := by dsimp [Pcap]; omega
  have hPK : Pcap ≤ K := le_trans (by dsimp [Pcap, B, B_s, m]; omega) hK_B
  have hK_pos : 1 ≤ K := le_trans h1B (le_trans hBP hPK)
  have hst := ruzzoUnpack_bounds M (Nat.two_pow_pos (max 1 S_eff)) hu
  have hst_len : st.ds.length = max 1 M.numRegs := hst.1
  have h11_0 : r11 (uL (rzU 0)) = x.length := (presBelow_rzU hp11 0).trans h0
  have h11_1 : r11 (uL (rzU 1)) = ip := (presBelow_rzU hp11 1).trans h1
  have h11_2 : r11 (uL (rzU 2)) = u := (presBelow_rzU hp11 2).trans h2
  have h11_6 : r11 (uL (rzU 6)) = B := (presBelow_rzU hp11 6).trans h6
  have hgetP : M.prog[st.pc]? = some M.prog[st.pc] := List.getElem?_eq_getElem hpcLt
  cases ins with
  | accept | reject | checkInputBit _ _ _ | branchExist _ _ | branchUniv _ _ | goto _ | branchZero _ _ _
  | branchOdd _ _ _ => simp [ruzzoIsDet] at hdet
  | setConst dst v q =>
    unfold ruzzoInstrProg
    have hvLt : v < 2 ^ M.constBound := M.setConst_lt_constBound (List.mem_of_getElem? (hins ▸ hgetP))
    have hvB : v ≤ B := le_trans (le_trans hvLt.le hc2B) h1CM
    have hvP : v ≤ Pcap := le_trans hvB hBP
    have hstp : ruzzoStepPure M x B_s u =
        (false, ruzzoPackState M x.length B_s (st.ds.set dst.val (v % B_s)) (clampPC M q) 0,
          ruzzoPackState M x.length B_s (st.ds.set dst.val (v % B_s)) (clampPC M q) 0) := by
      unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins, ruzzoApplyDet]
    have q1 := (wConstU_runs (rzU 15) v w ip r11).mono (fun _ h => h) le_rfl (max_le h11K (le_trans hvP hPK))
    refine WRuns.seq_step q1 (S₂ := (m + 6) * 70 * (Pcap + 5) ^ 2 + 90 * (Pcap + 5) ^ 2)
      (fun r12 hr12 h12K => ?_)
      (by have hv10 : v + 1 ≤ 10 * (Pcap + 5) ^ 2 :=
            le_trans (by dsimp [Pcap]; omega : v + 1 ≤ 10 * (Pcap + 5)) (Nat.mul_le_mul_left 10 hP_sq)
          have h100 : v + 1 + 90 * (Pcap + 5) ^ 2 ≤ 100 * (Pcap + 5) ^ 2 := by nlinarith only [hv10]
          rw [Nat.add_left_comm, Nat.add_comm]
          exact rz_branch_step_le (by omega) h1w hP_mw h100 (by decide))
    exact (ruzzoStepModFinish_runs M S_eff u x w ip r12 dst (rzU 15) (rzU_ne (by omega)) v q
      (userUpd_self hr12) hvP h12K hPK hBP ((userUpd_ne hr12 (rzU_ne)).trans h11_0)
      ((userUpd_ne hr12 (rzU_ne)).trans h11_1) ((userUpd_ne hr12 (rzU_ne)).trans h11_2)
      ((userUpd_ne hr12 (rzU_ne)).trans h11_6) ((userUpd_ne hr12 (rzU_ne)).trans h11_7)
      ((userUpd_ne hr12 (rzU_ne)).trans h11_8)
      (fun i => (userUpd_ne hr12 (rzU_ne (by omega))).trans (h11_regs i))
      hst.1 hst.2.2.1 hstp).mono (fun _ h => h) le_rfl le_rfl
  | copy dst src q =>
    unfold ruzzoInstrProg
    have hsrcVal : st.ds.getD src.val 0 < B_s := hst.2.2.1 src.val (by omega)
    have hstp : ruzzoStepPure M x B_s u =
        (false, ruzzoPackState M x.length B_s (st.ds.set dst.val (st.ds.getD src.val 0 % B_s)) (clampPC M q) 0,
          ruzzoPackState M x.length B_s (st.ds.set dst.val (st.ds.getD src.val 0 % B_s)) (clampPC M q) 0) := by
      unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins, ruzzoApplyDet]
    have hmod_eq : st.ds.getD src.val 0 % B_s = st.ds.getD src.val 0 := Nat.mod_eq_of_lt hsrcVal
    have q1 := (wCopyU_runs (rzU 15) (rzU (19 + src.val)) w ip r11).mono (fun _ h => h) le_rfl h11K
    refine WRuns.seq_step q1 (S₂ := (m + 7) * 70 * (Pcap + 5) ^ 2) (fun r12 hr12 h12K => ?_)
      (by rw [h11_regs ⟨src.val, by omega⟩]
          have hsp : st.ds.getD src.val 0 ≤ B := le_trans hsrcVal.le hBsB
          have h20 : 14 * st.ds.getD src.val 0 + 10 ≤ 20 * (Pcap + 5) ^ 2 :=
            le_trans (by dsimp [Pcap]; omega : 14 * st.ds.getD src.val 0 + 10 ≤ 20 * (Pcap + 5))
              (Nat.mul_le_mul_left 20 hP_sq)
          exact rz_branch_step_le (by omega) h1w hP_mw h20 (by decide))
    have h12_15 : r12 (uL (rzU 15)) = st.ds.getD src.val 0 := by rw [userUpd_self hr12, h11_regs ⟨src.val, by omega⟩]
    have q2 := (wCopyU_runs (rzU (19 + dst.val)) (rzU 15) w ip r12).mono (fun _ h => h) le_rfl h12K
    refine WRuns.seq_step q2 (S₂ := (m + 6) * 70 * (Pcap + 5) ^ 2) (fun r13 hr13 h13K => ?_)
      (by rw [h12_15]; have hsp : st.ds.getD src.val 0 ≤ Pcap := le_trans hsrcVal.le (le_trans hBsB hBP)
          have hm_eq : (m + 7) * 70 * (Pcap + 5) ^ 2 = (m + 6) * 70 * (Pcap + 5) ^ 2 + 70 * (Pcap + 5) ^ 2 := by ring
          nlinarith only [hsp, hP_sq, h25p, hm_eq])
    have h13_val : r13 (uL (rzU (19 + dst.val))) = st.ds.getD src.val 0 % B_s := by
      rw [userUpd_self hr13, h12_15, hmod_eq]
    have hpres13 : ∀ v : Fin (7 + ruzzoAuxRegs M), v.val < 15 → r13 (uL v) = r11 (uL v) := fun v hv =>
      (userUpd_ne hr13 (fin_rzU_ne (by omega))).trans (userUpd_ne hr12 (fin_rzU_ne (by omega)))
    exact (ruzzoFinishDet_runs M S_eff u x w ip r13 (st.ds.set dst.val (st.ds.getD src.val 0 % B_s))
      (clampPC M q) hstp (by dsimp [clampPC]; omega)
      (fun i hi => by
        rw [getD_set_nat]
        have hdst : dst.val < st.ds.length := by have := dst.isLt; omega
        split_ifs <;> [exact Nat.mod_lt _ (Nat.two_pow_pos _); exact hst.2.2.1 i hi])
      h13K hPK hBP ((hpres13 (rzU 0) rzU_lt).trans h11_0) ((hpres13 (rzU 1) rzU_lt).trans h11_1)
      ((hpres13 (rzU 2) rzU_lt).trans h11_2) ((hpres13 (rzU 6) rzU_lt).trans h11_6)
      ((hpres13 (rzU 7) rzU_lt).trans h11_7) ((hpres13 (rzU 8) rzU_lt).trans h11_8)
      (ruzzoSetReg_eq M st.ds hst.1 dst _ r13 (fun i hid => (userUpd_ne hr13 (rzU_ne (by omega))).trans
        ((userUpd_ne hr12 (rzU_ne (by omega))).trans (h11_regs i))) h13_val)).mono (fun _ h => h) le_rfl le_rfl
  | loadLen dst q =>
    unfold ruzzoInstrProg
    have hstp : ruzzoStepPure M x B_s u =
        (false, ruzzoPackState M x.length B_s (st.ds.set dst.val (x.length % B_s)) (clampPC M q) 0,
          ruzzoPackState M x.length B_s (st.ds.set dst.val (x.length % B_s)) (clampPC M q) 0) := by
      unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins, ruzzoApplyDet]
    exact (ruzzoStepModFinish_runs M S_eff u x w ip r11 dst (rzU 0) (rzU_ne (by omega)) x.length q
      h11_0 (le_trans (Nat.le_succ _) (le_trans hnB hBP)) h11K hPK hBP
      h11_0 h11_1 h11_2 h11_6 h11_7 h11_8 h11_regs hst.1 hst.2.2.1 hstp).mono
      (fun _ h => h) (by rw [Nat.add_comm]; exact rz_branch_step_le (by omega) h1w hP_mw le_rfl (by decide)) le_rfl
  | shlBit dst b q =>
    unfold ruzzoInstrProg
    have hdVal : st.ds.getD dst.val 0 < B_s := hst.2.2.1 dst.val (by omega)
    have h2B_B : st.ds.getD dst.val 0 ≤ B := le_trans hdVal.le hBsB
    have hb1 : b.toNat ≤ 1 := by cases b <;> decide
    have h2B : 2 * st.ds.getD dst.val 0 + b.toNat ≤ Pcap := by dsimp [Pcap]; omega
    have hstp : ruzzoStepPure M x B_s u =
        (false, ruzzoPackState M x.length B_s (st.ds.set dst.val ((2 * st.ds.getD dst.val 0 + b.toNat) % B_s))
            (clampPC M q) 0,
          ruzzoPackState M x.length B_s (st.ds.set dst.val ((2 * st.ds.getD dst.val 0 + b.toNat) % B_s))
            (clampPC M q) 0) := by
      unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins, ruzzoApplyDet]
    have q1 := (wMulConstU_runs_keep (rzU 15) (rzU (19 + dst.val)) (rzU 16) (rzU_ne) (rzU_ne (by omega)) 2 w ip
      r11 h11K (le_trans hBs2 (le_trans hBsB (le_trans hBP hPK)))
      (by rw [h11_regs ⟨dst.val, by omega⟩]
          exact le_trans (by dsimp [Pcap]; omega : st.ds.getD dst.val 0 * 2 ≤ Pcap) hPK)).mono
      (fun _ h => h) le_rfl le_rfl
    refine WRuns.seq_step q1 (S₂ := (m + 6) * 70 * (Pcap + 5) ^ 2 + 180 * (Pcap + 5) ^ 2)
      (fun r12 ⟨h12_15, h12k⟩ h12K => ?_)
      (by rw [h11_regs ⟨dst.val, by omega⟩]
          have hsq := Nat.pow_le_pow_left
            (by have := le_trans h2B_B hBP; omega : st.ds.getD dst.val 0 + 2 + 2 ≤ Pcap + 5) 2
          have h230 : 23 * (st.ds.getD dst.val 0 + 2 + 2) ^ 2 + 180 * (Pcap + 5) ^ 2 ≤ 230 * (Pcap + 5) ^ 2 := by
            nlinarith only [hsq, h1p]
          rw [Nat.add_left_comm, Nat.add_comm]
          exact rz_branch_step_le (by omega) h1w hP_mw h230 (by decide))
    have h12_15' : r12 (uL (rzU 15)) = 2 * st.ds.getD dst.val 0 := by
      rw [h12_15, h11_regs ⟨dst.val, by omega⟩, mul_comm]
    have q2 := wAddConstU_runs_keep (rzU 16) (rzU 15) (rzU 17) rzU_ne b.toNat w ip r12 h12K
      (le_trans (by omega : b.toNat ≤ B) (le_trans hBP hPK))
      (by rw [h12_15']; exact le_trans h2B hPK)
    refine WRuns.seq_step q2 (S₂ := (m + 6) * 70 * (Pcap + 5) ^ 2 + 90 * (Pcap + 5) ^ 2)
      (fun r13 ⟨h13_16, h13k⟩ h13K => ?_)
      (by rw [h12_15']
          have hb15 : 15 * (2 * st.ds.getD dst.val 0 + b.toNat + 2) ≤ 90 * (Pcap + 5) ^ 2 :=
            le_trans (by omega : 15 * (2 * st.ds.getD dst.val 0 + b.toNat + 2) ≤ 90 * (Pcap + 5))
              (Nat.mul_le_mul_left 90 hP_sq)
          nlinarith only [hb15])
    have h13_16' : r13 (uL (rzU 16)) = 2 * st.ds.getD dst.val 0 + b.toNat := by rw [h13_16, h12_15']
    have hpres13 : ∀ v : Fin (7 + ruzzoAuxRegs M), v.val < 15 → r13 (uL v) = r11 (uL v) := fun v hv =>
      (h13k v (fin_rzU_ne (by omega)) (fin_rzU_ne (by omega))).trans
        (h12k v (fin_rzU_ne (by omega)) (fin_rzU_ne (by omega)))
    exact (ruzzoStepModFinish_runs M S_eff u x w ip r13 dst (rzU 16) (rzU_ne (by omega))
      (2 * st.ds.getD dst.val 0 + b.toNat) q h13_16' h2B h13K hPK hBP
      ((hpres13 (rzU 0) rzU_lt).trans h11_0) ((hpres13 (rzU 1) rzU_lt).trans h11_1)
      ((hpres13 (rzU 2) rzU_lt).trans h11_2) ((hpres13 (rzU 6) rzU_lt).trans h11_6)
      ((hpres13 (rzU 7) rzU_lt).trans h11_7) ((hpres13 (rzU 8) rzU_lt).trans h11_8)
      (fun i => (h13k _ (rzU_ne (by omega)) (rzU_ne (by omega))).trans
        ((h12k _ (rzU_ne (by omega)) (rzU_ne (by omega))).trans (h11_regs i)))
      hst.1 hst.2.2.1 hstp).mono (fun _ h => h) le_rfl le_rfl
  | shr dst q =>
    unfold ruzzoInstrProg
    have hdVal : st.ds.getD dst.val 0 < B_s := hst.2.2.1 dst.val (by omega)
    have hdP : st.ds.getD dst.val 0 ≤ Pcap := le_trans (le_trans hdVal.le hBsB) hBP
    have hstp : ruzzoStepPure M x B_s u =
        (false, ruzzoPackState M x.length B_s (st.ds.set dst.val (st.ds.getD dst.val 0 / 2 % B_s)) (clampPC M q) 0,
          ruzzoPackState M x.length B_s (st.ds.set dst.val (st.ds.getD dst.val 0 / 2 % B_s)) (clampPC M q) 0) := by
      unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins, ruzzoApplyDet]
    have q1 := wDivModConstU_runs_keep false (rzU 15) (rzU (19 + dst.val)) (rzU 16)
      (rzU_ne) (rzU_ne (by omega)) 2 w ip r11 h11K (le_trans hBs2 (le_trans hBsB (le_trans hBP hPK)))
    refine WRuns.seq_step q1 (S₂ := (m + 7) * 70 * (Pcap + 5) ^ 2) (fun r12 ⟨h12_15, h12k⟩ h12K => ?_)
      (by rw [h11_regs ⟨dst.val, by omega⟩]
          have hsq := Nat.pow_le_pow_left (by omega : st.ds.getD dst.val 0 + 2 + 2 ≤ Pcap + 5) 2
          have h50 : 41 * (st.ds.getD dst.val 0 + 2 + 2) ^ 2 ≤ 50 * (Pcap + 5) ^ 2 := by nlinarith only [hsq, h1p]
          exact rz_branch_step_le (by omega) h1w hP_mw h50 (by decide))
    have h12_15' : r12 (uL (rzU 15)) = st.ds.getD dst.val 0 / 2 := by
      simp only [Bool.false_eq_true, ↓reduceIte] at h12_15; rw [h12_15, h11_regs ⟨dst.val, by omega⟩]
    have hdivLt : st.ds.getD dst.val 0 / 2 < B_s := lt_of_le_of_lt (Nat.div_le_self _ _) hdVal
    have q2 := (wCopyU_runs (rzU (19 + dst.val)) (rzU 15) w ip r12).mono (fun _ h => h) le_rfl h12K
    refine WRuns.seq_step q2 (S₂ := (m + 6) * 70 * (Pcap + 5) ^ 2) (fun r13 hr13 h13K => ?_)
      (by rw [h12_15']; have hsp : st.ds.getD dst.val 0 / 2 ≤ Pcap := le_trans hdivLt.le (le_trans hBsB hBP)
          have hm_eq : (m + 7) * 70 * (Pcap + 5) ^ 2 = (m + 6) * 70 * (Pcap + 5) ^ 2 + 70 * (Pcap + 5) ^ 2 := by ring
          nlinarith only [hsp, hP_sq, h25p, hm_eq])
    have h13_val : r13 (uL (rzU (19 + dst.val))) = st.ds.getD dst.val 0 / 2 % B_s := by
      rw [userUpd_self hr13, h12_15', Nat.mod_eq_of_lt hdivLt]
    have hpres13 : ∀ v : Fin (7 + ruzzoAuxRegs M), v.val < 15 → r13 (uL v) = r11 (uL v) := fun v hv =>
      (userUpd_ne hr13 (fin_rzU_ne (by omega))).trans
        (h12k v (fin_rzU_ne (by omega)) (fin_rzU_ne (by omega)))
    exact (ruzzoFinishDet_runs M S_eff u x w ip r13 (st.ds.set dst.val (st.ds.getD dst.val 0 / 2 % B_s))
      (clampPC M q) hstp (by dsimp [clampPC]; omega)
      (fun i hi => by
        rw [getD_set_nat]
        have hdst : dst.val < st.ds.length := by have := dst.isLt; omega
        split_ifs <;> [exact Nat.mod_lt _ (Nat.two_pow_pos _); exact hst.2.2.1 i hi])
      h13K hPK hBP ((hpres13 (rzU 0) rzU_lt).trans h11_0) ((hpres13 (rzU 1) rzU_lt).trans h11_1)
      ((hpres13 (rzU 2) rzU_lt).trans h11_2) ((hpres13 (rzU 6) rzU_lt).trans h11_6)
      ((hpres13 (rzU 7) rzU_lt).trans h11_7) ((hpres13 (rzU 8) rzU_lt).trans h11_8)
      (ruzzoSetReg_eq M st.ds hst.1 dst _ r13 (fun i hid => (userUpd_ne hr13 (rzU_ne (by omega))).trans
        ((h12k _ (rzU_ne (by omega)) (rzU_ne (by omega))).trans (h11_regs i))) h13_val)).mono
      (fun _ h => h) le_rfl le_rfl
  | inc dst q =>
    unfold ruzzoInstrProg
    have hdVal : st.ds.getD dst.val 0 < B_s := hst.2.2.1 dst.val (by omega)
    have h1P : st.ds.getD dst.val 0 + 1 ≤ Pcap := le_trans (le_trans hdVal hBsB) hBP
    have hstp : ruzzoStepPure M x B_s u =
        (false, ruzzoPackState M x.length B_s (st.ds.set dst.val ((st.ds.getD dst.val 0 + 1) % B_s)) (clampPC M q) 0,
          ruzzoPackState M x.length B_s (st.ds.set dst.val ((st.ds.getD dst.val 0 + 1) % B_s)) (clampPC M q) 0) := by
      unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins, ruzzoApplyDet]
    have q1 := wAddConstU_runs_keep (rzU 15) (rzU (19 + dst.val)) (rzU 16) (rzU_ne (by omega)) 1 w ip r11
      h11K hK_pos (by rw [h11_regs ⟨dst.val, by omega⟩]; exact le_trans h1P hPK)
    refine WRuns.seq_step q1 (S₂ := (m + 6) * 70 * (Pcap + 5) ^ 2 + 90 * (Pcap + 5) ^ 2)
      (fun r12 ⟨h12_15, h12k⟩ h12K => ?_)
      (by rw [h11_regs ⟨dst.val, by omega⟩]
          have h60 : 15 * (st.ds.getD dst.val 0 + 1 + 2) ≤ 60 * (Pcap + 5) ^ 2 :=
            le_trans (by omega : 15 * (st.ds.getD dst.val 0 + 1 + 2) ≤ 60 * (Pcap + 5))
              (Nat.mul_le_mul_left 60 hP_sq)
          have h150 : 15 * (st.ds.getD dst.val 0 + 1 + 2) + 90 * (Pcap + 5) ^ 2 ≤ 150 * (Pcap + 5) ^ 2 := by
            nlinarith only [h60]
          rw [Nat.add_left_comm, Nat.add_comm]
          exact rz_branch_step_le (by omega) h1w hP_mw h150 (by decide))
    have h12_15' : r12 (uL (rzU 15)) = st.ds.getD dst.val 0 + 1 := by rw [h12_15, h11_regs ⟨dst.val, by omega⟩]
    have hpres12 : ∀ v : Fin (7 + ruzzoAuxRegs M), v.val < 15 → r12 (uL v) = r11 (uL v) := fun v hv =>
      h12k v (fin_rzU_ne (by omega)) (fin_rzU_ne (by omega))
    exact (ruzzoStepModFinish_runs M S_eff u x w ip r12 dst (rzU 15) (rzU_ne (by omega))
      (st.ds.getD dst.val 0 + 1) q h12_15' h1P h12K hPK hBP
      ((hpres12 (rzU 0) rzU_lt).trans h11_0) ((hpres12 (rzU 1) rzU_lt).trans h11_1)
      ((hpres12 (rzU 2) rzU_lt).trans h11_2) ((hpres12 (rzU 6) rzU_lt).trans h11_6)
      ((hpres12 (rzU 7) rzU_lt).trans h11_7) ((hpres12 (rzU 8) rzU_lt).trans h11_8)
      (fun i => (h12k _ (rzU_ne (by omega)) (rzU_ne (by omega))).trans (h11_regs i))
      hst.1 hst.2.2.1 hstp).mono (fun _ h => h) le_rfl le_rfl
  | dec dst q =>
    unfold ruzzoInstrProg
    have hdVal : st.ds.getD dst.val 0 < B_s := hst.2.2.1 dst.val (by omega)
    have hsubLt : st.ds.getD dst.val 0 - 1 < B_s := lt_of_le_of_lt (Nat.sub_le _ _) hdVal
    have hstp : ruzzoStepPure M x B_s u =
        (false, ruzzoPackState M x.length B_s (st.ds.set dst.val ((st.ds.getD dst.val 0 - 1) % B_s)) (clampPC M q) 0,
          ruzzoPackState M x.length B_s (st.ds.set dst.val ((st.ds.getD dst.val 0 - 1) % B_s)) (clampPC M q) 0) := by
      unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins, ruzzoApplyDet]
    have q1 := (wCopyU_runs (rzU 15) (rzU (19 + dst.val)) w ip r11).mono (fun _ h => h) le_rfl h11K
    refine WRuns.seq_step q1 (S₂ := (m + 8) * 70 * (Pcap + 5) ^ 2) (fun r12 hr12 h12K => ?_)
      (by rw [h11_regs ⟨dst.val, by omega⟩]
          have hsp : st.ds.getD dst.val 0 ≤ B := le_trans hdVal.le hBsB
          have h20 : 14 * st.ds.getD dst.val 0 + 10 ≤ 20 * (Pcap + 5) ^ 2 :=
            le_trans (by dsimp [Pcap]; omega : 14 * st.ds.getD dst.val 0 + 10 ≤ 20 * (Pcap + 5))
              (Nat.mul_le_mul_left 20 hP_sq)
          exact rz_branch_step_le (by omega) h1w hP_mw h20 (by decide))
    have h12_15 : r12 (uL (rzU 15)) = st.ds.getD dst.val 0 := by rw [userUpd_self hr12, h11_regs ⟨dst.val, by omega⟩]
    have q2 := (wConstU_runs (rzU 16) 1 w ip r12).mono (fun _ h => h) le_rfl (max_le h12K hK_pos)
    refine WRuns.seq_step q2 (S₂ := (m + 7) * 70 * (Pcap + 5) ^ 2) (fun r13 hr13 h13K => ?_)
      (by have hm_eq : (m + 8) * 70 * (Pcap + 5) ^ 2 = (m + 7) * 70 * (Pcap + 5) ^ 2 + 70 * (Pcap + 5) ^ 2 := by
            ring
          nlinarith only [h1p, hm_eq])
    have h13_15 : r13 (uL (rzU 15)) = st.ds.getD dst.val 0 := (userUpd_ne hr13 (rzU_ne)).trans h12_15
    have h13_16 : r13 (uL (rzU 16)) = 1 := userUpd_self hr13
    have q3 := (wSubU_runs (rzU (19 + dst.val)) (rzU 15) (rzU 16) w ip r13).mono (fun _ h => h) le_rfl h13K
    refine WRuns.seq_step q3 (S₂ := (m + 6) * 70 * (Pcap + 5) ^ 2) (fun r14 hr14 h14K => ?_)
      (by rw [h13_15, h13_16]; have hsp : st.ds.getD dst.val 0 ≤ Pcap := le_trans hdVal.le (le_trans hBsB hBP)
          have hm_eq : (m + 7) * 70 * (Pcap + 5) ^ 2 = (m + 6) * 70 * (Pcap + 5) ^ 2 + 70 * (Pcap + 5) ^ 2 := by ring
          nlinarith only [hsp, hP_sq, h25p, hm_eq])
    have h14_val : r14 (uL (rzU (19 + dst.val))) = (st.ds.getD dst.val 0 - 1) % B_s := by
      rw [userUpd_self hr14, h13_15, h13_16, Nat.mod_eq_of_lt hsubLt]
    have hpres14 : ∀ v : Fin (7 + ruzzoAuxRegs M), v.val < 15 → r14 (uL v) = r11 (uL v) := fun v hv =>
      (userUpd_ne hr14 (fin_rzU_ne (by omega))).trans
        ((userUpd_ne hr13 (fin_rzU_ne (by omega))).trans (userUpd_ne hr12 (fin_rzU_ne (by omega))))
    exact (ruzzoFinishDet_runs M S_eff u x w ip r14 (st.ds.set dst.val ((st.ds.getD dst.val 0 - 1) % B_s))
      (clampPC M q) hstp (by dsimp [clampPC]; omega)
      (fun i hi => by
        rw [getD_set_nat]
        have hdst : dst.val < st.ds.length := by have := dst.isLt; omega
        split_ifs <;> [exact Nat.mod_lt _ (Nat.two_pow_pos _); exact hst.2.2.1 i hi])
      h14K hPK hBP ((hpres14 (rzU 0) rzU_lt).trans h11_0) ((hpres14 (rzU 1) rzU_lt).trans h11_1)
      ((hpres14 (rzU 2) rzU_lt).trans h11_2) ((hpres14 (rzU 6) rzU_lt).trans h11_6)
      ((hpres14 (rzU 7) rzU_lt).trans h11_7) ((hpres14 (rzU 8) rzU_lt).trans h11_8)
      (ruzzoSetReg_eq M st.ds hst.1 dst _ r14 (fun i hid => (userUpd_ne hr14 (rzU_ne (by omega))).trans
        ((userUpd_ne hr13 (rzU_ne (by omega))).trans
          ((userUpd_ne hr12 (rzU_ne (by omega))).trans (h11_regs i)))) h14_val)).mono (fun _ h => h) le_rfl le_rfl

private theorem ruzzoInstrProg_runs (M : RuzzoATM) (S_eff u : ℕ) (x : Word) (tail : List Bool) (ip : ℕ)
    (hu : u < ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    (r11 rg : Fin (7 + ruzzoAuxRegs M + 12) → ℕ) (hip_le : ip ≤ (encInputPrefix x ++ tail).length + 1)
    (h0 : rg (uL (rzU 0)) = x.length) (h1 : rg (uL (rzU 1)) = ip) (h2 : rg (uL (rzU 2)) = u)
    (h6 : rg (uL (rzU 6)) = ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    (hp11 : PresBelow 7 rg r11) (h11_7 : r11 (uL (rzU 7)) = x.length + 1)
    (h11_8 : r11 (uL (rzU 8)) = 2 ^ max 1 S_eff)
    (h11_10 : r11 (uL (rzU 10)) = (x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)
    (h11_regs : ∀ i : Fin (max 1 M.numRegs), r11 (uL (rzU (19 + i.val))) =
      (ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).ds.getD i.val 0)
    (hhf_ne : ¬ ((ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).hf = 1 ∨
      (ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).hf = 2))
    {K : ℕ} (h11K : maxRegVal r11 ≤ K)
    (hK_B : 2 * (ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)) +
      100 + 2 * x.length + 2 ≤ K) :
    let w := encInputPrefix x ++ tail; let B_s := 2 ^ max 1 S_eff; let m := max 1 M.numRegs
    let B := ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ m)
    let Pcap := 2 * B + 20; let st := ruzzoUnpackState M x.length B_s u
    WRuns (if st.pc < M.prog.length then
        if hq : st.pc < M.prog.length then ruzzoInstrProg M M.prog[st.pc] else ruzzoConstHaltProg M 2
      else ruzzoConstHaltProg M 2)
      w ip r11 true ip
      (fun r' => (r' (uL (rzU 3)) = 0 ↔ (ruzzoStepPure M x B_s u).1 = true) ∧
        r' (uL (rzU 4)) = (ruzzoStepPure M x B_s u).2.1 ∧ r' (uL (rzU 5)) = (ruzzoStepPure M x B_s u).2.2 ∧
        r' (uL (rzU 0)) = x.length ∧ r' (uL (rzU 1)) = ip ∧ r' (uL (rzU 2)) = u ∧ r' (uL (rzU 6)) = B)
      (920 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2)) K := by
  intro w B_s m B Pcap st
  have hhf_st : ¬ ((ruzzoUnpackState M x.length B_s u).hf = 1 ∨
    (ruzzoUnpackState M x.length B_s u).hf = 2) := hhf_ne
  obtain ⟨hBs2, h1B, hnB, hCMB, _, hBsB, hmCM, hp1, _, _, hc2B⟩ := ruzzoStride_bounds M x.length S_eff
  have h1CM : ruzzoSizeCoeff M ≤ B := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos x.length)) hCMB
  have hmB : m ≤ B := le_trans hmCM h1CM
  have hp1_B : M.prog.length + 1 ≤ B := le_trans hp1 h1CM
  have h1w : 1 ≤ w.length + 2 := by omega
  have h1p : 1 ≤ (Pcap + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h25p : 25 ≤ (Pcap + 5) ^ 2 := by nlinarith only [Nat.le_add_left 5 Pcap]
  have hP_sq : Pcap + 5 ≤ (Pcap + 5) ^ 2 := Nat.le_self_pow (by decide) _
  have hP2_leB : (B + 5) ^ 2 ≤ (Pcap + 5) ^ 2 := Nat.pow_le_pow_left (by dsimp [Pcap]; omega) 2
  have hm1 : 1 ≤ m + 20 := by omega
  have hP_mw : (Pcap + 5) ^ 2 ≤ (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hm1 h1w)) (le_of_eq (by ring))
  have hPw_mw : (Pcap + 5) ^ 2 * (w.length + 2) ≤ (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    le_trans (Nat.le_mul_of_pos_left _ hm1) (le_of_eq (by ring))
  have scale_mw : ∀ c : ℕ, c * (Pcap + 5) ^ 2 ≤ c * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    fun c => le_trans (Nat.mul_le_mul_left c hP_mw) (le_of_eq (by ring))
  have scale_B : ∀ c : ℕ, c * (B + 5) ^ 2 ≤ c * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    fun c => le_trans (Nat.mul_le_mul_left c hP2_leB) (scale_mw c)
  have scale_m : ∀ k c : ℕ, k ≤ m + 20 →
      k * c * (Pcap + 5) ^ 2 ≤ c * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) := fun k c hk =>
    calc k * c * (Pcap + 5) ^ 2 ≤ (m + 20) * c * (Pcap + 5) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
      _ = c * ((m + 20) * (Pcap + 5) ^ 2) := by ring
      _ ≤ c * ((m + 20) * (Pcap + 5) ^ 2 * (w.length + 2)) :=
          Nat.mul_le_mul_left c (Nat.le_mul_of_pos_right _ h1w)
      _ = c * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) := by ring
  have scale_coef : ∀ a b : ℕ, a ≤ b →
      a * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) ≤ b * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    fun _ _ hab => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hab))
  have h40_920 : 40 * (B + 5) ^ 2 ≤ 920 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    le_trans (scale_B 40) (scale_coef 40 920 (by decide))
  have hBP : B ≤ Pcap := by dsimp [Pcap]; omega
  have hPK : Pcap ≤ K := by dsimp [Pcap, B, B_s, m]; omega
  have hK_pos : 1 ≤ K := le_trans h1B (le_trans hBP hPK)
  have hst := ruzzoUnpack_bounds M (Nat.two_pow_pos (max 1 S_eff)) hu
  have hst_len : st.ds.length = max 1 M.numRegs := hst.1
  have h11_0 : r11 (uL (rzU 0)) = x.length := (presBelow_rzU hp11 0).trans h0
  have h11_1 : r11 (uL (rzU 1)) = ip := (presBelow_rzU hp11 1).trans h1
  have h11_2 : r11 (uL (rzU 2)) = u := (presBelow_rzU hp11 2).trans h2
  have h11_6 : r11 (uL (rzU 6)) = B := (presBelow_rzU hp11 6).trans h6
  by_cases hpcLt : st.pc < M.prog.length
  · simp only [hpcLt, ↓reduceIte, hpcLt, ↓reduceDIte]
    have hgetP : M.prog[st.pc]? = some M.prog[st.pc] := List.getElem?_eq_getElem hpcLt
    cases hins : M.prog[st.pc] with
    | accept =>
      have hstp : ruzzoStepPure M x B_s u =
          (false, ruzzoPackState M x.length B_s [] 0 1, ruzzoPackState M x.length B_s [] 0 1) := by
        unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins]
      exact (ruzzoConstHaltProg_runs M x.length S_eff u 1 (Or.inl rfl) w ip r11 rg hp11 h11_10
        h11K (le_trans hBP hPK) h0 h2 h6).mono (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
          ⟨by rw [o3, hstp]; simp, by rw [o4, hstp], by rw [o5, hstp], o0, o1'.trans h1, o2, o6⟩) h40_920 le_rfl
    | reject =>
      have hstp : ruzzoStepPure M x B_s u =
          (false, ruzzoPackState M x.length B_s [] 0 2, ruzzoPackState M x.length B_s [] 0 2) := by
        unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins]
      exact (ruzzoConstHaltProg_runs M x.length S_eff u 2 (Or.inr rfl) w ip r11 rg hp11 h11_10
        h11K (le_trans hBP hPK) h0 h2 h6).mono (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
          ⟨by rw [o3, hstp]; simp, by rw [o4, hstp], by rw [o5, hstp], o0, o1'.trans h1, o2, o6⟩) h40_920 le_rfl
    | checkInputBit idxReg expBit oob =>
      unfold ruzzoInstrProg
      have hidxB : st.ds.getD idxReg.val 0 < B_s := hst.2.2.1 idxReg.val (by omega)
      have hstp : ruzzoStepPure M x B_s u =
          (false,
            ruzzoPackState M x.length B_s [] 0
              (if checkInputBitBool expBit oob (optBoolCode x[st.ds.getD idxReg.val 0]?) then 1 else 2),
            ruzzoPackState M x.length B_s [] 0
              (if checkInputBitBool expBit oob (optBoolCode x[st.ds.getD idxReg.val 0]?) then 1 else 2)) := by
        unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins]
      have sb := wReadInputBitU_runs (U := 7 + ruzzoAuxRegs M) (dst := rzU 15) (idxReg := rzU (19 + idxReg.val))
        (nReg := rzU 0) (savedIpReg := rzU 1) (rzU_ne) (rzU_ne) x tail ip r11 h11_0 h11_1 hip_le
      have sb' := sb.mono (fun _ h => h) le_rfl (max_le h11K (le_trans (by omega) hK_B))
      refine WRuns.seq_step sb' (S₂ := 80 * (Pcap + 5) ^ 2) (fun r12 hr12 h12K => ?_)
        (by rw [h11_regs ⟨idxReg.val, by omega⟩]
            have hlen_x : x.length ≤ Pcap := le_trans (Nat.le_succ _) (le_trans hnB hBP)
            have hidx_P : st.ds.getD idxReg.val 0 ≤ Pcap := le_trans hidxB.le (le_trans hBsB hBP)
            change ip ≤ w.length + 1 at hip_le
            have hxP : x.length + st.ds.getD idxReg.val 0 + ip + 2 ≤ 2 * Pcap + 2 * (w.length + 2) := by
              linarith only [hlen_x, hidx_P, hip_le]
            have hpw1 : 2 * Pcap ≤ 2 * (Pcap + 5) ^ 2 * (w.length + 2) :=
              le_trans (le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_right Pcap 5))
                (Nat.mul_le_mul_left 2 hP_sq)) (Nat.le_mul_of_pos_right _ h1w)
            have hpw2 : 2 * (w.length + 2) ≤ 2 * ((Pcap + 5) ^ 2 * (w.length + 2)) :=
              Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ h1p)
            have h80 : 80 * (x.length + st.ds.getD idxReg.val 0 + ip + 2) ≤
                320 * ((Pcap + 5) ^ 2 * (w.length + 2)) := by linarith only [hxP, hpw1, hpw2]
            have h320 : 320 * ((Pcap + 5) ^ 2 * (w.length + 2)) ≤
                320 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
              le_trans (Nat.mul_le_mul_left 320 hPw_mw) (le_of_eq (by ring))
            calc 80 * (x.length + st.ds.getD idxReg.val 0 + ip + 2) + 80 * (Pcap + 5) ^ 2
                ≤ 320 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) +
                  80 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
                    Nat.add_le_add (le_trans h80 h320) (scale_mw 80)
              _ = 400 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) := by ring
              _ ≤ 920 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) := scale_coef 400 920 (by decide))
      have hp12 : PresBelow 7 rg r12 := fun v hv => (userUpd_ne hr12 (fin_rzU_ne (by omega))).trans (hp11 v hv)
      have h12_10 : r12 (uL (rzU 10)) = (x.length + 1) * B_s ^ m := (userUpd_ne hr12 (rzU_ne)).trans h11_10
      have h12_15 : r12 (uL (rzU 15)) = optBoolCode x[st.ds.getD idxReg.val 0]? := by
        rw [userUpd_self hr12, h11_regs ⟨idxReg.val, by omega⟩]
      have hoptLt : optBoolCode x[st.ds.getD idxReg.val 0]? < 3 := by
        cases hx : x[st.ds.getD idxReg.val 0]? with
        | none => simp [optBoolCode]
        | some b => cases b <;> simp [optBoolCode]
      refine (wSwitchU_runs (rzU 15) 3 _ _ w ip r12 (S_br := 40 * (B + 5) ^ 2) h12K
        (fun r13 h13u h13K => ?_)).mono (fun _ h => h)
        (by rw [h12_15]; nlinarith only [hoptLt, hP2_leB, h25p]) le_rfl
      have hp13 := presBelow_trans (presBelow_of_userPreserved 7 h13u) hp12
      have h13_10 : r13 (uL (rzU 10)) = (x.length + 1) * B_s ^ m := (h13u (rzU 10)).trans h12_10
      rw [h12_15]; simp only [hoptLt, ↓reduceIte]
      set hfV := if checkInputBitBool expBit oob (optBoolCode x[st.ds.getD idxReg.val 0]?) then 1 else 2
      have hhfV : hfV = 1 ∨ hfV = 2 := by dsimp [hfV]; split_ifs <;> simp
      exact (ruzzoConstHaltProg_runs M x.length S_eff u hfV hhfV w ip r13 rg hp13 h13_10
        h13K (le_trans hBP hPK) h0 h2 h6).mono (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
          ⟨by rw [o3, hstp]; simp, by rw [o4, hstp], by rw [o5, hstp], o0, o1'.trans h1, o2, o6⟩) le_rfl le_rfl
    | branchExist q₀ q₁ =>
      unfold ruzzoInstrProg
      have hstp : ruzzoStepPure M x B_s u =
          (false, ruzzoPackState M x.length B_s st.ds (clampPC M q₀) 0,
            ruzzoPackState M x.length B_s st.ds (clampPC M q₁) 0) := by
        unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins]
      exact (ruzzoBranchProg_runs M S_eff u false q₀ q₁ x w ip r11 rg hp11 st.ds hst.2.2.1
        h11K hPK hK_pos hBP h0 h1 h2 h6 h11_7 h11_8 h11_regs).mono
        (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
          ⟨by rw [o3, hstp]; try simp, by rw [o4, hstp], by rw [o5, hstp], o0, o1', o2, o6⟩)
        (rz_two_m_step_le (by omega) h1w (by decide)) le_rfl
    | branchUniv q₀ q₁ =>
      unfold ruzzoInstrProg
      have hstp : ruzzoStepPure M x B_s u =
          (true, ruzzoPackState M x.length B_s st.ds (clampPC M q₀) 0,
            ruzzoPackState M x.length B_s st.ds (clampPC M q₁) 0) := by
        unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins]
      exact (ruzzoBranchProg_runs M S_eff u true q₀ q₁ x w ip r11 rg hp11 st.ds hst.2.2.1
        h11K hPK hK_pos hBP h0 h1 h2 h6 h11_7 h11_8 h11_regs).mono
        (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
          ⟨by rw [o3, hstp]; try simp, by rw [o4, hstp], by rw [o5, hstp], o0, o1', o2, o6⟩)
        (rz_two_m_step_le (by omega) h1w (by decide)) le_rfl
    | goto q =>
      unfold ruzzoInstrProg
      have hstp : ruzzoStepPure M x B_s u =
          (false, ruzzoPackState M x.length B_s st.ds (clampPC M q) 0,
            ruzzoPackState M x.length B_s st.ds (clampPC M q) 0) := by
        unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins, ruzzoApplyDet]
      exact (ruzzoFinishDet_runs M S_eff u x w ip r11 st.ds (clampPC M q) hstp
        (by dsimp [clampPC]; omega) hst.2.2.1 h11K hPK hBP h11_0 h11_1 h11_2 h11_6
        h11_7 h11_8 h11_regs).mono (fun _ h => h)
        (le_trans (scale_m (m + 6) 70 (by omega)) (scale_coef 70 920 (by decide))) le_rfl
    | branchZero r qZ qP =>
      unfold ruzzoInstrProg
      set pc' := clampPC M (if st.ds.getD r.val 0 == 0 then qZ else qP)
      have hstp : ruzzoStepPure M x B_s u =
          (false, ruzzoPackState M x.length B_s st.ds pc' 0,
            ruzzoPackState M x.length B_s st.ds pc' 0) := by
        unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins, ruzzoApplyDet, pc']
      have hqZB : clampPC M qZ ≤ B := le_trans (by dsimp [clampPC]; omega : clampPC M qZ ≤ M.prog.length + 1) hp1_B
      have hqPB : clampPC M qP ≤ B := le_trans (by dsimp [clampPC]; omega : clampPC M qP ≤ M.prog.length + 1) hp1_B
      have h11_r : r11 (uL (rzU (19 + r.val))) = st.ds.getD r.val 0 := h11_regs ⟨r.val, by omega⟩
      have hr_B : st.ds.getD r.val 0 ≤ B := le_trans (hst.2.2.1 r.val (by omega)).le hBsB
      have hbz20 : 7 * st.ds.getD r.val 0 + 10 * (B + 5) + 7 ≤ 20 * (Pcap + 5) ^ 2 :=
        le_trans (by dsimp [Pcap]; omega : 7 * st.ds.getD r.val 0 + 10 * (B + 5) + 7 ≤ 20 * (Pcap + 5))
          (Nat.mul_le_mul_left 20 hP_sq)
      refine WRuns.seq_step ((wIfZeroU_runs (rzU (19 + r.val)) _ _ w ip r11 (ip' := ip)
        (P := fun r' => r' (uL (rzU 16)) = pc' ∧ ∀ v : Fin (7 + ruzzoAuxRegs M), v ≠ rzU 16 → r' (uL v) = r11 (uL v))
        (S_br := 10 * (B + 5)) h11K (fun hz r12 h12u h12K => ?_) (fun hnz r12 h12u h12K => ?_)).mono
        (fun _ h => h) (by rw [h11_r]; exact hbz20) le_rfl)
        (S₂ := (m + 5) * 70 * (Pcap + 5) ^ 2) (fun r13 ⟨h13_16, h13_pres⟩ h13K => ?_)
        (rz_branch_step_le (by omega) h1w hP_mw le_rfl (by decide))
      · rw [h11_r] at hz
        exact (wConstU_runs (rzU 16) (clampPC M qZ) w ip r12).mono
          (fun r' hr' => ⟨by rw [userUpd_self hr']; simp only [pc', beq_iff_eq, hz, ↓reduceIte],
            fun v hv => (userUpd_ne hr' hv).trans (h12u v)⟩)
          (by omega) (max_le h12K (le_trans hqZB (le_trans hBP hPK)))
      · rw [h11_r] at hnz
        exact (wConstU_runs (rzU 16) (clampPC M qP) w ip r12).mono
          (fun r' hr' => ⟨by rw [userUpd_self hr']; simp only [pc', beq_iff_eq, hnz, ↓reduceIte],
            fun v hv => (userUpd_ne hr' hv).trans (h12u v)⟩)
          (by omega) (max_le h12K (le_trans hqPB (le_trans hBP hPK)))
      · exact (ruzzoPackSameProg_runs M x.length S_eff u w ip r13 st.ds pc' h13K hPK hBP
          ((h13_pres (rzU 0) rzU_ne).trans h11_0) ((h13_pres (rzU 1) rzU_ne).trans h11_1)
          ((h13_pres (rzU 2) rzU_ne).trans h11_2) ((h13_pres (rzU 6) rzU_ne).trans h11_6)
          ((h13_pres (rzU 7) rzU_ne).trans h11_7) ((h13_pres (rzU 8) rzU_ne).trans h11_8)
          h13_16 (by dsimp [pc', clampPC]; omega) hst.2.2.1
          (fun i => (h13_pres _ (rzU_ne (by omega))).trans (h11_regs i))).mono
          (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
            ⟨by rw [o3, hstp]; simp, by rw [o4, hstp], by rw [o5, hstp], o0, o1', o2, o6⟩) le_rfl le_rfl
    | branchOdd r qE qO =>
      unfold ruzzoInstrProg
      set pc' := clampPC M (if st.ds.getD r.val 0 % 2 == 1 then qO else qE)
      have hstp : ruzzoStepPure M x B_s u =
          (false, ruzzoPackState M x.length B_s st.ds pc' 0,
            ruzzoPackState M x.length B_s st.ds pc' 0) := by
        unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hgetP, hins, ruzzoApplyDet, pc']
      have hqOB : clampPC M qO ≤ B := le_trans (by dsimp [clampPC]; omega : clampPC M qO ≤ M.prog.length + 1) hp1_B
      have hqEB : clampPC M qE ≤ B := le_trans (by dsimp [clampPC]; omega : clampPC M qE ≤ M.prog.length + 1) hp1_B
      have h11_r : r11 (uL (rzU (19 + r.val))) = st.ds.getD r.val 0 := h11_regs ⟨r.val, by omega⟩
      have hr_P : st.ds.getD r.val 0 ≤ Pcap := le_trans (le_trans (hst.2.2.1 r.val (by omega)).le hBsB) hBP
      have s_mod := wDivModConstU_runs_keep true (rzU 15) (rzU (19 + r.val)) (rzU 16)
        (rzU_ne) (rzU_ne (by omega)) 2 w ip r11 h11K (le_trans hBs2 (le_trans hBsB (le_trans hBP hPK)))
      refine WRuns.seq_step s_mod (S₂ := (m + 7) * 70 * (Pcap + 5) ^ 2) (fun r12 ⟨h12_15, h12k⟩ h12K => ?_)
        (by rw [h11_r]
            have hsq := Nat.pow_le_pow_left (by omega : st.ds.getD r.val 0 + 2 + 2 ≤ Pcap + 5) 2
            have h50 : 41 * (st.ds.getD r.val 0 + 2 + 2) ^ 2 ≤ 50 * (Pcap + 5) ^ 2 := by nlinarith only [hsq, h1p]
            exact rz_branch_step_le (by omega) h1w hP_mw h50 (by decide))
      have h12_15' : r12 (uL (rzU 15)) = st.ds.getD r.val 0 % 2 := by
        simp only [↓reduceIte] at h12_15; rw [h12_15, h11_r]
      have s_c := (wConstU_runs (rzU 16) 1 w ip r12).mono (fun _ h => h) le_rfl (max_le h12K hK_pos)
      refine WRuns.seq_step s_c (S₂ := (m + 6) * 70 * (Pcap + 5) ^ 2) (fun r13 hr13 h13K => ?_)
        (by have hm_eq : (m + 7) * 70 * (Pcap + 5) ^ 2 = (m + 6) * 70 * (Pcap + 5) ^ 2 + 70 * (Pcap + 5) ^ 2 := by
              ring
            nlinarith only [h1p, hm_eq])
      have h13_15 : r13 (uL (rzU 15)) = st.ds.getD r.val 0 % 2 := (userUpd_ne hr13 (rzU_ne)).trans h12_15'
      have h13_16 : r13 (uL (rzU 16)) = 1 := userUpd_self hr13
      have hpres13 : ∀ v : Fin (7 + ruzzoAuxRegs M), v ≠ rzU 15 → v ≠ rzU 16 → r13 (uL v) = r11 (uL v) :=
        fun v hv15 hv16 => (userUpd_ne hr13 hv16).trans (h12k v hv15 hv16)
      have hbr20 : 16 * (st.ds.getD r.val 0 % 2 + 1) + 10 * (B + 5) + 22 ≤ 20 * (Pcap + 5) ^ 2 :=
        le_trans (by dsimp [Pcap]; omega :
          16 * (st.ds.getD r.val 0 % 2 + 1) + 10 * (B + 5) + 22 ≤ 20 * (Pcap + 5))
          (Nat.mul_le_mul_left 20 hP_sq)
      refine WRuns.seq_step ((wIfEqU_runs (rzU 15) (rzU 16) _ _ w ip r13 (ip' := ip)
        (P := fun r' => r' (uL (rzU 16)) = pc' ∧ ∀ v : Fin (7 + ruzzoAuxRegs M), v ≠ rzU 16 → r' (uL v) = r13 (uL v))
        (S_br := 10 * (B + 5)) h13K (fun heq r14 h14u h14K => ?_) (fun hne r14 h14u h14K => ?_)).mono
        (fun _ h => h)
        (by change 16 * (r13 (uL (rzU 15)) + r13 (uL (rzU 16))) + 10 * (B + 5) + 22 ≤ 20 * (Pcap + 5) ^ 2
            rw [h13_15, h13_16]; exact hbr20) le_rfl)
        (S₂ := (m + 5) * 70 * (Pcap + 5) ^ 2) (fun r15 ⟨h15_16, h15_pres⟩ h15K => ?_)
        (by have hm_eq : (m + 6) * 70 * (Pcap + 5) ^ 2 = (m + 5) * 70 * (Pcap + 5) ^ 2 + 70 * (Pcap + 5) ^ 2 := by ring
            nlinarith only [h1p, hm_eq])
      · rw [h13_15, h13_16] at heq
        exact (wConstU_runs (rzU 16) (clampPC M qO) w ip r14).mono
          (fun r' hr' => ⟨by rw [userUpd_self hr']; simp only [pc', beq_iff_eq, heq, ↓reduceIte],
            fun v hv => (userUpd_ne hr' hv).trans (h14u v)⟩)
          (by omega) (max_le h14K (le_trans hqOB (le_trans hBP hPK)))
      · rw [h13_15, h13_16] at hne
        exact (wConstU_runs (rzU 16) (clampPC M qE) w ip r14).mono
          (fun r' hr' => ⟨by rw [userUpd_self hr']; simp only [pc', beq_iff_eq, hne, ↓reduceIte],
            fun v hv => (userUpd_ne hr' hv).trans (h14u v)⟩)
          (by omega) (max_le h14K (le_trans hqEB (le_trans hBP hPK)))
      · exact (ruzzoPackSameProg_runs M x.length S_eff u w ip r15 st.ds pc' h15K hPK hBP
          ((h15_pres (rzU 0) rzU_ne).trans ((hpres13 _ rzU_ne rzU_ne).trans h11_0))
          ((h15_pres (rzU 1) rzU_ne).trans ((hpres13 _ rzU_ne rzU_ne).trans h11_1))
          ((h15_pres (rzU 2) rzU_ne).trans ((hpres13 _ rzU_ne rzU_ne).trans h11_2))
          ((h15_pres (rzU 6) rzU_ne).trans ((hpres13 _ rzU_ne rzU_ne).trans h11_6))
          ((h15_pres (rzU 7) rzU_ne).trans ((hpres13 _ rzU_ne rzU_ne).trans h11_7))
          ((h15_pres (rzU 8) rzU_ne).trans ((hpres13 _ rzU_ne rzU_ne).trans h11_8))
          h15_16 (by dsimp [pc', clampPC]; omega) hst.2.2.1
          (fun i => (h15_pres _ (rzU_ne (by omega))).trans
            ((hpres13 _ (rzU_ne (by omega)) (rzU_ne (by omega))).trans (h11_regs i)))).mono
          (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
            ⟨by rw [o3, hstp]; simp, by rw [o4, hstp], by rw [o5, hstp], o0, o1', o2, o6⟩) le_rfl le_rfl
    | setConst _ _ _ | copy _ _ _ | loadLen _ _ | shlBit _ _ _ | shr _ _ | inc _ _ | dec _ _ =>
      exact ruzzoDetInstrProg_runs M S_eff u x tail ip hu r11 rg h0 h1 h2 h6 hp11 h11_7 h11_8 h11_regs hhf_ne
        h11K hK_B hpcLt _ hins rfl
  · simp only [hpcLt, ↓reduceIte]
    have hnone : M.prog[st.pc]? = none := List.getElem?_eq_none (Nat.not_lt.mp hpcLt)
    have hstp : ruzzoStepPure M x B_s u =
        (false, ruzzoPackState M x.length B_s [] 0 2, ruzzoPackState M x.length B_s [] 0 2) := by
      unfold ruzzoStepPure; simp only [st, hhf_st, ↓reduceIte, hnone]
    exact (ruzzoConstHaltProg_runs M x.length S_eff u 2 (Or.inr rfl) w ip r11 rg hp11 h11_10
      h11K (le_trans hBP hPK) h0 h2 h6).mono (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
        ⟨by rw [o3, hstp]; simp, by rw [o4, hstp], by rw [o5, hstp], o0, o1'.trans h1, o2, o6⟩) h40_920 le_rfl

private theorem ruzzoUnpackMeta_runs (M : RuzzoATM) (S_eff : ℕ) (x w : List Bool)
    (ip u : ℕ) (hu : u < ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    (rg : Fin (7 + ruzzoAuxRegs M + 12) → ℕ) (h0 : rg (uL (rzU 0)) = x.length)
    (h2 : rg (uL (rzU 2)) = u)
    (h6 : rg (uL (rzU 6)) = ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    {Pcap K S_cont : ℕ} {cont : WProg (7 + ruzzoAuxRegs M + 12)}
    {P_out : (Fin (7 + ruzzoAuxRegs M + 12) → ℕ) → Prop}
    (hK : maxRegVal rg ≤ K)
    (h2BK : 2 * (ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)) + 1 ≤ K)
    (hPK : Pcap ≤ K) (hBP : ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs) ≤ Pcap)
    (hPcap_eq : Pcap = 2 * (ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)) + 20)
    (hcont : ∀ r4,
      (r4 (uL (rzU 7)) = x.length + 1 ∧ r4 (uL (rzU 8)) = 2 ^ max 1 S_eff ∧
        r4 (uL (rzU 10)) = (x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs ∧
        r4 (uL (rzU 12)) = (ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).hf ∧
        r4 (uL (rzU 13)) = (ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).pc ∧
        PresBelow 7 rg r4) → maxRegVal r4 ≤ K → WRuns cont w ip r4 true ip P_out S_cont K) :
    WRuns (ruzzoStrideProg M ;; wDivModU false (rzU 11) (rzU 2) (rzU 10) ;;
        wDivModConstU true (rzU 13) (rzU 11) (rzU 14) (M.prog.length + 1) ;;
        wDivModConstU false (rzU 12) (rzU 11) (rzU 14) (M.prog.length + 1) ;; cont)
      w ip rg true ip P_out (800 * (Pcap + 5) ^ 2 + S_cont) K := by
  set B_s := 2 ^ max 1 S_eff with hBs_def
  set st := ruzzoUnpackState M x.length B_s u with hst_def
  set m := max 1 M.numRegs; set B := ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ m)
  obtain ⟨hBs2, h1B, _, hCMB, _, hBsB, _, hp1, _, _, _⟩ := ruzzoStride_bounds M x.length S_eff
  have h1CM : ruzzoSizeCoeff M ≤ B := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos x.length)) hCMB
  have hp1_B : M.prog.length + 1 ≤ B := le_trans hp1 h1CM
  have h1p : 1 ≤ (Pcap + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have s1 := ruzzoStrideProg_runs M x.length S_eff w ip rg h0 h6 (K := K) (Pcap := Pcap) hK h2BK hBP
  refine WRuns.seq_step s1 (S₂ := 200 * (Pcap + 5) ^ 2 + S_cont)
    (fun r1 ⟨h1_7, h1_8, _, h1_10, h1p7⟩ h1K => ?_) (by nlinarith only [h1p])
  have h1_u : r1 (uL (rzU 2)) = u := (presBelow_rzU h1p7 2).trans h2
  have hstB : (x.length + 1) * B_s ^ m ≤ B := Nat.le_mul_of_pos_left _ (by have := ruzzoSizeCoeff_pos M; omega)
  have s2 := (wDivModU_below false 11 (rzU 11) (rzU 2) (rzU 10) le_rzU w ip r1).mono (fun _ h => h) le_rfl h1K
  refine WRuns.seq_step s2 (S₂ := 100 * (Pcap + 5) ^ 2 + S_cont) (fun r2 ⟨h2_11, h2p⟩ h2K => ?_)
    (by rw [h1_u, h1_10]
        have huP : u ≤ Pcap := le_trans hu.le hBP
        have hstP : (x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs ≤ Pcap := le_trans hstB hBP
        have hm40 := Nat.mul_le_mul (by omega : u + 1 ≤ Pcap + 5)
          (by omega : u + (x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs + 1 ≤ 2 * (Pcap + 5))
        rw [Nat.mul_assoc]; nlinarith only [hm40, h1p])
  have hp2 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 11) h2p) h1p7
  have h2_7 : r2 (uL (rzU 7)) = x.length + 1 := (presBelow_rzU h2p 7).trans h1_7
  have h2_8 : r2 (uL (rzU 8)) = B_s := (presBelow_rzU h2p 8).trans h1_8
  have h2_10 : r2 (uL (rzU 10)) = (x.length + 1) * B_s ^ m := (presBelow_rzU h2p 10).trans h1_10
  have h2_qpc : r2 (uL (rzU 11)) = u / ((x.length + 1) * B_s ^ m) := by
    simp only [Bool.false_eq_true, ↓reduceIte] at h2_11; rw [h2_11, h1_u, h1_10]
  have hdiv_eq : (unpackListNat B_s m u).2 = u / B_s ^ m := unpackListNat_snd_eq B_s m u
  have h2_qpc_le : u / ((x.length + 1) * B_s ^ m) ≤ B := le_trans (Nat.div_le_self _ _) hu.le
  have h3_bound : u / ((x.length + 1) * B_s ^ m) + (M.prog.length + 1) + 2 ≤ Pcap + 5 := by
    rw [hPcap_eq]; dsimp [B]; omega
  have s3 := wDivModConstU_runs true 13 (rzU 13) (rzU 11) (rzU 14) le_rzU le_rzU
    (rzU_ne) (M.prog.length + 1) w ip r2 h2K (le_trans (le_trans hp1_B hBP) hPK)
  refine WRuns.seq_step s3 (S₂ := 50 * (Pcap + 5) ^ 2 + S_cont) (fun r3 ⟨h3_13, h3p⟩ h3K => ?_)
    (by rw [h2_qpc]; have hsq := Nat.pow_le_pow_left h3_bound 2; nlinarith only [hsq, h1p])
  have hp3 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 13) h3p) hp2
  have h3_7 : r3 (uL (rzU 7)) = x.length + 1 := (presBelow_rzU h3p 7).trans h2_7
  have h3_8 : r3 (uL (rzU 8)) = B_s := (presBelow_rzU h3p 8).trans h2_8
  have h3_10 : r3 (uL (rzU 10)) = (x.length + 1) * B_s ^ m := (presBelow_rzU h3p 10).trans h2_10
  have h3_11 : r3 (uL (rzU 11)) = u / ((x.length + 1) * B_s ^ m) := (presBelow_rzU h3p 11).trans h2_qpc
  have h3_pc : r3 (uL (rzU 13)) = st.pc := by
    simp only [↓reduceIte] at h3_13
    rw [h3_13, h2_qpc]; dsimp [st, ruzzoUnpackState]; rw [hdiv_eq, Nat.div_div_eq_div_mul, mul_comm (B_s ^ m)]
  have s4 := wDivModConstU_runs_keep false (rzU 12) (rzU 11) (rzU 14)
    (rzU_ne) (rzU_ne) (M.prog.length + 1) w ip r3 h3K (le_trans (le_trans hp1_B hBP) hPK)
  refine WRuns.seq_step s4 (S₂ := S_cont) (fun r4 ⟨h4_12, h4k⟩ h4K => hcont r4
    ⟨(h4k (rzU 7) rzU_ne rzU_ne).trans h3_7,
     (h4k (rzU 8) rzU_ne rzU_ne).trans h3_8, (h4k (rzU 10) rzU_ne rzU_ne).trans h3_10,
     by simp only [Bool.false_eq_true, ↓reduceIte] at h4_12
        rw [h4_12, h3_11]; dsimp [st, ruzzoUnpackState]; rw [hdiv_eq]; simp_rw [Nat.div_div_eq_div_mul]
        congr 1; congr 1; ring,
     (h4k (rzU 13) rzU_ne rzU_ne).trans h3_pc,
     fun v hv => (h4k v (fin_rzU_ne (by omega)) (fin_rzU_ne (by omega))).trans (hp3 v hv)⟩ h4K)
    (by rw [h3_11]; have hsq := Nat.pow_le_pow_left h3_bound 2; nlinarith only [hsq, h1p])

private theorem ruzzoExecDecoded_runs (M : RuzzoATM) (S_eff : ℕ) (x tail : List Bool) (ip u : ℕ)
    (hu : u < ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    (r8 rg : Fin (7 + ruzzoAuxRegs M + 12) → ℕ)
    (hip_le : ip ≤ (encInputPrefix x ++ tail).length + 1) (hp8 : PresBelow 7 rg r8)
    (h0 : rg (uL (rzU 0)) = x.length) (h1 : rg (uL (rzU 1)) = ip) (h2 : rg (uL (rzU 2)) = u)
    (h6 : rg (uL (rzU 6)) = ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    (h8_7 : r8 (uL (rzU 7)) = x.length + 1) (h8_8 : r8 (uL (rzU 8)) = 2 ^ max 1 S_eff)
    (h8_10 : r8 (uL (rzU 10)) = (x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)
    (h8_pc : r8 (uL (rzU 13)) = (ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).pc)
    (hhf_ne : ¬ ((ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).hf = 1 ∨
      (ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).hf = 2))
    {Pcap K : ℕ} (h8K : maxRegVal r8 ≤ K) (hPK : Pcap ≤ K)
    (hBP : ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs) ≤ Pcap)
    (hPcap_eq : Pcap = 2 * (ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)) + 20)
    (hK_B : 2 * (ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)) +
      100 + 2 * x.length + 2 ≤ K) :
    let w := encInputPrefix x ++ tail; let B_s := 2 ^ max 1 S_eff; let m := max 1 M.numRegs
    let B := ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ m)
    WRuns (wCopyU (rzU 14) (rzU 2) ;; wUnpackList (rzU 14) (rzU 15) (ruzzoUnpackItems M) ;;
        wSwitchU (rzU 13) M.prog.length
          (fun q => if hq : q < M.prog.length then ruzzoInstrProg M M.prog[q] else ruzzoConstHaltProg M 2)
          (ruzzoConstHaltProg M 2)) w ip r8 true ip
      (fun r' => (r' (uL (rzU 3)) = 0 ↔ (ruzzoStepPure M x B_s u).1 = true) ∧
        r' (uL (rzU 4)) = (ruzzoStepPure M x B_s u).2.1 ∧ r' (uL (rzU 5)) = (ruzzoStepPure M x B_s u).2.2 ∧
        r' (uL (rzU 0)) = x.length ∧ r' (uL (rzU 1)) = ip ∧ r' (uL (rzU 2)) = u ∧ r' (uL (rzU 6)) = B)
      (1160 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2)) K := by
  intro w B_s m B
  obtain ⟨_, _, _, hCMB, _, hBsB, _, hp1, _, _, _⟩ := ruzzoStride_bounds M x.length S_eff
  have h1CM : ruzzoSizeCoeff M ≤ B := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos x.length)) hCMB
  have hp1_B : M.prog.length + 1 ≤ B := le_trans hp1 h1CM
  have h1w : 1 ≤ w.length + 2 := by omega
  have hP_sq : Pcap + 5 ≤ (Pcap + 5) ^ 2 := Nat.le_self_pow (by decide) _
  have hm1 : 1 ≤ m + 20 := by omega
  have hP_mw : (Pcap + 5) ^ 2 ≤ (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hm1 h1w)) (le_of_eq (by ring))
  have hm_mw : (m + 20) * (Pcap + 5) ^ 2 ≤ (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) := Nat.le_mul_of_pos_right _ h1w
  have scale_m : ∀ k c : ℕ, k ≤ m + 20 →
      k * c * (Pcap + 5) ^ 2 ≤ c * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) := fun k c hk =>
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))
      (le_trans (le_of_eq (by ring)) (le_trans (Nat.mul_le_mul_left c hm_mw) (le_of_eq (by ring))))
  have scale_coef : ∀ a b : ℕ, a ≤ b →
      a * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) ≤ b * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    fun _ _ hab => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hab))
  have hst := ruzzoUnpack_bounds M (Nat.two_pow_pos (max 1 S_eff)) hu
  have h8_2 : r8 (uL (rzU 2)) = u := (presBelow_rzU hp8 2).trans h2
  have s9 := (wCopyU_below 14 (rzU 14) (rzU 2) le_rzU w ip r8).mono (fun _ h => h) le_rfl h8K
  refine WRuns.seq_step s9 (S₂ := 1150 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2))
    (fun r9 ⟨h9_14, h9p⟩ h9K => ?_)
    (by rw [h8_2]
        have hb0 : 14 * u + 10 ≤ 10 * (Pcap + 5) ^ 2 :=
          le_trans (by
              have hu_raw : u ≤ ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs) := hu.le
              rw [hPcap_eq]; omega : 14 * u + 10 ≤ 10 * (Pcap + 5))
            (Nat.mul_le_mul_left 10 hP_sq)
        exact rz_step_add_le 10 1150 1160 hb0 hP_mw)
  have hp9 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 14) h9p) hp8
  have h9_14' : r9 (uL (rzU 14)) = u := by rw [h9_14, h8_2]
  have h9_7 : r9 (uL (rzU 7)) = x.length + 1 := (presBelow_rzU h9p 7).trans h8_7
  have h9_8 : r9 (uL (rzU 8)) = B_s := (presBelow_rzU h9p 8).trans h8_8
  have h9_10 : r9 (uL (rzU 10)) = (x.length + 1) * B_s ^ m := (presBelow_rzU h9p 10).trans h8_10
  have h9_pc : r9 (uL (rzU 13)) = (ruzzoUnpackState M x.length B_s u).pc := (presBelow_rzU h9p 13).trans h8_pc
  have hNodup : ((ruzzoUnpackItems M).map Prod.fst).Nodup := by
    dsimp only [ruzzoUnpackItems]; rw [List.map_map]; refine (List.nodup_finRange m).map ?_
    intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; simp at this; exact this)
  have s10 := wUnpackList_runs (rzU 14) (rzU 15) (rzU_ne) (ruzzoUnpackItems M)
    w ip r9 h9K (by rw [h9_14']; exact le_trans hu.le hBP) hPK hNodup
    (fun p hp => by
      simp only [ruzzoUnpackItems, List.mem_map, List.mem_finRange, true_and] at hp
      rcases hp with ⟨i, rfl⟩
      refine ⟨rzU_ne (by omega), rzU_ne (by omega), fun r hr => by
        cases hr; refine ⟨rzU_ne, rzU_ne, by rw [h9_8]; exact le_trans hBsB hBP, fun q hq => by
          simp only [ruzzoUnpackItems, List.mem_map, List.mem_finRange, true_and] at hq
          rcases hq with ⟨j, rfl⟩; exact rzU_ne (by omega)⟩⟩)
    (fun p hp c hc => by
      simp only [ruzzoUnpackItems, List.mem_map, List.mem_finRange, true_and] at hp
      rcases hp with ⟨_, rfl⟩; cases hc)
  have hLenU : (ruzzoUnpackItems M).length = m := by simp [ruzzoUnpackItems, m]
  refine WRuns.seq_step s10 (S₂ := 930 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2))
    (fun r10 ⟨h10_vals, h10_pres⟩ h10K => ?_)
    (by rw [hLenU]
        exact le_trans (Nat.add_le_add_right (scale_m (m + 1) 170 (by omega)) _)
          (le_trans (le_of_eq (by ring)) (scale_coef 1100 1150 (by decide))))
  have hp10_14 : PresBelow 14 r9 r10 := fun v hv =>
    h10_pres v (fin_rzU_ne (by omega)) (fin_rzU_ne (by omega)) fun q hq => by
      simp only [ruzzoUnpackItems, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨i, rfl⟩; exact fin_rzU_ne (by omega)
  have hp10 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 14) hp10_14) hp9
  have h10_7 : r10 (uL (rzU 7)) = x.length + 1 := (hp10_14 (rzU 7) rzU_lt).trans h9_7
  have h10_8 : r10 (uL (rzU 8)) = B_s := (hp10_14 (rzU 8) rzU_lt).trans h9_8
  have h10_10 : r10 (uL (rzU 10)) = (x.length + 1) * B_s ^ m := (hp10_14 (rzU 10) rzU_lt).trans h9_10
  have h10_pc : r10 (uL (rzU 13)) = (ruzzoUnpackState M x.length B_s u).pc := (hp10_14 (rzU 13) rzU_lt).trans h9_pc
  have h10_regs : ∀ i : Fin m, r10 (uL (rzU (19 + i.val))) = (ruzzoUnpackState M x.length B_s u).ds.getD i.val 0 :=
    fun i => by
      have hm := mem_unpackVals_constReg r9 (rzU 8) (fun j : Fin m => rzU (19 + j.val))
        (List.finRange m) u ⟨i.val, by simpa only [List.length_finRange] using i.isLt⟩
      simp only [List.getElem_finRange] at hm
      have hmem : (rzU (19 + i.val), (unpackListNat B_s m u).1.getD i.val 0) ∈
          unpackVals r9 (r9 (uL (rzU 14))) (ruzzoUnpackItems M) := by
        rw [h9_14', ← h9_8]; simpa [ruzzoUnpackItems] using hm
      exact h10_vals _ hmem
  refine (wSwitchU_runs (rzU 13) M.prog.length _ (ruzzoConstHaltProg M 2) w ip r10
    (S_br := 920 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2)) h10K (fun r11 h11u h11K => ?_)).mono
    (fun _ h => h)
    (by rw [h10_pc]
        have hpc_lt : (ruzzoUnpackState M x.length B_s u).pc ≤ B := le_trans hst.2.2.2.1.le hp1_B
        have hb0 : 7 * (ruzzoUnpackState M x.length B_s u).pc + 2 * M.prog.length + 5 ≤
            10 * (Pcap + 5) ^ 2 :=
          le_trans (by dsimp only [B, B_s, m] at hpc_lt hp1_B ⊢; rw [hPcap_eq]; omega) (Nat.mul_le_mul_left 10 hP_sq)
        linarith [rz_step_add_le 10 920 930 hb0 hP_mw]) le_rfl
  have hp11 := presBelow_trans (presBelow_of_userPreserved 7 h11u) hp10
  have h11_7 : r11 (uL (rzU 7)) = x.length + 1 := (h11u (rzU 7)).trans h10_7
  have h11_8 : r11 (uL (rzU 8)) = B_s := (h11u (rzU 8)).trans h10_8
  have h11_10 : r11 (uL (rzU 10)) = (x.length + 1) * B_s ^ m := (h11u (rzU 10)).trans h10_10
  have h11_regs : ∀ i : Fin m, r11 (uL (rzU (19 + i.val))) = (ruzzoUnpackState M x.length B_s u).ds.getD i.val 0 :=
    fun i => (h11u _).trans (h10_regs i)
  rw [h10_pc]
  exact (ruzzoInstrProg_runs M S_eff u x tail ip hu r11 rg hip_le h0 h1 h2 h6
    hp11 h11_7 h11_8 h11_10 h11_regs hhf_ne h11K hK_B).mono (fun _ h => h) (by rw [hPcap_eq]) le_rfl

private theorem ruzzoStepProg_runs (M : RuzzoATM) (S_eff : ℕ) (x : Word)
    (tail : List Bool) (ip u : ℕ)
    (hu : u < ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs))
    (rg : Fin (7 + ruzzoAuxRegs M + 12) → ℕ)
    (hip_le : ip ≤ (encInputPrefix x ++ tail).length + 1)
    (h0 : rg (uL (rzU 0)) = x.length) (h1 : rg (uL (rzU 1)) = ip) (h2 : rg (uL (rzU 2)) = u)
    (h6 : rg (uL (rzU 6)) = ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)) :
    let w := encInputPrefix x ++ tail; let B_s := 2 ^ max 1 S_eff; let m := max 1 M.numRegs
    let B := ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ m)
    WRuns (ruzzoStepProg M) w ip rg true ip
      (fun r' => (r' (uL (rzU 3)) = 0 ↔ (ruzzoStepPure M x B_s u).1 = true) ∧
        r' (uL (rzU 4)) = (ruzzoStepPure M x B_s u).2.1 ∧ r' (uL (rzU 5)) = (ruzzoStepPure M x B_s u).2.2 ∧
        r' (uL (rzU 0)) = x.length ∧ r' (uL (rzU 1)) = ip ∧ r' (uL (rzU 2)) = u ∧ r' (uL (rzU 6)) = B)
      (2000 * (m + 20) * (2 * B + 50) ^ 2 * (w.length + 2))
      (max (maxRegVal rg) ((2 * B + 100) + 2 * x.length + 2)) := by
  intro w B_s m B
  set Pcap := 2 * B + 20
  set K := max (maxRegVal rg) ((2 * B + 100) + 2 * x.length + 2)
  obtain ⟨_, h1B, _, hCMB, _, _, _, _, _, _, _⟩ := ruzzoStride_bounds M x.length S_eff
  have h1CM : ruzzoSizeCoeff M ≤ B := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos x.length)) hCMB
  have h1w : 1 ≤ w.length + 2 := by omega
  have h25p : 25 ≤ (Pcap + 5) ^ 2 := by nlinarith only [Nat.le_add_left 5 Pcap]
  have hP_sq : Pcap + 5 ≤ (Pcap + 5) ^ 2 := Nat.le_self_pow (by decide) _
  have hP2_le : (Pcap + 5) ^ 2 ≤ (2 * B + 50) ^ 2 := Nat.pow_le_pow_left (by dsimp [Pcap]; omega) 2
  have hm1 : 1 ≤ m + 20 := by omega
  have hP_mw : (Pcap + 5) ^ 2 ≤ (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hm1 h1w)) (le_of_eq (by ring))
  have scale_mw : ∀ c : ℕ, c * (Pcap + 5) ^ 2 ≤ c * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    fun c => le_trans (Nat.mul_le_mul_left c hP_mw) (le_of_eq (by ring))
  have scale_coef : ∀ a b : ℕ, a ≤ b →
      a * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) ≤ b * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2) :=
    fun _ _ hab => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hab))
  have hBP : B ≤ Pcap := by dsimp [Pcap]; omega
  have hPK : Pcap ≤ K := le_trans (by dsimp [Pcap]; omega) (le_max_right _ _)
  have h2BK : 2 * B + 1 ≤ K := le_trans (by omega) (le_max_right _ _)
  have hK_pos : 1 ≤ K := le_trans h1B (le_trans hBP hPK)
  have hst := ruzzoUnpack_bounds M (Nat.two_pow_pos (max 1 S_eff)) hu
  have hhf_B : (ruzzoUnpackState M x.length B_s u).hf ≤ B := le_trans hst.2.2.2.2.le h1CM
  have hb_hf : ∀ k : ℕ, k ≤ B → 16 * (k + 2) + 22 ≤ 10 * (Pcap + 5) ^ 2 := fun k hk =>
    le_trans (by dsimp [Pcap]; omega : 16 * (k + 2) + 22 ≤ 10 * (Pcap + 5)) (Nat.mul_le_mul_left 10 hP_sq)
  have halt_mono : ∀ {c : ℕ} (hc : 40 ≤ c) {r_br : Fin (7 + ruzzoAuxRegs M + 12) → ℕ},
      PresBelow 7 rg r_br → r_br (uL (rzU 2)) = u → maxRegVal r_br ≤ K →
      ((ruzzoUnpackState M x.length B_s u).hf = 1 ∨ (ruzzoUnpackState M x.length B_s u).hf = 2) →
      WRuns (ruzzoHaltStayProg M) w ip r_br true ip
        (fun r' => (r' (uL (rzU 3)) = 0 ↔ (ruzzoStepPure M x B_s u).1 = true) ∧
          r' (uL (rzU 4)) = (ruzzoStepPure M x B_s u).2.1 ∧ r' (uL (rzU 5)) = (ruzzoStepPure M x B_s u).2.2 ∧
          r' (uL (rzU 0)) = x.length ∧ r' (uL (rzU 1)) = ip ∧ r' (uL (rzU 2)) = u ∧ r' (uL (rzU 6)) = B)
        (c * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2)) K := fun {c} hc {r_br} hpr h2r hrK hhf12 => by
    have hstp : ruzzoStepPure M x B_s u = (false, u, u) := by
      unfold ruzzoStepPure; rcases hhf12 with he | he <;> simp [he]
    exact (ruzzoHaltStayProg_runs M x.length u B K w ip r_br rg hpr h2r hu.le hrK h1B hK_pos h0 h6).mono
      (fun r' ⟨o3, o4, o5, o0, o1', o2, o6⟩ =>
        ⟨by rw [o3, hstp]; simp, by rw [o4, hstp], by rw [o5, hstp], o0, o1'.trans h1, o2, o6⟩)
      (le_trans (le_trans (Nat.mul_le_mul_left 40 (le_trans (Nat.add_le_add_right hBP 5) hP_sq))
        (scale_mw 40)) (scale_coef 40 _ hc)) le_rfl
  unfold ruzzoStepProg
  refine (ruzzoUnpackMeta_runs M S_eff x w ip u hu rg h0 h2 h6
    (S_cont := 1200 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2))
    (le_max_left _ _) h2BK hPK hBP rfl
    (fun r4 ⟨h4_7, h4_8, h4_10, h4_hf, h4_pc, hp4⟩ h4K => ?_)).mono
    (fun _ h => h)
    (le_trans (rz_step_add_le 800 1200 2000 le_rfl hP_mw) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP2_le)))
    le_rfl
  have s5 := (wConstU_below 14 (rzU 14) le_rzU 1 w ip r4).mono (fun _ h => h) le_rfl (max_le h4K hK_pos)
  refine WRuns.seq_step s5 (S₂ := 1190 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2))
    (fun r5 ⟨h5_14, h5p⟩ h5K => ?_)
    (rz_step_add_le 10 1190 1200 (by nlinarith only [h25p] : 1 + 1 ≤ 10 * (Pcap + 5) ^ 2) hP_mw)
  have hp5 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 14) h5p) hp4
  have h5_hf := (presBelow_rzU h5p 12).trans h4_hf; have h5_pc := (presBelow_rzU h5p 13).trans h4_pc
  have h5_7 := (presBelow_rzU h5p 7).trans h4_7; have h5_8 := (presBelow_rzU h5p 8).trans h4_8
  have h5_10 := (presBelow_rzU h5p 10).trans h4_10; have h5_2 := (presBelow_rzU hp5 2).trans h2
  refine (wIfEqU_runs (rzU 12) (rzU 14) _ _ w ip r5
    (S_br := 1180 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2)) h5K
    (fun heq1 r6 h6u h6K => ?_) (fun hne1 r6 h6u h6K => ?_)).mono (fun _ h => h)
    (by rw [h5_hf, h5_14]
        linarith [rz_step_add_le 10 1180 1190
          (le_trans (by omega : 16 * ((ruzzoUnpackState M x.length B_s u).hf + 1) + 22 ≤
            16 * ((ruzzoUnpackState M x.length B_s u).hf + 2) + 22) (hb_hf _ hhf_B)) hP_mw]) le_rfl
  · rw [h5_hf, h5_14] at heq1
    exact halt_mono (by decide) (presBelow_trans (presBelow_of_userPreserved 7 h6u) hp5)
      ((h6u (rzU 2)).trans h5_2) h6K (Or.inl heq1)
  · rw [h5_hf, h5_14] at hne1
    have hp6 := presBelow_trans (presBelow_of_userPreserved 7 h6u) hp5
    have h6_hf := (h6u (rzU 12)).trans h5_hf; have h6_pc := (h6u (rzU 13)).trans h5_pc
    have h6_7 := (h6u (rzU 7)).trans h5_7; have h6_8 := (h6u (rzU 8)).trans h5_8
    have h6_10 := (h6u (rzU 10)).trans h5_10; have h6_2 := (h6u (rzU 2)).trans h5_2
    have s7 := (wConstU_below 14 (rzU 14) le_rzU 2 w ip r6).mono (fun _ h => h) le_rfl (max_le h6K (by omega))
    refine WRuns.seq_step s7 (S₂ := 1170 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2))
      (fun r7 ⟨h7_14, h7p⟩ h7K => ?_)
      (rz_step_add_le 10 1170 1180 (by nlinarith only [h25p] : 2 + 1 ≤ 10 * (Pcap + 5) ^ 2) hP_mw)
    have hp7 := presBelow_trans (presBelow_mono (by decide : 7 ≤ 14) h7p) hp6
    have h7_hf := (presBelow_rzU h7p 12).trans h6_hf; have h7_pc := (presBelow_rzU h7p 13).trans h6_pc
    have h7_7 := (presBelow_rzU h7p 7).trans h6_7; have h7_8 := (presBelow_rzU h7p 8).trans h6_8
    have h7_10 := (presBelow_rzU h7p 10).trans h6_10; have h7_2 := (presBelow_rzU hp7 2).trans h2
    refine (wIfEqU_runs (rzU 12) (rzU 14) _ _ w ip r7
      (S_br := 1160 * (m + 20) * (Pcap + 5) ^ 2 * (w.length + 2)) h7K
      (fun heq2 r8 h8u h8K => ?_) (fun hne2 r8 h8u h8K => ?_)).mono (fun _ h => h)
      (by rw [h7_hf, h7_14]; linarith [rz_step_add_le 10 1160 1170 (hb_hf _ hhf_B) hP_mw]) le_rfl
    · rw [h7_hf, h7_14] at heq2
      exact halt_mono (by decide) (presBelow_trans (presBelow_of_userPreserved 7 h8u) hp7)
        ((h8u (rzU 2)).trans h7_2) h8K (Or.inr heq2)
    · rw [h7_hf, h7_14] at hne2
      have hp8 := presBelow_trans (presBelow_of_userPreserved 7 h8u) hp7
      exact ruzzoExecDecoded_runs M S_eff x tail ip u hu r8 rg hip_le hp8 h0 h1 h2 h6
        ((h8u (rzU 7)).trans h7_7) ((h8u (rzU 8)).trans h7_8) ((h8u (rzU 10)).trans h7_10)
        ((h8u (rzU 13)).trans h7_pc) (fun h => by rcases h with h1e | h2e <;> [exact hne1 h1e; exact hne2 h2e])
        h8K hPK hBP rfl (le_max_right _ _)

private def castAltGridWidth {B₁ B₂ : ℕ} (h : B₁ = B₂) (G : AltGridMachine 1 B₁) :
    AltGridMachine 1 B₂ where
  timeBound := G.timeBound
  mode t u := G.mode t fun _ => (u 0).cast h.symm
  leftNext t u _ := (G.leftNext t (fun _ => (u 0).cast h.symm) 0).cast h
  rightNext t u _ := (G.rightNext t (fun _ => (u 0).cast h.symm) 0).cast h
  leafVal u := G.leafVal fun _ => (u 0).cast h.symm
  startCfg _ := (G.startCfg 0).cast h

private theorem castAltGridWidth_accepts {B₁ B₂ : ℕ} (h : B₁ = B₂) (G : AltGridMachine 1 B₁) :
    (castAltGridWidth h G).accepts = G.accepts := by
  subst h
  have hev : ∀ (t : ℕ) (u : Fin 1 → Fin B₁),
      (castAltGridWidth rfl G).eval t u = G.eval t u := by
    intro t; induction t with
    | zero => intro u; have hu : (fun _ : Fin 1 => (u 0).cast (Eq.symm rfl)) = u := by funext i; fin_cases i; rfl
              change G.leafVal (fun _ => (u 0).cast (Eq.symm rfl)) = G.leafVal u; rw [hu]
    | succ t ih =>
      intro u
      have hu : (fun _ : Fin 1 => (u 0).cast (Eq.symm rfl)) = u := by funext i; fin_cases i; rfl
      have hmode : (castAltGridWidth rfl G).mode t u = G.mode t u := by
        change G.mode t (fun _ => (u 0).cast (Eq.symm rfl)) = G.mode t u; rw [hu]
      have hl : (castAltGridWidth rfl G).leftNext t u = G.leftNext t u := by
        change (fun _ : Fin 1 => (G.leftNext t (fun _ => (u 0).cast (Eq.symm rfl)) 0).cast rfl) = G.leftNext t u
        rw [hu]; funext i; fin_cases i; rfl
      have hr : (castAltGridWidth rfl G).rightNext t u = G.rightNext t u := by
        change (fun _ : Fin 1 => (G.rightNext t (fun _ => (u 0).cast (Eq.symm rfl)) 0).cast rfl) = G.rightNext t u
        rw [hu]; funext i; fin_cases i; rfl
      show (match (castAltGridWidth rfl G).mode t u with
        | .existsMode => (castAltGridWidth rfl G).eval t ((castAltGridWidth rfl G).leftNext t u) ||
            (castAltGridWidth rfl G).eval t ((castAltGridWidth rfl G).rightNext t u)
        | .forallMode => (castAltGridWidth rfl G).eval t ((castAltGridWidth rfl G).leftNext t u) &&
            (castAltGridWidth rfl G).eval t ((castAltGridWidth rfl G).rightNext t u)) = _
      rw [hmode, hl, hr, ih (G.leftNext t u), ih (G.rightNext t u)]
      cases hm : G.mode t u <;> simp only [AltGridMachine.eval, hm]
  simp only [AltGridMachine.accepts]; rw [hev]; congr 1; funext i; fin_cases i; rfl

private theorem ruzzoPackState_init_zero (M : RuzzoATM) (n B_s : ℕ) :
    ruzzoPackState M n B_s [] 0 0 = 0 := by
  have hlist : ((List.finRange (max 1 M.numRegs)).map fun i => ([] : List ℕ).getD i.val 0) =
      List.replicate (max 1 M.numRegs) 0 := by
    apply List.ext_getElem (by simp); intro i hi _; simp [List.getD_eq_getElem?_getD]
  unfold ruzzoPackState; rw [hlist, packListNat_replicate_zero]; simp

private theorem ruzzoPackState_initWordCfg (M : RuzzoATM) (n B_s : ℕ) :
    ruzzoPackState M n B_s
      ((List.finRange (max 1 M.numRegs)).map fun i =>
        if h : i.val < M.numRegs then (initWordCfg M.numRegs).2 ⟨i.val, h⟩ else 0)
      (clampPC M (initWordCfg M.numRegs).1) 0 =
      ruzzoPackState M n B_s [] 0 0 := by
  have hlist : ((List.finRange (max 1 M.numRegs)).map fun i =>
      ((List.finRange (max 1 M.numRegs)).map fun j =>
        if h : j.val < M.numRegs then (initWordCfg M.numRegs).2 ⟨j.val, h⟩ else 0).getD i.val 0) =
      ((List.finRange (max 1 M.numRegs)).map fun i => ([] : List ℕ).getD i.val 0) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_finRange] at hi
    rw [List.getElem_map, List.getElem_finRange]
    simp only [Fin.val_cast, Fin.val_mk, List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa only [List.length_finRange] using hi),
      List.getElem_finRange]
    simp only [Option.map_some, Option.getD_some, Fin.val_cast, Fin.val_mk, initWordCfg]
    split_ifs <;> simp only [List.getElem_map, List.getElem_finRange]
  unfold ruzzoPackState
  rw [hlist]
  simp [initWordCfg, clampPC]

/-- Explicit `UniformGridSpec` compiling `M : RuzzoATM` with alternating time/space parameter
expressions `(tExpr, sExpr)`. -/
def ruzzoATMGridSpec (M : RuzzoATM) (tExpr sExpr : ParamExpr) : UniformGridSpec where
  auxRegs := ruzzoAuxRegs M
  sizeExpr := atispSizeExpr (ruzzoSizeCoeff M) 1 (max 1 M.numRegs) sExpr
  depthExpr := tExpr
  startProg := ruzzoStartProg M
  leafProg := ruzzoLeafProg M
  stepProg := ruzzoStepProg M

private theorem ruzzoATMGridSpec_size_eq (M : RuzzoATM) (tExpr sExpr : ParamExpr) (n : ℕ) :
    (ruzzoATMGridSpec M tExpr sExpr).sizeExpr.eval n =
      ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 (sExpr.eval n)) ^ max 1 M.numRegs) := by
  simpa [ruzzoATMGridSpec, one_mul] using
    (atispSizeExpr_bounds (by have := ruzzoSizeCoeff_pos M; omega) (le_refl 1)
      (le_max_left 1 M.numRegs) sExpr n).1

/-- Grid machine instance for `ruzzoATMGridSpec M tExpr sExpr` on input `x`. -/
noncomputable def ruzzoATMGridForSpec (M : RuzzoATM) (tExpr sExpr : ParamExpr) (x : Word) :
    AltGridMachine 1 ((ruzzoATMGridSpec M tExpr sExpr).sizeExpr.eval x.length) :=
  castAltGridWidth (ruzzoATMGridSpec_size_eq M tExpr sExpr x.length).symm
    (ruzzoATMGrid M (tExpr.eval x.length) (sExpr.eval x.length) x)

/-- Soundness and resource validity of `ruzzoATMGridSpec M tExpr sExpr` whenever `M` decides `L` in
simultaneous time `tExpr.eval` and space `sExpr.eval`. -/
theorem ruzzoATMGridSpec_valid (M : RuzzoATM) (tExpr sExpr : ParamExpr) {L : Word → Bool}
    (hM : M.DecidesIn tExpr.eval sExpr.eval L) :
    (ruzzoATMGridSpec M tExpr sExpr).Valid L
      (ruzzoATMGridForSpec M tExpr sExpr)
      (ruzzoSubSteps M sExpr) (ruzzoSubPeak M sExpr) where
  start_wf := ruzzoStartProg_wf M
  leaf_wf := ruzzoLeafProg_wf M
  step_wf := ruzzoStepProg_wf M
  start_nhs := ruzzoStartProg_nhs M
  leaf_nhs := ruzzoLeafProg_nhs M
  step_nhs := ruzzoStepProg_nhs M
  size_pos n := by
    rw [ruzzoATMGridSpec_size_eq]
    have h1 := ruzzoSizeCoeff_pos M
    have h2 : 1 ≤ (2 ^ max 1 (sExpr.eval n)) ^ max 1 M.numRegs :=
      Nat.one_le_pow _ _ (Nat.two_pow_pos _)
    exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.succ_pos n) h2)
  time_eq _ := rfl
  accepts_eq x := by
    obtain ⟨hH, hSp, hEv⟩ := hM x
    have hSp' := M.spaceBoundedRun_mono_space hSp (le_max_right 1 (sExpr.eval x.length))
    have hEq := ruzzoATMGrid_eval_eq M (tExpr.eval x.length) (sExpr.eval x.length) x
      (tExpr.eval x.length) (initWordCfg M.numRegs) hH hSp'
    have hStart : (ruzzoATMGrid M (tExpr.eval x.length) (sExpr.eval x.length) x).startCfg =
        fun _ => ⟨ruzzoPackState M x.length (2 ^ max 1 (sExpr.eval x.length))
            ((List.finRange (max 1 M.numRegs)).map fun i =>
              if h : i.val < M.numRegs then (initWordCfg M.numRegs).2 ⟨i.val, h⟩ else 0)
            (clampPC M (initWordCfg M.numRegs).1) 0,
          ruzzoPackState_lt M (fun i hi => by
              rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem (by simpa only [List.length_finRange] using hi),
                List.getElem_finRange]
              simp only [Option.map_some, Option.getD_some, Fin.val_cast, Fin.val_mk]
              split_ifs with hr
              · exact spaceBoundedRun_inSpace hSp' ⟨i, hr⟩
              · exact Nat.two_pow_pos _)
            (by dsimp [clampPC]; omega) (by decide : 0 < 3)⟩ := by
      funext _; apply Fin.ext
      dsimp only [ruzzoATMGrid]
      exact (ruzzoPackState_initWordCfg M x.length (2 ^ max 1 (sExpr.eval x.length))).symm
    dsimp only [ruzzoATMGridForSpec]
    rw [castAltGridWidth_accepts, AltGridMachine.accepts]
    change (ruzzoATMGrid M (tExpr.eval x.length) (sExpr.eval x.length) x).eval (tExpr.eval x.length)
      (ruzzoATMGrid M (tExpr.eval x.length) (sExpr.eval x.length) x).startCfg = L x
    rw [hStart]
    exact hEq.trans hEv
  start_runs x tail ip rg _ h0 h1 h6 := by
    have hsz := ruzzoATMGridSpec_size_eq M tExpr sExpr x.length
    rw [hsz] at h6
    have h1w : 1 ≤ (encInputPrefix x ++ tail).length + 2 := by omega
    have h1s : 1 ≤ ruzzoSubSteps M sExpr x.length := by
      dsimp [ruzzoSubSteps]
      have hm20 : 1 ≤ max 1 M.numRegs + 20 := Nat.le_add_left 1 _
      have h2000 : 1 ≤ 2000 * (max 1 M.numRegs + 20) := Nat.mul_pos (by decide) hm20
      have hsq : 1 ≤ (2 * (ruzzoSizeCoeff M * ((x.length + 1) *
          (2 ^ max 1 (sExpr.eval x.length)) ^ max 1 M.numRegs)) + 50) ^ 2 :=
        Nat.one_le_pow _ _ (by omega)
      exact Nat.mul_pos h2000 hsq
    exact (wConstU_runs (rzU 3) 0 (encInputPrefix x ++ tail) ip rg).mono (fun r' hr' =>
      ⟨by change r' (uL (rzU 3)) = ((ruzzoATMGridForSpec M tExpr sExpr x).startCfg 0).val
          dsimp only [ruzzoATMGridForSpec, castAltGridWidth, Fin.val_cast, ruzzoATMGrid]
          rw [userUpd_self hr', ruzzoPackState_init_zero],
       (userUpd_ne hr' (rzU_ne)).trans h0,
       (userUpd_ne hr' (rzU_ne)).trans h1,
       ((userUpd_ne hr' (rzU_ne)).trans h6).trans hsz.symm⟩)
      (Nat.mul_pos h1s h1w) (max_le (le_max_left _ _) (Nat.zero_le _))
  leaf_runs x tail ip u hu rg _ h0 h1 h2 h6 := by
    have hsz := ruzzoATMGridSpec_size_eq M tExpr sExpr x.length
    rw [hsz] at hu h6
    set B := ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 (sExpr.eval x.length)) ^ max 1 M.numRegs)
    have h1w : 1 ≤ (encInputPrefix x ++ tail).length + 2 := by omega
    have hStepB : 1200 * (B + 5) ^ 2 ≤
        ruzzoSubSteps M sExpr x.length * ((encInputPrefix x ++ tail).length + 2) := by
      have hsq : (B + 5) ^ 2 ≤ (2 * B + 50) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hm20 : 1200 ≤ 2000 * (max 1 M.numRegs + 20) := by
        have h1m : 1 ≤ max 1 M.numRegs + 20 := by omega
        calc 1200 ≤ 2000 * 1 := by decide
          _ ≤ 2000 * (max 1 M.numRegs + 20) := Nat.mul_le_mul_left 2000 h1m
      dsimp [ruzzoSubSteps]
      change 1200 * (B + 5) ^ 2 ≤
        2000 * (max 1 M.numRegs + 20) * (2 * B + 50) ^ 2 * ((encInputPrefix x ++ tail).length + 2)
      exact le_trans (Nat.mul_le_mul hm20 hsq) (Nat.le_mul_of_pos_right _ h1w)
    have hPeakB : 2 * B + 100 ≤ ruzzoSubPeak M sExpr x.length + 2 * x.length + 2 := by
      dsimp only [ruzzoSubPeak, B]; omega
    exact (ruzzoLeafProg_runs M x.length (sExpr.eval x.length) u _ ip rg hu h0 h2 h6).mono
      (fun r' ⟨o3, o0, o1, o2, o6⟩ =>
        ⟨by dsimp only [ruzzoATMGridForSpec, castAltGridWidth, ruzzoATMGrid, Fin.val_cast, Fin.val_mk]
            exact o3,
         o0, o1.trans h1, o2, o6.trans hsz.symm⟩)
      hStepB (max_le (le_max_left _ _) (le_trans hPeakB (le_max_right _ _)))
  step_runs x tail ip u hu rg hip h0 h1 h2 h6 := by
    have hsz := ruzzoATMGridSpec_size_eq M tExpr sExpr x.length
    rw [hsz] at hu h6
    exact (ruzzoStepProg_runs M (sExpr.eval x.length) x tail ip u hu rg hip h0 h1 h2 h6).mono
      (fun r' ⟨o3, o4, o5, o0, o1, o2, o6⟩ =>
        ⟨fun _ =>
          ⟨by dsimp only [ruzzoATMGridForSpec, castAltGridWidth, ruzzoATMGrid, Fin.val_cast, Fin.val_mk]
              have hmode : ((if (ruzzoStepPure M x (2 ^ max 1 (sExpr.eval x.length)) u).1 = true
                  then AltMode.forallMode else AltMode.existsMode) = AltMode.forallMode) ↔
                  (ruzzoStepPure M x (2 ^ max 1 (sExpr.eval x.length)) u).1 = true := by
                cases (ruzzoStepPure M x (2 ^ max 1 (sExpr.eval x.length)) u).1 <;> decide
              exact o3.trans hmode.symm,
           by dsimp only [ruzzoATMGridForSpec, castAltGridWidth, ruzzoATMGrid, Fin.val_cast, Fin.val_mk]
              exact o4,
           by dsimp only [ruzzoATMGridForSpec, castAltGridWidth, ruzzoATMGrid, Fin.val_cast, Fin.val_mk]
              exact o5⟩,
         o0, o1, o2, o6.trans hsz.symm⟩)
      (by dsimp [ruzzoSubSteps]; exact le_rfl)
      (by dsimp [ruzzoSubPeak]; exact le_rfl)

/-- Evaluation, register-peak, and step bounds for affine parameter transforms `a * e + b`. -/
theorem addMulConstExpr_bounds (a b : ℕ) (e : ParamExpr) (n : ℕ) :
    let g := ParamExpr.add (.mul (.const a) e) (.const b)
    g.eval n = a * e.eval n + b ∧
    g.eval n ≤ (a + b + 1) * (e.eval n + 1) ∧
    g.peakBound n ≤ (a + b + 10) * (e.peakBound n + e.eval n + n + 4) ∧
    g.stepBound n ≤ 50 * (a + b + 10) * (e.stepBound n + e.eval n + n + 4) := by
  intro g
  obtain ⟨_, hmk_pk, hmk_st⟩ := mulConstExpr_bounds a e n
  refine ⟨rfl, by dsimp [g, ParamExpr.eval]; nlinarith only [], ?_, ?_⟩
  · dsimp only [g, ParamExpr.peakBound, ParamExpr.eval]
    have h1 : 1 ≤ e.peakBound n + e.eval n + n + 4 := by omega
    have h2 : a * e.eval n + b + 1 ≤ (a + b + 10) * (e.peakBound n + e.eval n + n + 4) := by
      have : e.eval n ≤ e.peakBound n + e.eval n + n + 4 := by omega
      nlinarith only [this, h1]
    have h3 : max n b + 1 ≤ (a + b + 10) * (e.peakBound n + e.eval n + n + 4) := by
      have : n + b + 1 ≤ (a + b + 10) * (e.peakBound n + e.eval n + n + 4) := by
        nlinarith only [h1]
      omega
    have h4 : (ParamExpr.mul (.const a) e).peakBound n ≤
        (a + b + 10) * (e.peakBound n + e.eval n + n + 4) :=
      le_trans hmk_pk (Nat.mul_le_mul_right _ (by omega))
    exact max_le (max_le h4 h3) h2
  · dsimp only [g, ParamExpr.stepBound, ParamExpr.eval]
    have h1 : 1 ≤ e.stepBound n + e.eval n + n + 4 := by omega
    have h2 : (ParamExpr.mul (.const a) e).stepBound n ≤
        30 * (a + b + 10) * (e.stepBound n + e.eval n + n + 4) :=
      le_trans hmk_st (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    have h3 : b + 1 + 14 * (a * e.eval n + b) + 14 ≤
        20 * (a + b + 10) * (e.stepBound n + e.eval n + n + 4) := by
      have : e.eval n + 1 ≤ e.stepBound n + e.eval n + n + 4 := by omega
      nlinarith only [this, h1]
    nlinarith only [h2, h3]

private theorem mul_200_le_205 (k : ℕ) : 200 * (k + 10) + 1 ≤ 205 * (k + 10) := by omega

private theorem ruzzoATMGrid_atisp_bounds (M : RuzzoATM) (tExpr sExpr : ParamExpr)
    (cT dT cS dS : ℕ) :
    let t' := ParamExpr.add (.mul (.const cT) tExpr) (.const dT)
    let s' := ParamExpr.add (.mul (.const cS) sExpr) (.const dS)
    let spec := ruzzoATMGridSpec M t' s'
    let m := max 1 M.numRegs
    let D_exp := m * (cS + dS + 1)
    let D_T := 50 * (cT + dT + 10)
    let C_sz := 1200 * (ruzzoSizeCoeff M + 2) * (m + 2) * (205 * (cS + dS + 10))
    let C_sub := 2000 * (m + 20) * (2 * ruzzoSizeCoeff M + 50) ^ 2
    let C_0 := C_sz + C_sub
    1 ≤ C_0 ∧ 1 ≤ D_exp ∧ 1 ≤ D_T ∧
    (∀ n, spec.depthExpr.eval n ≤ D_T * (tExpr.eval n + 1)) ∧
    (∀ n, spec.depthExpr.peakBound n ≤ D_T * (tExpr.peakBound n + tExpr.eval n + n + 4)) ∧
    (∀ n, spec.depthExpr.stepBound n ≤ D_T * (tExpr.stepBound n + tExpr.eval n + n + 4)) ∧
    (∀ n, spec.sizeExpr.eval n ≤ C_0 * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1))) ∧
    (∀ n, spec.sizeExpr.peakBound n ≤
      C_0 * (sExpr.peakBound n + (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)))) ∧
    (∀ n, spec.sizeExpr.stepBound n ≤
      C_0 * (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1)))) ∧
    (∀ n, ruzzoSubPeak M s' n ≤ C_0 * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1))) ∧
    (∀ n, ruzzoSubSteps M s' n ≤ C_0 * (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) := by
  intro t' s' spec m D_exp D_T C_sz C_sub C_0
  have hm1 : 1 ≤ m := le_max_left _ _
  have hcm1 : 6 ≤ ruzzoSizeCoeff M := ruzzoSizeCoeff_pos M
  have hDexp1 : 1 ≤ D_exp := Nat.mul_pos hm1 (by omega)
  have hBndT : ∀ n,
      t'.eval n ≤ D_T * (tExpr.eval n + 1) ∧
      t'.peakBound n ≤ D_T * (tExpr.peakBound n + tExpr.eval n + n + 4) ∧
      t'.stepBound n ≤ D_T * (tExpr.stepBound n + tExpr.eval n + n + 4) := fun n => by
    obtain ⟨_, hev, hpk, hst⟩ := addMulConstExpr_bounds cT dT tExpr n
    refine ⟨le_trans hev (Nat.mul_le_mul_right _ (by dsimp [D_T]; omega)),
      le_trans hpk (Nat.mul_le_mul_right _ (by dsimp [D_T]; omega)), hst⟩
  have hBndS : ∀ n,
      let Pm := 2 ^ (D_exp * (sExpr.eval n + 1))
      spec.sizeExpr.eval n ≤ C_0 * (n + 2) * Pm ∧
      spec.sizeExpr.peakBound n ≤ C_0 * (sExpr.peakBound n + (n + 2) * Pm) ∧
      spec.sizeExpr.stepBound n ≤ C_0 * (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) ∧
      ruzzoSubPeak M s' n ≤ C_0 * (n + 2) * Pm ∧
      ruzzoSubSteps M s' n ≤ C_0 * (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1)) := fun n => by
    intro Pm
    have hb := atispSizeExpr_bounds (C_M := ruzzoSizeCoeff M) (by omega) (le_refl 1) hm1 s' n
    obtain ⟨hs_eq, hs_ev, hs_pk, hs_st⟩ := addMulConstExpr_bounds cS dS sExpr n
    have hExp : m * 1 * (s'.eval n + 1) ≤ D_exp * (sExpr.eval n + 1) := by
      have h1 : s'.eval n + 1 ≤ (cS + dS + 1) * (sExpr.eval n + 1) := by rw [hs_eq]; nlinarith only []
      rw [mul_one]; exact le_trans (Nat.mul_le_mul_left m h1) (le_of_eq (by dsimp [D_exp]; ring))
    have hPm'_le : 2 ^ (m * 1 * (s'.eval n + 1)) ≤ Pm := Nat.pow_le_pow_right (by decide : 0 < 2) hExp
    have hPm'2_le : 2 ^ (2 * (m * 1) * (s'.eval n + 1)) ≤ 2 ^ (2 * D_exp * (sExpr.eval n + 1)) := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      rw [show 2 * (m * 1) * (s'.eval n + 1) = 2 * (m * 1 * (s'.eval n + 1)) by ring,
          show 2 * D_exp * (sExpr.eval n + 1) = 2 * (D_exp * (sExpr.eval n + 1)) by ring]
      exact Nat.mul_le_mul_left 2 hExp
    have h1Pm : 1 ≤ Pm := Nat.one_le_two_pow
    have hse_Pm : sExpr.eval n ≤ Pm := by
      have : sExpr.eval n ≤ D_exp * (sExpr.eval n + 1) := by
        have := Nat.le_mul_of_pos_left (sExpr.eval n + 1) hDexp1; omega
      exact le_trans this Nat.lt_two_pow_self.le
    have hn4 : sExpr.eval n + n + 4 ≤ 4 * (n + 2) * Pm := by
      have h1 : n + 4 ≤ 2 * (n + 2) := by omega
      have h2 : 2 * (n + 2) ≤ 2 * (n + 2) * Pm := Nat.le_mul_of_pos_right _ h1Pm
      have h3 : sExpr.eval n ≤ 2 * (n + 2) * Pm := by nlinarith only [hse_Pm, h1Pm]
      nlinarith only [h1, h2, h3]
    have hn4_sq : sExpr.eval n + n + 4 ≤ 4 * (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1)) := by
      have hExp2 : D_exp * (sExpr.eval n + 1) ≤ 2 * D_exp * (sExpr.eval n + 1) := by
        rw [Nat.mul_assoc 2 D_exp (sExpr.eval n + 1)]
        exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
      have hPm2 : Pm ≤ 2 ^ (2 * D_exp * (sExpr.eval n + 1)) := Nat.pow_le_pow_right (by decide) hExp2
      have hn_sq : n + 2 ≤ (n + 2) ^ 2 := by nlinarith only []
      calc sExpr.eval n + n + 4 ≤ 4 * (n + 2) * Pm := hn4
        _ ≤ 4 * (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn_sq) hPm2
    have hCsz_le : C_sz ≤ C_0 := Nat.le_add_right _ _
    have hCsub_le : C_sub ≤ C_0 := Nat.le_add_left _ _
    have hs_ev' : (spec.sizeExpr.eval n) ≤ ruzzoSizeCoeff M * (n + 2) * Pm := by
      have h1 := le_trans hb.2.1 (Nat.mul_le_mul_left _ hPm'_le)
      exact h1
    have hB_le : ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 (s'.eval n)) ^ m) ≤
        ruzzoSizeCoeff M * (n + 2) * Pm := by
      have heq := ruzzoATMGridSpec_size_eq M t' s' n
      dsimp [spec] at hs_ev'; rwa [← heq]
    have hS_pk : s'.peakBound n + (n + 2) * 2 ^ (m * 1 * (s'.eval n + 1)) ≤
        5 * (cS + dS + 10) * (sExpr.peakBound n + (n + 2) * Pm) := by
      have h1 : s'.peakBound n ≤ (cS + dS + 10) * (sExpr.peakBound n + 4 * (n + 2) * Pm) :=
        le_trans hs_pk (Nat.mul_le_mul_left _ (by omega))
      have h2 : sExpr.peakBound n + 4 * (n + 2) * Pm ≤ 4 * (sExpr.peakBound n + (n + 2) * Pm) := by
        nlinarith only []
      have h3 : (n + 2) * 2 ^ (m * 1 * (s'.eval n + 1)) ≤ (cS + dS + 10) * (sExpr.peakBound n + (n + 2) * Pm) := by
        have h3a : (n + 2) * 2 ^ (m * 1 * (s'.eval n + 1)) ≤ sExpr.peakBound n + (n + 2) * Pm := by
          have := Nat.mul_le_mul_left (n + 2) hPm'_le; omega
        exact le_trans h3a (Nat.le_mul_of_pos_left _ (by omega))
      have h4 : s'.peakBound n ≤ 4 * (cS + dS + 10) * (sExpr.peakBound n + (n + 2) * Pm) :=
        le_trans h1 (le_trans (Nat.mul_le_mul_left _ h2) (le_of_eq (by ring)))
      nlinarith only [h3, h4]
    have hS_st : s'.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * (m * 1) * (s'.eval n + 1)) ≤
        (205 * (cS + dS + 10)) *
          (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) := by
      have h1 : s'.stepBound n ≤ 50 * (cS + dS + 10) *
          (sExpr.stepBound n + 4 * (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) :=
        le_trans hs_st (Nat.mul_le_mul_left _ (by omega))
      have h2 : sExpr.stepBound n + 4 * (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1)) ≤
          4 * (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) := by
        nlinarith only []
      have h3 : s'.stepBound n ≤ 200 * (cS + dS + 10) *
          (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) :=
        le_trans h1 (le_trans (Nat.mul_le_mul_left _ h2) (le_of_eq (by ring)))
      have h5 : (n + 2) ^ 2 * 2 ^ (2 * (m * 1) * (s'.eval n + 1)) ≤
          1 * (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) := by
        have := Nat.mul_le_mul_left ((n + 2) ^ 2) hPm'2_le; omega
      have h6 : (200 * (cS + dS + 10) + 1) *
          (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) ≤
          (205 * (cS + dS + 10)) *
          (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) := by
        exact Nat.mul_le_mul_right _ (mul_200_le_205 (cS + dS))
      nlinarith only [h3, h5, h6]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hrc : ruzzoSizeCoeff M ≤ C_sz := by
        dsimp [C_sz]
        have h1 : 1 ≤ 1200 * (m + 2) * (205 * (cS + dS + 10)) := by nlinarith only [hm1]
        nlinarith only [h1, hcm1]
      exact le_trans hs_ev' (Nat.mul_le_mul_right Pm (Nat.mul_le_mul_right (n + 2) (le_trans hrc hCsz_le)))
    · have hc_pk : 40 * (ruzzoSizeCoeff M + 2) * (m + 2) * (5 * (cS + dS + 10)) ≤ C_0 := by
        have h1 : 40 * (ruzzoSizeCoeff M + 2) * (m + 2) * (5 * (cS + dS + 10)) ≤ C_sz := by
          dsimp [C_sz]
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) (by omega)
        exact le_trans h1 hCsz_le
      have hbm := Nat.mul_le_mul_left (40 * (ruzzoSizeCoeff M + 2) * (m + 2)) hS_pk
      exact le_trans hb.2.2.1 (le_trans hbm (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ hc_pk)))
    · have hc_st : 1200 * (ruzzoSizeCoeff M + 2) * (m + 2) * (205 * (cS + dS + 10)) ≤ C_0 := hCsz_le
      have hbm := Nat.mul_le_mul_left (1200 * (ruzzoSizeCoeff M + 2) * (m + 2)) hS_st
      exact le_trans hb.2.2.2 (le_trans hbm (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ hc_st)))
    · dsimp [ruzzoSubPeak]
      have hP : 1 ≤ (n + 2) * Pm := Nat.mul_pos (by omega) h1Pm
      have hc : 2 * ruzzoSizeCoeff M + 100 ≤ C_sub := by
        dsimp [C_sub]
        have hm20 : 1 ≤ m + 20 := by omega
        have hsq : (2 * ruzzoSizeCoeff M + 50) ≤ (2 * ruzzoSizeCoeff M + 50) ^ 2 := by nlinarith only [hcm1]
        nlinarith only [hm20, hsq, hcm1]
      have h2B : 2 * (ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 (s'.eval n)) ^ m)) + 100 ≤
          (2 * ruzzoSizeCoeff M + 100) * ((n + 2) * Pm) := by nlinarith only [hB_le, hP]
      exact le_trans h2B (le_trans (Nat.mul_le_mul_right _ (le_trans hc hCsub_le)) (le_of_eq (by ring)))
    · dsimp [ruzzoSubSteps]
      have hP : 1 ≤ (n + 2) * Pm := Nat.mul_pos (by omega) h1Pm
      have hlin : 2 * (ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 (s'.eval n)) ^ m)) + 50 ≤
          (2 * ruzzoSizeCoeff M + 50) * ((n + 2) * Pm) := by nlinarith only [hB_le, hP]
      have hsq := Nat.pow_le_pow_left hlin 2
      have hsq_eq : ((2 * ruzzoSizeCoeff M + 50) * ((n + 2) * Pm)) ^ 2 =
          (2 * ruzzoSizeCoeff M + 50) ^ 2 * ((n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) := by
        dsimp [Pm]; rw [mul_pow, mul_pow, ← pow_mul]; ring
      have hmul := Nat.mul_le_mul_left (2000 * (m + 20)) (le_trans hsq (le_of_eq hsq_eq))
      exact le_trans hmul (le_trans (le_of_eq (by dsimp [C_sub]; ring))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCsub_le)))
  refine ⟨?_, hDexp1, by dsimp [D_T]; omega, fun n => (hBndT n).1, fun n => (hBndT n).2.1,
    fun n => (hBndT n).2.2, fun n => (hBndS n).1, fun n => (hBndS n).2.1, fun n => (hBndS n).2.2.1,
    fun n => (hBndS n).2.2.2.1, fun n => (hBndS n).2.2.2.2⟩
  · dsimp [C_0, C_sub]
    have hm20 : 1 ≤ m + 20 := by omega
    have hsq : 1 ≤ (2 * ruzzoSizeCoeff M + 50) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [hm20, hsq]

/-- Direct simulation theorem compiling any `RuzzoATM` deciding `L` in alternating time `T` and
register bit-width `S` (given via `ParamExpr` bounds `(tExpr, sExpr)` up to linear constants) into
`InClockedPublicCoinIP_Perfect`. -/
theorem ruzzo_decidesIn_atisp_to_ip (M : RuzzoATM) (cT dT cS dS : ℕ) (tExpr sExpr : ParamExpr)
    {L : Word → Bool}
    (h : M.DecidesIn (fun n => cT * tExpr.eval n + dT) (fun n => cS * sExpr.eval n + dS) L) :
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
  let t' := ParamExpr.add (.mul (.const cT) tExpr) (.const dT)
  let s' := ParamExpr.add (.mul (.const cS) sExpr) (.const dS)
  have hM' : M.DecidesIn t'.eval s'.eval L := h
  have hb := ruzzoATMGrid_atisp_bounds M tExpr sExpr cT dT cS dS
  exact uniformGridSpec_atisp_ip (ruzzoATMGridSpec M t' s')
    (ruzzoATMGridSpec_valid M t' s' hM') tExpr sExpr
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
    hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1
    hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2

/-- **Clocked Fortnow–Lund (`1993`) `RuzzoATM` `ATISP` to Public-Coin `IP` Simulation
(`clocked_fl93_ruzzo_atisp_to_ip`):**
Any language in `Ruzzo81UniformCircuitCore.InATISP tExpr.eval sExpr.eval L` belongs to
perfect-completeness `InClockedPublicCoinIP_Perfect`. -/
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
        (fun n => c * (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) + Nat.clog 2 (n + 2) + 1)) L := by
  obtain ⟨M, cT, dT, cS, dS, hM⟩ := h
  exact ruzzo_decidesIn_atisp_to_ip M cT dT cS dS tExpr sExpr hM

private theorem ruzzoATMGrid_nc_bounds (M : RuzzoATM) (k cT dT cS dS : ℕ) :
    let t0 := ParamExpr.mul (.const 1) (.powE logLenExpr (.const k))
    let s0 := ParamExpr.mul (.const 1) logLenExpr
    let t' := ParamExpr.add (.mul (.const cT) t0) (.const dT)
    let s' := ParamExpr.add (.mul (.const cS) s0) (.const dS)
    let spec := ruzzoATMGridSpec M t' s'
    let m := max 1 M.numRegs
    let C_p := 2 ^ (m * (dS + 1)) * 4 ^ (m * cS)
    let D_B := 2 * (m * cS) + 2
    let C_B := 1200 * (ruzzoSizeCoeff M + 2) * (m + 2) * (50 * (cS + dS + 10) * 1260 + 2) * C_p ^ 2 +
      2000 * (m + 20) * (2 * ruzzoSizeCoeff M + 50) ^ 2 * C_p ^ 2
    let C_T := cT + dT + 1
    let C_T2 := 50 * (cT + dT + 10) * (200 * (k + 1) + 1620)
    1 ≤ C_B ∧ 1 ≤ C_T ∧
    (∀ n, spec.depthExpr.eval n ≤ C_T * (logLen n) ^ k) ∧
    (∀ n, spec.sizeExpr.eval n ≤ C_B * (n + 2) ^ D_B) ∧
    (∀ n, spec.sizeExpr.peakBound n ≤ C_B * (n + 2) ^ D_B) ∧
    (∀ n, spec.sizeExpr.stepBound n ≤ C_B * (n + 2) ^ D_B) ∧
    (∀ n, spec.depthExpr.peakBound n ≤ C_T2 * (n + 2) ^ (k + 2)) ∧
    (∀ n, spec.depthExpr.stepBound n ≤ C_T2 * (n + 2) ^ (k + 2)) ∧
    (∀ n, ruzzoSubSteps M s' n ≤ C_B * (n + 2) ^ D_B) ∧
    (∀ n, ruzzoSubPeak M s' n ≤ C_B * (n + 2) ^ D_B) := by
  intro t0 s0 t' s' spec m C_p D_B C_B C_T C_T2
  have hm1 : 1 ≤ m := le_max_left _ _
  have hcm1 : 6 ≤ ruzzoSizeCoeff M := ruzzoSizeCoeff_pos M
  have h1Cp : 1 ≤ C_p := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ 4 (by decide))
  have hCp2 : C_p ≤ C_p ^ 2 := Nat.le_self_pow (by decide) _
  have h1Cp2 : 1 ≤ C_p ^ 2 := Nat.one_le_pow _ _ h1Cp
  have h2pow : ∀ n, 2 ^ (m * 1 * (s'.eval n + 1)) ≤ C_p * (n + 2) ^ (m * cS) := fun n => by
    have hse : m * 1 * (s'.eval n + 1) = m * (dS + 1) + logLen n * (m * cS) := by
      simp only [s', s0, ParamExpr.eval, logLenExpr_eval]; ring
    rw [hse, pow_add, pow_mul 2 (logLen n)]
    have hp := Nat.pow_le_pow_left (two_pow_logLen_le n) (m * cS)
    rw [mul_pow] at hp
    exact le_trans (Nat.mul_le_mul_left _ hp) (le_of_eq (by dsimp [C_p]; ring))
  have hP2 : ∀ {n E : ℕ}, E ≤ D_B → (n + 2) ^ E ≤ (n + 2) ^ D_B :=
    fun hE => Nat.pow_le_pow_right (by omega) hE
  have hBndSz : ∀ n,
      spec.sizeExpr.eval n ≤ C_B * (n + 2) ^ D_B ∧
      spec.sizeExpr.peakBound n ≤ C_B * (n + 2) ^ D_B ∧
      spec.sizeExpr.stepBound n ≤ C_B * (n + 2) ^ D_B ∧
      ruzzoSubPeak M s' n ≤ C_B * (n + 2) ^ D_B ∧
      ruzzoSubSteps M s' n ≤ C_B * (n + 2) ^ D_B := fun n => by
    have hb := atispSizeExpr_bounds (C_M := ruzzoSizeCoeff M) (by omega) (le_refl 1) hm1 s' n
    obtain ⟨hs0_ev, hs0_pk, hs0_st⟩ := mul_logLenExpr_bounds 1 n
    obtain ⟨_, _, hs_pk, hs_st⟩ := addMulConstExpr_bounds cS dS s0 n
    have hPm := h2pow n
    have hPm2 : 2 ^ (2 * (m * 1) * (s'.eval n + 1)) ≤ C_p ^ 2 * (n + 2) ^ (2 * (m * cS)) := by
      rw [show 2 * (m * 1) * (s'.eval n + 1) = m * 1 * (s'.eval n + 1) * 2 by ring, pow_mul]
      exact le_trans (Nat.pow_le_pow_left hPm 2) (by rw [mul_pow, ← pow_mul, mul_comm (m * cS) 2])
    have hn1_D : (n + 2) * (n + 2) ^ (m * cS) ≤ (n + 2) ^ D_B := by
      rw [← pow_succ']; exact hP2 (n := n) (E := m * cS + 1) (by dsimp [D_B]; omega)
    have hn2_D : (n + 2) ^ 2 * (n + 2) ^ (2 * (m * cS)) ≤ (n + 2) ^ D_B := by
      rw [← pow_add]; exact hP2 (n := n) (E := 2 + 2 * (m * cS)) (by dsimp [D_B]; omega)
    have hn1_le : n + 2 ≤ (n + 2) ^ D_B := by
      simpa using hP2 (n := n) (E := 1) (by dsimp [D_B]; omega)
    have hn2_le : (n + 2) ^ 2 ≤ (n + 2) ^ D_B := hP2 (n := n) (E := 2) (by dsimp [D_B]; omega)
    have h1D : 1 ≤ (n + 2) ^ D_B := Nat.one_le_pow _ _ (by omega)
    have hCsz1 : 1200 * (ruzzoSizeCoeff M + 2) * (m + 2) *
        (50 * (cS + dS + 10) * 1260 + 2) * C_p ^ 2 ≤ C_B := by
      dsimp [C_B]; exact Nat.le_add_right _ _
    have hCsub_le : 2000 * (m + 20) * (2 * ruzzoSizeCoeff M + 50) ^ 2 * C_p ^ 2 ≤ C_B := by
      dsimp [C_B]; exact Nat.le_add_left _ _
    have hs0_tot_pk : s0.peakBound n + s0.eval n + n + 4 ≤ 15 * (n + 2) := by
      have hl := logLen_le n; rw [hs0_ev]; linarith only [hs0_pk, hl]
    have hs0_tot_st : s0.stepBound n + s0.eval n + n + 4 ≤ 1260 * (n + 2) ^ 2 := by
      have hl := logLen_le n
      have hsq : n + 2 ≤ (n + 2) ^ 2 := by nlinarith only []
      rw [hs0_ev]; nlinarith only [hs0_st, hl, hsq]
    have hB_le : ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 (s'.eval n)) ^ m) ≤
        ruzzoSizeCoeff M * C_p * (n + 2) ^ (m * cS + 1) := by
      have heq : ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 (s'.eval n)) ^ m) = spec.sizeExpr.eval n :=
        (ruzzoATMGridSpec_size_eq M t' s' n).symm
      rw [heq]
      have h1 := le_trans hb.2.1 (Nat.mul_le_mul_left (ruzzoSizeCoeff M * (n + 2)) hPm)
      have h2 : ruzzoSizeCoeff M * (n + 2) * (C_p * (n + 2) ^ (m * cS)) =
          ruzzoSizeCoeff M * C_p * (n + 2) ^ (m * cS + 1) := by rw [pow_succ']; ring
      exact le_trans h1 (le_of_eq h2)
    have hev : spec.sizeExpr.eval n ≤ C_B * (n + 2) ^ D_B := by
      have hB' : spec.sizeExpr.eval n ≤ ruzzoSizeCoeff M * C_p * (n + 2) ^ D_B := by
        dsimp only [spec]; rw [ruzzoATMGridSpec_size_eq M t' s' n]
        exact le_trans hB_le (Nat.mul_le_mul_left _ (hP2 (by dsimp [D_B]; omega)))
      have hC : ruzzoSizeCoeff M * C_p ≤ C_B := by
        have h1 : 1 ≤ 1200 * (m + 2) * (50 * (cS + dS + 10) * 1260 + 2) := by nlinarith only [hm1]
        have h2 : ruzzoSizeCoeff M ≤ 1200 * (ruzzoSizeCoeff M + 2) * (m + 2) *
            (50 * (cS + dS + 10) * 1260 + 2) := by
          have ha : ruzzoSizeCoeff M * 1 ≤
              (ruzzoSizeCoeff M + 2) * (1200 * (m + 2) * (50 * (cS + dS + 10) * 1260 + 2)) :=
            Nat.mul_le_mul (by omega : ruzzoSizeCoeff M ≤ ruzzoSizeCoeff M + 2) h1
          calc ruzzoSizeCoeff M = ruzzoSizeCoeff M * 1 := (Nat.mul_one _).symm
            _ ≤ (ruzzoSizeCoeff M + 2) * (1200 * (m + 2) * (50 * (cS + dS + 10) * 1260 + 2)) := ha
            _ = 1200 * (ruzzoSizeCoeff M + 2) * (m + 2) * (50 * (cS + dS + 10) * 1260 + 2) := by ring
        exact le_trans (Nat.mul_le_mul h2 hCp2) hCsz1
      exact le_trans hB' (Nat.mul_le_mul_right _ hC)
    have hpk : spec.sizeExpr.peakBound n ≤ C_B * (n + 2) ^ D_B := by
      have h1 : s'.peakBound n + (n + 2) * 2 ^ (m * 1 * (s'.eval n + 1)) ≤
          (15 * (cS + dS + 10) + C_p) * (n + 2) ^ D_B := by
        have ha : s'.peakBound n ≤ 15 * (cS + dS + 10) * (n + 2) ^ D_B := by
          have hs1 := le_trans hs_pk (Nat.mul_le_mul_left (cS + dS + 10) hs0_tot_pk)
          exact le_trans hs1 (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ hn1_le))
        have hb' : (n + 2) * 2 ^ (m * 1 * (s'.eval n + 1)) ≤ C_p * (n + 2) ^ D_B := by
          calc (n + 2) * 2 ^ (m * 1 * (s'.eval n + 1))
              ≤ (n + 2) * (C_p * (n + 2) ^ (m * cS)) := Nat.mul_le_mul_left _ hPm
            _ = C_p * ((n + 2) * (n + 2) ^ (m * cS)) := by ring
            _ ≤ C_p * (n + 2) ^ D_B := Nat.mul_le_mul_left _ hn1_D
        nlinarith only [ha, hb']
      have hc : 40 * (ruzzoSizeCoeff M + 2) * (m + 2) * (15 * (cS + dS + 10) + C_p) ≤ C_B := by
        have h10 : 40 * (ruzzoSizeCoeff M + 2) * (m + 2) ≤
            1200 * (ruzzoSizeCoeff M + 2) * (m + 2) := by nlinarith only [hcm1, hm1]
        have h11 : 15 * (cS + dS + 10) + C_p ≤ (50 * (cS + dS + 10) * 1260 + 2) * C_p ^ 2 := by
          have h11a : 15 * (cS + dS + 10) ≤ 50 * (cS + dS + 10) * 1260 * C_p ^ 2 := by
            have ha := Nat.le_mul_of_pos_right (15 * (cS + dS + 10)) h1Cp2
            nlinarith only [ha]
          have h11b : C_p ≤ 2 * C_p ^ 2 := by nlinarith only [hCp2]
          linarith only [h11a, h11b]
        have h10_11 : 40 * (ruzzoSizeCoeff M + 2) * (m + 2) * (15 * (cS + dS + 10) + C_p) ≤
            1200 * (ruzzoSizeCoeff M + 2) * (m + 2) * ((50 * (cS + dS + 10) * 1260 + 2) * C_p ^ 2) :=
          Nat.mul_le_mul h10 h11
        have heq_mul : 1200 * (ruzzoSizeCoeff M + 2) * (m + 2) * ((50 * (cS + dS + 10) * 1260 + 2) * C_p ^ 2) =
            1200 * (ruzzoSizeCoeff M + 2) * (m + 2) * (50 * (cS + dS + 10) * 1260 + 2) * C_p ^ 2 := by ring
        exact le_trans (le_trans h10_11 (le_of_eq heq_mul)) hCsz1
      exact le_trans hb.2.2.1 (le_trans (Nat.mul_le_mul_left _ h1)
        (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ hc)))
    have hst : spec.sizeExpr.stepBound n ≤ C_B * (n + 2) ^ D_B := by
      have h1 : s'.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * (m * 1) * (s'.eval n + 1)) ≤
          (50 * (cS + dS + 10) * 1260 + 2) * C_p ^ 2 * (n + 2) ^ D_B := by
        have ha : s'.stepBound n ≤ 50 * (cS + dS + 10) * 1260 * C_p ^ 2 * (n + 2) ^ D_B := by
          have hs1 := le_trans hs_st (Nat.mul_le_mul_left (50 * (cS + dS + 10)) hs0_tot_st)
          have hs2 := Nat.mul_le_mul_right ((n + 2) ^ 2)
            (Nat.le_mul_of_pos_right (50 * (cS + dS + 10) * 1260) h1Cp2)
          have hs3 : 50 * (cS + dS + 10) * (1260 * (n + 2) ^ 2) ≤
              50 * (cS + dS + 10) * 1260 * C_p ^ 2 * (n + 2) ^ 2 := by nlinarith only [hs2]
          exact le_trans hs1 (le_trans hs3 (le_trans (le_of_eq (by ring))
            (Nat.mul_le_mul_left (50 * (cS + dS + 10) * 1260 * C_p ^ 2) hn2_le)))
        have hb' : (n + 2) ^ 2 * 2 ^ (2 * (m * 1) * (s'.eval n + 1)) ≤ C_p ^ 2 * (n + 2) ^ D_B := by
          calc (n + 2) ^ 2 * 2 ^ (2 * (m * 1) * (s'.eval n + 1))
              ≤ (n + 2) ^ 2 * (C_p ^ 2 * (n + 2) ^ (2 * (m * cS))) := Nat.mul_le_mul_left _ hPm2
            _ = C_p ^ 2 * ((n + 2) ^ 2 * (n + 2) ^ (2 * (m * cS))) := by ring
            _ ≤ C_p ^ 2 * (n + 2) ^ D_B := Nat.mul_le_mul_left _ hn2_D
        nlinarith only [ha, hb']
      exact le_trans hb.2.2.2 (le_trans (Nat.mul_le_mul_left _ h1)
        (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ hCsz1)))
    have hsb_pk : ruzzoSubPeak M s' n ≤ C_B * (n + 2) ^ D_B := by
      dsimp [ruzzoSubPeak]
      have hB_D : ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 (s'.eval n)) ^ m) ≤
          ruzzoSizeCoeff M * C_p * (n + 2) ^ D_B :=
        le_trans hB_le (Nat.mul_le_mul_left _ (hP2 (by dsimp [D_B]; omega)))
      have h2C : 2 * ruzzoSizeCoeff M * C_p + 100 ≤ C_B := by
        have h1 : 2 * ruzzoSizeCoeff M * C_p ≤
            1200 * (ruzzoSizeCoeff M + 2) * (m + 2) * (50 * (cS + dS + 10) * 1260 + 2) * C_p ^ 2 := by
          have ha : 1 ≤ (m + 2) * (50 * (cS + dS + 10) * 1260 + 2) := by nlinarith only [hm1]
          have hb' : 2 * ruzzoSizeCoeff M ≤
              1200 * (ruzzoSizeCoeff M + 2) * (m + 2) * (50 * (cS + dS + 10) * 1260 + 2) := by
            have hb0 := Nat.mul_le_mul (by omega : 2 * ruzzoSizeCoeff M ≤ 1200 * (ruzzoSizeCoeff M + 2)) ha
            simpa only [mul_one, mul_assoc] using hb0
          exact Nat.mul_le_mul hb' hCp2
        have h2 : 100 ≤ 2000 * (m + 20) * (2 * ruzzoSizeCoeff M + 50) ^ 2 * C_p ^ 2 := by
          have h2a : 100 ≤ 2000 * (m + 20) * 50 ^ 2 := by
            have : 100 ≤ 2000 * 1 * 50 ^ 2 := by decide
            exact le_trans this (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left 2000 (Nat.le_trans (by decide : 1 ≤ 20) (Nat.le_add_left 20 m))))
          have hsq : 50 ^ 2 ≤ (2 * ruzzoSizeCoeff M + 50) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have h2b := Nat.mul_le_mul_left (2000 * (m + 20)) hsq
          exact le_trans (le_trans h2a h2b) (Nat.le_mul_of_pos_right _ h1Cp2)
        dsimp [C_B]; exact Nat.add_le_add h1 h2
      nlinarith only [hB_D, h1D, h2C]
    have hsb_st : ruzzoSubSteps M s' n ≤ C_B * (n + 2) ^ D_B := by
      dsimp [ruzzoSubSteps]
      have hn_mc : 1 ≤ (n + 2) ^ (m * cS + 1) := Nat.one_le_pow _ _ (by omega)
      have hlin : 2 * (ruzzoSizeCoeff M * ((n + 1) * (2 ^ max 1 (s'.eval n)) ^ m)) + 50 ≤
          (2 * ruzzoSizeCoeff M + 50) * C_p * (n + 2) ^ (m * cS + 1) := by
        nlinarith only [hB_le, h1Cp, hn_mc]
      have hsq := Nat.pow_le_pow_left hlin 2
      have hsq_eq : ((2 * ruzzoSizeCoeff M + 50) * C_p * (n + 2) ^ (m * cS + 1)) ^ 2 =
          (2 * ruzzoSizeCoeff M + 50) ^ 2 * C_p ^ 2 * (n + 2) ^ D_B := by
        rw [mul_pow, mul_pow, ← pow_mul]
        congr 2; dsimp [D_B]; ring
      have hm := Nat.mul_le_mul_left (2000 * (m + 20)) (le_trans hsq (le_of_eq hsq_eq))
      exact le_trans hm (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ hCsub_le))
    exact ⟨hev, hpk, hst, hsb_pk, hsb_st⟩
  have hBndT : ∀ n,
      spec.depthExpr.eval n ≤ C_T * (logLen n) ^ k ∧
      spec.depthExpr.peakBound n ≤ C_T2 * (n + 2) ^ (k + 2) ∧
      spec.depthExpr.stepBound n ≤ C_T2 * (n + 2) ^ (k + 2) := fun n => by
    obtain ⟨ht0_ev, ht0_pk, ht0_st⟩ := mul_pow_logLenExpr_bounds 1 k n
    obtain ⟨_, _, ht_pk, ht_st⟩ := addMulConstExpr_bounds cT dT t0 n
    have hl := logLen_le n
    have h1n : 1 ≤ n + 2 := by omega
    have h1lk : 1 ≤ (logLen n) ^ k := Nat.one_le_pow k _ (by have := logLen_ge_two n; omega)
    have hn_le : n + 4 ≤ 2 * (n + 2) ^ (k + 2) := by
      have : n + 2 ≤ (n + 2) ^ (k + 2) := Nat.le_self_pow (by omega) _
      have : 1 ≤ (n + 2) ^ (k + 2) := Nat.one_le_pow _ _ h1n
      omega
    have hpow_k : (logLen n) ^ k ≤ (n + 2) ^ (k + 2) :=
      le_trans (Nat.pow_le_pow_left hl k) (Nat.pow_le_pow_right h1n (by omega))
    have hpow_k1 : (n + 2) ^ (k + 1) ≤ (n + 2) ^ (k + 2) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ h1n
    refine ⟨?_, ?_, ?_⟩
    · simp only [spec, ruzzoATMGridSpec, t', t0, ParamExpr.eval, logLenExpr_eval, one_mul]
      dsimp [C_T]; nlinarith only [h1lk]
    · have htot : t0.peakBound n + t0.eval n + n + 4 ≤ (200 * (k + 1) + 1620) * (n + 2) ^ (k + 2) := by
        have h1 : t0.peakBound n ≤ 11 * (n + 2) ^ (k + 2) := by nlinarith only [ht0_pk, hpow_k1]
        rw [ht0_ev, one_mul]; nlinarith only [h1, hpow_k, hn_le]
      have h2 := le_trans ht_pk (Nat.mul_le_mul_left (cT + dT + 10) htot)
      have h3 : (cT + dT + 10) * ((200 * (k + 1) + 1620) * (n + 2) ^ (k + 2)) ≤ C_T2 * (n + 2) ^ (k + 2) := by
        calc (cT + dT + 10) * ((200 * (k + 1) + 1620) * (n + 2) ^ (k + 2))
            ≤ 50 * ((cT + dT + 10) * ((200 * (k + 1) + 1620) * (n + 2) ^ (k + 2))) :=
              Nat.le_mul_of_pos_left _ (by decide)
          _ = C_T2 * (n + 2) ^ (k + 2) := by dsimp [C_T2]; ring
      exact le_trans h2 h3
    · have htot : t0.stepBound n + t0.eval n + n + 4 ≤ (200 * (k + 1) + 1620) * (n + 2) ^ (k + 2) := by
        rw [ht0_ev, one_mul]; nlinarith only [ht0_st, hpow_k, hn_le]
      exact le_trans ht_st
        (le_trans (Nat.mul_le_mul_left (50 * (cT + dT + 10)) htot) (le_of_eq (by dsimp [C_T2]; ring)))
  have hCB_pos : 1 ≤ C_B := by
    have h2000 : 1 ≤ 2000 * (m + 20) := by omega
    have h50 : 1 ≤ (2 * ruzzoSizeCoeff M + 50) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact le_trans (Nat.mul_pos (Nat.mul_pos h2000 h50) h1Cp2) (by dsimp [C_B]; exact Nat.le_add_left _ _)
  exact ⟨hCB_pos, by dsimp [C_T]; omega,
    fun n => (hBndT n).1, fun n => (hBndSz n).1, fun n => (hBndSz n).2.1,
    fun n => (hBndSz n).2.2.1, fun n => (hBndT n).2.1, fun n => (hBndT n).2.2,
    fun n => (hBndSz n).2.2.2.2, fun n => (hBndSz n).2.2.2.1⟩

/-- **Clocked Fortnow–Lund (`1993`) `U_E^*-NC^k ⊆ IP` (`clocked_fl93_ruzzo_nc_in_ip_poly_logspace`):**
For every `k ≥ 1`, any language in uniform Ruzzo circuit class `InClockedRuzzoNCk k L` lies in
perfect-completeness `InClockedPublicCoinIP_Perfect` running in polynomial time `O((n + 2)^d)`,
`O(log n)` space, `O((log n)^k)` rounds, polynomial message bits, and `O(log n)` coin bits. -/
theorem clocked_fl93_ruzzo_nc_in_ip_poly_logspace (k : ℕ) (hk : 1 ≤ k) {L : Word → Bool}
    (h : InClockedRuzzoNCk k L) :
    ∃ cT dT cS cR cM dM cC : ℕ,
      InClockedPublicCoinIP_Perfect
        (fun n => cT * (n + 2) ^ dT) (fun n => cS * logLen n)
        (fun n => cR * (logLen n) ^ k) (fun n => cM * (n + 2) ^ dM)
        (fun n => cC * logLen n) L := by
  have hAt : InATISP (fun n => (logLen n) ^ k) logLen L :=
    PNP.Ruzzo81UniformCircuitCore.inATISP_mono
      ⟨1, 0, fun n => by simpa using Nat.pow_le_pow_left (bitWidth_le_logLen n) k⟩
      ⟨1, 0, fun n => by simpa using bitWidth_le_logLen n⟩
      (uniform_nck_uEStar_subset_atisp hk h)
  obtain ⟨M, cT, dT, cS, dS, hM⟩ := hAt
  let t0 := ParamExpr.mul (.const 1) (.powE logLenExpr (.const k))
  let s0 := ParamExpr.mul (.const 1) logLenExpr
  let t' := ParamExpr.add (.mul (.const cT) t0) (.const dT)
  let s' := ParamExpr.add (.mul (.const cS) s0) (.const dS)
  have hM' : M.DecidesIn t'.eval s'.eval L := by
    simpa [t', s', t0, s0, ParamExpr.eval, logLenExpr_eval] using hM
  have hb := ruzzoATMGrid_nc_bounds M k cT dT cS dS
  exact uniformGridSpec_poly_logspace_ip (ruzzoATMGridSpec M t' s')
    (ruzzoATMGridSpec_valid M t' s' hM')
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
    hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2

end RuzzoATMToGrid

end PNP.ClockedFL93RuzzoATISPToIPCore
