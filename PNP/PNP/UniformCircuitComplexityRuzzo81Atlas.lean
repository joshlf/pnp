/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ruzzo81UniformCircuitCore
import PNP.Ruzzo81CircuitATMSimulationCore
import PNP.Ruzzo81UniformNCCharacterizationTheorem
import PNP.Ruzzo81AtlasHelpers
import PNP.Ruzzo81AtlasSimHelpers
import PNP.Ruzzo81AtlasSavitchHelpers
import PNP.Ruzzo81AtlasSavitchHelpersB
import PNP.Ruzzo81AtlasComplexityHelpersB
import PNP.BasisFormulaBalancing
import PNP.AC0ParityLowerBound
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.CKSAPTimeEqPSPACETheorem

/-!
# Ruzzo (1981) Uniform Circuit Complexity Atlas: Theorem 1b, Resource Inclusions,
`NC^k` Characterizations, Separations, and Bridges

This module completes the formalization of Walter L. Ruzzo, *On uniform circuit complexity*,
*Journal of Computer and System Sciences* 22(3):365–383, 1981
(`doi:10.1016/0022-0000(81)90038-6`), building on `PNP.Ruzzo81UniformCircuitCore`,
`PNP.Ruzzo81CircuitATMSimulationCore`, `PNP.Ruzzo81UniformNCCharacterizationTheorem`,
and the supporting simulation/complexity helper modules.

## Main Results

1. **Theorem 1b (`atmCircuit_isUEUniform`, `ruzzo81_atm_to_uniform_circuit`):** For any `RuzzoATM`
   deciding `L` in time `T(n)` and space `S(n)` (with constructible bounds `kT(n)` and `S(n)`),
   `atmCircuitFamily (padPosRegs M) kT S` is `U_E`-uniform (`IsUEUniform`), hence simultaneously
   `U_D`-, `U_BC`-, and `U_E^*`-uniform, with depth `≤ 2 ^ kT n - 1` and canonical size
   `atmCircuitSize (padPosRegs M) kT S`.
2. **Simultaneous-Resource Inclusions (`Section 2`):**
   - `inDSPACE_subset_inDetDSPACE` and `inL_subset_inDetL` (`L ⊆ DetL`),
   - `atisp_subset_dspace`: `ATISP(T, S) ⊆ DetDSPACE(O(T + S + log n))` (`ALOGTIME ⊆ DetL`),
   - `atisp_subset_dtime_exp_space`: `ATISP(T, S) ⊆ DetDTIME(O((T + 1) · 2^{O(S)}))`
     and `atisp_polylog_log_subset_detP` (`ATISP(log^k n, log n) ⊆ DetP`),
   - `nspace_subset_atisp_sq_thm` and `nl_subset_atisp_log_sq_thm`:
     Savitch's theorem `NSPACE(S) ⊆ ATISP(O((S + log n)²), O(S + log n))`
     (`NL ⊆ ATISP(log² n, log n)`).
3. **Flagship Ruzzo (1981) Characterizations & Hierarchy (`Section 3`):**
   - `ruzzo81_size_depth_eq_atisp`, `ruzzo81_uniform_nc1_eq_alogtime`
     (`U_E-NC¹ = U_E^*-NC¹ = ALOGTIME` and `U_E-NC¹ ⊆ U_D-NC¹`),
   - `ruzzo81_uniform_nc_k_eq_atisp` and `ruzzo81_uniform_nck_collapse`
     (`U_E-NC^k ⊆ U_D-NC^k = U_E^*-NC^k = ATISP(log^k n, log n)` for all `k ≥ 2`, plus
     `U_E`-uniformity at canonical polynomial size `atmCircuitSize ≤ 2^{O(log n)}`),
   - `ruzzo81_nc_hierarchy_and_logspace_inclusions`
     (`U_E-NC¹ = U_E^*-NC¹ = ALOGTIME ⊆ DetL`, `L ⊆ NL ⊆ U_D-NC² = U_E^*-NC² ⊆ ... ⊆ U_D-NC ⊆ DetP`).
4. **Concrete Uniform `NC¹` Witnesses & Non-Uniform Separation (`Section 4`):**
   - Explicit `ALOGTIME` / `U_E`-uniform (hence `U_D`-uniform) `NC¹` witnesses for `OR_n`,
     `AND_n`, and `PARITY_n` (`orWord_inUniformNC1`, `andWord_inUniformNC1`,
     `parityWord_inUniformNC1`),
   - Diagonal unary language separation `U_E^*-NC ⊊ NonUniformNC`
     (`ruzzo81_uniform_nc_strict_subset_nonUniform_nc`).
5. **Cross-Module Bridges (`Section 5`) & Master Summary (`ruzzo81_atlas`):**
   Live bridges to `PNP.BasisFormulaBalancing`, `PNP.AC0ParityLowerBound` (`AC⁰ ⊊ U_E-NC¹ ⊆ U_D-NC¹`),
   `PNP.SelfReduciblePSPACE`, `PNP.SATTimeSpaceTradeoff`, and `PNP.CKSAPTimeEqPSPACETheorem`,
   summarized in `ruzzo81_atlas`.

## Honest Scope Caveats

1. **Machine Models (`RuzzoATM` & `DetWordMachine`):** `RuzzoATM` is a structured alternating
   register machine with halting random-access input bit queries (`checkInputBit`); deterministic
   multi-bit input-reading simulations (`ATISP ⊆ DetDSPACE`, `ATISP ⊆ DetDTIME`) target
   `DetWordMachine` (`InDetL`, `InDetP`, which extend `InL` and `InP` via
   `inL_subset_inDetL` and `inP_subset_inDetP`). Constructibility hypotheses on arbitrary resource
   functions `T`, `S` are explicit via `BoundSubroutine` and discharged automatically for
   `O(log^k n)` and `O(log n)` by `linLogSubroutine`, `linLogLogSubroutine`, and
   `polyLogSubroutine`.
2. **`U_D` vs `U_E` at `k = 1` and Fixed-Exponent `Z` at `k ≥ 2`:** Consistent with Ruzzo (1981),
   `U_E-NC¹ = U_E^*-NC¹ = ALOGTIME`, `U_E-NC¹ ⊆ U_D-NC¹`, and `U_D-NC^k = U_E^*-NC^k =
   ATISP(log^k n, log n)` for `k ≥ 2` are proved, together with `U_E`-uniformity at exact canonical
   circuit size `Z(n) = (F n).size ≤ 2^{O(log n)}` for every `k ≥ 1`. The refinement
   `U_D-NC¹ = ALOGTIME` requires Barrington–Immerman–Straubing (1990) and is outside the 1981 scope.
-/

set_option autoImplicit false

namespace PNP.UniformCircuitComplexityRuzzo81Atlas

open PNP.Ruzzo81UniformCircuitCore
open PNP.Ruzzo81CircuitATMSimulationCore
open PNP.Ruzzo81UniformNCCharacterizationTheorem
open PNP.Ruzzo81AtlasHelpers
open PNP.Ruzzo81AtlasSimHelpers
open PNP.Ruzzo81AtlasSavitchHelpers
open PNP.Ruzzo81AtlasSavitchHelpersB
open PNP.Ruzzo81AtlasComplexityHelpersB

/-! ## Section 1: Theorem 1b (`atmCircuit_isUEUniform` and `ruzzo81_atm_to_uniform_circuit`) -/

/-- **Theorem 1b (`U_E`-uniformity core of `atmCircuit`):** Whenever `kT` and `S` have `O(log Z)`
deterministic bound subroutines and `0 < M.numRegs`, `atmCircuitFamily M kT S` is `U_E`-uniform at
canonical size `atmCircuitSize M kT S`. -/
theorem atmCircuit_isUEUniform (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (kT S : Nat → Nat)
    (subT : BoundSubroutine (logBound (atmCircuitSize M kT S)) (logBound (atmCircuitSize M kT S)) kT)
    (subS : BoundSubroutine (logBound (atmCircuitSize M kT S)) (logBound (atmCircuitSize M kT S)) S) :
    IsUEUniform (atmCircuitFamily M kT S) (atmCircuitSize M kT S) := by
  let Z := atmCircuitSize M kT S
  let H := atmECMachine M hR_pos kT S Z subT subS
  let cL := subT.cT + subS.cT + 9 * M.numRegs ^ 2 + 27 * M.numRegs + 2 * M.prog.length + 152
  let cT := max cL 22
  let dT := subT.dT + subS.dT + 3 * (M.constBound + 2) + 3 * (atmQBits M + 2) + 17 * M.numRegs + 180
  refine ⟨H, cT, dT, atmECMachine_isDet M hR_pos kT S Z subT subS,
    by dsimp [H, atmECMachine, ecHostRegs, queryArity]; omega,
    atmECMachine_noInputReads M hR_pos kT S Z subT subS, ?_⟩
  intro q
  let E : AtmECEnv := ⟨M, hR_pos, kT, S, subT, subS, q⟩
  obtain ⟨tP, rR, htP, hR_regs, hR_KT, hR_S, hR_S0, hR_QB, hR_KB, hR_B, hR_W, hR_RW, hR_TB, hR_Wk,
    hspR, sR⟩ := E.runParam
  have hpR : E.HasParams rR :=
    ⟨by have h0 := hR_regs 0
        have h0eq : (⟨(0 : Fin queryArity).1, by
            have := (0 : Fin queryArity).2; dsimp [queryArity] at *; have := E.hR_H; omega⟩ : Fin E.H.numRegs) = E.rN :=
          Fin.ext rfl
        rw [h0eq] at h0; rw [h0]; dsimp [E, AtmECEnv.n]; cases q <;> rfl,
     hR_regs 1, hR_regs 2, hR_regs 3, hR_regs 4, hR_regs 5, hR_regs 6,
     hR_KT, hR_S0, hR_QB, hR_KB, hR_B, hR_W⟩
  obtain ⟨tRt, rRt, htRt, hRtRes⟩ := E.runRoute rR hpR hR_TB hR_Wk hspR
  have hEC : extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q =
      extendedConnLang (atmCircuitFamily M kT S) Z q := rfl
  rw [hEC] at hRtRes
  dsimp only [AtmECEnv.qBv] at htP htRt
  change tP ≤ subT.cT * E.L + subS.cT * E.L + (3 * M.numRegs + 26) * E.L + subT.dT + subS.dT +
    3 * (M.constBound + 2) + 3 * (atmQBits M + 2) + 2 * M.numRegs + 66 at htP
  change tRt ≤ 11 * E.L + 15 * E.b + 30 at htRt
  have hfin : ∀ (tRes : Nat) (rRes : Fin E.H.numRegs → Nat),
      tRes ≤ cL * E.L + 22 * E.b + dT - 1 →
      Cfg.InSpace E.S' (if extendedConnLang (atmCircuitFamily M kT S) Z q then 2 else 1, rRes) →
      E.H.DetRunsTo E.x.length E.S' tRes (initQueryCfg E.H.numRegs q)
        (if extendedConnLang (atmCircuitFamily M kT S) Z q then 2 else 1, rRes) →
      E.H.HaltsIn (List.replicate q.inputLen false) (cT * (logBound Z q.inputLen + q.bitSize) + dT)
        (initQueryCfg E.H.numRegs q) ∧
      E.H.eval (List.replicate q.inputLen false) (cT * (logBound Z q.inputLen + q.bitSize) + dT)
        (initQueryCfg E.H.numRegs q) = extendedConnLang (atmCircuitFamily M kT S) Z q := by
    intro tRes rRes htRes _ sRes
    have hft : tRes + 1 ≤ cT * (logBound Z q.inputLen + q.bitSize) + dT := by
      have h1 : cL * E.L ≤ cT * E.L := Nat.mul_le_mul_right _ (le_max_left _ _)
      have h2 : 22 * E.b ≤ cT * E.b := Nat.mul_le_mul_right _ (le_max_right _ _)
      have h3 : cT * (E.L + E.b) = cT * E.L + cT * E.b := by ring
      change tRes + 1 ≤ cT * (E.L + E.b) + dT; omega
    by_cases hval : extendedConnLang (atmCircuitFamily M kT S) Z q = true
    · simp only [hval, ↓reduceIte] at sRes
      simpa [E, AtmECEnv.x, AtmECEnv.n, hval] using E.lift_acc sRes hft
    · have hf : extendedConnLang (atmCircuitFamily M kT S) Z q = false := by
        cases hc : extendedConnLang (atmCircuitFamily M kT S) Z q <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at sRes
      simpa [E, AtmECEnv.x, AtmECEnv.n, hf] using E.lift_rej sRes hft
  let ME := M.numRegs * E.L
  have hME_pos : 0 ≤ ME := Nat.zero_le _
  have hcL_mul : cL * E.L = subT.cT * E.L + subS.cT * E.L + 9 * (M.numRegs ^ 2 * E.L) +
      27 * ME + 2 * (M.prog.length * E.L) + 152 * E.L := by dsimp [cL, ME]; ring
  have hdist1 : (3 * M.numRegs + 26) * E.L = 3 * ME + 26 * E.L := by dsimp [ME]; ring
  have hdist2 : (3 * M.numRegs + 16) * E.L = 3 * ME + 16 * E.L := by dsimp [ME]; ring
  have hdist3 : (10 * M.numRegs + 53) * E.L = 10 * ME + 53 * E.L := by dsimp [ME]; ring
  have hdist4 : (9 * M.numRegs ^ 2 + 14 * M.numRegs + 2 * M.prog.length + 62) * E.L =
      9 * (M.numRegs ^ 2 * E.L) + 14 * ME + 2 * (M.prog.length * E.L) + 62 * E.L := by dsimp [ME]; ring
  have h0_9R : 0 ≤ M.numRegs ^ 2 * E.L := Nat.zero_le _
  have h0_2P : 0 ≤ M.prog.length * E.L := Nat.zero_le _
  have hL_ge3 : 3 ≤ E.L := three_le_logBound Z E.n
  have h1_L : 1 ≤ E.L := by omega
  rcases hRtRes with ⟨hF, hspRt, sRt⟩ | ⟨hT, hspRt, sRt⟩ | ⟨hg, hp_bw, hpU0, hspU0, sU0⟩
  · refine hfin (tP + tRt) rRt ?_ (by simp [hF, hspRt]) (by simpa [hF] using sR.trans sRt)
    dsimp [dT] at *; omega
  · refine hfin (tP + tRt) rRt ?_ (by simp [hT, hspRt]) (by simpa [hT] using sR.trans sRt)
    dsimp [dT] at *; omega
  · obtain ⟨tU, rU, htU, hpU, hrU_sl, hrU_T, hrU_Neg, hrU_PC, ht_lt, hrU_RT, hrU_TM, hrU_MR,
      hrU_Bnd, hspU, sU⟩ := E.runUnpack rRt hpU0 hg hspU0
    change tU ≤ (10 * M.numRegs + 53) * E.L + 6 * M.numRegs + 36 at htU
    match hq : q with
    | .gateKind n' g k =>
      have htag0 : encodeECQueryRegs E.q 1 = 0 := by dsimp [E]; simp [hq, encodeECQueryRegs]
      simp only [htag0, ↓reduceIte] at hspU sU
      have hg2 : g = encodeECQueryRegs E.q 2 := by dsimp [E]; simp [hq, encodeECQueryRegs, queryArity]
      obtain ⟨tG, rG, htG, hspG, sG⟩ := E.runGK n' g k hq rU hpU hg
        (fun j hj => by rw [hg2]; exact hrU_sl j hj)
        (by rw [hg2]; exact hrU_T) (by rw [hg2]; exact hrU_Neg) (by rw [hg2]; exact hrU_PC)
        (by rw [hg2]; exact ht_lt) (by rw [hg2]; exact hrU_RT) (by rw [hg2]; exact hrU_Bnd) hspU
      change tG ≤ (3 * M.numRegs + 16) * E.L + 7 * E.b + 5 * M.numRegs + 2 * M.prog.length + 45 at htG
      rw [hEC] at hspG sG
      have hspG' : Cfg.InSpace E.S' (if extendedConnLang (atmCircuitFamily M kT S) Z (ECQuery.gateKind n' g k) then 2
        else 1, rG) := by
        simpa [hq] using hspG
      have h2P : M.prog.length ≤ M.prog.length * E.L := Nat.le_mul_of_pos_right _ h1_L
      have hdet : E.H.DetRunsTo E.x.length E.S' (tP + tRt + tU + tG) (initQueryCfg E.H.numRegs (ECQuery.gateKind n' g
        k))
          (if extendedConnLang (atmCircuitFamily M kT S) Z (ECQuery.gateKind n' g k) then 2 else 1, rG) := by
        have hs := (sR.trans sU0).trans (sU.trans sG)
        rw [show tP + tRt + (tU + tG) = tP + tRt + tU + tG by omega] at hs
        simpa [E, hq] using hs
      have hgoal := hfin (tP + tRt + tU + tG) rG (by dsimp [dT] at *; omega) hspG' hdet
      simpa [E, AtmECEnv.H, AtmECEnv.Z, hq] using hgoal
    | .path n' g p h =>
      have htag1 : encodeECQueryRegs E.q 1 ≠ 0 := by dsimp [E]; simp [hq, encodeECQueryRegs]
      simp only [htag1, ↓reduceIte] at hspU sU
      have hpb : 1 ≤ p.length ∧ p.length ≤ bitWidth (E.Z n') := by dsimp [E] at hp_bw; rw [hq] at hp_bw; exact hp_bw
      have hg2 : g = encodeECQueryRegs E.q 2 := by dsimp [E]; simp [hq, encodeECQueryRegs, queryArity]
      obtain ⟨tPt, rPt, htPt, hspPt, sPt⟩ := E.runPath n' g p h hq hpb.1 hpb.2 rU hpU hg
        (fun j hj => by rw [hg2]; exact hrU_sl j hj)
        (by rw [hg2]; exact hrU_T) (by rw [hg2]; exact hrU_Neg) (by rw [hg2]; exact hrU_PC)
        (by rw [hg2]; exact ht_lt) (by rw [hg2]; exact hrU_RT) (by rw [hg2]; exact hrU_TM)
        (by rw [hg2]; exact hrU_MR) (by rw [hg2]; exact hrU_Bnd) hspU
      change tPt ≤ (9 * M.numRegs ^ 2 + 14 * M.numRegs + 2 * M.prog.length + 62) * E.L +
        7 * E.b + 9 * M.numRegs + 35 at htPt
      rw [hEC] at hspPt sPt
      have hspPt' : Cfg.InSpace E.S' (if extendedConnLang (atmCircuitFamily M kT S) Z (ECQuery.path n' g p h) then 2
        else 1, rPt) := by
        simpa [hq] using hspPt
      have hdet : E.H.DetRunsTo E.x.length E.S' (tP + tRt + tU + tPt) (initQueryCfg E.H.numRegs (ECQuery.path n' g p h))
          (if extendedConnLang (atmCircuitFamily M kT S) Z (ECQuery.path n' g p h) then 2 else 1, rPt) := by
        have hs := (sR.trans sU0).trans (sU.trans sPt)
        rw [show tP + tRt + (tU + tPt) = tP + tRt + tU + tPt by omega] at hs
        simpa [E, hq] using hs
      have hgoal := hfin (tP + tRt + tU + tPt) rPt (by dsimp [dT] at *; omega) hspPt' hdet
      simpa [E, AtmECEnv.H, AtmECEnv.Z, hq] using hgoal

/-- **Theorem 1b (Ruzzo 1981 ATM-to-Uniform-Circuit Simulation):** Any language decided by an
alternating machine `M` in time `T` and space `S` is decided by `atmCircuitFamily (padPosRegs M) kT S`
with size `atmCircuitSize (padPosRegs M) kT S`, depth `2 ^ kT n - 1`, and simultaneous
`U_E`, `U_D`, `U_BC`, and (for `log Z ≤ O(T')`) `U_E^*` uniformity. -/
theorem ruzzo81_atm_to_uniform_circuit {M : RuzzoATM} {T S kT T' : Nat → Nat} {L : Word → Bool}
    (hM : M.DecidesIn T S L)
    (hkT : ∀ n, T n + 1 < 2 ^ kT n)
    (subT : BoundSubroutine (logBound (atmCircuitSize (padPosRegs M) kT S))
      (logBound (atmCircuitSize (padPosRegs M) kT S)) kT)
    (subS : BoundSubroutine (logBound (atmCircuitSize (padPosRegs M) kT S))
      (logBound (atmCircuitSize (padPosRegs M) kT S)) S)
    (hLog : ∃ a b, ∀ n, logBound (atmCircuitSize (padPosRegs M) kT S) n ≤ a * T' n + b) :
    let M' := padPosRegs M
    let F := atmCircuitFamily M' kT S
    let Z := atmCircuitSize M' kT S
    (∀ x : Word, (F x.length).eval (wordToVec x) = L x) ∧
    (∀ n, (F n).size = Z n) ∧
    (∀ n, (F n).depth ≤ 2 ^ kT n - 1) ∧
    IsUEUniform F Z ∧ IsUDUniform F Z ∧ IsUBCUniform F Z ∧ IsUEStarUniform F Z T' := by
  let M' := padPosRegs M
  let F := atmCircuitFamily M' kT S
  let Z := atmCircuitSize M' kT S
  have hdec := padPosRegs_decidesIn hM
  have hUE : IsUEUniform F Z := atmCircuit_isUEUniform M' (padPosRegs_pos M) kT S subT subS
  refine ⟨fun x => ?_, fun n => atmCircuit_size M' kT S n, fun n => atmCircuit_depth_le M' kT S n,
    hUE, isUDUniform_of_isUEUniform hUE, isUBCUniform_of_isUEUniform hUE,
    isUEStarUniform_of_isUEUniform hLog hUE⟩
  obtain ⟨hh, hsb, hev⟩ := hdec x
  exact (eval_atmCircuit_iff_accepts M' T S kT x hh hsb (hkT x.length)).trans hev

/-! ## Section 2: Simultaneous-Resource Inclusions (`ATISP`, `DetDSPACE`, `DetDTIME`, `NSPACE`) -/

private def clampDetTargetLocal {R : Nat} (P : Nat) : DetWordInstr R → DetWordInstr R
  | .accept => .accept
  | .reject => .reject
  | .branchInputBit i q0 q1 qO => .branchInputBit i q0 q1 qO
  | .goto q => .goto (min q P)
  | .branchZero r qZ qP => .branchZero r (min qZ P) (min qP P)
  | .branchOdd r qE qO => .branchOdd r (min qE P) (min qO P)
  | .setConst d v q => .setConst d v (min q P)
  | .copy d s q => .copy d s (min q P)
  | .loadLen d q => .loadLen d (min q P)
  | .shlBit d b q => .shlBit d b (min q P)
  | .shr d q => .shr d (min q P)
  | .inc d q => .inc d (min q P)
  | .dec d q => .dec d (min q P)

/-- Every deterministic `RuzzoATM` space-bounded language (`InDSPACE S`) lies in `InDetDSPACE S`. -/
theorem inDSPACE_subset_inDetDSPACE {S : Nat → Nat} {L : Word → Bool} (h : InDSPACE S L) :
    InDetDSPACE S L := by
  obtain ⟨M, cT, dT, cS, dS, hdet, hdec⟩ := h
  let P := M.prog.length
  let f : Instr M.numRegs → DetWordInstr M.numRegs :=
    fun ins => clampDetTargetLocal P (Instr.toDetWord (P + 1) P ins)
  let M' : DetWordMachine := ⟨M.numRegs, (M.prog.map f) ++ [.reject, .accept]⟩
  refine ⟨M', cT, dT + 2, cS, dS, fun x => ?_⟩
  obtain ⟨hh, hsb, hev⟩ := hdec x
  have hm_len : (M.prog.map f).length = P := by simp [P]
  have hrej : M'.prog[P]? = some .reject := by
    dsimp [M']; rw [List.getElem?_append_right (by omega), hm_len, Nat.sub_self]; rfl
  have hacc : M'.prog[P + 1]? = some .accept := by
    dsimp [M']; rw [List.getElem?_append_right (by omega), hm_len]; simp
  have hlift : ∀ (t : Nat) (c : Cfg M.numRegs),
      M.HaltsIn x t c → M.SpaceBoundedRun x (cS * S x.length + dS) t c →
      M'.HaltsIn x (t + 2) (min c.1 P, c.2) ∧
      M'.SpaceBoundedRun x (cS * S x.length + dS) (t + 2) (min c.1 P, c.2) ∧
      M'.eval x (t + 2) (min c.1 P, c.2) = M.eval x t c := by
    intro t
    induction t with
    | zero => intro _ hc _; exact False.elim hc
    | succ t ih =>
      intro c hc hsp
      have hsp_c : Cfg.InSpace (cS * S x.length + dS) (min c.1 P, c.2) := hsp.1
      have hsp_P : Cfg.InSpace (cS * S x.length + dS) (P, c.2) := hsp.1
      have hsp_P1 : Cfg.InSpace (cS * S x.length + dS) (P + 1, c.2) := hsp.1
      have hr2 : M'.HaltsIn x (t + 2) (P, c.2) ∧
          M'.SpaceBoundedRun x (cS * S x.length + dS) (t + 2) (P, c.2) ∧
          M'.eval x (t + 2) (P, c.2) = false := by
        have hs : M'.step x (P, c.2) = .rej := by simp [DetWordMachine.step, hrej]
        exact ⟨by unfold DetWordMachine.HaltsIn; rw [hs]; trivial,
               by unfold DetWordMachine.SpaceBoundedRun; rw [hs]; exact ⟨hsp_P, trivial⟩,
               by unfold DetWordMachine.eval; rw [hs]⟩
      have ha2 : M'.HaltsIn x (t + 2) (P + 1, c.2) ∧
          M'.SpaceBoundedRun x (cS * S x.length + dS) (t + 2) (P + 1, c.2) ∧
          M'.eval x (t + 2) (P + 1, c.2) = true := by
        have hs : M'.step x (P + 1, c.2) = .acc := by simp [DetWordMachine.step, hacc]
        exact ⟨by unfold DetWordMachine.HaltsIn; rw [hs]; trivial,
               by unfold DetWordMachine.SpaceBoundedRun; rw [hs]; exact ⟨hsp_P1, trivial⟩,
               by unfold DetWordMachine.eval; rw [hs]⟩
      unfold RuzzoATM.HaltsIn at hc
      unfold RuzzoATM.SpaceBoundedRun at hsp
      unfold RuzzoATM.eval
      cases hg : M.prog[c.1]? with
      | none =>
        have hc1 : P ≤ c.1 := List.getElem?_eq_none_iff.mp hg
        have hmin : min c.1 P = P := Nat.min_eq_right hc1
        simp only [RuzzoATM.stepNext, hg]
        rw [hmin]
        have hs : M'.step x (P, c.2) = .rej := by simp [DetWordMachine.step, hrej]
        exact ⟨by unfold DetWordMachine.HaltsIn; rw [hs]; trivial,
               by unfold DetWordMachine.SpaceBoundedRun; rw [hs]; exact ⟨hsp_P, trivial⟩,
               by unfold DetWordMachine.eval; rw [hs]⟩
      | some ins =>
        have hlt : c.1 < P := (List.getElem?_eq_some_iff.mp hg).1
        have hmin : min c.1 P = c.1 := Nat.min_eq_left (Nat.le_of_lt hlt)
        have hget' : M'.prog[c.1]? = some (f ins) := by
          dsimp [M']; rw [List.getElem?_append_left (by omega), List.getElem?_map, hg]; rfl
        have hd_ins := hdet ins (List.mem_of_getElem? hg)
        rw [hmin]
        cases ins with
        | branchExist q₀ q₁ => exact False.elim (hd_ins.1 q₀ q₁ rfl)
        | branchUniv q₀ q₁ => exact False.elim (hd_ins.2 q₀ q₁ rfl)
        | accept =>
          have hs : M'.step x (c.1, c.2) = .acc := by
            simp [DetWordMachine.step, hget', f, Instr.toDetWord, clampDetTargetLocal]
          simp only [RuzzoATM.stepNext, hg]
          exact ⟨by unfold DetWordMachine.HaltsIn; rw [hs]; trivial,
                 by unfold DetWordMachine.SpaceBoundedRun; rw [hs]; exact ⟨hsp.1, trivial⟩,
                 by unfold DetWordMachine.eval; rw [hs]⟩
        | reject =>
          have hs : M'.step x (c.1, c.2) = .rej := by
            simp [DetWordMachine.step, hget', f, Instr.toDetWord, clampDetTargetLocal]
          simp only [RuzzoATM.stepNext, hg]
          exact ⟨by unfold DetWordMachine.HaltsIn; rw [hs]; trivial,
                 by unfold DetWordMachine.SpaceBoundedRun; rw [hs]; exact ⟨hsp.1, trivial⟩,
                 by unfold DetWordMachine.eval; rw [hs]⟩
        | checkInputBit idx bExp oob =>
          simp only [RuzzoATM.stepNext, hg]
          by_cases hi : c.2 idx < x.length
          · cases hx : x[c.2 idx]
            · cases bExp
              · have hs : M'.step x (c.1, c.2) = .next (P + 1, c.2) := by
                  unfold DetWordMachine.step; rw [hget']
                  simp [f, Instr.toDetWord, clampDetTargetLocal, hi, hx]
                unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
                rw [hs]; exact ⟨ha2.1, ⟨hsp.1, ha2.2.1⟩, by simp [hi, hx, ha2.2.2]⟩
              · have hs : M'.step x (c.1, c.2) = .next (P, c.2) := by
                  unfold DetWordMachine.step; rw [hget']
                  simp [f, Instr.toDetWord, clampDetTargetLocal, hi, hx]
                unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
                rw [hs]; exact ⟨hr2.1, ⟨hsp.1, hr2.2.1⟩, by simp [hi, hx, hr2.2.2]⟩
            · cases bExp
              · have hs : M'.step x (c.1, c.2) = .next (P, c.2) := by
                  unfold DetWordMachine.step; rw [hget']
                  simp [f, Instr.toDetWord, clampDetTargetLocal, hi, hx]
                unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
                rw [hs]; exact ⟨hr2.1, ⟨hsp.1, hr2.2.1⟩, by simp [hi, hx, hr2.2.2]⟩
              · have hs : M'.step x (c.1, c.2) = .next (P + 1, c.2) := by
                  unfold DetWordMachine.step; rw [hget']
                  simp [f, Instr.toDetWord, clampDetTargetLocal, hi, hx]
                unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
                rw [hs]; exact ⟨ha2.1, ⟨hsp.1, ha2.2.1⟩, by simp [hi, hx, ha2.2.2]⟩
          · cases oob
            · have hs : M'.step x (c.1, c.2) = .next (P, c.2) := by
                unfold DetWordMachine.step; rw [hget']
                simp [f, Instr.toDetWord, clampDetTargetLocal, hi]
              unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
              rw [hs]; exact ⟨hr2.1, ⟨hsp.1, hr2.2.1⟩, by simp [hi, hr2.2.2]⟩
            · have hs : M'.step x (c.1, c.2) = .next (P + 1, c.2) := by
                unfold DetWordMachine.step; rw [hget']
                simp [f, Instr.toDetWord, clampDetTargetLocal, hi]
              unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
              rw [hs]; exact ⟨ha2.1, ⟨hsp.1, ha2.2.1⟩, by simp [hi, ha2.2.2]⟩
        | goto q =>
          simp only [RuzzoATM.stepNext, hg] at hc hsp ⊢
          have hs : M'.step x (c.1, c.2) = .next (min q P, c.2) := by
            simp [DetWordMachine.step, hget', f, Instr.toDetWord, clampDetTargetLocal]
          have hih := ih (q, c.2) hc hsp.2
          unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
          rw [hs]; exact ⟨hih.1, ⟨hsp.1, hih.2.1⟩, hih.2.2⟩
        | branchZero r qZ qP =>
          simp only [RuzzoATM.stepNext, hg] at hc hsp ⊢
          by_cases hcond : c.2 r == 0
          · simp only [hcond, ↓reduceIte] at hc hsp ⊢
            have hs : M'.step x (c.1, c.2) = .next (min qZ P, c.2) := by
              unfold DetWordMachine.step; rw [hget']
              simp [f, Instr.toDetWord, clampDetTargetLocal, hcond]
            have hih := ih (qZ, c.2) hc hsp.2
            unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
            rw [hs]; exact ⟨hih.1, ⟨hsp.1, hih.2.1⟩, hih.2.2⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hc hsp ⊢
            have hs : M'.step x (c.1, c.2) = .next (min qP P, c.2) := by
              unfold DetWordMachine.step; rw [hget']
              simp [f, Instr.toDetWord, clampDetTargetLocal, hcond]
            have hih := ih (qP, c.2) hc hsp.2
            unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
            rw [hs]; exact ⟨hih.1, ⟨hsp.1, hih.2.1⟩, hih.2.2⟩
        | branchOdd r qE qO =>
          simp only [RuzzoATM.stepNext, hg] at hc hsp ⊢
          by_cases hcond : c.2 r % 2 == 1
          · simp only [hcond, ↓reduceIte] at hc hsp ⊢
            have hs : M'.step x (c.1, c.2) = .next (min qO P, c.2) := by
              unfold DetWordMachine.step; rw [hget']
              simp [f, Instr.toDetWord, clampDetTargetLocal, hcond]
            have hih := ih (qO, c.2) hc hsp.2
            unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
            rw [hs]; exact ⟨hih.1, ⟨hsp.1, hih.2.1⟩, hih.2.2⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hc hsp ⊢
            have hs : M'.step x (c.1, c.2) = .next (min qE P, c.2) := by
              unfold DetWordMachine.step; rw [hget']
              simp [f, Instr.toDetWord, clampDetTargetLocal, hcond]
            have hih := ih (qE, c.2) hc hsp.2
            unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
            rw [hs]; exact ⟨hih.1, ⟨hsp.1, hih.2.1⟩, hih.2.2⟩
        | setConst d v q =>
          simp only [RuzzoATM.stepNext, hg] at hc hsp ⊢
          have hs : M'.step x (c.1, c.2) = .next (min q P, updateReg c.2 d v) := by
            simp [DetWordMachine.step, hget', f, Instr.toDetWord, clampDetTargetLocal]
          have hih := ih (q, updateReg c.2 d v) hc hsp.2
          unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
          rw [hs]; exact ⟨hih.1, ⟨hsp.1, hih.2.1⟩, hih.2.2⟩
        | copy d s q =>
          simp only [RuzzoATM.stepNext, hg] at hc hsp ⊢
          have hs : M'.step x (c.1, c.2) = .next (min q P, updateReg c.2 d (c.2 s)) := by
            simp [DetWordMachine.step, hget', f, Instr.toDetWord, clampDetTargetLocal]
          have hih := ih (q, updateReg c.2 d (c.2 s)) hc hsp.2
          unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
          rw [hs]; exact ⟨hih.1, ⟨hsp.1, hih.2.1⟩, hih.2.2⟩
        | loadLen d q =>
          simp only [RuzzoATM.stepNext, hg] at hc hsp ⊢
          have hs : M'.step x (c.1, c.2) = .next (min q P, updateReg c.2 d x.length) := by
            simp [DetWordMachine.step, hget', f, Instr.toDetWord, clampDetTargetLocal]
          have hih := ih (q, updateReg c.2 d x.length) hc hsp.2
          unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
          rw [hs]; exact ⟨hih.1, ⟨hsp.1, hih.2.1⟩, hih.2.2⟩
        | shlBit d b q =>
          simp only [RuzzoATM.stepNext, hg] at hc hsp ⊢
          have hs : M'.step x (c.1, c.2) = .next (min q P, updateReg c.2 d (2 * c.2 d + b.toNat)) := by
            simp [DetWordMachine.step, hget', f, Instr.toDetWord, clampDetTargetLocal]
          have hih := ih (q, updateReg c.2 d (2 * c.2 d + b.toNat)) hc hsp.2
          unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
          rw [hs]; exact ⟨hih.1, ⟨hsp.1, hih.2.1⟩, hih.2.2⟩
        | shr d q =>
          simp only [RuzzoATM.stepNext, hg] at hc hsp ⊢
          have hs : M'.step x (c.1, c.2) = .next (min q P, updateReg c.2 d (c.2 d / 2)) := by
            simp [DetWordMachine.step, hget', f, Instr.toDetWord, clampDetTargetLocal]
          have hih := ih (q, updateReg c.2 d (c.2 d / 2)) hc hsp.2
          unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
          rw [hs]; exact ⟨hih.1, ⟨hsp.1, hih.2.1⟩, hih.2.2⟩
        | inc d q =>
          simp only [RuzzoATM.stepNext, hg] at hc hsp ⊢
          have hs : M'.step x (c.1, c.2) = .next (min q P, updateReg c.2 d (c.2 d + 1)) := by
            simp [DetWordMachine.step, hget', f, Instr.toDetWord, clampDetTargetLocal]
          have hih := ih (q, updateReg c.2 d (c.2 d + 1)) hc hsp.2
          unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
          rw [hs]; exact ⟨hih.1, ⟨hsp.1, hih.2.1⟩, hih.2.2⟩
        | dec d q =>
          simp only [RuzzoATM.stepNext, hg] at hc hsp ⊢
          have hs : M'.step x (c.1, c.2) = .next (min q P, updateReg c.2 d (c.2 d - 1)) := by
            simp [DetWordMachine.step, hget', f, Instr.toDetWord, clampDetTargetLocal]
          have hih := ih (q, updateReg c.2 d (c.2 d - 1)) hc hsp.2
          unfold DetWordMachine.HaltsIn DetWordMachine.SpaceBoundedRun DetWordMachine.eval
          rw [hs]; exact ⟨hih.1, ⟨hsp.1, hih.2.1⟩, hih.2.2⟩
  have h1 := hlift (2 ^ (cT * S x.length + dT)) (initWordCfg M.numRegs) hh hsb
  have hmin0 : (min (initWordCfg M.numRegs).1 P, (initWordCfg M.numRegs).2) = initWordCfg M'.numRegs := by
    simp [initWordCfg, M']
  rw [hmin0] at h1
  have hle : 2 ^ (cT * S x.length + dT) + 2 ≤ 2 ^ (cT * S x.length + (dT + 2)) := by
    have hpow : 2 ^ (cT * S x.length + (dT + 2)) = 4 * 2 ^ (cT * S x.length + dT) := by
      rw [← Nat.add_assoc, Nat.pow_add]; ring
    have hpos : 1 ≤ 2 ^ (cT * S x.length + dT) := Nat.two_pow_pos _
    omega
  have hsb_mono : ∀ {t₁ t₂ : Nat} {c : Cfg M'.numRegs},
      M'.HaltsIn x t₁ c → M'.SpaceBoundedRun x (cS * S x.length + dS) t₁ c → t₁ ≤ t₂ →
      M'.SpaceBoundedRun x (cS * S x.length + dS) t₂ c := by
    intro t₁
    induction t₁ with
    | zero => intro _ _ hh1; exact False.elim hh1
    | succ t₁ ih =>
      intro t₂ c hh1 hsb1 hlt12
      cases t₂ with
      | zero => omega
      | succ t₂ =>
        unfold DetWordMachine.HaltsIn at hh1
        unfold DetWordMachine.SpaceBoundedRun at hsb1 ⊢
        refine ⟨hsb1.1, ?_⟩
        cases hst : M'.step x c <;> rw [hst] at hh1 hsb1
        · trivial
        · trivial
        · exact ih hh1 hsb1.2 (by omega)
  exact ⟨M'.haltsIn_mono h1.1 hle, hsb_mono h1.1 h1.2.1 hle,
    (M'.eval_eq_of_haltsIn h1.1 hle).trans (h1.2.2.trans hev)⟩

/-- Every `InL` language lies in `InDetL`. -/
theorem inL_subset_inDetL {L : Word → Bool} (h : InL L) : InDetL L :=
  inDSPACE_subset_inDetDSPACE h

/-- **Simultaneous Time-Space to Deterministic Space (`ATISP(T, S) ⊆ DetDSPACE(T + S + log n)`):**
re-export of `Ruzzo81AtlasSimHelpers.atisp_subset_detDSPACE`. -/
theorem atisp_subset_dspace {T S : Nat → Nat} {L : Word → Bool} (h : InATISP T S L) :
    InDetDSPACE (fun n => T n + S n + bitWidth n) L :=
  atisp_subset_detDSPACE h

/-- **`ALOGTIME ⊆ DetL`:** re-export of `Ruzzo81AtlasSimHelpers.alogtime_subset_detL`. -/
theorem alogtime_subset_det_logspace {L : Word → Bool} (h : InALOGTIME L) : InDetL L :=
  alogtime_subset_detL h

/-- **Simultaneous Time-Space to Deterministic Time (`ATISP(T, S) ⊆ DetDTIME((T+1) 2^{O(S)})`):**
re-export of `Ruzzo81AtlasComplexityHelpersB.atisp_subset_detDTIME`. -/
theorem atisp_subset_dtime_exp_space {T S : Nat → Nat} {L : Word → Bool} (h : InATISP T S L) :
    ∃ c : Nat, InDetDTIME (fun n => (T n + 1) * 2 ^ (c * S n)) L :=
  atisp_subset_detDTIME h

/-- Elementary bound `2 ^ bitWidth n ≤ 2 * (n + 1)`. -/
private theorem two_pow_bitWidth_le (n : Nat) : 2 ^ bitWidth n ≤ 2 * (n + 1) := by
  unfold bitWidth
  by_cases hn : n = 0
  · subst hn; decide
  · have hle : 2 ^ Nat.log2 n ≤ n := (Nat.le_log2 hn).1 (le_refl _)
    rw [Nat.pow_succ]; omega

/-- Elementary bound `bitWidth n ≤ n + 1`. -/
private theorem bitWidth_le_succ (n : Nat) : bitWidth n ≤ n + 1 := by
  unfold bitWidth
  have h1 : Nat.log2 n ≤ n := Nat.log2_le_self n
  omega

private theorem bitWidth_le_self {m : Nat} (hm : 0 < m) : bitWidth m ≤ m :=
  bitWidth_le_of_lt_two_pow hm Nat.lt_two_pow_self

private theorem bitWidth_bitWidth_le (n : Nat) : bitWidth (bitWidth n) ≤ bitWidth n :=
  bitWidth_le_self (bitWidth_pos n)

/-- **`ATISP((log n)^k, log n) ⊆ DetP` for every `k : Nat`.** -/
theorem atisp_polylog_log_subset_detP {k : Nat} {L : Word → Bool}
    (h : InATISP (fun n => (bitWidth n) ^ k) bitWidth L) : InDetP L := by
  obtain ⟨c, hDT⟩ := atisp_subset_detDTIME h
  refine ⟨k + c, inDetDTIME_mono ⟨2 ^ (c + 1), 0, fun n => ?_⟩ hDT⟩
  have h1 : (bitWidth n) ^ k + 1 ≤ 2 * (n + 1) ^ k := by
    have hp : (bitWidth n) ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (bitWidth_le_succ n) k
    have hpos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
    omega
  have h2 : 2 ^ (c * bitWidth n) ≤ 2 ^ c * (n + 1) ^ c := by
    rw [Nat.mul_comm c (bitWidth n), Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (two_pow_bitWidth_le n) c
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : 2 * (n + 1) ^ k * (2 ^ c * (n + 1) ^ c) = 2 ^ (c + 1) * (n + 1) ^ (k + c) := by
    rw [Nat.pow_succ, Nat.pow_add]; ring
  omega

/-- **Savitch's Theorem (`NSPACE(S) ⊆ ATISP((S + log n)², S + log n)`):** re-export of
`Ruzzo81AtlasSavitchHelpersB.nspace_subset_atisp_sq`. -/
theorem nspace_subset_atisp_sq_thm {S f T_sub S_sub : Nat → Nat} {L : Word → Bool}
    (hN : InNSPACE S L)
    (sub : BoundSubroutine T_sub S_sub f)
    (hT_sub : ∃ c d, ∀ n, T_sub n ≤ c * (S n + bitWidth n) ^ 2 + d)
    (hS_sub : ∃ c d, ∀ n, S_sub n ≤ c * (S n + bitWidth n) + d)
    (hf_lo : ∀ n, S n ≤ f n)
    (hf_hi : ∃ c d, ∀ n, f n ≤ c * (S n + bitWidth n) + d) :
    InATISP (fun n => (S n + bitWidth n) ^ 2) (fun n => S n + bitWidth n) L :=
  nspace_subset_atisp_sq hN sub hT_sub hS_sub hf_lo hf_hi

/-- **`NL ⊆ ATISP(log² n, log n)`:** re-export of
`Ruzzo81AtlasSavitchHelpersB.nl_subset_atisp_log_sq`. -/
theorem nl_subset_atisp_log_sq_thm {L : Word → Bool} (hNL : InNL L) :
    InATISP (fun n => (bitWidth n) ^ 2) bitWidth L :=
  nl_subset_atisp_log_sq hNL

/-! ## Section 3: Flagship Ruzzo (1981) Characterizations & Uniform `NC^k` Hierarchy -/


/-- Every gate `g` of `atmCircuit M kT S n` has `gateDepth g ≤ 2 ^ kT n - 1`. -/
theorem atmCircuit_gateDepth_le (M : RuzzoATM) (kT S : Nat → Nat) (n g : Nat)
    (hg : g < (atmCircuit M kT S n).size) :
    (atmCircuit M kT S n).gateDepth g ≤ 2 ^ kT n - 1 := by
  let C := atmCircuit M kT S n
  let W := atmSlotWidth M kT S n
  let qB := atmQBits M
  have haux : ∀ (rem g : Nat), g < C.size → (2 ^ kT n - 1) - (decAtmGate W qB M.numRegs g).1 ≤ rem →
      C.gateDepth g ≤ rem := by
    intro rem
    induction rem with
    | zero =>
      intro g hg hrem
      have hnot : ¬ ((decAtmGate W qB M.numRegs g).1 + 1 < 2 ^ kT n) := by omega
      have hleaf : (C.gate g).kind = .constFalse ∨ (C.gate g).kind = .constTrue ∨
          ∃ i, (C.gate g).kind = .input i := by
        have hge : C.gate g = atmCircuitGate M kT S n g := rfl
        unfold atmCircuitGate at hge; dsimp only [W, qB] at hnot hge
        simp only [hnot, ↓reduceIte] at hge
        split_ifs at hge
        · exact Or.inr (Or.inr ⟨_, by rw [hge]⟩)
        · exact Or.inl (by rw [hge])
        · exact Or.inl (by rw [hge])
        · exact Or.inl (by rw [hge])
      rw [C.gateDepth_leaf hg hleaf]
    | succ rem ih =>
      intro g hg hrem
      have hchild : ∀ (t' : Nat) (isNeg' : Bool) (pc' : Nat) (regs' : Fin M.numRegs → Nat),
          t' = (decAtmGate W qB M.numRegs g).1 + 1 → t' < 2 ^ kT n →
          pc' < 2 ^ qB → (∀ i, regs' i < 2 ^ W) →
          C.gateDepth (encAtmGate W qB t' isNeg' pc' regs') ≤ rem := by
        intro t' isNeg' pc' regs' ht' ht_lt hpc' hr'
        apply ih _ (encAtmGate_lt ht_lt hpc' hr')
        rw [decAtmGate_encAtmGate hpc' hr']; dsimp only; omega
      have hgate_or : ∀ (ch₁ ch₂ : Nat),
          C.gate g = ⟨.orGate, ch₁, ch₂⟩ → C.gateDepth ch₁ ≤ rem → C.gateDepth ch₂ ≤ rem →
          C.gateDepth g ≤ rem + 1 := fun ch₁ ch₂ hge h1 h2 => by
        rw [C.gateDepth_or hg (by rw [hge]), hge]; dsimp only; exact Nat.add_le_add_right (max_le h1 h2) 1
      have hgate_and : ∀ (ch₁ ch₂ : Nat),
          C.gate g = ⟨.andGate, ch₁, ch₂⟩ → C.gateDepth ch₁ ≤ rem → C.gateDepth ch₂ ≤ rem →
          C.gateDepth g ≤ rem + 1 := fun ch₁ ch₂ hge h1 h2 => by
        rw [C.gateDepth_and hg (by rw [hge]), hge]; dsimp only; exact Nat.add_le_add_right (max_le h1 h2) 1
      let d := decAtmGate W qB M.numRegs g
      let t := d.1; let isNeg := d.2.1; let pc := d.2.2.1; let regs := d.2.2.2
      have hregs_lt : ∀ i : Fin M.numRegs, regs i < 2 ^ W := fun i => Nat.mod_lt _ (Nat.two_pow_pos _)
      have hgate_eq : C.gate g = atmCircuitGate M kT S n g := rfl
      unfold atmCircuitGate at hgate_eq
      dsimp only [W, qB, d, t, isNeg, pc, regs] at hchild hregs_lt hgate_eq ⊢
      split_ifs at hgate_eq with hAct hNeg hR ht1
      · rw [C.gateDepth_leaf hg (Or.inr (Or.inr ⟨_, by rw [hgate_eq]⟩))]; omega
      · rw [C.gateDepth_leaf hg (Or.inl (by rw [hgate_eq]))]; omega
      · unfold atmGateActive at hAct; simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at hAct
        obtain ⟨_, hregs_env⟩ := hAct
        have hmod_lt : t % atmBlockPeriod M kT S n < atmBlockPeriod M kT S n := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hnext_env : atmS0 M S n + t % atmBlockPeriod M kT S n + 1 ≤ W := by dsimp [W, atmSlotWidth]; omega
        have hshl : ∀ {v K : Nat} (b : Bool), v < 2 ^ K → 2 * v + b.toNat < 2 ^ (K + 1) := by
          intro v K b hv; rw [Nat.pow_succ]; cases b <;> simp <;> omega
        have hinc : ∀ {v K : Nat}, v < 2 ^ K → v + 1 < 2 ^ (K + 1) := by
          intro v K hv; rw [Nat.pow_succ]; have := Nat.two_pow_pos K; omega
        have hupd : ∀ (dst : Fin M.numRegs) (v : Nat), v < 2 ^ W → ∀ i, updateReg regs dst v i < 2 ^ W := by
          intro dst v hv i; by_cases hi : i = dst
          · subst hi; rw [updateReg_same]; exact hv
          · rw [updateReg_ne _ hi]; exact hregs_lt i
        cases hget : M.prog[pc]? with
        | none => rw [hget] at hgate_eq; rw [C.gateDepth_leaf hg (Or.inl (by rw [hgate_eq]))]; omega
        | some ins =>
          rw [hget] at hgate_eq
          cases ins with
          | accept => rw [C.gateDepth_leaf hg (Or.inr (Or.inl (by rw [hgate_eq])))]; omega
          | reject => rw [C.gateDepth_leaf hg (Or.inl (by rw [hgate_eq]))]; omega
          | checkInputBit idx bExp oob =>
            dsimp only at hgate_eq
            by_cases hidx : (decAtmGate (atmSlotWidth M kT S n) (atmQBits M) M.numRegs g).2.2.2 idx < n
            · by_cases hexp : bExp = true
              · simp only [hidx, hexp, ↓reduceIte] at hgate_eq
                rw [C.gateDepth_leaf hg (Or.inr (Or.inr ⟨_, by rw [hgate_eq]⟩))]; omega
              · simp only [hidx, hexp, Bool.false_eq_true, ↓reduceIte] at hgate_eq
                have hgt_not : (C.gate g).kind = .notGate := by rw [hgate_eq]
                rw [C.gateDepth_not hg hgt_not, hgate_eq]
                exact Nat.add_le_add_right (hchild (t + 1) true 0 _ rfl ht1 (Nat.two_pow_pos _) (fun i => by
                  split_ifs
                  · exact Nat.lt_of_lt_of_le (Nat.lt_trans hidx (lt_two_pow_bitWidth n))
                      (Nat.pow_le_pow_right (by omega) (by dsimp [W, atmSlotWidth, atmS0]; omega))
                  · exact Nat.two_pow_pos W)) 1
            · simp only [hidx, ↓reduceIte] at hgate_eq
              cases oob
              · simp only [Bool.false_eq_true, ↓reduceIte] at hgate_eq
                rw [C.gateDepth_leaf hg (Or.inl (by rw [hgate_eq]))]; omega
              · simp only [↓reduceIte] at hgate_eq
                rw [C.gateDepth_leaf hg (Or.inr (Or.inl (by rw [hgate_eq])))]; omega
          | branchExist q₀ q₁ =>
            exact hgate_or _ _ hgate_eq (hchild (t + 1) false _ regs rfl ht1 (clampPC_lt M q₀) hregs_lt)
              (hchild (t + 1) false _ regs rfl ht1 (clampPC_lt M q₁) hregs_lt)
          | branchUniv q₀ q₁ =>
            exact hgate_and _ _ hgate_eq (hchild (t + 1) false _ regs rfl ht1 (clampPC_lt M q₀) hregs_lt)
              (hchild (t + 1) false _ regs rfl ht1 (clampPC_lt M q₁) hregs_lt)
          | goto q =>
            have h := hchild (t + 1) false _ regs rfl ht1 (clampPC_lt M q) hregs_lt
            exact hgate_or _ _ hgate_eq h h
          | branchZero r qZ qP =>
            have hq : (if regs r == 0 then clampPC M qZ else clampPC M qP) < 2 ^ qB := by
              split_ifs <;> exact clampPC_lt M _
            have h := hchild (t + 1) false _ regs rfl ht1 hq hregs_lt
            exact hgate_or _ _ hgate_eq h h
          | branchOdd r qE qO =>
            have hq : (if regs r % 2 == 1 then clampPC M qO else clampPC M qE) < 2 ^ qB := by
              split_ifs <;> exact clampPC_lt M _
            have h := hchild (t + 1) false _ regs rfl ht1 hq hregs_lt
            exact hgate_or _ _ hgate_eq h h
          | setConst dst v q =>
            have hv : v < 2 ^ W := Nat.lt_of_lt_of_le (M.setConst_lt_constBound (List.mem_of_getElem? hget))
              (Nat.pow_le_pow_right (by omega) (by dsimp [W, atmSlotWidth, atmS0]; omega))
            have h := hchild (t + 1) false _ _ rfl ht1 (clampPC_lt M q) (hupd dst v hv)
            exact hgate_or _ _ hgate_eq h h
          | copy dst src q =>
            have h := hchild (t + 1) false _ _ rfl ht1 (clampPC_lt M q) (hupd dst (regs src) (hregs_lt src))
            exact hgate_or _ _ hgate_eq h h
          | loadLen dst q =>
            have hn : n < 2 ^ W := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n)
              (Nat.pow_le_pow_right (by omega) (by dsimp [W, atmSlotWidth, atmS0]; omega))
            have h := hchild (t + 1) false _ _ rfl ht1 (clampPC_lt M q) (hupd dst n hn)
            exact hgate_or _ _ hgate_eq h h
          | shlBit dst b q =>
            have h1 : 2 * regs dst + b.toNat < 2 ^ W :=
              Nat.lt_of_lt_of_le (hshl b (hregs_env dst)) (Nat.pow_le_pow_right (by omega) hnext_env)
            have h := hchild (t + 1) false _ _ rfl ht1 (clampPC_lt M q) (hupd dst _ h1)
            exact hgate_or _ _ hgate_eq h h
          | shr dst q =>
            have h1 : regs dst / 2 < 2 ^ W := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hregs_lt dst)
            have h := hchild (t + 1) false _ _ rfl ht1 (clampPC_lt M q) (hupd dst _ h1)
            exact hgate_or _ _ hgate_eq h h
          | inc dst q =>
            have h1 : regs dst + 1 < 2 ^ W :=
              Nat.lt_of_lt_of_le (hinc (hregs_env dst)) (Nat.pow_le_pow_right (by omega) hnext_env)
            have h := hchild (t + 1) false _ _ rfl ht1 (clampPC_lt M q) (hupd dst _ h1)
            exact hgate_or _ _ hgate_eq h h
          | dec dst q =>
            have h1 : regs dst - 1 < 2 ^ W := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hregs_lt dst)
            have h := hchild (t + 1) false _ _ rfl ht1 (clampPC_lt M q) (hupd dst _ h1)
            exact hgate_or _ _ hgate_eq h h
      · rw [C.gateDepth_leaf hg (Or.inl (by rw [hgate_eq]))]; omega
      · rw [C.gateDepth_leaf hg (Or.inl (by rw [hgate_eq]))]; omega
  exact haux (2 ^ kT n - 1) g hg (Nat.sub_le _ _)

/-- If every gate of `F n` has depth `≤ bitWidth (Z₁ n)` and `Z₁ n ≤ Z₂ n`, then
`extendedConnLang F Z₂` and `extendedConnLang F Z₁` coincide on all queries. -/
theorem extendedConnLang_eq_of_gateDepth_le {F : CircuitFamily} {Z₁ Z₂ : Nat → Nat}
    (hZ : ∀ n, Z₁ n ≤ Z₂ n)
    (hD : ∀ n g, g < (F n).size → (F n).gateDepth g ≤ bitWidth (Z₁ n)) (q : ECQuery) :
    extendedConnLang F Z₂ q = extendedConnLang F Z₁ q := by
  cases q with
  | gateKind n g k => rfl
  | path n g p h =>
    simp only [extendedConnLang]
    cases hf : (F n).followPath g p with
    | none => simp
    | some h' =>
      have hg : g < (F n).size := by
        cases p with
        | nil =>
          simp only [RuzzoCircuit.followPath] at hf
          split_ifs at hf with h1
          exact h1
        | cons d ds =>
          simp only [RuzzoCircuit.followPath] at hf
          cases hd : (F n).followDir g d with
          | none => rw [hd] at hf; simp at hf
          | some g' => exact ((F n).followDir_gt hd).2.1
      have hp1 : p.length ≤ bitWidth (Z₁ n) := by
        have h1 := (F n).followPath_depth_le hf
        have h2 := hD n g hg
        omega
      have hp2 : p.length ≤ bitWidth (Z₂ n) := le_trans hp1 (bitWidth_mono (hZ n))
      simp [hp1, hp2]

/-- Lifting `IsUEUniform F Z₁` to a larger size bound `Z₂` when every gate of `F n` has depth
`≤ bitWidth (Z₁ n)`. -/
theorem isUEUniform_mono_size_of_gateDepth_le {F : CircuitFamily} {Z₁ Z₂ : Nat → Nat}
    (hZ : ∀ n, Z₁ n ≤ Z₂ n)
    (hD : ∀ n g, g < (F n).size → (F n).gateDepth g ≤ bitWidth (Z₁ n))
    (hUE : IsUEUniform F Z₁) : IsUEUniform F Z₂ := by
  obtain ⟨H, cT, dT, hdet, hR, hni, hdec⟩ := hUE
  refine ⟨H, cT, dT, hdet, hR, hni, fun q => ?_⟩
  obtain ⟨hh, hev⟩ := hdec q
  have hlog : logBound Z₁ q.inputLen ≤ logBound Z₂ q.inputLen := by
    unfold logBound
    exact max_le (le_max_left _ _) (le_trans (max_le (le_max_left _ _)
      (le_trans (bitWidth_mono (hZ q.inputLen)) (le_max_right _ _))) (le_max_right _ _))
  have ht : cT * (logBound Z₁ q.inputLen + q.bitSize) + dT ≤
      cT * (logBound Z₂ q.inputLen + q.bitSize) + dT :=
    Nat.add_le_add_right (Nat.mul_le_mul_left cT (Nat.add_le_add_right hlog _)) dT
  rw [extendedConnLang_eq_of_gateDepth_le hZ hD q]
  exact ⟨H.haltsIn_mono hh ht, (H.eval_eq_of_haltsIn hh ht).trans hev⟩

/-- Direct-connection uniformity `IsUDUniform F Z` is monotone in the size bound `Z`. -/
theorem isUDUniform_mono_size {F : CircuitFamily} {Z₁ Z₂ : Nat → Nat}
    (hZ : ∀ n, Z₁ n ≤ Z₂ n) (hUD : IsUDUniform F Z₁) : IsUDUniform F Z₂ := by
  obtain ⟨H, cT, dT, hdet, hR, hni, hdec⟩ := hUD
  refine ⟨H, cT, dT, hdet, hR, hni, fun q => ?_⟩
  obtain ⟨hh, hev⟩ := hdec q
  have hlog : logBound Z₁ q.inputLen ≤ logBound Z₂ q.inputLen := by
    unfold logBound
    exact max_le (le_max_left _ _) (le_trans (max_le (le_max_left _ _)
      (le_trans (bitWidth_mono (hZ q.inputLen)) (le_max_right _ _))) (le_max_right _ _))
  have ht : cT * (logBound Z₁ q.inputLen + q.bitSize) + dT ≤
      cT * (logBound Z₂ q.inputLen + q.bitSize) + dT :=
    Nat.add_le_add_right (Nat.mul_le_mul_left cT (Nat.add_le_add_right hlog _)) dT
  exact ⟨H.haltsIn_mono hh ht, (H.eval_eq_of_haltsIn hh ht).trans hev⟩

/-- Monotonicity of `IsUEStarUniform F Z T` in the time bound `T`. -/
theorem isUEStarUniform_mono_time {F : CircuitFamily} {Z T₁ T₂ : Nat → Nat}
    (hT : ∃ a b, ∀ n, T₁ n ≤ a * T₂ n + b) (hU : IsUEStarUniform F Z T₁) :
    IsUEStarUniform F Z T₂ := by
  obtain ⟨a, b, hT⟩ := hT
  obtain ⟨H, cT, dT, cS, dS, hR, hni, hdec⟩ := hU
  refine ⟨H, cT * max a 1, cT * b + dT, cS, dS, hR, hni, fun q => ?_⟩
  obtain ⟨hh, hsb, hev⟩ := hdec q
  have hle : cT * (T₁ q.inputLen + q.bitSize) + dT ≤
      cT * max a 1 * (T₂ q.inputLen + q.bitSize) + (cT * b + dT) := by
    have h1 := hT q.inputLen
    have h2 : a * T₂ q.inputLen ≤ max a 1 * T₂ q.inputLen := Nat.mul_le_mul_right _ (le_max_left _ _)
    have h3 : q.bitSize ≤ max a 1 * q.bitSize := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : T₁ q.inputLen + q.bitSize ≤ max a 1 * (T₂ q.inputLen + q.bitSize) + b := by
      rw [Nat.mul_add]; omega
    have h5 := Nat.mul_le_mul_left cT h4
    have h6 : cT * (max a 1 * (T₂ q.inputLen + q.bitSize) + b) =
        cT * max a 1 * (T₂ q.inputLen + q.bitSize) + cT * b := by ring
    omega
  exact ⟨H.haltsIn_mono hh hle, H.spaceBoundedRun_mono_fuel_of_haltsIn hh hsb hle,
    (H.eval_eq_of_haltsIn hh hle).trans hev⟩

/-- **Ruzzo (1981) Theorem 1 (General Size-Depth / `ATISP` Characterization):**
(a) Every `U_E^*`-uniform family of size `≤ Z` and depth `≤ T` with constructible bounds
    lies in `ATISP(T, logBound Z)`.
(b) Conversely, every `RuzzoATM` deciding `L` in time `T` and space `S` with constructible
    `kT` (`T n + 1 < 2 ^ kT n`) and `S` yields a circuit family of canonical size
    `atmCircuitSize (padPosRegs M) kT S` and depth `≤ 2 ^ kT n - 1` that is simultaneously
    `U_E`-, `U_D`-, `U_BC`-, and `U_E^*`-uniform. -/
theorem ruzzo81_size_depth_eq_atisp {L : Word → Bool} :
    (∀ {Z T B_step G T_bound : Nat → Nat},
      InUniformSizeDepth .uEStar Z T L →
      (∀ F : CircuitFamily, (∀ n, (F n).depth ≤ T n) → ∀ n, (F n).depth ≤ T_bound n) →
      BoundSubroutine T (logBound Z) B_step →
      BoundSubroutine T (logBound Z) G →
      BoundSubroutine T (logBound Z) T_bound →
      (∀ n, 1 ≤ B_step n ∧ B_step n ≤ bitWidth (Z n)) →
      (∀ n, logBound Z n ≤ G n) →
      (∃ a b, ∀ n, G n ≤ a * B_step n + b) →
      (∃ a b, ∀ n, G n ≤ a * logBound Z n + b) →
      (∃ a b, ∀ n, T_bound n ≤ a * T n + b) →
      (∃ a b, ∀ n, bitWidth (T_bound n) ≤ a * logBound Z n + b) →
      (∃ a b, ∀ n, logBound Z n ≤ a * T n + b) →
      InATISP T (logBound Z) L) ∧
    (∀ {M : RuzzoATM} {T S kT : Nat → Nat},
      M.DecidesIn T S L →
      (∀ n, T n + 1 < 2 ^ kT n) →
      BoundSubroutine (logBound (atmCircuitSize (padPosRegs M) kT S))
        (logBound (atmCircuitSize (padPosRegs M) kT S)) kT →
      BoundSubroutine (logBound (atmCircuitSize (padPosRegs M) kT S))
        (logBound (atmCircuitSize (padPosRegs M) kT S)) S →
      (∃ a b, ∀ n, logBound (atmCircuitSize (padPosRegs M) kT S) n ≤ a * (2 ^ kT n - 1) + b) →
      InUniformSizeDepth .uE (atmCircuitSize (padPosRegs M) kT S) (fun n => 2 ^ kT n - 1) L ∧
      InUniformSizeDepth .uD (atmCircuitSize (padPosRegs M) kT S) (fun n => 2 ^ kT n - 1) L ∧
      InUniformSizeDepth .uBC (atmCircuitSize (padPosRegs M) kT S) (fun n => 2 ^ kT n - 1) L ∧
      InUniformSizeDepth .uEStar (atmCircuitSize (padPosRegs M) kT S) (fun n => 2 ^ kT n - 1) L) := by
  refine ⟨?_, ?_⟩
  · intro Z T B_step G T_bound ⟨F, hev, hsz, hdp, hU⟩ hdpB subB subG subT hB hGlo hGB hGlog hThi hTsp hLT
    have hAt := ruzzo81_uniform_circuit_to_atm hsz (hdpB F hdp) hU subB subG subT hB hGlo hGB hGlog hThi hTsp hLT
    have hfun : (fun x : Word => (F x.length).eval (wordToVec x)) = L := funext hev
    rwa [hfun] at hAt
  · intro M T S kT hM hkT subT subS hLog
    obtain ⟨hev, hsz, hdp, hUE, hUD, hUBC, hUEStar⟩ :=
      ruzzo81_atm_to_uniform_circuit hM hkT subT subS hLog
    have hsz' : ∀ n, (atmCircuitFamily (padPosRegs M) kT S n).size ≤
        atmCircuitSize (padPosRegs M) kT S n := fun n => le_of_eq (hsz n)
    exact ⟨⟨_, hev, hsz', hdp, hUE⟩, ⟨_, hev, hsz', hdp, hUD⟩,
      ⟨_, hev, hsz', hdp, hUBC⟩, ⟨_, hev, hsz', hdp, hUEStar⟩⟩

private theorem logBound_pow2_lin_le (cZ dZ n : Nat) :
    logBound (fun m => 2 ^ (cZ * bitWidth m + dZ)) n ≤ (cZ + 1) * bitWidth n + (dZ + 4) := by
  unfold logBound
  rw [bitWidth_two_pow]
  have h1 : bitWidth n ≤ (cZ + 1) * bitWidth n := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : cZ * bitWidth n + dZ + 1 ≤ (cZ + 1) * bitWidth n + (dZ + 4) := by
    have : cZ * bitWidth n ≤ (cZ + 1) * bitWidth n := Nat.mul_le_mul_right _ (by omega)
    omega
  exact max_le (by omega) (max_le (by omega) h2)

private theorem bitWidth_le_pow {k : Nat} (hk : 1 ≤ k) (n : Nat) :
    bitWidth n ≤ (bitWidth n) ^ k := by
  calc bitWidth n = (bitWidth n) ^ 1 := (Nat.pow_one _).symm
    _ ≤ (bitWidth n) ^ k := Nat.pow_le_pow_right (bitWidth_pos n) hk

private theorem bitWidth_poly_le (k c d m : Nat) :
    bitWidth (c * m ^ k + d) ≤ k * bitWidth m + bitWidth (c + d + 1) := by
  have hpos : 0 < k * bitWidth m + bitWidth (c + d + 1) := by
    have := bitWidth_pos (c + d + 1); omega
  apply bitWidth_le_of_lt_two_pow hpos
  have h1 : m < 2 ^ bitWidth m := lt_two_pow_bitWidth m
  have h2 : m ^ k ≤ (2 ^ bitWidth m) ^ k := Nat.pow_le_pow_left (le_of_lt h1) k
  rw [← Nat.pow_mul, Nat.mul_comm (bitWidth m) k] at h2
  have h3 : c + d + 1 < 2 ^ bitWidth (c + d + 1) := lt_two_pow_bitWidth (c + d + 1)
  have h4 : 1 ≤ 2 ^ (k * bitWidth m) := Nat.two_pow_pos _
  rw [Nat.pow_add]
  nlinarith

/-- Helper for constant-size (`cZ = 0`) `U_E^*` circuits: any fixed-parameter `ECQuery` predicate
`x ↦ extendedConnLang F Z (qOf x.length)` is in `InATISP ((bitWidth n)^k) bitWidth`. -/
private theorem fixedECQuery_inATISP {F : CircuitFamily} {Z T : Nat → Nat}
    {k : Nat} (hk : 1 ≤ k)
    (hZ : ∃ a b, ∀ n, logBound Z n ≤ a * bitWidth n + b)
    (hT : ∃ a b, ∀ n, T n ≤ a * (bitWidth n) ^ k + b)
    (hU : IsUEStarUniform F Z T)
    (qOf : Nat → ECQuery) (v₁ v₂ v₃ v₄ v₅ v₆ : Nat)
    (hq_len : ∀ n, (qOf n).inputLen = n)
    (hq_regs : ∀ n,
      encodeECQueryRegs (qOf n) 1 = v₁ ∧ encodeECQueryRegs (qOf n) 2 = v₂ ∧
      encodeECQueryRegs (qOf n) 3 = v₃ ∧ encodeECQueryRegs (qOf n) 4 = v₄ ∧
      encodeECQueryRegs (qOf n) 5 = v₅ ∧ encodeECQueryRegs (qOf n) 6 = v₆)
    (hq_bs : ∃ C, ∀ n, (qOf n).bitSize ≤ bitWidth n + C) :
    InATISP (fun n => (bitWidth n) ^ k) bitWidth (fun x => extendedConnLang F Z (qOf x.length)) := by
  obtain ⟨M, cT_M, dT_M, cS_M, dS_M, hR7, hni, hdec⟩ := hU
  dsimp [queryArity] at hR7
  obtain ⟨aZ, bZ, hZ⟩ := hZ
  obtain ⟨aT, bT, hT⟩ := hT
  obtain ⟨C, hq_bs⟩ := hq_bs
  let R := M.numRegs
  let r0 : Fin R := ⟨0, by omega⟩; let r1 : Fin R := ⟨1, by omega⟩; let r2 : Fin R := ⟨2, by omega⟩
  let r3 : Fin R := ⟨3, by omega⟩; let r4 : Fin R := ⟨4, by omega⟩; let r5 : Fin R := ⟨5, by omega⟩
  let r6 : Fin R := ⟨6, by omega⟩
  let pref : List (Instr R) := [
    .loadLen r0 1, .setConst r1 v₁ 2, .setConst r2 v₂ 3, .setConst r3 v₃ 4,
    .setConst r4 v₄ 5, .setConst r5 v₅ 6, .setConst r6 v₆ 7
  ]
  let H : RuzzoATM := ⟨R, pref ++ M.relocateProg id 7⟩
  have hEmb : EmbedsAt H M id 7 :=
    embedsAt_of_split (H := H) (M := M) (rmap := id) Function.injective_id pref [] (by simp [H, pref])
  let cT_tot := cT_M * (aT + 1)
  let dT_tot := cT_M * (bT + C) + dT_M + 7
  let cS_tot := cS_M * (aZ + 1) + 1
  let dS_tot := cS_M * (bZ + C) + dS_M + v₁ + v₂ + v₃ + v₄ + v₅ + v₆ + 4
  refine ⟨H, cT_tot, dT_tot, cS_tot, dS_tot, fun x => ?_⟩
  let n := x.length
  let q := qOf n
  have hqn : q.inputLen = n := hq_len n
  have hqr := hq_regs n
  obtain ⟨hhM, hsbM, hevM⟩ := hdec q
  rw [hqn] at hhM hsbM
  let tM := cT_M * (T n + q.bitSize) + dT_M
  let sM := cS_M * (logBound Z n + q.bitSize) + dS_M
  let S_tot := cS_tot * bitWidth n + dS_tot
  have hSM_le : sM ≤ S_tot := by
    have hz1 := hZ n; have hbs1 := hq_bs n
    dsimp [sM, S_tot, cS_tot, dS_tot]; nlinarith
  have htM_le : 7 + tM ≤ cT_tot * (bitWidth n) ^ k + dT_tot := by
    have ht1 := hT n; have hbs1 := hq_bs n; have hbw := bitWidth_le_pow hk n
    dsimp [tM, cT_tot, dT_tot]; nlinarith
  have hltS : ∀ v, v ≤ v₁ + v₂ + v₃ + v₄ + v₅ + v₆ → v < 2 ^ S_tot := fun v hv =>
    Nat.lt_of_le_of_lt (show v ≤ S_tot by dsimp [S_tot, dS_tot]; omega) Nat.lt_two_pow_self
  have hn_lt : n < 2 ^ S_tot := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n)
    (Nat.pow_le_pow_right (by omega) (by
      have h1 : bitWidth n ≤ cS_tot * bitWidth n := Nat.le_mul_of_pos_left _ (by dsimp [cS_tot]; omega)
      dsimp [S_tot]; omega))
  have hregs_eq :
      updateReg (updateReg (updateReg (updateReg (updateReg (updateReg (updateReg
        (initWordCfg R).2 r0 n) r1 v₁) r2 v₂) r3 v₃) r4 v₄) r5 v₅) r6 v₆ =
      (initQueryCfg R q).2 := by
    funext r
    have hq0 : encodeECQueryRegs q 0 = n := by
      have h1 : ∀ q' : ECQuery, encodeECQueryRegs q' 0 = q'.inputLen := fun q' => by
        cases q' <;> rfl
      rw [h1 q, hqn]
    by_cases h6 : r = r6
    · subst h6; rw [updateReg_same]; simpa [initQueryCfg, r6, queryArity] using hqr.2.2.2.2.2.symm
    · rw [updateReg_ne _ h6]
      by_cases h5 : r = r5
      · subst h5; rw [updateReg_same]; simpa [initQueryCfg, r5, queryArity] using hqr.2.2.2.2.1.symm
      · rw [updateReg_ne _ h5]
        by_cases h4 : r = r4
        · subst h4; rw [updateReg_same]; simpa [initQueryCfg, r4, queryArity] using hqr.2.2.2.1.symm
        · rw [updateReg_ne _ h4]
          by_cases h3 : r = r3
          · subst h3; rw [updateReg_same]; simpa [initQueryCfg, r3, queryArity] using hqr.2.2.1.symm
          · rw [updateReg_ne _ h3]
            by_cases h2 : r = r2
            · subst h2; rw [updateReg_same]; simpa [initQueryCfg, r2, queryArity] using hqr.2.1.symm
            · rw [updateReg_ne _ h2]
              by_cases h1 : r = r1
              · subst h1; rw [updateReg_same]; simpa [initQueryCfg, r1, queryArity] using hqr.1.symm
              · rw [updateReg_ne _ h1]
                by_cases h0 : r = r0
                · subst h0; rw [updateReg_same]; simpa [initQueryCfg, r0, queryArity] using hq0.symm
                · rw [updateReg_ne _ h0]
                  have hge7 : ¬ r.1 < queryArity := by
                    dsimp [queryArity]; intro hlt
                    have : r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 ∨ r.1 = 3 ∨ r.1 = 4 ∨ r.1 = 5 ∨ r.1 = 6 := by omega
                    rcases this with h | h | h | h | h | h | h
                    · exact h0 (Fin.ext h)
                    · exact h1 (Fin.ext h)
                    · exact h2 (Fin.ext h)
                    · exact h3 (Fin.ext h)
                    · exact h4 (Fin.ext h)
                    · exact h5 (Fin.ext h)
                    · exact h6 (Fin.ext h)
                  simp [initWordCfg, initQueryCfg, hge7]
  have hsp0 : Cfg.InSpace S_tot (initWordCfg R) := fun _ => Nat.two_pow_pos S_tot
  have hstep : H.DetRunsTo n S_tot 7 (initWordCfg R) (7, (initQueryCfg R q).2) := by
    let g1 := updateReg (initWordCfg R).2 r0 n
    let g2 := updateReg g1 r1 v₁; let g3 := updateReg g2 r2 v₂; let g4 := updateReg g3 r3 v₃
    let g5 := updateReg g4 r4 v₄; let g6 := updateReg g5 r5 v₅
    have s0 : H.DetRunsTo n S_tot 1 (0, (initWordCfg R).2) (1, g1) :=
      RuzzoATM.DetRunsTo.single hsp0 (H.stepNext_loadLen (by simp [H, pref]))
    have hsp1 : Cfg.InSpace S_tot (1, g1) := inSpace_update hsp0 hn_lt
    have s1 : H.DetRunsTo n S_tot 1 (1, g1) (2, g2) :=
      RuzzoATM.DetRunsTo.single hsp1 (H.stepNext_setConst (by simp [H, pref]))
    have hsp2 : Cfg.InSpace S_tot (2, g2) := inSpace_update hsp1 (hltS v₁ (by omega))
    have s2 : H.DetRunsTo n S_tot 1 (2, g2) (3, g3) :=
      RuzzoATM.DetRunsTo.single hsp2 (H.stepNext_setConst (by simp [H, pref]))
    have hsp3 : Cfg.InSpace S_tot (3, g3) := inSpace_update hsp2 (hltS v₂ (by omega))
    have s3 : H.DetRunsTo n S_tot 1 (3, g3) (4, g4) :=
      RuzzoATM.DetRunsTo.single hsp3 (H.stepNext_setConst (by simp [H, pref]))
    have hsp4 : Cfg.InSpace S_tot (4, g4) := inSpace_update hsp3 (hltS v₃ (by omega))
    have s4 : H.DetRunsTo n S_tot 1 (4, g4) (5, g5) :=
      RuzzoATM.DetRunsTo.single hsp4 (H.stepNext_setConst (by simp [H, pref]))
    have hsp5 : Cfg.InSpace S_tot (5, g5) := inSpace_update hsp4 (hltS v₄ (by omega))
    have s5 : H.DetRunsTo n S_tot 1 (5, g5) (6, g6) :=
      RuzzoATM.DetRunsTo.single hsp5 (H.stepNext_setConst (by simp [H, pref]))
    have hsp6 : Cfg.InSpace S_tot (6, g6) := inSpace_update hsp5 (hltS v₅ (by omega))
    have s6 : H.DetRunsTo n S_tot 1 (6, g6) (7, updateReg g6 r6 v₆) :=
      RuzzoATM.DetRunsTo.single hsp6 (H.stepNext_setConst (by simp [H, pref]))
    have htr := (((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6
    dsimp only [g6, g5, g4, g3, g2, g1] at htr; rw [hregs_eq] at htr; exact htr
  have hlift := hstep.lift (x := x) (t₂ := tM)
  have hlen_eq : x.length = (List.replicate n false).length := by simp [n]
  have hcl0 : clampTarget M.prog.length 7 0 = 7 := by
    unfold clampTarget; split_ifs <;> omega
  have hhH7 : H.HaltsIn x tM (7, (initQueryCfg R q).2) := by
    rw [← hcl0, embed_haltsIn hEmb x tM 0 (initQueryCfg R q).2]
    exact (M.haltsIn_congr_len hlen_eq tM (initQueryCfg R q)).mpr hhM
  have hsbH7 : H.SpaceBoundedRun x S_tot tM (7, (initQueryCfg R q).2) := by
    rw [← hcl0]
    refine embed_spaceBoundedRun hEmb x S_tot tM 0 (initQueryCfg R q).2
      (fun r hr => absurd rfl (hr r)) ?_
    exact (M.spaceBoundedRun_congr_len hlen_eq S_tot tM (initQueryCfg R q)).mpr
      (M.spaceBoundedRun_mono_space hsbM hSM_le)
  have hevH7 : H.eval x tM (7, (initQueryCfg R q).2) = extendedConnLang F Z q := by
    rw [← hcl0, embed_eval hEmb x tM 0 (initQueryCfg R q).2]
    change M.eval x tM (initQueryCfg R q) = extendedConnLang F Z q
    rw [M.eval_noInputReads hni hlen_eq tM (initQueryCfg R q)]; rw [hqn] at hevM; exact hevM
  exact ⟨H.haltsIn_mono (hlift.1.mpr hhH7) htM_le,
    H.spaceBoundedRun_mono_fuel_of_haltsIn (hlift.1.mpr hhH7) (hlift.2.1.mpr hsbH7) htM_le,
    (H.eval_eq_of_haltsIn (hlift.1.mpr hhH7) htM_le).trans (hlift.2.2.trans hevH7)⟩

/-- Helper for constant-size (`cZ = 0`) `U_E^*` circuits: evaluates whether fixed gate `g` is an
`.input i` gate whose `i`-th input bit is `true`. -/
private theorem inputLeaf_inATISP {F : CircuitFamily} {Z T : Nat → Nat}
    {k : Nat} (hk : 1 ≤ k)
    (hZ : ∃ a b, ∀ n, logBound Z n ≤ a * bitWidth n + b)
    (hT : ∃ a b, ∀ n, T n ≤ a * (bitWidth n) ^ k + b)
    (hU : IsUEStarUniform F Z T) (g : Nat) :
    InATISP (fun n => (bitWidth n) ^ k) bitWidth
      (fun x => decide (∃ i < x.length,
        extendedConnLang F Z (.gateKind x.length g (.input i)) = true ∧
        x[i]? = some true)) := by
  obtain ⟨M, cT_M, dT_M, cS_M, dS_M, hR7, hni, hdec⟩ := hU
  dsimp [queryArity] at hR7
  obtain ⟨aZ, bZ, hZ⟩ := hZ
  obtain ⟨aT, bT, hT⟩ := hT
  let R := M.numRegs + 2
  let r0 : Fin R := ⟨0, by omega⟩; let r1 : Fin R := ⟨1, by omega⟩; let r2 : Fin R := ⟨2, by omega⟩
  let r3 : Fin R := ⟨3, by omega⟩; let r4 : Fin R := ⟨4, by omega⟩; let r5 : Fin R := ⟨5, by omega⟩
  let r6 : Fin R := ⟨6, by omega⟩
  let rCnt : Fin R := ⟨M.numRegs, by omega⟩; let rTmp : Fin R := ⟨M.numRegs + 1, by omega⟩
  let rmap : Fin M.numRegs → Fin R := fun r => ⟨r.1, by omega⟩
  have hinj : Function.Injective rmap := fun a b h => Fin.ext (by simpa [rmap] using congrArg Fin.val h)
  -- Program layout:
  -- 0: loadLen r0 1
  -- 1..5: bitWidthBlock r0 rCnt rTmp 1 6
  -- 6..12: guessBitsBlock r6 rCnt rTmp 6 13
  -- 13: branchUniv 14 15
  -- 14: checkInputBit r6 true false
  -- 15: setConst r2 g 16
  -- 16: setConst r5 5 17
  -- 17: setConst rCnt 0 18
  -- 18..: M.relocateProg rmap 18
  let pref : List (Instr R) :=
    [.loadLen r0 1] ++ bitWidthBlock r0 rCnt rTmp 1 6 ++ guessBitsBlock r6 rCnt rTmp 6 13 ++
    [.branchUniv 14 15, .checkInputBit r6 true false,
     .setConst r2 g 16, .setConst r5 5 17, .setConst rCnt 0 18]
  have hplen : pref.length = 18 := by simp [pref, bitWidthBlock, guessBitsBlock]
  let H : RuzzoATM := ⟨R, pref ++ M.relocateProg rmap 18⟩
  have hEmb : EmbedsAt H M rmap 18 := by
    have he := embedsAt_of_split (H := H) (M := M) (rmap := rmap) hinj pref []
      (by simp [H, hplen])
    simpa [hplen] using he
  have hbBW : HasBlock H 1 (bitWidthBlock r0 rCnt rTmp 1 6) := fun i hi => by
    have hi' : 1 + i < pref.length := by simp [bitWidthBlock] at hi; omega
    dsimp [H]; rw [List.getElem?_append_left hi']
    have hi5 : i < 5 := by simpa [bitWidthBlock] using hi
    match i, hi5 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  have hbGB : HasBlock H 6 (guessBitsBlock r6 rCnt rTmp 6 13) := fun i hi => by
    have hi' : 6 + i < pref.length := by simp [guessBitsBlock] at hi; omega
    dsimp [H]; rw [List.getElem?_append_left hi']
    have hi7 : i < 7 := by simpa [guessBitsBlock] using hi
    match i, hi7 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  let cT_tot := cT_M * (aT + 1) + 9
  let dT_tot := cT_M * (bT + bitWidth g + 4) + dT_M + 15
  let cS_tot := cS_M * (aZ + 1) + 2
  let dS_tot := cS_M * (bZ + bitWidth g + 4) + dS_M + bitWidth g + g + 10
  refine ⟨H, cT_tot, dT_tot, cS_tot, dS_tot, fun x => ?_⟩
  let n := x.length
  let S_tot := cS_tot * bitWidth n + dS_tot
  have hbw_le_Stot : bitWidth n ≤ S_tot := by
    have h1 : bitWidth n ≤ cS_tot * bitWidth n := Nat.le_mul_of_pos_left _ (by dsimp [cS_tot]; omega)
    dsimp [S_tot]; omega
  have hn_lt : n < 2 ^ S_tot := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n)
    (Nat.pow_le_pow_right (by omega) hbw_le_Stot)
  have hbw_lt : bitWidth n < 2 ^ S_tot := Nat.lt_of_le_of_lt hbw_le_Stot Nat.lt_two_pow_self
  have hsp0 : Cfg.InSpace S_tot (initWordCfg R) := fun _ => Nat.two_pow_pos S_tot
  let r1_regs := updateReg (initWordCfg R).2 r0 n
  have hsp1 : Cfg.InSpace S_tot (1, r1_regs) := inSpace_update hsp0 hn_lt
  have s0 : H.DetRunsTo n S_tot 1 (initWordCfg R) (1, r1_regs) :=
    RuzzoATM.DetRunsTo.single hsp0 (H.stepNext_loadLen (by simp [H, pref]))
  have hr1_0 : r1_regs r0 = n := updateReg_same _ _ _
  obtain ⟨tBW, htBW, sBW⟩ := bitWidthBlock_spec (H := H) (n := n) (S := S_tot)
    (Fin.ne_of_val_ne (by dsimp [rCnt, rTmp]; omega))
    (Fin.ne_of_val_ne (by dsimp [r0, rTmp]; omega))
    (Fin.ne_of_val_ne (by dsimp [r0, rCnt]; omega))
    hbBW r1_regs hsp1 (by rw [hr1_0]; exact hbw_lt)
  rw [hr1_0] at htBW sBW
  let r6_regs := updateReg (updateReg r1_regs rTmp 0) rCnt (bitWidth n)
  have hsp6 : Cfg.InSpace S_tot (6, r6_regs) :=
    inSpace_update (inSpace_update hsp1 (Nat.two_pow_pos S_tot)) hbw_lt
  have hr6_cnt : r6_regs rCnt = bitWidth n := updateReg_same _ _ _
  have hgb := guessBitsBlock_spec (H := H) (S := S_tot)
    (Fin.ne_of_val_ne (by dsimp [r6, rTmp]; omega))
    (Fin.ne_of_val_ne (by dsimp [rCnt, rTmp]; omega))
    (Fin.ne_of_val_ne (by dsimp [rCnt, r6]; omega))
    hbGB x r6_regs hsp6 (by rw [hr6_cnt]; exact hbw_le_Stot)
  let tTail := cT_M * (aT * (bitWidth n) ^ k + bT + bitWidth n + bitWidth g + 4) + dT_M + 4
  have hgb' := hgb tTail
  rw [hr6_cnt] at hgb'
  have h13 : ∀ v < 2 ^ bitWidth n,
      let rv := updateReg (updateReg r6_regs r6 v) rTmp 0
      H.HaltsIn x tTail (13, rv) ∧
      H.SpaceBoundedRun x S_tot tTail (13, rv) ∧
      (H.eval x tTail (13, rv) = true ↔
        v < n ∧ x[v]? = some true ∧ extendedConnLang F Z (.gateKind n g (.input v)) = true) := by
    intro v hv
    let rv := updateReg (updateReg r6_regs r6 v) rTmp 0
    have hv_lt : v < 2 ^ S_tot := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hbw_le_Stot)
    have hspv : Cfg.InSpace S_tot (13, rv) :=
      inSpace_update (inSpace_update hsp6 hv_lt) (Nat.two_pow_pos S_tot)
    have hrv6 : rv r6 = v := by
      dsimp [rv]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [r6, rTmp]; omega)), updateReg_same]
    have hrv0 : rv r0 = n := by
      dsimp [rv, r6_regs, r1_regs]
      rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [r0, rTmp]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [r0, r6]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [r0, rCnt]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [r0, rTmp]; omega)), updateReg_same]
    have hp13 : H.prog[13]? = some (.branchUniv 14 15) := by
      dsimp [H]; rw [List.getElem?_append_left (by rw [hplen]; omega)]; rfl
    have hp14 : H.prog[14]? = some (.checkInputBit r6 true false) := by
      dsimp [H]; rw [List.getElem?_append_left (by rw [hplen]; omega)]; rfl
    have hp15 : H.prog[15]? = some (.setConst r2 g 16) := by
      dsimp [H]; rw [List.getElem?_append_left (by rw [hplen]; omega)]; rfl
    have hp16 : H.prog[16]? = some (.setConst r5 5 17) := by
      dsimp [H]; rw [List.getElem?_append_left (by rw [hplen]; omega)]; rfl
    have hp17 : H.prog[17]? = some (.setConst rCnt 0 18) := by
      dsimp [H]; rw [List.getElem?_append_left (by rw [hplen]; omega)]; rfl
    have hst13 : H.stepNext n (13, rv) = .univ (14, rv) (15, rv) := by
      simp [RuzzoATM.stepNext, hp13]
    have htTail_ge4 : 4 ≤ tTail := by dsimp [tTail]; omega
    -- Left branch (PC 14): checkInputBit r6 true false
    have h14 : H.HaltsIn x (tTail - 1) (14, rv) ∧
        H.SpaceBoundedRun x S_tot (tTail - 1) (14, rv) ∧
        (H.eval x (tTail - 1) (14, rv) = true ↔ v < n ∧ x[v]? = some true) := by
      obtain ⟨tm, htm⟩ : ∃ tm, tTail - 1 = tm + 1 := ⟨tTail - 2, by omega⟩
      rw [htm]
      refine ⟨by simp [RuzzoATM.HaltsIn, RuzzoATM.stepNext, hp14],
        by simp [RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hp14]; exact hspv, ?_⟩
      simp only [RuzzoATM.eval, RuzzoATM.stepNext, hp14, hrv6]
      by_cases hvn : v < n
      · rw [List.getElem?_eq_getElem hvn]; simp [hvn, n]
      · simp [hvn, n]
    -- Right branch (PC 15 -> 18 -> M): extendedConnLang F Z (.gateKind n g (.input v))
    let q := ECQuery.gateKind n g (.input v)
    have hq_bs : q.bitSize ≤ bitWidth n + bitWidth g + 4 := by
      dsimp [q, ECQuery.bitSize, encodeGateType]
      have hv_bw : bitWidth v ≤ bitWidth n := bitWidth_le_of_lt_two_pow (bitWidth_pos n) hv
      omega
    obtain ⟨hhM, hsbM, hevM⟩ := hdec q
    let tM := cT_M * (T n + q.bitSize) + dT_M
    let sM := cS_M * (logBound Z n + q.bitSize) + dS_M
    have hSM_le : sM ≤ S_tot := by
      have hz1 := hZ n; dsimp [sM, S_tot, cS_tot, dS_tot]; nlinarith
    have htM_le : 3 + tM ≤ tTail - 1 := by
      have ht1 := hT n; dsimp [tM, tTail]; nlinarith
    let r18 := updateReg (updateReg (updateReg rv r2 g) r5 5) rCnt 0
    have hg_lt : g < 2 ^ S_tot := Nat.lt_of_le_of_lt (by dsimp [S_tot, dS_tot]; omega) Nat.lt_two_pow_self
    have h5_lt : 5 < 2 ^ S_tot := Nat.lt_of_le_of_lt (by dsimp [S_tot, dS_tot]; omega) Nat.lt_two_pow_self
    have s15 : H.DetRunsTo n S_tot 3 (15, rv) (18, r18) :=
      ((RuzzoATM.DetRunsTo.single (inSpace_pc hspv) (H.stepNext_setConst hp15)).trans
        (RuzzoATM.DetRunsTo.single (inSpace_update hspv hg_lt) (H.stepNext_setConst hp16))).trans
        (RuzzoATM.DetRunsTo.single (inSpace_update (inSpace_update hspv hg_lt) h5_lt) (H.stepNext_setConst hp17))
    have hreg_match : ∀ r : Fin M.numRegs, r18 (rmap r) = (initQueryCfg M.numRegs q).2 r := by
      intro r
      have hne_cnt : rmap r ≠ rCnt := Fin.ne_of_val_ne (by dsimp [rmap, rCnt]; omega)
      have hne_tmp : rmap r ≠ rTmp := Fin.ne_of_val_ne (by dsimp [rmap, rTmp]; omega)
      dsimp [r18]
      rw [updateReg_ne _ hne_cnt]
      by_cases h5 : r.1 = 5
      · have heq : rmap r = r5 := Fin.ext h5
        rw [heq, updateReg_same]; simp [initQueryCfg, q, encodeECQueryRegs, encodeGateType, h5, queryArity]
      · rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rmap, r5]; exact h5))]
        by_cases h2 : r.1 = 2
        · have heq : rmap r = r2 := Fin.ext h2
          rw [heq, updateReg_same]; simp [initQueryCfg, q, encodeECQueryRegs, h2, queryArity]
        · rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rmap, r2]; exact h2))]
          by_cases h6 : r.1 = 6
          · have heq : rmap r = r6 := Fin.ext h6
            rw [heq, hrv6]; simp [initQueryCfg, q, encodeECQueryRegs, encodeGateType, h6, queryArity]
          · by_cases h0 : r.1 = 0
            · have heq : rmap r = r0 := Fin.ext h0
              rw [heq, hrv0]; simp [initQueryCfg, q, encodeECQueryRegs, h0, queryArity]
            · dsimp [rv, r6_regs, r1_regs]
              rw [updateReg_ne _ hne_tmp,
                updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rmap, r6]; exact h6)),
                updateReg_ne _ hne_cnt, updateReg_ne _ hne_tmp,
                updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rmap, r0]; exact h0))]
              simp only [initWordCfg, initQueryCfg, q, encodeECQueryRegs]
              split_ifs with hlt
              · have : r.1 = 1 ∨ r.1 = 3 ∨ r.1 = 4 := by dsimp [queryArity] at hlt; omega
                rcases this with h | h | h <;> simp [h]
              · rfl
    have hlen_eq : x.length = (List.replicate n false).length := by simp [n]
    have hcl0 : clampTarget M.prog.length 18 0 = 18 := by
      unfold clampTarget; split_ifs <;> omega
    have hfn_eq : (fun r => r18 (rmap r)) = (initQueryCfg M.numRegs q).2 := funext hreg_match
    have hh18 : H.HaltsIn x tM (18, r18) := by
      rw [← hcl0, embed_haltsIn hEmb x tM 0 r18, hfn_eq]
      exact (M.haltsIn_congr_len hlen_eq tM (initQueryCfg M.numRegs q)).mpr hhM
    have hsb18 : H.SpaceBoundedRun x S_tot tM (18, r18) := by
      rw [← hcl0]
      refine embed_spaceBoundedRun hEmb x S_tot tM 0 r18 (fun r hr => ?_) ?_
      · have : r = rCnt ∨ r = rTmp := by
          by_cases hc : r.1 < M.numRegs
          · exact absurd (Fin.ext rfl) (hr ⟨r.1, hc⟩)
          · have : r.1 = M.numRegs ∨ r.1 = M.numRegs + 1 := by have hr2 : r.1 < M.numRegs + 2 := r.2; omega
            rcases this with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
        rcases this with rfl | rfl
        · dsimp [r18]; rw [updateReg_same]; exact Nat.two_pow_pos S_tot
        · dsimp [r18, rv]
          rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp, rCnt]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp, r5]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp, r2]; omega)),
            updateReg_same]
          exact Nat.two_pow_pos S_tot
      · rw [hfn_eq]
        exact (M.spaceBoundedRun_congr_len hlen_eq S_tot tM (initQueryCfg M.numRegs q)).mpr
          (M.spaceBoundedRun_mono_space hsbM hSM_le)
    have hev18 : H.eval x tM (18, r18) = extendedConnLang F Z q := by
      rw [← hcl0, embed_eval hEmb x tM 0 r18, hfn_eq]
      change M.eval x tM (initQueryCfg M.numRegs q) = extendedConnLang F Z q
      rw [M.eval_noInputReads hni hlen_eq tM (initQueryCfg M.numRegs q)]; exact hevM
    have h15_lift := s15.lift (x := x) (t₂ := tM)
    have hh15 : H.HaltsIn x (tTail - 1) (15, rv) := H.haltsIn_mono (h15_lift.1.mpr hh18) htM_le
    have hsb15 : H.SpaceBoundedRun x S_tot (tTail - 1) (15, rv) :=
      H.spaceBoundedRun_mono_fuel_of_haltsIn (h15_lift.1.mpr hh18) (h15_lift.2.1.mpr hsb18) htM_le
    have hev15 : H.eval x (tTail - 1) (15, rv) = extendedConnLang F Z q :=
      (H.eval_eq_of_haltsIn (h15_lift.1.mpr hh18) htM_le).trans (h15_lift.2.2.trans hev18)
    have ht1 : tTail = (tTail - 1) + 1 := by omega
    rw [ht1]
    have hsu := H.step_univ (x := x) (t := tTail - 1) hst13
    refine ⟨hsu.1.mpr ⟨h14.1, hh15⟩, ?_, ?_⟩
    · unfold RuzzoATM.SpaceBoundedRun; rw [hst13]; exact ⟨hspv, h14.2.1, hsb15⟩
    · rw [hsu.2, Bool.and_eq_true, h14.2.2, hev15]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  have h6_h : H.HaltsIn x (4 * bitWidth n + 3 + tTail) (6, r6_regs) :=
    hgb'.1.mpr (fun v hv => (h13 v hv).1)
  have h6_s : H.SpaceBoundedRun x S_tot (4 * bitWidth n + 3 + tTail) (6, r6_regs) :=
    hgb'.2.1.mpr (fun v hv => (h13 v hv).2.1)
  have h6_e : H.eval x (4 * bitWidth n + 3 + tTail) (6, r6_regs) =
      decide (∃ i < n, extendedConnLang F Z (.gateKind n g (.input i)) = true ∧ x[i]? = some true) := by
    apply Bool.eq_iff_iff.mpr
    rw [hgb'.2.2, decide_eq_true_iff]
    constructor
    · rintro ⟨v, hv, hev⟩
      obtain ⟨hvn, hxv, hec⟩ := (h13 v hv).2.2.mp hev
      exact ⟨v, hvn, hec, hxv⟩
    · rintro ⟨i, hin, hec, hxi⟩
      exact ⟨i, lt_trans hin (lt_two_pow_bitWidth n), (h13 i (lt_trans hin (lt_two_pow_bitWidth n))).2.2.mpr
        ⟨hin, hxi, hec⟩⟩
  have hlift := (s0.trans sBW).lift (x := x) (t₂ := 4 * bitWidth n + 3 + tTail)
  have htot_le : 1 + tBW + (4 * bitWidth n + 3 + tTail) ≤ cT_tot * (bitWidth n) ^ k + dT_tot := by
    have hbw := bitWidth_le_pow hk n
    dsimp [tTail, cT_tot, dT_tot]; nlinarith
  exact ⟨H.haltsIn_mono (hlift.1.mpr h6_h) htot_le,
    H.spaceBoundedRun_mono_fuel_of_haltsIn (hlift.1.mpr h6_h) (hlift.2.1.mpr h6_s) htot_le,
    (H.eval_eq_of_haltsIn (hlift.1.mpr h6_h) htot_le).trans (hlift.2.2.trans h6_e)⟩

/-- Helper for constant-size (`cZ = 0`) `U_E^*` circuits: any circuit family with constant size
bound `∀ n, (F n).size ≤ S₀` and `IsUEStarUniform F (fun _ => S₀) T` lies in
`InATISP ((bitWidth n)^k) bitWidth`. -/
private theorem constSize_uEStar_to_atisp {F : CircuitFamily} {S₀ k : Nat} (hk : 1 ≤ k)
    (hS₀_pos : 0 < S₀)
    {T : Nat → Nat}
    (hsz : ∀ n, (F n).size ≤ S₀)
    (hT : ∃ a b, ∀ n, T n ≤ a * (bitWidth n) ^ k + b)
    (hU : IsUEStarUniform F (fun _ => S₀) T) :
    InATISP (fun n => (bitWidth n) ^ k) bitWidth (fun x => (F x.length).eval (wordToVec x)) := by
  let Z : Nat → Nat := fun _ => S₀
  have hZ : ∃ a b, ∀ n, logBound Z n ≤ a * bitWidth n + b :=
    ⟨1, bitWidth S₀ + 3, fun n => by unfold logBound Z; omega⟩
  have hFalse : InATISP (fun n => (bitWidth n) ^ k) bitWidth (fun _ => false) :=
    ⟨⟨1, [.reject]⟩, 0, 1, 0, 1, fun x => ⟨by simp [RuzzoATM.HaltsIn, RuzzoATM.stepNext, initWordCfg],
      by simp [RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, initWordCfg]; exact fun _ => Nat.two_pow_pos _,
      by simp [RuzzoATM.eval, RuzzoATM.stepNext, initWordCfg]⟩⟩
  have hAnyOr : ∀ {α : Type} (l : List α) (P : α → Word → Bool),
      (∀ a ∈ l, InATISP (fun n => (bitWidth n) ^ k) bitWidth (P a)) →
      InATISP (fun n => (bitWidth n) ^ k) bitWidth (fun x => l.any (fun a => P a x)) := by
    intro α l P hP
    induction l with
    | nil => simpa using hFalse
    | cons a l ih =>
      have h1 := hP a (by simp)
      have h2 := ih (fun b hb => hP b (by simp [hb]))
      simpa using inATISP_or h1 h2
  have hGK : ∀ (g : Nat) (gt : GateType),
      InATISP (fun n => (bitWidth n) ^ k) bitWidth
        (fun x => extendedConnLang F Z (.gateKind x.length g gt)) := fun g gt =>
    fixedECQuery_inATISP hk hZ hT hU (fun n => .gateKind n g gt)
      0 g 0 0 (encodeGateType gt).1 (encodeGateType gt).2 (fun _ => rfl)
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      ⟨bitWidth g + bitWidth (encodeGateType gt).2 + 3, fun n => by
        simp only [ECQuery.bitSize]; omega⟩
  have hEdge : ∀ (g : Nat) (d : Dir) (h : Nat),
      InATISP (fun n => (bitWidth n) ^ k) bitWidth
        (fun x => extendedConnLang F Z (.path x.length g [d] h)) := fun g d h =>
    fixedECQuery_inATISP hk hZ hT hU (fun n => .path n g [d] h)
      1 g (encodePath [d]) 1 h 0 (fun _ => rfl)
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      ⟨bitWidth g + bitWidth h + 4, fun n => by
        simp only [ECQuery.bitSize, List.length_singleton]; omega⟩
  have hEdge_iff : ∀ (n g : Nat) (d : Dir) (h : Nat),
      extendedConnLang F Z (.path n g [d] h) = decide ((F n).followDir g d = some h) := by
    intro n g d h
    simp only [extendedConnLang, List.length_singleton, RuzzoCircuit.followPath]
    have hbw : 1 ≤ bitWidth (Z n) := bitWidth_pos (Z n)
    simp only [hbw, true_and]
    cases hd : (F n).followDir g d with
    | none => simp
    | some g' =>
      have hg' : g' < (F n).size := ((F n).followDir_gt hd).2.2
      simp [hg']
  have hGate : ∀ (rem g : Nat), S₀ - g ≤ rem →
      InATISP (fun n => (bitWidth n) ^ k) bitWidth
        (fun x => (F x.length).evalGate (wordToVec x) g) := by
    intro rem
    induction rem with
    | zero =>
      intro g hg
      have hge : S₀ ≤ g := by omega
      have heq : (fun x : Word => (F x.length).evalGate (wordToVec x) g) = fun _ => false := by
        funext x; exact (F x.length).evalGate_of_ge (wordToVec x) (by have := hsz x.length; omega)
      rw [heq]; exact hFalse
    | succ rem ih =>
      intro g hg
      have hih : ∀ h, g < h → h < S₀ →
          InATISP (fun n => (bitWidth n) ^ k) bitWidth
            (fun x => (F x.length).evalGate (wordToVec x) h) :=
        fun h hgh _ => ih h (by omega)
      let children : List Nat := (List.range S₀).filter (fun h => decide (g < h))
      have hmem_ch : ∀ h, h ∈ children ↔ g < h ∧ h < S₀ := by
        intro h; simp [children, List.mem_range]; tauto
      let L_true : Word → Bool := fun x => extendedConnLang F Z (.gateKind x.length g .constTrue)
      let L_inp : Word → Bool := fun x =>
        decide (∃ i < x.length, extendedConnLang F Z (.gateKind x.length g (.input i)) = true ∧
          x[i]? = some true)
      let L_not : Word → Bool := fun x =>
        children.any (fun h =>
          extendedConnLang F Z (.gateKind x.length g .notGate) &&
          extendedConnLang F Z (.path x.length g [.left] h) &&
          !((F x.length).evalGate (wordToVec x) h))
      let L_and : Word → Bool := fun x =>
        children.any (fun h₁ => children.any (fun h₂ =>
          extendedConnLang F Z (.gateKind x.length g .andGate) &&
          extendedConnLang F Z (.path x.length g [.left] h₁) &&
          extendedConnLang F Z (.path x.length g [.right] h₂) &&
          (F x.length).evalGate (wordToVec x) h₁ &&
          (F x.length).evalGate (wordToVec x) h₂))
      let L_or : Word → Bool := fun x =>
        children.any (fun h₁ => children.any (fun h₂ =>
          extendedConnLang F Z (.gateKind x.length g .orGate) &&
          extendedConnLang F Z (.path x.length g [.left] h₁) &&
          extendedConnLang F Z (.path x.length g [.right] h₂) &&
          ((F x.length).evalGate (wordToVec x) h₁ ||
           (F x.length).evalGate (wordToVec x) h₂)))
      have hL_true : InATISP (fun n => (bitWidth n) ^ k) bitWidth L_true := hGK g .constTrue
      have hL_inp : InATISP (fun n => (bitWidth n) ^ k) bitWidth L_inp := inputLeaf_inATISP hk hZ hT hU g
      have hL_not : InATISP (fun n => (bitWidth n) ^ k) bitWidth L_not :=
        hAnyOr children _ (fun h hh => by
          obtain ⟨h1, h2⟩ := (hmem_ch h).mp hh
          exact inATISP_and (inATISP_and (hGK g .notGate) (hEdge g .left h)) (inATISP_not (hih h h1 h2)))
      have hL_and : InATISP (fun n => (bitWidth n) ^ k) bitWidth L_and :=
        hAnyOr children _ (fun h₁ hh₁ => hAnyOr children _ (fun h₂ hh₂ => by
          obtain ⟨h1a, h1b⟩ := (hmem_ch h₁).mp hh₁
          obtain ⟨h2a, h2b⟩ := (hmem_ch h₂).mp hh₂
          exact inATISP_and (inATISP_and (inATISP_and (inATISP_and (hGK g .andGate)
            (hEdge g .left h₁)) (hEdge g .right h₂)) (hih h₁ h1a h1b)) (hih h₂ h2a h2b)))
      have hL_or : InATISP (fun n => (bitWidth n) ^ k) bitWidth L_or :=
        hAnyOr children _ (fun h₁ hh₁ => hAnyOr children _ (fun h₂ hh₂ => by
          obtain ⟨h1a, h1b⟩ := (hmem_ch h₁).mp hh₁
          obtain ⟨h2a, h2b⟩ := (hmem_ch h₂).mp hh₂
          exact inATISP_and (inATISP_and (inATISP_and (hGK g .orGate)
            (hEdge g .left h₁)) (hEdge g .right h₂)) (inATISP_or (hih h₁ h1a h1b) (hih h₂ h2a h2b))))
      have hComb := inATISP_or (inATISP_or (inATISP_or (inATISP_or hL_true hL_inp) hL_not) hL_and) hL_or
      suffices heq : (fun x : Word => ((((L_true x || L_inp x) || L_not x) || L_and x) || L_or x)) =
          (fun x : Word => (F x.length).evalGate (wordToVec x) g) by
        rwa [heq] at hComb
      funext x
      let C := F x.length
      by_cases hgsz : g < C.size
      · have ha := C.acyclic g hgsz
        have hCsz : C.size ≤ S₀ := hsz x.length
        cases hknd : (C.gate g).kind with
        | constFalse =>
          rw [C.evalGate_constFalse (wordToVec x) hgsz hknd]
          simp [L_true, L_inp, L_not, L_and, L_or, extendedConnLang, C, hknd]
        | constTrue =>
          rw [C.evalGate_constTrue (wordToVec x) hgsz hknd]
          simp [L_true, extendedConnLang, C, hgsz, hknd]
        | input i =>
          rw [hknd] at ha
          rw [C.evalGate_input (wordToVec x) hgsz hknd ha]
          have ht : L_true x = false := by simp [L_true, extendedConnLang, C, hknd]
          have hn : L_not x = false := by simp [L_not, extendedConnLang, C, hknd]
          have hand : L_and x = false := by simp [L_and, extendedConnLang, C, hknd]
          have hor : L_or x = false := by simp [L_or, extendedConnLang, C, hknd]
          rw [ht, hn, hand, hor]; simp only [Bool.false_or, Bool.or_false]
          apply Bool.eq_iff_iff.mpr
          simp only [L_inp, decide_eq_true_iff, extendedConnLang, C, hgsz, hknd, true_and,
            GateType.input.injEq, wordToVec]
          constructor
          · rintro ⟨j, hjn, rfl, hxj⟩; rw [List.getElem?_eq_getElem hjn] at hxj; exact Option.some.inj hxj
          · intro hx; exact ⟨i, ha, rfl, by rw [List.getElem?_eq_getElem ha, hx]⟩
        | notGate =>
          rw [hknd] at ha
          rw [C.evalGate_not (wordToVec x) hgsz hknd]
          have ht : L_true x = false := by simp [L_true, extendedConnLang, C, hknd]
          have hi : L_inp x = false := by simp [L_inp, extendedConnLang, C, hknd]
          have hand : L_and x = false := by simp [L_and, extendedConnLang, C, hknd]
          have hor : L_or x = false := by simp [L_or, extendedConnLang, C, hknd]
          rw [ht, hi, hand, hor]; simp only [Bool.false_or, Bool.or_false]
          apply Bool.eq_iff_iff.mpr
          have hfd_eq : ∀ h, C.followDir g .left = some h ↔ (C.gate g).left = h := fun h => by
            unfold RuzzoCircuit.followDir; simp [hgsz, hknd]
          dsimp only [L_not]
          simp only [List.any_eq_true, Bool.and_eq_true, hEdge_iff]
          simp only [extendedConnLang, decide_eq_true_iff]
          constructor
          · rintro ⟨h, _, ⟨_, hfd⟩, hev⟩; rw [(hfd_eq h).mp hfd]; exact hev
          · intro hev
            exact ⟨(C.gate g).left, (hmem_ch _).mpr ⟨ha.1, lt_of_lt_of_le ha.2 hCsz⟩,
              ⟨⟨hgsz, hknd⟩, (hfd_eq _).mpr rfl⟩, hev⟩
        | andGate =>
          rw [hknd] at ha
          rw [C.evalGate_and (wordToVec x) hgsz hknd]
          have ht : L_true x = false := by simp [L_true, extendedConnLang, C, hknd]
          have hi : L_inp x = false := by simp [L_inp, extendedConnLang, C, hknd]
          have hn : L_not x = false := by simp [L_not, extendedConnLang, C, hknd]
          have hor : L_or x = false := by simp [L_or, extendedConnLang, C, hknd]
          rw [ht, hi, hn, hor]; simp only [Bool.false_or, Bool.or_false]
          apply Bool.eq_iff_iff.mpr
          have hfdL : ∀ h, C.followDir g .left = some h ↔ (C.gate g).left = h := fun h => by
            unfold RuzzoCircuit.followDir; simp [hgsz, hknd]
          have hfdR : ∀ h, C.followDir g .right = some h ↔ (C.gate g).right = h := fun h => by
            unfold RuzzoCircuit.followDir; simp [hgsz, hknd]
          dsimp only [L_and]
          simp only [List.any_eq_true, Bool.and_eq_true, hEdge_iff]
          simp only [extendedConnLang, decide_eq_true_iff]
          constructor
          · rintro ⟨h₁, _, h₂, _, ⟨⟨⟨_, h1⟩, h2⟩, hev1⟩, hev2⟩
            rw [(hfdL h₁).mp h1, (hfdR h₂).mp h2]; exact ⟨hev1, hev2⟩
          · rintro ⟨hev1, hev2⟩
            exact ⟨(C.gate g).left, (hmem_ch _).mpr ⟨ha.1, lt_of_lt_of_le ha.2.1 hCsz⟩,
              (C.gate g).right, (hmem_ch _).mpr ⟨ha.2.2.1, lt_of_lt_of_le ha.2.2.2 hCsz⟩,
              ⟨⟨⟨⟨hgsz, hknd⟩, (hfdL _).mpr rfl⟩, (hfdR _).mpr rfl⟩, hev1⟩, hev2⟩
        | orGate =>
          rw [hknd] at ha
          rw [C.evalGate_or (wordToVec x) hgsz hknd]
          have ht : L_true x = false := by simp [L_true, extendedConnLang, C, hknd]
          have hi : L_inp x = false := by simp [L_inp, extendedConnLang, C, hknd]
          have hn : L_not x = false := by simp [L_not, extendedConnLang, C, hknd]
          have hand : L_and x = false := by simp [L_and, extendedConnLang, C, hknd]
          rw [ht, hi, hn, hand]; simp only [Bool.false_or]
          apply Bool.eq_iff_iff.mpr
          have hfdL : ∀ h, C.followDir g .left = some h ↔ (C.gate g).left = h := fun h => by
            unfold RuzzoCircuit.followDir; simp [hgsz, hknd]
          have hfdR : ∀ h, C.followDir g .right = some h ↔ (C.gate g).right = h := fun h => by
            unfold RuzzoCircuit.followDir; simp [hgsz, hknd]
          dsimp only [L_or]
          simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, hEdge_iff]
          simp only [extendedConnLang, decide_eq_true_iff]
          constructor
          · rintro ⟨h₁, _, h₂, _, ⟨⟨_, h1⟩, h2⟩, hev⟩
            rw [(hfdL h₁).mp h1, (hfdR h₂).mp h2]; exact hev
          · intro hev
            exact ⟨(C.gate g).left, (hmem_ch _).mpr ⟨ha.1, lt_of_lt_of_le ha.2.1 hCsz⟩,
              (C.gate g).right, (hmem_ch _).mpr ⟨ha.2.2.1, lt_of_lt_of_le ha.2.2.2 hCsz⟩,
              ⟨⟨⟨hgsz, hknd⟩, (hfdL _).mpr rfl⟩, (hfdR _).mpr rfl⟩, hev⟩
      · rw [C.evalGate_of_ge (wordToVec x) hgsz]
        simp [L_true, L_inp, L_not, L_and, L_or, extendedConnLang, C, hgsz]
  exact hGate S₀ 0 (by omega)

/-- **`U_E^*-NC^k ⊆ ATISP((log n)^k, log n)` for every `k ≥ 1`.** -/
theorem uniform_nck_uEStar_subset_atisp {k : Nat} (hk : 1 ≤ k) {L : Word → Bool}
    (h : InUniformNCk .uEStar k L) :
    InATISP (fun n => (bitWidth n) ^ k) bitWidth L := by
  obtain ⟨cZ, dZ, cT, dT, F, hev, hsz, hdp, hUEStar⟩ := h
  by_cases hcZ : cZ = 0
  · subst hcZ
    have hfun : (fun x : Word => (F x.length).eval (wordToVec x)) = L := funext hev
    rw [← hfun]
    have hU' : IsUEStarUniform F (fun _ => 2 ^ dZ) (fun n => cT * (bitWidth n) ^ k + dT) := by
      change IsUEStarUniform F (fun n => 2 ^ (0 * bitWidth n + dZ)) (fun n => cT * (bitWidth n) ^ k + dT) at hUEStar
      simpa using hUEStar
    exact constSize_uEStar_to_atisp hk (Nat.two_pow_pos dZ) (by simpa using hsz)
      ⟨cT, dT, fun _ => le_refl _⟩ hU'
  · let Z : Nat → Nat := fun n => 2 ^ (cZ * bitWidth n + dZ)
    let T₁ : Nat → Nat := fun n => (cT + 1) * (bitWidth n) ^ k + dT
    have hT_le_T₁ : ∀ n, cT * (bitWidth n) ^ k + dT ≤ T₁ n := fun n =>
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    have hUEStar₁ : IsUEStarUniform F Z T₁ :=
      isUEStarUniform_mono_time ⟨1, 0, fun n => by have := hT_le_T₁ n; omega⟩ hUEStar
    have hbw_le_T₁ : ∀ n, bitWidth n ≤ 1 * T₁ n + 0 := fun n => by
      dsimp [T₁]
      have h1 := bitWidth_le_pow hk n
      have h2 : (bitWidth n) ^ k ≤ (cT + 1) * (bitWidth n) ^ k := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hbw_le_logZ : ∀ n, bitWidth n ≤ 1 * logBound Z n + 0 := fun n => by
      have := bitWidth_le_logBound Z n; omega
    have hpow_le_T₁ : ∀ n, (bitWidth n) ^ k ≤ 1 * T₁ n + 0 := fun n => by
      dsimp [T₁]
      have h2 : (bitWidth n) ^ k ≤ (cT + 1) * (bitWidth n) ^ k := Nat.le_mul_of_pos_left _ (by omega)
      omega
    let B_step : Nat → Nat := fun n => bitWidth n
    let G : Nat → Nat := fun n => (cZ + 1) * bitWidth n + (dZ + 4)
    have subB : BoundSubroutine T₁ (logBound Z) B_step :=
      let s := BoundSubroutine.monoBounds (linLogSubroutine 1 0) hbw_le_T₁ hbw_le_logZ
      { numRegs := s.numRegs, numRegs_pos := s.numRegs_pos, prog := s.prog, prog_pos := s.prog_pos,
        isDet := s.isDet, noInputReads := s.noInputReads, cT := s.cT, dT := s.dT, cS := s.cS, dS := s.dS,
        runs := fun n S' regs hS' hsp => by
          obtain ⟨t, r', ht, hr, hsp', hd⟩ := s.runs n S' regs hS' hsp
          exact ⟨t, r', ht, by simpa [B_step] using hr, hsp', hd⟩ }
    have subG : BoundSubroutine T₁ (logBound Z) G :=
      BoundSubroutine.monoBounds (linLogSubroutine (cZ + 1) (dZ + 4)) hbw_le_T₁ hbw_le_logZ
    have subT : BoundSubroutine T₁ (logBound Z) T₁ :=
      BoundSubroutine.monoBounds (polyLogSubroutine k (cT + 1) dT) hpow_le_T₁ hbw_le_logZ
    have hAt := ruzzo81_uniform_circuit_to_atm hsz (fun n => le_trans (hdp n) (hT_le_T₁ n))
      hUEStar₁ subB subG subT
      (fun n => ⟨bitWidth_pos n, by
        dsimp [Z, B_step]; rw [bitWidth_two_pow]
        have : bitWidth n ≤ cZ * bitWidth n := Nat.le_mul_of_pos_left _ (by omega)
        omega⟩)
      (fun n => logBound_pow2_lin_le cZ dZ n)
      ⟨cZ + 1, dZ + 4, fun _ => le_refl _⟩
      ⟨cZ + 1, dZ + 4, fun n => by have := bitWidth_le_logBound Z n; dsimp [G]; nlinarith⟩
      ⟨1, 0, fun _ => by omega⟩
      ⟨k, bitWidth ((cT + 1) + dT + 1), fun n => by
        have h1 := bitWidth_poly_le k (cT + 1) dT (bitWidth n)
        have h2 : bitWidth (bitWidth n) ≤ bitWidth n := bitWidth_bitWidth_le n
        have h3 := bitWidth_le_logBound Z n
        have h4 : k * bitWidth (bitWidth n) ≤ k * logBound Z n :=
          Nat.mul_le_mul_left k (le_trans h2 h3)
        dsimp only [T₁, Z] at h4 ⊢; omega⟩
      ⟨cZ + 1, dZ + 4, fun n => by
        have h1 := logBound_pow2_lin_le cZ dZ n; have h2 := hbw_le_T₁ n; nlinarith⟩
    have hfun : (fun x : Word => (F x.length).eval (wordToVec x)) = L := funext hev
    rw [hfun] at hAt
    exact inATISP_mono ⟨cT + 1, dT, fun _ => le_refl _⟩
      ⟨cZ + 1, dZ + 4, fun n => logBound_pow2_lin_le cZ dZ n⟩ hAt

/-- **`U_E-NC^k ⊆ U_D-NC^k` for every `k`.** -/
theorem uniform_nck_uE_subset_uD {k : Nat} {L : Word → Bool}
    (h : InUniformNCk .uE k L) : InUniformNCk .uD k L := by
  obtain ⟨cZ, dZ, cT, dT, F, hev, hsz, hdp, hUE⟩ := h
  exact ⟨cZ, dZ, cT, dT, F, hev, hsz, hdp, isUDUniform_of_isUEUniform hUE⟩

/-- **`U_E-NC^k ⊆ U_BC-NC^k` for every `k`.** -/
theorem uniform_nck_uE_subset_uBC {k : Nat} {L : Word → Bool}
    (h : InUniformNCk .uE k L) : InUniformNCk .uBC k L := by
  obtain ⟨cZ, dZ, cT, dT, F, hev, hsz, hdp, hUE⟩ := h
  exact ⟨cZ, dZ, cT, dT, F, hev, hsz, hdp, isUBCUniform_of_isUEUniform hUE⟩

/-- **`U_E-NC^k ⊆ U_E^*-NC^k` for every `k ≥ 1`.** -/
theorem uniform_nck_uE_subset_uEStar {k : Nat} (hk : 1 ≤ k) {L : Word → Bool}
    (h : InUniformNCk .uE k L) : InUniformNCk .uEStar k L := by
  obtain ⟨cZ, dZ, cT, dT, F, hev, hsz, hdp, hUE⟩ := h
  let T₁ : Nat → Nat := fun n => (cT + 1) * (bitWidth n) ^ k + dT
  have hLog : ∃ a b, ∀ n, logBound (fun m => 2 ^ (cZ * bitWidth m + dZ)) n ≤ a * T₁ n + b :=
    ⟨cZ + 1, dZ + 4, fun n => by
      have h1 := logBound_pow2_lin_le cZ dZ n
      have h2 := bitWidth_le_pow hk n
      have h3 : (bitWidth n) ^ k ≤ (cT + 1) * (bitWidth n) ^ k := Nat.le_mul_of_pos_left _ (by omega)
      dsimp [T₁]; nlinarith⟩
  exact ⟨cZ, dZ, cT + 1, dT, F, hev, hsz, fun n =>
    le_trans (hdp n) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _),
    isUEStarUniform_of_isUEUniform hLog hUE⟩

/-- Helper: linear bound on `atmTotalBits M kT S n` whenever `kT` and `S` are `O(bitWidth n)`. -/
private theorem atmTotalBits_lin_le (M : RuzzoATM) (kT S : Nat → Nat) (cK dK cS dS : Nat)
    (hkT : ∀ n, kT n ≤ cK * bitWidth n + dK) (hS : ∀ n, S n ≤ cS * bitWidth n + dS) :
    ∃ cZ dZ, ∀ n, atmTotalBits M kT S n ≤ cZ * bitWidth n + dZ := by
  let a0 := cS + 1
  let b0 := dS + M.constBound + 2
  let cW := 3 * a0 + 2 * cK
  let dW := 3 * b0 + 2 * dK + 2 * atmQBits M + 6
  refine ⟨cK + M.numRegs * cW, dK + M.numRegs * dW + atmQBits M + 1, fun n => ?_⟩
  have hS0 : atmS0 M S n ≤ a0 * bitWidth n + b0 := by
    unfold atmS0; have := hS n; dsimp [a0, b0]; nlinarith
  have hB : atmBlockPeriod M kT S n ≤ 2 * (atmS0 M S n + kT n + atmQBits M + 3) := by
    unfold atmBlockPeriod atmKB
    have := two_pow_bitWidth_le (atmS0 M S n + kT n + atmQBits M + 2)
    omega
  have hW : atmSlotWidth M kT S n ≤ cW * bitWidth n + dW := by
    unfold atmSlotWidth; have := hkT n; dsimp [cW, dW]; nlinarith
  have hRW : M.numRegs * atmSlotWidth M kT S n ≤ M.numRegs * cW * bitWidth n + M.numRegs * dW := by
    have := Nat.mul_le_mul_left M.numRegs hW
    rw [Nat.mul_add, ← Nat.mul_assoc] at this; exact this
  unfold atmTotalBits atmCfgBits
  have := hkT n
  have hdist : (cK + M.numRegs * cW) * bitWidth n = cK * bitWidth n + M.numRegs * cW * bitWidth n := by ring
  omega

/-- **`ALOGTIME ⊆ U_E-NC¹` (and hence `U_D-NC¹`, `U_BC-NC¹`, `U_E^*-NC¹`).** -/
theorem alogtime_subset_uniform_nc1_uE {L : Word → Bool} (h : InALOGTIME L) :
    InUniformNCk .uE 1 L := by
  obtain ⟨M, cT, dT, cS, dS, hdec⟩ := h
  let M' := padPosRegs M
  have hR_pos : 0 < M'.numRegs := padPosRegs_pos M
  let kT : Nat → Nat := fun n => 1 * bitWidth (bitWidth n) + bitWidth (cT + dT + 2)
  let C_d : Nat := 4 * 2 ^ bitWidth (cT + dT + 2)
  have hkT_lo : ∀ n, cT * bitWidth n + dT + 1 < 2 ^ kT n := fun n => by
    dsimp [kT]; rw [Nat.one_mul, Nat.pow_add]
    have h1 : bitWidth n < 2 ^ bitWidth (bitWidth n) := lt_two_pow_bitWidth (bitWidth n)
    have h2 : cT + dT + 2 < 2 ^ bitWidth (cT + dT + 2) := lt_two_pow_bitWidth (cT + dT + 2)
    have h3 : 1 ≤ bitWidth n := bitWidth_pos n
    nlinarith
  have hkT_hi : ∀ n, 2 ^ kT n ≤ C_d * bitWidth n := fun n => by
    dsimp [kT, C_d]; rw [Nat.one_mul, Nat.pow_add]
    have h1 : 2 ^ bitWidth (bitWidth n) ≤ 4 * bitWidth n := by
      have := two_pow_bitWidth_le (bitWidth n); have := bitWidth_pos n; omega
    have h2 := Nat.mul_le_mul_right (2 ^ bitWidth (cT + dT + 2)) h1
    nlinarith
  let S_pad : Nat → Nat := fun n => (cS + C_d + 1) * bitWidth n + dS
  have hdec_pad : M.DecidesIn (fun n => cT * bitWidth n + dT) S_pad L := by
    intro x
    obtain ⟨hh, hsb, hev⟩ := hdec x
    exact ⟨hh, M.spaceBoundedRun_mono_space hsb (by
      dsimp [S_pad]; have : cS * bitWidth x.length ≤ (cS + C_d + 1) * bitWidth x.length :=
        Nat.mul_le_mul_right _ (by omega); omega), hev⟩
  have hkT_lin : ∀ n, kT n ≤ 1 * bitWidth n + bitWidth (cT + dT + 2) := fun n => by
    dsimp [kT]; have := bitWidth_bitWidth_le n; omega
  obtain ⟨cZ, dZ, hTB⟩ := atmTotalBits_lin_le M' kT S_pad 1 (bitWidth (cT + dT + 2))
    (cS + C_d + 1) dS hkT_lin (fun _ => le_refl _)
  let Z := atmCircuitSize M' kT S_pad
  let F := atmCircuitFamily M' kT S_pad
  have hbw_le_log : ∀ n, bitWidth n ≤ 1 * logBound Z n + 0 := fun n => by
    have := bitWidth_le_logBound Z n; omega
  have subT : BoundSubroutine (logBound Z) (logBound Z) kT :=
    BoundSubroutine.monoBounds (linLogLogSubroutine 1 (bitWidth (cT + dT + 2))) hbw_le_log hbw_le_log
  have subS : BoundSubroutine (logBound Z) (logBound Z) S_pad :=
    BoundSubroutine.monoBounds (linLogSubroutine (cS + C_d + 1) dS) hbw_le_log hbw_le_log
  have hLog : ∃ a b, ∀ n, logBound Z n ≤ a * bitWidth n + b :=
    ⟨cZ + 1, dZ + 4, fun n => by
      have h1 : Z n ≤ 2 ^ (cZ * bitWidth n + dZ) := Nat.pow_le_pow_right (by omega) (hTB n)
      have h2 : logBound Z n ≤ logBound (fun m => 2 ^ (cZ * bitWidth m + dZ)) n := by
        unfold logBound
        exact max_le (le_max_left _ _) (le_trans (max_le (le_max_left _ _)
          (le_trans (bitWidth_mono h1) (le_max_right _ _))) (le_max_right _ _))
      exact le_trans h2 (logBound_pow2_lin_le cZ dZ n)⟩
  obtain ⟨hev, hsz, hdp, hUE, _, _, _⟩ :=
    ruzzo81_atm_to_uniform_circuit hdec_pad hkT_lo subT subS hLog
  have hZ_le : ∀ n, Z n ≤ 2 ^ (cZ * bitWidth n + dZ) := fun n => Nat.pow_le_pow_right (by omega) (hTB n)
  have hGD_le : ∀ n g, g < (F n).size → (F n).gateDepth g ≤ bitWidth (Z n) := fun n g hg => by
    have h1 := atmCircuit_gateDepth_le M' kT S_pad n g hg
    have h2 := hkT_hi n
    have h3 : S_pad n ≤ atmTotalBits M' kT S_pad n := by
      have hR1 : atmSlotWidth M' kT S_pad n ≤ M'.numRegs * atmSlotWidth M' kT S_pad n :=
        Nat.le_mul_of_pos_left _ hR_pos
      have hS1 : S_pad n ≤ atmSlotWidth M' kT S_pad n := by unfold atmSlotWidth atmS0; omega
      unfold atmTotalBits atmCfgBits; omega
    have h4 : bitWidth (Z n) = atmTotalBits M' kT S_pad n + 1 := bitWidth_two_pow _
    have hS_ge : C_d * bitWidth n ≤ S_pad n := by
      dsimp [S_pad]; have : C_d * bitWidth n ≤ (cS + C_d + 1) * bitWidth n := Nat.mul_le_mul_right _ (by omega); omega
    dsimp only [F, atmCircuitFamily]; omega
  exact ⟨cZ, dZ, C_d, 0, F, hev, fun n => (hsz n).symm ▸ hZ_le n,
    fun n => by
      change (F n).depth ≤ C_d * (bitWidth n) ^ 1 + 0
      rw [Nat.pow_one, Nat.add_zero]; exact le_trans (hdp n) (by have := hkT_hi n; omega),
    isUEUniform_mono_size_of_gateDepth_le hZ_le hGD_le hUE⟩

/-- **`ATISP((log n)^k, log n) ⊆ U_D-NC^k` for every `k ≥ 1`, witnessed by a circuit family that is
also `U_E`-uniform at its canonical polynomial size `atmCircuitSize ≤ 2^{O(log n)}`.** -/
theorem atisp_polylog_subset_uniform_nck_uD {k : Nat} (hk : 1 ≤ k) {L : Word → Bool}
    (h : InATISP (fun n => (bitWidth n) ^ k) bitWidth L) :
    InUniformNCk .uD k L ∧
    ∃ (F : CircuitFamily) (cZ dZ cT dT : Nat),
      (∀ x : Word, (F x.length).eval (wordToVec x) = L x) ∧
      (∀ n, (F n).size ≤ 2 ^ (cZ * bitWidth n + dZ)) ∧
      (∀ n, (F n).depth ≤ cT * (bitWidth n) ^ k + dT) ∧
      IsUEUniform F (fun n => (F n).size) := by
  obtain ⟨M, cT, dT, cS, dS, hdec⟩ := h
  let M' := padPosRegs M
  let kT : Nat → Nat := fun n => k * bitWidth (bitWidth n) + bitWidth (cT + dT + 2)
  let S_M : Nat → Nat := fun n => cS * bitWidth n + dS
  have hkT_lo : ∀ n, cT * (bitWidth n) ^ k + dT + 1 < 2 ^ kT n := fun n => by
    dsimp [kT]; rw [Nat.pow_add, Nat.mul_comm k _, Nat.pow_mul]
    have h1 : (bitWidth n) ^ k ≤ (2 ^ bitWidth (bitWidth n)) ^ k :=
      Nat.pow_le_pow_left (le_of_lt (lt_two_pow_bitWidth (bitWidth n))) k
    have h2 : cT + dT + 2 < 2 ^ bitWidth (cT + dT + 2) := lt_two_pow_bitWidth (cT + dT + 2)
    have h3 : 1 ≤ (bitWidth n) ^ k := Nat.one_le_pow k _ (bitWidth_pos n)
    nlinarith
  have hkT_hi : ∀ n, 2 ^ kT n ≤ 4 ^ k * 2 ^ bitWidth (cT + dT + 2) * (bitWidth n) ^ k := fun n => by
    dsimp [kT]; rw [Nat.pow_add, Nat.mul_comm k _, Nat.pow_mul]
    have h1 : 2 ^ bitWidth (bitWidth n) ≤ 4 * bitWidth n := by
      have := two_pow_bitWidth_le (bitWidth n); have := bitWidth_pos n; omega
    have h2 : (2 ^ bitWidth (bitWidth n)) ^ k ≤ (4 * bitWidth n) ^ k := Nat.pow_le_pow_left h1 k
    rw [Nat.mul_pow] at h2
    have h3 := Nat.mul_le_mul_right (2 ^ bitWidth (cT + dT + 2)) h2
    nlinarith
  have hkT_lin : ∀ n, kT n ≤ k * bitWidth n + bitWidth (cT + dT + 2) := fun n => by
    dsimp [kT]; have := bitWidth_bitWidth_le n
    exact Nat.add_le_add_right (Nat.mul_le_mul_left k this) _
  obtain ⟨cZ, dZ, hTB⟩ := atmTotalBits_lin_le M' kT S_M k (bitWidth (cT + dT + 2)) cS dS hkT_lin
    (fun _ => le_refl _)
  let Z := atmCircuitSize M' kT S_M
  let F := atmCircuitFamily M' kT S_M
  have hbw_le_log : ∀ n, bitWidth n ≤ 1 * logBound Z n + 0 := fun n => by
    have := bitWidth_le_logBound Z n; omega
  have subT : BoundSubroutine (logBound Z) (logBound Z) kT :=
    BoundSubroutine.monoBounds (linLogLogSubroutine k (bitWidth (cT + dT + 2))) hbw_le_log hbw_le_log
  have subS : BoundSubroutine (logBound Z) (logBound Z) S_M :=
    BoundSubroutine.monoBounds (linLogSubroutine cS dS) hbw_le_log hbw_le_log
  have hLog : ∃ a b, ∀ n, logBound Z n ≤ a * (bitWidth n) ^ k + b :=
    ⟨cZ + 1, dZ + 4, fun n => by
      have h1 : Z n ≤ 2 ^ (cZ * bitWidth n + dZ) := Nat.pow_le_pow_right (by omega) (hTB n)
      have h2 : logBound Z n ≤ logBound (fun m => 2 ^ (cZ * bitWidth m + dZ)) n := by
        unfold logBound
        exact max_le (le_max_left _ _) (le_trans (max_le (le_max_left _ _)
          (le_trans (bitWidth_mono h1) (le_max_right _ _))) (le_max_right _ _))
      have h3 := logBound_pow2_lin_le cZ dZ n
      have h4 := bitWidth_le_pow hk n
      nlinarith⟩
  obtain ⟨hev, hsz, hdp, hUE, hUD, _, _⟩ :=
    ruzzo81_atm_to_uniform_circuit hdec hkT_lo subT subS hLog
  have hZ_le : ∀ n, Z n ≤ 2 ^ (cZ * bitWidth n + dZ) := fun n => Nat.pow_le_pow_right (by omega) (hTB n)
  let cT' := 4 ^ k * 2 ^ bitWidth (cT + dT + 2)
  have hdp' : ∀ n, (F n).depth ≤ cT' * (bitWidth n) ^ k + 0 := fun n => by
    have h1 := hdp n; have h2 := hkT_hi n; dsimp [F, M', S_M, cT'] at h1 ⊢; omega
  have hsz_eq : (fun n => (F n).size) = Z := funext hsz
  refine ⟨⟨cZ, dZ, cT', 0, F, hev, fun n => (hsz n).symm ▸ hZ_le n, hdp',
    isUDUniform_mono_size hZ_le hUD⟩,
    F, cZ, dZ, cT', 0, hev, fun n => (hsz n).symm ▸ hZ_le n, hdp', hsz_eq.symm ▸ hUE⟩

/-- **`U_D-NC^k ⊆ U_E^*-NC^k` for every `k ≥ 2` (Ruzzo 1981 Uniformity Collapse).** -/
theorem uniform_nck_uD_subset_uEStar {k : Nat} (hk : 2 ≤ k) {L : Word → Bool}
    (h : InUniformNCk .uD k L) : InUniformNCk .uEStar k L := by
  obtain ⟨cZ, dZ, cT, dT, F, hev, hsz, hdp, hUD⟩ := h
  let Z : Nat → Nat := fun n => 2 ^ (cZ * bitWidth n + dZ)
  let T₁ : Nat → Nat := fun n => (cT + 1) * (bitWidth n) ^ k + dT
  have hbw2_le_pow : ∀ n, bitWidth n * bitWidth n ≤ (bitWidth n) ^ k := fun n => by
    calc bitWidth n * bitWidth n = (bitWidth n) ^ 2 := by ring
      _ ≤ (bitWidth n) ^ k := Nat.pow_le_pow_right (bitWidth_pos n) hk
  have hbw_le_T₁ : ∀ n, bitWidth n ≤ 1 * T₁ n + 0 := fun n => by
    have h1 := bitWidth_le_pow (by omega : 1 ≤ k) n
    have h2 : (bitWidth n) ^ k ≤ (cT + 1) * (bitWidth n) ^ k := Nat.le_mul_of_pos_left _ (by omega)
    dsimp [T₁]; omega
  have hbw_le_log : ∀ n, bitWidth n ≤ 1 * logBound Z n + 0 := fun n => by
    have := bitWidth_le_logBound Z n; omega
  have subBZ : BoundSubroutine T₁ (logBound Z) (fun n => bitWidth (Z n)) :=
    let s := BoundSubroutine.monoBounds (linLogSubroutine cZ (dZ + 1)) hbw_le_T₁ hbw_le_log
    { numRegs := s.numRegs, numRegs_pos := s.numRegs_pos, prog := s.prog, prog_pos := s.prog_pos,
      isDet := s.isDet, noInputReads := s.noInputReads, cT := s.cT, dT := s.dT, cS := s.cS, dS := s.dS,
      runs := fun n S' regs hS' hsp => by
        obtain ⟨t, r', ht, hr, hsp', hd⟩ := s.runs n S' regs hS' hsp
        exact ⟨t, r', ht, by dsimp [Z]; rw [bitWidth_two_pow]; simpa [Nat.add_assoc] using hr, hsp', hd⟩ }
  let G : Nat → Nat := fun n => (cZ + 1) * bitWidth n + (dZ + 4)
  have subG : BoundSubroutine T₁ (logBound Z) G :=
    BoundSubroutine.monoBounds (linLogSubroutine (cZ + 1) (dZ + 4)) hbw_le_T₁ hbw_le_log
  have hLogSq : ∃ a b, ∀ n, logBound Z n * logBound Z n ≤ a * T₁ n + b := by
    let A := (cZ + 1) + (dZ + 4)
    refine ⟨A * A, 0, fun n => ?_⟩
    have h1 : logBound Z n ≤ A * bitWidth n := by
      have hL := logBound_pow2_lin_le cZ dZ n
      have hpos := bitWidth_pos n
      dsimp [A]; nlinarith
    have h2 : logBound Z n * logBound Z n ≤ A * A * (bitWidth n * bitWidth n) := by nlinarith
    have h3 := hbw2_le_pow n
    have h4 : (bitWidth n) ^ k ≤ T₁ n := by
      dsimp [T₁]
      have : (bitWidth n) ^ k ≤ (cT + 1) * (bitWidth n) ^ k := Nat.le_mul_of_pos_left _ (by omega)
      omega
    nlinarith
  have hCol := ruzzo81_uniformity_collapse_for_log_sq hsz subBZ subG
    (fun n => logBound_pow2_lin_le cZ dZ n)
    ⟨cZ + 1, dZ + 4, fun n => by have := bitWidth_le_logBound Z n; dsimp [G]; nlinarith⟩
    hLogSq
  exact ⟨cZ, dZ, cT + 1, dT, F, hev, hsz, fun n =>
    le_trans (hdp n) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _),
    hCol.2.1 hUD⟩

/-- **Ruzzo (1981) `NC¹` Characterization (`U_E-NC¹ = U_E^*-NC¹ = ALOGTIME` and `U_E-NC¹ ⊆ U_D-NC¹`).** -/
theorem ruzzo81_uniform_nc1_eq_alogtime (L : Word → Bool) :
    (InUniformNCk .uE 1 L ↔ InALOGTIME L) ∧
    (InUniformNCk .uEStar 1 L ↔ InALOGTIME L) ∧
    (InUniformNCk .uE 1 L → InUniformNCk .uD 1 L) := by
  have h1 : InUniformNCk .uEStar 1 L → InALOGTIME L := fun h => by
    simpa [InALOGTIME] using uniform_nck_uEStar_subset_atisp (le_refl 1) h
  have h2 : InALOGTIME L → InUniformNCk .uE 1 L := alogtime_subset_uniform_nc1_uE
  have h3 : InUniformNCk .uE 1 L → InUniformNCk .uEStar 1 L := uniform_nck_uE_subset_uEStar (le_refl 1)
  exact ⟨⟨fun h => h1 (h3 h), h2⟩, ⟨h1, fun h => h3 (h2 h)⟩, uniform_nck_uE_subset_uD⟩

/-- **Ruzzo (1981) `NC^k` Characterization (`k ≥ 2`):**
`U_D-NC^k = U_E^*-NC^k = ATISP((log n)^k, log n)` and `U_E-NC^k ⊆ U_D-NC^k`. -/
theorem ruzzo81_uniform_nc_k_eq_atisp {k : Nat} (hk : 2 ≤ k) (L : Word → Bool) :
    (InUniformNCk .uD k L ↔ InATISP (fun n => (bitWidth n) ^ k) bitWidth L) ∧
    (InUniformNCk .uEStar k L ↔ InATISP (fun n => (bitWidth n) ^ k) bitWidth L) ∧
    (InUniformNCk .uE k L → InUniformNCk .uD k L) := by
  have hD_to_E : InUniformNCk .uD k L → InUniformNCk .uEStar k L := uniform_nck_uD_subset_uEStar hk
  have hE_to_A : InUniformNCk .uEStar k L → InATISP (fun n => (bitWidth n) ^ k) bitWidth L :=
    uniform_nck_uEStar_subset_atisp (by omega)
  have hA_to_D : InATISP (fun n => (bitWidth n) ^ k) bitWidth L → InUniformNCk .uD k L :=
    fun h => (atisp_polylog_subset_uniform_nck_uD (by omega) h).1
  exact ⟨⟨fun h => hE_to_A (hD_to_E h), hA_to_D⟩,
    ⟨hE_to_A, fun h => hD_to_E (hA_to_D h)⟩, uniform_nck_uE_subset_uD⟩

/-- **Ruzzo (1981) Uniformity Collapse (`k ≥ 2`):**
`U_D-NC^k ↔ U_E^*-NC^k` and `U_E-NC^k → U_D-NC^k`. -/
theorem ruzzo81_uniform_nck_collapse {k : Nat} (hk : 2 ≤ k) (L : Word → Bool) :
    (InUniformNCk .uD k L ↔ InUniformNCk .uEStar k L) ∧
    (InUniformNCk .uE k L → InUniformNCk .uD k L) := by
  obtain ⟨hD, hE, hUD⟩ := ruzzo81_uniform_nc_k_eq_atisp hk L
  exact ⟨hD.trans hE.symm, hUD⟩

/-- Monotonicity of `InUniformNCk` in depth exponent `k` for `U_E`, `U_D`, `U_BC`, and `U_E^*`. -/
theorem uniform_nck_mono {u : UniformityKind} {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {L : Word → Bool}
    (h : InUniformNCk u k₁ L) : InUniformNCk u k₂ L := by
  obtain ⟨cZ, dZ, cT, dT, F, hev, hsz, hdp, hU⟩ := h
  have hpow : ∀ n, (bitWidth n) ^ k₁ ≤ (bitWidth n) ^ k₂ :=
    fun n => Nat.pow_le_pow_right (bitWidth_pos n) hk
  have hT_le : ∀ n, cT * (bitWidth n) ^ k₁ + dT ≤ cT * (bitWidth n) ^ k₂ + dT :=
    fun n => Nat.add_le_add_right (Nat.mul_le_mul_left cT (hpow n)) dT
  refine ⟨cZ, dZ, cT, dT, F, hev, hsz, fun n => le_trans (hdp n) (hT_le n), ?_⟩
  cases u with
  | uE => exact hU
  | uD => exact hU
  | uBC => exact hU
  | uEStar => exact isUEStarUniform_mono_time ⟨1, 0, fun n => by have := hT_le n; omega⟩ hU

/-- **Ruzzo (1981) Master Hierarchy & Logspace Inclusions:**
`U_E-NC¹ = U_E^*-NC¹ = ALOGTIME ⊆ DetL`, `L ⊆ DetL`,
`L ⊆ NL ⊆ ATISP(log² n, log n) = U_D-NC² = U_E^*-NC²`,
`∀ k ≥ 2, U_D-NC^k = U_E^*-NC^k ⊆ U_D-NC^{k+1}`, and `U_E^*-NC ⊆ DetP`, `U_D-NC ⊆ DetP`. -/
theorem ruzzo81_nc_hierarchy_and_logspace_inclusions :
    (∀ L, InUniformNCk .uE 1 L ↔ InALOGTIME L) ∧
    (∀ L, InUniformNCk .uEStar 1 L ↔ InALOGTIME L) ∧
    (∀ L, InALOGTIME L → InDetL L) ∧
    (∀ L, InL L → InDetL L) ∧
    (∀ L, InL L → InNL L) ∧
    (∀ L, InNL L → InUniformNCk .uD 2 L) ∧
    (∀ L, InNL L → InUniformNCk .uEStar 2 L) ∧
    (∀ k ≥ 2, ∀ L, InUniformNCk .uD k L ↔ InUniformNCk .uEStar k L) ∧
    (∀ k ≥ 1, ∀ L, InUniformNCk .uD k L → InUniformNCk .uD (k + 1) L) ∧
    (∀ L, InUniformNC .uEStar L → InDetP L) ∧
    (∀ L, InUniformNC .uD L → InDetP L) := by
  refine ⟨fun L => (ruzzo81_uniform_nc1_eq_alogtime L).1,
    fun L => (ruzzo81_uniform_nc1_eq_alogtime L).2.1,
    fun _ => alogtime_subset_detL,
    fun _ => inL_subset_inDetL,
    fun _ => inL_subset_inNL,
    fun L hNL => (ruzzo81_uniform_nc_k_eq_atisp (le_refl 2) L).1.mpr (nl_subset_atisp_log_sq hNL),
    fun L hNL => (ruzzo81_uniform_nc_k_eq_atisp (le_refl 2) L).2.1.mpr (nl_subset_atisp_log_sq hNL),
    fun k hk L => (ruzzo81_uniform_nck_collapse hk L).1,
    fun k _ L h => uniform_nck_mono (Nat.le_succ k) h,
    fun L ⟨k, hk, h⟩ => atisp_polylog_log_subset_detP (uniform_nck_uEStar_subset_atisp hk h),
    fun L ⟨k, hk, h⟩ => by
      have h2 : InUniformNCk .uD (max k 2) L := uniform_nck_mono (le_max_left _ _) h
      have hE := (ruzzo81_uniform_nck_collapse (le_max_right k 2) L).1.mp h2
      exact atisp_polylog_log_subset_detP (uniform_nck_uEStar_subset_atisp (by omega) hE)⟩

/-! ## Section 4: Concrete Uniform `NC¹` Witnesses (`OR_n`, `AND_n`, `PARITY_n`) & Diagonal Separation -/

/-- Disjunction language `OR_n(x) = ⋁_{i < n} x_i`. -/
def orWord (x : Word) : Bool := x.any id

/-- Conjunction language `AND_n(x) = ⋀_{i < n} x_i`. -/
def andWord (x : Word) : Bool := x.all id

/-- Alternating logarithmic-time machine deciding `OR_n`. -/
private def orATM : RuzzoATM :=
  let r0 : Fin 3 := ⟨0, by decide⟩; let r1 : Fin 3 := ⟨1, by decide⟩; let r2 : Fin 3 := ⟨2, by decide⟩
  ⟨3, [.loadLen r2 1] ++ bitWidthBlock r2 r1 r0 1 6 ++ guessBitsBlock r0 r1 r2 6 13 ++
    [.checkInputBit r0 true false]⟩

/-- **`OR_n ∈ ALOGTIME`.** -/
theorem orWord_inALOGTIME : InALOGTIME orWord := by
  let r0 : Fin 3 := ⟨0, by decide⟩; let r1 : Fin 3 := ⟨1, by decide⟩; let r2 : Fin 3 := ⟨2, by decide⟩
  have hbBW : HasBlock orATM 1 (bitWidthBlock r2 r1 r0 1 6) := fun i hi => by
    have h5 : i < 5 := by simpa [bitWidthBlock] using hi
    match i, h5 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  have hbGB : HasBlock orATM 6 (guessBitsBlock r0 r1 r2 6 13) := fun i hi => by
    have h7 : i < 7 := by simpa [guessBitsBlock] using hi
    match i, h7 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  refine ⟨orATM, 8, 12, 1, 2, fun x => ?_⟩
  let n := x.length
  let S := bitWidth n + 2
  have hn_lt : n < 2 ^ S := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n)
    (Nat.pow_le_pow_right (by omega) (by dsimp [S]; omega))
  have hbw_lt : bitWidth n < 2 ^ S := Nat.lt_of_le_of_lt (by dsimp [S]; omega) Nat.lt_two_pow_self
  have hsp0 : Cfg.InSpace S (initWordCfg 3) := fun _ => Nat.two_pow_pos S
  let r1_regs := updateReg (initWordCfg 3).2 r2 n
  have hsp1 : Cfg.InSpace S (1, r1_regs) := inSpace_update hsp0 hn_lt
  have s0 : orATM.DetRunsTo n S 1 (initWordCfg 3) (1, r1_regs) :=
    RuzzoATM.DetRunsTo.single hsp0 (orATM.stepNext_loadLen rfl)
  have hr1_2 : r1_regs r2 = n := updateReg_same _ _ _
  obtain ⟨tBW, htBW, sBW⟩ := bitWidthBlock_spec (H := orATM) (n := n) (S := S)
    (Fin.ne_of_val_ne (by decide)) (Fin.ne_of_val_ne (by decide)) (Fin.ne_of_val_ne (by decide))
    hbBW r1_regs hsp1 (by rw [hr1_2]; exact hbw_lt)
  rw [hr1_2] at htBW sBW
  let r6_regs := updateReg (updateReg r1_regs r0 0) r1 (bitWidth n)
  have hsp6 : Cfg.InSpace S (6, r6_regs) := inSpace_update (inSpace_update hsp1 (Nat.two_pow_pos S)) hbw_lt
  have hgb := guessBitsBlock_spec (H := orATM) (S := S)
    (Fin.ne_of_val_ne (by decide)) (Fin.ne_of_val_ne (by decide)) (Fin.ne_of_val_ne (by decide))
    hbGB x r6_regs hsp6
    (by dsimp [r6_regs]; rw [updateReg_same]; dsimp [S]; omega) 1
  have hr6_1 : r6_regs r1 = bitWidth n := updateReg_same _ _ _
  rw [hr6_1] at hgb
  have h13 : ∀ v < 2 ^ bitWidth n,
      let rv := updateReg (updateReg r6_regs r0 v) r2 0
      orATM.HaltsIn x 1 (13, rv) ∧ orATM.SpaceBoundedRun x S 1 (13, rv) ∧
      (orATM.eval x 1 (13, rv) = true ↔ v < n ∧ x[v]? = some true) := by
    intro v hv
    let rv := updateReg (updateReg r6_regs r0 v) r2 0
    have hv_lt : v < 2 ^ S := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by dsimp [S]; omega))
    have hspv : Cfg.InSpace S (13, rv) := inSpace_update (inSpace_update hsp6 hv_lt) (Nat.two_pow_pos S)
    have hrv0 : rv r0 = v := by dsimp [rv]; rw [updateReg_ne _ (by decide), updateReg_same]
    have hp13 : orATM.prog[13]? = some (.checkInputBit r0 true false) := rfl
    refine ⟨by simp [RuzzoATM.HaltsIn, RuzzoATM.stepNext, hp13],
      by simp [RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hp13]; exact hspv, ?_⟩
    unfold RuzzoATM.eval RuzzoATM.stepNext; rw [hp13]; dsimp only; dsimp only [rv] at hrv0; rw [hrv0]
    by_cases hvn : v < n
    · rw [List.getElem?_eq_getElem hvn]; simp [hvn, n]
    · simp [hvn, n]
  have h6_e : orATM.eval x (4 * bitWidth n + 3 + 1) (6, r6_regs) = orWord x := by
    apply Bool.eq_iff_iff.mpr
    rw [hgb.2.2]
    simp only [orWord, List.any_eq_true, id_eq]
    constructor
    · rintro ⟨v, hv, hev⟩
      obtain ⟨hvn, hxv⟩ := (h13 v hv).2.2.mp hev
      rw [List.getElem?_eq_getElem hvn] at hxv
      exact ⟨true, List.getElem_mem hvn |> fun hm => Option.some.inj hxv ▸ hm, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hb
      exact ⟨i, lt_trans hi (lt_two_pow_bitWidth n),
        (h13 i (lt_trans hi (lt_two_pow_bitWidth n))).2.2.mpr ⟨hi, by rw [List.getElem?_eq_getElem hi, hxi]⟩⟩
  have hlift := (s0.trans sBW).lift (x := x) (t₂ := 4 * bitWidth n + 3 + 1)
  have htot : 1 + tBW + (4 * bitWidth n + 3 + 1) ≤ 8 * bitWidth n + 12 := by omega
  change orATM.HaltsIn x (8 * bitWidth n + 12) (initWordCfg 3) ∧
    orATM.SpaceBoundedRun x (1 * bitWidth n + 2) (8 * bitWidth n + 12) (initWordCfg 3) ∧
    orATM.eval x (8 * bitWidth n + 12) (initWordCfg 3) = orWord x
  have hS_eq : 1 * bitWidth n + 2 = S := by dsimp [S]; omega
  rw [hS_eq]
  exact ⟨orATM.haltsIn_mono (hlift.1.mpr (hgb.1.mpr fun v hv => (h13 v hv).1)) htot,
    orATM.spaceBoundedRun_mono_fuel_of_haltsIn (hlift.1.mpr (hgb.1.mpr fun v hv => (h13 v hv).1))
      (hlift.2.1.mpr (hgb.2.1.mpr fun v hv => (h13 v hv).2.1)) htot,
    (orATM.eval_eq_of_haltsIn (hlift.1.mpr (hgb.1.mpr fun v hv => (h13 v hv).1)) htot).trans
      (hlift.2.2.trans h6_e)⟩

/-- **`AND_n ∈ ALOGTIME`:** follows from `OR_n ∈ ALOGTIME` by De Morgan duality on inputs
(proved directly via the dual universal tree machine). -/
theorem andWord_inALOGTIME : InALOGTIME andWord := by
  let r0 : Fin 3 := ⟨0, by decide⟩; let r1 : Fin 3 := ⟨1, by decide⟩; let r2 : Fin 3 := ⟨2, by decide⟩
  let M : RuzzoATM := ⟨3, [.loadLen r2 1] ++ bitWidthBlock r2 r1 r0 1 6 ++
    [.setConst r0 0 7, .copy r2 r1 8, .branchZero r2 13 9, .dec r2 10,
     .branchUniv 11 12, .shlBit r0 false 8, .shlBit r0 true 8,
     .checkInputBit r0 true true]⟩
  have hbBW : HasBlock M 1 (bitWidthBlock r2 r1 r0 1 6) := fun i hi => by
    have h5 : i < 5 := by simpa [bitWidthBlock] using hi
    match i, h5 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  refine ⟨M, 8, 12, 1, 2, fun x => ?_⟩
  let n := x.length; let S := bitWidth n + 2
  have hn_lt : n < 2 ^ S := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n)
    (Nat.pow_le_pow_right (by omega) (by dsimp [S]; omega))
  have hbw_lt : bitWidth n < 2 ^ S := Nat.lt_of_le_of_lt (by dsimp [S]; omega) Nat.lt_two_pow_self
  have hsp0 : Cfg.InSpace S (initWordCfg 3) := fun _ => Nat.two_pow_pos S
  let r1_regs := updateReg (initWordCfg 3).2 r2 n
  have hsp1 : Cfg.InSpace S (1, r1_regs) := inSpace_update hsp0 hn_lt
  have s0 : M.DetRunsTo n S 1 (initWordCfg 3) (1, r1_regs) :=
    RuzzoATM.DetRunsTo.single hsp0 (M.stepNext_loadLen rfl)
  have hr1_2 : r1_regs r2 = n := updateReg_same _ _ _
  obtain ⟨tBW, htBW, sBW⟩ := bitWidthBlock_spec (H := M) (n := n) (S := S)
    (by decide) (by decide) (by decide) hbBW r1_regs hsp1 (by rw [hr1_2]; exact hbw_lt)
  rw [hr1_2] at htBW sBW
  let r6_regs := updateReg (updateReg r1_regs r0 0) r1 (bitWidth n)
  let r8_regs := updateReg (updateReg r6_regs r0 0) r2 (bitWidth n)
  have hsp6 : Cfg.InSpace S (6, r6_regs) := inSpace_update (inSpace_update hsp1 (Nat.two_pow_pos S)) hbw_lt
  have s68 : M.DetRunsTo n S 2 (6, r6_regs) (8, r8_regs) :=
    have hsp7 : Cfg.InSpace S (7, updateReg r6_regs r0 0) := inSpace_update hsp6 (Nat.two_pow_pos S)
    have h7_1 : updateReg r6_regs r0 0 r1 = bitWidth n := by
      dsimp [r6_regs]; rw [updateReg_ne _ (by decide), updateReg_same]
    (RuzzoATM.DetRunsTo.single hsp6 (M.stepNext_setConst (rfl : M.prog[6]? = some (.setConst r0 0 7)))).trans
      (RuzzoATM.DetRunsTo.single hsp7
        (by have h := M.stepNext_copy (n := n) (regs := updateReg r6_regs r0 0)
              (rfl : M.prog[7]? = some (.copy r2 r1 8))
            rw [h7_1] at h; exact h))
  have hloop : ∀ (k acc : Nat) (r : Fin 3 → Nat),
      r r2 = k → r r0 = acc → Cfg.InSpace S (8, r) → 2 ^ k * (acc + 1) ≤ 2 ^ S →
      M.HaltsIn x (4 * k + 2) (8, r) ∧
      M.SpaceBoundedRun x S (4 * k + 2) (8, r) ∧
      (M.eval x (4 * k + 2) (8, r) = true ↔
        ∀ w < 2 ^ k, 2 ^ k * acc + w < n → x[2 ^ k * acc + w]? = some true) := by
    intro k
    induction k with
    | zero =>
      intro acc r hr2 hr0 hsp _
      have hst8 : M.stepNext n (8, r) = .det (13, r) := by
        simpa [hr2] using M.stepNext_branchZero (n := n) (regs := r) (rfl : M.prog[8]? = some (.branchZero r2 13 9))
      have hp13 : M.prog[13]? = some (.checkInputBit r0 true true) := rfl
      refine ⟨by rw [M.haltsIn_step_det hst8]; simp [RuzzoATM.HaltsIn, RuzzoATM.stepNext, hp13],
        by rw [M.space_step_det hst8]
           exact ⟨hsp, by simp [RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hp13]; exact inSpace_pc hsp⟩,
        ?_⟩
      rw [M.eval_step_det hst8]
      unfold RuzzoATM.eval RuzzoATM.stepNext; rw [hp13]; dsimp only; rw [hr0]
      by_cases han : acc < x.length
      · simp only [han, ↓reduceDIte, beq_iff_eq, Nat.pow_zero, Nat.one_mul]
        constructor
        · intro hxa w hw _; have hw0 : w = 0 := by omega
          subst hw0; rw [Nat.add_zero, List.getElem?_eq_getElem han, hxa]
        · intro hall; have := hall 0 (by omega) (by dsimp [n]; omega)
          rw [Nat.add_zero, List.getElem?_eq_getElem han] at this; exact Option.some.inj this
      · simp only [han, ↓reduceDIte, true_iff, Nat.pow_zero, Nat.one_mul]
        intro w hw hlt; dsimp [n] at hlt; omega
    | succ k ih =>
      intro acc r hr2 hr0 hsp hpow
      have hst8 : M.stepNext n (8, r) = .det (9, r) := by
        simpa [hr2] using M.stepNext_branchZero (n := n) (regs := r) (rfl : M.prog[8]? = some (.branchZero r2 13 9))
      let r9 := updateReg r r2 k
      have hst9 : M.stepNext n (9, r) = .det (10, r9) := by
        simpa [hr2, r9] using M.stepNext_dec (n := n) (regs := r) (rfl : M.prog[9]? = some (.dec r2 10))
      have hsp9 : Cfg.InSpace S (10, r9) :=
        inSpace_update hsp (by have := hsp r2; dsimp only at this; rw [hr2] at this; omega)
      have hst10 : M.stepNext n (10, r9) = .univ (11, r9) (12, r9) := rfl
      have hr9_0 : r9 r0 = acc := by dsimp [r9]; rw [updateReg_ne _ (by decide), hr0]
      let rL := updateReg r9 r0 (2 * acc)
      let rR := updateReg r9 r0 (2 * acc + 1)
      have hst11 : M.stepNext n (11, r9) = .det (8, rL) := by
        simpa [hr9_0, rL] using M.stepNext_shlBit (n := n) (regs := r9) (rfl : M.prog[11]? = some (.shlBit r0 false 8))
      have hst12 : M.stepNext n (12, r9) = .det (8, rR) := by
        simpa [hr9_0, rR] using M.stepNext_shlBit (n := n) (regs := r9) (rfl : M.prog[12]? = some (.shlBit r0 true 8))
      have h2acc1 : 2 ^ k * (2 * acc + 1 + 1) ≤ 2 ^ S := by
        rw [Nat.pow_succ] at hpow; linarith
      have h2acc0 : 2 ^ k * (2 * acc + 1) ≤ 2 ^ S := by linarith [Nat.two_pow_pos k]
      have hacc_lt : 2 * acc + 1 < 2 ^ S := by
        have h1 : 1 ≤ 2 ^ k := Nat.two_pow_pos k; nlinarith
      have hihL := ih (2 * acc) rL (by dsimp [rL, r9]; rw [updateReg_ne _ (by decide), updateReg_same])
        (updateReg_same _ _ _) (inSpace_update hsp9 (by omega)) h2acc0
      have hihR := ih (2 * acc + 1) rR (by dsimp [rR, r9]; rw [updateReg_ne _ (by decide), updateReg_same])
        (updateReg_same _ _ _) (inSpace_update hsp9 hacc_lt) h2acc1
      have h4k : 4 * (k + 1) + 2 = (4 * k + 2 + 1) + 1 + 1 + 1 := by omega
      rw [h4k]
      have hu := M.step_univ (x := x) (t := 4 * k + 2 + 1) hst10
      refine ⟨by rw [M.haltsIn_step_det hst8, M.haltsIn_step_det hst9, hu.1,
            M.haltsIn_step_det hst11, M.haltsIn_step_det hst12]; exact ⟨hihL.1, hihR.1⟩,
        by rw [M.space_step_det hst8, M.space_step_det hst9]
           refine ⟨hsp, inSpace_pc hsp, ?_⟩
           unfold RuzzoATM.SpaceBoundedRun; rw [hst10]
           refine ⟨hsp9, ?_, ?_⟩
           · rw [M.space_step_det hst11]; exact ⟨inSpace_pc hsp9, hihL.2.1⟩
           · rw [M.space_step_det hst12]; exact ⟨inSpace_pc hsp9, hihR.2.1⟩,
        ?_⟩
      rw [M.eval_step_det hst8, M.eval_step_det hst9, hu.2, M.eval_step_det hst11, M.eval_step_det hst12,
        Bool.and_eq_true, hihL.2.2, hihR.2.2]
      constructor
      · rintro ⟨hL, hR⟩ w hw hwn
        rw [Nat.pow_succ] at hw hwn ⊢
        by_cases hwk : w < 2 ^ k
        · have heq : 2 ^ k * (2 * acc) + w = 2 ^ k * 2 * acc + w := by ring
          rw [← heq] at hwn ⊢; exact hL w hwk hwn
        · have heq : 2 ^ k * (2 * acc + 1) + (w - 2 ^ k) = 2 ^ k * 2 * acc + w := by
            have : 2 ^ k ≤ w := by omega
            have h1 : 2 ^ k * (2 * acc + 1) = 2 ^ k * 2 * acc + 2 ^ k := by ring
            omega
          rw [← heq] at hwn ⊢; exact hR (w - 2 ^ k) (by omega) hwn
      · intro hall
        constructor
        · intro w hwk hwn
          have heq : 2 ^ (k + 1) * acc + w = 2 ^ k * (2 * acc) + w := by rw [Nat.pow_succ]; ring
          rw [← heq] at hwn ⊢
          exact hall w (by rw [Nat.pow_succ]; omega) hwn
        · intro w hwk hwn
          have heq : 2 ^ (k + 1) * acc + (2 ^ k + w) = 2 ^ k * (2 * acc + 1) + w := by rw [Nat.pow_succ]; ring
          rw [← heq] at hwn ⊢
          exact hall (2 ^ k + w) (by rw [Nat.pow_succ]; omega) hwn
  have hsp8 : Cfg.InSpace S (8, r8_regs) := inSpace_update (inSpace_update hsp6 (Nat.two_pow_pos S)) hbw_lt
  have h8 := hloop (bitWidth n) 0 r8_regs (updateReg_same _ _ _)
    (by dsimp [r8_regs]; rw [updateReg_ne _ (by decide), updateReg_same]) hsp8
    (by dsimp [S]; rw [Nat.mul_one]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have h8_e : M.eval x (4 * bitWidth n + 2) (8, r8_regs) = andWord x := by
    apply Bool.eq_iff_iff.mpr
    rw [h8.2.2]
    simp only [andWord, List.all_eq_true, id_eq, Nat.mul_zero, Nat.zero_add]
    constructor
    · intro hall b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have := hall i (lt_trans hi (lt_two_pow_bitWidth n)) hi
      rw [List.getElem?_eq_getElem hi] at this; exact Option.some.inj this
    · intro hall w _ hwn
      rw [List.getElem?_eq_getElem hwn, hall x[w] (List.getElem_mem hwn)]
  have hlift := ((s0.trans sBW).trans s68).lift (x := x) (t₂ := 4 * bitWidth n + 2)
  have htot : 1 + tBW + 2 + (4 * bitWidth n + 2) ≤ 8 * bitWidth n + 12 := by omega
  change M.HaltsIn x (8 * bitWidth n + 12) (initWordCfg 3) ∧
    M.SpaceBoundedRun x (1 * bitWidth n + 2) (8 * bitWidth n + 12) (initWordCfg 3) ∧
    M.eval x (8 * bitWidth n + 12) (initWordCfg 3) = andWord x
  have hS_eq : 1 * bitWidth n + 2 = S := by dsimp [S]; omega
  rw [hS_eq]
  exact ⟨M.haltsIn_mono (hlift.1.mpr h8.1) htot,
    M.spaceBoundedRun_mono_fuel_of_haltsIn (hlift.1.mpr h8.1) (hlift.2.1.mpr h8.2.1) htot,
    (M.eval_eq_of_haltsIn (hlift.1.mpr h8.1) htot).trans (hlift.2.2.trans h8_e)⟩

/-- Parity of the sub-interval `[lo, lo + len)` of word `x` (padded with `false` out of bounds). -/
private def rangeParity (x : Word) (lo : Nat) : Nat → Bool
  | 0 => false
  | len + 1 => xor (rangeParity x lo len) (x.getD (lo + len) false)

private theorem rangeParity_add (x : Word) (lo a b : Nat) :
    rangeParity x lo (a + b) = xor (rangeParity x lo a) (rangeParity x (lo + a) b) := by
  induction b with
  | zero => simp [rangeParity]
  | succ b ih =>
    rw [← Nat.add_assoc, rangeParity, ih, rangeParity, Nat.add_assoc]
    cases rangeParity x lo a <;> cases rangeParity x (lo + a) b <;> cases x.getD (lo + (a + b)) false <;> rfl

private theorem rangeParity_eq_parityWord (x : Word) :
    ∀ k, x.length ≤ k → rangeParity x 0 k = AC0ParityLowerBound.parityWord x := by
  have hpref : ∀ (xs : Word), rangeParity xs 0 xs.length = AC0ParityLowerBound.parityWord xs := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs b ih =>
      rw [List.length_append, List.length_singleton, rangeParity, Nat.zero_add]
      have hget : (xs ++ [b]).getD xs.length false = b := by
        simp [List.getD]
      have hsub : ∀ m ≤ xs.length, rangeParity (xs ++ [b]) 0 m = rangeParity xs 0 m := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [rangeParity, ihm (by omega), Nat.zero_add]
          have hlt : m < xs.length := by omega
          simp [List.getD, List.getElem?_append_left hlt]
      rw [hsub xs.length (le_refl _), ih, hget, AC0ParityLowerBound.parityWord_append]
      simp [AC0ParityLowerBound.parityWord]
  intro k hk
  induction k with
  | zero =>
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx0; rfl
  | succ k ih =>
    by_cases hxk : x.length ≤ k
    · rw [rangeParity, ih hxk, Nat.zero_add]
      have hget : x.getD k false = false := by
        simp [List.getD, List.getElem?_eq_none (by omega)]
      rw [hget]; cases AC0ParityLowerBound.parityWord x <;> rfl
    · have hxeq : x.length = k + 1 := by omega
      rw [← hxeq]; exact hpref x

/-- **`PARITY_n ∈ ALOGTIME`:** balanced alternating binary-tree parity machine running in
`O(bitWidth n)` alternating time and `O(bitWidth n)` space. -/
theorem parityWord_inALOGTIME : InALOGTIME AC0ParityLowerBound.parityWord := by
  let r0 : Fin 4 := ⟨0, by decide⟩; let r1 : Fin 4 := ⟨1, by decide⟩
  let r2 : Fin 4 := ⟨2, by decide⟩; let r3 : Fin 4 := ⟨3, by decide⟩
  let M : RuzzoATM := ⟨4,
    [.loadLen r2 1] ++ bitWidthBlock r2 r1 r0 1 6 ++
    [.setConst r0 0 7, .setConst r3 1 8,
     .branchZero r1 20 9, .dec r1 10, .branchExist 11 15,
     .branchUniv 12 13, .setConst r3 0 14, .shlBit r0 true 8, .shlBit r0 false 8,
     .branchUniv 16 17, .setConst r3 1 14, .branchZero r3 18 19,
     .setConst r3 1 13, .setConst r3 0 13,
     .branchZero r3 21 22, .checkInputBit r0 false true, .checkInputBit r0 true false]⟩
  have hbBW : HasBlock M 1 (bitWidthBlock r2 r1 r0 1 6) := fun i hi => by
    have h5 : i < 5 := by simpa [bitWidthBlock] using hi
    match i, h5 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  refine ⟨M, 12, 16, 1, 2, fun x => ?_⟩
  let n := x.length; let S := bitWidth n + 2
  have hn_lt : n < 2 ^ S := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n)
    (Nat.pow_le_pow_right (by omega) (by dsimp [S]; omega))
  have hbw_lt : bitWidth n < 2 ^ S := Nat.lt_of_le_of_lt (by dsimp [S]; omega) Nat.lt_two_pow_self
  have h1_lt : 1 < 2 ^ S := Nat.lt_of_le_of_lt (by dsimp [S]; omega) Nat.lt_two_pow_self
  have hsp0 : Cfg.InSpace S (initWordCfg 4) := fun _ => Nat.two_pow_pos S
  let r1_regs := updateReg (initWordCfg 4).2 r2 n
  have hsp1 : Cfg.InSpace S (1, r1_regs) := inSpace_update hsp0 hn_lt
  have s0 : M.DetRunsTo n S 1 (initWordCfg 4) (1, r1_regs) :=
    RuzzoATM.DetRunsTo.single hsp0 (M.stepNext_loadLen rfl)
  have hr1_2 : r1_regs r2 = n := updateReg_same _ _ _
  obtain ⟨tBW, htBW, sBW⟩ := bitWidthBlock_spec (H := M) (n := n) (S := S)
    (by decide) (by decide) (by decide) hbBW r1_regs hsp1 (by rw [hr1_2]; exact hbw_lt)
  rw [hr1_2] at htBW sBW
  let r6_regs := updateReg (updateReg r1_regs r0 0) r1 (bitWidth n)
  let r8_regs := updateReg (updateReg r6_regs r0 0) r3 1
  have hsp6 : Cfg.InSpace S (6, r6_regs) := inSpace_update (inSpace_update hsp1 (Nat.two_pow_pos S)) hbw_lt
  have s68 : M.DetRunsTo n S 2 (6, r6_regs) (8, r8_regs) :=
    have hsp7 : Cfg.InSpace S (7, updateReg r6_regs r0 0) := inSpace_update hsp6 (Nat.two_pow_pos S)
    (RuzzoATM.DetRunsTo.single hsp6 (M.stepNext_setConst (rfl : M.prog[6]? = some (.setConst r0 0 7)))).trans
      (RuzzoATM.DetRunsTo.single hsp7 (M.stepNext_setConst (rfl : M.prog[7]? = some (.setConst r3 1 8))))
  have hloop : ∀ (k acc : Nat) (want : Bool) (r : Fin 4 → Nat),
      r r1 = k → r r0 = acc → r r3 = want.toNat → Cfg.InSpace S (8, r) → 2 ^ k * (acc + 1) ≤ 2 ^ S →
      M.HaltsIn x (7 * k + 3) (8, r) ∧
      M.SpaceBoundedRun x S (7 * k + 3) (8, r) ∧
      M.eval x (7 * k + 3) (8, r) = decide (rangeParity x (2 ^ k * acc) (2 ^ k) = want) := by
    intro k
    induction k with
    | zero =>
      intro acc want r hr1 hr0 hr3 hsp _
      have hst8 : M.stepNext n (8, r) = .det (20, r) := by
        simpa [hr1] using M.stepNext_branchZero (n := n) (regs := r) (rfl : M.prog[8]? = some (.branchZero r1 20 9))
      cases want
      · have hst20 : M.stepNext n (20, r) = .det (21, r) := by
          simpa [hr3] using M.stepNext_branchZero (n := n) (regs := r) (rfl : M.prog[20]? = some (.branchZero r3 21 22))
        have hp21 : M.prog[21]? = some (.checkInputBit r0 false true) := rfl
        refine ⟨by rw [M.haltsIn_step_det hst8, M.haltsIn_step_det hst20]
                   simp [RuzzoATM.HaltsIn, RuzzoATM.stepNext, hp21],
          by rw [M.space_step_det hst8, M.space_step_det hst20]
             exact ⟨hsp, inSpace_pc hsp,
               by simp [RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hp21]; exact inSpace_pc hsp⟩, ?_⟩
        rw [M.eval_step_det hst8, M.eval_step_det hst20]
        unfold RuzzoATM.eval RuzzoATM.stepNext; rw [hp21]; dsimp only; rw [hr0]
        simp only [Nat.pow_zero, Nat.one_mul, rangeParity, Nat.add_zero, Bool.false_xor]
        by_cases hlt : acc < x.length
        · simp only [hlt, ↓reduceDIte, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          cases x[acc] <;> rfl
        · have hge : x.length ≤ acc := by omega
          simp only [hlt, ↓reduceDIte, List.getD, List.getElem?_eq_none hge, Option.getD_none]; rfl
      · have hst20 : M.stepNext n (20, r) = .det (22, r) := by
          simpa [hr3] using M.stepNext_branchZero (n := n) (regs := r) (rfl : M.prog[20]? = some (.branchZero r3 21 22))
        have hp22 : M.prog[22]? = some (.checkInputBit r0 true false) := rfl
        refine ⟨by rw [M.haltsIn_step_det hst8, M.haltsIn_step_det hst20]
                   simp [RuzzoATM.HaltsIn, RuzzoATM.stepNext, hp22],
          by rw [M.space_step_det hst8, M.space_step_det hst20]
             exact ⟨hsp, inSpace_pc hsp,
               by simp [RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hp22]; exact inSpace_pc hsp⟩, ?_⟩
        rw [M.eval_step_det hst8, M.eval_step_det hst20]
        unfold RuzzoATM.eval RuzzoATM.stepNext; rw [hp22]; dsimp only; rw [hr0]
        simp only [Nat.pow_zero, Nat.one_mul, rangeParity, Nat.add_zero, Bool.false_xor]
        by_cases hlt : acc < x.length
        · simp only [hlt, ↓reduceDIte, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          cases x[acc] <;> rfl
        · have hge : x.length ≤ acc := by omega
          simp only [hlt, ↓reduceDIte, List.getD, List.getElem?_eq_none hge, Option.getD_none]; rfl
    | succ k ih =>
      intro acc want r hr1 hr0 hr3 hsp hpow
      have hst8 : M.stepNext n (8, r) = .det (9, r) := by
        simpa [hr1] using M.stepNext_branchZero (n := n) (regs := r) (rfl : M.prog[8]? = some (.branchZero r1 20 9))
      let r9 := updateReg r r1 k
      have hst9 : M.stepNext n (9, r) = .det (10, r9) := by
        simpa [hr1, r9] using M.stepNext_dec (n := n) (regs := r) (rfl : M.prog[9]? = some (.dec r1 10))
      have hsp9 : Cfg.InSpace S (10, r9) :=
        inSpace_update hsp (by have := hsp r1; dsimp only at this; rw [hr1] at this; omega)
      have hst10 : M.stepNext n (10, r9) = .exist (11, r9) (15, r9) := rfl
      have hr9_0 : r9 r0 = acc := by dsimp [r9]; rw [updateReg_ne _ (by decide), hr0]
      have hr9_1 : r9 r1 = k := updateReg_same _ _ _
      have hr9_3 : r9 r3 = want.toNat := by dsimp [r9]; rw [updateReg_ne _ (by decide), hr3]
      have h2acc1 : 2 ^ k * (2 * acc + 1 + 1) ≤ 2 ^ S := by rw [Nat.pow_succ] at hpow; linarith
      have h2acc0 : 2 ^ k * (2 * acc + 1) ≤ 2 ^ S := by linarith [Nat.two_pow_pos k]
      have hacc_lt : 2 * acc + 1 < 2 ^ S := by have := Nat.two_pow_pos k; nlinarith
      -- Helper for a child at PC 14 (left child) with any `bL`
      have hLeftChild : ∀ (bL : Bool) (rIn : Fin 4 → Nat),
          rIn r1 = k → rIn r0 = acc → rIn r3 = bL.toNat → Cfg.InSpace S (14, rIn) →
          M.HaltsIn x (7 * k + 4) (14, rIn) ∧ M.SpaceBoundedRun x S (7 * k + 4) (14, rIn) ∧
          M.eval x (7 * k + 4) (14, rIn) = decide (rangeParity x (2 ^ k * (2 * acc)) (2 ^ k) = bL) := by
        intro bL rIn h1 h0 h3 hspI
        let rOut := updateReg rIn r0 (2 * acc)
        have hst14 : M.stepNext n (14, rIn) = .det (8, rOut) := by
          simpa [h0, rOut] using M.stepNext_shlBit (n := n) (regs := rIn)
            (rfl : M.prog[14]? = some (.shlBit r0 false 8))
        have hih := ih (2 * acc) bL rOut (by dsimp [rOut]; rw [updateReg_ne _ (by decide), h1])
          (updateReg_same _ _ _) (by dsimp [rOut]; rw [updateReg_ne _ (by decide), h3])
          (inSpace_update hspI (by omega)) h2acc0
        exact ⟨by rw [M.haltsIn_step_det hst14]; exact hih.1,
          by rw [M.space_step_det hst14]; exact ⟨hspI, hih.2.1⟩,
          by rw [M.eval_step_det hst14]; exact hih.2.2⟩
      -- Helper for a child at PC 13 (right child) with any `bR`
      have hRightChild : ∀ (bR : Bool) (rIn : Fin 4 → Nat),
          rIn r1 = k → rIn r0 = acc → rIn r3 = bR.toNat → Cfg.InSpace S (13, rIn) →
          M.HaltsIn x (7 * k + 4) (13, rIn) ∧ M.SpaceBoundedRun x S (7 * k + 4) (13, rIn) ∧
          M.eval x (7 * k + 4) (13, rIn) = decide (rangeParity x (2 ^ k * (2 * acc + 1)) (2 ^ k) = bR) := by
        intro bR rIn h1 h0 h3 hspI
        let rOut := updateReg rIn r0 (2 * acc + 1)
        have hst13 : M.stepNext n (13, rIn) = .det (8, rOut) := by
          simpa [h0, rOut] using M.stepNext_shlBit (n := n) (regs := rIn) (rfl : M.prog[13]? = some (.shlBit r0 true 8))
        have hih := ih (2 * acc + 1) bR rOut (by dsimp [rOut]; rw [updateReg_ne _ (by decide), h1])
          (updateReg_same _ _ _) (by dsimp [rOut]; rw [updateReg_ne _ (by decide), h3])
          (inSpace_update hspI hacc_lt) h2acc1
        exact ⟨by rw [M.haltsIn_step_det hst13]; exact hih.1,
          by rw [M.space_step_det hst13]; exact ⟨hspI, hih.2.1⟩,
          by rw [M.eval_step_det hst13]; exact hih.2.2⟩
      -- Arm 0 (PC 11): left parity = false, right parity = want
      have hArm0 : M.HaltsIn x (7 * k + 7) (11, r9) ∧ M.SpaceBoundedRun x S (7 * k + 7) (11, r9) ∧
          M.eval x (7 * k + 7) (11, r9) =
            (decide (rangeParity x (2 ^ k * (2 * acc)) (2 ^ k) = false) &&
             decide (rangeParity x (2 ^ k * (2 * acc + 1)) (2 ^ k) = want)) := by
        have hst11 : M.stepNext n (11, r9) = .univ (12, r9) (13, r9) := rfl
        have hst12 : M.stepNext n (12, r9) = .det (14, updateReg r9 r3 0) :=
          M.stepNext_setConst (rfl : M.prog[12]? = some (.setConst r3 0 14))
        have hL := hLeftChild false (updateReg r9 r3 0)
          (by rw [updateReg_ne _ (by decide), hr9_1]) (by rw [updateReg_ne _ (by decide), hr9_0])
          (updateReg_same _ _ _) (inSpace_update hsp9 (Nat.two_pow_pos S))
        have hR := hRightChild want r9 hr9_1 hr9_0 hr9_3 (inSpace_pc hsp9)
        have h12 : M.HaltsIn x (7 * k + 6) (12, r9) ∧ M.SpaceBoundedRun x S (7 * k + 6) (12, r9) ∧
            M.eval x (7 * k + 6) (12, r9) = decide (rangeParity x (2 ^ k * (2 * acc)) (2 ^ k) = false) :=
          ⟨M.haltsIn_mono (by rw [M.haltsIn_step_det hst12]; exact hL.1) (by omega),
           M.spaceBoundedRun_mono_fuel_of_haltsIn (by rw [M.haltsIn_step_det hst12]; exact hL.1)
             (by rw [M.space_step_det hst12]; exact ⟨hsp9, hL.2.1⟩) (by omega),
           (M.eval_eq_of_haltsIn (by rw [M.haltsIn_step_det hst12]; exact hL.1) (by omega)).trans
             (by rw [M.eval_step_det hst12]; exact hL.2.2)⟩
        have h13 : M.HaltsIn x (7 * k + 6) (13, r9) ∧ M.SpaceBoundedRun x S (7 * k + 6) (13, r9) ∧
            M.eval x (7 * k + 6) (13, r9) = decide (rangeParity x (2 ^ k * (2 * acc + 1)) (2 ^ k) = want) :=
          ⟨M.haltsIn_mono hR.1 (by omega),
           M.spaceBoundedRun_mono_fuel_of_haltsIn hR.1 hR.2.1 (by omega),
           (M.eval_eq_of_haltsIn hR.1 (by omega)).trans hR.2.2⟩
        have hu := M.step_univ (x := x) (t := 7 * k + 6) hst11
        exact ⟨hu.1.mpr ⟨h12.1, h13.1⟩,
          by unfold RuzzoATM.SpaceBoundedRun; rw [hst11]; exact ⟨inSpace_pc hsp9, h12.2.1, h13.2.1⟩,
          by rw [hu.2, h12.2.2, h13.2.2]⟩
      -- Arm 1 (PC 15): left parity = true, right parity = !want
      have hArm1 : M.HaltsIn x (7 * k + 7) (15, r9) ∧ M.SpaceBoundedRun x S (7 * k + 7) (15, r9) ∧
          M.eval x (7 * k + 7) (15, r9) =
            (decide (rangeParity x (2 ^ k * (2 * acc)) (2 ^ k) = true) &&
             decide (rangeParity x (2 ^ k * (2 * acc + 1)) (2 ^ k) = !want)) := by
        have hst15 : M.stepNext n (15, r9) = .univ (16, r9) (17, r9) := rfl
        have hst16 : M.stepNext n (16, r9) = .det (14, updateReg r9 r3 1) :=
          M.stepNext_setConst (rfl : M.prog[16]? = some (.setConst r3 1 14))
        have hL := hLeftChild true (updateReg r9 r3 1)
          (by rw [updateReg_ne _ (by decide), hr9_1]) (by rw [updateReg_ne _ (by decide), hr9_0])
          (updateReg_same _ _ _) (inSpace_update hsp9 h1_lt)
        have h16 : M.HaltsIn x (7 * k + 6) (16, r9) ∧ M.SpaceBoundedRun x S (7 * k + 6) (16, r9) ∧
            M.eval x (7 * k + 6) (16, r9) = decide (rangeParity x (2 ^ k * (2 * acc)) (2 ^ k) = true) :=
          ⟨M.haltsIn_mono (by rw [M.haltsIn_step_det hst16]; exact hL.1) (by omega),
           M.spaceBoundedRun_mono_fuel_of_haltsIn (by rw [M.haltsIn_step_det hst16]; exact hL.1)
             (by rw [M.space_step_det hst16]; exact ⟨hsp9, hL.2.1⟩) (by omega),
           (M.eval_eq_of_haltsIn (by rw [M.haltsIn_step_det hst16]; exact hL.1) (by omega)).trans
             (by rw [M.eval_step_det hst16]; exact hL.2.2)⟩
        have h17 : M.HaltsIn x (7 * k + 6) (17, r9) ∧ M.SpaceBoundedRun x S (7 * k + 6) (17, r9) ∧
            M.eval x (7 * k + 6) (17, r9) = decide (rangeParity x (2 ^ k * (2 * acc + 1)) (2 ^ k) = !want) := by
          cases want
          · have hst17 : M.stepNext n (17, r9) = .det (18, r9) := by
              simpa [hr9_3] using M.stepNext_branchZero (n := n) (regs := r9)
                (rfl : M.prog[17]? = some (.branchZero r3 18 19))
            have hst18 : M.stepNext n (18, r9) = .det (13, updateReg r9 r3 1) :=
              M.stepNext_setConst (rfl : M.prog[18]? = some (.setConst r3 1 13))
            have hR := hRightChild true (updateReg r9 r3 1)
              (by rw [updateReg_ne _ (by decide), hr9_1]) (by rw [updateReg_ne _ (by decide), hr9_0])
              (updateReg_same _ _ _) (inSpace_update hsp9 h1_lt)
            exact ⟨by rw [M.haltsIn_step_det hst17, M.haltsIn_step_det hst18]; exact hR.1,
              by rw [M.space_step_det hst17, M.space_step_det hst18]; exact ⟨hsp9, hsp9, hR.2.1⟩,
              by rw [M.eval_step_det hst17, M.eval_step_det hst18]; exact hR.2.2⟩
          · have hst17 : M.stepNext n (17, r9) = .det (19, r9) := by
              simpa [hr9_3] using M.stepNext_branchZero (n := n) (regs := r9)
                (rfl : M.prog[17]? = some (.branchZero r3 18 19))
            have hst19 : M.stepNext n (19, r9) = .det (13, updateReg r9 r3 0) :=
              M.stepNext_setConst (rfl : M.prog[19]? = some (.setConst r3 0 13))
            have hR := hRightChild false (updateReg r9 r3 0)
              (by rw [updateReg_ne _ (by decide), hr9_1]) (by rw [updateReg_ne _ (by decide), hr9_0])
              (updateReg_same _ _ _) (inSpace_update hsp9 (Nat.two_pow_pos S))
            exact ⟨by rw [M.haltsIn_step_det hst17, M.haltsIn_step_det hst19]; exact hR.1,
              by rw [M.space_step_det hst17, M.space_step_det hst19]; exact ⟨hsp9, hsp9, hR.2.1⟩,
              by rw [M.eval_step_det hst17, M.eval_step_det hst19]; exact hR.2.2⟩
        have hu := M.step_univ (x := x) (t := 7 * k + 6) hst15
        exact ⟨hu.1.mpr ⟨h16.1, h17.1⟩,
          by unfold RuzzoATM.SpaceBoundedRun; rw [hst15]; exact ⟨inSpace_pc hsp9, h16.2.1, h17.2.1⟩,
          by rw [hu.2, h16.2.2, h17.2.2]⟩
      have h7k : 7 * (k + 1) + 3 = (7 * k + 7) + 1 + 1 + 1 := by omega
      rw [h7k]
      have he := M.step_exist (x := x) (t := 7 * k + 7) hst10
      refine ⟨by rw [M.haltsIn_step_det hst8, M.haltsIn_step_det hst9, he.1]; exact ⟨hArm0.1, hArm1.1⟩,
        by rw [M.space_step_det hst8, M.space_step_det hst9]
           refine ⟨hsp, hsp, ?_⟩
           unfold RuzzoATM.SpaceBoundedRun; rw [hst10]; exact ⟨hsp9, hArm0.2.1, hArm1.2.1⟩, ?_⟩
      rw [M.eval_step_det hst8, M.eval_step_det hst9, he.2, hArm0.2.2, hArm1.2.2]
      have hsplit : rangeParity x (2 ^ (k + 1) * acc) (2 ^ (k + 1)) =
          xor (rangeParity x (2 ^ k * (2 * acc)) (2 ^ k)) (rangeParity x (2 ^ k * (2 * acc + 1)) (2 ^ k)) := by
        have h1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        have h2 : 2 ^ (k + 1) * acc = 2 ^ k * (2 * acc) := by rw [Nat.pow_succ]; ring
        have h3 : 2 ^ k * (2 * acc) + 2 ^ k = 2 ^ k * (2 * acc + 1) := by ring
        rw [h2, h1, rangeParity_add, h3]
      rw [hsplit]
      cases rangeParity x (2 ^ k * (2 * acc)) (2 ^ k) <;>
        cases rangeParity x (2 ^ k * (2 * acc + 1)) (2 ^ k) <;> cases want <;> rfl
  have hsp8 : Cfg.InSpace S (8, r8_regs) := inSpace_update (inSpace_update hsp6 (Nat.two_pow_pos S)) h1_lt
  have h8 := hloop (bitWidth n) 0 true r8_regs
    (by dsimp [r8_regs, r6_regs]; rw [updateReg_ne _ (by decide), updateReg_ne _ (by decide), updateReg_same])
    (by dsimp [r8_regs]; rw [updateReg_ne _ (by decide), updateReg_same]) (updateReg_same _ _ _) hsp8
    (by dsimp [S]; rw [Nat.mul_one]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have h8_e : M.eval x (7 * bitWidth n + 3) (8, r8_regs) = AC0ParityLowerBound.parityWord x := by
    rw [h8.2.2, Nat.mul_zero, rangeParity_eq_parityWord x (2 ^ bitWidth n) (le_of_lt (lt_two_pow_bitWidth n))]
    cases AC0ParityLowerBound.parityWord x <;> rfl
  have hlift := ((s0.trans sBW).trans s68).lift (x := x) (t₂ := 7 * bitWidth n + 3)
  have htot : 1 + tBW + 2 + (7 * bitWidth n + 3) ≤ 12 * bitWidth n + 16 := by omega
  change M.HaltsIn x (12 * bitWidth n + 16) (initWordCfg 4) ∧
    M.SpaceBoundedRun x (1 * bitWidth n + 2) (12 * bitWidth n + 16) (initWordCfg 4) ∧
    M.eval x (12 * bitWidth n + 16) (initWordCfg 4) = AC0ParityLowerBound.parityWord x
  have hS_eq : 1 * bitWidth n + 2 = S := by dsimp [S]; omega
  rw [hS_eq]
  exact ⟨M.haltsIn_mono (hlift.1.mpr h8.1) htot,
    M.spaceBoundedRun_mono_fuel_of_haltsIn (hlift.1.mpr h8.1) (hlift.2.1.mpr h8.2.1) htot,
    (M.eval_eq_of_haltsIn (hlift.1.mpr h8.1) htot).trans (hlift.2.2.trans h8_e)⟩

/-- **`OR_n ∈ U_E-NC¹ ∩ U_D-NC¹ ∩ U_E^*-NC¹`.** -/
theorem orWord_inUniformNC1 :
    InUniformNCk .uE 1 orWord ∧ InUniformNCk .uD 1 orWord ∧ InUniformNCk .uEStar 1 orWord := by
  have hE := alogtime_subset_uniform_nc1_uE orWord_inALOGTIME
  exact ⟨hE, uniform_nck_uE_subset_uD hE, uniform_nck_uE_subset_uEStar (le_refl 1) hE⟩

/-- **`AND_n ∈ U_E-NC¹ ∩ U_D-NC¹ ∩ U_E^*-NC¹`.** -/
theorem andWord_inUniformNC1 :
    InUniformNCk .uE 1 andWord ∧ InUniformNCk .uD 1 andWord ∧ InUniformNCk .uEStar 1 andWord := by
  have hE := alogtime_subset_uniform_nc1_uE andWord_inALOGTIME
  exact ⟨hE, uniform_nck_uE_subset_uD hE, uniform_nck_uE_subset_uEStar (le_refl 1) hE⟩

/-- **`PARITY_n ∈ U_E-NC¹ ∩ U_D-NC¹ ∩ U_E^*-NC¹`.** -/
theorem parityWord_inUniformNC1 :
    InUniformNCk .uE 1 AC0ParityLowerBound.parityWord ∧
    InUniformNCk .uD 1 AC0ParityLowerBound.parityWord ∧
    InUniformNCk .uEStar 1 AC0ParityLowerBound.parityWord := by
  have hE := alogtime_subset_uniform_nc1_uE parityWord_inALOGTIME
  exact ⟨hE, uniform_nck_uE_subset_uD hE, uniform_nck_uE_subset_uEStar (le_refl 1) hE⟩

/-- Constant 1-gate `RuzzoCircuit` on `n` inputs outputting `b`. -/
def constCircuit (n : Nat) (b : Bool) : RuzzoCircuit n where
  size := 1
  size_pos := by omega
  gate := fun _ => ⟨if b then .constTrue else .constFalse, 0, 0⟩
  acyclic := by intro g _; cases b <;> trivial

/-- `constCircuit n b` evaluates to `b` on every input vector. -/
theorem constCircuit_eval (n : Nat) (b : Bool) (x : Fin n → Bool) :
    (constCircuit n b).eval x = b := by
  cases b
  · exact (constCircuit n false).evalGate_constFalse x (constCircuit n false).size_pos rfl
  · exact (constCircuit n true).evalGate_constTrue x (constCircuit n true).size_pos rfl

/-- `constCircuit n b` has depth `0`. -/
theorem constCircuit_depth (n : Nat) (b : Bool) : (constCircuit n b).depth = 0 := by
  cases b
  · exact (constCircuit n false).gateDepth_leaf (constCircuit n false).size_pos (Or.inl rfl)
  · exact (constCircuit n true).gateDepth_leaf (constCircuit n true).size_pos (Or.inr (Or.inl rfl))

/-- Unary language `unaryLang f x := f x.length` depending only on input length. -/
def unaryLang (f : Nat → Bool) (x : Word) : Bool := f x.length

/-- Every unary language lies in non-uniform `NC¹` (with 1-gate constant circuits of depth `0`). -/
theorem unaryLang_inNonUniformNC1 (f : Nat → Bool) : InNonUniformNCk 1 (unaryLang f) :=
  ⟨fun n => constCircuit n (f n), 0, 0, 0, 0,
    fun x => constCircuit_eval x.length (f x.length) (wordToVec x),
    fun _ => by simp [constCircuit],
    fun n => by rw [constCircuit_depth]; exact Nat.zero_le _⟩

/-- Elementary bijection `ℕ × ℕ → ℕ` via `2^a * (2*b + 1) - 1`. -/
private def natPair (a b : Nat) : Nat := 2 ^ a * (2 * b + 1) - 1

private def natUnpairAux : Nat → Nat → Nat × Nat
  | 0, m => (0, m / 2)
  | fuel + 1, m =>
    if m % 2 = 0 then
      let p := natUnpairAux fuel (m / 2)
      (p.1 + 1, p.2)
    else (0, m / 2)

private def natUnpair (n : Nat) : Nat × Nat := natUnpairAux (n + 1) (n + 1)

private theorem natUnpairAux_spec : ∀ (fuel a b : Nat),
    2 ^ a * (2 * b + 1) ≤ fuel → natUnpairAux fuel (2 ^ a * (2 * b + 1)) = (a, b) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b h
    have := Nat.mul_pos (Nat.two_pow_pos a) (by omega : 0 < 2 * b + 1)
    omega
  | succ fuel ih =>
    intro a b h
    cases a with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul, natUnpairAux]
      have hmod : ¬ (2 * b + 1) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte]; congr 1; omega
    | succ a =>
      have hmul2 : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by rw [Nat.pow_succ]; ring
      have heven : (2 ^ (a + 1) * (2 * b + 1)) % 2 = 0 := by rw [hmul2]; omega
      have hdiv : 2 ^ (a + 1) * (2 * b + 1) / 2 = 2 ^ a * (2 * b + 1) := by rw [hmul2]; omega
      have hle : 2 ^ a * (2 * b + 1) ≤ fuel := by
        have hpos : 1 ≤ 2 ^ a * (2 * b + 1) := Nat.mul_pos (Nat.two_pow_pos a) (by omega)
        rw [hmul2] at h; omega
      simp only [natUnpairAux, heven, ↓reduceIte, hdiv, ih a b hle]

private theorem natUnpair_natPair (a b : Nat) : natUnpair (natPair a b) = (a, b) := by
  unfold natUnpair natPair
  have hpos : 1 ≤ 2 ^ a * (2 * b + 1) := Nat.mul_pos (Nat.two_pow_pos a) (by omega)
  have heq : 2 ^ a * (2 * b + 1) - 1 + 1 = 2 ^ a * (2 * b + 1) := by omega
  rw [heq]; exact natUnpairAux_spec _ a b (le_refl _)

private def encList : List Nat → Nat
  | [] => 0
  | x :: xs => natPair x (encList xs) + 1

private def decListAux : Nat → Nat → List Nat
  | 0, _ => []
  | _, 0 => []
  | fuel + 1, n + 1 =>
    let p := natUnpair n
    p.1 :: decListAux fuel p.2

private def decList (n : Nat) : List Nat := decListAux n n

private theorem decListAux_encList : ∀ (fuel : Nat) (l : List Nat),
    encList l ≤ fuel → decListAux fuel (encList l) = l := by
  intro fuel
  induction fuel with
  | zero =>
    intro l h; cases l with
    | nil => rfl
    | cons x xs => simp [encList] at h
  | succ fuel ih =>
    intro l h; cases l with
    | nil => rfl
    | cons x xs =>
      simp only [encList, decListAux, natUnpair_natPair]
      have hle : encList xs ≤ fuel := by
        have h1 : encList xs ≤ natPair x (encList xs) := by
          unfold natPair
          have hp : 1 * (2 * encList xs + 1) ≤ 2 ^ x * (2 * encList xs + 1) :=
            Nat.mul_le_mul_right _ (Nat.two_pow_pos x)
          omega
        simp only [encList] at h; omega
      rw [ih xs hle]

private theorem decList_encList (l : List Nat) : decList (encList l) = l :=
  decListAux_encList _ l (le_refl _)

private def encDetInstr {R : Nat} : DetWordInstr R → Nat
  | .accept => encList [0]
  | .reject => encList [1]
  | .branchInputBit i q0 q1 qO => encList [2, i.1, q0, q1, qO]
  | .goto q => encList [3, q]
  | .branchZero r qZ qP => encList [4, r.1, qZ, qP]
  | .branchOdd r qE qO => encList [5, r.1, qE, qO]
  | .setConst d v q => encList [6, d.1, v, q]
  | .copy d s q => encList [7, d.1, s.1, q]
  | .loadLen d q => encList [8, d.1, q]
  | .shlBit d b q => encList [9, d.1, b.toNat, q]
  | .shr d q => encList [10, d.1, q]
  | .inc d q => encList [11, d.1, q]
  | .dec d q => encList [12, d.1, q]

private def decDetInstr (R : Nat) (code : Nat) : DetWordInstr R :=
  match decList code with
  | [0] => .accept
  | [1] => .reject
  | [2, i, q0, q1, qO] => if hi : i < R then .branchInputBit ⟨i, hi⟩ q0 q1 qO else .reject
  | [3, q] => .goto q
  | [4, r, qZ, qP] => if hr : r < R then .branchZero ⟨r, hr⟩ qZ qP else .reject
  | [5, r, qE, qO] => if hr : r < R then .branchOdd ⟨r, hr⟩ qE qO else .reject
  | [6, d, v, q] => if hd : d < R then .setConst ⟨d, hd⟩ v q else .reject
  | [7, d, s, q] => if h : d < R ∧ s < R then .copy ⟨d, h.1⟩ ⟨s, h.2⟩ q else .reject
  | [8, d, q] => if hd : d < R then .loadLen ⟨d, hd⟩ q else .reject
  | [9, d, b, q] => if hd : d < R then .shlBit ⟨d, hd⟩ (b == 1) q else .reject
  | [10, d, q] => if hd : d < R then .shr ⟨d, hd⟩ q else .reject
  | [11, d, q] => if hd : d < R then .inc ⟨d, hd⟩ q else .reject
  | [12, d, q] => if hd : d < R then .dec ⟨d, hd⟩ q else .reject
  | _ => .reject

private theorem decDetInstr_encDetInstr {R : Nat} (ins : DetWordInstr R) :
    decDetInstr R (encDetInstr ins) = ins := by
  cases ins with
  | accept | reject | goto _ => simp [decDetInstr, encDetInstr, decList_encList]
  | branchInputBit i q0 q1 qO => simp [decDetInstr, encDetInstr, decList_encList, i.2]
  | branchZero r qZ qP => simp [decDetInstr, encDetInstr, decList_encList, r.2]
  | branchOdd r qE qO => simp [decDetInstr, encDetInstr, decList_encList, r.2]
  | setConst d v q => simp [decDetInstr, encDetInstr, decList_encList, d.2]
  | copy d s q => simp [decDetInstr, encDetInstr, decList_encList, d.2, s.2]
  | loadLen d q => simp [decDetInstr, encDetInstr, decList_encList, d.2]
  | shlBit d b q => cases b <;> simp [decDetInstr, encDetInstr, decList_encList, d.2]
  | shr d q => simp [decDetInstr, encDetInstr, decList_encList, d.2]
  | inc d q => simp [decDetInstr, encDetInstr, decList_encList, d.2]
  | dec d q => simp [decDetInstr, encDetInstr, decList_encList, d.2]

private def encDetSpec (M : DetWordMachine) (k cT dT : Nat) : Nat :=
  encList [M.numRegs, encList (M.prog.map encDetInstr), k, cT, dT]

private def decDetSpec (code : Nat) : DetWordMachine × Nat × Nat × Nat :=
  match decList code with
  | [R, progCode, k, cT, dT] => (⟨R, (decList progCode).map (decDetInstr R)⟩, k, cT, dT)
  | _ => (⟨0, []⟩, 0, 0, 0)

private theorem decDetSpec_encDetSpec (M : DetWordMachine) (k cT dT : Nat) :
    decDetSpec (encDetSpec M k cT dT) = (M, k, cT, dT) := by
  simp only [decDetSpec, encDetSpec, decList_encList, List.map_map]
  have hmap : (decDetInstr M.numRegs ∘ encDetInstr) = id := funext decDetInstr_encDetInstr
  rw [hmap, List.map_id]

/-- Diagonal bit function flipping every polynomial-time `DetWordMachine` on `0^n`. -/
def diagUnaryBit (n : Nat) : Bool :=
  let (M, k, cT, dT) := decDetSpec n
  !(M.eval (List.replicate n false) (cT * (n + 1) ^ k + dT) (initWordCfg M.numRegs))

/-- The diagonal unary language `unaryLang diagUnaryBit` is outside `InDetP`. -/
theorem diagUnary_not_inDetP : ¬ InDetP (unaryLang diagUnaryBit) := by
  rintro ⟨k, M, cT, dT, hdec⟩
  let n := encDetSpec M k cT dT
  have h1 := (hdec (List.replicate n false)).2
  simp only [List.length_replicate, unaryLang] at h1
  have h2 : diagUnaryBit n = !(M.eval (List.replicate n false) (cT * (n + 1) ^ k + dT) (initWordCfg M.numRegs)) := by
    unfold diagUnaryBit; rw [decDetSpec_encDetSpec]
  rw [h2] at h1
  cases hval : M.eval (List.replicate n false) (cT * (n + 1) ^ k + dT) (initWordCfg M.numRegs) <;> simp [hval] at h1

/-- **Strict Non-Uniformity Separation (`U_E^*-NC ⊊ NonUniformNC` and `U_D-NC ⊊ NonUniformNC`):**
the diagonal unary language `unaryLang diagUnaryBit` lies in non-uniform `NC¹` (size `1`, depth `0`)
yet outside `InDetP`, hence outside `U_E^*-NC`, `U_D-NC`, and `U_E-NC`. -/
theorem ruzzo81_uniform_nc_strict_subset_nonUniform_nc :
    ∃ L : Word → Bool,
      InNonUniformNCk 1 L ∧ InNonUniformNC L ∧ ¬ InDetP L ∧
      ¬ InUniformNC .uEStar L ∧ ¬ InUniformNC .uD L ∧ ¬ InUniformNC .uE L := by
  refine ⟨unaryLang diagUnaryBit, unaryLang_inNonUniformNC1 diagUnaryBit,
    ⟨1, le_refl 1, unaryLang_inNonUniformNC1 diagUnaryBit⟩, diagUnary_not_inDetP, ?_, ?_, ?_⟩
  · intro h; exact diagUnary_not_inDetP (ruzzo81_nc_hierarchy_and_logspace_inclusions.2.2.2.2.2.2.2.2.2.1 _ h)
  · intro h; exact diagUnary_not_inDetP (ruzzo81_nc_hierarchy_and_logspace_inclusions.2.2.2.2.2.2.2.2.2.2 _ h)
  · rintro ⟨k, hk, h⟩
    exact diagUnary_not_inDetP (ruzzo81_nc_hierarchy_and_logspace_inclusions.2.2.2.2.2.2.2.2.2.2 _
      ⟨k, hk, uniform_nck_uE_subset_uD h⟩)

/-! ## Section 5: Live Cross-Module Bridges & Master Atlas Summary (`ruzzo81_atlas`) -/

/-- Single-input-variable `RuzzoCircuit` on `n` inputs reading `x[v]` (or `false` if `n ≤ v`). -/
def varCircuit (n v : Nat) : RuzzoCircuit n where
  size := 1
  size_pos := by omega
  gate := fun _ => ⟨if v < n then .input v else .constFalse, 0, 0⟩
  acyclic := by
    intro g _
    dsimp only
    split_ifs with h
    · exact h
    · trivial

/-- `varCircuit n v` evaluates to `x[v]` when `v < n` and `false` otherwise. -/
theorem varCircuit_eval (n v : Nat) (x : Fin n → Bool) :
    (varCircuit n v).eval x = if hv : v < n then x ⟨v, hv⟩ else false := by
  by_cases hv : v < n
  · simp only [hv, ↓reduceDIte]
    exact (varCircuit n v).evalGate_input x (varCircuit n v).size_pos (by simp [varCircuit, hv]) hv
  · simp only [hv, ↓reduceDIte]
    exact (varCircuit n v).evalGate_constFalse x (varCircuit n v).size_pos (by simp [varCircuit, hv])

/-- `varCircuit n v` has depth `0`. -/
theorem varCircuit_depth (n v : Nat) : (varCircuit n v).depth = 0 := by
  by_cases hv : v < n
  · exact (varCircuit n v).gateDepth_leaf (varCircuit n v).size_pos (Or.inr (Or.inr ⟨v, by simp [varCircuit, hv]⟩))
  · exact (varCircuit n v).gateDepth_leaf (varCircuit n v).size_pos (Or.inl (by simp [varCircuit, hv]))

/-- Compile any binary propositional formula `φ : BForm` to a `RuzzoCircuit n`. -/
def bFormToRuzzoCircuit (n : Nat) : PNP.FregeTreeAndDepth.BForm → RuzzoCircuit n
  | .var v => varCircuit n v
  | .bot => constCircuit n false
  | .top => constCircuit n true
  | .neg φ => negCircuit (bFormToRuzzoCircuit n φ)
  | .and φ ψ => andCircuit (bFormToRuzzoCircuit n φ) (bFormToRuzzoCircuit n ψ)
  | .or φ ψ => orCircuit (bFormToRuzzoCircuit n φ) (bFormToRuzzoCircuit n ψ)
  | .imp φ ψ => orCircuit (negCircuit (bFormToRuzzoCircuit n φ)) (bFormToRuzzoCircuit n ψ)

/-- Semantic correctness of `bFormToRuzzoCircuit`. -/
theorem bFormToRuzzoCircuit_eval (n : Nat) (x : Fin n → Bool) :
    ∀ φ : PNP.FregeTreeAndDepth.BForm,
      (bFormToRuzzoCircuit n φ).eval x = φ.bEval (fun v => if hv : v < n then x ⟨v, hv⟩ else false)
  | .var v => varCircuit_eval n v x
  | .bot => constCircuit_eval n false x
  | .top => constCircuit_eval n true x
  | .neg φ => by
    simp only [bFormToRuzzoCircuit, negCircuit_eval, PNP.FregeTreeAndDepth.BForm.bEval,
      bFormToRuzzoCircuit_eval n x φ]
  | .and φ ψ => by
    simp only [bFormToRuzzoCircuit, andCircuit_eval, PNP.FregeTreeAndDepth.BForm.bEval,
      bFormToRuzzoCircuit_eval n x φ, bFormToRuzzoCircuit_eval n x ψ]
  | .or φ ψ => by
    simp only [bFormToRuzzoCircuit, orCircuit_eval, PNP.FregeTreeAndDepth.BForm.bEval,
      bFormToRuzzoCircuit_eval n x φ, bFormToRuzzoCircuit_eval n x ψ]
  | .imp φ ψ => by
    simp only [bFormToRuzzoCircuit, orCircuit_eval, negCircuit_eval, PNP.FregeTreeAndDepth.BForm.bEval,
      bFormToRuzzoCircuit_eval n x φ, bFormToRuzzoCircuit_eval n x ψ]

/-- Size bound `(bFormToRuzzoCircuit n φ).size ≤ 2 ^ (2 * φ.bDepth + 2)`. -/
theorem bFormToRuzzoCircuit_size_le (n : Nat) :
    ∀ φ : PNP.FregeTreeAndDepth.BForm, (bFormToRuzzoCircuit n φ).size ≤ 2 ^ (2 * φ.bDepth + 2)
  | .var _ => by simp [bFormToRuzzoCircuit, varCircuit, PNP.FregeTreeAndDepth.BForm.bDepth]
  | .bot => by simp [bFormToRuzzoCircuit, constCircuit, PNP.FregeTreeAndDepth.BForm.bDepth]
  | .top => by simp [bFormToRuzzoCircuit, constCircuit, PNP.FregeTreeAndDepth.BForm.bDepth]
  | .neg φ => by
    have h := bFormToRuzzoCircuit_size_le n φ
    simp only [bFormToRuzzoCircuit, negCircuit, PNP.FregeTreeAndDepth.BForm.bDepth]
    have hpow : 2 ^ (2 * (φ.bDepth + 1) + 2) = 4 * 2 ^ (2 * φ.bDepth + 2) := by
      rw [show 2 * (φ.bDepth + 1) + 2 = (2 * φ.bDepth + 2) + 2 by omega, Nat.pow_add]; ring
    have hpos : 1 ≤ 2 ^ (2 * φ.bDepth + 2) := Nat.two_pow_pos _
    omega
  | .and φ ψ => by
    have h1 := le_trans (bFormToRuzzoCircuit_size_le n φ)
      (Nat.pow_le_pow_right (by omega) (by have := le_max_left φ.bDepth ψ.bDepth; omega :
        2 * φ.bDepth + 2 ≤ 2 * max φ.bDepth ψ.bDepth + 2))
    have h2 := le_trans (bFormToRuzzoCircuit_size_le n ψ)
      (Nat.pow_le_pow_right (by omega) (by have := le_max_right φ.bDepth ψ.bDepth; omega :
        2 * ψ.bDepth + 2 ≤ 2 * max φ.bDepth ψ.bDepth + 2))
    have hm : max (bFormToRuzzoCircuit n φ).size (bFormToRuzzoCircuit n ψ).size ≤
        2 ^ (2 * max φ.bDepth ψ.bDepth + 2) := max_le h1 h2
    simp only [bFormToRuzzoCircuit, andCircuit, binOpCircuit, PNP.FregeTreeAndDepth.BForm.bDepth]
    have hpow : 2 ^ (2 * (max φ.bDepth ψ.bDepth + 1) + 2) = 4 * 2 ^ (2 * max φ.bDepth ψ.bDepth + 2) := by
      rw [show 2 * (max φ.bDepth ψ.bDepth + 1) + 2 = (2 * max φ.bDepth ψ.bDepth + 2) + 2 by omega, Nat.pow_add]; ring
    have hpos : 1 ≤ 2 ^ (2 * max φ.bDepth ψ.bDepth + 2) := Nat.two_pow_pos _
    omega
  | .or φ ψ => by
    have h1 := le_trans (bFormToRuzzoCircuit_size_le n φ)
      (Nat.pow_le_pow_right (by omega) (by have := le_max_left φ.bDepth ψ.bDepth; omega :
        2 * φ.bDepth + 2 ≤ 2 * max φ.bDepth ψ.bDepth + 2))
    have h2 := le_trans (bFormToRuzzoCircuit_size_le n ψ)
      (Nat.pow_le_pow_right (by omega) (by have := le_max_right φ.bDepth ψ.bDepth; omega :
        2 * ψ.bDepth + 2 ≤ 2 * max φ.bDepth ψ.bDepth + 2))
    have hm : max (bFormToRuzzoCircuit n φ).size (bFormToRuzzoCircuit n ψ).size ≤
        2 ^ (2 * max φ.bDepth ψ.bDepth + 2) := max_le h1 h2
    simp only [bFormToRuzzoCircuit, orCircuit, binOpCircuit, PNP.FregeTreeAndDepth.BForm.bDepth]
    have hpow : 2 ^ (2 * (max φ.bDepth ψ.bDepth + 1) + 2) = 4 * 2 ^ (2 * max φ.bDepth ψ.bDepth + 2) := by
      rw [show 2 * (max φ.bDepth ψ.bDepth + 1) + 2 = (2 * max φ.bDepth ψ.bDepth + 2) + 2 by omega, Nat.pow_add]; ring
    have hpos : 1 ≤ 2 ^ (2 * max φ.bDepth ψ.bDepth + 2) := Nat.two_pow_pos _
    omega
  | .imp φ ψ => by
    have h1 := le_trans (bFormToRuzzoCircuit_size_le n φ)
      (Nat.pow_le_pow_right (by omega) (by have := le_max_left φ.bDepth ψ.bDepth; omega :
        2 * φ.bDepth + 2 ≤ 2 * max φ.bDepth ψ.bDepth + 2))
    have h2 := le_trans (bFormToRuzzoCircuit_size_le n ψ)
      (Nat.pow_le_pow_right (by omega) (by have := le_max_right φ.bDepth ψ.bDepth; omega :
        2 * ψ.bDepth + 2 ≤ 2 * max φ.bDepth ψ.bDepth + 2))
    have hm : max ((bFormToRuzzoCircuit n φ).size + 1) (bFormToRuzzoCircuit n ψ).size ≤
        2 ^ (2 * max φ.bDepth ψ.bDepth + 2) + 1 := max_le (by omega) (by omega)
    simp only [bFormToRuzzoCircuit, orCircuit, negCircuit, binOpCircuit, PNP.FregeTreeAndDepth.BForm.bDepth]
    have hpow : 2 ^ (2 * (max φ.bDepth ψ.bDepth + 1) + 2) = 4 * 2 ^ (2 * max φ.bDepth ψ.bDepth + 2) := by
      rw [show 2 * (max φ.bDepth ψ.bDepth + 1) + 2 = (2 * max φ.bDepth ψ.bDepth + 2) + 2 by omega, Nat.pow_add]; ring
    have hpos : 4 ≤ 2 ^ (2 * max φ.bDepth ψ.bDepth + 2) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2 * max φ.bDepth ψ.bDepth + 2)
    omega

/-- Depth bound `(bFormToRuzzoCircuit n φ).depth ≤ 2 * φ.bDepth`. -/
theorem bFormToRuzzoCircuit_depth_le (n : Nat) :
    ∀ φ : PNP.FregeTreeAndDepth.BForm, (bFormToRuzzoCircuit n φ).depth ≤ 2 * φ.bDepth
  | .var v => by rw [bFormToRuzzoCircuit, varCircuit_depth]; exact Nat.zero_le _
  | .bot => by rw [bFormToRuzzoCircuit, constCircuit_depth]; exact Nat.zero_le _
  | .top => by rw [bFormToRuzzoCircuit, constCircuit_depth]; exact Nat.zero_le _
  | .neg φ => by
    have h := bFormToRuzzoCircuit_depth_le n φ
    rw [bFormToRuzzoCircuit, negCircuit_depth, PNP.FregeTreeAndDepth.BForm.bDepth]; omega
  | .and φ ψ => by
    have h1 := bFormToRuzzoCircuit_depth_le n φ; have h2 := bFormToRuzzoCircuit_depth_le n ψ
    rw [bFormToRuzzoCircuit, andCircuit_depth, PNP.FregeTreeAndDepth.BForm.bDepth]; omega
  | .or φ ψ => by
    have h1 := bFormToRuzzoCircuit_depth_le n φ; have h2 := bFormToRuzzoCircuit_depth_le n ψ
    rw [bFormToRuzzoCircuit, orCircuit_depth, PNP.FregeTreeAndDepth.BForm.bDepth]; omega
  | .imp φ ψ => by
    have h1 := bFormToRuzzoCircuit_depth_le n φ; have h2 := bFormToRuzzoCircuit_depth_le n ψ
    rw [bFormToRuzzoCircuit, orCircuit_depth, negCircuit_depth, PNP.FregeTreeAndDepth.BForm.bDepth]; omega

/-- **Bridge 1 (`PNP.BasisFormulaBalancing` → Non-Uniform `NC¹`):** Any language computed by a
polynomial-size family of `BasisForm B` formulas over an arbitrary finite Boolean basis `B` lies in
`InNonUniformNCk 1`, via Spira/dyadic formula balancing (`dyadicToBForm`). -/
theorem bridge_basisFormulaBalancing_to_nonUniformNC1
    {B : PNP.GeneralFregeRobustness.ConnectiveSig} {L : Word → Bool}
    (φ : Nat → PNP.GeneralFregeRobustness.BasisForm B)
    (c k : Nat)
    (hsz : ∀ n, (φ n).formSize ≤ c * (n + 1) ^ k + 1)
    (hev : ∀ x : Word, (φ x.length).eval (fun v => if hv : v < x.length then x[v] else false) = L x) :
    InNonUniformNCk 1 L := by
  let F : CircuitFamily := fun n => bFormToRuzzoCircuit n (PNP.BasisFormulaBalancing.dyadicToBForm (φ n))
  let cT := 2 * (12 + 3 * B.maxArity) * (k + 1)
  let dT := 2 * (12 + 3 * B.maxArity) * (bitWidth (c + 2) + 1)
  have hbDepth_le : ∀ n, 2 * (PNP.BasisFormulaBalancing.dyadicToBForm (φ n)).bDepth ≤ cT * bitWidth n + dT := by
    intro n
    have hb := (PNP.BasisFormulaBalancing.dyadicToBForm_bounds (φ n)).1
    have h2 : (φ n).formSize ≤ (c + 2) * (n + 1) ^ k := by
      have hpos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos n)
      have := hsz n; nlinarith
    have hlog : Nat.log2 (φ n).formSize ≤ (k + 1) * bitWidth n + (bitWidth (c + 2) + 1) := by
      have hlt : (φ n).formSize < 2 ^ ((k + 1) * bitWidth n + (bitWidth (c + 2) + 1)) := by
        have hbw : n + 1 ≤ 2 ^ bitWidth n := Nat.succ_le_of_lt (lt_two_pow_bitWidth n)
        have hp : (n + 1) ^ k ≤ 2 ^ (k * bitWidth n) := by
          rw [Nat.mul_comm k _, Nat.pow_mul]; exact Nat.pow_le_pow_left hbw k
        have hc2 : c + 2 < 2 ^ bitWidth (c + 2) := lt_two_pow_bitWidth (c + 2)
        have hmul : (c + 2) * (n + 1) ^ k < 2 ^ bitWidth (c + 2) * 2 ^ (k * bitWidth n) := by
          have := Nat.two_pow_pos (k * bitWidth n); nlinarith
        rw [← Nat.pow_add] at hmul
        refine lt_of_le_of_lt h2 (lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) ?_))
        have hdist : (k + 1) * bitWidth n = k * bitWidth n + bitWidth n := by ring
        omega
      have hpos_exp : 0 < (k + 1) * bitWidth n + (bitWidth (c + 2) + 1) := by omega
      have hbw_le := bitWidth_le_of_lt_two_pow hpos_exp hlt
      rw [bitWidth] at hbw_le; omega
    have hmul := Nat.mul_le_mul_left (2 * (12 + 3 * B.maxArity)) hlog
    dsimp [cT, dT]; nlinarith
  refine ⟨F, cT, dT + 2, cT, dT, ?_, ?_, ?_⟩
  · intro x
    dsimp [F]
    rw [bFormToRuzzoCircuit_eval, PNP.BasisFormulaBalancing.bEval_dyadicToBForm]
    simpa [wordToVec] using hev x
  · intro n
    dsimp [F]
    refine le_trans (bFormToRuzzoCircuit_size_le n _) (Nat.pow_le_pow_right (by omega) ?_)
    have := hbDepth_le n; omega
  · intro n
    dsimp [F]; rw [Nat.pow_one]
    exact le_trans (bFormToRuzzoCircuit_depth_le n _) (hbDepth_le n)

/-- **Bridge 2 (`PNP.AC0ParityLowerBound` — `AC⁰ ⊊ U_E-NC¹ ⊆ U_D-NC¹`):** `parityWord` is in
`U_E-NC¹` (and `U_D-NC¹`), whereas no polynomial-size constant-depth `AC0Circuit` family computes
`parityWord`. -/
theorem bridge_ac0_strict_subset_uniform_nc1 :
    InUniformNCk .uE 1 AC0ParityLowerBound.parityWord ∧
    InUniformNCk .uD 1 AC0ParityLowerBound.parityWord ∧
    ∀ (d A k : Nat) (C : Nat → AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (C n).eval x = AC0ParityLowerBound.parityWord x) :=
  ⟨parityWord_inUniformNC1.1, parityWord_inUniformNC1.2.1, AC0ParityLowerBound.parity_not_in_AC0⟩

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE` vs Uniform `NC`):** Every language in `U_E^*-NC`
(equivalently `U_D-NC`) lies in deterministic polynomial time `InDetP`, contrasted with the
non-existence of a uniform polynomial-time QBF solver across collapsing oracles. -/
theorem bridge_selfReduciblePSPACE_vs_uniformNC :
    (∀ L, InUniformNC .uEStar L → InDetP L) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨ruzzo81_nc_hierarchy_and_logspace_inclusions.2.2.2.2.2.2.2.2.2.1,
    SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-- **Bridge 4 (`PNP.SATTimeSpaceTradeoff` vs Ruzzo `ATISP`):** Pairs Fortnow–Williams–Santhanam
time-space lower bounds (`c² < 2`, `c³ < 2`) with Ruzzo's `ATISP` resource-inclusion engines
(`ATISP ⊆ DetDSPACE`, `ATISP ⊆ DetDTIME((T+1) 2^{O(S)})`, `NL ⊆ ATISP(log² n, log n)`). -/
theorem bridge_satTimeSpaceTradeoff_vs_atisp :
    (∀ {T S : Nat → Nat} {L : Word → Bool}, InATISP T S L →
      InDetDSPACE (fun n => T n + S n + bitWidth n) L) ∧
    (∀ {T S : Nat → Nat} {L : Word → Bool}, InATISP T S L →
      ∃ c : Nat, InDetDTIME (fun n => (T n + 1) * 2 ^ (c * S n)) L) ∧
    (∀ {L : Word → Bool}, InNL L → InATISP (fun n => (bitWidth n) ^ 2) bitWidth L) ∧
    (∀ {Lang : Type} (sys : SATTimeSpaceTradeoff.TimeSpaceSystem Lang) (_ : sys.D = 1)
      {c : ℚ} (_ : 0 ≤ c), SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 2 < 2 → False) ∧
    (∀ {Lang : Type} (sys : SATTimeSpaceTradeoff.TimeSpaceSystem Lang) (_ : sys.D = 1)
      {c : ℚ} (_ : 0 ≤ c), SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 3 < 2 → False) :=
  ⟨fun h => atisp_subset_detDSPACE h,
    fun h => atisp_subset_detDTIME h,
    fun h => nl_subset_atisp_log_sq h,
    fun {_} sys hD {_} hc hsat hc2 => SATTimeSpaceTradeoff.one_round_c_squared_lt_two sys hD hc hsat hc2,
    fun {_} sys hD {_} hc hsat hc3 => SATTimeSpaceTradeoff.two_round_c_cubed_lt_two sys hD hc hsat hc3⟩

/-- **Bridge 5 (`PNP.CKSAPTimeEqPSPACETheorem` vs Uniform/Non-Uniform `NC`):** Pairs the
Chandra–Kozen–Stockmeyer (1981) alternating-machine simulations (`APTIME ⊆ PSPACE`,
`PSPACE ⊆ NPSPACE`, complement closure of `APTIME`) with the Ruzzo diagonal separation
`U_E^*-NC ⊊ NonUniformNC`. -/
theorem bridge_cksAlternation_vs_uniformNC :
    (∃ L : Word → Bool, InNonUniformNCk 1 L ∧ ¬ InUniformNC .uEStar L ∧ ¬ InDetP L) ∧
    (∀ L, CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
        CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
        ∀ t' q, CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
          (x.length ^ k + k) [] t' q →
          q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
            ∃ d, CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
              d.size ≤ x.length ^ k + k + 1) ∧
    (∀ L, CKSAPTimeEqPSPACETheorem.PSPACE L → CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, CKSAPTimeEqPSPACETheorem.APTIME L →
      CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) := by
  obtain ⟨L, hNU1, _, hNotP, hNotUE, _, _⟩ := ruzzo81_uniform_nc_strict_subset_nonUniform_nc
  exact ⟨⟨L, hNU1, hNotUE, hNotP⟩, CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations⟩

/-- **Master Ruzzo (1981) Uniform Circuit Complexity Atlas Theorem:** bundles the core Ruzzo
characterizations (`U_E-NC¹ = U_E^*-NC¹ = ALOGTIME`, `U_D-NC^k = U_E^*-NC^k = ATISP(log^k n, log n)`
for `k ≥ 2`), simultaneous-resource inclusions (`ALOGTIME ⊆ DetL`, `L ⊆ NL ⊆ U_D-NC²`,
`U_D-NC ⊆ DetP`), concrete `U_E-NC¹` witnesses (`OR`, `AND`, `PARITY`), the strict separations
`AC⁰ ⊊ U_E-NC¹` and `U_E^*-NC ⊊ NonUniformNC`, and all five cross-module bridges. -/
theorem ruzzo81_atlas :
    (∀ L, InUniformNCk .uE 1 L ↔ InALOGTIME L) ∧
    (∀ L, InUniformNCk .uEStar 1 L ↔ InALOGTIME L) ∧
    (∀ k ≥ 2, ∀ L, InUniformNCk .uD k L ↔ InATISP (fun n => (bitWidth n) ^ k) bitWidth L) ∧
    (∀ k ≥ 2, ∀ L, InUniformNCk .uD k L ↔ InUniformNCk .uEStar k L) ∧
    (∀ L, InALOGTIME L → InDetL L) ∧
    (∀ L, InL L → InNL L) ∧
    (∀ L, InNL L → InUniformNCk .uD 2 L) ∧
    (∀ L, InUniformNC .uD L → InDetP L) ∧
    (InUniformNCk .uE 1 orWord ∧ InUniformNCk .uE 1 andWord ∧
      InUniformNCk .uE 1 AC0ParityLowerBound.parityWord) ∧
    (∃ L, InNonUniformNCk 1 L ∧ ¬ InUniformNC .uEStar L ∧ ¬ InDetP L) :=
  ⟨fun L => (ruzzo81_uniform_nc1_eq_alogtime L).1,
    fun L => (ruzzo81_uniform_nc1_eq_alogtime L).2.1,
    fun _ hk L => (ruzzo81_uniform_nc_k_eq_atisp hk L).1,
    fun _ hk L => (ruzzo81_uniform_nck_collapse hk L).1,
    fun _ => alogtime_subset_detL,
    fun _ => inL_subset_inNL,
    fun L hNL => (ruzzo81_uniform_nc_k_eq_atisp (le_refl 2) L).1.mpr (nl_subset_atisp_log_sq hNL),
    ruzzo81_nc_hierarchy_and_logspace_inclusions.2.2.2.2.2.2.2.2.2.2,
    ⟨orWord_inUniformNC1.1, andWord_inUniformNC1.1, parityWord_inUniformNC1.1⟩,
    bridge_cksAlternation_vs_uniformNC.1⟩

end PNP.UniformCircuitComplexityRuzzo81Atlas
