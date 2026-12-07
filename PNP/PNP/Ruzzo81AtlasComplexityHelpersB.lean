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
import PNP.Ruzzo81AtlasComplexityHelpers

/-!
# Ruzzo (1981) Complexity Helpers (Part B): `ATISP(T, S) ⊆ DetDTIME((T+1) 2^{O(S)})`

Continuation of `PNP.Ruzzo81AtlasComplexityHelpers` containing the per-cell step specification
(`dpDet_cellStep_spec`), full dynamic-programming simulation theorem (`dpDetSim_spec`), and the
exported simultaneous time-space inclusion `atisp_subset_detDTIME`.
-/

set_option autoImplicit false

namespace PNP.Ruzzo81AtlasComplexityHelpersB

open PNP.Ruzzo81UniformCircuitCore
open PNP.Ruzzo81CircuitATMSimulationCore
open PNP.Ruzzo81UniformNCCharacterizationTheorem
open PNP.Ruzzo81AtlasHelpers
open PNP.Ruzzo81AtlasSimHelpers
open PNP.Ruzzo81AtlasComplexityHelpers

private theorem lt27_0 : 0 < 27 := by decide
private abbrev dpR0 {R : Nat} : Fin (27 + R) := ⟨0, Nat.lt_add_right R lt27_0⟩
private theorem lt27_1 : 1 < 27 := by decide
private abbrev dpR1 {R : Nat} : Fin (27 + R) := ⟨1, Nat.lt_add_right R lt27_1⟩
private theorem lt27_2 : 2 < 27 := by decide
private abbrev dpR2 {R : Nat} : Fin (27 + R) := ⟨2, Nat.lt_add_right R lt27_2⟩
private theorem lt27_3 : 3 < 27 := by decide
private abbrev dpR3 {R : Nat} : Fin (27 + R) := ⟨3, Nat.lt_add_right R lt27_3⟩
private theorem lt27_4 : 4 < 27 := by decide
private abbrev dpR4 {R : Nat} : Fin (27 + R) := ⟨4, Nat.lt_add_right R lt27_4⟩
private theorem lt27_5 : 5 < 27 := by decide
private abbrev dpR5 {R : Nat} : Fin (27 + R) := ⟨5, Nat.lt_add_right R lt27_5⟩
private theorem lt27_6 : 6 < 27 := by decide
private abbrev dpR6 {R : Nat} : Fin (27 + R) := ⟨6, Nat.lt_add_right R lt27_6⟩
private theorem lt27_7 : 7 < 27 := by decide
private abbrev dpR7 {R : Nat} : Fin (27 + R) := ⟨7, Nat.lt_add_right R lt27_7⟩
private theorem lt27_8 : 8 < 27 := by decide
private abbrev dpR8 {R : Nat} : Fin (27 + R) := ⟨8, Nat.lt_add_right R lt27_8⟩
private theorem lt27_9 : 9 < 27 := by decide
private abbrev dpR9 {R : Nat} : Fin (27 + R) := ⟨9, Nat.lt_add_right R lt27_9⟩
private theorem lt27_10 : 10 < 27 := by decide
private abbrev dpR10 {R : Nat} : Fin (27 + R) := ⟨10, Nat.lt_add_right R lt27_10⟩
private theorem lt27_11 : 11 < 27 := by decide
private abbrev dpR11 {R : Nat} : Fin (27 + R) := ⟨11, Nat.lt_add_right R lt27_11⟩
private theorem lt27_12 : 12 < 27 := by decide
private abbrev dpR12 {R : Nat} : Fin (27 + R) := ⟨12, Nat.lt_add_right R lt27_12⟩
private theorem lt27_13 : 13 < 27 := by decide
private abbrev dpR13 {R : Nat} : Fin (27 + R) := ⟨13, Nat.lt_add_right R lt27_13⟩
private theorem lt27_14 : 14 < 27 := by decide
private abbrev dpR14 {R : Nat} : Fin (27 + R) := ⟨14, Nat.lt_add_right R lt27_14⟩
private theorem lt27_15 : 15 < 27 := by decide
private abbrev dpR15 {R : Nat} : Fin (27 + R) := ⟨15, Nat.lt_add_right R lt27_15⟩
private theorem lt27_16 : 16 < 27 := by decide
private abbrev dpR16 {R : Nat} : Fin (27 + R) := ⟨16, Nat.lt_add_right R lt27_16⟩
private theorem lt27_17 : 17 < 27 := by decide
private abbrev dpR17 {R : Nat} : Fin (27 + R) := ⟨17, Nat.lt_add_right R lt27_17⟩
private theorem lt27_18 : 18 < 27 := by decide
private abbrev dpR18 {R : Nat} : Fin (27 + R) := ⟨18, Nat.lt_add_right R lt27_18⟩

private theorem dpDet_cellStep_spec (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (hP_pos : 0 < M.prog.length)
    (x : Word) (S₀ S' oPCLoop oCell oCheckDone oShift oExistJoin oUnivJoin oDetJoin oTab : Nat)
    (_hS'_pos : 1 ≤ S') (h1_lt : 1 < 2 ^ S')
    (_hS'_pow : M.prog.length * 2 ^ (M.numRegs * S₀) < 2 ^ S')
    (hS'_2N : ∀ s ≤ S₀, 2 ^ (M.prog.length * 2 ^ (M.numRegs * s)) ≤ 2 ^ S')
    (hS'_2R : ∀ s ≤ S₀, 2 ^ (M.numRegs * s) < 2 ^ S')
    (hS'_P : M.prog.length < 2 ^ S') (hS'_len : x.length < 2 ^ S')
    (hS'_const : ∀ {pc : Nat} {d : Fin M.numRegs} {v q : Nat}, M.prog[pc]? = some (.setConst d v q) → v < 2 ^ S')
    (hoPC : oPCLoop = 19) (hoCell : oCell = 22)
    (hoCh : oCheckDone = 26 + 16 * M.numRegs + 2 * M.prog.length)
    (hoSh : oShift = 44 + 16 * M.numRegs + 6 * M.prog.length)
    (hoEJ : oExistJoin = 53 + 16 * M.numRegs + 6 * M.prog.length) (hoUJ : oUnivJoin = oExistJoin + 1)
    (hoDJ : oDetJoin = 122 + 16 * M.numRegs + 10 * M.prog.length)
    (hoTab : oTab = 172 + 37 * M.numRegs + 14 * M.prog.length)
    (hbCell : dpDetHasBlock (dpDetMachine M hR_pos hP_pos) oCell (mkDPBlocks M hR_pos).bCell)
    (hbTab : dpDetHasBlock (dpDetMachine M hR_pos hP_pos) oTab
      (dpBuildArmTable (dpStepArm M (27 + M.numRegs) (le_refl _) hR_pos
        oShift oExistJoin oUnivJoin oDetJoin) 0 M.prog.length oTab))
    (hShadowZ : HasBlock (dpDetMachine M hR_pos hP_pos).toShadowATM oCell
      (zeroRegsChain (dpSimReg M.numRegs (27 + M.numRegs) (le_refl _) hR_pos) 0 M.numRegs oCell))
    (hShadowUnpack : HasBlock (dpDetMachine M hR_pos hP_pos).toShadowATM (oCell + M.numRegs + 2)
      (unpackRegsChain dpR15
        dpR14
        dpR12
        dpR13
        (dpSimReg M.numRegs (27 + M.numRegs) (le_refl _) hR_pos) 0 M.numRegs (oCell + M.numRegs + 2)))
    (hShadowDisp : HasBlock (dpDetMachine M hR_pos hP_pos).toShadowATM (oCell + 16 * M.numRegs + 3)
      (pcDispChain dpR12 8 M.prog.length
        (oCell + 16 * M.numRegs + 3) oTab (oCheckDone + 8)))
    (hBranchJoin : ∀ (isU : Bool) (s t q₀ q₁ pack : Nat) (regs : Fin (27 + M.numRegs) → Nat),
      s ≤ S₀ → q₀ ≤ M.prog.length → q₁ ≤ M.prog.length → pack < 2 ^ (M.numRegs * s) →
      regs dpR12 = q₀ → regs dpR13 = q₁ →
      regs dpR9 = pack → regs dpR11 = (if t = 0 then 0 else 1) →
      BitsMatch (regs dpR3) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).1) →
      BitsMatch (regs dpR4) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.1) →
      BitsMatch (regs dpR5) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.2) →
      Cfg.InSpace S' (if isU then oUnivJoin else oExistJoin, regs) →
      ∃ tB ≤ 42 * (M.prog.length * 2 ^ (M.numRegs * s)) + 8 * M.prog.length + 90,
        ∃ rB : Fin (27 + M.numRegs) → Nat,
          let b₀ := if q₀ < M.prog.length then dpBits M x s t (pack * M.prog.length + q₀)
            else (false, decide (t ≠ 0), true)
          let b₁ := if q₁ < M.prog.length then dpBits M x s t (pack * M.prog.length + q₁)
            else (false, decide (t ≠ 0), true)
          rB dpR16 = (if isU then b₀.1 && b₁.1 else b₀.1 || b₁.1).toNat ∧
          rB dpR17 = (b₀.2.1 && b₁.2.1).toNat ∧
          rB dpR18 = (b₀.2.2 && b₁.2.2).toNat ∧
          (∀ r : Fin (27 + M.numRegs), r.1 < 12 → rB r = regs r) ∧ Cfg.InSpace S' (oShift, rB) ∧
          (dpDetMachine M hR_pos hP_pos).RunsTo x S' tB (if isU then oUnivJoin else oExistJoin, regs) (oShift, rB))
    (hDetJoin : ∀ (s t pc' : Nat) (regs' : Fin M.numRegs → Nat) (regs : Fin (27 + M.numRegs) → Nat),
      s ≤ S₀ → regs dpR0 = s → regs dpR15 = min pc' M.prog.length →
      regs dpR11 = (if t = 0 then 0 else 1) →
      (∀ j : Fin M.numRegs, regs (dpSimReg M.numRegs (27 + M.numRegs) (le_refl _) hR_pos j.1) = regs' j) →
      (∀ j : Fin M.numRegs, regs' j < 2 ^ S') →
      BitsMatch (regs dpR3) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).1) →
      BitsMatch (regs dpR4) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.1) →
      BitsMatch (regs dpR5) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.2) →
      Cfg.InSpace S' (oDetJoin, regs) →
      ∃ tD ≤ 20 * (M.prog.length * 2 ^ (M.numRegs * s)) + 15 * M.numRegs * s +
          4 * M.prog.length + 16 * M.numRegs + 50,
        ∃ rD : Fin (27 + M.numRegs) → Nat,
          let b := if (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) then
              if pc' < M.prog.length then dpBits M x s t (packRegs s regs' * M.prog.length + pc')
              else (false, decide (t ≠ 0), true)
            else (false, false, false)
          rD dpR16 = b.1.toNat ∧ rD dpR17 = b.2.1.toNat ∧
          rD dpR18 = b.2.2.toNat ∧
          (∀ r : Fin (27 + M.numRegs), r.1 < 12 → rD r = regs r) ∧ Cfg.InSpace S' (oShift, rD) ∧
          (dpDetMachine M hR_pos hP_pos).RunsTo x S' tD (oDetJoin, regs) (oShift, rD))
    (hShiftStep : ∀ (bE bH bI : Bool) (regs : Fin (27 + M.numRegs) → Nat),
      regs dpR16 = bE.toNat → regs dpR17 = bH.toNat → regs dpR18 = bI.toNat →
      2 * regs dpR6 + bE.toNat < 2 ^ S' →
      2 * regs dpR7 + bH.toNat < 2 ^ S' →
      2 * regs dpR8 + bI.toNat < 2 ^ S' → Cfg.InSpace S' (oShift, regs) →
      let rOut := updateReg (updateReg (updateReg regs dpR6 (2 * regs dpR6 + bE.toNat))
        dpR7 (2 * regs dpR7 + bH.toNat)) dpR8 (2 * regs dpR8 + bI.toNat)
      Cfg.InSpace S' (oPCLoop, rOut) ∧ (dpDetMachine M hR_pos hP_pos).RunsTo x S' 6 (oShift, regs) (oPCLoop, rOut))
    (s t pack pc : Nat) (regs : Fin (27 + M.numRegs) → Nat)
    (hs : s ≤ S₀) (hp : pack < 2 ^ (M.numRegs * s)) (hpc : pc < M.prog.length)
    (hrS : regs dpR0 = s) (hrPow : regs dpR1 = 2 ^ (M.numRegs * s))
    (hrN : regs dpR2 = M.prog.length * 2 ^ (M.numRegs * s))
    (hrPk : regs dpR9 = pack) (hrPC : regs dpR10 = pc)
    (hrNZ : regs dpR11 = (if t = 0 then 0 else 1))
    (hE : BitsMatch (regs dpR3) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).1))
    (hH : BitsMatch (regs dpR4) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.1))
    (hI : BitsMatch (regs dpR5) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.2))
    (hNext : let N := M.prog.length * 2 ^ (M.numRegs * s); let k := N - (pack * M.prog.length + pc + 1)
      BitsMatch (regs dpR6) k (fun i => (dpBits M x s (t + 1) (N - k + i)).1) ∧
      BitsMatch (regs dpR7) k (fun i => (dpBits M x s (t + 1) (N - k + i)).2.1) ∧
      BitsMatch (regs dpR8) k (fun i => (dpBits M x s (t + 1) (N - k + i)).2.2))
    (hsp : Cfg.InSpace S' (oCell, regs)) :
    let R := M.numRegs; let P := M.prog.length; let R_H := 27 + R
    let N := P * 2 ^ (R * s); let k' := N - (pack * P + pc)
    ∃ tC ≤ N * (120 * R + 60 * P + 240), ∃ rC : Fin R_H → Nat,
      rC dpR0 = s ∧ rC dpR1 = 2 ^ (R * s) ∧ rC dpR2 = N ∧
      rC dpR3 = regs dpR3 ∧ rC dpR4 = regs dpR4 ∧
      rC dpR5 = regs dpR5 ∧ rC dpR9 = pack ∧ rC dpR10 = pc ∧
      rC dpR11 = (if t = 0 then 0 else 1) ∧
      BitsMatch (rC dpR6) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).1) ∧
      BitsMatch (rC dpR7) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.1) ∧
      BitsMatch (rC dpR8) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.2) ∧
      Cfg.InSpace S' (oPCLoop, rC) ∧ (dpDetMachine M hR_pos hP_pos).RunsTo x S' tC (oCell, regs) (oPCLoop, rC) := by
  subst hoPC hoCell hoCh hoSh hoEJ hoUJ hoDJ hoTab
  let H := dpDetMachine M hR_pos hP_pos; let R := M.numRegs; let P := M.prog.length; let R_H := 27 + R
  have hR : 27 + R ≤ R_H := le_refl _
  let rS : Fin R_H := ⟨0, by omega⟩; let rPow : Fin R_H := ⟨1, by omega⟩; let rN : Fin R_H := ⟨2, by omega⟩
  let rEval : Fin R_H := ⟨3, by omega⟩; let rHalt : Fin R_H := ⟨4, by omega⟩; let rInSp : Fin R_H := ⟨5, by omega⟩
  let rNextE : Fin R_H := ⟨6, by omega⟩; let rNextH : Fin R_H := ⟨7, by omega⟩; let rNextI : Fin R_H := ⟨8, by omega⟩
  let rPack : Fin R_H := ⟨9, by omega⟩; let rPC : Fin R_H := ⟨10, by omega⟩; let rNonZero : Fin R_H := ⟨11, by omega⟩
  let rTmp1 : Fin R_H := ⟨12, by omega⟩; let rTmp2 : Fin R_H := ⟨13, by omega⟩; let rCnt : Fin R_H := ⟨14, by omega⟩
  let rWork : Fin R_H := ⟨15, by omega⟩; let rBitE : Fin R_H := ⟨16, by omega⟩; let rBitH : Fin R_H := ⟨17, by omega⟩
  let rBitI : Fin R_H := ⟨18, by omega⟩
  let sim := dpSimReg R R_H hR hR_pos
  have hsim_inj : ∀ a b, a < R → b < R → sim a = sim b → a = b := fun a b ha hb h => by
    dsimp [sim, dpSimReg] at h; simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at h; omega
  have hsim_ge27 : ∀ a, 27 ≤ (sim a).1 := fun a => by dsimp [sim, dpSimReg]; split_ifs <;> simp
  have hsim_ne : ∀ (r : Fin R_H), r.1 < 27 → ∀ a, sim a ≠ r := fun r hr a heq => by
    have := hsim_ge27 a; rw [heq] at this; omega
  have hlt12 : ∀ {r k : Fin R_H}, r.1 < 12 → 12 ≤ k.1 → r ≠ k := fun h1 h2 heq => by rw [heq] at h1; omega
  have h12_T1 : 12 ≤ rTmp1.1 := (by decide : 12 ≤ 12); have h12_T2 : 12 ≤ rTmp2.1 := (by decide : 12 ≤ 13)
  have h12_W : 12 ≤ rWork.1 := (by decide : 12 ≤ 15); have h12_BE : 12 ≤ rBitE.1 := (by decide : 12 ≤ 16)
  have h12_BH : 12 ≤ rBitH.1 := (by decide : 12 ≤ 17); have h12_BI : 12 ≤ rBitI.1 := (by decide : 12 ≤ 18)
  let oPCLoop := 19; let oCell := 22; let oCheckDone := 26 + 16 * R + 2 * P
  let oShift := 44 + 16 * R + 6 * P; let oExistJoin := 53 + 16 * R + 6 * P; let oUnivJoin := oExistJoin + 1
  let oDetJoin := 122 + 16 * R + 10 * P; let oTab := 172 + 37 * R + 14 * P
  have hbCell' := hbCell; dsimp only [mkDPBlocks] at hbCell'
  have hbCell3 := dpDet_append_left hbCell'; have hbCell2 := dpDet_append_left hbCell3
  have hbCell1 := dpDet_append_left hbCell2
  let N := P * 2 ^ (R * s)
  have hidx_lt : pack * P + pc < N := by
    have hm := Nat.mul_le_mul_right P hp
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (R * s)) P] at hm; dsimp [N]; omega
  have hidx_le : pack * P + pc + 1 ≤ N := hidx_lt
  have hk_eq : N - (pack * P + pc) = N - (pack * P + pc + 1) + 1 := by omega
  obtain ⟨(rZ : Fin R_H → Nat), hrZz, hrZo, hspZ, sZ⟩ := zeroRegsChain_spec (H := H.toShadowATM)
    R 0 oCell x.length S' regs hShadowZ hsp (fun a b ha hb h => hsim_inj a b (by omega) (by omega) h)
  have hsZ := DetWordMachine.RunsTo.ofShadow sZ
  have hpresZ : ∀ r : Fin R_H, r.1 < 27 → rZ r = regs r := fun r hr =>
    hrZo r (fun j hj => by rw [Nat.zero_add]; exact (hsim_ne r hr j).symm)
  have hbC3' := dpDet_append_right (off' := oCell + R) hbCell1 (by dsimp only [R, oCell]; simp)
  have pC0 : H.prog[oCell + R]? = some (.copy rWork rPack (oCell + R + 1)) :=
    Nat.add_zero (oCell + R) ▸ dpDet_get? hbC3' (i := 0) rfl
  have pC1 : H.prog[oCell + R + 1]? = some (.copy rCnt rS (oCell + R + 2)) := dpDet_get? hbC3' (i := 1) rfl
  let rU0 := updateReg (updateReg rZ rWork pack) rCnt s
  have hspZ_pc : Cfg.InSpace S' (oCell + R, rZ) := hspZ
  have hspU0_1 : Cfg.InSpace S' (oCell + R + 1, updateReg rZ rWork pack) :=
    dp_inSpace_update hspZ_pc (by rw [← hrPk]; exact hsp rPack)
  have hspU0 : Cfg.InSpace S' (oCell + R + 2, rU0) := dp_inSpace_update hspU0_1 (by rw [← hrS]; exact hsp rS)
  have sC01 : H.RunsTo x S' 2 (oCell + R, rZ) (oCell + R + 2, rU0) :=
    (dpDet_single_copy hspZ_pc pC0 (by rw [hpresZ rPack (by simp [rPack]), hrPk])).trans
      (dpDet_single_copy hspU0_1 pC1
        (by change updateReg (R := R_H) rZ rWork pack rS = s
            rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rS, rWork]; omega)), hpresZ rS (by simp [rS]), hrS]))
  have hrU0z : ∀ j < R, rU0 (sim (0 + j)) = 0 := fun j hj => by
    rw [Nat.zero_add]; dsimp [rU0]
    rw [updateReg_ne _ (hsim_ne rCnt (by simp [rCnt]) j),
      updateReg_ne _ (hsim_ne rWork (by simp [rWork]) j)]; simpa [Nat.zero_add] using hrZz j hj
  have hrU0W : rU0 rWork = pack := by
    dsimp [rU0]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rWork, rCnt]; omega)), updateReg_same]
  have hrU0C : rU0 rCnt = s := updateReg_same _ _ _
  obtain ⟨(rU : Fin R_H → Nat), _, hrU_slots, hrU_o, hspU, sU⟩ := unpackRegsChain_spec (H := H.toShadowATM)
    (Fin.ne_of_val_ne (by simp [rWork, rTmp1])) (Fin.ne_of_val_ne (by simp [rWork, rTmp2]))
    (Fin.ne_of_val_ne (by simp [rTmp1, rTmp2])) (Fin.ne_of_val_ne (by simp [rCnt, rWork]))
    (Fin.ne_of_val_ne (by simp [rCnt, rTmp1])) (Fin.ne_of_val_ne (by simp [rCnt, rTmp2]))
    (fun a => ⟨hsim_ne rWork (by simp [rWork]) a, hsim_ne rCnt (by simp [rCnt]) a,
      hsim_ne rTmp1 (by simp [rTmp1]) a, hsim_ne rTmp2 (by simp [rTmp2]) a⟩)
    R 0 (oCell + R + 2) x.length S' rU0 hShadowUnpack hspU0 hrU0z
    (by rw [hrU0C]; exact le_of_lt (Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left s hR_pos)) (hS'_2R s hs)))
    (fun a b ha hb h => hsim_inj a b (by omega) (by omega) h)
  rw [hrU0C] at hrU_slots sU; rw [hrU0W] at hrU_slots
  have hsU : H.RunsTo x S' (R * (10 * s + 5)) (oCell + R + 2, rU0) (oCell + 16 * R + 2, rU) := by
    have h := DetWordMachine.RunsTo.ofShadow sU; rwa [show oCell + R + 2 + 15 * R = oCell + 16 * R + 2 by omega] at h
  have hspU' : Cfg.InSpace S' (oCell + 16 * R + 2, rU) := by
    rwa [show oCell + R + 2 + 15 * R = oCell + 16 * R + 2 by omega] at hspU
  have hpresU : ∀ r : Fin R_H, r.1 < 12 → rU r = regs r := fun r hr => by
    rw [hrU_o r (Fin.ne_of_val_ne (by dsimp [rWork]; omega))
      (Fin.ne_of_val_ne (by dsimp [rTmp1]; omega)) (Fin.ne_of_val_ne (by dsimp [rTmp2]; omega))
      (fun j _ => by rw [Nat.zero_add]; exact (hsim_ne r (by omega) j).symm)]
    dsimp [rU0]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rCnt]; omega)),
      updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rWork]; omega))]; exact hpresZ r (by omega)
  have pC2 : H.prog[oCell + 16 * R + 2]? = some (.copy rTmp1 rPC (oCell + 16 * R + 3)) :=
    dpDet_get? (dpDet_append_right hbCell3 (by dsimp only [R, oCell]; simp; omega)) (i := 0) rfl
  let rD0 : Fin R_H → Nat := updateReg rU rTmp1 pc
  have hspD0 : Cfg.InSpace S' (oCell + 16 * R + 3, rD0) := dp_inSpace_update hspU' (by omega)
  have sC2 : H.RunsTo x S' 1 (oCell + 16 * R + 2, rU) (oCell + 16 * R + 3, rD0) :=
    dpDet_single_copy hspU' pC2 (by rw [hpresU rPC (by simp [rPC]), hrPC])
  obtain ⟨tD, htD, sDisp⟩ := pcDispChain_spec (H := H.toShadowATM)
    P (oCell + 16 * R + 3) oTab (oCheckDone + 8) x.length S' rD0 hShadowDisp hspD0
  have hrD0T : rD0 rTmp1 = pc := updateReg_same _ _ _
  rw [hrD0T, ite_eq_left_iff.mpr (fun h => absurd hpc h)] at sDisp
  let rD : Fin R_H → Nat := updateReg rD0 rTmp1 (pc - P)
  have hspD : Cfg.InSpace S' (oTab + 8 * pc, rD) :=
    dp_inSpace_update hspD0 (by rw [show pc - P = 0 by omega]; exact Nat.two_pow_pos S')
  have hsDisp := DetWordMachine.RunsTo.ofShadow sDisp
  have hpresD : ∀ r : Fin R_H, r.1 < 12 → rD r = regs r := fun r hr => by
    dsimp [rD, rD0]; rw [updateReg_ne _ (by intro h; have := congrArg Fin.val h; dsimp [rTmp1] at this; omega),
      updateReg_ne _ (by intro h; have := congrArg Fin.val h; dsimp [rTmp1] at this; omega), hpresU r hr]
  have hrD_sim : ∀ j : Fin R, rD (sim j.1) = unpackReg s pack j.1 := fun j => by
    dsimp [rD, rD0]; rw [updateReg_ne _ (hsim_ne rTmp1 (by simp [rTmp1]) j.1),
      updateReg_ne _ (hsim_ne rTmp1 (by simp [rTmp1]) j.1)]; simpa [Nat.zero_add] using hrU_slots j.1 j.2
  have hbArm := dpBuildArmTable_dp (dpStepArm M R_H hR hR_pos oShift oExistJoin oUnivJoin oDetJoin)
    (fun p o => dpStepArm_length M R_H hR hR_pos oShift oExistJoin oUnivJoin oDetJoin p o) P 0 oTab pc hpc hbTab
  rw [Nat.zero_add] at hbArm
  have hmod_idx : (pack * P + pc) % P = pc := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hpc]
  have hdiv_idx : (pack * P + pc) / P = pack := by
    rw [Nat.mul_comm, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt hpc, Nat.add_zero]
  have hJoinShift : ∀ (tArm : Nat) (rOut : Fin R_H → Nat),
      let res := dpBits M x s (t + 1) (pack * P + pc)
      tArm ≤ 45 * N + 15 * R * s + 10 * P + 16 * R + 95 →
      rOut rBitE = res.1.toNat → rOut rBitH = res.2.1.toNat → rOut rBitI = res.2.2.toNat →
      (∀ r : Fin R_H, r.1 < 12 → rOut r = regs r) → Cfg.InSpace S' (oShift, rOut) →
      H.RunsTo x S' tArm (oTab + 8 * pc, rD) (oShift, rOut) →
      ∃ tC ≤ N * (120 * R + 60 * P + 240), ∃ rC : Fin R_H → Nat,
        let k' := N - (pack * P + pc)
        rC rS = s ∧ rC rPow = 2 ^ (R * s) ∧ rC rN = N ∧ rC rEval = regs rEval ∧ rC rHalt = regs rHalt ∧
        rC rInSp = regs rInSp ∧ rC rPack = pack ∧ rC rPC = pc ∧ rC rNonZero = (if t = 0 then 0 else 1) ∧
        BitsMatch (rC rNextE) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).1) ∧
        BitsMatch (rC rNextH) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.1) ∧
        BitsMatch (rC rNextI) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.2) ∧
        Cfg.InSpace S' (oPCLoop, rC) ∧ H.RunsTo x S' tC (oCell, regs) (oPCLoop, rC) := by
    intro tArm rOut res htArm hBE hBH hBI hO12 hspOut sArm
    have hNE : rOut rNextE = regs rNextE := hO12 rNextE (by simp [rNextE])
    have hNH : rOut rNextH = regs rNextH := hO12 rNextH (by simp [rNextH])
    have hNI : rOut rNextI = regs rNextI := hO12 rNextI (by simp [rNextI])
    have hk_ltN : (N - (pack * P + pc + 1)) + 1 ≤ N := by omega
    have hBmE := bitsMatch_shift_rev hk_ltN (fun i => (dpBits M x s (t + 1) i).1) (regs rNextE) hNext.1
    have hBmH := bitsMatch_shift_rev hk_ltN (fun i => (dpBits M x s (t + 1) i).2.1) (regs rNextH) hNext.2.1
    have hBmI := bitsMatch_shift_rev hk_ltN (fun i => (dpBits M x s (t + 1) i).2.2) (regs rNextI) hNext.2.2
    have hsub1 : N - (N - (pack * P + pc)) = pack * P + pc := by omega
    rw [← hk_eq, hsub1] at hBmE hBmH hBmI
    have h2N : 2 ^ (N - (pack * P + pc)) ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    have hPow2S : 2 ^ N ≤ 2 ^ S' := hS'_2N s hs
    have hspS := hShiftStep res.1 res.2.1 res.2.2 rOut hBE hBH hBI
      (by rw [hNE]; exact lt_of_lt_of_le hBmE.1 (le_trans h2N hPow2S))
      (by rw [hNH]; exact lt_of_lt_of_le hBmH.1 (le_trans h2N hPow2S))
      (by rw [hNI]; exact lt_of_lt_of_le hBmI.1 (le_trans h2N hPow2S)) hspOut
    let rC := updateReg (updateReg (updateReg rOut rNextE (2 * rOut rNextE + res.1.toNat))
      rNextH (2 * rOut rNextH + res.2.1.toNat)) rNextI (2 * rOut rNextI + res.2.2.toNat)
    have hpresC : ∀ r : Fin R_H, r.1 < 12 → r ≠ rNextE → r ≠ rNextH → r ≠ rNextI → rC r = regs r :=
      fun r hr h1 h2 h3 => by dsimp [rC]; rw [updateReg_ne _ h3, updateReg_ne _ h2, updateReg_ne _ h1, hO12 r hr]
    have hTot := ((((hsZ.trans sC01).trans hsU).trans sC2).trans hsDisp).trans (sArm.trans hspS.2)
    refine ⟨R + 2 + R * (10 * s + 5) + 1 + tD + tArm + 6, ?_, rC,
      hpresC rS (by simp [rS]) (by simp [rS, rNextE]) (by simp [rS, rNextH]) (by simp [rS, rNextI]) ▸ hrS,
      hpresC rPow (by simp [rPow]) (by simp [rPow, rNextE]) (by simp [rPow, rNextH]) (by simp [rPow, rNextI]) ▸ hrPow,
      hpresC rN (by simp [rN]) (by simp [rN, rNextE]) (by simp [rN, rNextH]) (by simp [rN, rNextI]) ▸ hrN,
      hpresC rEval (by simp [rEval]) (by simp [rEval, rNextE]) (by simp [rEval, rNextH]) (by simp [rEval, rNextI]),
      hpresC rHalt (by simp [rHalt]) (by simp [rHalt, rNextE]) (by simp [rHalt, rNextH]) (by simp [rHalt, rNextI]),
      hpresC rInSp (by simp [rInSp]) (by simp [rInSp, rNextE]) (by simp [rInSp, rNextH]) (by simp [rInSp, rNextI]),
      hpresC rPack (by simp [rPack]) (by simp [rPack, rNextE]) (by simp [rPack, rNextH]) (by simp [rPack, rNextI])
        ▸ hrPk,
      hpresC rPC (by simp [rPC]) (by simp [rPC, rNextE]) (by simp [rPC, rNextH]) (by simp [rPC, rNextI]) ▸ hrPC,
      hpresC rNonZero (by simp [rNonZero]) (by simp [rNonZero, rNextE]) (by simp [rNonZero, rNextH])
        (by simp [rNonZero, rNextI]) ▸ hrNZ,
      by dsimp [rC]; rw [updateReg_ne _ (by simp [rNextE, rNextI]), updateReg_ne _ (by simp [rNextE, rNextH]),
           updateReg_same, hNE, hsub1]; exact hBmE,
      by dsimp [rC]; rw [updateReg_ne _ (by simp [rNextH, rNextI]), updateReg_same, hNH, hsub1]; exact hBmH,
      by dsimp [rC]; rw [updateReg_same, hNI, hsub1]; exact hBmI, hspS.1, hTot⟩
    · have hNpos : 1 ≤ N := Nat.le_trans hP_pos (Nat.le_mul_of_pos_right P (Nat.two_pow_pos _))
      have hs_le_N : s ≤ N := Nat.le_trans (Nat.le_trans (le_of_lt (Nat.lt_two_pow_self (n := s)))
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left s hR_pos))) (Nat.le_mul_of_pos_left _ hP_pos)
      have h1 : 25 * R * s ≤ 25 * R * N := Nat.mul_le_mul_left (25 * R) hs_le_N
      have h2 : 12 * P ≤ 12 * P * N := Nat.le_mul_of_pos_right _ hNpos
      have h3 : 23 * R + 120 ≤ 23 * R * N + 120 * N := by
        have := Nat.mul_le_mul_left 120 hNpos; have := Nat.le_mul_of_pos_right (23 * R) hNpos; omega
      nlinarith only [h1, h2, h3, hNpos, hs_le_N, htD, htArm, show N * (120 * R + 60 * P + 240) =
        120 * R * N + 60 * P * N + 240 * N by ring, show R * (10 * s + 5) = 10 * R * s + 5 * R by ring]
  have hLeaf3 : ∀ (bE bH bI : Bool) (hres : dpBits M x s (t + 1) (pack * P + pc) = (bE, bH, bI)),
      H.prog[oTab + 8 * pc + 0]? = some (.setConst rBitE bE.toNat (oTab + 8 * pc + 1)) →
      H.prog[oTab + 8 * pc + 1]? = some (.setConst rBitH bH.toNat (oTab + 8 * pc + 2)) →
      H.prog[oTab + 8 * pc + 2]? = some (.setConst rBitI bI.toNat oShift) →
      ∃ tC ≤ N * (120 * R + 60 * P + 240), ∃ rC : Fin R_H → Nat,
        let k' := N - (pack * P + pc)
        rC rS = s ∧ rC rPow = 2 ^ (R * s) ∧ rC rN = N ∧ rC rEval = regs rEval ∧ rC rHalt = regs rHalt ∧
        rC rInSp = regs rInSp ∧ rC rPack = pack ∧ rC rPC = pc ∧ rC rNonZero = (if t = 0 then 0 else 1) ∧
        BitsMatch (rC rNextE) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).1) ∧
        BitsMatch (rC rNextH) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.1) ∧
        BitsMatch (rC rNextI) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.2) ∧
        Cfg.InSpace S' (oPCLoop, rC) ∧ H.RunsTo x S' tC (oCell, regs) (oPCLoop, rC) := by
    intro bE bH bI hres q0 q1 q2
    let r01 := updateReg rD rBitE bE.toNat; let r02 := updateReg r01 rBitH bH.toNat
    let r1 := updateReg r02 rBitI bI.toNat
    have hb01 : ∀ b : Bool, b.toNat < 2 ^ S' := fun b => by cases b <;> [exact Nat.two_pow_pos S'; exact h1_lt]
    have hsp01 : Cfg.InSpace S' (oTab + 8 * pc + 1, r01) := dp_inSpace_update hspD (hb01 bE)
    have hsp02 : Cfg.InSpace S' (oTab + 8 * pc + 2, r02) := dp_inSpace_update hsp01 (hb01 bH)
    have hsp1 : Cfg.InSpace S' (oShift, r1) := dp_inSpace_update hsp02 (hb01 bI)
    have sA : H.RunsTo x S' 1 (oTab + 8 * pc, rD) (oTab + 8 * pc + 1, r01) :=
      dpDet_single_setConst hspD (Nat.add_zero (oTab + 8 * pc) ▸ q0)
    have sB : H.RunsTo x S' 1 (oTab + 8 * pc + 1, r01) (oTab + 8 * pc + 2, r02) :=
      dpDet_single_setConst hsp01 q1
    have sC : H.RunsTo x S' 1 (oTab + 8 * pc + 2, r02) (oShift, r1) := dpDet_single_setConst hsp02 q2
    exact hJoinShift 3 r1 (by omega)
      (by rw [hres]; dsimp [r1, r02, r01]; rw [updateReg_ne _ (by simp [rBitE, rBitI]),
        updateReg_ne _ (by simp [rBitE, rBitH]), updateReg_same])
      (by rw [hres]; dsimp [r1, r02]; rw [updateReg_ne _ (by simp [rBitH, rBitI]), updateReg_same])
      (by rw [hres]; dsimp [r1]; rw [updateReg_same])
      (fun r hr => by dsimp [r1, r02, r01]; rw [updateReg_ne _ (hlt12 hr h12_BI),
        updateReg_ne _ (hlt12 hr h12_BH), updateReg_ne _ (hlt12 hr h12_BE), hpresD r hr])
      hsp1 ((sA.trans sB).trans sC)
  have hDetArm : ∀ (pc' : Nat) (regs' : Fin M.numRegs → Nat) (tPre : Nat) (rPre : Fin R_H → Nat),
      (dpBits M x s (t + 1) (pack * P + pc) =
        let sRegs := fun j : Fin M.numRegs => unpackReg s pack j.1
        let (pc'', r'') := dpDetNext M x.length pc sRegs
        if (List.finRange M.numRegs).all (fun j => decide (r'' j < 2 ^ s)) then
          if pc'' < P then dpBits M x s t (packRegs s r'' * P + pc'') else (false, decide (t ≠ 0), true)
        else (false, false, false)) →
      dpDetNext M x.length pc (fun j : Fin M.numRegs => unpackReg s pack j.1) = (pc', regs') →
      tPre ≤ 5 → rPre rWork = min pc' P → (∀ j : Fin M.numRegs, rPre (sim j.1) = regs' j) →
      (∀ j : Fin M.numRegs, regs' j < 2 ^ S') → (∀ r : Fin R_H, r.1 < 12 → rPre r = regs r) →
      Cfg.InSpace S' (oDetJoin, rPre) → H.RunsTo x S' tPre (oTab + 8 * pc, rD) (oDetJoin, rPre) →
      ∃ tC ≤ N * (120 * R + 60 * P + 240), ∃ rC : Fin R_H → Nat,
        let k' := N - (pack * P + pc)
        rC rS = s ∧ rC rPow = 2 ^ (R * s) ∧ rC rN = N ∧ rC rEval = regs rEval ∧ rC rHalt = regs rHalt ∧
        rC rInSp = regs rInSp ∧ rC rPack = pack ∧ rC rPC = pc ∧ rC rNonZero = (if t = 0 then 0 else 1) ∧
        BitsMatch (rC rNextE) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).1) ∧
        BitsMatch (rC rNextH) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.1) ∧
        BitsMatch (rC rNextI) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.2) ∧
        Cfg.InSpace S' (oPCLoop, rC) ∧ H.RunsTo x S' tC (oCell, regs) (oPCLoop, rC) := by
    intro pc' regs' tPre rPre hdp hdn htPre hrPW hrPS hrPSp hrPO hspP sPre
    obtain ⟨tDJ, htDJ, rDJ, hrDJE, hrDJH, hrDJI, hrDJO, hspDJ, sDJ⟩ :=
      hDetJoin s t pc' regs' rPre hs (hrPO rS (by simp [rS]) ▸ hrS) hrPW
        (hrPO rNonZero (by simp [rNonZero]) ▸ hrNZ) hrPS hrPSp
        (by rw [hrPO rEval (by simp [rEval])]; exact hE)
        (by rw [hrPO rHalt (by simp [rHalt])]; exact hH)
        (by rw [hrPO rInSp (by simp [rInSp])]; exact hI) hspP
    dsimp only at hdp; rw [hdn] at hdp
    exact hJoinShift (tPre + tDJ) rDJ (by change tDJ ≤ 20 * N + 15 * R * s + 4 * P + 16 * R + 50 at htDJ; omega)
      (by rw [hdp]; exact hrDJE) (by rw [hdp]; exact hrDJH) (by rw [hdp]; exact hrDJI)
      (fun r hr => by rw [hrDJO r hr, hrPO r hr]) hspDJ (sPre.trans sDJ)
  have hArm' := hbArm; unfold dpStepArm at hArm'
  cases hg : M.prog[pc]? with
  | none => exact absurd (List.getElem?_eq_none_iff.mp hg) (by omega)
  | some ins =>
    rw [hg] at hArm'
    have hdp0 : dpBits M x s (t + 1) (pack * P + pc) =
        let sRegs : Fin M.numRegs → Nat := fun j => unpackReg s pack j.1
        match some ins with
        | none => (false, true, true)
        | some .accept => (true, true, true)
        | some .reject => (false, true, true)
        | some (.checkInputBit ir exp oob) =>
          (if _hi : sRegs ir < x.length then x[sRegs ir] == exp else oob, true, true)
        | some (.branchExist q₀ q₁) =>
          let b₀ := if q₀ < P then dpBits M x s t (pack * P + q₀) else (false, decide (t ≠ 0), true)
          let b₁ := if q₁ < P then dpBits M x s t (pack * P + q₁) else (false, decide (t ≠ 0), true)
          (b₀.1 || b₁.1, b₀.2.1 && b₁.2.1, b₀.2.2 && b₁.2.2)
        | some (.branchUniv q₀ q₁) =>
          let b₀ := if q₀ < P then dpBits M x s t (pack * P + q₀) else (false, decide (t ≠ 0), true)
          let b₁ := if q₁ < P then dpBits M x s t (pack * P + q₁) else (false, decide (t ≠ 0), true)
          (b₀.1 && b₁.1, b₀.2.1 && b₁.2.1, b₀.2.2 && b₁.2.2)
        | some _ =>
          let (pc', regs') := dpDetNext M x.length pc sRegs
          if (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) then
            if pc' < P then dpBits M x s t (packRegs s regs' * P + pc') else (false, decide (t ≠ 0), true)
          else (false, false, false) := by
      rw [dpBits]; dsimp only; rw [hmod_idx, hdiv_idx, hg]; rfl
    have hUnary : ∀ (d : Fin M.numRegs) (val q' : Nat), val < 2 ^ S' →
        (dpBits M x s (t + 1) (pack * P + pc) =
          let sRegs := fun j : Fin M.numRegs => unpackReg s pack j.1
          let (pc'', r'') := dpDetNext M x.length pc sRegs
          if (List.finRange M.numRegs).all (fun j => decide (r'' j < 2 ^ s)) then
            if pc'' < P then dpBits M x s t (packRegs s r'' * P + pc'') else (false, decide (t ≠ 0), true)
          else (false, false, false)) →
        H.prog[oTab + 8 * pc + 1]? = some (.setConst rWork (min q' P) oDetJoin) →
        H.RunsTo x S' 1 (oTab + 8 * pc, rD) (oTab + 8 * pc + 1, updateReg rD (sim d.1) val) →
        dpDetNext M x.length pc (fun j => unpackReg s pack j.1) =
          (q', updateReg (fun j => unpackReg s pack j.1) d val) →
        ∃ tC ≤ N * (120 * R + 60 * P + 240), ∃ rC : Fin R_H → Nat,
          let k' := N - (pack * P + pc)
          rC rS = s ∧ rC rPow = 2 ^ (R * s) ∧ rC rN = N ∧ rC rEval = regs rEval ∧ rC rHalt = regs rHalt ∧
          rC rInSp = regs rInSp ∧ rC rPack = pack ∧ rC rPC = pc ∧ rC rNonZero = (if t = 0 then 0 else 1) ∧
          BitsMatch (rC rNextE) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).1) ∧
          BitsMatch (rC rNextH) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.1) ∧
          BitsMatch (rC rNextI) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.2) ∧
          Cfg.InSpace S' (oPCLoop, rC) ∧ H.RunsTo x S' tC (oCell, regs) (oPCLoop, rC) := by
      intro d' val q' hv hdpU h1 s01 hdn
      let sR := fun j : Fin M.numRegs => unpackReg s pack j.1
      let r1 := updateReg (updateReg rD (sim d'.1) val) rWork (min q' P)
      have hsp1 : Cfg.InSpace S' (oDetJoin, r1) :=
        dp_inSpace_update (dp_inSpace_update hspD hv) (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hS'_P)
      have s2 : H.RunsTo x S' 2 (oTab + 8 * pc, rD) (oDetJoin, r1) :=
        s01.trans (dpDet_single_setConst (dp_inSpace_update hspD hv) h1)
      exact hDetArm q' (updateReg sR d' val) 2 r1 hdpU hdn (by omega) (updateReg_same _ _ _)
        (fun j => by
          dsimp [r1]; rw [updateReg_ne _ (hsim_ne rWork (by simp [rWork]) j.1)]
          by_cases hj : j = d'
          · subst hj; simp [updateReg]
          · rw [updateReg_ne _ (fun h => hj (Fin.ext (hsim_inj j.1 d'.1 j.2 d'.2 h))),
              hrD_sim j, updateReg_ne _ hj])
        (fun j => by
          by_cases hj : j = d'
          · subst hj; simpa [updateReg] using hv
          · simp [updateReg, hj]
            exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos s))
              (le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega)
                (Nat.le_mul_of_pos_left s hR_pos)) (hS'_2R s hs))))
        (fun r hr => by
          dsimp [r1]; rw [updateReg_ne _ (by intro h; have := congrArg Fin.val h; dsimp [rWork] at this; omega),
            updateReg_ne _ (hsim_ne r (by omega) d'.1).symm, hpresD r hr]) hsp1 s2
    cases ins with
    | accept =>
      exact hLeaf3 true true true (by simpa using hdp0)
        (dpDet_get?_pad hArm' (i := 0) rfl) (dpDet_get?_pad hArm' (i := 1) rfl) (dpDet_get?_pad hArm' (i := 2) rfl)
    | reject =>
      exact hLeaf3 false true true (by simpa using hdp0)
        (dpDet_get?_pad hArm' (i := 0) rfl) (dpDet_get?_pad hArm' (i := 1) rfl) (dpDet_get?_pad hArm' (i := 2) rfl)
    | checkInputBit idx exp oob =>
      have q0 := dpDet_get?_pad hArm' (i := 0) rfl; have q1 := dpDet_get?_pad hArm' (i := 1) rfl
      have q2 := dpDet_get?_pad hArm' (i := 2) rfl; have q3 := dpDet_get?_pad hArm' (i := 3) rfl
      have q4 := dpDet_get?_pad hArm' (i := 4) rfl; have q5 := dpDet_get?_pad hArm' (i := 5) rfl
      let sR := fun j : Fin M.numRegs => unpackReg s pack j.1
      have hrDI : rD (sim idx.1) = sR idx := hrD_sim idx
      let bOut := if _hi : sR idx < x.length then x[sR idx] == exp else oob
      have hdp_eq : dpBits M x s (t + 1) (pack * P + pc) = (bOut, true, true) := by simpa [bOut, sR] using hdp0
      let rA := updateReg (updateReg (updateReg rD rBitE bOut.toNat) rBitH 1) rBitI 1
      have hspA : Cfg.InSpace S' (oShift, rA) := dp_inSpace_update (dp_inSpace_update (dp_inSpace_update hspD
        (by cases bOut <;> [exact Nat.two_pow_pos S'; exact h1_lt])) h1_lt) h1_lt
      have sA : H.RunsTo x S' 4 (oTab + 8 * pc, rD) (oShift, rA) := by
        have hPost : ∀ (q' k' : Nat) (bE : Bool)
            (pk : H.prog[oTab + 8 * pc + k']? = some (.setConst rBitE bE.toNat (oTab + 8 * pc + 4))),
            bE = bOut → H.RunsTo x S' 1 (oTab + 8 * pc, rD) (oTab + 8 * pc + k', rD) →
            H.RunsTo x S' 4 (oTab + 8 * pc, rD) (oShift, rA) := fun q' k' bE pk hbq s0 => by
          have hb_lt : bE.toNat < 2 ^ S' := by cases bE <;> [exact Nat.two_pow_pos S'; exact h1_lt]
          subst hbq
          exact ((s0.trans (dpDet_single_setConst (dp_inSpace_pc hspD) pk)).trans
            (dpDet_single_setConst (dp_inSpace_update (dp_inSpace_pc hspD) hb_lt) q4)).trans
            (dpDet_single_setConst (dp_inSpace_update (dp_inSpace_update hspD hb_lt) h1_lt) q5)
        have hq0 := Nat.add_zero (oTab + 8 * pc) ▸ q0
        by_cases hi : sR idx < x.length
        · have hs0 : H.step x (oTab + 8 * pc, rD) =
              .next (if x[sR idx] then oTab + 8 * pc + 2 else oTab + 8 * pc + 1, rD) := by
            unfold DetWordMachine.step; rw [hq0]; dsimp only
            change (if _h : rD (sim idx.1) < x.length then
              DetStepKind.next (if x[rD (sim idx.1)] then oTab + 8 * pc + 2 else oTab + 8 * pc + 1, rD)
              else DetStepKind.next (oTab + 8 * pc + 3, rD)) = _
            simp only [hrDI, hi, ↓reduceDIte]; rfl
          cases hx : x[sR idx]
          · exact hPost 0 1 (!exp) (by cases exp <;> exact q1) (by simp [bOut, hi, hx])
              (DetWordMachine.RunsTo.single hspD (by simpa [hx] using hs0))
          · exact hPost 0 2 exp (by cases exp <;> exact q2) (by simp [bOut, hi, hx])
              (DetWordMachine.RunsTo.single hspD (by simpa [hx] using hs0))
        · have hs0 : H.step x (oTab + 8 * pc, rD) = .next (oTab + 8 * pc + 3, rD) := by
            unfold DetWordMachine.step; rw [hq0]; dsimp only
            change (if _h : rD (sim idx.1) < x.length then
              DetStepKind.next (if x[rD (sim idx.1)] then oTab + 8 * pc + 2 else oTab + 8 * pc + 1, rD)
              else DetStepKind.next (oTab + 8 * pc + 3, rD)) = _
            simp only [hrDI, hi, ↓reduceDIte]; rfl
          exact hPost 0 3 oob (by cases oob <;> exact q3) (by simp [bOut, hi]) (DetWordMachine.RunsTo.single hspD hs0)
      exact hJoinShift 4 rA (by omega)
        (by rw [hdp_eq]; dsimp [rA]; rw [updateReg_ne _ (by simp [rBitE, rBitI]),
          updateReg_ne _ (by simp [rBitE, rBitH]), updateReg_same])
        (by rw [hdp_eq]; dsimp [rA]; rw [updateReg_ne _ (by simp [rBitH, rBitI]), updateReg_same])
        (by rw [hdp_eq]; dsimp [rA]; rw [updateReg_same])
        (fun r hr => by dsimp [rA]; rw [updateReg_ne _ (hlt12 hr h12_BI),
          updateReg_ne _ (hlt12 hr h12_BH), updateReg_ne _ (hlt12 hr h12_BE), hpresD r hr]) hspA sA
    | branchExist q₀ q₁ | branchUniv q₀ q₁ =>
      have p0 := dpDet_get?_pad hArm' (i := 0) rfl; have p1 := dpDet_get?_pad hArm' (i := 1) rfl
      let r1 := updateReg (updateReg rD rTmp1 (min q₀ P)) rTmp2 (min q₁ P)
      have hpres1 : ∀ r : Fin R_H, r.1 < 12 → r1 r = regs r := fun r hr => by
        dsimp [r1]; rw [updateReg_ne _ (hlt12 hr h12_T2), updateReg_ne _ (hlt12 hr h12_T1), hpresD r hr]
      have hq_eq : ∀ q, (if min q P < P then dpBits M x s t (pack * P + min q P)
          else (false, decide (t ≠ 0), true)) =
          (if q < P then dpBits M x s t (pack * P + q) else (false, decide (t ≠ 0), true)) := fun q => by
        by_cases h : q < P
        · rw [Nat.min_eq_left (le_of_lt h)]
        · have hm : ¬ (min q P < P) := by omega
          simp only [h, hm, ↓reduceIte]
      have hBA : ∀ (isU : Bool),
          H.prog[oTab + 8 * pc + 1]? = some (.setConst rTmp2 (min q₁ P) (if isU then oUnivJoin else oExistJoin)) →
          (dpBits M x s (t + 1) (pack * P + pc)).1 =
            (if isU then ((if q₀ < P then dpBits M x s t (pack * P + q₀) else (false, decide (t ≠ 0), true)).1 &&
                (if q₁ < P then dpBits M x s t (pack * P + q₁) else (false, decide (t ≠ 0), true)).1)
             else ((if q₀ < P then dpBits M x s t (pack * P + q₀) else (false, decide (t ≠ 0), true)).1 ||
                (if q₁ < P then dpBits M x s t (pack * P + q₁) else (false, decide (t ≠ 0), true)).1)) →
          (dpBits M x s (t + 1) (pack * P + pc)).2.1 =
            ((if q₀ < P then dpBits M x s t (pack * P + q₀) else (false, decide (t ≠ 0), true)).2.1 &&
             (if q₁ < P then dpBits M x s t (pack * P + q₁) else (false, decide (t ≠ 0), true)).2.1) →
          (dpBits M x s (t + 1) (pack * P + pc)).2.2 =
            ((if q₀ < P then dpBits M x s t (pack * P + q₀) else (false, decide (t ≠ 0), true)).2.2 &&
             (if q₁ < P then dpBits M x s t (pack * P + q₁) else (false, decide (t ≠ 0), true)).2.2) →
          let k' := N - (pack * P + pc)
          ∃ tC ≤ N * (120 * R + 60 * P + 240), ∃ rC : Fin R_H → Nat,
            rC rS = s ∧ rC rPow = 2 ^ (R * s) ∧ rC rN = N ∧ rC rEval = regs rEval ∧ rC rHalt = regs rHalt ∧
            rC rInSp = regs rInSp ∧ rC rPack = pack ∧ rC rPC = pc ∧ rC rNonZero = (if t = 0 then 0 else 1) ∧
            BitsMatch (rC rNextE) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).1) ∧
            BitsMatch (rC rNextH) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.1) ∧
            BitsMatch (rC rNextI) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.2) ∧
            Cfg.InSpace S' (oPCLoop, rC) ∧ H.RunsTo x S' tC (oCell, regs) (oPCLoop, rC) :=
        fun isU hp1 hE_eq hH_eq hI_eq => by
        have hsp1 : Cfg.InSpace S' (if isU then oUnivJoin else oExistJoin, r1) :=
          dp_inSpace_update (dp_inSpace_update hspD (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hS'_P))
            (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hS'_P)
        have s2 : H.RunsTo x S' 2 (oTab + 8 * pc, rD) (if isU then oUnivJoin else oExistJoin, r1) :=
          (dpDet_single_setConst hspD (Nat.add_zero (oTab + 8 * pc) ▸ p0)).trans
            (dpDet_single_setConst (dp_inSpace_update hspD (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hS'_P)) hp1)
        obtain ⟨tB, htB, rB, hrBE, hrBH, hrBI, hrBO, hspB, sB⟩ :=
          hBranchJoin isU s t (min q₀ P) (min q₁ P) pack r1 hs (Nat.min_le_right _ _) (Nat.min_le_right _ _) hp
            (by dsimp [r1]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by change 12 ≠ 13; decide)), updateReg_same])
            (updateReg_same _ _ _)
            (hpres1 rPack (by simp [rPack]) ▸ hrPk) (hpres1 rNonZero (by simp [rNonZero]) ▸ hrNZ)
            (by rw [hpres1 rEval (by simp [rEval])]; exact hE)
            (by rw [hpres1 rHalt (by simp [rHalt])]; exact hH)
            (by rw [hpres1 rInSp (by simp [rInSp])]; exact hI) hsp1
        exact hJoinShift (2 + tB) rB (by change tB ≤ 42 * N + 8 * P + 90 at htB; omega)
          (by rw [hE_eq, ← hq_eq q₀, ← hq_eq q₁]; exact hrBE)
          (by rw [hH_eq, ← hq_eq q₀, ← hq_eq q₁]; exact hrBH)
          (by rw [hI_eq, ← hq_eq q₀, ← hq_eq q₁]; exact hrBI)
          (fun r hr => by rw [hrBO r hr, hpres1 r hr]) hspB (s2.trans sB)
      first
      | exact hBA false p1 (by rw [hdp0]; rfl) (by rw [hdp0]) (by rw [hdp0])
      | exact hBA true p1 (by rw [hdp0]; rfl) (by rw [hdp0]) (by rw [hdp0])
    | goto q =>
      have p0 := Nat.add_zero (oTab + 8 * pc) ▸ dpDet_get?_pad hArm' (i := 0) rfl
      let r1 := updateReg rD rWork (min q P)
      have hsp1 : Cfg.InSpace S' (oDetJoin, r1) :=
        dp_inSpace_update hspD (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hS'_P)
      exact hDetArm q (fun j => unpackReg s pack j.1) 1 r1 (by simpa using hdp0) (by simp [dpDetNext, hg])
        (by omega) (updateReg_same _ _ _)
        (fun j => by dsimp [r1]; rw [updateReg_ne _ (hsim_ne rWork (by simp [rWork]) j.1), hrD_sim j])
        (fun j => Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos s)) (le_of_lt (hS'_2R s hs |> fun h =>
          Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left s hR_pos)) h)))
        (fun r hr => by dsimp [r1]; rw [updateReg_ne _ (hlt12 hr h12_W), hpresD r hr])
        hsp1 (dpDet_single_setConst hspD p0)
    | branchZero r qZ qP | branchOdd r qZ qP =>
      have p0 := Nat.add_zero (oTab + 8 * pc) ▸ dpDet_get?_pad hArm' (i := 0) rfl
      have p1 := dpDet_get?_pad hArm' (i := 1) rfl; have p2 := dpDet_get?_pad hArm' (i := 2) rfl
      let sR := fun j : Fin M.numRegs => unpackReg s pack j.1
      have hsR_lt : ∀ j : Fin M.numRegs, sR j < 2 ^ S' := fun j =>
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos s)) (le_of_lt (Nat.lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left s hR_pos)) (hS'_2R s hs)))
      have hArmJ : ∀ (q' k' : Nat), H.RunsTo x S' 1 (oTab + 8 * pc, rD) (oTab + 8 * pc + k', rD) →
          H.prog[oTab + 8 * pc + k']? = some (.setConst rWork (min q' P) oDetJoin) →
          dpDetNext M x.length pc sR = (q', sR) →
          let k' := N - (pack * P + pc)
          ∃ tC ≤ N * (120 * R + 60 * P + 240), ∃ rC : Fin R_H → Nat,
            rC rS = s ∧ rC rPow = 2 ^ (R * s) ∧ rC rN = N ∧ rC rEval = regs rEval ∧ rC rHalt = regs rHalt ∧
            rC rInSp = regs rInSp ∧ rC rPack = pack ∧ rC rPC = pc ∧ rC rNonZero = (if t = 0 then 0 else 1) ∧
            BitsMatch (rC rNextE) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).1) ∧
            BitsMatch (rC rNextH) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.1) ∧
            BitsMatch (rC rNextI) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.2) ∧
            Cfg.InSpace S' (oPCLoop, rC) ∧ H.RunsTo x S' tC (oCell, regs) (oPCLoop, rC) := fun q' _ s0 pk hdn => by
        let r1 := updateReg rD rWork (min q' P)
        have hsp1 : Cfg.InSpace S' (oDetJoin, r1) :=
          dp_inSpace_update hspD (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hS'_P)
        have s2 : H.RunsTo x S' 2 (oTab + 8 * pc, rD) (oDetJoin, r1) :=
          s0.trans (dpDet_single_setConst (dp_inSpace_pc hspD) pk)
        exact hDetArm q' sR 2 r1 (by simpa using hdp0) hdn (by omega) (updateReg_same _ _ _)
          (fun j => by dsimp [r1]; rw [updateReg_ne _ (hsim_ne rWork (by simp [rWork]) j.1), hrD_sim j])
          hsR_lt (fun r' hr' => by dsimp [r1]; rw [updateReg_ne _ (hlt12 hr' h12_W), hpresD r' hr']) hsp1 s2
      first
      | (by_cases hz : sR r = 0
         · exact hArmJ qZ 1 (dpDet_single_branchZero_T hspD p0 (by rw [hrD_sim r]; exact hz))
             p1 (by simp [dpDetNext, hg, hz, sR])
         · exact hArmJ qP 2 (dpDet_single_branchZero_F hspD p0 (by rw [hrD_sim r]; exact hz))
             p2 (by simp [dpDetNext, hg, hz, sR]))
      | (by_cases ho : sR r % 2 = 1
         · exact hArmJ qP 2 (dpDet_single_branchOdd_T hspD p0 (by rw [hrD_sim r]; exact ho))
             p2 (by simp [dpDetNext, hg, ho, sR])
         · exact hArmJ qZ 1 (dpDet_single_branchOdd_F hspD p0 (by rw [hrD_sim r]; exact ho))
             p1 (by simp [dpDetNext, hg, ho, sR]))
    | setConst d v q =>
      have p0 := Nat.add_zero (oTab + 8 * pc) ▸ dpDet_get?_pad hArm' (i := 0) rfl
      exact hUnary d v q (hS'_const hg) (by simpa using hdp0) (dpDet_get?_pad hArm' (i := 1) rfl)
        (dpDet_single_setConst hspD p0) (by simp [dpDetNext, hg])
    | copy d sr q =>
      have hsrc : unpackReg s pack sr.1 < 2 ^ S' := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos s))
        (le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega)
          (Nat.le_mul_of_pos_left s hR_pos)) (hS'_2R s hs)))
      have p0 := Nat.add_zero (oTab + 8 * pc) ▸ dpDet_get?_pad hArm' (i := 0) rfl
      exact hUnary d (unpackReg s pack sr.1) q hsrc (by simpa using hdp0) (dpDet_get?_pad hArm' (i := 1) rfl)
        (dpDet_single_copy hspD p0 (hrD_sim sr)) (by simp [dpDetNext, hg])
    | loadLen d q =>
      have p0 := Nat.add_zero (oTab + 8 * pc) ▸ dpDet_get?_pad hArm' (i := 0) rfl
      exact hUnary d x.length q hS'_len (by simpa using hdp0) (dpDet_get?_pad hArm' (i := 1) rfl)
        (dpDet_single_loadLen hspD p0) (by simp [dpDetNext, hg])
    | shlBit d b q =>
      have hdv : 2 * unpackReg s pack d.1 + b.toNat < 2 ^ S' := by
        have hs1 : unpackReg s pack d.1 < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
        have hb2 : b.toNat < 2 := by cases b <;> decide
        have h2s : 2 ^ (s + 1) ≤ 2 ^ S' := Nat.le_trans (Nat.pow_le_pow_right (by omega)
          (Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := s)))
            (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left s hR_pos))
              (Nat.le_mul_of_pos_left _ hP_pos)))) (hS'_2N s hs)
        rw [Nat.pow_succ] at h2s; omega
      have p0 := Nat.add_zero (oTab + 8 * pc) ▸ dpDet_get?_pad hArm' (i := 0) rfl
      exact hUnary d (2 * unpackReg s pack d.1 + b.toNat) q hdv (by simpa using hdp0)
        (dpDet_get?_pad hArm' (i := 1) rfl)
        (dpDet_single_shlBit hspD p0 (hrD_sim d)) (by simp [dpDetNext, hg])
    | shr d q =>
      have hdv : unpackReg s pack d.1 / 2 < 2 ^ S' :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hrD_sim d ▸ hspD (sim d.1))
      have p0 := Nat.add_zero (oTab + 8 * pc) ▸ dpDet_get?_pad hArm' (i := 0) rfl
      exact hUnary d (unpackReg s pack d.1 / 2) q hdv (by simpa using hdp0) (dpDet_get?_pad hArm' (i := 1) rfl)
        (dpDet_single_shr hspD p0 (hrD_sim d)) (by simp [dpDetNext, hg])
    | inc d q =>
      have hdv : unpackReg s pack d.1 + 1 < 2 ^ S' := by
        have hs1 : unpackReg s pack d.1 < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
        have h2s : 2 ^ (s + 1) ≤ 2 ^ S' := Nat.le_trans (Nat.pow_le_pow_right (by omega)
          (Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := s)))
            (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left s hR_pos))
              (Nat.le_mul_of_pos_left _ hP_pos)))) (hS'_2N s hs)
        rw [Nat.pow_succ] at h2s; omega
      have p0 := Nat.add_zero (oTab + 8 * pc) ▸ dpDet_get?_pad hArm' (i := 0) rfl
      exact hUnary d (unpackReg s pack d.1 + 1) q hdv (by simpa using hdp0) (dpDet_get?_pad hArm' (i := 1) rfl)
        (dpDet_single_inc hspD p0 (hrD_sim d)) (by simp [dpDetNext, hg])
    | dec d q =>
      have p0 := Nat.add_zero (oTab + 8 * pc) ▸ dpDet_get?_pad hArm' (i := 0) rfl
      have hdv : unpackReg s pack d.1 - 1 < 2 ^ S' :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hrD_sim d ▸ hspD (sim d.1))
      exact hUnary d (unpackReg s pack d.1 - 1) q hdv (by simpa using hdp0) (dpDet_get?_pad hArm' (i := 1) rfl)
        (dpDet_single_dec hspD p0 (hrD_sim d)) (by simp [dpDetNext, hg])

private theorem dpDet_shiftStep_spec (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (hP_pos : 0 < M.prog.length)
    (x : Word) (S' oPCLoop oShift : Nat)
    (hoPC : oPCLoop = 19) (hoSh : oShift = 44 + 16 * M.numRegs + 6 * M.prog.length)
    (hbShift : dpDetHasBlock (dpDetMachine M hR_pos hP_pos) oShift (mkDPBlocks M hR_pos).bShift)
    (bE bH bI : Bool) (regs : Fin (27 + M.numRegs) → Nat)
    (hBE : regs dpR16 = bE.toNat) (hBH : regs dpR17 = bH.toNat) (hBI : regs dpR18 = bI.toNat)
    (hE2 : 2 * regs dpR6 + bE.toNat < 2 ^ S') (hH2 : 2 * regs dpR7 + bH.toNat < 2 ^ S')
    (hI2 : 2 * regs dpR8 + bI.toNat < 2 ^ S') (hsp : Cfg.InSpace S' (oShift, regs)) :
    let rOut := updateReg (updateReg (updateReg regs dpR6 (2 * regs dpR6 + bE.toNat))
      dpR7 (2 * regs dpR7 + bH.toNat)) dpR8 (2 * regs dpR8 + bI.toNat)
    Cfg.InSpace S' (oPCLoop, rOut) ∧
    (dpDetMachine M hR_pos hP_pos).RunsTo x S' 6 (oShift, regs) (oPCLoop, rOut) := by
  let H := dpDetMachine M hR_pos hP_pos; let R := M.numRegs; let P := M.prog.length; let R_H := 27 + R
  let rNextE : Fin R_H := dpR6; let rNextH : Fin R_H := dpR7; let rNextI : Fin R_H := dpR8
  let rBitE : Fin R_H := dpR16; let rBitH : Fin R_H := dpR17; let rBitI : Fin R_H := dpR18
  have hoPC' : oPCLoop = 4 + 8 + 7 := by omega
  have hoSh' : oShift = 4 + 8 + 10 + 16 * R + 2 * P + 4 + 18 + 4 * P := by dsimp only [R, P]; omega
  subst hoPC' hoSh'
  let oPCLoop := 4 + 8 + 7; let oShift := 4 + 8 + 10 + 16 * R + 2 * P + 4 + 18 + 4 * P
  dsimp only [mkDPBlocks] at hbShift
  have pS0 : H.prog[oShift + 0]? = some (.branchOdd rBitE (oShift + 1) (oShift + 2)) :=
    dpDet_get? hbShift (i := 0) rfl
  have pS1 : H.prog[oShift + 1]? = some (.shlBit rNextE false (oShift + 3)) := dpDet_get? hbShift (i := 1) rfl
  have pS2 : H.prog[oShift + 2]? = some (.shlBit rNextE true (oShift + 3)) := dpDet_get? hbShift (i := 2) rfl
  have pS3 : H.prog[oShift + 3]? = some (.branchOdd rBitH (oShift + 4) (oShift + 5)) :=
    dpDet_get? hbShift (i := 3) rfl
  have pS4 : H.prog[oShift + 4]? = some (.shlBit rNextH false (oShift + 6)) := dpDet_get? hbShift (i := 4) rfl
  have pS5 : H.prog[oShift + 5]? = some (.shlBit rNextH true (oShift + 6)) := dpDet_get? hbShift (i := 5) rfl
  have pS6 : H.prog[oShift + 6]? = some (.branchOdd rBitI (oShift + 7) (oShift + 8)) :=
    dpDet_get? hbShift (i := 6) rfl
  have pS7 : H.prog[oShift + 7]? = some (.shlBit rNextI false oPCLoop) := dpDet_get? hbShift (i := 7) rfl
  have pS8 : H.prog[oShift + 8]? = some (.shlBit rNextI true oPCLoop) := dpDet_get? hbShift (i := 8) rfl
  let r1 := updateReg regs rNextE (2 * regs rNextE + bE.toNat)
  let r2 := updateReg r1 rNextH (2 * regs rNextH + bH.toNat)
  let r3 := updateReg r2 rNextI (2 * regs rNextI + bI.toNat)
  have hsp1 : Cfg.InSpace S' (oShift + 3, r1) := dp_inSpace_update hsp hE2
  have hsp2 : Cfg.InSpace S' (oShift + 6, r2) := dp_inSpace_update hsp1 hH2
  have hsp3 : Cfg.InSpace S' (oPCLoop, r3) := dp_inSpace_update hsp2 hI2
  have sE : H.RunsTo x S' 2 (oShift, regs) (oShift + 3, r1) := by
    cases bE
    · exact (DetWordMachine.RunsTo.single (c₂ := (oShift + 1, regs)) hsp
        (by unfold DetWordMachine.step; rw [Nat.add_zero] at pS0; rw [pS0]
            change DetStepKind.next (if regs dpR16 % 2 == 1 then oShift + 2 else oShift + 1, regs) = _
            rw [hBE]; rfl)).trans
        (DetWordMachine.RunsTo.single (dp_inSpace_pc hsp) (by unfold DetWordMachine.step; rw [pS1]; rfl))
    · exact (DetWordMachine.RunsTo.single (c₂ := (oShift + 2, regs)) hsp
        (by unfold DetWordMachine.step; rw [Nat.add_zero] at pS0; rw [pS0]
            change DetStepKind.next (if regs dpR16 % 2 == 1 then oShift + 2 else oShift + 1, regs) = _
            rw [hBE]; rfl)).trans
        (DetWordMachine.RunsTo.single (dp_inSpace_pc hsp) (by unfold DetWordMachine.step; rw [pS2]; rfl))
  have hr1H : r1 rBitH = bH.toNat := by dsimp [r1]; rw [updateReg_ne _ (by simp [rBitH, rNextE]), hBH]
  have hr1NH : r1 rNextH = regs rNextH := by dsimp [r1]; rw [updateReg_ne _ (by simp [rNextH, rNextE])]
  have sH : H.RunsTo x S' 2 (oShift + 3, r1) (oShift + 6, r2) := by
    cases bH
    · exact (DetWordMachine.RunsTo.single (c₂ := (oShift + 4, r1)) hsp1
        (by unfold DetWordMachine.step; rw [pS3]; simp only [hr1H]; rfl)).trans
        (DetWordMachine.RunsTo.single (dp_inSpace_pc hsp1)
          (by unfold DetWordMachine.step; rw [pS4]; simp only [hr1NH]; rfl))
    · exact (DetWordMachine.RunsTo.single (c₂ := (oShift + 5, r1)) hsp1
        (by unfold DetWordMachine.step; rw [pS3]; simp only [hr1H]; rfl)).trans
        (DetWordMachine.RunsTo.single (dp_inSpace_pc hsp1)
          (by unfold DetWordMachine.step; rw [pS5]; simp only [hr1NH]; rfl))
  have hr2I : r2 rBitI = bI.toNat := by
    dsimp [r2, r1]; rw [updateReg_ne _ (by simp [rBitI, rNextH]), updateReg_ne _ (by simp [rBitI, rNextE]), hBI]
  have hr2NI : r2 rNextI = regs rNextI := by
    dsimp [r2, r1]; rw [updateReg_ne _ (by simp [rNextI, rNextH]), updateReg_ne _ (by simp [rNextI, rNextE])]
  have sI : H.RunsTo x S' 2 (oShift + 6, r2) (oPCLoop, r3) := by
    cases bI
    · exact (DetWordMachine.RunsTo.single (c₂ := (oShift + 7, r2)) hsp2
        (by unfold DetWordMachine.step; rw [pS6]; simp only [hr2I]; rfl)).trans
        (DetWordMachine.RunsTo.single (dp_inSpace_pc hsp2)
          (by unfold DetWordMachine.step; rw [pS7]; simp only [hr2NI]; rfl))
    · exact (DetWordMachine.RunsTo.single (c₂ := (oShift + 8, r2)) hsp2
        (by unfold DetWordMachine.step; rw [pS6]; simp only [hr2I]; rfl)).trans
        (DetWordMachine.RunsTo.single (dp_inSpace_pc hsp2)
          (by unfold DetWordMachine.step; rw [pS8]; simp only [hr2NI]; rfl))
  have htr := (sE.trans sH).trans sI
  have r2_eq : r2 rNextH = 2 * regs rNextH + bH.toNat := by dsimp [r2]; rw [updateReg_same]
  have r3_eq : r3 = updateReg (updateReg (updateReg regs rNextE (2 * regs rNextE + bE.toNat))
      rNextH (2 * regs rNextH + bH.toNat)) rNextI (2 * regs rNextI + bI.toNat) := rfl
  rw [← r3_eq] at *; exact ⟨hsp3, htr⟩

private theorem dpDet_layerLoop_spec (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (hP_pos : 0 < M.prog.length)
    (x : Word) (S₀ S' oStartLayer oPackLoop oPCLoop oCell oCheckDone : Nat)
    (hS'_P : M.prog.length < 2 ^ S')
    (hoSL : oStartLayer = 12) (hoPk : oPackLoop = 16) (hoPC : oPCLoop = 19) (hoCell : oCell = 22)
    (hoCh : oCheckDone = 26 + 16 * M.numRegs + 2 * M.prog.length)
    (hbStartL : dpDetHasBlock (dpDetMachine M hR_pos hP_pos) oStartLayer (mkDPBlocks M hR_pos).bStartLayer)
    (hCellStep : ∀ (s t pack pc : Nat) (regs : Fin (27 + M.numRegs) → Nat),
      s ≤ S₀ → pack < 2 ^ (M.numRegs * s) → pc < M.prog.length →
      regs dpR0 = s → regs dpR1 = 2 ^ (M.numRegs * s) → regs dpR2 = M.prog.length * 2 ^ (M.numRegs * s) →
      regs dpR9 = pack → regs dpR10 = pc → regs dpR11 = (if t = 0 then 0 else 1) →
      BitsMatch (regs dpR3) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).1) →
      BitsMatch (regs dpR4) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.1) →
      BitsMatch (regs dpR5) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.2) →
      (let N := M.prog.length * 2 ^ (M.numRegs * s); let k := N - (pack * M.prog.length + pc + 1)
       BitsMatch (regs dpR6) k (fun i => (dpBits M x s (t + 1) (N - k + i)).1) ∧
       BitsMatch (regs dpR7) k (fun i => (dpBits M x s (t + 1) (N - k + i)).2.1) ∧
       BitsMatch (regs dpR8) k (fun i => (dpBits M x s (t + 1) (N - k + i)).2.2)) →
      Cfg.InSpace S' (oCell, regs) →
      let R := M.numRegs; let P := M.prog.length; let R_H := 27 + R
      let N := P * 2 ^ (R * s); let k' := N - (pack * P + pc)
      ∃ tC ≤ N * (120 * R + 60 * P + 240), ∃ rC : Fin R_H → Nat,
        rC dpR0 = s ∧ rC dpR1 = 2 ^ (R * s) ∧ rC dpR2 = N ∧
        rC dpR3 = regs dpR3 ∧ rC dpR4 = regs dpR4 ∧
        rC dpR5 = regs dpR5 ∧ rC dpR9 = pack ∧ rC dpR10 = pc ∧
        rC dpR11 = (if t = 0 then 0 else 1) ∧
        BitsMatch (rC dpR6) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).1) ∧
        BitsMatch (rC dpR7) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.1) ∧
        BitsMatch (rC dpR8) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.2) ∧
        Cfg.InSpace S' (oPCLoop, rC) ∧
        (dpDetMachine M hR_pos hP_pos).RunsTo x S' tC (oCell, regs) (oPCLoop, rC))
    (s t : Nat) (regs : Fin (27 + M.numRegs) → Nat)
    (hs : s ≤ S₀) (hrS : regs dpR0 = s) (hrPow : regs dpR1 = 2 ^ (M.numRegs * s))
    (hrN : regs dpR2 = M.prog.length * 2 ^ (M.numRegs * s))
    (hrNZ : regs dpR11 = (if t = 0 then 0 else 1))
    (hE : BitsMatch (regs dpR3) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).1))
    (hH : BitsMatch (regs dpR4) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.1))
    (hI : BitsMatch (regs dpR5) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.2))
    (hsp : Cfg.InSpace S' (oStartLayer, regs)) :
    let R := M.numRegs; let P := M.prog.length; let R_H := 27 + R
    ∃ tL ≤ (P * 2 ^ (R * s)) * (P * 2 ^ (R * s)) * (120 * R + 60 * P + 240) + 7 * (P * 2 ^ (R * s)) + 10,
      ∃ rL : Fin R_H → Nat,
        rL dpR0 = s ∧ rL dpR1 = 2 ^ (R * s) ∧ rL dpR2 = P * 2 ^ (R * s) ∧
        rL dpR11 = (if t = 0 then 0 else 1) ∧
        BitsMatch (rL dpR6) (P * 2 ^ (R * s)) (fun i => (dpBits M x s (t + 1) i).1) ∧
        BitsMatch (rL dpR7) (P * 2 ^ (R * s)) (fun i => (dpBits M x s (t + 1) i).2.1) ∧
        BitsMatch (rL dpR8) (P * 2 ^ (R * s)) (fun i => (dpBits M x s (t + 1) i).2.2) ∧
        Cfg.InSpace S' (oCheckDone, rL) ∧
        (dpDetMachine M hR_pos hP_pos).RunsTo x S' tL (oStartLayer, regs) (oCheckDone, rL) := by
  let H := dpDetMachine M hR_pos hP_pos; let R := M.numRegs; let P := M.prog.length; let R_H := 27 + R
  let B := mkDPBlocks M hR_pos
  let rS : Fin R_H := dpR0; let rPow : Fin R_H := dpR1; let rN : Fin R_H := dpR2
  let rEval : Fin R_H := dpR3; let rHalt : Fin R_H := dpR4; let rInSp : Fin R_H := dpR5
  let rNextE : Fin R_H := dpR6; let rNextH : Fin R_H := dpR7; let rNextI : Fin R_H := dpR8
  let rPack : Fin R_H := dpR9; let rPC : Fin R_H := dpR10; let rNonZero : Fin R_H := dpR11
  have hoSL' : oStartLayer = 4 + 8 := by omega
  have hoPk' : oPackLoop = 4 + 8 + 4 := by omega
  have hoPC' : oPCLoop = 4 + 8 + 7 := by omega
  have hoCell' : oCell = 4 + 8 + 10 := by omega
  have hoCh' : oCheckDone = 4 + 8 + 10 + 16 * R + 2 * P + 4 := by dsimp only [R, P]; omega
  subst hoSL' hoPk' hoPC' hoCell' hoCh'
  let oStartLayer := 4 + 8; let oPackLoop := 4 + 8 + 4; let oPCLoop := 4 + 8 + 7
  let oCell := 4 + 8 + 10; let oCheckDone := 4 + 8 + 10 + 16 * R + 2 * P + 4
  dsimp only [mkDPBlocks] at hbStartL
  let N := P * 2 ^ (R * s); let pow := 2 ^ (R * s)
  have pL0 := dpDet_get? hbStartL (i := 0) (rfl : B.bStartLayer[0]? = some (.setConst rNextE 0 (oStartLayer + 1)))
  have pL1 := dpDet_get? hbStartL (i := 1) (rfl : B.bStartLayer[1]? = some (.setConst rNextH 0 (oStartLayer + 2)))
  have pL2 := dpDet_get? hbStartL (i := 2) (rfl : B.bStartLayer[2]? = some (.setConst rNextI 0 (oStartLayer + 3)))
  have pL3 := dpDet_get? hbStartL (i := 3) (rfl : B.bStartLayer[3]? = some (.copy rPack rPow oPackLoop))
  have pL4 : H.prog[oPackLoop + 0]? = some (.branchZero rPack oCheckDone (oStartLayer + 5)) :=
    dpDet_get? hbStartL (i := 4) rfl
  have pL5 := dpDet_get? hbStartL (i := 5) (rfl : B.bStartLayer[5]? = some (.dec rPack (oStartLayer + 6)))
  have pL6 := dpDet_get? hbStartL (i := 6) (rfl : B.bStartLayer[6]? = some (.setConst rPC P oPCLoop))
  have pL7 : H.prog[oPCLoop + 0]? = some (.branchZero rPC oPackLoop (oStartLayer + 8)) :=
    dpDet_get? hbStartL (i := 7) rfl
  have pL8 := dpDet_get? hbStartL (i := 8) (rfl : B.bStartLayer[8]? = some (.dec rPC (oStartLayer + 9)))
  have pL9 := dpDet_get? hbStartL (i := 9) (rfl : B.bStartLayer[9]? = some (.goto oCell))
  have hInnerPC : ∀ (pack pcRem : Nat) (rIn : Fin R_H → Nat), pack < pow → pcRem ≤ P →
      rIn rS = s → rIn rPow = pow → rIn rN = N → rIn rPack = pack → rIn rPC = pcRem →
      rIn rNonZero = (if t = 0 then 0 else 1) → BitsMatch (rIn rEval) N (fun i => (dpBits M x s t i).1) →
      BitsMatch (rIn rHalt) N (fun i => (dpBits M x s t i).2.1) →
      BitsMatch (rIn rInSp) N (fun i => (dpBits M x s t i).2.2) →
      (let k := N - (pack * P + pcRem)
       BitsMatch (rIn rNextE) k (fun i => (dpBits M x s (t + 1) (N - k + i)).1) ∧
       BitsMatch (rIn rNextH) k (fun i => (dpBits M x s (t + 1) (N - k + i)).2.1) ∧
       BitsMatch (rIn rNextI) k (fun i => (dpBits M x s (t + 1) (N - k + i)).2.2)) → Cfg.InSpace S' (oPCLoop, rIn) →
      ∃ tP ≤ pcRem * (N * (120 * R + 60 * P + 240) + 3) + 1, ∃ rOut : Fin R_H → Nat,
        rOut rS = s ∧ rOut rPow = pow ∧ rOut rN = N ∧ rOut rPack = pack ∧ rOut rNonZero = (if t = 0 then 0 else 1) ∧
        BitsMatch (rOut rEval) N (fun i => (dpBits M x s t i).1) ∧
        BitsMatch (rOut rHalt) N (fun i => (dpBits M x s t i).2.1) ∧
        BitsMatch (rOut rInSp) N (fun i => (dpBits M x s t i).2.2) ∧
        (let k' := N - pack * P
         BitsMatch (rOut rNextE) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).1) ∧
         BitsMatch (rOut rNextH) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.1) ∧
         BitsMatch (rOut rNextI) k' (fun i => (dpBits M x s (t + 1) (N - k' + i)).2.2)) ∧
        Cfg.InSpace S' (oPackLoop, rOut) ∧ H.RunsTo x S' tP (oPCLoop, rIn) (oPackLoop, rOut) := by
    intro pack pcRem
    induction pcRem with
    | zero =>
      intro rIn _ _ hS' hPo' hN' hPk' hPC' hNZ' hE' hH' hI' hNx hsp'
      exact ⟨1, by omega, rIn, hS', hPo', hN', hPk', hNZ', hE', hH', hI',
        by simpa using hNx, dp_inSpace_pc hsp',
        DetWordMachine.RunsTo.single hsp'
          (by unfold DetWordMachine.step; simp only [Nat.add_zero] at pL7; rw [pL7]; dsimp only
              simp only [hPC', beq_self_eq_true, ↓reduceIte])⟩
    | succ pcRem ihPC =>
      intro rIn hpk hpc' hS' hPo' hN' hPk' hPC' hNZ' hE' hH' hI' hNx hsp'
      let r1 := updateReg rIn rPC pcRem
      have hsp1 : Cfg.InSpace S' (oCell, r1) := dp_inSpace_update hsp' (by have := hsp' rPC; omega)
      have sStep3 : H.RunsTo x S' 3 (oPCLoop, rIn) (oCell, r1) := by
        have s0 : H.RunsTo x S' 1 (oPCLoop, rIn) (oStartLayer + 8, rIn) := DetWordMachine.RunsTo.single hsp'
          (by unfold DetWordMachine.step; simp only [Nat.add_zero] at pL7; rw [pL7]; dsimp only
              simp only [hPC', beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte])
        have s1 : H.RunsTo x S' 1 (oStartLayer + 8, rIn) (oStartLayer + 9, r1) :=
          DetWordMachine.RunsTo.single (dp_inSpace_pc hsp')
            (by unfold DetWordMachine.step; rw [pL8]; dsimp only; rw [hPC', Nat.add_sub_cancel]; rfl)
        have s2 : H.RunsTo x S' 1 (oStartLayer + 9, r1) (oCell, r1) :=
          DetWordMachine.RunsTo.single (dp_inSpace_pc (dp_inSpace_update hsp' (by have := hsp' rPC; omega)))
            (by unfold DetWordMachine.step; rw [pL9])
        exact (s0.trans s1).trans s2
      have h1ne : ∀ r : Fin R_H, r ≠ rPC → r1 r = rIn r := fun r hr => updateReg_ne _ hr _
      obtain ⟨tC, htC, rC, hCS, hCPo, hCN, hCE, hCH, hCI, hCPk, hCPC, hCNZ, hCNE, hCNH, hCNI, hspC, sC⟩ :=
        hCellStep s t pack pcRem r1 hs hpk (by omega)
          (h1ne rS (by simp [rS, rPC]) ▸ hS') (h1ne rPow (by simp [rPow, rPC]) ▸ hPo')
          (h1ne rN (by simp [rN, rPC]) ▸ hN') (h1ne rPack (by simp [rPack, rPC]) ▸ hPk')
          (updateReg_same _ _ _) (h1ne rNonZero (by simp [rNonZero, rPC]) ▸ hNZ')
          (by rw [h1ne rEval (by simp [rEval, rPC])]; exact hE')
          (by rw [h1ne rHalt (by simp [rHalt, rPC])]; exact hH')
          (by rw [h1ne rInSp (by simp [rInSp, rPC])]; exact hI') hNx hsp1
      obtain ⟨tR, htR, rOut, hOS, hOPo, hON, hOPk, hONZ, hOE, hOH, hOI, hONx, hspO, sR⟩ :=
        ihPC rC hpk (by omega) hCS hCPo hCN hCPk hCPC hCNZ
          (by rw [hCE, h1ne rEval (by simp [rEval, rPC])]; exact hE')
          (by rw [hCH, h1ne rHalt (by simp [rHalt, rPC])]; exact hH')
          (by rw [hCI, h1ne rInSp (by simp [rInSp, rPC])]; exact hI')
          ⟨hCNE, hCNH, hCNI⟩ hspC
      refine ⟨3 + tC + tR, ?_, rOut, hOS, hOPo, hON, hOPk, hONZ, hOE, hOH, hOI, hONx, hspO,
        (sStep3.trans sC).trans sR⟩
      · change tC ≤ N * (120 * R + 60 * P + 240) at htC
        rw [show (pcRem + 1) * (N * (120 * R + 60 * P + 240) + 3) + 1 =
          pcRem * (N * (120 * R + 60 * P + 240) + 3) + 1 + (N * (120 * R + 60 * P + 240) + 3) by ring]; omega
  have hOuterPack : ∀ (pkRem : Nat) (rIn : Fin R_H → Nat),
      pkRem ≤ pow → rIn rS = s → rIn rPow = pow → rIn rN = N →
      rIn rPack = pkRem → rIn rNonZero = (if t = 0 then 0 else 1) →
      BitsMatch (rIn rEval) N (fun i => (dpBits M x s t i).1) →
      BitsMatch (rIn rHalt) N (fun i => (dpBits M x s t i).2.1) →
      BitsMatch (rIn rInSp) N (fun i => (dpBits M x s t i).2.2) →
      (let k := N - pkRem * P
       BitsMatch (rIn rNextE) k (fun i => (dpBits M x s (t + 1) (N - k + i)).1) ∧
       BitsMatch (rIn rNextH) k (fun i => (dpBits M x s (t + 1) (N - k + i)).2.1) ∧
       BitsMatch (rIn rNextI) k (fun i => (dpBits M x s (t + 1) (N - k + i)).2.2)) →
      Cfg.InSpace S' (oPackLoop, rIn) →
      ∃ tP ≤ pkRem * (P * (N * (120 * R + 60 * P + 240) + 3) + 4) + 1, ∃ rOut : Fin R_H → Nat,
        rOut rS = s ∧ rOut rPow = pow ∧ rOut rN = N ∧ rOut rNonZero = (if t = 0 then 0 else 1) ∧
        BitsMatch (rOut rNextE) N (fun i => (dpBits M x s (t + 1) i).1) ∧
        BitsMatch (rOut rNextH) N (fun i => (dpBits M x s (t + 1) i).2.1) ∧
        BitsMatch (rOut rNextI) N (fun i => (dpBits M x s (t + 1) i).2.2) ∧
        Cfg.InSpace S' (oCheckDone, rOut) ∧ H.RunsTo x S' tP (oPackLoop, rIn) (oCheckDone, rOut) := by
    intro pkRem
    induction pkRem with
    | zero =>
      intro rIn _ hS' hPo' hN' hPk' hNZ' _ _ _ hNx hsp'
      rw [Nat.zero_mul, Nat.sub_zero] at hNx
      simp only [Nat.sub_self, Nat.zero_add] at hNx
      exact ⟨1, by omega, rIn, hS', hPo', hN', hNZ', hNx.1, hNx.2.1, hNx.2.2, dp_inSpace_pc hsp',
        DetWordMachine.RunsTo.single hsp'
          (by unfold DetWordMachine.step; simp only [Nat.add_zero] at pL4; rw [pL4]; dsimp only
              simp only [hPk', beq_self_eq_true, ↓reduceIte])⟩
    | succ pkRem ihPk =>
      intro rIn hpk hS' hPo' hN' hPk' hNZ' hE' hH' hI' hNx hsp'
      let r1 := updateReg (updateReg rIn rPack pkRem) rPC P
      have hpkS' : pkRem < 2 ^ S' := by have h0 := hsp' rPack; dsimp only at h0; rw [hPk'] at h0; omega
      have hsp1 : Cfg.InSpace S' (oPCLoop, r1) := dp_inSpace_update (dp_inSpace_update hsp' hpkS') hS'_P
      have sStep3 : H.RunsTo x S' 3 (oPackLoop, rIn) (oPCLoop, r1) := by
        have s0 : H.RunsTo x S' 1 (oPackLoop, rIn) (oStartLayer + 5, rIn) := DetWordMachine.RunsTo.single hsp'
          (by unfold DetWordMachine.step; simp only [Nat.add_zero] at pL4; rw [pL4]; dsimp only
              simp only [hPk', beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte])
        have s1 : H.RunsTo x S' 1 (oStartLayer + 5, rIn) (oStartLayer + 6, updateReg rIn rPack pkRem) :=
          DetWordMachine.RunsTo.single (dp_inSpace_pc hsp')
            (by unfold DetWordMachine.step; rw [pL5]; dsimp only; rw [hPk', Nat.add_sub_cancel])
        have s2 : H.RunsTo x S' 1 (oStartLayer + 6, updateReg rIn rPack pkRem) (oPCLoop, r1) :=
          DetWordMachine.RunsTo.single (dp_inSpace_pc (dp_inSpace_update hsp' hpkS'))
            (by unfold DetWordMachine.step; rw [pL6]; rfl)
        exact (s0.trans s1).trans s2
      have h1ne : ∀ r : Fin R_H, r ≠ rPack → r ≠ rPC → r1 r = rIn r := fun r h1 h2 => by
        dsimp [r1]; rw [updateReg_ne _ h2, updateReg_ne _ h1]
      have hpkP : (pkRem + 1) * P = pkRem * P + P := by ring
      rw [hpkP] at hNx
      have h1NE : r1 rNextE = rIn rNextE := h1ne rNextE (by simp [rNextE, rPack]) (by simp [rNextE, rPC])
      have h1NH : r1 rNextH = rIn rNextH := h1ne rNextH (by simp [rNextH, rPack]) (by simp [rNextH, rPC])
      have h1NI : r1 rNextI = rIn rNextI := h1ne rNextI (by simp [rNextI, rPack]) (by simp [rNextI, rPC])
      obtain ⟨tPC, htPC, rMid, hMS, hMPo, hMN, hMPk, hMNZ, hME, hMH, hMI, hMNx, hspM, sPC⟩ :=
        hInnerPC pkRem P r1 (by omega) (le_refl P)
          (h1ne rS (by simp [rS, rPack]) (by simp [rS, rPC]) ▸ hS')
          (h1ne rPow (by simp [rPow, rPack]) (by simp [rPow, rPC]) ▸ hPo')
          (h1ne rN (by simp [rN, rPack]) (by simp [rN, rPC]) ▸ hN')
          (by dsimp [r1]; rw [updateReg_ne _ (by simp [rPack, rPC]), updateReg_same])
          (updateReg_same _ _ _)
          (h1ne rNonZero (by simp [rNonZero, rPack]) (by simp [rNonZero, rPC]) ▸ hNZ')
          (by rw [h1ne rEval (by simp [rEval, rPack]) (by simp [rEval, rPC])]; exact hE')
          (by rw [h1ne rHalt (by simp [rHalt, rPack]) (by simp [rHalt, rPC])]; exact hH')
          (by rw [h1ne rInSp (by simp [rInSp, rPack]) (by simp [rInSp, rPC])]; exact hI')
          ⟨h1NE.symm ▸ hNx.1, h1NH.symm ▸ hNx.2.1, h1NI.symm ▸ hNx.2.2⟩
          hsp1
      obtain ⟨tO, htO, rOut, hOS, hOPo, hON, hONZ, hONE, hONH, hONI, hspO, sO⟩ :=
        ihPk rMid (by omega) hMS hMPo hMN hMPk hMNZ hME hMH hMI hMNx hspM
      refine ⟨3 + tPC + tO, ?_, rOut, hOS, hOPo, hON, hONZ, hONE, hONH, hONI, hspO,
        (sStep3.trans sPC).trans sO⟩
      · let K := P * (N * (120 * R + 60 * P + 240) + 3) + 4
        have hmul : (pkRem + 1) * K + 1 = pkRem * K + 1 + K := by ring
        have htPC' : tPC ≤ P * (N * (120 * R + 60 * P + 240) + 3) + 1 := htPC
        have htO' : tO ≤ pkRem * K + 1 := htO
        change 3 + tPC + tO ≤ (pkRem + 1) * K + 1
        clear * - hmul htPC' htO'; dsimp only [K] at hmul htO' ⊢; omega
  let rL0 := updateReg (updateReg (updateReg (updateReg regs rNextE 0) rNextH 0) rNextI 0) rPack pow
  have hrPow_lt : pow < 2 ^ S' := by dsimp only [pow]; rw [← hrPow]; exact hsp dpR1
  have hspL0 : Cfg.InSpace S' (oPackLoop, rL0) := dp_inSpace_update
    (dp_inSpace_update (dp_inSpace_update (dp_inSpace_update hsp (Nat.two_pow_pos S'))
      (Nat.two_pow_pos S')) (Nat.two_pow_pos S')) hrPow_lt
  have sL0 : H.RunsTo x S' 4 (oStartLayer, regs) (oPackLoop, rL0) := by
    let r01 := updateReg regs rNextE 0; let r02 := updateReg r01 rNextH 0; let r03 := updateReg r02 rNextI 0
    have hsp01 : Cfg.InSpace S' (oStartLayer + 1, r01) := dp_inSpace_update hsp (Nat.two_pow_pos S')
    have hsp02 : Cfg.InSpace S' (oStartLayer + 2, r02) := dp_inSpace_update hsp01 (Nat.two_pow_pos S')
    have hsp03 : Cfg.InSpace S' (oStartLayer + 3, r03) := dp_inSpace_update hsp02 (Nat.two_pow_pos S')
    have hr03Pow : r03 rPow = pow := by
      dsimp [r03, r02, r01]; rw [updateReg_ne _ (by simp [rPow, rNextI]),
        updateReg_ne _ (by simp [rPow, rNextH]), updateReg_ne _ (by simp [rPow, rNextE]), hrPow]
    exact (((DetWordMachine.RunsTo.single hsp
        (by unfold DetWordMachine.step; rw [Nat.add_zero] at pL0; rw [pL0]; rfl)).trans
      (DetWordMachine.RunsTo.single hsp01 (by unfold DetWordMachine.step; rw [pL1]; rfl))).trans
      (DetWordMachine.RunsTo.single hsp02 (by unfold DetWordMachine.step; rw [pL2]; rfl))).trans
      (DetWordMachine.RunsTo.single hsp03 (by unfold DetWordMachine.step; rw [pL3]; dsimp only; rw [hr03Pow]; rfl))
  have hrL0_ne : ∀ r : Fin R_H, r ≠ rNextE → r ≠ rNextH → r ≠ rNextI → r ≠ rPack → rL0 r = regs r :=
    fun r h1 h2 h3 h4 => by
      dsimp [rL0]; rw [updateReg_ne _ h4, updateReg_ne _ h3, updateReg_ne _ h2, updateReg_ne _ h1]
  have hL0_6 : ∀ r : Fin R_H, r.1 < 6 → rL0 r = regs r := fun r hr =>
    hrL0_ne r (Fin.ne_of_val_ne (by dsimp only [rNextE]; omega))
      (Fin.ne_of_val_ne (by dsimp only [rNextH]; omega))
      (Fin.ne_of_val_ne (by dsimp only [rNextI]; omega)) (Fin.ne_of_val_ne (by dsimp only [rPack]; omega))
  have hL0_NZ : rL0 rNonZero = (if t = 0 then 0 else 1) := by
    rw [hrL0_ne rNonZero (by simp [rNonZero, rNextE]) (by simp [rNonZero, rNextH])
      (by simp [rNonZero, rNextI]) (by simp [rNonZero, rPack]), hrNZ]
  have hNpow : N - pow * P = 0 := by dsimp [N, pow]; rw [Nat.mul_comm, Nat.sub_self]
  obtain ⟨tP, htP, rOut, hOS, hOPo, hON, hONZ, hONE, hONH, hONI, hspO, sP⟩ :=
    hOuterPack pow rL0 (le_refl _) (hL0_6 rS (by simp [rS]) ▸ hrS) (hL0_6 rPow (by simp [rPow]) ▸ hrPow)
      (hL0_6 rN (by simp [rN]) ▸ hrN) (updateReg_same _ _ _) hL0_NZ
      (by rw [hL0_6 rEval (by simp [rEval])]; exact hE)
      (by rw [hL0_6 rHalt (by simp [rHalt])]; exact hH)
      (by rw [hL0_6 rInSp (by simp [rInSp])]; exact hI)
      (by rw [hNpow]; refine ⟨⟨Nat.two_pow_pos 0, fun i hi => by omega⟩,
        ⟨Nat.two_pow_pos 0, fun i hi => by omega⟩, ⟨Nat.two_pow_pos 0, fun i hi => by omega⟩⟩) hspL0
  refine ⟨4 + tP, ?_, rOut, hOS, hOPo, hON, hONZ, hONE, hONH, hONI, hspO, sL0.trans sP⟩
  · have hmul1 : pow * (P * (N * (120 * R + 60 * P + 240) + 3) + 4) =
        N * N * (120 * R + 60 * P + 240) + 3 * N + 4 * pow := by
      dsimp [N]; ring
    have hpow_le : pow ≤ N := Nat.le_mul_of_pos_left _ hP_pos
    have htP' : tP ≤ pow * (P * (N * (120 * R + 60 * P + 240) + 3) + 4) + 1 := htP
    change 4 + tP ≤ N * N * (120 * R + 60 * P + 240) + 7 * N + 10
    omega

private theorem dpDetSim_spec (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (hP_pos : 0 < M.prog.length)
    (x : Word) (S₀ t₀ : Nat) (hh₀ : M.HaltsIn x t₀ (initWordCfg M.numRegs))
    (hsb₀ : M.SpaceBoundedRun x S₀ t₀ (initWordCfg M.numRegs)) :
    let H := dpDetMachine M hR_pos hP_pos
    let R := M.numRegs
    let P := M.prog.length
    let N_hi := P * 2 ^ (R * S₀)
    ∃ (t : Nat),
      t ≤ (t₀ + 1) * (S₀ + 1) * (N_hi * N_hi * (125 * R + 65 * P + 260) + 20 * N_hi + 60) + 20 ∧
      H.HaltsIn x t (initWordCfg H.numRegs) ∧
      H.eval x t (initWordCfg H.numRegs) = M.eval x t₀ (initWordCfg M.numRegs) := by
  let H := dpDetMachine M hR_pos hP_pos
  let R := M.numRegs
  let P := M.prog.length
  let R_H := 27 + R
  have hR : 27 + R ≤ R_H := le_refl _
  let rS : Fin R_H := ⟨0, by omega⟩; let rPow : Fin R_H := ⟨1, by omega⟩; let rN : Fin R_H := ⟨2, by omega⟩
  let rEval : Fin R_H := ⟨3, by omega⟩; let rHalt : Fin R_H := ⟨4, by omega⟩; let rInSp : Fin R_H := ⟨5, by omega⟩
  let rNextE : Fin R_H := ⟨6, by omega⟩; let rNextH : Fin R_H := ⟨7, by omega⟩; let rNextI : Fin R_H := ⟨8, by omega⟩
  let rPack : Fin R_H := ⟨9, by omega⟩; let rPC : Fin R_H := ⟨10, by omega⟩; let rNonZero : Fin R_H := ⟨11, by omega⟩
  let rTmp1 : Fin R_H := ⟨12, by omega⟩; let rTmp2 : Fin R_H := ⟨13, by omega⟩; let rCnt : Fin R_H := ⟨14, by omega⟩
  let rWork : Fin R_H := ⟨15, by omega⟩; let rBitE : Fin R_H := ⟨16, by omega⟩; let rBitH : Fin R_H := ⟨17, by omega⟩
  let rBitI : Fin R_H := ⟨18, by omega⟩; let rIdx : Fin R_H := ⟨19, by omega⟩; let rPass : Fin R_H := ⟨20, by omega⟩
  let rIsU : Fin R_H := ⟨21, by omega⟩; let rSaveQ1 : Fin R_H := ⟨22, by omega⟩; let rSaveE : Fin R_H := ⟨23, by omega⟩
  let rSaveH : Fin R_H := ⟨24, by omega⟩; let rSaveI : Fin R_H := ⟨25, by omega⟩
  let sim := dpSimReg R R_H hR hR_pos
  have hsim_inj : ∀ a b, a < R → b < R → sim a = sim b → a = b := fun a b ha hb h => by
    dsimp [sim, dpSimReg] at h; simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at h; omega
  have hsim_ge27 : ∀ a, 27 ≤ (sim a).1 := fun a => by dsimp [sim, dpSimReg]; split_ifs <;> simp
  have hsim_ne : ∀ (r : Fin R_H), r.1 < 27 → ∀ a, sim a ≠ r := fun r hr a heq => by
    have := hsim_ge27 a; rw [heq] at this; omega
  have hlt12 : ∀ {r k : Fin R_H}, r.1 < 12 → 12 ≤ k.1 → r ≠ k := fun h1 h2 heq => by rw [heq] at h1; omega
  have h12_T1 : 12 ≤ rTmp1.1 := (by decide : 12 ≤ 12); have h12_T2 : 12 ≤ rTmp2.1 := (by decide : 12 ≤ 13)
  have h12_C : 12 ≤ rCnt.1 := (by decide : 12 ≤ 14); have h12_W : 12 ≤ rWork.1 := (by decide : 12 ≤ 15)
  have h12_BE : 12 ≤ rBitE.1 := (by decide : 12 ≤ 16); have h12_BH : 12 ≤ rBitH.1 := (by decide : 12 ≤ 17)
  have h12_BI : 12 ≤ rBitI.1 := (by decide : 12 ≤ 18); have h12_I : 12 ≤ rIdx.1 := (by decide : 12 ≤ 19)
  let oStartSpace := 4; let oStartLayer := oStartSpace + 8; let oPackLoop := oStartLayer + 4
  let oPCLoop := oStartLayer + 7; let oCell := oStartLayer + 10; let oCheckDone := oCell + 16 * R + 2 * P + 4
  let oShift := oCheckDone + 18 + 4 * P; let oExistJoin := oShift + 9; let oUnivJoin := oExistJoin + 1
  let oBranchStart := oUnivJoin + 1; let oReadQ := oBranchStart + 4; let oReadOob := oReadQ + 14
  let oReadInBounds := oReadOob + 5; let oAfterReadQ := oReadInBounds + 25 + 4 * P; let oComb := oAfterReadQ + 7
  let oDetJoin := oComb + 12; let oDetInSp := oDetJoin + 6 * R; let oDetGeP := oDetInSp + 14
  let oDetLtP := oDetGeP + 5; let oDetOob := oDetLtP + 27 + 15 * R + 4 * P; let oTab := oDetOob + 4
  let cw := Instr.toDetWord (R := R_H) 0 0
  let N_hi := P * 2 ^ (R * S₀)
  let S' := N_hi + S₀ + R * S₀ + M.constBound + bitWidth P + bitWidth R + bitWidth x.length + 20
  have hS'_pos : 1 ≤ S' := by dsimp [S']; omega
  have h1_lt : 1 < 2 ^ S' := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hS'_pos)
  have hS'_pow : N_hi < 2 ^ S' :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by dsimp [S']; omega))
  have hS'_2N : ∀ s ≤ S₀, 2 ^ (P * 2 ^ (R * s)) ≤ 2 ^ S' := fun s hs => by
    have hpow : 2 ^ (R * s) ≤ 2 ^ (R * S₀) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left R hs)
    have hN : P * 2 ^ (R * s) ≤ N_hi := Nat.mul_le_mul_left P hpow
    exact Nat.pow_le_pow_right (by omega) (by dsimp [S']; omega)
  have hS'_2R : ∀ s ≤ S₀, 2 ^ (R * s) < 2 ^ S' := fun s hs => by
    have h1 : 2 ^ (R * s) ≤ N_hi := Nat.le_trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left R hs)) (Nat.le_mul_of_pos_left _ hP_pos)
    omega
  have hS'_P : P < 2 ^ S' := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth P)
    (Nat.pow_le_pow_right (by omega) (by dsimp [S']; omega))
  have hS'_R : R < 2 ^ S' := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth R)
    (Nat.pow_le_pow_right (by omega) (by dsimp [S']; omega))
  have hS'_len : x.length < 2 ^ S' := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth x.length)
    (Nat.pow_le_pow_right (by omega) (by dsimp [S']; omega))
  have hS'_const : ∀ {pc : Nat} {d : Fin M.numRegs} {v q : Nat}, M.prog[pc]? = some (.setConst d v q) → v < 2 ^ S' :=
    fun h => Nat.lt_of_lt_of_le (M.setConst_lt_constBound (List.mem_of_getElem? h))
      (Nat.pow_le_pow_right (by omega) (by dsimp [S']; omega))
  let B := mkDPBlocks M hR_pos
  let bBoot := B.bBoot; let bStartSpace := B.bStartSpace; let bStartLayer := B.bStartLayer
  let bCell := B.bCell; let bCheckDone := B.bCheckDone; let bShift := B.bShift
  let bBranch := B.bBranch; let bDetJoin := B.bDetJoin; let bTab := B.bTab
  have hbH : dpDetHasBlock (dpDetMachine M hR_pos hP_pos) 0 (bBoot ++ (bStartSpace ++ (bStartLayer ++
      (bCell ++ (bCheckDone ++ (bShift ++ (bBranch ++ (bDetJoin ++ bTab)))))))) :=
    dpDetHasBlock_self (dpDetMachine M hR_pos hP_pos)
  have hbBoot := dpDet_append_left hbH; dsimp only [bBoot, B, mkDPBlocks] at hbBoot
  have hbT1 := dpDet_append_right hbH (off' := oStartSpace) (by rw [dp_bBoot_length])
  have hbStartSp := dpDet_append_left hbT1; dsimp only [bStartSpace, B, mkDPBlocks] at hbStartSp
  have hbT2 := dpDet_append_right hbT1 (off' := oStartLayer) (by rw [dp_bStartSpace_length])
  have hbStartLRaw := dpDet_append_left hbT2
  have hbStartL := hbStartLRaw; dsimp only [bStartLayer, B, mkDPBlocks] at hbStartL
  have hbT3 := dpDet_append_right hbT2 (off' := oCell) (by rw [dp_bStartLayer_length])
  have hbCellRaw := dpDet_append_left hbT3
  have hbCell := hbCellRaw; dsimp only [bCell, B, mkDPBlocks] at hbCell
  have hbT4 := dpDet_append_right hbT3 (off' := oCheckDone)
    (by rw [dp_bCell_length]; dsimp only [oCell, oCheckDone]; ring)
  have hbChk := dpDet_append_left hbT4; dsimp only [bCheckDone, B, mkDPBlocks] at hbChk
  have hbT5 := dpDet_append_right hbT4 (off' := oShift)
    (by rw [dp_bCheckDone_length]; dsimp only [oCheckDone, oShift]; ring)
  have hbShiftRaw := dpDet_append_left hbT5
  have hbShift := hbShiftRaw; dsimp only [bShift, B, mkDPBlocks] at hbShift
  have hbT6 := dpDet_append_right hbT5 (off' := oExistJoin) (by rw [dp_bShift_length])
  have hbBranch := dpDet_append_left hbT6
  have hbT7 := dpDet_append_right hbT6 (off' := oDetJoin)
    (by rw [dp_bBranch_length]; dsimp only [oComb, oAfterReadQ, oReadInBounds, oReadOob, oReadQ,
      oBranchStart, oUnivJoin, oExistJoin, oDetJoin]; ring)
  have hbDetJ := dpDet_append_left hbT7
  have hbTab : dpDetHasBlock (dpDetMachine M hR_pos hP_pos) oTab
      (dpBuildArmTable (dpStepArm M R_H hR hR_pos oShift oExistJoin oUnivJoin oDetJoin) 0 P oTab) :=
    dpDet_append_right hbT7 (off' := oTab)
      (by rw [dp_bDetJoin_length]; dsimp only [oTab, oDetLtP, oDetGeP, oDetInSp, oDetOob, oDetJoin]; ring)
  have hbCell3 := dpDet_append_left hbCell; have hbCell2 := dpDet_append_left hbCell3
  have hbCell1 := dpDet_append_left hbCell2; have hDetCell := dpDet_append_left hbCell1
  have hShadowZ : HasBlock H.toShadowATM oCell (zeroRegsChain sim 0 R oCell) :=
    dpShadow _ hDetCell (fun ins hi => by
      have h1 := zeroRegsChain_det_noInput sim 0 R oCell ins hi
      have h2 : ∀ i (l : Nat) (o : Nat) ins', ins' ∈ zeroRegsChain sim i l o →
          ins' ≠ .accept ∧ ins' ≠ .reject := by
        intro i l; induction l generalizing i with
        | zero => intro _ _ h; cases h
        | succ l ih =>
          intro o _ h; rcases List.mem_cons.mp h with rfl | h'
          · exact ⟨by simp, by simp⟩
          · exact ih _ _ _ h'
      have ha := h2 0 R oCell ins hi; exact ⟨h1.1.1, h1.1.2, h1.2, ha.1, ha.2⟩)
  have hShadowFill : HasBlock H.toShadowATM (oStartSpace + 4)
      (fillOnesBlock rInSp rN rCnt (oStartSpace + 4) oStartLayer) :=
    dpShadow _ (dpDet_append_right hbStartSp (by dsimp only [oStartSpace]; simp))
      (dp_allNoAcc_of_all (by dsimp only [fillOnesBlock]; rfl))
  have hShadowUnpack : HasBlock H.toShadowATM (oCell + R + 2)
      (unpackRegsChain rWork rCnt rTmp1 rTmp2 sim 0 R (oCell + R + 2)) :=
    dpShadow _ (dpDet_append_right hbCell2 (by dsimp only [R, oCell]; simp; omega)) (fun ins hi => by
      have h1 := unpackRegsChain_det_noInput rWork rCnt rTmp1 rTmp2 sim 0 R (oCell + R + 2) ins hi
      have h2 : ∀ idx k off ins', ins' ∈ unpackRegsChain rWork rCnt rTmp1 rTmp2 sim idx k off →
          ins' ≠ .accept ∧ ins' ≠ .reject := by
        intro idx k; induction k generalizing idx with
        | zero => intro _ _ h; cases h
        | succ k ih =>
          intro off _ h; rcases List.mem_append.mp h with ha | hb
          · exact (dp_allNoAcc_of_all (by dsimp only [peelWordBlock, peelRevBitsBlock]; rfl) _ ha).2.2.2
          · exact ih _ _ _ hb
      have ha := h2 0 R (oCell + R + 2) ins hi; exact ⟨h1.1.1, h1.1.2, h1.2, ha.1, ha.2⟩)
  have hShadowDisp : HasBlock H.toShadowATM (oCell + 16 * R + 3)
      (pcDispChain rTmp1 8 P (oCell + 16 * R + 3) oTab (oCheckDone + 8)) :=
    dpShadow _ (dpDet_append_right hbCell (by dsimp only [R, oCell]; simp; omega)) (fun ins hi => by
      have h1 := pcDispChain_det_noInput rTmp1 8 P (oCell + 16 * R + 3) oTab (oCheckDone + 8) ins hi
      have h2 : ∀ k off ot qo ins', ins' ∈ pcDispChain rTmp1 8 k off ot qo →
          ins' ≠ .accept ∧ ins' ≠ .reject := by
        intro k; induction k with
        | zero => intro _ _ _ _ h; simp [pcDispChain] at h; subst h; exact ⟨by simp, by simp⟩
        | succ k ih =>
          intro _ _ _ _ h; rcases List.mem_append.mp h with ha | hb
          · simp at ha; rcases ha with rfl | rfl <;> exact ⟨by simp, by simp⟩
          · exact ih _ _ _ _ hb
      have ha := h2 P (oCell + 16 * R + 3) oTab (oCheckDone + 8) ins hi; exact ⟨h1.1.1, h1.1.2, h1.2, ha.1, ha.2⟩)
  have hbC4 := dpDet_append_left hbChk; have hbC3 := dpDet_append_left hbC4
  have hbC2 := dpDet_append_left hbC3; have hbC1 := dpDet_append_left hbC2
  have hShadowShl : HasBlock H.toShadowATM (oCheckDone + 12)
      (shlLoopBlock rPow rCnt rTmp1 (oCheckDone + 12) (oCheckDone + 16)) :=
    dpShadow _ (dpDet_append_right hbC2 (by dsimp only [oCheckDone]; simp))
      (dp_allNoAcc_of_all (by dsimp only [shlLoopBlock]; rfl))
  have hShadowNMul : HasBlock H.toShadowATM (oCheckDone + 17)
      (addMultChain rN rPow rTmp1 P (oCheckDone + 17)) :=
    dpShadow _ (dpDet_append_right hbC4 (by dsimp only [oCheckDone]; simp))
      (dp_addMultChain_noAcc rN rPow rTmp1 P (oCheckDone + 17))
  have hBranchJoin : ∀ (isU : Bool) (s t q₀ q₁ pack : Nat) (regs : Fin R_H → Nat),
      s ≤ S₀ → q₀ ≤ P → q₁ ≤ P → pack < 2 ^ (R * s) →
      regs rTmp1 = q₀ → regs rTmp2 = q₁ → regs rPack = pack →
      regs rNonZero = (if t = 0 then 0 else 1) →
      BitsMatch (regs rEval) (P * 2 ^ (R * s)) (fun i => (dpBits M x s t i).1) →
      BitsMatch (regs rHalt) (P * 2 ^ (R * s)) (fun i => (dpBits M x s t i).2.1) →
      BitsMatch (regs rInSp) (P * 2 ^ (R * s)) (fun i => (dpBits M x s t i).2.2) →
      Cfg.InSpace S' (if isU then oUnivJoin else oExistJoin, regs) →
      ∃ tB ≤ 42 * (P * 2 ^ (R * s)) + 8 * P + 90, ∃ rB : Fin R_H → Nat,
        let b₀ := if q₀ < P then dpBits M x s t (pack * P + q₀) else (false, decide (t ≠ 0), true)
        let b₁ := if q₁ < P then dpBits M x s t (pack * P + q₁) else (false, decide (t ≠ 0), true)
        rB rBitE = (if isU then b₀.1 && b₁.1 else b₀.1 || b₁.1).toNat ∧
        rB rBitH = (b₀.2.1 && b₁.2.1).toNat ∧ rB rBitI = (b₀.2.2 && b₁.2.2).toNat ∧
        (∀ r, r.1 < 12 → rB r = regs r) ∧ Cfg.InSpace S' (oShift, rB) ∧
        H.RunsTo x S' tB (if isU then oUnivJoin else oExistJoin, regs) (oShift, rB) :=
    fun isU s t q₀ q₁ pack regs hs hq0 hq1 hp hT1 hT2 hrPk hrNZ hE hH hI hsp => by
    have hoEJ : oExistJoin = 53 + 16 * R + 6 * P := by
      dsimp only [oExistJoin, oShift, oCheckDone, oCell, oStartLayer, oStartSpace, R, P]; ring
    have hoSh : oShift = 44 + 16 * R + 6 * P := by
      dsimp only [oShift, oCheckDone, oCell, oStartLayer, oStartSpace, R, P]; ring
    rw [show oUnivJoin = oExistJoin + 1 by rfl] at hsp ⊢
    exact dpDet_branchJoin_spec M hR_pos hP_pos x S₀ S' oExistJoin oShift isU s t q₀ q₁ pack regs
      hS'_pos h1_lt hS'_pow hS'_P hoEJ hoSh hbBranch hs hq0 hq1 hp hT1 hT2 hrPk hrNZ hE hH hI hsp
  have hDetJoin : ∀ (s t pc' : Nat) (regs' : Fin M.numRegs → Nat) (regs : Fin R_H → Nat),
      s ≤ S₀ → regs rS = s → regs rWork = min pc' P → regs rNonZero = (if t = 0 then 0 else 1) →
      (∀ j : Fin M.numRegs, regs (sim j.1) = regs' j) →
      (∀ j : Fin M.numRegs, regs' j < 2 ^ S') →
      BitsMatch (regs rEval) (P * 2 ^ (R * s)) (fun i => (dpBits M x s t i).1) →
      BitsMatch (regs rHalt) (P * 2 ^ (R * s)) (fun i => (dpBits M x s t i).2.1) →
      BitsMatch (regs rInSp) (P * 2 ^ (R * s)) (fun i => (dpBits M x s t i).2.2) →
      Cfg.InSpace S' (oDetJoin, regs) →
      ∃ tD ≤ 20 * (P * 2 ^ (R * s)) + 15 * R * s + 4 * P + 16 * R + 50, ∃ rD : Fin R_H → Nat,
        let b :=
          if (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) then
            if pc' < P then dpBits M x s t (packRegs s regs' * P + pc') else (false, decide (t ≠ 0), true)
          else (false, false, false)
        rD rBitE = b.1.toNat ∧ rD rBitH = b.2.1.toNat ∧ rD rBitI = b.2.2.toNat ∧
        (∀ r, r.1 < 12 → rD r = regs r) ∧ Cfg.InSpace S' (oShift, rD) ∧
        H.RunsTo x S' tD (oDetJoin, regs) (oShift, rD) := by
    intro s t pc' regs' regs hs hrS hrW hrNZ hrSim hrSp' hE hH hI hsp
    exact dpDet_join_spec M hR_pos hP_pos x S₀ S' oShift oDetJoin s t pc' regs' regs
      hS'_pos h1_lt hS'_pow hS'_P hS'_2R
      (fun s hs => Nat.lt_of_le_of_lt (Nat.le_trans hs (by dsimp only [S']; omega)) Nat.lt_two_pow_self)
      (by dsimp only [oShift, oCheckDone, oCell, oStartLayer, oStartSpace, R, P]; ring)
      (by dsimp only [oDetJoin, oComb, oAfterReadQ, oReadInBounds, oReadOob, oReadQ,
            oBranchStart, oUnivJoin, oExistJoin, oShift, oCheckDone, oCell, oStartLayer, oStartSpace, R, P]; ring)
      hbDetJ hs hrS hrW hrNZ hrSim hrSp' hE hH hI hsp
  have hShiftStep := dpDet_shiftStep_spec M hR_pos hP_pos x S' oPCLoop oShift rfl
    (by dsimp only [oShift, oCheckDone, oCell, oStartLayer, oStartSpace, R, P]; ring) hbShiftRaw
  have hCellStep := dpDet_cellStep_spec M hR_pos hP_pos x S₀ S' oPCLoop oCell oCheckDone oShift oExistJoin oUnivJoin
    oDetJoin oTab hS'_pos h1_lt hS'_pow hS'_2N hS'_2R hS'_P hS'_len hS'_const
    rfl
    rfl
    (by dsimp only [oCheckDone, oCell, oStartLayer, oStartSpace, R, P]; ring)
    (by dsimp only [oShift, oCheckDone, oCell, oStartLayer, oStartSpace, R, P]; ring)
    (by dsimp only [oExistJoin, oShift, oCheckDone, oCell, oStartLayer, oStartSpace, R, P]; ring)
    (by dsimp only [oUnivJoin])
    (by dsimp only [oDetJoin, oComb, oAfterReadQ, oReadInBounds, oReadOob, oReadQ,
          oBranchStart, oUnivJoin, oExistJoin, oShift, oCheckDone, oCell, oStartLayer, oStartSpace, R, P]; ring)
    (by dsimp only [oTab, oDetOob, oDetLtP, oDetGeP, oDetInSp, oDetJoin, oComb, oAfterReadQ,
          oReadInBounds, oReadOob, oReadQ, oBranchStart, oUnivJoin, oExistJoin, oShift,
          oCheckDone, oCell, oStartLayer, oStartSpace, R, P]; ring)
    hbCellRaw
    hbTab
    hShadowZ hShadowUnpack hShadowDisp hBranchJoin hDetJoin hShiftStep
  have hLayerLoop := dpDet_layerLoop_spec M hR_pos hP_pos x S₀ S' oStartLayer oPackLoop oPCLoop oCell oCheckDone
    hS'_P rfl rfl rfl rfl (by dsimp only [oCheckDone, oCell, oStartLayer, oStartSpace, R, P]; ring)
    hbStartLRaw hCellStep
  have hStartSpace : ∀ (s N : Nat) (regs : Fin R_H → Nat),
      s ≤ S₀ → N = P * 2 ^ (R * s) → regs rN = N → Cfg.InSpace S' (oStartSpace, regs) →
      ∃ r2 : Fin R_H → Nat,
        r2 rNonZero = 0 ∧
        BitsMatch (r2 rEval) N (fun i => (dpBits M x s 0 i).1) ∧
        BitsMatch (r2 rHalt) N (fun i => (dpBits M x s 0 i).2.1) ∧
        BitsMatch (r2 rInSp) N (fun i => (dpBits M x s 0 i).2.2) ∧
        (∀ r : Fin R_H, r ≠ rCnt → r ≠ rInSp → r ≠ rEval → r ≠ rHalt → r ≠ rNonZero → r2 r = regs r) ∧
        Cfg.InSpace S' (oStartLayer, r2) ∧
        H.RunsTo x S' (4 + (3 * N + 2)) (oStartSpace, regs) (oStartLayer, r2) := by
    intro s N regs hs hN_eq hrN hsp
    have hbSp0 := dpDet_append_left hbStartSp
    have pS0 : H.prog[oStartSpace + 0]? = some (.setConst rEval 0 (oStartSpace + 1)) :=
      dpDet_get? hbSp0 (i := 0) rfl
    have pS1 : H.prog[oStartSpace + 1]? = some (.setConst rHalt 0 (oStartSpace + 2)) :=
      dpDet_get? hbSp0 (i := 1) rfl
    have pS2 : H.prog[oStartSpace + 2]? = some (.setConst rNonZero 0 (oStartSpace + 3)) :=
      dpDet_get? hbSp0 (i := 2) rfl
    have pS3 : H.prog[oStartSpace + 3]? = some (.setConst rInSp 0 (oStartSpace + 4)) :=
      dpDet_get? hbSp0 (i := 3) rfl
    let r1 := updateReg (updateReg (updateReg (updateReg regs rEval 0) rHalt 0) rNonZero 0) rInSp 0
    have hsp1 : Cfg.InSpace S' (oStartSpace + 4, r1) := dp_inSpace_update
      (dp_inSpace_update (dp_inSpace_update (dp_inSpace_update hsp (Nat.two_pow_pos S'))
        (Nat.two_pow_pos S')) (Nat.two_pow_pos S')) (Nat.two_pow_pos S')
    have sS03 : H.RunsTo x S' 4 (oStartSpace, regs) (oStartSpace + 4, r1) :=
      (((DetWordMachine.RunsTo.single hsp
          (by unfold DetWordMachine.step; rw [Nat.add_zero] at pS0; rw [pS0]; rfl)).trans
        (DetWordMachine.RunsTo.single (dp_inSpace_pc (dp_inSpace_update hsp (Nat.two_pow_pos S')))
          (by unfold DetWordMachine.step; rw [pS1]; rfl))).trans
        (DetWordMachine.RunsTo.single (dp_inSpace_pc (dp_inSpace_update (dp_inSpace_update hsp (Nat.two_pow_pos S'))
          (Nat.two_pow_pos S'))) (by unfold DetWordMachine.step; rw [pS2]; rfl))).trans
        (DetWordMachine.RunsTo.single (dp_inSpace_pc (dp_inSpace_update (dp_inSpace_update (dp_inSpace_update hsp
          (Nat.two_pow_pos S')) (Nat.two_pow_pos S')) (Nat.two_pow_pos S')))
          (by unfold DetWordMachine.step; rw [pS3]; rfl))
    have hr1N : r1 rN = N := by
      dsimp [r1]; rw [updateReg_ne _ (by simp [rN, rInSp]), updateReg_ne _ (by simp [rN, rNonZero]),
        updateReg_ne _ (by simp [rN, rHalt]), updateReg_ne _ (by simp [rN, rEval]), hrN]
    have sFill := DetWordMachine.RunsTo.ofShadow <| fillOnesBlock_spec (H := H.toShadowATM) (n := x.length)
      (Fin.ne_of_val_ne (by simp [rInSp, rCnt])) (Fin.ne_of_val_ne (by simp [rN, rCnt]))
      (Fin.ne_of_val_ne (by simp [rN, rInSp])) hShadowFill r1 hsp1 (updateReg_same _ _ _)
      (by rw [hr1N, hN_eq]; exact hS'_2N s hs)
    rw [hr1N] at sFill
    let r2 := updateReg (updateReg r1 rCnt 0) rInSp (2 ^ N - 1)
    have hsp2 : Cfg.InSpace S' (oStartLayer, r2) :=
      dp_inSpace_update (dp_inSpace_update hsp1 (Nat.two_pow_pos S'))
        (by have := Nat.two_pow_pos N; have := hS'_2N s hs; rw [hN_eq]; omega)
    have hr2_ne : ∀ r : Fin R_H, r ≠ rCnt → r ≠ rInSp → r ≠ rEval → r ≠ rHalt → r ≠ rNonZero → r2 r = regs r :=
      fun r h1 h2 h3 h4 h5 => by
        dsimp [r2, r1]; rw [updateReg_ne _ h2, updateReg_ne _ h1, updateReg_ne _ h2,
          updateReg_ne _ h5, updateReg_ne _ h4, updateReg_ne _ h3]
    refine ⟨r2, ?_, ?_, ?_, ?_, hr2_ne, hsp2, sS03.trans sFill⟩
    · dsimp [r2, r1]; rw [updateReg_ne _ (by simp [rNonZero, rInSp]), updateReg_ne _ (by simp [rNonZero, rCnt]),
        updateReg_ne _ (by simp [rNonZero, rInSp]), updateReg_same]
    · dsimp [r2, r1]; rw [updateReg_ne _ (by simp [rEval, rInSp]), updateReg_ne _ (by simp [rEval, rCnt]),
        updateReg_ne _ (by simp [rEval, rInSp]), updateReg_ne _ (by simp [rEval, rNonZero]),
        updateReg_ne _ (by simp [rEval, rHalt]), updateReg_same]; exact bitsMatch_zero N
    · dsimp [r2, r1]; rw [updateReg_ne _ (by simp [rHalt, rInSp]), updateReg_ne _ (by simp [rHalt, rCnt]),
        updateReg_ne _ (by simp [rHalt, rInSp]), updateReg_ne _ (by simp [rHalt, rNonZero]), updateReg_same]
      exact bitsMatch_zero N
    · dsimp [r2]; rw [updateReg_same]; exact bitsMatch_allOnes N
  have pC0 := dpDet_get? hbC1 (i := 0) (rfl : B.bCheckDone[0]? = some (.copy rEval rNextE (oCheckDone + 1)))
  have pC1 := dpDet_get? hbC1 (i := 1) (rfl : B.bCheckDone[1]? = some (.copy rHalt rNextH (oCheckDone + 2)))
  have pC2 := dpDet_get? hbC1 (i := 2) (rfl : B.bCheckDone[2]? = some (.copy rInSp rNextI (oCheckDone + 3)))
  have pC3 := dpDet_get? hbC1 (i := 3)
    (rfl : B.bCheckDone[3]? = some (.branchOdd rInSp (oCheckDone + 10) (oCheckDone + 4)))
  have pC4 := dpDet_get? hbC1 (i := 4)
    (rfl : B.bCheckDone[4]? = some (.branchOdd rHalt (oCheckDone + 7) (oCheckDone + 5)))
  have pC5 := dpDet_get? hbC1 (i := 5)
    (rfl : B.bCheckDone[5]? = some (.branchOdd rEval (oCheckDone + 8) (oCheckDone + 9)))
  have pC7 := dpDet_get? hbC1 (i := 7) (rfl : B.bCheckDone[7]? = some (.setConst rNonZero 1 oStartLayer))
  have pC8 := dpDet_get? hbC1 (i := 8) (rfl : B.bCheckDone[8]? = some .reject)
  have pC9 := dpDet_get? hbC1 (i := 9) (rfl : B.bCheckDone[9]? = some .accept)
  let mkC3 (rL : Fin R_H → Nat) :=
    updateReg (updateReg (updateReg rL rEval (rL rNextE)) rHalt (rL rNextH)) rInSp (rL rNextI)
  have hC03Step : ∀ (rL : Fin R_H → Nat) (hspL : Cfg.InSpace S' (oCheckDone, rL)),
      Cfg.InSpace S' (oCheckDone + 3, mkC3 rL) ∧
      H.RunsTo x S' 3 (oCheckDone, rL) (oCheckDone + 3, mkC3 rL) := fun rL hspL => by
    let rC1 := updateReg rL rEval (rL rNextE)
    let rC2 := updateReg rC1 rHalt (rL rNextH)
    have hspC1 : Cfg.InSpace S' (oCheckDone + 1, rC1) := dp_inSpace_update hspL (hspL rNextE)
    have hspC2 : Cfg.InSpace S' (oCheckDone + 2, rC2) := dp_inSpace_update hspC1 (hspL rNextH)
    have hspC3 : Cfg.InSpace S' (oCheckDone + 3, mkC3 rL) := dp_inSpace_update hspC2 (hspL rNextI)
    have hrC1H : rC1 rNextH = rL rNextH :=
      updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rNextH, rEval]; omega)) _
    have hrC2I : rC2 rNextI = rL rNextI := by
      dsimp [rC2, rC1]; rw [updateReg_ne _ (by simp [rNextI, rHalt]), updateReg_ne _ (by simp [rNextI, rEval])]
    exact ⟨hspC3, ((DetWordMachine.RunsTo.single hspL
      (by unfold DetWordMachine.step; rw [Nat.add_zero] at pC0; rw [pC0]; rfl)).trans
      (DetWordMachine.RunsTo.single hspC1 (by unfold DetWordMachine.step; rw [pC1]; dsimp only; rw [hrC1H]; rfl))).trans
      (DetWordMachine.RunsTo.single hspC2 (by unfold DetWordMachine.step; rw [pC2]; dsimp only; rw [hrC2I]; rfl))⟩
  have hOuter : ∀ (rem s : Nat) (regs : Fin R_H → Nat),
      s + rem = S₀ → regs rS = s → regs rPow = 2 ^ (R * s) → regs rN = P * 2 ^ (R * s) →
      Cfg.InSpace S' (oStartSpace, regs) →
      ∃ t ≤ (t₀ + 1) * (rem + 1) * (N_hi * N_hi * (125 * R + 65 * P + 260) + 20 * N_hi + 60),
        H.HaltsIn x t (oStartSpace, regs) ∧ H.eval x t (oStartSpace, regs) = M.eval x t₀ (initWordCfg R) := by
    intro rem
    induction rem with
    | zero =>
      intro s regs hs_eq hrS hrPow hrN hsp
      have hs : s = S₀ := by omega
      rw [hs] at hrS hrPow hrN
      obtain ⟨r2, hr2NZ, hr2E, hr2H, hr2I, hr2_ne, hsp2, hs03⟩ :=
        hStartSpace S₀ N_hi regs (le_refl _) rfl hrN hsp
      have hTime : ∀ (k t : Nat) (rT : Fin R_H → Nat),
          t + k = t₀ → rT rS = S₀ → rT rPow = 2 ^ (R * S₀) → rT rN = N_hi →
          rT rNonZero = (if t = 0 then 0 else 1) →
          BitsMatch (rT rEval) N_hi (fun i => (dpBits M x S₀ t i).1) →
          BitsMatch (rT rHalt) N_hi (fun i => (dpBits M x S₀ t i).2.1) →
          BitsMatch (rT rInSp) N_hi (fun i => (dpBits M x S₀ t i).2.2) →
          Cfg.InSpace S' (oStartLayer, rT) →
          ¬ M.HaltsIn x t (initWordCfg R) →
          ∃ tF ≤ (k + 1) * (N_hi * N_hi * (120 * R + 60 * P + 240) + 7 * N_hi + 18),
            H.HaltsIn x tF (oStartLayer, rT) ∧ H.eval x tF (oStartLayer, rT) = M.eval x t₀ (initWordCfg R) := by
        intro k
        induction k with
        | zero =>
          intro t rT ht _ _ _ _ _ _ _ _ hNH_t
          have hts : t = t₀ := by omega
          subst hts
          exact absurd hh₀ hNH_t
        | succ k ihK =>
          intro t rT ht hrTS hrTPo hrTN hrTNZ hTE hTH hTI hspT _
          obtain ⟨tL, htL, rL, hLS, hLPo, hLN, _, hLNE, hLNH, hLNI, hspL, sL⟩ :=
            hLayerLoop S₀ t rT (le_refl _) hrTS hrTPo hrTN hrTNZ hTE hTH hTI hspT
          let rC3 := mkC3 rL
          obtain ⟨hspC3, sC03⟩ := hC03Step rL hspL
          have h0N : 0 < N_hi := Nat.mul_pos hP_pos (Nat.two_pow_pos _)
          have hCfg0 : dpCfgOf R S₀ 0 P = initWordCfg R := by
            dsimp [dpCfgOf, initWordCfg]; simp [Nat.zero_mod, Nat.zero_div, unpackReg]
          have hsb_t1 : M.SpaceBoundedRun x S₀ (t + 1) (initWordCfg R) :=
            spaceBoundedRun_le_fuel (by omega) hsb₀
          have hbI1 : (dpBits M x S₀ (t + 1) 0).2.2 = true :=
            (dpBits_inSpace_aux M hP_pos x S₀ (t + 1) 0 h0N).mpr (hCfg0 ▸ hsb_t1)
          have hrC3I : rC3 rInSp % 2 = 1 := by
            have := hLNI.2 0 h0N; simp at this; dsimp [rC3, mkC3]; rw [updateReg_same, this, hbI1]; rfl
          have hspec0 := dpBits_spec M hP_pos x S₀ (t + 1) 0 h0N (hCfg0 ▸ hsb_t1)
          rw [hCfg0] at hspec0
          have sC34 : H.RunsTo x S' 1 (oCheckDone + 3, rC3) (oCheckDone + 4, rC3) :=
            DetWordMachine.RunsTo.single hspC3 (by unfold DetWordMachine.step; rw [pC3]; dsimp only; rw [hrC3I]; rfl)
          have hrC3H : rC3 rHalt % 2 = (dpBits M x S₀ (t + 1) 0).2.1.toNat := by
            have := hLNH.2 0 h0N; simp at this
            dsimp [rC3, mkC3]; rw [updateReg_ne _ (by simp [rHalt, rInSp]), updateReg_same, this]
          have hrC3E : rC3 rEval % 2 = (dpBits M x S₀ (t + 1) 0).1.toNat := by
            have := hLNE.2 0 h0N; simp at this
            dsimp [rC3, mkC3]
            rw [updateReg_ne _ (by simp [rEval, rInSp]), updateReg_ne _ (by simp [rEval, rHalt]), updateReg_same, this]
          by_cases hHalt : (dpBits M x S₀ (t + 1) 0).2.1 = true
          · have hHalts_t1 : M.HaltsIn x (t + 1) (initWordCfg R) := hspec0.1.mp hHalt
            have heval_eq : (dpBits M x S₀ (t + 1) 0).1 = M.eval x t₀ (initWordCfg R) := by
              rw [hspec0.2]; exact (M.eval_eq_of_haltsIn hHalts_t1 (by omega)).symm
            have s45 : H.RunsTo x S' 1 (oCheckDone + 4, rC3) (oCheckDone + 5, rC3) :=
              DetWordMachine.RunsTo.single (dp_inSpace_pc hspC3)
                (by unfold DetWordMachine.step; rw [pC4]; dsimp only; rw [hrC3H, hHalt]; rfl)
            have h2 : H.HaltsIn x 2 (oCheckDone + 5, rC3) ∧
                H.eval x 2 (oCheckDone + 5, rC3) = (dpBits M x S₀ (t + 1) 0).1 := by
              cases hb : (dpBits M x S₀ (t + 1) 0).1
              · have hs5 : H.step x (oCheckDone + 5, rC3) = .next (oCheckDone + 8, rC3) := by
                  unfold DetWordMachine.step; rw [pC5]; dsimp only; rw [hrC3E, hb]; rfl
                have hs8 : H.step x (oCheckDone + 8, rC3) = .rej := by unfold DetWordMachine.step; rw [pC8]
                simp [DetWordMachine.HaltsIn, DetWordMachine.eval, hs5, hs8]
              · have hs5 : H.step x (oCheckDone + 5, rC3) = .next (oCheckDone + 9, rC3) := by
                  unfold DetWordMachine.step; rw [pC5]; dsimp only; rw [hrC3E, hb]; rfl
                have hs9 : H.step x (oCheckDone + 9, rC3) = .acc := by unfold DetWordMachine.step; rw [pC9]
                simp [DetWordMachine.HaltsIn, DetWordMachine.eval, hs5, hs9]
            have hLift := (sL.trans ((sC03.trans sC34).trans s45)).lift (x := x) (t₂ := 2)
            refine ⟨tL + (3 + 1 + 1) + 2, by
              have hmul : (k + 1 + 1) * (N_hi * N_hi * (120 * R + 60 * P + 240) + 7 * N_hi + 18) =
                  (k + 1) * (N_hi * N_hi * (120 * R + 60 * P + 240) + 7 * N_hi + 18) +
                    (N_hi * N_hi * (120 * R + 60 * P + 240) + 7 * N_hi + 18) := by ring
              have htL' : tL ≤ N_hi * N_hi * (120 * R + 60 * P + 240) + 7 * N_hi + 10 := htL
              omega, hLift.1.mpr h2.1, hLift.2.2.trans (h2.2.trans heval_eq)⟩
          · have hHf : (dpBits M x S₀ (t + 1) 0).2.1 = false := by
              cases hb : (dpBits M x S₀ (t + 1) 0).2.1
              · rfl
              · exact absurd hb hHalt
            have hNH1 : ¬ M.HaltsIn x (t + 1) (initWordCfg R) := fun hh =>
              absurd (hspec0.1.mpr hh) hHalt
            let rNext := updateReg rC3 rNonZero 1
            have hspNext : Cfg.InSpace S' (oStartLayer, rNext) := dp_inSpace_update hspC3 h1_lt
            have s47 : H.RunsTo x S' 2 (oCheckDone + 4, rC3) (oStartLayer, rNext) :=
              (DetWordMachine.RunsTo.single (c₂ := (oCheckDone + 7, rC3)) (dp_inSpace_pc hspC3)
                (by unfold DetWordMachine.step; rw [pC4]; dsimp only; rw [hrC3H, hHf]; rfl)).trans
                (DetWordMachine.RunsTo.single (dp_inSpace_pc hspC3) (by unfold DetWordMachine.step; rw [pC7]; rfl))
            have hNext_3 : ∀ r : Fin R_H, r.1 < 3 → rNext r = rL r := fun r hr => by
              dsimp [rNext, rC3, mkC3]
              rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rNonZero]; omega)),
                  updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rInSp]; omega)),
                  updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rHalt]; omega)),
                  updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rEval]; omega))]
            have hrNE : rNext rEval = rL rNextE := by
              dsimp [rNext, rC3, mkC3]; rw [updateReg_ne _ (by simp [rEval, rNonZero]),
                updateReg_ne _ (by simp [rEval, rInSp]), updateReg_ne _ (by simp [rEval, rHalt]), updateReg_same]
            have hrNH : rNext rHalt = rL rNextH := by
              dsimp [rNext, rC3, mkC3]; rw [updateReg_ne _ (by simp [rHalt, rNonZero]),
                updateReg_ne _ (by simp [rHalt, rInSp]), updateReg_same]
            have hrNI : rNext rInSp = rL rNextI := by
              dsimp [rNext, rC3, mkC3]; rw [updateReg_ne _ (by simp [rInSp, rNonZero]), updateReg_same]
            obtain ⟨tF, htF, hhF, hevF⟩ := ihK (t + 1) rNext (by omega)
              (hNext_3 rS (by simp [rS]) ▸ hLS) (hNext_3 rPow (by simp [rPow]) ▸ hLPo)
              (hNext_3 rN (by simp [rN]) ▸ hLN) (updateReg_same _ _ _)
              (hrNE ▸ hLNE) (hrNH ▸ hLNH) (hrNI ▸ hLNI) hspNext hNH1
            have hLift := (sL.trans ((sC03.trans sC34).trans s47)).lift (x := x) (t₂ := tF)
            refine ⟨tL + (3 + 1 + 2) + tF, ?_, hLift.1.mpr hhF, hLift.2.2.trans hevF⟩
            · have hmul : (k + 1 + 1) * (N_hi * N_hi * (120 * R + 60 * P + 240) + 7 * N_hi + 18) =
                  (k + 1) * (N_hi * N_hi * (120 * R + 60 * P + 240) + 7 * N_hi + 18) +
                    (N_hi * N_hi * (120 * R + 60 * P + 240) + 7 * N_hi + 18) := by ring
              have htL' : tL ≤ N_hi * N_hi * (120 * R + 60 * P + 240) + 7 * N_hi + 10 := htL; omega
      have hr2_3 : ∀ r : Fin R_H, r.1 < 3 → r2 r = regs r := fun r hr =>
        hr2_ne r (Fin.ne_of_val_ne (by dsimp only [rCnt]; omega))
          (Fin.ne_of_val_ne (by dsimp only [rInSp]; omega))
          (Fin.ne_of_val_ne (by dsimp only [rEval]; omega))
          (Fin.ne_of_val_ne (by dsimp only [rHalt]; omega))
          (Fin.ne_of_val_ne (by dsimp only [rNonZero]; omega))
      obtain ⟨tF, htF, hhF, hevF⟩ := hTime t₀ 0 r2 (by omega)
        (hr2_3 rS (by simp [rS]) ▸ hrS) (hr2_3 rPow (by simp [rPow]) ▸ hrPow) (hr2_3 rN (by simp [rN]) ▸ hrN)
        (by simpa using hr2NZ) hr2E hr2H hr2I hsp2 (by simp [RuzzoATM.HaltsIn])
      have hLift := hs03.lift (x := x) (t₂ := tF)
      refine ⟨4 + (3 * N_hi + 2) + tF, ?_, hLift.1.mpr hhF, hLift.2.2.trans hevF⟩
      · let C₀ := N_hi * N_hi * (120 * R + 60 * P + 240) + 7 * N_hi + 18
        have hrem : 4 + (3 * N_hi + 2) ≤ (t₀ + 1) * (5 * N_hi + 6) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega : 0 < t₀ + 1))
        have hC₀_diff : (t₀ + 1) * (N_hi * N_hi * (125 * R + 65 * P + 260) + 20 * N_hi + 60) =
            (t₀ + 1) * C₀ + (t₀ + 1) * (N_hi * N_hi * (5 * R + 5 * P + 20) + 13 * N_hi + 42) := by
          dsimp [C₀]; ring
        have hlin' := Nat.mul_le_mul_left (t₀ + 1)
          (by omega : 5 * N_hi + 6 ≤ N_hi * N_hi * (5 * R + 5 * P + 20) + 13 * N_hi + 42)
        have hadd1 : (t₀ + 1) * (0 + 1) = t₀ + 1 := by ring
        rw [hadd1, hC₀_diff]; clear * - htF hrem hlin'; dsimp only [C₀]; omega
    | succ rem ihRem =>
      intro s regs hs_eq hrS hrPow hrN hsp
      let N := P * 2 ^ (R * s)
      have hs_lt : s + 1 ≤ S₀ := by omega
      have hs : s ≤ S₀ := by omega
      have hN_hi : N ≤ N_hi := Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left R hs))
      have hN1_hi : P * 2 ^ (R * (s + 1)) ≤ N_hi :=
        Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left R hs_lt))
      obtain ⟨r2, hr2NZ, hr2E, hr2H, hr2I, hr2_ne, hsp2, hs03⟩ :=
        hStartSpace s N regs hs rfl hrN hsp
      have hTimeLess : ∀ (k t : Nat) (rT : Fin R_H → Nat),
          t + k = t₀ → rT rS = s → rT rPow = 2 ^ (R * s) → rT rN = N →
          rT rNonZero = (if t = 0 then 0 else 1) →
          BitsMatch (rT rEval) N (fun i => (dpBits M x s t i).1) →
          BitsMatch (rT rHalt) N (fun i => (dpBits M x s t i).2.1) →
          BitsMatch (rT rInSp) N (fun i => (dpBits M x s t i).2.2) →
          Cfg.InSpace S' (oStartLayer, rT) →
          M.SpaceBoundedRun x s t (initWordCfg R) →
          ¬ M.HaltsIn x t (initWordCfg R) →
          ∃ tF ≤ (k + 1) * (N * N * (120 * R + 60 * P + 240) + 7 * N + 18) +
              (3 * P * 2 ^ (R * (s + 1)) + 3 * R + 2 * P + 12) +
              (t₀ + 1) * (rem + 1) * (N_hi * N_hi * (125 * R + 65 * P + 260) + 20 * N_hi + 60),
            H.HaltsIn x tF (oStartLayer, rT) ∧ H.eval x tF (oStartLayer, rT) = M.eval x t₀ (initWordCfg R) := by
        intro k
        induction k with
        | zero =>
          intro t rT ht _ _ _ _ _ _ _ _ _ hNH_t
          have hts : t = t₀ := by omega
          subst hts
          exact absurd hh₀ hNH_t
        | succ k ihK =>
          intro t rT ht hrTS hrTPo hrTN hrTNZ hTE hTH hTI hspT hsb_t _
          obtain ⟨tL, htL, rL, hLS, hLPo, hLN, _, hLNE, hLNH, hLNI, hspL, sL⟩ :=
            hLayerLoop s t rT hs hrTS hrTPo hrTN hrTNZ hTE hTH hTI hspT
          let rC3 := mkC3 rL
          obtain ⟨hspC3, sC03⟩ := hC03Step rL hspL
          have h0N : 0 < N := Nat.mul_pos hP_pos (Nat.two_pow_pos _)
          have hCfg0 : dpCfgOf R s 0 P = initWordCfg R := by
            dsimp [dpCfgOf, initWordCfg]; simp [Nat.zero_mod, Nat.zero_div, unpackReg]
          have hrC3I : rC3 rInSp % 2 = (dpBits M x s (t + 1) 0).2.2.toNat := by
            have := hLNI.2 0 h0N; simp at this; dsimp [rC3, mkC3]; rw [updateReg_same, this]
          by_cases hInSp : (dpBits M x s (t + 1) 0).2.2 = true
          · have hsb_t1 : M.SpaceBoundedRun x s (t + 1) (initWordCfg R) := by
              rw [← hCfg0]; exact (dpBits_inSpace_aux M hP_pos x s (t + 1) 0 h0N).mp hInSp
            have hspec0 := dpBits_spec M hP_pos x s (t + 1) 0 h0N (hCfg0 ▸ hsb_t1)
            rw [hCfg0] at hspec0
            have sC34 : H.RunsTo x S' 1 (oCheckDone + 3, rC3) (oCheckDone + 4, rC3) :=
              DetWordMachine.RunsTo.single hspC3
                (by unfold DetWordMachine.step; rw [pC3]; dsimp only; rw [hrC3I, hInSp]; rfl)
            have hrC3H : rC3 rHalt % 2 = (dpBits M x s (t + 1) 0).2.1.toNat := by
              have := hLNH.2 0 h0N; simp at this
              dsimp [rC3, mkC3]; rw [updateReg_ne _ (by simp [rHalt, rInSp]), updateReg_same, this]
            have hrC3E : rC3 rEval % 2 = (dpBits M x s (t + 1) 0).1.toNat := by
              have := hLNE.2 0 h0N; simp at this
              dsimp [rC3, mkC3]
              rw [updateReg_ne _ (by simp [rEval, rInSp]), updateReg_ne _ (by simp [rEval, rHalt]),
                updateReg_same, this]
            by_cases hHalt : (dpBits M x s (t + 1) 0).2.1 = true
            · have hHalts_t1 : M.HaltsIn x (t + 1) (initWordCfg R) := hspec0.1.mp hHalt
              have heval_eq : (dpBits M x s (t + 1) 0).1 = M.eval x t₀ (initWordCfg R) := by
                rw [hspec0.2]; exact (M.eval_eq_of_haltsIn hHalts_t1 (by omega)).symm
              have s45 : H.RunsTo x S' 1 (oCheckDone + 4, rC3) (oCheckDone + 5, rC3) :=
                DetWordMachine.RunsTo.single (dp_inSpace_pc hspC3)
                  (by unfold DetWordMachine.step; rw [pC4]; dsimp only; rw [hrC3H, hHalt]; rfl)
              have h2 : H.HaltsIn x 2 (oCheckDone + 5, rC3) ∧
                  H.eval x 2 (oCheckDone + 5, rC3) = (dpBits M x s (t + 1) 0).1 := by
                cases hb : (dpBits M x s (t + 1) 0).1
                · have hs5 : H.step x (oCheckDone + 5, rC3) = .next (oCheckDone + 8, rC3) := by
                    unfold DetWordMachine.step; rw [pC5]; dsimp only; rw [hrC3E, hb]; rfl
                  have hs8 : H.step x (oCheckDone + 8, rC3) = .rej := by unfold DetWordMachine.step; rw [pC8]
                  simp [DetWordMachine.HaltsIn, DetWordMachine.eval, hs5, hs8]
                · have hs5 : H.step x (oCheckDone + 5, rC3) = .next (oCheckDone + 9, rC3) := by
                    unfold DetWordMachine.step; rw [pC5]; dsimp only; rw [hrC3E, hb]; rfl
                  have hs9 : H.step x (oCheckDone + 9, rC3) = .acc := by unfold DetWordMachine.step; rw [pC9]
                  simp [DetWordMachine.HaltsIn, DetWordMachine.eval, hs5, hs9]
              have hLift := (sL.trans ((sC03.trans sC34).trans s45)).lift (x := x) (t₂ := 2)
              refine ⟨tL + (3 + 1 + 1) + 2, by
                have : (k + 1 + 1) * (N * N * (120 * R + 60 * P + 240) + 7 * N + 18) ≥
                    1 * (N * N * (120 * R + 60 * P + 240) + 7 * N + 18) :=
                  Nat.mul_le_mul_right _ (by omega)
                have htL' : tL ≤ N * N * (120 * R + 60 * P + 240) + 7 * N + 10 := htL
                omega, hLift.1.mpr h2.1, hLift.2.2.trans (h2.2.trans heval_eq)⟩
            · have hHf : (dpBits M x s (t + 1) 0).2.1 = false := by
                cases hb : (dpBits M x s (t + 1) 0).2.1
                · rfl
                · exact absurd hb hHalt
              have hNH1 : ¬ M.HaltsIn x (t + 1) (initWordCfg R) := fun hh =>
                absurd (hspec0.1.mpr hh) hHalt
              let rNext := updateReg rC3 rNonZero 1
              have hspNext : Cfg.InSpace S' (oStartLayer, rNext) := dp_inSpace_update hspC3 h1_lt
              have s47 : H.RunsTo x S' 2 (oCheckDone + 4, rC3) (oStartLayer, rNext) :=
                (DetWordMachine.RunsTo.single (c₂ := (oCheckDone + 7, rC3)) (dp_inSpace_pc hspC3)
                  (by unfold DetWordMachine.step; rw [pC4]; dsimp only; rw [hrC3H, hHf]; rfl)).trans
                  (DetWordMachine.RunsTo.single (dp_inSpace_pc hspC3)
                    (by unfold DetWordMachine.step; rw [pC7]; rfl))
              have hNext_3 : ∀ r : Fin R_H, r.1 < 3 → rNext r = rL r := fun r hr => by
                dsimp [rNext, rC3, mkC3]
                rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rNonZero]; omega)),
                    updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rInSp]; omega)),
                    updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rHalt]; omega)),
                    updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rEval]; omega))]
              have hrNE : rNext rEval = rL rNextE := by
                dsimp [rNext, rC3, mkC3]; rw [updateReg_ne _ (by simp [rEval, rNonZero]),
                  updateReg_ne _ (by simp [rEval, rInSp]), updateReg_ne _ (by simp [rEval, rHalt]), updateReg_same]
              have hrNH : rNext rHalt = rL rNextH := by
                dsimp [rNext, rC3, mkC3]; rw [updateReg_ne _ (by simp [rHalt, rNonZero]),
                  updateReg_ne _ (by simp [rHalt, rInSp]), updateReg_same]
              have hrNI : rNext rInSp = rL rNextI := by
                dsimp [rNext, rC3, mkC3]; rw [updateReg_ne _ (by simp [rInSp, rNonZero]), updateReg_same]
              obtain ⟨tF, htF, hhF, hevF⟩ := ihK (t + 1) rNext (by omega)
                (hNext_3 rS (by simp [rS]) ▸ hLS) (hNext_3 rPow (by simp [rPow]) ▸ hLPo)
                (hNext_3 rN (by simp [rN]) ▸ hLN) (updateReg_same _ _ _)
                (hrNE ▸ hLNE) (hrNH ▸ hLNH) (hrNI ▸ hLNI) hspNext hsb_t1 hNH1
              have hLift := (sL.trans ((sC03.trans sC34).trans s47)).lift (x := x) (t₂ := tF)
              refine ⟨tL + (3 + 1 + 2) + tF, ?_, hLift.1.mpr hhF, hLift.2.2.trans hevF⟩
              · have hmul : (k + 1 + 1) * (N * N * (120 * R + 60 * P + 240) + 7 * N + 18) =
                    (k + 1) * (N * N * (120 * R + 60 * P + 240) + 7 * N + 18) +
                      (N * N * (120 * R + 60 * P + 240) + 7 * N + 18) := by ring
                have htL' : tL ≤ N * N * (120 * R + 60 * P + 240) + 7 * N + 10 := htL
                omega
          · have hInSpF : (dpBits M x s (t + 1) 0).2.2 = false := by
              cases hb : (dpBits M x s (t + 1) 0).2.2
              · rfl
              · exact absurd hb hInSp
            have sC310 : H.RunsTo x S' 1 (oCheckDone + 3, rC3) (oCheckDone + 10, rC3) :=
              DetWordMachine.RunsTo.single hspC3
                (by unfold DetWordMachine.step; rw [pC3]; dsimp only; rw [hrC3I, hInSpF]; rfl)
            have pC10 : H.prog[oCheckDone + 10]? = some (.inc rS (oCheckDone + 11)) := dpDet_get? hbC1 (i := 10) rfl
            have pC11 : H.prog[oCheckDone + 11]? = some (.setConst rCnt R (oCheckDone + 12)) :=
              dpDet_get? hbC1 (i := 11) rfl
            have pC16 : H.prog[oCheckDone + 16]? = some (.setConst rN 0 (oCheckDone + 17)) :=
              dpDet_get? (dpDet_append_right hbC3 (by dsimp only [oCheckDone]; simp)) (i := 0) rfl
            have pCGo : H.prog[oCheckDone + 17 + 4 * P]? = some (.goto oStartSpace) :=
              dpDet_get? (dpDet_append_right hbChk (by dsimp only [P, oCheckDone]; simp; omega)) (i := 0) rfl
            have hrC3S : rC3 rS = s := by
              dsimp [rC3, mkC3]; rw [updateReg_ne _ (by simp [rS, rInSp]), updateReg_ne _ (by simp [rS, rHalt]),
                updateReg_ne _ (by simp [rS, rEval]), hLS]
            have hrC3Po : rC3 rPow = 2 ^ (R * s) := by
              dsimp [rC3, mkC3]; rw [updateReg_ne _ (by simp [rPow, rInSp]),
                updateReg_ne _ (by simp [rPow, rHalt]), updateReg_ne _ (by simp [rPow, rEval]), hLPo]
            let rI1 := updateReg (updateReg rC3 rS (s + 1)) rCnt R
            have hs1_lt : s + 1 < 2 ^ S' :=
              Nat.lt_of_le_of_lt (show s + 1 ≤ S' by dsimp only [S']; omega) Nat.lt_two_pow_self
            have hspI1 : Cfg.InSpace S' (oCheckDone + 12, rI1) :=
              dp_inSpace_update (dp_inSpace_update hspC3 hs1_lt) hS'_R
            have sI01 : H.RunsTo x S' 2 (oCheckDone + 10, rC3) (oCheckDone + 12, rI1) :=
              (DetWordMachine.RunsTo.single (dp_inSpace_pc hspC3)
                (by unfold DetWordMachine.step; rw [pC10]; dsimp only; rw [hrC3S]; rfl)).trans
                (DetWordMachine.RunsTo.single (dp_inSpace_pc (dp_inSpace_update hspC3 hs1_lt))
                  (by unfold DetWordMachine.step; rw [pC11]; rfl))
            have hrI1Po : rI1 rPow = 2 ^ (R * s) := by
              dsimp [rI1]; rw [updateReg_ne _ (by simp [rPow, rCnt]), updateReg_ne _ (by simp [rPow, rS]), hrC3Po]
            have hrI1C : rI1 rCnt = R := updateReg_same _ _ _
            have hshl_lt : 2 ^ (R * s) * 2 ^ R < 2 ^ S' := by
              rw [← Nat.pow_add, show R * s + R = R * (s + 1) by ring]; exact hS'_2R (s + 1) hs_lt
            have sShl := DetWordMachine.RunsTo.ofShadow <| shlLoopBlock_spec (H := H.toShadowATM) (n := x.length)
              (Fin.ne_of_val_ne (by change 1 ≠ 12; decide)) (Fin.ne_of_val_ne (by change 14 ≠ 12; decide))
              (Fin.ne_of_val_ne (by change 14 ≠ 1; decide)) hShadowShl rI1 hspI1
              (by rw [hrI1Po, hrI1C]; exact hshl_lt)
            rw [hrI1Po, hrI1C] at sShl
            have hpow_eq : 2 ^ (R * s) * 2 ^ R = 2 ^ (R * (s + 1)) := by
              rw [← Nat.pow_add, show R * s + R = R * (s + 1) by ring]
            rw [hpow_eq] at sShl
            let rI2 := updateReg (updateReg rI1 rTmp1 0) rPow (2 ^ (R * (s + 1)))
            have h2R1_lt : 2 ^ (R * (s + 1)) < 2 ^ S' := hS'_2R (s + 1) hs_lt
            have hspI2 : Cfg.InSpace S' (oCheckDone + 16, rI2) :=
              dp_inSpace_update (dp_inSpace_update hspI1 (Nat.two_pow_pos S')) h2R1_lt
            let rI3 := updateReg rI2 rN 0
            have hspI3 : Cfg.InSpace S' (oCheckDone + 17, rI3) := dp_inSpace_update hspI2 (Nat.two_pow_pos S')
            have sI2 : H.RunsTo x S' 1 (oCheckDone + 16, rI2) (oCheckDone + 17, rI3) :=
              DetWordMachine.RunsTo.single hspI2 (by unfold DetWordMachine.step; rw [pC16]; rfl)
            have hrI3N : rI3 rN = 0 := updateReg_same _ _ _
            have hrI3Po : rI3 rPow = 2 ^ (R * (s + 1)) := by
              dsimp [rI3, rI2]; rw [updateReg_ne _ (by simp [rPow, rN]), updateReg_same]
            have hmul_lt : 0 + P * 2 ^ (R * (s + 1)) < 2 ^ S' := by
              rw [Nat.zero_add]; exact Nat.lt_of_le_of_lt hN1_hi hS'_pow
            obtain ⟨uNM, huNM, sNM⟩ := addMultChain_spec (H := H.toShadowATM)
              (Fin.ne_of_val_ne (by simp [rN, rTmp1])) (Fin.ne_of_val_ne (by simp [rN, rPow]))
              (Fin.ne_of_val_ne (by simp [rPow, rTmp1])) P (oCheckDone + 17) x.length S' rI3
              hShadowNMul hspI3 (by rw [hrI3N, hrI3Po]; exact hmul_lt)
            rw [hrI3N, hrI3Po, Nat.zero_add] at sNM
            have hsNM := DetWordMachine.RunsTo.ofShadow sNM
            let rI4 := updateReg (updateReg rI3 rTmp1 uNM) rN (P * 2 ^ (R * (s + 1)))
            have hspI4 : Cfg.InSpace S' (oCheckDone + 17 + 4 * P, rI4) :=
              dp_inSpace_update (dp_inSpace_update hspI3 huNM) (Nat.lt_of_le_of_lt hN1_hi hS'_pow)
            have hspI4' : Cfg.InSpace S' (oStartSpace, rI4) := dp_inSpace_pc hspI4
            have sIGo : H.RunsTo x S' 1 (oCheckDone + 17 + 4 * P, rI4) (oStartSpace, rI4) :=
              DetWordMachine.RunsTo.single hspI4 (by unfold DetWordMachine.step; rw [pCGo])
            have hrI4S : rI4 rS = s + 1 := by
              dsimp [rI4, rI3, rI2, rI1]; rw [updateReg_ne _ (by simp [rS, rN]), updateReg_ne _ (by simp [rS, rTmp1]),
                updateReg_ne _ (by simp [rS, rN]), updateReg_ne _ (by simp [rS, rPow]),
                updateReg_ne _ (by simp [rS, rTmp1]), updateReg_ne _ (by simp [rS, rCnt]), updateReg_same]
            have hrI4Po : rI4 rPow = 2 ^ (R * (s + 1)) := by
              dsimp [rI4]; rw [updateReg_ne _ (by simp [rPow, rN]), updateReg_ne _ (by simp [rPow, rTmp1]), hrI3Po]
            have hrI4N : rI4 rN = P * 2 ^ (R * (s + 1)) := updateReg_same _ _ _
            obtain ⟨tRem, htRem, hhRem, hevRem⟩ := ihRem (s + 1) rI4 (by omega) hrI4S hrI4Po hrI4N hspI4'
            have sFull := ((((sL.trans (sC03.trans sC310)).trans sI01).trans sShl).trans sI2).trans (hsNM.trans sIGo)
            have hLift := sFull.lift (x := x) (t₂ := tRem)
            refine ⟨tL + (3 + 1) + 2 + (3 * R + 2) + 1 + P * (3 * 2 ^ (R * (s + 1)) + 2) + 1 + tRem,
              ?_, hLift.1.mpr hhRem, hLift.2.2.trans hevRem⟩
            · have hmulP : P * (3 * 2 ^ (R * (s + 1)) + 2) = 3 * P * 2 ^ (R * (s + 1)) + 2 * P := by ring
              have hmulK : 1 * (N * N * (120 * R + 60 * P + 240) + 7 * N + 18) ≤
                  (k + 1 + 1) * (N * N * (120 * R + 60 * P + 240) + 7 * N + 18) :=
                Nat.mul_le_mul_right _ (by omega)
              have htL' : tL ≤ N * N * (120 * R + 60 * P + 240) + 7 * N + 10 := htL
              omega
      have hsb0_s : M.SpaceBoundedRun x s 0 (initWordCfg R) := fun _ => Nat.two_pow_pos s
      obtain ⟨tF, htF, hhF, hevF⟩ := hTimeLess t₀ 0 r2 (by omega)
        (hr2_ne rS (by simp [rS, rCnt]) (by simp [rS, rInSp]) (by simp [rS, rEval])
          (by simp [rS, rHalt]) (by simp [rS, rNonZero]) ▸ hrS)
        (hr2_ne rPow (by simp [rPow, rCnt]) (by simp [rPow, rInSp]) (by simp [rPow, rEval])
          (by simp [rPow, rHalt]) (by simp [rPow, rNonZero]) ▸ hrPow)
        (hr2_ne rN (by simp [rN, rCnt]) (by simp [rN, rInSp]) (by simp [rN, rEval])
          (by simp [rN, rHalt]) (by simp [rN, rNonZero]) ▸ hrN)
        (by simpa using hr2NZ) hr2E hr2H hr2I hsp2 hsb0_s (by simp [RuzzoATM.HaltsIn])
      have hLift := hs03.lift (x := x) (t₂ := tF)
      refine ⟨4 + (3 * N + 2) + tF, ?_, hLift.1.mpr hhF, hLift.2.2.trans hevF⟩
      · have hNpos : 1 ≤ N_hi := Nat.mul_pos hP_pos (Nat.two_pow_pos _)
        have hRN : R ≤ R * (N_hi * N_hi) := Nat.le_mul_of_pos_right R (Nat.mul_pos hNpos hNpos)
        have hN_sq : N * N ≤ N_hi * N_hi := Nat.mul_le_mul hN_hi hN_hi
        have hstep1 : (t₀ + 1) * (N * N * (120 * R + 60 * P + 240) + 7 * N + 18) ≤
            (t₀ + 1) * (N_hi * N_hi * (120 * R + 60 * P + 240) + 7 * N_hi + 18) :=
          Nat.mul_le_mul_left _
            (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hN_sq) (Nat.mul_le_mul_left 7 hN_hi))
              (le_refl 18))
        have hP_le : P ≤ N_hi := Nat.le_mul_of_pos_right P (Nat.two_pow_pos _)
        have hstep2 : 4 + (3 * N + 2) + (3 * P * 2 ^ (R * (s + 1)) + 3 * R + 2 * P + 12) ≤
            N_hi * N_hi * (5 * R + 5 * P + 20) + 13 * N_hi + 42 := by
          have h3R : 3 * R ≤ N_hi * N_hi * (3 * R) := Nat.le_mul_of_pos_left (3 * R) (Nat.mul_pos hNpos hNpos)
          have h3N1 : 3 * (P * 2 ^ (R * (s + 1))) ≤ 3 * N_hi := by omega
          have hmul3 : 3 * P * 2 ^ (R * (s + 1)) = 3 * (P * 2 ^ (R * (s + 1))) := by ring
          have hR_le : N_hi * N_hi * (3 * R) ≤ N_hi * N_hi * (5 * R + 5 * P + 20) :=
            Nat.mul_le_mul_left _ (by omega)
          clear * - hN_hi hP_le h3R h3N1 hmul3 hR_le; omega
        have hstep3 : N_hi * N_hi * (5 * R + 5 * P + 20) + 13 * N_hi + 42 ≤
            (t₀ + 1) * (N_hi * N_hi * (5 * R + 5 * P + 20) + 13 * N_hi + 42) :=
          Nat.le_mul_of_pos_left _ (by omega : 0 < t₀ + 1)
        have hmul_rem : (t₀ + 1) * (rem + 1 + 1) * (N_hi * N_hi * (125 * R + 65 * P + 260) + 20 * N_hi + 60) =
            (t₀ + 1) * (N_hi * N_hi * (125 * R + 65 * P + 260) + 20 * N_hi + 60) +
              (t₀ + 1) * (rem + 1) * (N_hi * N_hi * (125 * R + 65 * P + 260) + 20 * N_hi + 60) := by ring
        have hdist : (t₀ + 1) * (N_hi * N_hi * (125 * R + 65 * P + 260) + 20 * N_hi + 60) =
            (t₀ + 1) * (N_hi * N_hi * (120 * R + 60 * P + 240) + 7 * N_hi + 18) +
              (t₀ + 1) * (N_hi * N_hi * (5 * R + 5 * P + 20) + 13 * N_hi + 42) := by ring
        clear * - htF hstep1 hstep2 hstep3 hmul_rem hdist; omega
  have pBoot0 : H.prog[0]? = some (.setConst rS 0 1) := dpDet_get? hbBoot (i := 0) rfl
  have pBoot1 : H.prog[1]? = some (.setConst rPow 1 2) := dpDet_get? hbBoot (i := 1) rfl
  have pBoot2 : H.prog[2]? = some (.setConst rN P 3) := dpDet_get? hbBoot (i := 2) rfl
  have pBoot3 : H.prog[3]? = some (.goto oStartSpace) := dpDet_get? hbBoot (i := 3) rfl
  let r0 : Fin R_H → Nat := fun _ => 0; have hsp0 : Cfg.InSpace S' (0, r0) := fun _ => Nat.two_pow_pos S'
  let rB := updateReg (updateReg (updateReg r0 rS 0) rPow 1) rN P
  have hspB : Cfg.InSpace S' (oStartSpace, rB) :=
    dp_inSpace_update (dp_inSpace_update (dp_inSpace_update hsp0 (Nat.two_pow_pos S')) h1_lt) hS'_P
  have sBoot : H.RunsTo x S' 4 (initWordCfg H.numRegs) (oStartSpace, rB) := by
    have hinit : initWordCfg H.numRegs = (0, r0) := rfl; rw [hinit]
    exact (((DetWordMachine.RunsTo.single hsp0 (by unfold DetWordMachine.step; rw [pBoot0]; rfl)).trans
      (DetWordMachine.RunsTo.single (dp_inSpace_pc (dp_inSpace_update hsp0 (Nat.two_pow_pos S')))
        (by unfold DetWordMachine.step; rw [pBoot1]; rfl))).trans
      (DetWordMachine.RunsTo.single (dp_inSpace_pc (dp_inSpace_update
        (dp_inSpace_update hsp0 (Nat.two_pow_pos S')) h1_lt)) (by unfold DetWordMachine.step; rw [pBoot2]; rfl))).trans
      (DetWordMachine.RunsTo.single (dp_inSpace_pc hspB) (by unfold DetWordMachine.step; rw [pBoot3]))
  rcases hOuter S₀ 0 rB (Nat.zero_add S₀)
      (by dsimp [rB]; rw [updateReg_ne _ (by simp [rS, rN]), updateReg_ne _ (by simp [rS, rPow]), updateReg_same])
      (by dsimp [rB]; rw [updateReg_ne _ (by simp [rPow, rN]), updateReg_same])
      (by dsimp [rB]; rw [updateReg_same]; simp) hspB with ⟨tOut, htOut, hhOut, hevOut⟩
  have hLift := sBoot.lift (x := x) (t₂ := tOut)
  exact ⟨4 + tOut, by dsimp only [N_hi, R, P] at htOut; clear * - htOut; omega,
    hLift.1.mpr hhOut, hLift.2.2.trans hevOut⟩

/-- **Simultaneous Time-Space to Deterministic Time (`ATISP(T, S) ⊆ DetDTIME((T+1) · 2^{O(S)})`):**
any language decided by a `RuzzoATM` in time `T(n)` and space `S(n)` is decided by a deterministic
`DetWordMachine` in time `O((T(n) + 1) · 2^{c · S(n)})`. -/
theorem atisp_subset_detDTIME {T S : Nat → Nat} {L : Word → Bool} (h : InATISP T S L) :
    ∃ c : Nat, InDetDTIME (fun n => (T n + 1) * 2 ^ (c * S n)) L := by
  obtain ⟨M, cT, dT, cS, dS, hdec⟩ := h
  let M' := padPosRegs M
  have hdec' : M'.DecidesIn (fun n => cT * T n + dT) (fun n => cS * S n + dS) L :=
    padPosRegs_decidesIn hdec
  have hR'_pos : 0 < M'.numRegs := padPosRegs_pos M
  by_cases hP' : M'.prog.length = 0
  · refine ⟨1, ⟨1, [.reject]⟩, 1, 2, ?_⟩
    intro x
    obtain ⟨hh_x, _, hev_x⟩ := hdec' x
    dsimp only at hh_x hev_x
    have ht_pos : 0 < cT * T x.length + dT := by
      by_contra h0
      have hze : cT * T x.length + dT = 0 := by omega
      rw [hze] at hh_x; cases hh_x
    have hL_false : L x = false := by
      have hprog0 : M'.prog[(initWordCfg M'.numRegs).1]? = none :=
        List.getElem?_eq_none (by simp [initWordCfg, hP'])
      rw [← hev_x, show cT * T x.length + dT = (cT * T x.length + dT - 1) + 1 by omega]
      simp [RuzzoATM.eval, RuzzoATM.stepNext, hprog0]
    have hstep0 : ({ numRegs := 1, prog := [.reject] } : DetWordMachine).step x (initWordCfg 1) = .rej := by
      simp [DetWordMachine.step, initWordCfg]
    refine ⟨?_, by rw [hL_false]; simp [DetWordMachine.eval, hstep0]⟩
    rw [show 1 * ((T x.length + 1) * 2 ^ (1 * S x.length)) + 2 =
      (1 * ((T x.length + 1) * 2 ^ (1 * S x.length)) + 1) + 1 by omega]
    simp [DetWordMachine.HaltsIn, hstep0]
  · have hP'_pos : 0 < M'.prog.length := Nat.pos_of_ne_zero hP'
    let H := dpDetMachine M' hR'_pos hP'_pos
    let R := M'.numRegs
    let P := M'.prog.length
    let C_in := P * P * 2 ^ (2 * R * dS) * (125 * R + 65 * P + 260) + 20 * P * 2 ^ (R * dS) + 60
    let A := (cT + dT + 1) * 2 ^ (cS + dS) * C_in
    refine ⟨2 * R * cS + cS, H, A, 20, fun x => by
      let n := x.length
      let t₀ := cT * T n + dT
      let S₀ := cS * S n + dS
      let N_hi := P * 2 ^ (R * S₀)
      obtain ⟨hh₀, hsb₀, hev₀⟩ := hdec' x
      obtain ⟨t, ht, hh, hev⟩ := dpDetSim_spec M' hR'_pos hP'_pos x S₀ t₀ hh₀ hsb₀
      have hT_le : t₀ + 1 ≤ (cT + dT + 1) * (T n + 1) := by dsimp [t₀]; nlinarith
      have hS_exp : S₀ + 1 ≤ 2 ^ (cS + dS) * 2 ^ (cS * S n) := by
        rw [← Nat.pow_add]
        exact le_trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := S₀)))
          (Nat.pow_le_pow_right (by omega) (by dsimp [S₀]; omega))
      have h2RS : 2 ^ (R * S₀) = 2 ^ (R * dS) * 2 ^ (R * cS * S n) := by
        rw [show R * S₀ = R * dS + R * cS * S n by dsimp [S₀]; ring, Nat.pow_add]
      have hN_sq : N_hi * N_hi = P * P * 2 ^ (2 * R * dS) * 2 ^ (2 * R * cS * S n) := by
        have hp2 : 2 ^ (R * dS) * 2 ^ (R * dS) = 2 ^ (2 * R * dS) := by rw [← Nat.pow_add]; ring_nf
        have hp3 : 2 ^ (R * cS * S n) * 2 ^ (R * cS * S n) = 2 ^ (2 * R * cS * S n) := by rw [← Nat.pow_add]; ring_nf
        dsimp [N_hi]; rw [h2RS]
        calc (P * (2 ^ (R * dS) * 2 ^ (R * cS * S n))) * (P * (2 ^ (R * dS) * 2 ^ (R * cS * S n)))
            = (P * P) * (2 ^ (R * dS) * 2 ^ (R * dS)) * (2 ^ (R * cS * S n) * 2 ^ (R * cS * S n)) := by ring
          _ = P * P * 2 ^ (2 * R * dS) * 2 ^ (2 * R * cS * S n) := by rw [hp2, hp3]
      have hpos1 : 1 ≤ 2 ^ (2 * R * cS * S n) := Nat.two_pow_pos _
      have h2R_le : 2 ^ (R * cS * S n) ≤ 2 ^ (2 * R * cS * S n) :=
        Nat.pow_le_pow_right (by omega) (by rw [show 2 * R * cS * S n = 2 * (R * cS * S n) by ring]; omega)
      have hN_le : N_hi ≤ P * 2 ^ (R * dS) * 2 ^ (2 * R * cS * S n) := by
        dsimp [N_hi]; rw [h2RS]; have := Nat.mul_le_mul_left P (Nat.mul_le_mul_left (2 ^ (R * dS)) h2R_le); nlinarith
      have hmid : N_hi * N_hi * (125 * R + 65 * P + 260) + 20 * N_hi + 60 ≤ C_in * 2 ^ (2 * R * cS * S n) := by
        rw [hN_sq]; dsimp [C_in]; nlinarith
      have hprod : (t₀ + 1) * (S₀ + 1) * (N_hi * N_hi * (125 * R + 65 * P + 260) + 20 * N_hi + 60) ≤
          A * ((T n + 1) * 2 ^ ((2 * R * cS + cS) * S n)) := by
        calc (t₀ + 1) * (S₀ + 1) * (N_hi * N_hi * (125 * R + 65 * P + 260) + 20 * N_hi + 60)
            ≤ (((cT + dT + 1) * (T n + 1)) * (2 ^ (cS + dS) * 2 ^ (cS * S n))) *
                (C_in * 2 ^ (2 * R * cS * S n)) := Nat.mul_le_mul (Nat.mul_le_mul hT_le hS_exp) hmid
          _ = A * ((T n + 1) * (2 ^ (2 * R * cS * S n) * 2 ^ (cS * S n))) := by dsimp [A]; ring
          _ = A * ((T n + 1) * 2 ^ ((2 * R * cS + cS) * S n)) := by
              rw [← Nat.pow_add, show 2 * R * cS * S n + cS * S n = (2 * R * cS + cS) * S n by ring]
      have ht_bound : t ≤ A * ((T n + 1) * 2 ^ ((2 * R * cS + cS) * S n)) + 20 := by
        change t ≤ (t₀ + 1) * (S₀ + 1) * (N_hi * N_hi * (125 * R + 65 * P + 260) + 20 * N_hi + 60) + 20 at ht
        omega
      exact ⟨DetWordMachine.haltsIn_mono hh ht_bound,
        (DetWordMachine.eval_eq_of_haltsIn hh ht_bound).trans (hev.trans hev₀)⟩⟩

end PNP.Ruzzo81AtlasComplexityHelpersB
