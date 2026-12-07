/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ruzzo81UniformCircuitCore
import PNP.Ruzzo81CircuitATMSimulationCore
import PNP.Ruzzo81UniformNCCharacterizationTheorem
import PNP.Ruzzo81AtlasHelpers

/-!
# Ruzzo (1981) Atlas Helpers: Polylog Subroutines and Equality/Guessing Gadgets

This companion module supplies verified constructive subroutines and alternation gadgets used by
`PNP.UniformCircuitComplexityRuzzo81Atlas`:
1. `polyLogSubroutine`: deterministic `O((bitWidth n)^k)`-time, `O(bitWidth n)`-space subroutines
   computing `c * (bitWidth n)^k + d`.
2. `branchEqBlock`, `guessConstChain`, `guessBitsBlock`: deterministic register-equality branching and
   existential constant/bit-vector guessing blocks.
3. Register-vector copy (`copyRegsChain`) and equality (`eqRegsChain`) gadgets supporting
   Savitch's theorem in `PNP.Ruzzo81AtlasSavitchHelpersB`.
-/

set_option autoImplicit false

namespace PNP.Ruzzo81AtlasSavitchHelpers

open PNP.Ruzzo81UniformCircuitCore
open PNP.Ruzzo81CircuitATMSimulationCore
open PNP.Ruzzo81UniformNCCharacterizationTheorem
open PNP.Ruzzo81AtlasHelpers

/-! ## Section 1: Polynomial-in-Log Subroutines (`polyLogSubroutine`) -/

private theorem sq_le_two_pow_of_four_le {m : Nat} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm4 : m = 3
    · subst hm4; decide
    · have hih := ih (by omega)
      have h2m : 2 * m + 1 ≤ m * m := by nlinarith
      rw [Nat.pow_succ]; nlinarith

private theorem mul_le_two_pow_add_sq (k m : Nat) : k * m ≤ 2 ^ m + k * k + 8 := by
  have h2p : 0 < 2 ^ m := Nat.two_pow_pos m
  by_cases hkm : m ≤ k
  · have : k * m ≤ k * k := Nat.mul_le_mul_left k hkm
    omega
  · by_cases hm4 : 4 ≤ m
    · have h1 : k * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
      have h2 := sq_le_two_pow_of_four_le hm4
      omega
    · have hm3 : m ≤ 3 := by omega
      have hkm3 : k * m ≤ 3 * k := by
        have := Nat.mul_le_mul_left k hm3
        omega
      have hsq : 3 * k ≤ k * k + 8 := by
        rcases le_or_gt k 3 with hk | hk
        · match k with | 0 | 1 | 2 | 3 => simp
        · nlinarith
      omega

private theorem pow_polyLog_lt_two_pow (k c d b : Nat) :
    c * b ^ k + d < 2 ^ (b + k * k + k + bitWidth c + bitWidth d + 10) := by
  have hb_lt : b < 2 ^ bitWidth b := lt_two_pow_bitWidth b
  have hc_lt : c < 2 ^ bitWidth c := lt_two_pow_bitWidth c
  have hd_lt : d < 2 ^ bitWidth d := lt_two_pow_bitWidth d
  have hbw_eq : bitWidth b = Nat.log2 b + 1 := rfl
  have h2log_le_b : 2 ^ Nat.log2 b ≤ b + 1 := by
    by_cases hb0 : b = 0
    · subst hb0; simp
    · exact Nat.le_trans ((Nat.le_log2 hb0).1 (le_refl _)) (Nat.le_succ b)
  have hk_bw : k * bitWidth b ≤ b + k * k + k + 9 := by
    have h1 := mul_le_two_pow_add_sq k (Nat.log2 b)
    rw [hbw_eq, Nat.mul_add, Nat.mul_one]
    omega
  have hcbk : c * b ^ k < 2 ^ (bitWidth c + (b + k * k + k + 9)) := by
    cases k with
    | zero =>
      simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
      exact Nat.lt_of_lt_of_le hc_lt (Nat.pow_le_pow_right (by omega) (by omega))
    | succ k' =>
      have hbk_lt : b ^ (k' + 1) < 2 ^ ((k' + 1) * bitWidth b) := by
        have hpow := Nat.pow_lt_pow_left hb_lt (Nat.succ_ne_zero k')
        rw [← Nat.pow_mul, Nat.mul_comm (bitWidth b)] at hpow
        exact hpow
      have h2 : c * b ^ (k' + 1) < 2 ^ bitWidth c * 2 ^ ((k' + 1) * bitWidth b) :=
        Nat.mul_lt_mul_of_lt_of_lt hc_lt hbk_lt
      have h3 : 2 ^ ((k' + 1) * bitWidth b) ≤ 2 ^ (b + (k' + 1) * (k' + 1) + (k' + 1) + 9) :=
        Nat.pow_le_pow_right (by omega) hk_bw
      have h4 := Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left (2 ^ bitWidth c) h3)
      rwa [← Nat.pow_add] at h4
  have he1 : bitWidth c + (b + k * k + k + 9) ≤ b + k * k + k + bitWidth c + bitWidth d + 9 := by omega
  have he2 : bitWidth d ≤ b + k * k + k + bitWidth c + bitWidth d + 9 := by omega
  have hS_add : (b + k * k + k + bitWidth c + bitWidth d + 9) + 1 =
      b + k * k + k + bitWidth c + bitWidth d + 10 := by omega
  rw [← hS_add, Nat.pow_succ, Nat.mul_two]
  have hcbk' : c * b ^ k < 2 ^ (b + k * k + k + bitWidth c + bitWidth d + 9) :=
    Nat.lt_of_lt_of_le hcbk (Nat.pow_le_pow_right (by omega) he1)
  have hd' : d < 2 ^ (b + k * k + k + bitWidth c + bitWidth d + 9) :=
    Nat.lt_of_lt_of_le hd_lt (Nat.pow_le_pow_right (by omega) he2)
  omega

/-- Deterministic 9-instruction variable multiplication block (`dst := dst * factor`, preserving
`factor`, zeroing `acc` and `cnt`). -/
def mulVarBlock {R : Nat} (acc fact dst cnt tmp : Fin R) (off qDone : Nat) : List (Instr R) :=
  [.setConst acc 0 (off + 1),
   .copy cnt fact (off + 2),
   .branchZero cnt (off + 8) (off + 3),
   .dec cnt (off + 4)] ++
  addLoopBlock acc dst tmp (off + 4) (off + 2) ++
  [.copy dst acc qDone]

private theorem addLoopBlock_det_noInput {R : Nat} (dst src tmp : Fin R) (off qDone : Nat) :
    ∀ ins ∈ addLoopBlock dst src tmp off qDone,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ idx exp oob, ins ≠ .checkInputBit idx exp oob) := by
  intro ins h
  simp only [addLoopBlock, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨⟨fun _ _ => by simp, fun _ _ => by simp⟩, fun _ _ _ => by simp⟩

/-- `mulVarBlock` contains only deterministic, input-independent instructions. -/
theorem mulVarBlock_det_noInput {R : Nat} (acc fact dst cnt tmp : Fin R) (off qDone : Nat) :
    ∀ ins ∈ mulVarBlock acc fact dst cnt tmp off qDone,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ idx exp oob, ins ≠ .checkInputBit idx exp oob) := by
  intro ins h
  unfold mulVarBlock at h
  rcases List.mem_append.mp h with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1a
      rcases h1a with rfl | rfl | rfl | rfl <;> exact ⟨⟨fun _ _ => by simp, fun _ _ => by simp⟩, fun _ _ _ => by simp⟩
    · exact addLoopBlock_det_noInput acc dst tmp (off + 4) (off + 2) ins h1b
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    subst h2; exact ⟨⟨fun _ _ => by simp, fun _ _ => by simp⟩, fun _ _ _ => by simp⟩

/-- Length of `mulVarBlock` is `9`. -/
@[simp] theorem mulVarBlock_length {R : Nat} (acc fact dst cnt tmp : Fin R) (off qDone : Nat) :
    (mulVarBlock acc fact dst cnt tmp off qDone).length = 9 := rfl

/-- Exact specification of `mulVarBlock`: sets `dst := regs dst * regs fact` in
`3 * regs dst * regs fact + 4 * regs fact + 4` steps while preserving `fact` and registers other
than `{acc, dst, cnt, tmp}`. -/
theorem mulVarBlock_spec {H : RuzzoATM} {off qDone n S : Nat}
    {acc fact dst cnt tmp : Fin H.numRegs}
    (haf : acc ≠ fact) (had : acc ≠ dst) (hac : acc ≠ cnt) (hat : acc ≠ tmp)
    (hfd : fact ≠ dst) (hfc : fact ≠ cnt) (hft : fact ≠ tmp)
    (hdc : dst ≠ cnt) (hdt : dst ≠ tmp) (hct : cnt ≠ tmp)
    (hb : HasBlock H off (mulVarBlock acc fact dst cnt tmp off qDone))
    (regs : Fin H.numRegs → Nat) (hsp : Cfg.InSpace S (off, regs))
    (hfit : regs dst * regs fact < 2 ^ S) :
    ∃ t ≤ 3 * regs dst * regs fact + 4 * regs fact + 4, ∃ regs' : Fin H.numRegs → Nat,
      regs' dst = regs dst * regs fact ∧
      regs' fact = regs fact ∧
      (∀ r, r ≠ acc → r ≠ dst → r ≠ cnt → r ≠ tmp → regs' r = regs r) ∧
      Cfg.InSpace S (qDone, regs') ∧
      H.DetRunsTo n S t (off, regs) (qDone, regs') := by
  have hbl := hb.append_left
  have p0 : H.prog[off + 0]? = some (.setConst acc 0 (off + 1)) := hbl.append_left 0 (by simp)
  have p1 : H.prog[off + 1]? = some (.copy cnt fact (off + 2)) := hbl.append_left 1 (by simp)
  have p2 : H.prog[off + 2]? = some (.branchZero cnt (off + 8) (off + 3)) := hbl.append_left 2 (by simp)
  have p3 : H.prog[off + 3]? = some (.dec cnt (off + 4)) := hbl.append_left 3 (by simp)
  have hbAdd : HasBlock H (off + 4) (addLoopBlock acc dst tmp (off + 4) (off + 2)) := by
    simpa using hbl.append_right
  have p8 : H.prog[off + 8]? = some (.copy dst acc qDone) := by
    simpa [mulVarBlock] using hb.append_right 0 (by simp)
  let r1 := updateReg regs acc 0
  let r2 := updateReg r1 cnt (regs fact)
  have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, r1) :=
    RuzzoATM.DetRunsTo.single hsp (by simpa [Nat.add_zero] using H.stepNext_setConst (n := n) (regs := regs) p0)
  have hsp1 : Cfg.InSpace S (off + 1, r1) := inSpace_update hsp (Nat.two_pow_pos S)
  have s1 : H.DetRunsTo n S 1 (off + 1, r1) (off + 2, r2) :=
    RuzzoATM.DetRunsTo.single hsp1 (by rw [H.stepNext_copy p1]; simp only [r1, updateReg_ne _ haf.symm]; rfl)
  have hsp2 : Cfg.InSpace S (off + 2, r2) := inSpace_update hsp1 (hsp fact)
  have hloop : ∀ (rem : Nat) (r : Fin H.numRegs → Nat),
      r cnt = rem → r dst = regs dst → r fact = regs fact →
      r acc + rem * regs dst ≤ regs dst * regs fact →
      Cfg.InSpace S (off + 2, r) →
      ∃ tL ≤ rem * (3 * regs dst + 4) + 1, ∃ rOut : Fin H.numRegs → Nat,
        rOut acc = r acc + rem * regs dst ∧
        rOut dst = regs dst ∧ rOut fact = regs fact ∧
        (∀ x, x ≠ acc → x ≠ dst → x ≠ cnt → x ≠ tmp → rOut x = r x) ∧
        Cfg.InSpace S (off + 8, rOut) ∧
        H.DetRunsTo n S tL (off + 2, r) (off + 8, rOut) := by
    intro rem
    induction rem with
    | zero =>
      intro r hcnt hdst hfact _ hrsp
      refine ⟨1, by omega, r, by rw [Nat.zero_mul, Nat.add_zero], hdst, hfact, fun _ _ _ _ _ => rfl,
        inSpace_pc hrsp, RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p2, hcnt]; rfl)⟩
    | succ rem ih =>
      intro r hcnt hdst hfact hbound hrsp
      have s2 : H.DetRunsTo n S 1 (off + 2, r) (off + 3, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p2, hcnt]; rfl)
      let r3 := updateReg r cnt rem
      have s3 : H.DetRunsTo n S 1 (off + 3, r) (off + 4, r3) :=
        RuzzoATM.DetRunsTo.single (inSpace_pc hrsp) (by rw [H.stepNext_dec p3, hcnt, Nat.add_sub_cancel])
      have hsp3 : Cfg.InSpace S (off + 4, r3) :=
        inSpace_update hrsp (by have := hrsp cnt; dsimp only at this; rw [hcnt] at this; omega)
      have hr3d : r3 dst = regs dst := by dsimp [r3]; rw [updateReg_ne _ hdc, hdst]
      have hr3a : r3 acc = r acc := by dsimp [r3]; rw [updateReg_ne _ hac]
      have hr3c : r3 cnt = rem := updateReg_same _ _ _
      have hr3f : r3 fact = regs fact := by dsimp [r3]; rw [updateReg_ne _ hfc, hfact]
      have hsum_fit : r3 acc + r3 dst < 2 ^ S := by
        rw [hr3a, hr3d]
        have hmul_le : regs dst ≤ (rem + 1) * regs dst := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have sAdd := addLoopBlock_spec (n := n) hat hbAdd r3 hsp3 hsum_fit
      rw [hr3d, hr3a] at sAdd
      let r4 := updateReg (updateReg r3 tmp 0) acc (r acc + regs dst)
      have hsp4 : Cfg.InSpace S (off + 2, r4) :=
        inSpace_update (inSpace_update hsp3 (Nat.two_pow_pos S)) (by omega)
      have hr4c : r4 cnt = rem := by
        dsimp [r4]; rw [updateReg_ne _ hac.symm, updateReg_ne _ hct, hr3c]
      have hr4d : r4 dst = regs dst := by
        dsimp [r4]; rw [updateReg_ne _ had.symm, updateReg_ne _ hdt, hr3d]
      have hr4f : r4 fact = regs fact := by
        dsimp [r4]; rw [updateReg_ne _ haf.symm, updateReg_ne _ hft, hr3f]
      have hr4a : r4 acc = r acc + regs dst := updateReg_same _ _ _
      have hbound4 : r4 acc + rem * regs dst ≤ regs dst * regs fact := by
        rw [hr4a]; have : (rem + 1) * regs dst = regs dst + rem * regs dst := by ring
        omega
      obtain ⟨tL, htL, rOut, hOa, hOd, hOf, hOo, hspO, sL⟩ := ih r4 hr4c hr4d hr4f hbound4 hsp4
      refine ⟨1 + 1 + (3 * regs dst + 2) + tL, by
          have : (rem + 1) * (3 * regs dst + 4) = rem * (3 * regs dst + 4) + 3 * regs dst + 4 := by ring
          omega, rOut, ?_, hOd, hOf, fun x hx1 hx2 hx3 hx4 => ?_,
        hspO, ((s2.trans s3).trans sAdd).trans sL⟩
      · rw [hOa, hr4a]; have : (rem + 1) * regs dst = regs dst + rem * regs dst := by ring
        omega
      · rw [hOo x hx1 hx2 hx3 hx4]
        dsimp [r4, r3]
        rw [updateReg_ne _ hx1, updateReg_ne _ hx4, updateReg_ne _ hx3]
  have hr2c : r2 cnt = regs fact := updateReg_same _ _ _
  have hr2d : r2 dst = regs dst := by dsimp [r2, r1]; rw [updateReg_ne _ hdc, updateReg_ne _ had.symm]
  have hr2f : r2 fact = regs fact := by dsimp [r2, r1]; rw [updateReg_ne _ hfc, updateReg_ne _ haf.symm]
  have hr2a : r2 acc = 0 := by dsimp [r2, r1]; rw [updateReg_ne _ hac, updateReg_same]
  obtain ⟨tL, htL, rOut, hOa, hOd, hOf, hOo, hspO, sL⟩ :=
    hloop (regs fact) r2 hr2c hr2d hr2f (by rw [hr2a, Nat.zero_add, Nat.mul_comm]) hsp2
  let rEnd := updateReg rOut dst (rOut acc)
  have s8 : H.DetRunsTo n S 1 (off + 8, rOut) (qDone, rEnd) :=
    RuzzoATM.DetRunsTo.single hspO (H.stepNext_copy (n := n) (regs := rOut) p8)
  have hacc_eq : rOut acc = regs dst * regs fact := by rw [hOa, hr2a, Nat.zero_add, Nat.mul_comm]
  have hspEnd : Cfg.InSpace S (qDone, rEnd) := inSpace_update hspO (by rw [hacc_eq]; exact hfit)
  refine ⟨1 + 1 + tL + 1, ?_, rEnd, ?_, ?_, fun x hx1 hx2 hx3 hx4 => ?_, hspEnd,
    ((s0.trans s1).trans sL).trans s8⟩
  · have hmul : regs fact * (3 * regs dst + 4) = 3 * regs dst * regs fact + 4 * regs fact := by ring
    omega
  · dsimp [rEnd]; rw [updateReg_same, hacc_eq]
  · dsimp [rEnd]; rw [updateReg_ne _ hfd, hOf]
  · dsimp [rEnd]; rw [updateReg_ne _ hx2, hOo x hx1 hx2 hx3 hx4]
    dsimp [r2, r1]; rw [updateReg_ne _ hx3, updateReg_ne _ hx1]

private theorem addMultChain_det_noInput {R : Nat} (dst src tmp : Fin R) (c off : Nat) :
    ∀ ins ∈ addMultChain dst src tmp c off,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ idx exp oob, ins ≠ .checkInputBit idx exp oob) := by
  induction c generalizing off with
  | zero => intro _ h; cases h
  | succ c ih =>
    intro ins h; rcases List.mem_append.mp h with ha | hb
    · exact addLoopBlock_det_noInput dst src tmp off (off + 4) ins ha
    · exact ih (off + 4) ins hb

private def powMulChain {R : Nat} (acc fact dst cnt tmp : Fin R) : Nat → Nat → List (Instr R)
  | 0, _ => []
  | k + 1, off => mulVarBlock acc fact dst cnt tmp off (off + 9) ++ powMulChain acc fact dst cnt tmp k (off + 9)

@[simp] private theorem powMulChain_length {R : Nat} (acc fact dst cnt tmp : Fin R) (k off : Nat) :
    (powMulChain acc fact dst cnt tmp k off).length = 9 * k := by
  induction k generalizing off with
  | zero => simp [powMulChain]
  | succ k ih => simp [powMulChain, ih]; omega

private theorem powMulChain_det_noInput {R : Nat} (acc fact dst cnt tmp : Fin R) (k off : Nat) :
    ∀ ins ∈ powMulChain acc fact dst cnt tmp k off,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ idx exp oob, ins ≠ .checkInputBit idx exp oob) := by
  induction k generalizing off with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro ins h
    rcases List.mem_append.mp h with ha | hb
    · exact mulVarBlock_det_noInput acc fact dst cnt tmp off (off + 9) ins ha
    · exact ih (off + 9) ins hb

private def polyLogProg (k c d : Nat) : List (Instr 7) :=
  let rRes : Fin 7 := ⟨0, by omega⟩
  let rB : Fin 7 := ⟨1, by omega⟩
  let rPow : Fin 7 := ⟨2, by omega⟩
  let rAcc : Fin 7 := ⟨3, by omega⟩
  let rCnt : Fin 7 := ⟨4, by omega⟩
  let rTmp : Fin 7 := ⟨5, by omega⟩
  let rLen : Fin 7 := ⟨6, by omega⟩
  [.loadLen rLen 1] ++
  bitWidthBlock rLen rB rTmp 1 6 ++
  [.setConst rPow 1 7] ++
  powMulChain rAcc rB rPow rCnt rTmp k 7 ++
  [.setConst rRes d (7 + 9 * k + 1)] ++
  addMultChain rRes rPow rTmp c (7 + 9 * k + 1)

/-- Deterministic `O((bitWidth n)^(k+1))`-time, `O(bitWidth n)`-space subroutine computing
`c * (bitWidth n)^(k+1) + d`. -/
def polyLogSuccSubroutine (k c d : Nat) :
    BoundSubroutine (fun n => (bitWidth n) ^ (k + 1)) bitWidth (fun n => c * (bitWidth n) ^ (k + 1) + d) where
  numRegs := 7
  numRegs_pos := by omega
  prog := polyLogProg (k + 1) c d
  prog_pos := by simp [polyLogProg, bitWidthBlock]
  isDet := fun ins h => by
    unfold polyLogProg at h
    rcases List.mem_append.mp h with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · rcases List.mem_append.mp h1a with h1a1 | h1a2
        · rcases List.mem_append.mp h1a1 with h1a1a | h1a1b
          · rcases List.mem_append.mp h1a1a with h0 | hbw
            · simp at h0; subst h0; exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩
            · simp only [bitWidthBlock, List.mem_cons, List.not_mem_nil, or_false] at hbw
              rcases hbw with rfl | rfl | rfl | rfl | rfl <;> exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩
          · simp at h1a1b; subst h1a1b; exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩
        · exact (powMulChain_det_noInput _ _ _ _ _ (k + 1) 7 ins h1a2).1
      · simp at h1b; subst h1b; exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩
    · exact (addMultChain_det_noInput _ _ _ c (7 + 9 * (k + 1) + 1) ins h2).1
  noInputReads := fun ins h => by
    unfold polyLogProg at h
    rcases List.mem_append.mp h with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · rcases List.mem_append.mp h1a with h1a1 | h1a2
        · rcases List.mem_append.mp h1a1 with h1a1a | h1a1b
          · rcases List.mem_append.mp h1a1a with h0 | hbw
            · simp at h0; subst h0; simp
            · simp only [bitWidthBlock, List.mem_cons, List.not_mem_nil, or_false] at hbw
              rcases hbw with rfl | rfl | rfl | rfl | rfl <;> simp
          · simp at h1a1b; subst h1a1b; simp
        · exact (powMulChain_det_noInput _ _ _ _ _ (k + 1) 7 ins h1a2).2
      · simp at h1b; subst h1b; simp
    · exact (addMultChain_det_noInput _ _ _ c (7 + 9 * (k + 1) + 1) ins h2).2
  cT := 3 * (k + 1) + 4 * (k + 1) + 3 * c + 12
  dT := 4 * (k + 1) + 2 * c + 10
  cS := 1
  dS := (k + 1) * (k + 1) + (k + 1) + bitWidth c + bitWidth d + 10
  runs := fun n S' regs hS hsp => by
    let H : RuzzoATM := ⟨7, polyLogProg (k + 1) c d⟩
    let rRes : Fin 7 := ⟨0, by omega⟩; let rB : Fin 7 := ⟨1, by omega⟩
    let rPow : Fin 7 := ⟨2, by omega⟩; let rAcc : Fin 7 := ⟨3, by omega⟩
    let rCnt : Fin 7 := ⟨4, by omega⟩; let rTmp : Fin 7 := ⟨5, by omega⟩
    let rLen : Fin 7 := ⟨6, by omega⟩
    have hS'_pos : 1 ≤ S' := by omega
    have hS_b : bitWidth n ≤ S' := by omega
    have hn_lt : n < 2 ^ S' := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n) (Nat.pow_le_pow_right (by omega) hS_b)
    have hbw_lt : bitWidth n < 2 ^ S' :=
      Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) hS_b)
    have hS' : bitWidth n + (k + 1) * (k + 1) + (k + 1) + bitWidth c + bitWidth d + 10 ≤ S' := by omega
    have hpow_fit : ∀ i ≤ k + 1, (bitWidth n) ^ i < 2 ^ S' := fun i hi => by
      have hle : (bitWidth n) ^ i ≤ (bitWidth n) ^ (k + 1) := Nat.pow_le_pow_right (bitWidth_pos n) hi
      have h1 : 1 * (bitWidth n) ^ (k + 1) + 0 <
          2 ^ (bitWidth n + (k + 1) * (k + 1) + (k + 1) + bitWidth 1 + bitWidth 0 + 10) :=
        pow_polyLog_lt_two_pow (k + 1) 1 0 (bitWidth n)
      have hbc := bitWidth_pos c; have hbd := bitWidth_pos d
      have h1' : bitWidth 1 = 1 := rfl; have h0' : bitWidth 0 = 1 := rfl
      have h3 : bitWidth n + (k + 1) * (k + 1) + (k + 1) + bitWidth 1 + bitWidth 0 + 10 ≤ S' := by omega
      have hlt := Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h3)
      exact Nat.lt_of_le_of_lt hle (by omega)
    have hres_fit : c * (bitWidth n) ^ (k + 1) + d < 2 ^ S' :=
      Nat.lt_of_lt_of_le (pow_polyLog_lt_two_pow (k + 1) c d (bitWidth n)) (Nat.pow_le_pow_right (by omega) hS')
    have hd_lt : d < 2 ^ S' := by omega
    have hlen : (polyLogProg (k + 1) c d).length = 7 + 9 * (k + 1) + 1 + 4 * c := by
      simp [polyLogProg, bitWidthBlock]; omega
    have hbAll : HasBlock H 0 (polyLogProg (k + 1) c d) := hasBlock_self H
    have hbPre5 := hbAll.append_left
    have hbMC : HasBlock H (7 + 9 * (k + 1) + 1) (addMultChain rRes rPow rTmp c (7 + 9 * (k + 1) + 1)) := by
      have hr := hbAll.append_right
      dsimp only [polyLogProg, bitWidthBlock] at hr
      simp only [List.length_append, List.length_cons, List.length_nil] at hr
      simpa [rRes, rPow, rTmp, show 1 + 5 + 1 + 9 * (k + 1) + 1 = 7 + 9 * (k + 1) + 1 by omega] using hr
    have p7k : H.prog[7 + 9 * (k + 1)]? = some (.setConst rRes d (7 + 9 * (k + 1) + 1)) := by
      have hr := hbPre5.append_right
      have hlen4 : ([Instr.loadLen rLen 1] ++ bitWidthBlock rLen rB rTmp 1 6 ++ [Instr.setConst rPow 1 7] ++
          powMulChain rAcc rB rPow rCnt rTmp (k + 1) 7).length = 7 + 9 * (k + 1) := by
        simp [bitWidthBlock]; omega
      rw [hlen4] at hr; simpa [rRes] using hr 0 (by simp)
    have hbPre4 := hbPre5.append_left
    have hbPow : HasBlock H 7 (powMulChain rAcc rB rPow rCnt rTmp (k + 1) 7) := by
      have hr := hbPre4.append_right
      have hlen3 : ([Instr.loadLen rLen 1] ++ bitWidthBlock rLen rB rTmp 1 6 ++
          [Instr.setConst rPow 1 7]).length = 7 := by simp [bitWidthBlock]
      rw [hlen3] at hr; exact hr
    have hbPre3 := hbPre4.append_left
    have p6 : H.prog[6]? = some (.setConst rPow 1 7) := by
      have hr := hbPre3.append_right
      have hlen2 : ([Instr.loadLen rLen 1] ++ bitWidthBlock rLen rB rTmp 1 6).length = 6 := by simp [bitWidthBlock]
      rw [hlen2] at hr; exact hr 0 (by simp)
    have hbPre2 := hbPre3.append_left
    have hbBW : HasBlock H 1 (bitWidthBlock rLen rB rTmp 1 6) := by
      simpa [rLen, rB, rTmp] using hbPre2.append_right
    have p0 : H.prog[0]? = some (.loadLen rLen 1) := hbPre2.append_left 0 (by simp)
    let reg1 := updateReg regs rLen n
    have s0 : H.DetRunsTo n S' 1 (0, regs) (1, reg1) := RuzzoATM.DetRunsTo.single hsp (H.stepNext_loadLen p0)
    have hsp1 : Cfg.InSpace S' (1, reg1) := inSpace_update hsp hn_lt
    obtain ⟨tBW, htBW, sBW⟩ := bitWidthBlock_spec (H := H) (n := n) (S := S')
      (Fin.ne_of_val_ne (by simp [rB, rTmp])) (Fin.ne_of_val_ne (by simp [rLen, rTmp]))
      (Fin.ne_of_val_ne (by simp [rLen, rB])) hbBW reg1 hsp1
      (by dsimp [reg1]; rw [updateReg_same]; exact hbw_lt)
    rw [show reg1 rLen = n by dsimp [reg1]; rw [updateReg_same]] at htBW sBW
    let reg6 := updateReg (updateReg reg1 rTmp 0) rB (bitWidth n)
    have hsp6 : Cfg.InSpace S' (6, reg6) := inSpace_update (inSpace_update hsp1 (Nat.two_pow_pos S')) hbw_lt
    let reg7 := updateReg reg6 rPow 1
    have s6 : H.DetRunsTo n S' 1 (6, reg6) (7, reg7) := RuzzoATM.DetRunsTo.single hsp6 (H.stepNext_setConst p6)
    have hsp7 : Cfg.InSpace S' (7, reg7) := inSpace_update hsp6 (hpow_fit 0 (Nat.zero_le _))
    have hpow_chain : ∀ (i cur off : Nat) (rIn : Fin 7 → Nat),
        cur + i ≤ k + 1 →
        HasBlock H off (powMulChain rAcc rB rPow rCnt rTmp i off) →
        rIn rPow = (bitWidth n) ^ cur → rIn rB = bitWidth n →
        Cfg.InSpace S' (off, rIn) →
        ∃ tP ≤ i * (3 * (bitWidth n) ^ (k + 1) + 4 * bitWidth n + 4), ∃ rOut : Fin 7 → Nat,
          rOut rPow = (bitWidth n) ^ (cur + i) ∧ rOut rB = bitWidth n ∧
          Cfg.InSpace S' (off + 9 * i, rOut) ∧
          H.DetRunsTo n S' tP (off, rIn) (off + 9 * i, rOut) := by
      intro i
      induction i with
      | zero =>
        intro cur off rIn _ _ hPo hBi hrsp
        exact ⟨0, by omega, rIn, by simp [hPo], hBi, hrsp, RuzzoATM.DetRunsTo.refl _⟩
      | succ i ih =>
        intro cur off rIn hle hbc hPo hBi hrsp
        have hbM := hbc.append_left
        have hbRest : HasBlock H (off + 9) (powMulChain rAcc rB rPow rCnt rTmp i (off + 9)) := by
          simpa using hbc.append_right
        have hfitM : rIn rPow * rIn rB < 2 ^ S' := by
          rw [hPo, hBi, ← Nat.pow_succ]; exact hpow_fit (cur + 1) (by omega)
        obtain ⟨tM, htM, rMid, hMp, hMb, _, hspM, sM⟩ := mulVarBlock_spec
          (Fin.ne_of_val_ne (by simp [rAcc, rB])) (Fin.ne_of_val_ne (by simp [rAcc, rPow]))
          (Fin.ne_of_val_ne (by simp [rAcc, rCnt])) (Fin.ne_of_val_ne (by simp [rAcc, rTmp]))
          (Fin.ne_of_val_ne (by simp [rB, rPow])) (Fin.ne_of_val_ne (by simp [rB, rCnt]))
          (Fin.ne_of_val_ne (by simp [rB, rTmp])) (Fin.ne_of_val_ne (by simp [rPow, rCnt]))
          (Fin.ne_of_val_ne (by simp [rPow, rTmp])) (Fin.ne_of_val_ne (by simp [rCnt, rTmp]))
          hbM rIn hrsp hfitM
        rw [hPo, hBi] at hMp htM; rw [hBi] at hMb
        rw [Nat.mul_assoc 3] at htM; rw [← Nat.pow_succ, Nat.succ_eq_add_one] at hMp htM
        obtain ⟨tR, htR, rOut, hOp, hOb, hspO, sR⟩ :=
          ih (cur + 1) (off + 9) rMid (by omega) hbRest hMp hMb hspM
        have h3_le : 3 * (bitWidth n) ^ (cur + 1) ≤ 3 * (bitWidth n) ^ (k + 1) :=
          Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (bitWidth_pos n) (by omega))
        have heq_off : off + 9 + 9 * i = off + 9 * (i + 1) := by omega
        rw [heq_off] at hspO sR
        refine ⟨tM + tR, ?_, rOut, ?_, hOb, hspO, sM.trans sR⟩
        · have : (i + 1) * (3 * (bitWidth n) ^ (k + 1) + 4 * bitWidth n + 4) =
              i * (3 * (bitWidth n) ^ (k + 1) + 4 * bitWidth n + 4) +
                (3 * (bitWidth n) ^ (k + 1) + 4 * bitWidth n + 4) := by ring
          omega
        · rw [hOp, show cur + 1 + i = cur + (i + 1) by omega]
    have hr7_p : reg7 rPow = (bitWidth n) ^ 0 := by dsimp [reg7]; rw [updateReg_same]
    have hr7_b : reg7 rB = bitWidth n := by
      dsimp [reg7, reg6]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by simp [rB, rPow])), updateReg_same]
    obtain ⟨tP, htP, regP, hPp, hPb, hspP, sP⟩ :=
      hpow_chain (k + 1) 0 7 reg7 (by omega) hbPow hr7_p hr7_b hsp7
    rw [Nat.zero_add] at hPp
    let regR := updateReg regP rRes d
    have s7k : H.DetRunsTo n S' 1 (7 + 9 * (k + 1), regP) (7 + 9 * (k + 1) + 1, regR) :=
      RuzzoATM.DetRunsTo.single hspP (H.stepNext_setConst p7k)
    have hspR : Cfg.InSpace S' (7 + 9 * (k + 1) + 1, regR) := inSpace_update hspP hd_lt
    have hrRr : regR rRes = d := updateReg_same _ _ _
    have hrRp : regR rPow = (bitWidth n) ^ (k + 1) := by
      dsimp [regR]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by simp [rPow, rRes])), hPp]
    obtain ⟨u, hu, sMC⟩ := addMultChain_spec (H := H)
      (Fin.ne_of_val_ne (by simp [rRes, rTmp])) (Fin.ne_of_val_ne (by simp [rRes, rPow]))
      (Fin.ne_of_val_ne (by simp [rPow, rTmp])) c (7 + 9 * (k + 1) + 1) n S' regR hbMC hspR
      (by rw [hrRr, hrRp]; omega)
    rw [hrRr, hrRp] at sMC
    let regEnd := updateReg (updateReg regR rTmp u) rRes (d + c * (bitWidth n) ^ (k + 1))
    have hspEnd : Cfg.InSpace S' ((polyLogProg (k + 1) c d).length, regEnd) := by
      rw [hlen]
      exact inSpace_update (inSpace_update hspR hu) (by omega)
    refine ⟨1 + tBW + 1 + tP + 1 + c * (3 * (bitWidth n) ^ (k + 1) + 2), regEnd, ?_, ?_, hspEnd, ?_⟩
    · have hbk : bitWidth n ≤ (bitWidth n) ^ (k + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero k) (bitWidth n)
      have hP1 : (k + 1) * (3 * (bitWidth n) ^ (k + 1) + 4 * bitWidth n + 4) =
          3 * (k + 1) * (bitWidth n) ^ (k + 1) + 4 * (k + 1) * bitWidth n + 4 * (k + 1) := by ring
      have hM1 : c * (3 * (bitWidth n) ^ (k + 1) + 2) = 3 * c * (bitWidth n) ^ (k + 1) + 2 * c := by ring
      have hk_bw_pow : 4 * (k + 1) * bitWidth n ≤ 4 * (k + 1) * (bitWidth n) ^ (k + 1) :=
        Nat.mul_le_mul_left (4 * (k + 1)) hbk
      have hbw_pow : 4 * bitWidth n ≤ 4 * (bitWidth n) ^ (k + 1) := Nat.mul_le_mul_left 4 hbk
      have ht_sum : (3 * (k + 1) + 4 * (k + 1) + 3 * c + 12) * (bitWidth n) ^ (k + 1) =
          3 * (k + 1) * (bitWidth n) ^ (k + 1) + 4 * (k + 1) * (bitWidth n) ^ (k + 1) +
            3 * c * (bitWidth n) ^ (k + 1) + 12 * (bitWidth n) ^ (k + 1) := by ring
      have hpos_pk : 1 ≤ (bitWidth n) ^ (k + 1) := Nat.one_le_pow (k + 1) _ (bitWidth_pos n)
      omega
    · change regEnd rRes = c * (bitWidth n) ^ (k + 1) + d; dsimp [regEnd]; rw [updateReg_same]; omega
    · rw [hlen]
      exact (((((s0.trans sBW).trans s6).trans sP).trans s7k).trans sMC)

private def polyLogSubZero (c d : Nat) :
    BoundSubroutine (fun n => (bitWidth n) ^ 0) bitWidth (fun n => c * (bitWidth n) ^ 0 + d) :=
  let sub0 := BoundSubroutine.monoBounds (T₂ := fun n => (bitWidth n) ^ 0) (S₂ := bitWidth)
    (aT := 0) (bT := 1) (aS := 0) (bS := 1) (constSubroutine (c + d)) (fun _ => by simp) (fun _ => by simp)
  { numRegs := sub0.numRegs, numRegs_pos := sub0.numRegs_pos, prog := sub0.prog, prog_pos := sub0.prog_pos,
    isDet := sub0.isDet, noInputReads := sub0.noInputReads,
    cT := sub0.cT, dT := sub0.dT, cS := sub0.cS, dS := sub0.dS,
    runs := fun n S' regs hS hsp => by
      obtain ⟨t, r', ht, hr, hsp', hd⟩ := sub0.runs n S' regs hS hsp
      exact ⟨t, r', ht, by simpa using hr, hsp', hd⟩ }

/-- Deterministic `O((bitWidth n)^k)`-time, `O(bitWidth n)`-space subroutine computing
`c * (bitWidth n)^k + d` for every `k : Nat`. -/
def polyLogSubroutine (k c d : Nat) :
    BoundSubroutine (fun n => (bitWidth n) ^ k) bitWidth (fun n => c * (bitWidth n) ^ k + d) :=
  match k with
  | 0 => polyLogSubZero c d
  | k + 1 => polyLogSuccSubroutine k c d

/-! ## Section 2: Register Copy, Vector Guessing, and Vector Equality Chains -/

/-- Chain of `copy` instructions copying `srcAt (idx + j)` to `dstAt (idx + j)` for `j < k`. -/
def copyChain {R : Nat} (srcAt dstAt : Nat → Fin R) : Nat → Nat → Nat → List (Instr R)
  | _, 0, _ => []
  | idx, k + 1, off => [.copy (dstAt idx) (srcAt idx) (off + 1)] ++ copyChain srcAt dstAt (idx + 1) k (off + 1)

/-- Instruction count of `copyChain` is `k`. -/
@[simp] theorem copyChain_length {R : Nat} (srcAt dstAt : Nat → Fin R) (idx k off : Nat) :
    (copyChain srcAt dstAt idx k off).length = k := by
  induction k generalizing idx off with
  | zero => simp [copyChain]
  | succ k ih => simp [copyChain, ih]

/-- All instructions in `copyChain` are deterministic and perform no input reads. -/
theorem copyChain_det_noInput {R : Nat} (srcAt dstAt : Nat → Fin R) (idx k off : Nat) :
    ∀ ins ∈ copyChain srcAt dstAt idx k off,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ i exp oob, ins ≠ .checkInputBit i exp oob) := by
  induction k generalizing idx off with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro ins h; rcases List.mem_cons.mp h with rfl | h2
    · exact ⟨⟨fun _ _ => by simp, fun _ _ => by simp⟩, fun _ _ _ => by simp⟩
    · exact ih (idx + 1) (off + 1) ins h2

/-- Multi-step specification of `copyChain`: copies `k` slots in `k` deterministic steps. -/
theorem copyChain_spec {H : RuzzoATM} {srcAt dstAt : Nat → Fin H.numRegs}
    (hsd_disj : ∀ a b, srcAt a ≠ dstAt b) :
    ∀ (k idx off n S : Nat) (regs : Fin H.numRegs → Nat),
      (∀ a b, idx ≤ a → a < idx + k → idx ≤ b → b < idx + k → dstAt a = dstAt b → a = b) →
      HasBlock H off (copyChain srcAt dstAt idx k off) →
      Cfg.InSpace S (off, regs) →
      ∃ regs' : Fin H.numRegs → Nat,
        (∀ j < k, regs' (dstAt (idx + j)) = regs (srcAt (idx + j))) ∧
        (∀ r, (∀ j < k, dstAt (idx + j) ≠ r) → regs' r = regs r) ∧
        Cfg.InSpace S (off + k, regs') ∧
        H.DetRunsTo n S k (off, regs) (off + k, regs') := by
  intro k
  induction k with
  | zero =>
    intro idx off n S regs _ _ hsp
    exact ⟨regs, fun _ hj => by omega, fun _ _ => rfl, hsp, RuzzoATM.DetRunsTo.refl _⟩
  | succ k ih =>
    intro idx off n S regs hdst_inj hb hsp
    have p0 : H.prog[off]? = some (.copy (dstAt idx) (srcAt idx) (off + 1)) := by
      have := hb 0 (by simp [copyChain]); simpa [copyChain] using this
    have hb2 : HasBlock H (off + 1) (copyChain srcAt dstAt (idx + 1) k (off + 1)) := by
      have h := hb.append_right; simpa [copyChain] using h
    let r1 := updateReg regs (dstAt idx) (regs (srcAt idx))
    have hsp1 : Cfg.InSpace S (off + 1, r1) := inSpace_update hsp (hsp (srcAt idx))
    have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, r1) :=
      RuzzoATM.DetRunsTo.single hsp (H.stepNext_copy p0)
    have hdst_inj' : ∀ a b, idx + 1 ≤ a → a < idx + 1 + k → idx + 1 ≤ b → b < idx + 1 + k →
        dstAt a = dstAt b → a = b := fun a b ha1 ha2 hb1 hb2 heq =>
      hdst_inj a b (by omega) (by omega) (by omega) (by omega) heq
    obtain ⟨regs', hdst', hpres', hsp', s2⟩ := ih (idx + 1) (off + 1) n S r1 hdst_inj' hb2 hsp1
    refine ⟨regs', ?_, ?_, by rwa [show off + 1 + k = off + (k + 1) by omega] at hsp', ?_⟩
    · intro j hj; cases j with
      | zero =>
        rw [Nat.add_zero, hpres' (dstAt idx) (fun j' hj' heq => by
          have := hdst_inj idx (idx + 1 + j') (by omega) (by omega) (by omega) (by omega) heq.symm; omega)]
        dsimp [r1]; rw [updateReg_same]
      | succ j =>
        rw [show idx + (j + 1) = idx + 1 + j by omega]
        rw [hdst' j (by omega)]
        dsimp [r1]; rw [updateReg_ne _ (hsd_disj (idx + 1 + j) idx)]
    · intro r hr
      rw [hpres' r (fun j hj => by rw [show idx + 1 + j = idx + (j + 1) by omega]; exact hr (j + 1) (by omega))]
      dsimp [r1]; rw [updateReg_ne _ (Ne.symm (by simpa using hr 0 (by omega)))]
    · have htr := s0.trans s2
      rwa [show 1 + k = k + 1 by omega, show off + 1 + k = off + (k + 1) by omega] at htr

/-- Chain of `guessBitsBlock`s existentially guessing `k` `cnt`-bit registers into `regAt`. -/
def guessRegsChain {R : Nat} (regAt : Nat → Fin R) (cnt tmp : Fin R) :
    Nat → Nat → Nat → List (Instr R)
  | _, 0, _ => []
  | idx, k + 1, off =>
    guessBitsBlock (regAt idx) cnt tmp off (off + 7) ++
      guessRegsChain regAt cnt tmp (idx + 1) k (off + 7)

/-- Instruction count of `guessRegsChain` is `7 * k`. -/
@[simp] theorem guessRegsChain_length {R : Nat} (regAt : Nat → Fin R) (cnt tmp : Fin R)
    (idx k off : Nat) : (guessRegsChain regAt cnt tmp idx k off).length = 7 * k := by
  induction k generalizing idx off with
  | zero => simp [guessRegsChain]
  | succ k ih => simp [guessRegsChain, guessBitsBlock, ih]; omega

/-- Update `regs` at `regAt (idx + j)` with `vals j` (`j < k`). -/
def writeVec {R : Nat} (regAt : Nat → Fin R) (idx : Nat) :
    ∀ k : Nat, (Fin R → Nat) → (Fin k → Nat) → (Fin R → Nat)
  | 0, regs, _ => regs
  | k + 1, regs, vals =>
    writeVec regAt (idx + 1) k (updateReg regs (regAt idx) (vals 0)) (fun j => vals j.succ)

/-- Reading `writeVec` at an updated slot `idx + j` returns `vals j` when `regAt` is injective. -/
@[simp] theorem writeVec_slot {R : Nat} {regAt : Nat → Fin R} :
    ∀ (k idx : Nat) (regs : Fin R → Nat) (vals : Fin k → Nat) (j : Fin k),
      (∀ a b, idx ≤ a → a < idx + k → idx ≤ b → b < idx + k → regAt a = regAt b → a = b) →
      writeVec regAt idx k regs vals (regAt (idx + j.1)) = vals j := by
  intro k
  induction k with
  | zero => intro _ _ _ j _; exact Fin.elim0 j
  | succ k ih =>
    intro idx regs vals j hinj
    cases j using Fin.cases with
    | zero =>
      dsimp [writeVec]
      have hpres : ∀ (k' idx' : Nat) (r0 : Fin R → Nat) (v0 : Fin k' → Nat) (r : Fin R),
          (∀ i < k', regAt (idx' + i) ≠ r) → writeVec regAt idx' k' r0 v0 r = r0 r := by
        intro k'
        induction k' with
        | zero => intro _ r0 _ _ _; rfl
        | succ k' ih' =>
          intro idx' r0 v0 r hne
          dsimp [writeVec]
          rw [ih' (idx' + 1) _ _ r (fun i hi => by
            rw [show idx' + 1 + i = idx' + (i + 1) by omega]; exact hne (i + 1) (by omega))]
          exact updateReg_ne _ (Ne.symm (by simpa using hne 0 (by omega))) _
      rw [hpres k (idx + 1) _ _ _ (fun i hi heq => by
        have := hinj (idx + 1 + i) idx (by omega) (by omega) (by omega) (by omega) heq; omega)]
      simp [updateReg_same]
    | succ j' =>
      dsimp [writeVec]
      rw [show idx + (j'.1 + 1) = idx + 1 + j'.1 by omega]
      exact ih (idx + 1) _ _ j' (fun a b ha1 ha2 hb1 hb2 heq =>
        hinj a b (by omega) (by omega) (by omega) (by omega) heq)

/-- `writeVec` leaves every register outside `{regAt (idx + j) | j < k}` unchanged. -/
@[simp] theorem writeVec_other {R : Nat} {regAt : Nat → Fin R} :
    ∀ (k idx : Nat) (regs : Fin R → Nat) (vals : Fin k → Nat) (r : Fin R),
      (∀ j < k, regAt (idx + j) ≠ r) → writeVec regAt idx k regs vals r = regs r := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; rfl
  | succ k ih =>
    intro idx regs vals r hr
    dsimp [writeVec]
    rw [ih (idx + 1) _ _ r (fun j hj => by rw [show idx + 1 + j = idx + (j + 1) by omega]; exact hr (j + 1) (by omega))]
    exact updateReg_ne _ (Ne.symm (by simpa using hr 0 (by omega))) _

/-- Specification of `guessRegsChain`: existentially guesses `k` `regs cnt`-bit values in uniform alternating time
`k * (4 * regs cnt + 3)`. -/
theorem guessRegsChain_spec {H : RuzzoATM} {regAt : Nat → Fin H.numRegs} {cnt tmp : Fin H.numRegs}
    (hct : cnt ≠ tmp) (hreg_ct : ∀ a, regAt a ≠ cnt ∧ regAt a ≠ tmp) :
    ∀ (k idx off S : Nat) (x : Word) (regs : Fin H.numRegs → Nat) (t : Nat),
      (∀ a b, idx ≤ a → a < idx + k → idx ≤ b → b < idx + k → regAt a = regAt b → a = b) →
      HasBlock H off (guessRegsChain regAt cnt tmp idx k off) →
      Cfg.InSpace S (off, regs) → regs cnt ≤ S →
      let regs' (vals : Fin k → Nat) :=
        if k = 0 then regs else updateReg (writeVec regAt idx k regs vals) tmp 0
      (H.HaltsIn x (k * (4 * regs cnt + 3) + t) (off, regs) ↔
        ∀ vals : Fin k → Nat, (∀ j, vals j < 2 ^ regs cnt) →
          H.HaltsIn x t (off + 7 * k, regs' vals)) ∧
      (H.SpaceBoundedRun x S (k * (4 * regs cnt + 3) + t) (off, regs) ↔
        ∀ vals : Fin k → Nat, (∀ j, vals j < 2 ^ regs cnt) →
          H.SpaceBoundedRun x S t (off + 7 * k, regs' vals)) ∧
      (H.eval x (k * (4 * regs cnt + 3) + t) (off, regs) = true ↔
        ∃ vals : Fin k → Nat, (∀ j, vals j < 2 ^ regs cnt) ∧
          H.eval x t (off + 7 * k, regs' vals) = true) := by
  intro k
  induction k with
  | zero =>
    intro idx off S x regs t _ _ _ _
    simp only [Nat.zero_mul, Nat.zero_add, ↓reduceIte]
    refine ⟨⟨fun h _ _ => h, fun h => h Fin.elim0 (fun j => Fin.elim0 j)⟩,
      ⟨fun h _ _ => h, fun h => h Fin.elim0 (fun j => Fin.elim0 j)⟩,
      ⟨fun h => ⟨Fin.elim0, fun j => Fin.elim0 j, h⟩, fun ⟨_, _, h⟩ => h⟩⟩
  | succ k ih =>
    intro idx off S x regs t hinj hb hsp hkS
    have hb1 : HasBlock H off (guessBitsBlock (regAt idx) cnt tmp off (off + 7)) := by
      have h := hb.append_left; simpa [guessRegsChain] using h
    have hb2 : HasBlock H (off + 7) (guessRegsChain regAt cnt tmp (idx + 1) k (off + 7)) := by
      have h := hb.append_right; simpa [guessRegsChain, guessBitsBlock] using h
    have hsp0_b := Nat.succ_ne_zero k
    simp only [hsp0_b, ↓reduceIte]
    have hg := guessBitsBlock_spec (hreg_ct idx).2 hct (hreg_ct idx).1.symm hb1 x regs hsp hkS
      (k * (4 * regs cnt + 3) + t)
    have hsteps : (k + 1) * (4 * regs cnt + 3) + t =
        (4 * regs cnt + 3) + (k * (4 * regs cnt + 3) + t) := by ring
    rw [hsteps, hg.1, hg.2.1, hg.2.2]
    have hinj' : ∀ a b, idx + 1 ≤ a → a < idx + 1 + k → idx + 1 ≤ b → b < idx + 1 + k →
        regAt a = regAt b → a = b := fun a b ha1 ha2 hb1 hb2 heq =>
      hinj a b (by omega) (by omega) (by omega) (by omega) heq
    have hih : ∀ v < 2 ^ regs cnt,
        let r1 := updateReg (updateReg regs (regAt idx) v) tmp 0
        (H.HaltsIn x (k * (4 * regs cnt + 3) + t) (off + 7, r1) ↔
          ∀ vals : Fin k → Nat, (∀ j, vals j < 2 ^ regs cnt) →
            H.HaltsIn x t (off + 7 * (k + 1),
              updateReg (writeVec regAt idx (k + 1) regs (Fin.cases v vals)) tmp 0)) ∧
        (H.SpaceBoundedRun x S (k * (4 * regs cnt + 3) + t) (off + 7, r1) ↔
          ∀ vals : Fin k → Nat, (∀ j, vals j < 2 ^ regs cnt) →
            H.SpaceBoundedRun x S t (off + 7 * (k + 1),
              updateReg (writeVec regAt idx (k + 1) regs (Fin.cases v vals)) tmp 0)) ∧
        (H.eval x (k * (4 * regs cnt + 3) + t) (off + 7, r1) = true ↔
          ∃ vals : Fin k → Nat, (∀ j, vals j < 2 ^ regs cnt) ∧
            H.eval x t (off + 7 * (k + 1),
              updateReg (writeVec regAt idx (k + 1) regs (Fin.cases v vals)) tmp 0) = true) := by
      intro v hv
      let r1 := updateReg (updateReg regs (regAt idx) v) tmp 0
      have hv_lt : v < 2 ^ S := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hkS)
      have hsp1 : Cfg.InSpace S (off + 7, r1) :=
        inSpace_update (inSpace_update hsp hv_lt) (Nat.two_pow_pos S)
      have hcnt1 : r1 cnt = regs cnt := by
        dsimp [r1]; rw [updateReg_ne _ hct, updateReg_ne _ (hreg_ct idx).1.symm]
      have hrec := ih (idx + 1) (off + 7) S x r1 t hinj' hb2 hsp1 (hcnt1 ▸ hkS)
      rw [hcnt1] at hrec
      have heq_reg : ∀ vals : Fin k → Nat,
          (if k = 0 then r1 else updateReg (writeVec regAt (idx + 1) k r1 vals) tmp 0) =
          updateReg (writeVec regAt idx (k + 1) regs (Fin.cases v vals)) tmp 0 := by
        intro vals
        have hcomm : updateReg (writeVec regAt (idx + 1) k r1 vals) tmp 0 =
            updateReg (writeVec regAt idx (k + 1) regs (Fin.cases v vals)) tmp 0 := by
          have hwv : writeVec regAt (idx + 1) k r1 vals =
              updateReg (writeVec regAt idx (k + 1) regs (Fin.cases v vals)) tmp 0 := by
            funext r
            by_cases hrt : r = tmp
            · subst hrt
              rw [writeVec_other _ _ _ _ _ (fun j _ => (hreg_ct _).2), updateReg_same]
              dsimp [r1]; rw [updateReg_same]
            · dsimp [writeVec]
              rw [updateReg_ne _ hrt]
              induction k generalizing idx regs r1 with
              | zero => dsimp [writeVec, r1]; rw [updateReg_ne _ hrt]
              | succ m ihm =>
                by_cases hrm : ∃ j < m + 1, regAt (idx + 1 + j) = r
                · rcases hrm with ⟨j, hj, rfl⟩
                  simpa using
                    (writeVec_slot (m + 1) (idx + 1) r1 vals ⟨j, hj⟩ hinj').trans
                      (writeVec_slot (m + 1) (idx + 1) (updateReg regs (regAt idx) v) vals ⟨j, hj⟩ hinj').symm
                · have hno : ∀ j < m + 1, regAt (idx + 1 + j) ≠ r := fun j hj heq => hrm ⟨j, hj, heq⟩
                  rw [writeVec_other _ _ _ _ _ hno, writeVec_other _ _ _ _ _ hno]
                  dsimp [r1]; rw [updateReg_ne _ hrt]
          cases k with
          | zero => dsimp [writeVec]; rw [updateReg_overwrite]
          | succ m => rw [hwv, updateReg_overwrite]
        cases k with
        | zero => simp [r1, writeVec]
        | succ m => simpa using hcomm
      have hoff_eq : off + 7 + 7 * k = off + 7 * (k + 1) := by omega
      simp only [hoff_eq] at hrec
      refine ⟨?_, ?_, ?_⟩
      · rw [hrec.1]; exact forall₂_congr fun vals _ => by rw [heq_reg vals]
      · rw [hrec.2.1]; exact forall₂_congr fun vals _ => by rw [heq_reg vals]
      · rw [hrec.2.2]; exact exists_congr fun vals => and_congr Iff.rfl (by rw [heq_reg vals])
    have hself : ∀ vals : Fin (k + 1) → Nat,
        (Fin.cases (vals 0) (fun j : Fin k => vals j.succ) : Fin (k + 1) → Nat) = vals :=
      fun vals => funext (Fin.cases rfl (fun _ => rfl))
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h vals hv
        have hrec := (hih (vals 0) (hv 0)).1.mp (h (vals 0) (hv 0)) (fun j => vals j.succ) (fun j => hv j.succ)
        rwa [hself vals] at hrec
      · intro h v hv
        exact (hih v hv).1.mpr fun vals hvals => h (Fin.cases v vals) (Fin.cases hv hvals)
    · constructor
      · intro h vals hv
        have hrec := (hih (vals 0) (hv 0)).2.1.mp (h (vals 0) (hv 0)) (fun j => vals j.succ) (fun j => hv j.succ)
        rwa [hself vals] at hrec
      · intro h v hv
        exact (hih v hv).2.1.mpr fun vals hvals => h (Fin.cases v vals) (Fin.cases hv hvals)
    · constructor
      · rintro ⟨v, hv, hev⟩
        obtain ⟨vals, hvals, hfin⟩ := (hih v hv).2.2.mp hev
        exact ⟨Fin.cases v vals, Fin.cases hv hvals, hfin⟩
      · rintro ⟨vals, hvals, hfin⟩
        refine ⟨vals 0, hvals 0, (hih (vals 0) (hvals 0)).2.2.mpr ⟨fun j => vals j.succ, fun j => hvals j.succ, ?_⟩⟩
        rwa [hself vals]

/-- Chain of `cmpEqBlock`s checking `regs (aAt (idx + j)) = regs (bAt (idx + j))` for all `j < k`. -/
def cmpRegsEqChain {R : Nat} (aAt bAt : Nat → Fin R) (tmp1 tmp2 : Fin R) :
    Nat → Nat → Nat → Nat → List (Instr R)
  | _, 0, _, _ => []
  | idx, k + 1, off, qNe =>
    cmpEqBlock (aAt idx) (bAt idx) tmp1 tmp2 off (off + 10) qNe ++
      cmpRegsEqChain aAt bAt tmp1 tmp2 (idx + 1) k (off + 10) qNe

/-- Instruction count of `cmpRegsEqChain` is `10 * k`. -/
@[simp] theorem cmpRegsEqChain_length {R : Nat} (aAt bAt : Nat → Fin R) (tmp1 tmp2 : Fin R)
    (idx k off qNe : Nat) : (cmpRegsEqChain aAt bAt tmp1 tmp2 idx k off qNe).length = 10 * k := by
  induction k generalizing idx off with
  | zero => simp [cmpRegsEqChain]
  | succ k ih => simp [cmpRegsEqChain, cmpEqBlock, ih]; omega

/-- All instructions in `cmpRegsEqChain` are deterministic and perform no input reads. -/
theorem cmpRegsEqChain_det_noInput {R : Nat} (aAt bAt : Nat → Fin R) (tmp1 tmp2 : Fin R)
    (idx k off qNe : Nat) :
    ∀ ins ∈ cmpRegsEqChain aAt bAt tmp1 tmp2 idx k off qNe,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ i exp oob, ins ≠ .checkInputBit i exp oob) := by
  induction k generalizing idx off with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro ins h; rcases List.mem_append.mp h with ha | hb
    · simp only [cmpEqBlock, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨⟨fun _ _ => by simp, fun _ _ => by simp⟩, fun _ _ _ => by simp⟩
    · exact ih (idx + 1) (off + 10) ins hb

/-- Multi-step specification of `cmpRegsEqChain`: branches to `off + 10 * k` iff all `k` slot pairs agree,
else `qNe`, in `≤ k * (7 * B_bits + 4)` deterministic steps. -/
theorem cmpRegsEqChain_spec {H : RuzzoATM} {aAt bAt : Nat → Fin H.numRegs} {tmp1 tmp2 : Fin H.numRegs}
    (ht12 : tmp1 ≠ tmp2)
    (ha_disj : ∀ a, aAt a ≠ tmp1 ∧ aAt a ≠ tmp2)
    (hb_disj : ∀ a, bAt a ≠ tmp1 ∧ bAt a ≠ tmp2) :
    ∀ (k idx off qNe n S B_bits : Nat) (regs : Fin H.numRegs → Nat),
      HasBlock H off (cmpRegsEqChain aAt bAt tmp1 tmp2 idx k off qNe) →
      Cfg.InSpace S (off, regs) →
      (∀ j < k, bitWidth (regs (aAt (idx + j))) ≤ B_bits ∧ bitWidth (regs (bAt (idx + j))) ≤ B_bits) →
      ∃ (t v₁ v₂ : Nat),
        t ≤ k * (7 * B_bits + 4) ∧ v₁ < 2 ^ S ∧ v₂ < 2 ^ S ∧
        H.DetRunsTo n S t (off, regs)
          (if ∀ j < k, regs (aAt (idx + j)) = regs (bAt (idx + j)) then off + 10 * k else qNe,
            updateReg (updateReg regs tmp1 v₁) tmp2 v₂) := by
  intro k
  induction k with
  | zero =>
    intro idx off qNe n S B_bits regs _ hsp _
    refine ⟨0, regs tmp1, regs tmp2, by omega, hsp tmp1, hsp tmp2, ?_⟩
    simp [updateReg_self]; rfl
  | succ k ih =>
    intro idx off qNe n S B_bits regs hb hsp hbw
    have hb1 : HasBlock H off (cmpEqBlock (aAt idx) (bAt idx) tmp1 tmp2 off (off + 10) qNe) := by
      have h := hb.append_left; simpa [cmpRegsEqChain] using h
    have hb2 : HasBlock H (off + 10) (cmpRegsEqChain aAt bAt tmp1 tmp2 (idx + 1) k (off + 10) qNe) := by
      have h := hb.append_right; simpa [cmpRegsEqChain, cmpEqBlock] using h
    obtain ⟨t0, u1, u2, ht0, hu1, hu2, s0⟩ :=
      cmpEqBlock_spec ht12 (ha_disj idx).1 (hb_disj idx).1 (ha_disj idx).2 (hb_disj idx).2 hb1 regs hsp
    have hbw0 := hbw 0 (by omega); rw [Nat.add_zero] at hbw0
    have ht0' : t0 ≤ 7 * B_bits + 4 := le_trans ht0 (by have := max_le hbw0.1 hbw0.2; omega)
    let r1 := updateReg (updateReg regs tmp1 u1) tmp2 u2
    by_cases heq0 : regs (aAt idx) = regs (bAt idx)
    · simp only [heq0, ↓reduceIte] at s0
      have hsp1 : Cfg.InSpace S (off + 10, r1) := inSpace_update (inSpace_update hsp hu1) hu2
      have hr1_eq : ∀ j, r1 (aAt (idx + 1 + j)) = regs (aAt (idx + 1 + j)) ∧
          r1 (bAt (idx + 1 + j)) = regs (bAt (idx + 1 + j)) := fun j => by
        dsimp [r1]
        exact ⟨by rw [updateReg_ne _ (ha_disj _).2, updateReg_ne _ (ha_disj _).1],
               by rw [updateReg_ne _ (hb_disj _).2, updateReg_ne _ (hb_disj _).1]⟩
      obtain ⟨t2, v₁, v₂, ht2, hv1, hv2, s2⟩ := ih (idx + 1) (off + 10) qNe n S B_bits r1 hb2 hsp1
        (fun j hj => by
          rw [(hr1_eq j).1, (hr1_eq j).2, ← show idx + (j + 1) = idx + 1 + j by omega]
          exact hbw (j + 1) (by omega))
      have hiff : (∀ j < k, r1 (aAt (idx + 1 + j)) = r1 (bAt (idx + 1 + j))) ↔
          (∀ j < k + 1, regs (aAt (idx + j)) = regs (bAt (idx + j))) := by
        constructor
        · intro h j hj; cases j with
          | zero => simpa using heq0
          | succ j =>
            rw [show idx + (j + 1) = idx + 1 + j by omega, ← (hr1_eq j).1, ← (hr1_eq j).2]
            exact h j (by omega)
        · intro h j hj
          rw [(hr1_eq j).1, (hr1_eq j).2, show idx + 1 + j = idx + (j + 1) by omega]
          exact h (j + 1) (by omega)
      have hupd : updateReg (updateReg r1 tmp1 v₁) tmp2 v₂ = updateReg (updateReg regs tmp1 v₁) tmp2 v₂ := by
        dsimp [r1]; funext i; by_cases h2 : i = tmp2
        · subst h2; simp [updateReg]
        · by_cases h1 : i = tmp1
          · subst h1; simp [updateReg, h2]
          · simp [updateReg, h2, h1]
      rw [hupd, show off + 10 + 10 * k = off + 10 * (k + 1) by omega] at s2
      simp only [hiff] at s2
      refine ⟨t0 + t2, v₁, v₂, ?_, hv1, hv2, s0.trans s2⟩
      · have hmul : (k + 1) * (7 * B_bits + 4) = k * (7 * B_bits + 4) + (7 * B_bits + 4) := by ring
        omega
    · simp only [heq0, ↓reduceIte] at s0
      have hnot : ¬ (∀ j < k + 1, regs (aAt (idx + j)) = regs (bAt (idx + j))) := fun h =>
        heq0 (by simpa using h 0 (by omega))
      simp only [hnot, ↓reduceIte]
      refine ⟨t0, u1, u2, ?_, hu1, hu2, s0⟩
      · have hmul : (k + 1) * (7 * B_bits + 4) = k * (7 * B_bits + 4) + (7 * B_bits + 4) := by ring
        omega


end PNP.Ruzzo81AtlasSavitchHelpers
