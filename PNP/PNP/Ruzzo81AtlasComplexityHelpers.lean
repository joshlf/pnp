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

/-!
# Ruzzo (1981) Complexity Helpers (Part A): DP Machine & Join Specifications

Companion helper module for `PNP.UniformCircuitComplexityRuzzo81Atlas` housing the deterministic
dynamic-programming simulation of space-bounded alternating machines (`dpDetMachine`,
`dpDetSim_spec`, and `atisp_subset_detDTIME`: `ATISP(T, S) ⊆ DetDTIME((T + 1) · 2^{O(S)})`).
-/

set_option autoImplicit false

namespace PNP.Ruzzo81AtlasComplexityHelpers

open PNP.Ruzzo81UniformCircuitCore
open PNP.Ruzzo81CircuitATMSimulationCore
open PNP.Ruzzo81UniformNCCharacterizationTheorem
open PNP.Ruzzo81AtlasHelpers
open PNP.Ruzzo81AtlasSimHelpers

/-! ## Section 2b: Simultaneous Time-Space to Deterministic Time (`ATISP(T, S) ⊆ DetDTIME((T+1) 2^{O(S)})`) -/

/-- Monotonicity of `RuzzoATM.SpaceBoundedRun` under decreasing fuel. -/
theorem spaceBoundedRun_le_fuel {M : RuzzoATM} {x : Word} {S t₁ t₂ : Nat}
    {c : Cfg M.numRegs} (hle : t₁ ≤ t₂) (h : M.SpaceBoundedRun x S t₂ c) :
    M.SpaceBoundedRun x S t₁ c := by
  induction t₁ generalizing t₂ c with
  | zero =>
    cases t₂ with
    | zero => exact h
    | succ t₂ => exact h.1
  | succ t₁ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      unfold RuzzoATM.SpaceBoundedRun at h ⊢
      refine ⟨h.1, ?_⟩
      cases hs : M.stepNext x.length c with
      | acc | rej | readBit _ _ _ => trivial
      | exist c₀ c₁ => rw [hs] at h; exact ⟨ih (by omega) h.2.1, ih (by omega) h.2.2⟩
      | univ c₀ c₁ => rw [hs] at h; exact ⟨ih (by omega) h.2.1, ih (by omega) h.2.2⟩
      | det c' => rw [hs] at h; exact ih (by omega) h.2

/-- Deterministic block filling `dst` with `2^(regs cnt) - 1` (`regs cnt` one bits). -/
def fillOnesBlock {R : Nat} (dst cnt tmp : Fin R) (off qDone : Nat) : List (Instr R) := [
  .copy tmp cnt (off + 1),
  .branchZero tmp qDone (off + 2),
  .dec tmp (off + 3),
  .shlBit dst true (off + 1)
]

@[simp] private theorem fillOnesBlock_length {R : Nat} (dst cnt tmp : Fin R) (off qDone : Nat) :
    (fillOnesBlock dst cnt tmp off qDone).length = 4 := rfl

/-- Exact step and register specification for `fillOnesBlock`. -/
theorem fillOnesBlock_spec {H : RuzzoATM} {off qDone n S : Nat}
    {dst cnt tmp : Fin H.numRegs} (hdt : dst ≠ tmp) (_hct : cnt ≠ tmp) (_hcd : cnt ≠ dst)
    (hb : HasBlock H off (fillOnesBlock dst cnt tmp off qDone))
    (regs : Fin H.numRegs → Nat) (hsp : Cfg.InSpace S (off, regs)) (hd0 : regs dst = 0)
    (hfit : 2 ^ regs cnt ≤ 2 ^ S) :
    H.DetRunsTo n S (3 * regs cnt + 2) (off, regs)
      (qDone, updateReg (updateReg regs tmp 0) dst (2 ^ regs cnt - 1)) := by
  have hloop : ∀ (k : Nat) (r : Fin H.numRegs → Nat),
      r tmp = k → Cfg.InSpace S (off + 1, r) → 2 ^ k * (r dst + 1) ≤ 2 ^ S →
      H.DetRunsTo n S (3 * k + 1) (off + 1, r)
        (qDone, updateReg (updateReg r tmp 0) dst (2 ^ k * (r dst + 1) - 1)) := by
    intro k
    induction k with
    | zero =>
      intro r htmp hrsp _
      have p1 : H.prog[off + 1]? = some (.branchZero tmp qDone (off + 2)) :=
        hb 1 (by simp [fillOnesBlock])
      have s1 : H.DetRunsTo n S 1 (off + 1, r) (qDone, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p1, htmp]; simp)
      have hfin : updateReg (updateReg r tmp 0) dst (2 ^ 0 * (r dst + 1) - 1) = r := by
        simp only [Nat.pow_zero, Nat.one_mul, Nat.add_sub_cancel]
        rw [← htmp, updateReg_self, updateReg_self]
      rwa [hfin]
    | succ k ih =>
      intro r htmp hrsp hkfit
      have p1 : H.prog[off + 1]? = some (.branchZero tmp qDone (off + 2)) :=
        hb 1 (by simp [fillOnesBlock])
      have p2 : H.prog[off + 2]? = some (.dec tmp (off + 3)) :=
        hb 2 (by simp [fillOnesBlock])
      have p3 : H.prog[off + 3]? = some (.shlBit dst true (off + 1)) :=
        hb 3 (by simp [fillOnesBlock])
      have s1 : H.DetRunsTo n S 1 (off + 1, r) (off + 2, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p1, htmp]; simp)
      have s2 : H.DetRunsTo n S 1 (off + 2, r) (off + 3, updateReg r tmp k) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_dec p2, htmp, Nat.add_sub_cancel])
      have hrsp3 : Cfg.InSpace S (off + 3, updateReg r tmp k) :=
        inSpace_update hrsp (by have hlt : r tmp < 2 ^ S := hrsp tmp; rw [htmp] at hlt; omega)
      have h2d_lt : 2 * r dst + 1 < 2 ^ S := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.pow_succ] at hkfit; nlinarith
      let r1' := updateReg (updateReg r tmp k) dst (2 * r dst + 1)
      have s3 : H.DetRunsTo n S 1 (off + 3, updateReg r tmp k) (off + 1, r1') :=
        RuzzoATM.DetRunsTo.single hrsp3 (by
          rw [H.stepNext_shlBit p3, updateReg_ne _ hdt]; simp [r1'])
      have hrsp1' : Cfg.InSpace S (off + 1, r1') := inSpace_update hrsp3 h2d_lt
      have hfit' : 2 ^ k * (r1' dst + 1) ≤ 2 ^ S := by
        have hd : r1' dst = 2 * r dst + 1 := by dsimp [r1']; rw [updateReg_same]
        rw [hd]; rw [Nat.pow_succ] at hkfit; linarith
      have hrec := ih r1' (by dsimp [r1']; rw [updateReg_ne _ hdt.symm, updateReg_same]) hrsp1' hfit'
      have htr := ((s1.trans s2).trans s3).trans hrec
      rw [show 1 + 1 + 1 + (3 * k + 1) = 3 * (k + 1) + 1 by omega] at htr
      have hfin : updateReg (updateReg r1' tmp 0) dst (2 ^ k * (r1' dst + 1) - 1) =
          updateReg (updateReg r tmp 0) dst (2 ^ (k + 1) * (r dst + 1) - 1) := by
        have hd : r1' dst = 2 * r dst + 1 := by dsimp [r1']; rw [updateReg_same]
        have hmul : 2 ^ k * (r1' dst + 1) = 2 ^ (k + 1) * (r dst + 1) := by
          rw [hd, Nat.pow_succ]; ring
        rw [hmul]; dsimp [r1']
        funext i; by_cases hi_d : i = dst
        · subst hi_d; simp [updateReg]
        · by_cases hi_t : i = tmp <;> simp [updateReg, hi_d, hi_t]
      rwa [hfin] at htr
  have p0 : H.prog[off + 0]? = some (.copy tmp cnt (off + 1)) :=
    hb 0 (by simp [fillOnesBlock])
  have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, updateReg regs tmp (regs cnt)) :=
    RuzzoATM.DetRunsTo.single hsp
      (by simpa [Nat.add_zero] using H.stepNext_copy (n := n) (regs := regs) p0)
  have hrsp1 : Cfg.InSpace S (off + 1, updateReg regs tmp (regs cnt)) := inSpace_update hsp (hsp cnt)
  have hfit1 : 2 ^ regs cnt * (updateReg regs tmp (regs cnt) dst + 1) ≤ 2 ^ S := by
    rw [updateReg_ne _ hdt, hd0]; simpa using hfit
  have hrec := hloop (regs cnt) (updateReg regs tmp (regs cnt)) (by rw [updateReg_same]) hrsp1 hfit1
  have htr := s0.trans hrec
  rw [show 1 + (3 * regs cnt + 1) = 3 * regs cnt + 2 by omega] at htr
  have hfin : updateReg (updateReg (updateReg regs tmp (regs cnt)) tmp 0) dst
        (2 ^ regs cnt * (updateReg regs tmp (regs cnt) dst + 1) - 1) =
      updateReg (updateReg regs tmp 0) dst (2 ^ regs cnt - 1) := by
    rw [updateReg_overwrite, updateReg_ne _ hdt, hd0, Nat.zero_add, Nat.mul_one]
  rwa [hfin] at htr

private def readBitBlock {R : Nat} (src idx copy cnt dst : Fin R) (off qDone : Nat) : List (Instr R) := [
  .copy copy src (off + 1),
  .copy cnt idx (off + 2),
  .branchZero cnt (off + 5) (off + 3),
  .dec cnt (off + 4),
  .shr copy (off + 2),
  .branchOdd copy (off + 6) (off + 7),
  .setConst dst 0 qDone,
  .setConst dst 1 qDone
]

@[simp] private theorem readBitBlock_length {R : Nat} (src idx copy cnt dst : Fin R) (off qDone : Nat) :
    (readBitBlock src idx copy cnt dst off qDone).length = 8 := rfl

private theorem readBitBlock_spec {H : RuzzoATM} {off qDone n S : Nat}
    {src idx copy cnt dst : Fin H.numRegs}
    (hco_cnt : copy ≠ cnt) (hid_co : idx ≠ copy) (_hco_d : copy ≠ dst) (_hcnt_d : cnt ≠ dst)
    (hb : HasBlock H off (readBitBlock src idx copy cnt dst off qDone))
    (regs : Fin H.numRegs → Nat) (hsp : Cfg.InSpace S (off, regs)) (hS : 1 ≤ S) :
    H.DetRunsTo n S (3 * regs idx + 5) (off, regs)
      (qDone, updateReg (updateReg (updateReg regs copy (regs src / 2 ^ regs idx)) cnt 0) dst
        ((regs src / 2 ^ regs idx) % 2)) := by
  have p0 : H.prog[off + 0]? = some (.copy copy src (off + 1)) := hb 0 (by simp [readBitBlock])
  have p1 : H.prog[off + 1]? = some (.copy cnt idx (off + 2)) := hb 1 (by simp [readBitBlock])
  have p2 : H.prog[off + 2]? = some (.branchZero cnt (off + 5) (off + 3)) :=
    hb 2 (by simp [readBitBlock])
  have p3 : H.prog[off + 3]? = some (.dec cnt (off + 4)) := hb 3 (by simp [readBitBlock])
  have p4 : H.prog[off + 4]? = some (.shr copy (off + 2)) := hb 4 (by simp [readBitBlock])
  have p5 : H.prog[off + 5]? = some (.branchOdd copy (off + 6) (off + 7)) :=
    hb 5 (by simp [readBitBlock])
  have p6 : H.prog[off + 6]? = some (.setConst dst 0 qDone) := hb 6 (by simp [readBitBlock])
  have p7 : H.prog[off + 7]? = some (.setConst dst 1 qDone) := hb 7 (by simp [readBitBlock])
  have hloop : ∀ (k : Nat) (r : Fin H.numRegs → Nat), r cnt = k → Cfg.InSpace S (off + 2, r) →
      H.DetRunsTo n S (3 * k + 1) (off + 2, r)
        (off + 5, updateReg (updateReg r copy (r copy / 2 ^ k)) cnt 0) := by
    intro k
    induction k with
    | zero =>
      intro r hcnt hrsp
      have s2 := RuzzoATM.DetRunsTo.single (n := n) hrsp (by rw [H.stepNext_branchZero p2, hcnt])
      have hfin : updateReg (updateReg r copy (r copy / 2 ^ 0)) cnt 0 = r := by
        simp [updateReg_self]; rw [← hcnt, updateReg_self]
      rwa [hfin]
    | succ k ih =>
      intro r hcnt hrsp
      have s2 := RuzzoATM.DetRunsTo.single (n := n) hrsp (by rw [H.stepNext_branchZero p2, hcnt])
      have s3 := RuzzoATM.DetRunsTo.single (n := n) (inSpace_pc hrsp)
        (by rw [H.stepNext_dec p3, hcnt, Nat.add_sub_cancel])
      have hsp4 : Cfg.InSpace S (off + 4, updateReg r cnt k) :=
        inSpace_update hrsp (by have hlt : r cnt < 2 ^ S := hrsp cnt; rw [hcnt] at hlt; omega)
      let r2 := updateReg (updateReg r cnt k) copy (r copy / 2)
      have s4 := RuzzoATM.DetRunsTo.single (n := n) hsp4 (by rw [H.stepNext_shr p4, updateReg_ne _ hco_cnt])
      have hsp2 : Cfg.InSpace S (off + 2, r2) :=
        inSpace_update hsp4 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hrsp copy))
      have hrec := ih r2 (by dsimp [r2]; rw [updateReg_ne _ hco_cnt.symm, updateReg_same]) hsp2
      have htr := ((s2.trans s3).trans s4).trans hrec
      rw [show 1 + 1 + 1 + (3 * k + 1) = 3 * (k + 1) + 1 by omega] at htr
      have hdiv : r2 copy / 2 ^ k = r copy / 2 ^ (k + 1) := by
        have hrc : r2 copy = r copy / 2 := by dsimp [r2]; rw [updateReg_same]
        rw [hrc, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      have hfin : updateReg (updateReg r2 copy (r2 copy / 2 ^ k)) cnt 0 =
          updateReg (updateReg r copy (r copy / 2 ^ (k + 1))) cnt 0 := by
        rw [hdiv]; dsimp [r2]; funext i
        by_cases hc : i = cnt
        · subst hc; simp [updateReg]
        · by_cases hco : i = copy <;> simp [updateReg, hc, hco]
      rwa [hfin] at htr
  let r1 := updateReg regs copy (regs src)
  let r2 := updateReg r1 cnt (regs idx)
  have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, r1) :=
    RuzzoATM.DetRunsTo.single hsp (by simpa [Nat.add_zero] using H.stepNext_copy (n := n) (regs := regs) p0)
  have hsp1 : Cfg.InSpace S (off + 1, r1) := inSpace_update hsp (hsp src)
  have s1 : H.DetRunsTo n S 1 (off + 1, r1) (off + 2, r2) :=
    RuzzoATM.DetRunsTo.single hsp1 (by rw [H.stepNext_copy p1]; dsimp [r2, r1]; rw [updateReg_ne _ hid_co])
  have hsp2 : Cfg.InSpace S (off + 2, r2) := inSpace_update hsp1 (hsp idx)
  have hrec := hloop (regs idx) r2 (by dsimp [r2]; rw [updateReg_same]) hsp2
  have hr2c : r2 copy = regs src := by dsimp [r2, r1]; rw [updateReg_ne _ hco_cnt, updateReg_same]
  have hfin : updateReg (updateReg r2 copy (r2 copy / 2 ^ regs idx)) cnt 0 =
      updateReg (updateReg regs copy (regs src / 2 ^ regs idx)) cnt 0 := by
    rw [hr2c]; dsimp [r2, r1]; funext i
    by_cases hc : i = cnt
    · subst hc; simp [updateReg]
    · by_cases hco : i = copy <;> simp [updateReg, hc, hco]
  rw [hfin] at hrec
  let r5 := updateReg (updateReg regs copy (regs src / 2 ^ regs idx)) cnt 0
  have hsp5 : Cfg.InSpace S (off + 5, r5) :=
    inSpace_update (inSpace_update hsp (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp src))) (Nat.two_pow_pos S)
  have hr5c : r5 copy = regs src / 2 ^ regs idx := by
    dsimp [r5]; rw [updateReg_ne _ hco_cnt, updateReg_same]
  have h2lt : 1 < 2 ^ S := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hS; omega
  have s56 : H.DetRunsTo n S 2 (off + 5, r5) (qDone, updateReg r5 dst ((regs src / 2 ^ regs idx) % 2)) := by
    by_cases hodd : (regs src / 2 ^ regs idx) % 2 = 1
    · have s5 := RuzzoATM.DetRunsTo.single (n := n) hsp5 (by rw [H.stepNext_branchOdd p5, hr5c, hodd])
      have s7 := RuzzoATM.DetRunsTo.single (n := n) (inSpace_pc hsp5) (H.stepNext_setConst (n := n) p7)
      simpa [hodd] using s5.trans s7
    · have hev : (regs src / 2 ^ regs idx) % 2 = 0 := by omega
      have s5 := RuzzoATM.DetRunsTo.single (n := n) hsp5 (by rw [H.stepNext_branchOdd p5, hr5c, hev])
      have s6 := RuzzoATM.DetRunsTo.single (n := n) (inSpace_pc hsp5) (H.stepNext_setConst (n := n) p6)
      simpa [hev] using s5.trans s6
  have htr := ((s0.trans s1).trans hrec).trans s56
  rwa [show 1 + 1 + (3 * regs idx + 1) + 2 = 3 * regs idx + 5 by omega] at htr

private def padDet8 {R : Nat} (blk : List (DetWordInstr R)) : List (DetWordInstr R) :=
  blk ++ List.replicate (8 - blk.length) .reject

private theorem padDet8_length {R : Nat} {blk : List (DetWordInstr R)} (h : blk.length ≤ 8) :
    (padDet8 blk).length = 8 := by
  simp [padDet8, Nat.add_sub_of_le h]

/-- Build a stride-8 deterministic dispatch table of `k` padded `DetWordInstr` arms. -/
def dpBuildArmTable {R : Nat} (arm : Nat → Nat → List (DetWordInstr R)) :
    Nat → Nat → Nat → List (DetWordInstr R)
  | _, 0, _ => []
  | pc, k + 1, off => arm pc off ++ dpBuildArmTable arm (pc + 1) k (off + 8)

private theorem dpBuildArmTable_length {R : Nat} (arm : Nat → Nat → List (DetWordInstr R))
    (hlen : ∀ pc off, (arm pc off).length = 8) (pc k off : Nat) :
    (dpBuildArmTable arm pc k off).length = 8 * k := by
  induction k generalizing pc off with
  | zero => simp [dpBuildArmTable]
  | succ k ih => simp [dpBuildArmTable, hlen, ih]; omega

/-- Predicate stating `blk` is embedded verbatim in `H.prog` starting at offset `off`. -/
def dpDetHasBlock (H : DetWordMachine) (off : Nat) (blk : List (DetWordInstr H.numRegs)) : Prop :=
  ∀ i (hi : i < blk.length), H.prog[off + i]? = some blk[i]

/-- Every `DetWordMachine` trivially embeds its own program at offset `0`. -/
theorem dpDetHasBlock_self (H : DetWordMachine) : dpDetHasBlock H 0 H.prog := by
  intro i hi; simp [hi]

private theorem dpDetHasBlock.append_left {H : DetWordMachine} {off : Nat}
    {a b : List (DetWordInstr H.numRegs)} (h : dpDetHasBlock H off (a ++ b)) :
    dpDetHasBlock H off a := by
  intro i hi; have h1 := h i (by simp; omega); rwa [List.getElem_append_left hi] at h1

private theorem dpDetHasBlock.append_right {H : DetWordMachine} {off : Nat}
    {a b : List (DetWordInstr H.numRegs)} (h : dpDetHasBlock H off (a ++ b)) :
    dpDetHasBlock H (off + a.length) b := by
  intro i hi
  have h1 := h (a.length + i) (by simp; omega)
  have hidx : off + a.length + i = off + (a.length + i) := by omega
  rw [hidx, h1, List.getElem_append_right (by omega : a.length ≤ a.length + i)]; simp

private theorem dpDetHasBlock_at {H : DetWordMachine} {off off' : Nat}
    {blk : List (DetWordInstr H.numRegs)} (h : dpDetHasBlock H off blk) (heq : off = off') :
    dpDetHasBlock H off' blk := heq ▸ h

private theorem dpDet_rw {H : DetWordMachine} {off off' : Nat}
    {a b : List (DetWordInstr H.numRegs)} (h : dpDetHasBlock H off a) (hoff : off = off') (hab : a = b) :
    dpDetHasBlock H off' b := by subst hoff hab; exact h

/-- Extract `H.prog[off + i]?` from a `dpDetHasBlock` certificate. -/
theorem dpDet_get? {H : DetWordMachine} {off i : Nat} {blk : List (DetWordInstr H.numRegs)}
    {ins : DetWordInstr H.numRegs} (h : dpDetHasBlock H off blk) (hi : blk[i]? = some ins) :
    H.prog[off + i]? = some ins := by
  have hl : i < blk.length := by
    cases hlen : blk.length with
    | zero => simp [hlen] at hi
    | succ m => by_contra hn; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  rw [List.getElem?_eq_getElem hl] at hi
  rw [h i hl]; exact congrArg some (Option.some.inj hi)

/-- Extract `H.prog[off + i]?` from a `padDet8`-padded `dpDetHasBlock` certificate. -/
theorem dpDet_get?_pad {H : DetWordMachine} {off i : Nat} {blk : List (DetWordInstr H.numRegs)}
    {ins : DetWordInstr H.numRegs} (h : dpDetHasBlock H off (padDet8 blk)) (hi : blk[i]? = some ins) :
    H.prog[off + i]? = some ins := by
  have hl : i < blk.length := by
    cases hlen : blk.length with
    | zero => simp [hlen] at hi
    | succ m => by_contra hn; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  have hlt_pad : i < (padDet8 blk).length := by simp [padDet8]; omega
  have h1 := h i hlt_pad
  have h2 : (padDet8 blk)[i] = blk[i] := by dsimp [padDet8]; exact List.getElem_append_left hl
  rw [List.getElem?_eq_getElem hl] at hi
  rw [h1, h2]; exact congrArg some (Option.some.inj hi)

private theorem dp_step_of_shadow {H : DetWordMachine} {x : Word} {c c' : Cfg H.numRegs}
    (h : H.toShadowATM.stepNext x.length c = .det c') : H.step x c = .next c' := by
  unfold RuzzoATM.stepNext DetWordMachine.toShadowATM at h; dsimp only at h
  unfold DetWordMachine.step; rw [List.getElem?_map] at h
  cases hg : H.prog[c.1]? with
  | none => rw [hg] at h; cases h
  | some ins => rw [hg] at h; cases ins <;> simp [DetWordInstr.toRuzzo] at h ⊢ <;> exact h

private theorem dpDet_step_accept {H : DetWordMachine} {x : Word} {pc : Nat} {regs : Fin H.numRegs → Nat}
    (hp : H.prog[pc]? = some .accept) : H.step x (pc, regs) = .acc := by
  unfold DetWordMachine.step; rw [hp]

private theorem dpDet_step_reject {H : DetWordMachine} {x : Word} {pc : Nat} {regs : Fin H.numRegs → Nat}
    (hp : H.prog[pc]? = some .reject) : H.step x (pc, regs) = .rej := by
  unfold DetWordMachine.step; rw [hp]

private theorem dpDet_step_branchOdd_val {H : DetWordMachine} {x : Word} {pc qE qO : Nat}
    {regs : Fin H.numRegs → Nat} {r : Fin H.numRegs} {b : Bool}
    (hp : H.prog[pc]? = some (.branchOdd r qE qO)) (hb : (regs r % 2 == 1) = b) :
    H.step x (pc, regs) = .next (if b then qO else qE, regs) := by
  unfold DetWordMachine.step; rw [hp, ← hb]

/-- One-step evaluation of `DetWordInstr.branchInputBit`. -/
theorem dpDet_step_branchInputBit {H : DetWordMachine} {x : Word} {pc qF qT qOob : Nat}
    {regs : Fin H.numRegs → Nat} {idx : Fin H.numRegs}
    (hp : H.prog[pc]? = some (.branchInputBit idx qF qT qOob)) :
    H.step x (pc, regs) =
      if hi : regs idx < x.length then .next (if x[regs idx] then qT else qF, regs) else .next (qOob, regs) := by
  unfold DetWordMachine.step; rw [hp]

private theorem dpDet_single_goto {H : DetWordMachine} {x : Word} {S pc q : Nat} {regs : Fin H.numRegs → Nat}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.goto q)) :
    H.RunsTo x S 1 (pc, regs) (q, regs) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp])

/-- Single-step `DetWordMachine.RunsTo` combinator for `DetWordInstr.setConst`. -/
theorem dpDet_single_setConst {H : DetWordMachine} {x : Word} {S pc v q : Nat}
    {regs : Fin H.numRegs → Nat} {d : Fin H.numRegs}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.setConst d v q)) :
    H.RunsTo x S 1 (pc, regs) (q, updateReg regs d v) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp])

/-- Single-step `DetWordMachine.RunsTo` combinator for `DetWordInstr.copy`. -/
theorem dpDet_single_copy {H : DetWordMachine} {x : Word} {S pc q v : Nat}
    {regs : Fin H.numRegs → Nat} {d s : Fin H.numRegs}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.copy d s q)) (hv : regs s = v) :
    H.RunsTo x S 1 (pc, regs) (q, updateReg regs d v) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp]; dsimp only; rw [hv])

private theorem dpDet_single_branchZero {H : DetWordMachine} {x : Word} {S pc qZ qP : Nat}
    {regs : Fin H.numRegs → Nat} {r : Fin H.numRegs} {b : Bool}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.branchZero r qZ qP)) (hb : (regs r == 0) = b) :
    H.RunsTo x S 1 (pc, regs) (if b then qZ else qP, regs) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp]; dsimp only; rw [← hb])

/-- Single-step `DetWordMachine.RunsTo` combinator for the zero branch of `branchZero`. -/
theorem dpDet_single_branchZero_T {H : DetWordMachine} {x : Word} {S pc qZ qP : Nat}
    {regs : Fin H.numRegs → Nat} {r : Fin H.numRegs}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.branchZero r qZ qP)) (hz : regs r = 0) :
    H.RunsTo x S 1 (pc, regs) (qZ, regs) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp]; simp [hz])

/-- Single-step `DetWordMachine.RunsTo` combinator for the nonzero branch of `branchZero`. -/
theorem dpDet_single_branchZero_F {H : DetWordMachine} {x : Word} {S pc qZ qP : Nat}
    {regs : Fin H.numRegs → Nat} {r : Fin H.numRegs}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.branchZero r qZ qP)) (hnz : regs r ≠ 0) :
    H.RunsTo x S 1 (pc, regs) (qP, regs) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp]; simp [hnz])

/-- Single-step `DetWordMachine.RunsTo` combinator for the odd branch of `branchOdd`. -/
theorem dpDet_single_branchOdd_T {H : DetWordMachine} {x : Word} {S pc qE qO : Nat}
    {regs : Fin H.numRegs → Nat} {r : Fin H.numRegs}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.branchOdd r qE qO)) (ho : regs r % 2 = 1) :
    H.RunsTo x S 1 (pc, regs) (qO, regs) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp]; simp [ho])

/-- Single-step `DetWordMachine.RunsTo` combinator for the even branch of `branchOdd`. -/
theorem dpDet_single_branchOdd_F {H : DetWordMachine} {x : Word} {S pc qE qO : Nat}
    {regs : Fin H.numRegs → Nat} {r : Fin H.numRegs}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.branchOdd r qE qO)) (he : regs r % 2 ≠ 1) :
    H.RunsTo x S 1 (pc, regs) (qE, regs) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp]; simp [he])

private theorem dpDet_single_branchOdd {H : DetWordMachine} {x : Word} {S pc qE qO : Nat}
    {regs : Fin H.numRegs → Nat} {r : Fin H.numRegs} {b : Bool}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.branchOdd r qE qO)) (hb : (regs r % 2 == 1) = b) :
    H.RunsTo x S 1 (pc, regs) (if b then qO else qE, regs) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp]; dsimp only; rw [← hb])

/-- Single-step `DetWordMachine.RunsTo` combinator for `DetWordInstr.loadLen`. -/
theorem dpDet_single_loadLen {H : DetWordMachine} {x : Word} {S pc q : Nat}
    {regs : Fin H.numRegs → Nat} {d : Fin H.numRegs}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.loadLen d q)) :
    H.RunsTo x S 1 (pc, regs) (q, updateReg regs d x.length) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp])

/-- Single-step `DetWordMachine.RunsTo` combinator for `DetWordInstr.shlBit`. -/
theorem dpDet_single_shlBit {H : DetWordMachine} {x : Word} {S pc q v : Nat}
    {regs : Fin H.numRegs → Nat} {d : Fin H.numRegs} {b : Bool}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.shlBit d b q)) (hv : regs d = v) :
    H.RunsTo x S 1 (pc, regs) (q, updateReg regs d (2 * v + b.toNat)) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp]; dsimp only; rw [hv])

/-- Single-step `DetWordMachine.RunsTo` combinator for `DetWordInstr.shr`. -/
theorem dpDet_single_shr {H : DetWordMachine} {x : Word} {S pc q v : Nat}
    {regs : Fin H.numRegs → Nat} {d : Fin H.numRegs}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.shr d q)) (hv : regs d = v) :
    H.RunsTo x S 1 (pc, regs) (q, updateReg regs d (v / 2)) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp]; dsimp only; rw [hv])

/-- Single-step `DetWordMachine.RunsTo` combinator for `DetWordInstr.inc`. -/
theorem dpDet_single_inc {H : DetWordMachine} {x : Word} {S pc q v : Nat}
    {regs : Fin H.numRegs → Nat} {d : Fin H.numRegs}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.inc d q)) (hv : regs d = v) :
    H.RunsTo x S 1 (pc, regs) (q, updateReg regs d (v + 1)) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp]; dsimp only; rw [hv])

/-- Single-step `DetWordMachine.RunsTo` combinator for `DetWordInstr.dec`. -/
theorem dpDet_single_dec {H : DetWordMachine} {x : Word} {S pc q v : Nat}
    {regs : Fin H.numRegs → Nat} {d : Fin H.numRegs}
    (hsp : Cfg.InSpace S (pc, regs)) (hp : H.prog[pc]? = some (.dec d q)) (hv : regs d = v) :
    H.RunsTo x S 1 (pc, regs) (q, updateReg regs d (v - 1)) :=
  DetWordMachine.RunsTo.single hsp (by unfold DetWordMachine.step; rw [hp]; dsimp only; rw [hv])

/-- Program-counter irrelevance for `Cfg.InSpace`. -/
theorem dp_inSpace_pc {R S pc pc' : Nat} {regs : Fin R → Nat} (h : Cfg.InSpace S (pc, regs)) :
    Cfg.InSpace S (pc', regs) := h

/-- Space preservation under a single register update `< 2 ^ S`. -/
theorem dp_inSpace_update {R S pc : Nat} {regs : Fin R → Nat} {r : Fin R} {v : Nat}
    (h : Cfg.InSpace S (pc, regs)) (hv : v < 2 ^ S) : Cfg.InSpace S (pc, updateReg regs r v) := by
  intro j; by_cases hj : j = r
  · subst hj; simp [hv]
  · simp [hj, h j]

/-- Host register index holding simulated register `i < R` in `dpDetMachine`. -/
def dpSimReg (R R_H : Nat) (hR : 27 + R ≤ R_H) (hR_pos : 0 < R) (i : Nat) : Fin R_H :=
  if hi : i < R then ⟨27 + i, by omega⟩ else ⟨27, by omega⟩

/-- Stride-8 deterministic simulation arm for instruction `pc` of `M`. -/
def dpStepArm (M : RuzzoATM) (R_H : Nat) (hR : 27 + M.numRegs ≤ R_H)
    (hR_pos : 0 < M.numRegs) (oShift oExistJoin oUnivJoin oDetJoin : Nat) (pc off : Nat) :
    List (DetWordInstr R_H) :=
  let P := M.prog.length
  let rTmp1 : Fin R_H := ⟨12, by omega⟩
  let rTmp2 : Fin R_H := ⟨13, by omega⟩
  let rWork : Fin R_H := ⟨15, by omega⟩
  let rBitE : Fin R_H := ⟨16, by omega⟩
  let rBitH : Fin R_H := ⟨17, by omega⟩
  let rBitI : Fin R_H := ⟨18, by omega⟩
  let sim := dpSimReg M.numRegs R_H hR hR_pos
  padDet8 <|
    match M.prog[pc]? with
    | none => [.setConst rBitE 0 (off + 1), .setConst rBitH 1 (off + 2),
               .setConst rBitI 1 oShift]
    | some .accept => [.setConst rBitE 1 (off + 1), .setConst rBitH 1 (off + 2),
                       .setConst rBitI 1 oShift]
    | some .reject => [.setConst rBitE 0 (off + 1), .setConst rBitH 1 (off + 2),
                       .setConst rBitI 1 oShift]
    | some (.checkInputBit idx exp oob) =>
      [.branchInputBit (sim idx.1) (off + 1) (off + 2) (off + 3),
       .setConst rBitE (if exp then 0 else 1) (off + 4),
       .setConst rBitE (if exp then 1 else 0) (off + 4),
       .setConst rBitE (if oob then 1 else 0) (off + 4),
       .setConst rBitH 1 (off + 5),
       .setConst rBitI 1 oShift]
    | some (.branchExist q₀ q₁) =>
      [.setConst rTmp1 (min q₀ P) (off + 1), .setConst rTmp2 (min q₁ P) oExistJoin]
    | some (.branchUniv q₀ q₁) =>
      [.setConst rTmp1 (min q₀ P) (off + 1), .setConst rTmp2 (min q₁ P) oUnivJoin]
    | some (.goto q) => [.setConst rWork (min q P) oDetJoin]
    | some (.branchZero r qZ qP) =>
      [.branchZero (sim r.1) (off + 1) (off + 2),
       .setConst rWork (min qZ P) oDetJoin,
       .setConst rWork (min qP P) oDetJoin]
    | some (.branchOdd r qE qO) =>
      [.branchOdd (sim r.1) (off + 1) (off + 2),
       .setConst rWork (min qE P) oDetJoin,
       .setConst rWork (min qO P) oDetJoin]
    | some (.setConst d v q) =>
      [.setConst (sim d.1) v (off + 1), .setConst rWork (min q P) oDetJoin]
    | some (.copy d s q) =>
      [.copy (sim d.1) (sim s.1) (off + 1), .setConst rWork (min q P) oDetJoin]
    | some (.loadLen d q) =>
      [.loadLen (sim d.1) (off + 1), .setConst rWork (min q P) oDetJoin]
    | some (.shlBit d b q) =>
      [.shlBit (sim d.1) b (off + 1), .setConst rWork (min q P) oDetJoin]
    | some (.shr d q) =>
      [.shr (sim d.1) (off + 1), .setConst rWork (min q P) oDetJoin]
    | some (.inc d q) =>
      [.inc (sim d.1) (off + 1), .setConst rWork (min q P) oDetJoin]
    | some (.dec d q) =>
      [.dec (sim d.1) (off + 1), .setConst rWork (min q P) oDetJoin]

/-- Exact length `8` of each `dpStepArm` block. -/
theorem dpStepArm_length (M : RuzzoATM) (R_H : Nat) (hR : 27 + M.numRegs ≤ R_H)
    (hR_pos : 0 < M.numRegs) (oShift oE oU oD pc off : Nat) :
    (dpStepArm M R_H hR hR_pos oShift oE oU oD pc off).length = 8 := by
  unfold dpStepArm; apply padDet8_length
  cases M.prog[pc]? with
  | none => simp
  | some ins => cases ins <;> simp

@[simp] private theorem dp_addLoopBlock_length {R : Nat} (dst src tmp : Fin R) (off qDone : Nat) :
    (addLoopBlock dst src tmp off qDone).length = 4 := rfl

@[simp] private theorem dp_shlLoopBlock_length {R : Nat} (dst cnt tmp : Fin R) (off qDone : Nat) :
    (shlLoopBlock dst cnt tmp off qDone).length = 4 := rfl

@[simp] private theorem dp_cmpLtBlock_length {R : Nat} (r₁ r₂ tmp₁ tmp₂ flag : Fin R) (off qLt qGe : Nat) :
    (cmpLtBlock r₁ r₂ tmp₁ tmp₂ flag off qLt qGe).length = 13 := rfl

private theorem dp_bitWidth_le_max_one (k : Nat) : bitWidth k ≤ max 1 k := by
  have hk : k < 2 ^ max 1 k := by
    cases k with
    | zero => decide
    | succ k =>
      have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      rwa [show max 1 (k + 1) = k + 1 by omega]
  exact bitWidth_le_of_lt_two_pow (by omega) hk

private def dpNoAccBool {R : Nat} : Instr R → Bool
  | .branchExist _ _ | .branchUniv _ _ | .checkInputBit _ _ _ | .accept | .reject => false
  | _ => true

private theorem dp_noAcc_of_bool {R : Nat} {ins : Instr R} (h : dpNoAccBool ins = true) :
    (∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁) ∧
    (∀ idx isExp oob, ins ≠ .checkInputBit idx isExp oob) ∧ ins ≠ .accept ∧ ins ≠ .reject := by
  cases ins <;> simp [dpNoAccBool] at h ⊢

/-- Lift boolean `l.all dpNoAccBool = true` to universal `NoAccRej`. -/
theorem dp_allNoAcc_of_all {R : Nat} {l : List (Instr R)} (h : l.all dpNoAccBool = true) :
    ∀ ins ∈ l, (∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁) ∧
      (∀ idx isExp oob, ins ≠ .checkInputBit idx isExp oob) ∧ ins ≠ .accept ∧ ins ≠ .reject :=
  fun _ hm => dp_noAcc_of_bool (List.all_eq_true.mp h _ hm)

/-- Every instruction in `addMultChain` satisfies `NoAccRej`. -/
theorem dp_addMultChain_noAcc {R : Nat} (dst src tmp : Fin R) (c off : Nat) :
    ∀ ins ∈ addMultChain dst src tmp c off,
      (∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁) ∧
      (∀ idx isExp oob, ins ≠ .checkInputBit idx isExp oob) ∧ ins ≠ .accept ∧ ins ≠ .reject := by
  induction c generalizing off with
  | zero => intro _ h; cases h
  | succ c ih =>
    intro ins h
    rcases List.mem_append.mp h with ha | hb
    · exact dp_allNoAcc_of_all (by simp [addLoopBlock, dpNoAccBool]) ins ha
    · exact ih (off + 4) ins hb

/-- Record bundling all code blocks assembled into `dpDetMachine`. -/
structure DPBlocks (R_H : Nat) where
  bBoot : List (DetWordInstr R_H)
  bStartSpace : List (DetWordInstr R_H)
  bStartLayer : List (DetWordInstr R_H)
  bCell : List (DetWordInstr R_H)
  bCheckDone : List (DetWordInstr R_H)
  bShift : List (DetWordInstr R_H)
  bBranch : List (DetWordInstr R_H)
  bDetJoin : List (DetWordInstr R_H)
  bTab : List (DetWordInstr R_H)

/-- Construct all deterministic DP simulation blocks for `M`. -/
def mkDPBlocks (M : RuzzoATM) (hR_pos : 0 < M.numRegs) : DPBlocks (27 + M.numRegs) :=
  let R := M.numRegs; let P := M.prog.length; let R_H := 27 + R
  let hR : 27 + R ≤ R_H := le_refl _
  let rS : Fin R_H := ⟨0, by omega⟩; let rPow : Fin R_H := ⟨1, by omega⟩
  let rN : Fin R_H := ⟨2, by omega⟩; let rEval : Fin R_H := ⟨3, by omega⟩
  let rHalt : Fin R_H := ⟨4, by omega⟩; let rInSp : Fin R_H := ⟨5, by omega⟩
  let rNextE : Fin R_H := ⟨6, by omega⟩; let rNextH : Fin R_H := ⟨7, by omega⟩
  let rNextI : Fin R_H := ⟨8, by omega⟩; let rPack : Fin R_H := ⟨9, by omega⟩
  let rPC : Fin R_H := ⟨10, by omega⟩; let rNonZero : Fin R_H := ⟨11, by omega⟩
  let rTmp1 : Fin R_H := ⟨12, by omega⟩; let rTmp2 : Fin R_H := ⟨13, by omega⟩
  let rCnt : Fin R_H := ⟨14, by omega⟩; let rWork : Fin R_H := ⟨15, by omega⟩
  let rBitE : Fin R_H := ⟨16, by omega⟩; let rBitH : Fin R_H := ⟨17, by omega⟩
  let rBitI : Fin R_H := ⟨18, by omega⟩; let rIdx : Fin R_H := ⟨19, by omega⟩
  let rPass : Fin R_H := ⟨20, by omega⟩; let rIsU : Fin R_H := ⟨21, by omega⟩
  let rSaveQ1 : Fin R_H := ⟨22, by omega⟩; let rSaveE : Fin R_H := ⟨23, by omega⟩
  let rSaveH : Fin R_H := ⟨24, by omega⟩; let rSaveI : Fin R_H := ⟨25, by omega⟩
  let sim := dpSimReg R R_H hR hR_pos
  let oStartSpace := 4; let oStartLayer := oStartSpace + 8
  let oPackLoop := oStartLayer + 4; let oPCLoop := oStartLayer + 7
  let oCell := oStartLayer + 10; let oCheckDone := oCell + 16 * R + 2 * P + 4
  let oShift := oCheckDone + 18 + 4 * P; let oExistJoin := oShift + 9
  let oUnivJoin := oExistJoin + 1; let oBranchStart := oUnivJoin + 1
  let oReadQ := oBranchStart + 4; let oReadOob := oReadQ + 14
  let oReadInBounds := oReadOob + 5; let oAfterReadQ := oReadInBounds + 25 + 4 * P
  let oComb := oAfterReadQ + 7; let oDetJoin := oComb + 12
  let oDetInSp := oDetJoin + 6 * R; let oDetGeP := oDetInSp + 14
  let oDetLtP := oDetGeP + 5; let oDetOob := oDetLtP + 27 + 15 * R + 4 * P
  let oTab := oDetOob + 4
  let cw := Instr.toDetWord (R := R_H) 0 0
  { bBoot := [.setConst rS 0 1, .setConst rPow 1 2, .setConst rN P 3, .goto oStartSpace]
    bStartSpace := [.setConst rEval 0 (oStartSpace + 1), .setConst rHalt 0 (oStartSpace + 2),
       .setConst rNonZero 0 (oStartSpace + 3), .setConst rInSp 0 (oStartSpace + 4)] ++
      (fillOnesBlock rInSp rN rCnt (oStartSpace + 4) oStartLayer).map cw
    bStartLayer := [.setConst rNextE 0 (oStartLayer + 1), .setConst rNextH 0 (oStartLayer + 2),
       .setConst rNextI 0 (oStartLayer + 3), .copy rPack rPow oPackLoop,
       .branchZero rPack oCheckDone (oStartLayer + 5), .dec rPack (oStartLayer + 6),
       .setConst rPC P oPCLoop, .branchZero rPC oPackLoop (oStartLayer + 8),
       .dec rPC (oStartLayer + 9), .goto oCell]
    bCell := (zeroRegsChain sim 0 R oCell).map cw ++
      [.copy rWork rPack (oCell + R + 1), .copy rCnt rS (oCell + R + 2)] ++
      (unpackRegsChain rWork rCnt rTmp1 rTmp2 sim 0 R (oCell + R + 2)).map cw ++
      [.copy rTmp1 rPC (oCell + 16 * R + 3)] ++
      (pcDispChain rTmp1 8 P (oCell + 16 * R + 3) oTab (oCheckDone + 8)).map cw
    bCheckDone := [.copy rEval rNextE (oCheckDone + 1), .copy rHalt rNextH (oCheckDone + 2),
       .copy rInSp rNextI (oCheckDone + 3), .branchOdd rInSp (oCheckDone + 10) (oCheckDone + 4),
       .branchOdd rHalt (oCheckDone + 7) (oCheckDone + 5),
       .branchOdd rEval (oCheckDone + 8) (oCheckDone + 9),
       .goto oStartLayer, .setConst rNonZero 1 oStartLayer, .reject, .accept,
       .inc rS (oCheckDone + 11), .setConst rCnt R (oCheckDone + 12)] ++
      (shlLoopBlock rPow rCnt rTmp1 (oCheckDone + 12) (oCheckDone + 16)).map cw ++
      [.setConst rN 0 (oCheckDone + 17)] ++
      (addMultChain rN rPow rTmp1 P (oCheckDone + 17)).map cw ++ [.goto oStartSpace]
    bShift := [.branchOdd rBitE (oShift + 1) (oShift + 2), .shlBit rNextE false (oShift + 3),
       .shlBit rNextE true (oShift + 3), .branchOdd rBitH (oShift + 4) (oShift + 5),
       .shlBit rNextH false (oShift + 6), .shlBit rNextH true (oShift + 6),
       .branchOdd rBitI (oShift + 7) (oShift + 8), .shlBit rNextI false oPCLoop,
       .shlBit rNextI true oPCLoop]
    bBranch := [.setConst rIsU 0 oBranchStart, .setConst rIsU 1 oBranchStart,
       .setConst rPass 0 (oBranchStart + 1), .copy rSaveQ1 rTmp2 (oBranchStart + 2),
       .copy rWork rTmp1 (oBranchStart + 3), .goto oReadQ,
       .setConst rTmp1 P (oReadQ + 1)] ++
      (cmpLtBlock rWork rTmp1 rTmp2 rCnt rIdx (oReadQ + 1) oReadInBounds oReadOob).map cw ++
      [.setConst rBitE 0 (oReadOob + 1), .setConst rBitI 1 (oReadOob + 2),
       .branchZero rNonZero (oReadOob + 3) (oReadOob + 4),
       .setConst rBitH 0 oAfterReadQ, .setConst rBitH 1 oAfterReadQ,
       .copy rIdx rWork (oReadInBounds + 1)] ++
      (addMultChain rIdx rPack rTmp2 P (oReadInBounds + 1)).map cw ++
      (readBitBlock rEval rIdx rTmp1 rCnt rBitE (oReadInBounds + 4 * P + 1)
        (oReadInBounds + 4 * P + 9)).map cw ++
      (readBitBlock rHalt rIdx rTmp1 rCnt rBitH (oReadInBounds + 4 * P + 9)
        (oReadInBounds + 4 * P + 17)).map cw ++
      (readBitBlock rInSp rIdx rTmp1 rCnt rBitI (oReadInBounds + 4 * P + 17)
        oAfterReadQ).map cw ++
      [.branchZero rPass (oAfterReadQ + 1) oComb, .setConst rPass 1 (oAfterReadQ + 2),
       .copy rSaveE rBitE (oAfterReadQ + 3), .copy rSaveH rBitH (oAfterReadQ + 4),
       .copy rSaveI rBitI (oAfterReadQ + 5), .copy rWork rSaveQ1 (oAfterReadQ + 6),
       .goto oReadQ,
       .branchZero rSaveI (oComb + 1) (oComb + 2), .setConst rBitI 0 (oComb + 2),
       .branchZero rSaveH (oComb + 3) (oComb + 4), .setConst rBitH 0 (oComb + 4),
       .branchZero rIsU (oComb + 5) (oComb + 8),
       .branchZero rSaveE oShift (oComb + 6), .setConst rBitE 1 oShift, .goto oShift,
       .branchZero rSaveE (oComb + 9) oShift, .setConst rBitE 0 oShift, .goto oShift,
       .goto oShift]
    bDetJoin := (checkRegsPow2Chain rS rTmp1 rCnt sim 0 R oDetJoin oDetOob).map cw ++
      [.setConst rTmp1 P (oDetInSp + 1)] ++
      (cmpLtBlock rWork rTmp1 rTmp2 rCnt rIdx (oDetInSp + 1) oDetLtP oDetGeP).map cw ++
      [.setConst rBitE 0 (oDetGeP + 1), .setConst rBitI 1 (oDetGeP + 2),
       .branchZero rNonZero (oDetGeP + 3) (oDetGeP + 4),
       .setConst rBitH 0 oShift, .setConst rBitH 1 oShift,
       .setConst rTmp1 0 (oDetLtP + 1), .copy rCnt rS (oDetLtP + 2)] ++
      (packRegsChain rTmp1 rCnt rTmp2 rIdx sim 0 R (oDetLtP + 2)).map cw ++
      [.copy rIdx rWork (oDetLtP + 15 * R + 3)] ++
      (addMultChain rIdx rTmp1 rTmp2 P (oDetLtP + 15 * R + 3)).map cw ++
      (readBitBlock rEval rIdx rTmp1 rCnt rBitE (oDetLtP + 15 * R + 4 * P + 3)
        (oDetLtP + 15 * R + 4 * P + 11)).map cw ++
      (readBitBlock rHalt rIdx rTmp1 rCnt rBitH (oDetLtP + 15 * R + 4 * P + 11)
        (oDetLtP + 15 * R + 4 * P + 19)).map cw ++
      (readBitBlock rInSp rIdx rTmp1 rCnt rBitI (oDetLtP + 15 * R + 4 * P + 19) oShift).map cw ++
      [.setConst rBitE 0 (oDetOob + 1), .setConst rBitH 0 (oDetOob + 2),
       .setConst rBitI 0 (oDetOob + 3), .goto oShift]
    bTab := dpBuildArmTable (dpStepArm M R_H hR hR_pos oShift oExistJoin oUnivJoin oDetJoin) 0 P oTab }

/-- Exact length `4` of `(mkDPBlocks M hR).bBoot`. -/
theorem dp_bBoot_length (M : RuzzoATM) (hR : 0 < M.numRegs) :
    (mkDPBlocks M hR).bBoot.length = 4 := rfl

/-- Exact length of `(mkDPBlocks M hR).bStartSpace`. -/
theorem dp_bStartSpace_length (M : RuzzoATM) (hR : 0 < M.numRegs) :
    (mkDPBlocks M hR).bStartSpace.length = 8 := by simp [mkDPBlocks]

/-- Exact length of `(mkDPBlocks M hR).bStartLayer`. -/
theorem dp_bStartLayer_length (M : RuzzoATM) (hR : 0 < M.numRegs) :
    (mkDPBlocks M hR).bStartLayer.length = 10 := rfl

/-- Exact length of `(mkDPBlocks M hR).bCell`. -/
theorem dp_bCell_length (M : RuzzoATM) (hR : 0 < M.numRegs) :
    (mkDPBlocks M hR).bCell.length = 16 * M.numRegs + 2 * M.prog.length + 4 := by
  simp [mkDPBlocks]; ring

/-- Exact length of `(mkDPBlocks M hR).bCheckDone`. -/
theorem dp_bCheckDone_length (M : RuzzoATM) (hR : 0 < M.numRegs) :
    (mkDPBlocks M hR).bCheckDone.length = 18 + 4 * M.prog.length := by
  simp [mkDPBlocks]; ring

/-- Exact length `9` of `(mkDPBlocks M hR).bShift`. -/
theorem dp_bShift_length (M : RuzzoATM) (hR : 0 < M.numRegs) :
    (mkDPBlocks M hR).bShift.length = 9 := rfl

/-- Exact length of `(mkDPBlocks M hR).bBranch`. -/
theorem dp_bBranch_length (M : RuzzoATM) (hR : 0 < M.numRegs) :
    (mkDPBlocks M hR).bBranch.length = 69 + 4 * M.prog.length := by
  simp [mkDPBlocks]; ring

/-- Exact length of `(mkDPBlocks M hR).bDetJoin`. -/
theorem dp_bDetJoin_length (M : RuzzoATM) (hR : 0 < M.numRegs) :
    (mkDPBlocks M hR).bDetJoin.length = 50 + 21 * M.numRegs + 4 * M.prog.length := by
  simp [mkDPBlocks]; ring

/-- Deterministic dynamic-programming `DetWordMachine` simulating `M` in `ATISP(T, S)`. -/
def dpDetMachine (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (_hP_pos : 0 < M.prog.length) :
    DetWordMachine :=
  ⟨27 + M.numRegs,
    let B := mkDPBlocks M hR_pos
    B.bBoot ++ (B.bStartSpace ++ (B.bStartLayer ++ (B.bCell ++
      (B.bCheckDone ++ (B.bShift ++ (B.bBranch ++ (B.bDetJoin ++ B.bTab)))))))⟩

/-- Left-append projection for `dpDetHasBlock`. -/
theorem dpDet_append_left {M : RuzzoATM} {hR : 0 < M.numRegs} {hP : 0 < M.prog.length}
    {off : Nat} {a b : List (DetWordInstr (27 + M.numRegs))}
    (h : dpDetHasBlock (dpDetMachine M hR hP) off (a ++ b)) :
    dpDetHasBlock (dpDetMachine M hR hP) off a :=
  dpDetHasBlock.append_left h

/-- Right-append projection for `dpDetHasBlock`. -/
theorem dpDet_append_right {M : RuzzoATM} {hR : 0 < M.numRegs} {hP : 0 < M.prog.length}
    {off off' : Nat} {a b : List (DetWordInstr (27 + M.numRegs))}
    (h : dpDetHasBlock (dpDetMachine M hR hP) off (a ++ b)) (heq : off + a.length = off') :
    dpDetHasBlock (dpDetMachine M hR hP) off' b :=
  heq ▸ dpDetHasBlock.append_right h

/-- Convert a translated `RuzzoATM` block into a shadow `HasBlock` certificate. -/
theorem dpShadow {M : RuzzoATM} {hR : 0 < M.numRegs} {hP : 0 < M.prog.length} {off : Nat}
    (blk : List (Instr (27 + M.numRegs)))
    (h : dpDetHasBlock (dpDetMachine M hR hP) off (blk.map (Instr.toDetWord 0 0)))
    (hnd : ∀ ins ∈ blk, (∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁) ∧
      (∀ idx isExp oob, ins ≠ .checkInputBit idx isExp oob) ∧ ins ≠ .accept ∧ ins ≠ .reject) :
    HasBlock (dpDetMachine M hR hP).toShadowATM off blk := by
  intro i hi
  have hi' : i < (blk.map (Instr.toDetWord (R := 27 + M.numRegs) 0 0)).length := by
    rw [List.length_map]; exact hi
  have h1 := h i hi'
  erw [List.getElem_map] at h1
  change (dpDetMachine M hR hP).toShadowATM.prog[off + i]? = some (blk[i]'hi)
  unfold DetWordMachine.toShadowATM
  dsimp only
  rw [List.getElem?_map, h1, Option.map_some]
  have hm := hnd (blk[i]'hi) (List.getElem_mem hi)
  have hok : ∀ (ins : Instr (27 + M.numRegs)),
      (∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) → (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁) →
      (∀ idx isExp oob, ins ≠ .checkInputBit idx isExp oob) →
      ins ≠ .accept → ins ≠ .reject →
      DetWordInstr.toRuzzo (Instr.toDetWord 0 0 ins) = ins := by
    intro ins h1 h2 h3 h4 h5
    cases ins <;> first
      | exact False.elim (h4 rfl) | exact False.elim (h5 rfl)
      | exact False.elim (h1 _ _ rfl) | exact False.elim (h2 _ _ rfl)
      | exact False.elim (h3 _ _ _ rfl) | rfl
  exact congrArg some (hok _ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2)

/-- Extract the `j`-th stride-8 dispatch arm from `dpBuildArmTable`. -/
theorem dpBuildArmTable_dp {M : RuzzoATM} {hR : 0 < M.numRegs} {hP : 0 < M.prog.length}
    (arm : Nat → Nat → List (DetWordInstr (27 + M.numRegs)))
    (hlen : ∀ pc off, (arm pc off).length = 8) (k s off i : Nat) (hi : i < k)
    (h : dpDetHasBlock (dpDetMachine M hR hP) off (dpBuildArmTable arm s k off)) :
    dpDetHasBlock (dpDetMachine M hR hP) (off + 8 * i) (arm (s + i) (off + 8 * i)) := by
  induction i generalizing s k off with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => dsimp only [dpBuildArmTable] at h; simpa using dpDet_append_left h
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k' =>
      dsimp only [dpBuildArmTable] at h
      have hres := ih k' (s + 1) (off + 8) (by omega) (dpDet_append_right h (by rw [hlen]))
      have ha1 : s + 1 + i = s + (i + 1) := by omega
      have ha2 : off + 8 + 8 * i = off + 8 * (i + 1) := by omega
      rwa [ha1, ha2] at hres

/-- Bit-vector invariant asserting bits `0..N-1` of `val` match `f` with zero upper bits. -/
def BitsMatch (val N : Nat) (f : Nat → Bool) : Prop :=
  val < 2 ^ N ∧ ∀ i < N, (val / 2 ^ i) % 2 = (f i).toNat

/-- `0` encodes the all-`false` bit-vector of length `N`. -/
theorem bitsMatch_zero (N : Nat) : BitsMatch 0 N (fun _ => false) :=
  ⟨Nat.two_pow_pos N, fun i _ => by simp⟩

/-- `2 ^ N - 1` encodes the all-`true` bit-vector of length `N`. -/
theorem bitsMatch_allOnes (N : Nat) : BitsMatch (2 ^ N - 1) N (fun _ => true) := by
  refine ⟨by have := Nat.two_pow_pos N; omega, ?_⟩
  intro i hi
  induction N generalizing i with
  | zero => omega
  | succ N ih =>
    have hpow : 2 ^ (N + 1) - 1 = 1 + 2 * (2 ^ N - 1) := by
      have := Nat.two_pow_pos N; rw [Nat.pow_succ]; omega
    cases i with
    | zero => simp [hpow]
    | succ i =>
      have hdiv : (1 + 2 * (2 ^ N - 1)) / 2 = 2 ^ N - 1 := by omega
      have hp : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, hp, ← Nat.div_div_eq_div_mul, hdiv]
      exact ih i (by omega)

/-- Shifting one new bit into an accumulator extends `BitsMatch` in reverse scan order. -/
theorem bitsMatch_shift_rev {N k : Nat} (hk : k + 1 ≤ N) (f : Nat → Bool) (acc : Nat)
    (hacc : BitsMatch acc k (fun i => f (N - k + i))) :
    BitsMatch (2 * acc + (f (N - (k + 1))).toNat) (k + 1) (fun i => f (N - (k + 1) + i)) := by
  have hb : (f (N - (k + 1))).toNat < 2 := by cases f _ <;> decide
  refine ⟨by rw [Nat.pow_succ]; have := hacc.1; omega, ?_⟩
  intro i hi
  cases i with
  | zero => simp; omega
  | succ i =>
    have hdiv : (2 * acc + (f (N - (k + 1))).toNat) / 2 = acc := by omega
    have hp : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp, ← Nat.div_div_eq_div_mul, hdiv, hacc.2 i (by omega)]
    exact congrArg (fun z => (f z).toNat) (by omega)

/-- Decode configuration index `idx` into `(pc, regs)` for space bound `s`. -/
def dpCfgOf (R s idx P : Nat) : Cfg R :=
  (idx % P, fun j : Fin R => unpackReg s (idx / P) j.1)

/-- Deterministic single-step successor `(pc', regs')` for non-branching `RuzzoATM` instructions. -/
def dpDetNext (M : RuzzoATM) (n : Nat) (pc : Nat) (regs : Fin M.numRegs → Nat) :
    Nat × (Fin M.numRegs → Nat) :=
  match M.prog[pc]? with
  | some (.goto q) => (q, regs)
  | some (.branchZero r qZ qP) => (if regs r == 0 then qZ else qP, regs)
  | some (.branchOdd r qE qO) => (if regs r % 2 == 1 then qO else qE, regs)
  | some (.setConst d v q) => (q, updateReg regs d v)
  | some (.copy d s q) => (q, updateReg regs d (regs s))
  | some (.loadLen d q) => (q, updateReg regs d n)
  | some (.shlBit d b q) => (q, updateReg regs d (2 * regs d + b.toNat))
  | some (.shr d q) => (q, updateReg regs d (regs d / 2))
  | some (.inc d q) => (q, updateReg regs d (regs d + 1))
  | some (.dec d q) => (q, updateReg regs d (regs d - 1))
  | _ => (M.prog.length, regs)

/-- Pure DP table `(eval, halts, inSpace)` for `M` on `x` at space `s`, fuel `t`, index `idx`. -/
def dpBits (M : RuzzoATM) (x : Word) (s : Nat) : Nat → Nat → Bool × Bool × Bool
  | 0, _ => (false, false, true)
  | t + 1, idx =>
    let P := M.prog.length
    let pc := idx % P
    let pack := idx / P
    let sRegs : Fin M.numRegs → Nat := fun j => unpackReg s pack j.1
    match M.prog[pc]? with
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
        if pc' < P then dpBits M x s t (packRegs s regs' * P + pc')
        else (false, decide (t ≠ 0), true)
      else (false, false, false)

/-- `dpBits` satisfies `M.SpaceBoundedRun` iff its third bit is `true`. -/
theorem dpBits_inSpace_aux (M : RuzzoATM) (hP : 0 < M.prog.length) (x : Word) (s t idx : Nat)
    (hidx : idx < M.prog.length * 2 ^ (M.numRegs * s)) :
    (dpBits M x s t idx).2.2 = true ↔ M.SpaceBoundedRun x s t (dpCfgOf M.numRegs s idx M.prog.length) := by
  induction t generalizing idx with
  | zero =>
    unfold dpBits RuzzoATM.SpaceBoundedRun dpCfgOf Cfg.InSpace
    refine ⟨fun _ j => Nat.mod_lt _ (Nat.two_pow_pos s), fun _ => rfl⟩
  | succ t ih =>
    have hdiv : idx / M.prog.length < 2 ^ (M.numRegs * s) := by
      rw [Nat.div_lt_iff_lt_mul hP, Nat.mul_comm]; exact hidx
    have hsp0 : Cfg.InSpace s (dpCfgOf M.numRegs s idx M.prog.length) := fun j => by
      dsimp only [dpCfgOf, unpackReg]; exact Nat.mod_lt _ (Nat.two_pow_pos s)
    have hsp0' : Cfg.InSpace s (idx % M.prog.length,
        fun j : Fin M.numRegs => unpackReg s (idx / M.prog.length) j.1) := hsp0
    have hnone_sp : ∀ (q : Nat) (rq : Fin M.numRegs → Nat), M.prog.length ≤ q → Cfg.InSpace s (q, rq) →
        ((false, decide (t ≠ 0), true).2.2 = true ↔ M.SpaceBoundedRun x s (t + 1) (q, rq)) := by
      intro q rq hq hsr
      unfold RuzzoATM.SpaceBoundedRun RuzzoATM.stepNext
      rw [List.getElem?_eq_none hq]; simp [hsr]
    unfold dpBits RuzzoATM.SpaceBoundedRun RuzzoATM.stepNext
    dsimp only [dpCfgOf]
    cases hg : M.prog[idx % M.prog.length]? with
    | none => exact ⟨fun _ => ⟨hsp0, trivial⟩, fun _ => rfl⟩
    | some ins =>
      have hbranch : ∀ (q₀ q₁ : Nat),
          ((let b₀ := if q₀ < M.prog.length then dpBits M x s t (idx / M.prog.length * M.prog.length + q₀)
              else (false, decide (t ≠ 0), true)
            let b₁ := if q₁ < M.prog.length then dpBits M x s t (idx / M.prog.length * M.prog.length + q₁)
              else (false, decide (t ≠ 0), true)
            b₀.2.2 && b₁.2.2) = true ↔
            M.SpaceBoundedRun x s t (q₀, fun j => unpackReg s (idx / M.prog.length) j.1) ∧
            M.SpaceBoundedRun x s t (q₁, fun j => unpackReg s (idx / M.prog.length) j.1)) := by
        intro q₀ q₁
        have hchild : ∀ q,
            ((if q < M.prog.length then dpBits M x s t (idx / M.prog.length * M.prog.length + q)
              else (false, decide (t ≠ 0), true)).2.2 = true ↔
              M.SpaceBoundedRun x s t (q, fun j => unpackReg s (idx / M.prog.length) j.1)) := by
          intro q; by_cases hq : q < M.prog.length
          · have hlt : idx / M.prog.length * M.prog.length + q < M.prog.length * 2 ^ (M.numRegs * s) := by
              nlinarith
            have hc := ih (idx / M.prog.length * M.prog.length + q) hlt
            have hmod : (idx / M.prog.length * M.prog.length + q) % M.prog.length = q := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
            have hdiv' : (idx / M.prog.length * M.prog.length + q) / M.prog.length = idx / M.prog.length := by
              rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hq, Nat.add_zero]
            simpa [hq, dpCfgOf, hmod, hdiv'] using hc
          · simp only [hq, ↓reduceIte]
            cases t with
            | zero =>
              simp only [RuzzoATM.SpaceBoundedRun]
              exact ⟨fun _ j => Nat.mod_lt _ (Nat.two_pow_pos s), fun _ => trivial⟩
            | succ t' =>
              simp only [RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, List.getElem?_eq_none (Nat.le_of_not_lt hq)]
              exact ⟨fun _ => ⟨fun j => Nat.mod_lt _ (Nat.two_pow_pos s), trivial⟩, fun _ => trivial⟩
        rw [Bool.and_eq_true, hchild q₀, hchild q₁]
      have hdet : ∀ pc' (regs' : Fin M.numRegs → Nat),
          dpDetNext M x.length (idx % M.prog.length) (fun j => unpackReg s (idx / M.prog.length) j.1) =
            (pc', regs') →
          ((if (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) then
              if pc' < M.prog.length then dpBits M x s t (packRegs s regs' * M.prog.length + pc')
              else (false, decide (t ≠ 0), true)
            else (false, false, false)).2.2 = true ↔
            Cfg.InSpace s (idx % M.prog.length, fun j : Fin M.numRegs => unpackReg s (idx / M.prog.length) j.1) ∧
            M.SpaceBoundedRun x s t (pc', regs')) := by
        intro pc' regs' _
        by_cases hall : (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) = true
        · have hsp' : Cfg.InSpace s (pc', regs') := fun j => by
            simpa using List.all_eq_true.mp hall j (List.mem_finRange j)
          simp only [hall, ↓reduceIte]
          by_cases hpc' : pc' < M.prog.length
          · have hlt : packRegs s regs' * M.prog.length + pc' < M.prog.length * 2 ^ (M.numRegs * s) := by
              have hpk := packRegs_lt s regs' hsp'; nlinarith
            have hc := ih (packRegs s regs' * M.prog.length + pc') hlt
            have hmod : (packRegs s regs' * M.prog.length + pc') % M.prog.length = pc' := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpc']
            have hdiv' : (packRegs s regs' * M.prog.length + pc') / M.prog.length = packRegs s regs' := by
              rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hpc', Nat.add_zero]
            have hreg_eq : (fun j : Fin M.numRegs => unpackReg s (packRegs s regs') j.1) = regs' :=
              funext fun j => unpackReg_packRegs s regs' hsp' j
            have hcfg_eq : dpCfgOf M.numRegs s (packRegs s regs' * M.prog.length + pc') M.prog.length =
                (pc', regs') := by
              dsimp [dpCfgOf]; rw [hmod, hdiv', hreg_eq]
            rw [hcfg_eq] at hc
            simpa [hpc', hsp0'] using hc
          · simp only [hpc', ↓reduceIte]
            cases t with
            | zero => simp [RuzzoATM.SpaceBoundedRun, hsp0', hsp']
            | succ t' =>
              simp [RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext,
                List.getElem?_eq_none (Nat.le_of_not_lt hpc'), hsp0', hsp']
        · have hnf : (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) = false := by
            cases hb : (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) <;> simp_all
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro h; cases h
          · intro ⟨_, hsb'⟩
            have hsp' : Cfg.InSpace s (pc', regs') := by cases t <;> [exact hsb'; exact hsb'.1]
            apply hall; rw [List.all_eq_true]; intro j _; simp [hsp' j]
      cases ins with
      | accept | reject | checkInputBit _ _ _ => simp [hsp0']
      | branchExist q₀ q₁ => simpa [hsp0'] using hbranch q₀ q₁
      | branchUniv q₀ q₁ => simpa [hsp0'] using hbranch q₀ q₁
      | goto _ | branchZero _ _ _ | branchOdd _ _ _ | setConst _ _ _
      | copy _ _ _ | loadLen _ _ | shlBit _ _ _ | shr _ _ | inc _ _ | dec _ _ =>
        simpa [dpDetNext, hg] using hdet _ _ (by simp [dpDetNext, hg])

/-- Exact agreement of `dpBits` with `M.eval`, `M.HaltsIn`, and `M.SpaceBoundedRun`. -/
theorem dpBits_spec (M : RuzzoATM) (hP : 0 < M.prog.length) (x : Word) (s t idx : Nat)
    (hidx : idx < M.prog.length * 2 ^ (M.numRegs * s))
    (hsb : M.SpaceBoundedRun x s t (dpCfgOf M.numRegs s idx M.prog.length)) :
    ((dpBits M x s t idx).2.1 = true ↔ M.HaltsIn x t (dpCfgOf M.numRegs s idx M.prog.length)) ∧
    (dpBits M x s t idx).1 = M.eval x t (dpCfgOf M.numRegs s idx M.prog.length) := by
  induction t generalizing idx with
  | zero => exact ⟨⟨fun h => (by cases h), fun h => False.elim h⟩, rfl⟩
  | succ t ih =>
    have hnone_eval : ∀ (q : Nat) (rq : Fin M.numRegs → Nat), M.prog.length ≤ q →
        ((false, true, true).2.1 = true ↔ M.HaltsIn x (t + 1) (q, rq)) ∧
        (false, true, true).1 = M.eval x (t + 1) (q, rq) := fun q rq hq => by
      simp [RuzzoATM.HaltsIn, RuzzoATM.eval, RuzzoATM.stepNext, List.getElem?_eq_none hq]
    have hnone_child : ∀ (q : Nat) (rq : Fin M.numRegs → Nat), M.prog.length ≤ q →
        ((false, decide (t ≠ 0), true).2.1 = true ↔ M.HaltsIn x t (q, rq)) ∧
        (false, decide (t ≠ 0), true).1 = M.eval x t (q, rq) := fun q rq hq => by
      cases t <;> simp [RuzzoATM.HaltsIn, RuzzoATM.eval, RuzzoATM.stepNext, List.getElem?_eq_none hq]
    unfold dpBits; dsimp only [dpCfgOf] at hsb ⊢
    unfold RuzzoATM.SpaceBoundedRun RuzzoATM.stepNext at hsb
    cases hg : M.prog[idx % M.prog.length]? with
    | none => exact hnone_eval (idx % M.prog.length) _ (List.getElem?_eq_none_iff.mp hg)
    | some ins =>
      rw [hg] at hsb
      have hchild : ∀ q, M.SpaceBoundedRun x s t (q, fun j => unpackReg s (idx / M.prog.length) j.1) →
          let b := if q < M.prog.length then dpBits M x s t (idx / M.prog.length * M.prog.length + q)
            else (false, decide (t ≠ 0), true)
          (b.2.1 = true ↔ M.HaltsIn x t (q, fun j => unpackReg s (idx / M.prog.length) j.1)) ∧
          b.1 = M.eval x t (q, fun j => unpackReg s (idx / M.prog.length) j.1) := by
        intro q hsq
        by_cases hq : q < M.prog.length
        · have hdiv : idx / M.prog.length < 2 ^ (M.numRegs * s) := by
            rw [Nat.div_lt_iff_lt_mul hP, Nat.mul_comm]; exact hidx
          have hlt : idx / M.prog.length * M.prog.length + q < M.prog.length * 2 ^ (M.numRegs * s) := by
            nlinarith
          have hmod : (idx / M.prog.length * M.prog.length + q) % M.prog.length = q := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
          have hdiv' : (idx / M.prog.length * M.prog.length + q) / M.prog.length = idx / M.prog.length := by
            rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hq, Nat.add_zero]
          have hsq' : M.SpaceBoundedRun x s t (dpCfgOf M.numRegs s (idx / M.prog.length * M.prog.length + q)
              M.prog.length) := by
            dsimp [dpCfgOf]; rwa [hmod, hdiv']
          have hrec := ih _ hlt hsq'
          dsimp only [dpCfgOf] at hrec; rw [hmod, hdiv'] at hrec
          simpa [hq] using hrec
        · simpa [hq] using hnone_child q _ (Nat.le_of_not_lt hq)
      have hdet : ∀ pc' (regs' : Fin M.numRegs → Nat),
          dpDetNext M x.length (idx % M.prog.length) (fun j => unpackReg s (idx / M.prog.length) j.1) =
            (pc', regs') →
          M.SpaceBoundedRun x s t (pc', regs') →
          ((if (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) then
              if pc' < M.prog.length then dpBits M x s t (packRegs s regs' * M.prog.length + pc')
              else (false, decide (t ≠ 0), true)
            else (false, false, false)).2.1 = true ↔ M.HaltsIn x t (pc', regs')) ∧
          (if (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) then
              if pc' < M.prog.length then dpBits M x s t (packRegs s regs' * M.prog.length + pc')
              else (false, decide (t ≠ 0), true)
            else (false, false, false)).1 = M.eval x t (pc', regs') := by
        intro pc' regs' _ hsb'
        have hsp' : Cfg.InSpace s (pc', regs') := by cases t <;> [exact hsb'; exact hsb'.1]
        have hall : (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) = true := by
          rw [List.all_eq_true]; intro j _; simp [hsp' j]
        simp only [hall, ↓reduceIte]
        by_cases hpc' : pc' < M.prog.length
        · have hlt : packRegs s regs' * M.prog.length + pc' < M.prog.length * 2 ^ (M.numRegs * s) := by
            have hpk := packRegs_lt s regs' hsp'; nlinarith
          have hmod : (packRegs s regs' * M.prog.length + pc') % M.prog.length = pc' := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpc']
          have hdiv' : (packRegs s regs' * M.prog.length + pc') / M.prog.length = packRegs s regs' := by
            rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hpc', Nat.add_zero]
          have hreg_eq : (fun j : Fin M.numRegs => unpackReg s (packRegs s regs') j.1) = regs' :=
            funext fun j => unpackReg_packRegs s regs' hsp' j
          have hrec := ih _ hlt (by dsimp only [dpCfgOf]; rwa [hmod, hdiv', hreg_eq])
          dsimp only [dpCfgOf] at hrec; rw [hmod, hdiv', hreg_eq] at hrec
          simpa [hpc'] using hrec
        · simpa [hpc'] using hnone_child pc' regs' (Nat.le_of_not_lt hpc')
      cases ins with
      | accept | reject | checkInputBit _ _ _ =>
        simp [RuzzoATM.HaltsIn, RuzzoATM.eval, RuzzoATM.stepNext, hg]
      | branchExist q₀ q₁ =>
        have h0 := hchild q₀ hsb.2.1; have h1 := hchild q₁ hsb.2.2
        have h0e := h0.2; have h1e := h1.2
        simp only [RuzzoATM.HaltsIn, RuzzoATM.eval, RuzzoATM.stepNext, hg]
        exact ⟨by simp only [Bool.and_eq_true]; exact and_congr h0.1 h1.1, by rw [← h0e, ← h1e]⟩
      | branchUniv q₀ q₁ =>
        have h0 := hchild q₀ hsb.2.1; have h1 := hchild q₁ hsb.2.2
        have h0e := h0.2; have h1e := h1.2
        simp only [RuzzoATM.HaltsIn, RuzzoATM.eval, RuzzoATM.stepNext, hg]
        exact ⟨by simp only [Bool.and_eq_true]; exact and_congr h0.1 h1.1, by rw [← h0e, ← h1e]⟩
      | goto _ | branchZero _ _ _ | branchOdd _ _ _ | setConst _ _ _
      | copy _ _ _ | loadLen _ _ | shlBit _ _ _ | shr _ _ | inc _ _ | dec _ _ =>
        simpa [RuzzoATM.HaltsIn, RuzzoATM.eval, RuzzoATM.stepNext, dpDetNext, hg] using
          hdet _ _ (by simp [dpDetNext, hg]) hsb.2

private theorem dp_readBitBlock_noAcc {R : Nat} (src idx copy cnt dst : Fin R) (off qDone : Nat) :
    ∀ ins' ∈ readBitBlock src idx copy cnt dst off qDone,
      (∀ q₀ q₁, ins' ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins' ≠ .branchUniv q₀ q₁) ∧
      (∀ i exp oob, ins' ≠ .checkInputBit i exp oob) ∧ ins' ≠ .accept ∧ ins' ≠ .reject :=
  dp_allNoAcc_of_all (by dsimp only [readBitBlock]; rfl)

private theorem dpDet_readQ_spec (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (hP_pos : 0 < M.prog.length)
    (x : Word) (S₀ S' oExistJoin s t q pack : Nat) (regs : Fin (27 + M.numRegs) → Nat)
    (hS'_pos : 1 ≤ S') (h1_lt : 1 < 2 ^ S')
    (hS'_pow : M.prog.length * 2 ^ (M.numRegs * S₀) < 2 ^ S') (hS'_P : M.prog.length < 2 ^ S')
    (hoEJ : oExistJoin = 53 + 16 * M.numRegs + 6 * M.prog.length)
    (hbBranch : dpDetHasBlock (dpDetMachine M hR_pos hP_pos) oExistJoin (mkDPBlocks M hR_pos).bBranch)
    (hs : s ≤ S₀) (hq : q ≤ M.prog.length) (hp : pack < 2 ^ (M.numRegs * s))
    (hrPk : regs ⟨9, by omega⟩ = pack) (hrW : regs ⟨15, by omega⟩ = q)
    (hrNZ : regs ⟨11, by omega⟩ = (if t = 0 then 0 else 1))
    (hE : BitsMatch (regs ⟨3, by omega⟩) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).1))
    (hH : BitsMatch (regs ⟨4, by omega⟩) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.1))
    (hI : BitsMatch (regs ⟨5, by omega⟩) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.2))
    (hsp : Cfg.InSpace S' (oExistJoin + 6, regs)) :
    let P := M.prog.length; let R := M.numRegs; let R_H := 27 + R
    let oAfterReadQ := oExistJoin + 50 + 4 * P
    let rTmp1 : Fin R_H := ⟨12, by omega⟩; let rTmp2 : Fin R_H := ⟨13, by omega⟩
    let rCnt : Fin R_H := ⟨14, by omega⟩; let rWork : Fin R_H := ⟨15, by omega⟩
    let rBitE : Fin R_H := ⟨16, by omega⟩; let rBitH : Fin R_H := ⟨17, by omega⟩
    let rBitI : Fin R_H := ⟨18, by omega⟩; let rIdx : Fin R_H := ⟨19, by omega⟩
    ∃ tQ ≤ 20 * (P * 2 ^ (R * s)) + 4 * P + 30, ∃ rQ : Fin R_H → Nat,
      let b := if q < P then dpBits M x s t (pack * P + q) else (false, decide (t ≠ 0), true)
      rQ rBitE = b.1.toNat ∧ rQ rBitH = b.2.1.toNat ∧ rQ rBitI = b.2.2.toNat ∧
      (∀ r, r ≠ rBitE → r ≠ rBitH → r ≠ rBitI → r ≠ rTmp1 → r ≠ rTmp2 →
        r ≠ rCnt → r ≠ rIdx → r ≠ rWork → rQ r = regs r) ∧
      Cfg.InSpace S' (oAfterReadQ, rQ) ∧
      (dpDetMachine M hR_pos hP_pos).RunsTo x S' tQ (oExistJoin + 6, regs) (oAfterReadQ, rQ) := by
  subst hoEJ
  let H := dpDetMachine M hR_pos hP_pos; let R := M.numRegs; let P := M.prog.length; let R_H := 27 + R
  let rEval : Fin R_H := ⟨3, by omega⟩; let rHalt : Fin R_H := ⟨4, by omega⟩; let rInSp : Fin R_H := ⟨5, by omega⟩
  let rPack : Fin R_H := ⟨9, by omega⟩; let rNonZero : Fin R_H := ⟨11, by omega⟩
  let rTmp1 : Fin R_H := ⟨12, by omega⟩; let rTmp2 : Fin R_H := ⟨13, by omega⟩
  let rCnt : Fin R_H := ⟨14, by omega⟩; let rWork : Fin R_H := ⟨15, by omega⟩
  let rBitE : Fin R_H := ⟨16, by omega⟩; let rBitH : Fin R_H := ⟨17, by omega⟩
  let rBitI : Fin R_H := ⟨18, by omega⟩; let rIdx : Fin R_H := ⟨19, by omega⟩
  let rPass : Fin R_H := ⟨20, by omega⟩; let rIsU : Fin R_H := ⟨21, by omega⟩
  let rSaveQ1 : Fin R_H := ⟨22, by omega⟩
  let oExistJoin := 53 + 16 * R + 6 * P; let oUnivJoin := oExistJoin + 1; let oBranchStart := oUnivJoin + 1
  let oReadQ := oBranchStart + 4; let oReadOob := oReadQ + 14; let oReadInBounds := oReadOob + 5
  let oAfterReadQ := oReadInBounds + 25 + 4 * P
  have hRQ_eq : 53 + 16 * M.numRegs + 6 * M.prog.length + 6 = oReadQ := by
    change _ = (((53 + 16 * R + 6 * P) + 1) + 1) + 4; omega
  have hARQ_eq : 53 + 16 * M.numRegs + 6 * M.prog.length + 50 + 4 * M.prog.length = oAfterReadQ := by
    change _ = ((((((53 + 16 * R + 6 * P) + 1) + 1) + 4) + 14) + 5) + 25 + 4 * P; omega
  dsimp only at hsp ⊢; rw [hRQ_eq] at hsp ⊢; rw [hARQ_eq]
  dsimp only [mkDPBlocks] at hbBranch
  have hoEJ_mk : 4 + 8 + 10 + 16 * R + 2 * P + 4 + 18 + 4 * P + 9 = oExistJoin := by
    dsimp only [oExistJoin]; omega
  rw [hoEJ_mk] at hbBranch
  have hbB7 := dpDet_append_left hbBranch; have hbB6 := dpDet_append_left hbB7
  have hbB5 := dpDet_append_left hbB6; have hbB4 := dpDet_append_left hbB5
  have hbB3 := dpDet_append_left hbB4; have hbB2 := dpDet_append_left hbB3
  have hbB1 := dpDet_append_left hbB2
  have hbCmpQ0 := dpDet_append_right (off' := oReadQ + 1) hbB2
    (by dsimp only [oExistJoin, oUnivJoin, oBranchStart, oReadQ]; simp; omega)
  have hbCmpQ' : dpDetHasBlock H (oReadQ + 1)
      ((cmpLtBlock rWork rTmp1 rTmp2 rCnt rIdx (oReadQ + 1) oReadInBounds oReadOob).map (Instr.toDetWord 0 0)) := by
    dsimp only [H]; exact dpDet_rw hbCmpQ0 rfl rfl
  have hbAddQ0 := dpDet_append_right (off' := oReadInBounds + 1) hbB4
    (by dsimp only [R, P, oExistJoin, oUnivJoin, oBranchStart, oReadQ, oReadOob, oReadInBounds]; simp)
  have hbAddQ' : dpDetHasBlock H (oReadInBounds + 1)
      ((addMultChain rIdx rPack rTmp2 P (oReadInBounds + 1)).map (Instr.toDetWord 0 0)) := by
    dsimp only [H]; exact dpDet_rw hbAddQ0 rfl rfl
  have hShadowCmpQ : HasBlock H.toShadowATM (oReadQ + 1)
      (cmpLtBlock rWork rTmp1 rTmp2 rCnt rIdx (oReadQ + 1) oReadInBounds oReadOob) :=
    dpShadow _ hbCmpQ' (dp_allNoAcc_of_all (by dsimp only [cmpLtBlock]; rfl))
  have hShadowAddQ : HasBlock H.toShadowATM (oReadInBounds + 1)
      (addMultChain rIdx rPack rTmp2 P (oReadInBounds + 1)) :=
    dpShadow _ hbAddQ' (dp_addMultChain_noAcc rIdx rPack rTmp2 P (oReadInBounds + 1))
  have hShadowReadEB : HasBlock H.toShadowATM (oReadInBounds + 4 * P + 1)
      (readBitBlock rEval rIdx rTmp1 rCnt rBitE (oReadInBounds + 4 * P + 1) (oReadInBounds + 4 * P + 9)) :=
    dpShadow _ (dpDet_append_right (off' := oReadInBounds + 4 * P + 1) hbB5
        (by dsimp only [P, oExistJoin, oUnivJoin, oBranchStart, oReadQ, oReadOob, oReadInBounds]; simp; omega))
      (dp_readBitBlock_noAcc _ _ _ _ _ _ _)
  have hShadowReadHB : HasBlock H.toShadowATM (oReadInBounds + 4 * P + 9)
      (readBitBlock rHalt rIdx rTmp1 rCnt rBitH (oReadInBounds + 4 * P + 9) (oReadInBounds + 4 * P + 17)) :=
    dpShadow _ (dpDet_append_right (off' := oReadInBounds + 4 * P + 9) hbB6
        (by dsimp only [P, oExistJoin, oUnivJoin, oBranchStart, oReadQ, oReadOob, oReadInBounds]; simp; omega))
      (dp_readBitBlock_noAcc _ _ _ _ _ _ _)
  have hShadowReadIB : HasBlock H.toShadowATM (oReadInBounds + 4 * P + 17)
      (readBitBlock rInSp rIdx rTmp1 rCnt rBitI (oReadInBounds + 4 * P + 17) oAfterReadQ) :=
    dpShadow _ (dpDet_append_right (off' := oReadInBounds + 4 * P + 17) hbB7
        (by dsimp only [P, oExistJoin, oUnivJoin, oBranchStart, oReadQ, oReadOob, oReadInBounds]; simp; omega))
      (dp_readBitBlock_noAcc _ _ _ _ _ _ _)
  let N := P * 2 ^ (R * s)
  have hN_hi : N ≤ P * 2 ^ (R * S₀) := Nat.mul_le_mul_left P
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left R hs))
  have pQ0 : H.prog[oReadQ]? = some (.setConst rTmp1 P (oReadQ + 1)) := by
    rw [show oReadQ = oExistJoin + 6 by dsimp only [oExistJoin, oUnivJoin, oBranchStart, oReadQ]]
    exact dpDet_get? hbB1 (i := 6) rfl
  let r1 := updateReg regs rTmp1 P
  have hsp1 : Cfg.InSpace S' (oReadQ + 1, r1) := dp_inSpace_update hsp hS'_P
  have sQ0 : H.RunsTo x S' 1 (oReadQ, regs) (oReadQ + 1, r1) := dpDet_single_setConst hsp pQ0
  obtain ⟨tC, v1, v2, vf, htC, hv1, hv2, hvf, sC⟩ := cmpLtBlock_spec (H := H.toShadowATM) (n := x.length)
    (Fin.ne_of_val_ne (by dsimp [rTmp2, rCnt]; omega)) (Fin.ne_of_val_ne (by dsimp [rTmp2, rIdx]; omega))
    (Fin.ne_of_val_ne (by dsimp [rCnt, rIdx]; omega)) (Fin.ne_of_val_ne (by dsimp [rWork, rTmp2]; omega))
    (Fin.ne_of_val_ne (by dsimp [rTmp1, rTmp2]; omega)) (Fin.ne_of_val_ne (by dsimp [rWork, rCnt]; omega))
    (Fin.ne_of_val_ne (by dsimp [rTmp1, rCnt]; omega)) (Fin.ne_of_val_ne (by dsimp [rWork, rIdx]; omega))
    (Fin.ne_of_val_ne (by dsimp [rTmp1, rIdx]; omega)) hShadowCmpQ r1 hsp1 hS'_pos
  have hr1W : r1 rWork = q := by
    dsimp [r1]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rWork, rTmp1]; omega)), hrW]
  have hr1T : r1 rTmp1 = P := updateReg_same _ _ _
  rw [hr1W, hr1T] at htC sC
  let r2 := updateReg (updateReg (updateReg r1 rTmp2 v1) rCnt v2) rIdx vf
  have hsp2 : Cfg.InSpace S' (if q < P then oReadInBounds else oReadOob, r2) :=
    dp_inSpace_update (dp_inSpace_update (dp_inSpace_update hsp1 hv1) hv2) hvf
  have hsC := DetWordMachine.RunsTo.ofShadow sC
  have hbw_le : max (bitWidth q) (bitWidth P) ≤ N := by
    have hbw1 : bitWidth q ≤ bitWidth P := bitWidth_mono hq
    have hbwP : bitWidth P ≤ P := by have := dp_bitWidth_le_max_one P; omega
    have hP_N : P ≤ N := Nat.le_mul_of_pos_right P (Nat.two_pow_pos _)
    omega
  by_cases hlt : q < P
  · have hltP : q < P := hlt; simp only [hltP, ↓reduceIte] at sC hsp2 hsC
    dsimp only [P] at hlt; simp only [hlt, ↓reduceIte] at ⊢
    have pIB0 : H.prog[oReadInBounds]? = some (.copy rIdx rWork (oReadInBounds + 1)) := by
      rw [show oReadInBounds = oReadOob + 5 by rfl]
      exact dpDet_get? (dpDet_append_right (off' := oReadOob) hbB3
        (by dsimp only [R, P, oExistJoin, oUnivJoin, oBranchStart, oReadQ, oReadOob]; simp)) (i := 5) rfl
    let r3 := updateReg r2 rIdx q
    have hr2W : r2 rWork = q := by
      dsimp [r2, r1]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rWork, rIdx]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rWork, rCnt]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rWork, rTmp2]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rWork, rTmp1]; omega)), hrW]
    have hsp3 : Cfg.InSpace S' (oReadInBounds + 1, r3) := dp_inSpace_update hsp2 (by omega)
    have sIB0 : H.RunsTo x S' 1 (oReadInBounds, r2) (oReadInBounds + 1, r3) := dpDet_single_copy hsp2 pIB0 hr2W
    have hidx_lt : q + P * pack < N := by
      dsimp [N]; have := Nat.mul_le_mul_left P (by dsimp only [R] at *; omega : pack + 1 ≤ 2 ^ (R * s))
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have hr3P : r3 rPack = pack := by
      dsimp [r3, r2, r1]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rPack, rIdx]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rPack, rIdx]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rPack, rCnt]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rPack, rTmp2]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rPack, rTmp1]; omega)), hrPk]
    have hr3I : r3 rIdx = q := updateReg_same _ _ _
    obtain ⟨u, hu, sMul⟩ := addMultChain_spec (H := H.toShadowATM)
      (Fin.ne_of_val_ne (by dsimp [rIdx, rTmp2]; omega)) (Fin.ne_of_val_ne (by dsimp [rIdx, rPack]; omega))
      (Fin.ne_of_val_ne (by dsimp [rPack, rTmp2]; omega)) P (oReadInBounds + 1) x.length S' r3 hShadowAddQ hsp3
      (by rw [hr3I, hr3P]; exact lt_of_lt_of_le hidx_lt (le_trans hN_hi (le_of_lt hS'_pow)))
    rw [hr3I, hr3P] at sMul
    let idx := q + P * pack
    have hidx_eq : idx = pack * P + q := by dsimp [idx]; ring
    let r4 := updateReg (updateReg r3 rTmp2 u) rIdx idx
    have hsp4 : Cfg.InSpace S' (oReadInBounds + 4 * P + 1, r4) :=
      dp_inSpace_update (dp_inSpace_update hsp3 hu) (lt_of_lt_of_le hidx_lt (le_trans hN_hi (le_of_lt hS'_pow)))
    have hsMul : H.RunsTo x S' (P * (3 * pack + 2)) (oReadInBounds + 1, r3) (oReadInBounds + 4 * P + 1, r4) := by
      have h := DetWordMachine.RunsTo.ofShadow sMul
      rwa [show oReadInBounds + 1 + 4 * P = oReadInBounds + 4 * P + 1 by omega] at h
    have hpres4 : ∀ r, r ≠ rIdx → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rCnt → r ≠ rWork → r4 r = regs r := by
      intro r h1 h2 h3 h4 h5; dsimp [r4, r3, r2, r1]
      rw [updateReg_ne _ h1, updateReg_ne _ h3, updateReg_ne _ h1, updateReg_ne _ h1, updateReg_ne _ h4,
        updateReg_ne _ h3, updateReg_ne _ h2]
    have hrb1 := DetWordMachine.RunsTo.ofShadow <| readBitBlock_spec (H := H.toShadowATM) (n := x.length)
      (Fin.ne_of_val_ne (by dsimp [rTmp1, rCnt]; omega)) (Fin.ne_of_val_ne (by dsimp [rIdx, rTmp1]; omega))
      (Fin.ne_of_val_ne (by dsimp [rTmp1, rBitE]; omega)) (Fin.ne_of_val_ne (by dsimp [rCnt, rBitE]; omega))
      hShadowReadEB r4 hsp4 hS'_pos
    have hr4I : r4 rIdx = idx := updateReg_same _ _ _
    have hr4E : r4 rEval = regs rEval := hpres4 rEval (Fin.ne_of_val_ne (by dsimp [rEval, rIdx]; omega))
      (Fin.ne_of_val_ne (by dsimp [rEval, rTmp1]; omega)) (Fin.ne_of_val_ne (by dsimp [rEval, rTmp2]; omega))
      (Fin.ne_of_val_ne (by dsimp [rEval, rCnt]; omega)) (Fin.ne_of_val_ne (by dsimp [rEval, rWork]; omega))
    rw [hr4I, hr4E] at hrb1
    let r5 := updateReg (updateReg (updateReg r4 rTmp1 (regs rEval / 2 ^ idx)) rCnt 0) rBitE
      ((regs rEval / 2 ^ idx) % 2)
    have hsp5 : Cfg.InSpace S' (oReadInBounds + 4 * P + 9, r5) :=
      dp_inSpace_update (dp_inSpace_update (dp_inSpace_update hsp4
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp rEval))) (Nat.two_pow_pos S'))
        (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h1_lt)
    have hrb2 := DetWordMachine.RunsTo.ofShadow <| readBitBlock_spec (H := H.toShadowATM) (n := x.length)
      (Fin.ne_of_val_ne (by dsimp [rTmp1, rCnt]; omega)) (Fin.ne_of_val_ne (by dsimp [rIdx, rTmp1]; omega))
      (Fin.ne_of_val_ne (by dsimp [rTmp1, rBitH]; omega)) (Fin.ne_of_val_ne (by dsimp [rCnt, rBitH]; omega))
      hShadowReadHB r5 hsp5 hS'_pos
    have hr5I : r5 rIdx = idx := by
      dsimp [r5]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rIdx, rBitE]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rIdx, rCnt]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rIdx, rTmp1]; omega)), hr4I]
    have hr5H : r5 rHalt = regs rHalt := by
      dsimp [r5]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rHalt, rBitE]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rHalt, rCnt]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rHalt, rTmp1]; omega))]
      exact hpres4 rHalt (Fin.ne_of_val_ne (by dsimp [rHalt, rIdx]; omega))
        (Fin.ne_of_val_ne (by dsimp [rHalt, rTmp1]; omega)) (Fin.ne_of_val_ne (by dsimp [rHalt, rTmp2]; omega))
        (Fin.ne_of_val_ne (by dsimp [rHalt, rCnt]; omega)) (Fin.ne_of_val_ne (by dsimp [rHalt, rWork]; omega))
    rw [hr5I, hr5H] at hrb2
    let r6 := updateReg (updateReg (updateReg r5 rTmp1 (regs rHalt / 2 ^ idx)) rCnt 0) rBitH
      ((regs rHalt / 2 ^ idx) % 2)
    have hsp6 : Cfg.InSpace S' (oReadInBounds + 4 * P + 17, r6) :=
      dp_inSpace_update (dp_inSpace_update (dp_inSpace_update hsp5
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp rHalt))) (Nat.two_pow_pos S'))
        (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h1_lt)
    have hrb3 := DetWordMachine.RunsTo.ofShadow <| readBitBlock_spec (H := H.toShadowATM) (n := x.length)
      (Fin.ne_of_val_ne (by dsimp [rTmp1, rCnt]; omega)) (Fin.ne_of_val_ne (by dsimp [rIdx, rTmp1]; omega))
      (Fin.ne_of_val_ne (by dsimp [rTmp1, rBitI]; omega)) (Fin.ne_of_val_ne (by dsimp [rCnt, rBitI]; omega))
      hShadowReadIB r6 hsp6 hS'_pos
    have hr6I : r6 rIdx = idx := by
      dsimp [r6]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rIdx, rBitH]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rIdx, rCnt]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rIdx, rTmp1]; omega)), hr5I]
    have hr6In : r6 rInSp = regs rInSp := by
      dsimp [r6, r5]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rInSp, rBitH]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rInSp, rCnt]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rInSp, rTmp1]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rInSp, rBitE]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rInSp, rCnt]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rInSp, rTmp1]; omega))]
      exact hpres4 rInSp (Fin.ne_of_val_ne (by dsimp [rInSp, rIdx]; omega))
        (Fin.ne_of_val_ne (by dsimp [rInSp, rTmp1]; omega)) (Fin.ne_of_val_ne (by dsimp [rInSp, rTmp2]; omega))
        (Fin.ne_of_val_ne (by dsimp [rInSp, rCnt]; omega)) (Fin.ne_of_val_ne (by dsimp [rInSp, rWork]; omega))
    rw [hr6I, hr6In] at hrb3
    let r7 := updateReg (updateReg (updateReg r6 rTmp1 (regs rInSp / 2 ^ idx)) rCnt 0) rBitI
      ((regs rInSp / 2 ^ idx) % 2)
    have hsp7 : Cfg.InSpace S' (oAfterReadQ, r7) :=
      dp_inSpace_update (dp_inSpace_update (dp_inSpace_update hsp6
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp rInSp))) (Nat.two_pow_pos S'))
        (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h1_lt)
    have htot := (((((sQ0.trans hsC).trans sIB0).trans hsMul).trans hrb1).trans hrb2).trans hrb3
    refine ⟨1 + tC + 1 + P * (3 * pack + 2) + (3 * idx + 5) + (3 * idx + 5) + (3 * idx + 5),
      ?_, r7, ?_, ?_, ?_, ?_, hsp7, htot⟩
    · have h3P : P * (3 * pack + 2) ≤ 3 * N + 2 * P := by
        dsimp [N]; have := Nat.mul_le_mul_left P (by dsimp only [R] at *; exact le_of_lt hp)
        rw [Nat.mul_add, show P * (3 * pack) = 3 * (P * pack) by ring]; omega
      have hidxN : idx ≤ N := le_of_lt hidx_lt
      have hNP_eq : M.prog.length * 2 ^ (M.numRegs * s) = N := rfl
      omega
    · dsimp [r7, r6, r5]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rBitI]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rCnt]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rTmp1]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rBitH]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rCnt]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rTmp1]; omega)),
        updateReg_same, ← hidx_eq]; dsimp only [R, P] at *; rw [hE.2 idx hidx_lt]
    · dsimp [r7, r6]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitH, rBitI]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitH, rCnt]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitH, rTmp1]; omega)), updateReg_same, ← hidx_eq]
      dsimp only [R, P] at *; rw [hH.2 idx hidx_lt]
    · dsimp [r7]; rw [updateReg_same, ← hidx_eq]; dsimp only [R, P] at *; rw [hI.2 idx hidx_lt]
    · intro r hrE hrH hrI h1 h2 h4 h3 h5; dsimp [r7, r6, r5]
      rw [updateReg_ne _ hrI, updateReg_ne _ h4, updateReg_ne _ h1, updateReg_ne _ hrH, updateReg_ne _ h4,
        updateReg_ne _ h1, updateReg_ne _ hrE, updateReg_ne _ h4, updateReg_ne _ h1]
      exact hpres4 r h3 h1 h2 h4 h5
  · have hltP : ¬ q < P := hlt; simp only [hltP, ↓reduceIte] at sC hsp2 hsC
    dsimp only [P] at hlt; simp only [hlt, ↓reduceIte] at ⊢
    have hbOob := dpDet_append_right (off' := oReadOob) hbB3
      (by dsimp only [R, P, oExistJoin, oUnivJoin, oBranchStart, oReadQ, oReadOob]; simp)
    have pO0 : H.prog[oReadOob]? = some (.setConst rBitE 0 (oReadOob + 1)) :=
      Nat.add_zero oReadOob ▸ dpDet_get? hbOob (i := 0) rfl
    have pO1 : H.prog[oReadOob + 1]? = some (.setConst rBitI 1 (oReadOob + 2)) := dpDet_get? hbOob (i := 1) rfl
    have pO2 : H.prog[oReadOob + 2]? = some (.branchZero rNonZero (oReadOob + 3) (oReadOob + 4)) :=
      dpDet_get? hbOob (i := 2) rfl
    have pO3 : H.prog[oReadOob + 3]? = some (.setConst rBitH 0 oAfterReadQ) := dpDet_get? hbOob (i := 3) rfl
    have pO4 : H.prog[oReadOob + 4]? = some (.setConst rBitH 1 oAfterReadQ) := dpDet_get? hbOob (i := 4) rfl
    let r3 := updateReg (updateReg r2 rBitE 0) rBitI 1
    have hsp3 : Cfg.InSpace S' (oReadOob + 2, r3) :=
      dp_inSpace_update (dp_inSpace_update hsp2 (Nat.two_pow_pos S')) h1_lt
    have hr3NZ : r3 rNonZero = (if t = 0 then 0 else 1) := by
      dsimp only [r3, r2, r1]
      rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rNonZero, rBitI]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rNonZero, rBitE]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rNonZero, rIdx]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rNonZero, rCnt]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rNonZero, rTmp2]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rNonZero, rTmp1]; omega)), hrNZ]
    have sO01 : H.RunsTo x S' 2 (oReadOob, r2) (oReadOob + 2, r3) :=
      (dpDet_single_setConst hsp2 pO0).trans
        (dpDet_single_setConst (dp_inSpace_update hsp2 (Nat.two_pow_pos S')) pO1)
    let r4 := updateReg r3 rBitH (decide (t ≠ 0)).toNat
    have hd_lt : (decide (t ≠ 0)).toNat < 2 ^ S' := Nat.lt_of_lt_of_le (Bool.toNat_lt _) h1_lt
    have hsp4 : Cfg.InSpace S' (oAfterReadQ, r4) := dp_inSpace_update hsp3 hd_lt
    have sO23 : H.RunsTo x S' 2 (oReadOob + 2, r3) (oAfterReadQ, r4) := by
      by_cases ht0 : t = 0
      · have hr4_eq : r4 = updateReg r3 rBitH 0 := by dsimp only [r4]; simp [ht0]
        rw [hr4_eq]
        exact (dpDet_single_branchZero_T hsp3 pO2 (by simp [hr3NZ, ht0])).trans
          (dpDet_single_setConst (dp_inSpace_pc hsp3) pO3)
      · have hr4_eq : r4 = updateReg r3 rBitH 1 := by dsimp only [r4]; simp [ht0]
        rw [hr4_eq]
        exact (dpDet_single_branchZero_F hsp3 pO2 (by simp [hr3NZ, ht0])).trans
          (dpDet_single_setConst (dp_inSpace_pc hsp3) pO4)
    refine ⟨1 + tC + 2 + 2, by
        have hN0 : 0 ≤ P * 2 ^ (R * s) := Nat.zero_le _; dsimp only [N, R, P] at *; omega, r4,
      by dsimp only [r4, r3]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rBitH]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rBitI]; omega)), updateReg_same]; rfl,
      by dsimp only [r4]; rw [updateReg_same],
      by dsimp only [r4, r3]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitI, rBitH]; omega)),
        updateReg_same]; rfl,
      fun r hrE hrH hrI h1 h2 h4 h3 _ => by
        dsimp only [r4, r3, r2, r1]
        rw [updateReg_ne _ hrH, updateReg_ne _ hrI, updateReg_ne _ hrE,
          updateReg_ne _ h3, updateReg_ne _ h4, updateReg_ne _ h2, updateReg_ne _ h1],
      hsp4, ((sQ0.trans hsC).trans sO01).trans sO23⟩

/-- Verified specification for the deterministic successor table-lookup block `bDetJoin`. -/
theorem dpDet_join_spec (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (hP_pos : 0 < M.prog.length)
    (x : Word) (S₀ S' oShift oDetJoin s t pc' : Nat)
    (regs' : Fin M.numRegs → Nat) (regs : Fin (27 + M.numRegs) → Nat)
    (hS'_pos : 1 ≤ S') (h1_lt : 1 < 2 ^ S')
    (hS'_pow : M.prog.length * 2 ^ (M.numRegs * S₀) < 2 ^ S') (hS'_P : M.prog.length < 2 ^ S')
    (hS'_2R : ∀ s ≤ S₀, 2 ^ (M.numRegs * s) < 2 ^ S') (hs_lt : ∀ s ≤ S₀, s < 2 ^ S')
    (hoS : oShift = 44 + 16 * M.numRegs + 6 * M.prog.length)
    (hoDJ : oDetJoin = 122 + 16 * M.numRegs + 10 * M.prog.length)
    (hbDetJ : dpDetHasBlock (dpDetMachine M hR_pos hP_pos) oDetJoin (mkDPBlocks M hR_pos).bDetJoin)
    (hs : s ≤ S₀) (hrS : regs ⟨0, by omega⟩ = s)
    (hrW : regs ⟨15, by omega⟩ = min pc' M.prog.length)
    (hrNZ : regs ⟨11, by omega⟩ = (if t = 0 then 0 else 1))
    (hrSim : ∀ j : Fin M.numRegs, regs (dpSimReg M.numRegs (27 + M.numRegs) (le_refl _) hR_pos j.1) = regs' j)
    (_hrSp' : ∀ j : Fin M.numRegs, regs' j < 2 ^ S')
    (hE : BitsMatch (regs ⟨3, by omega⟩) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).1))
    (hH : BitsMatch (regs ⟨4, by omega⟩) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.1))
    (hI : BitsMatch (regs ⟨5, by omega⟩) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.2))
    (hsp : Cfg.InSpace S' (oDetJoin, regs)) :
    let R := M.numRegs; let P := M.prog.length; let R_H := 27 + R
    let rBitE : Fin R_H := ⟨16, by omega⟩; let rBitH : Fin R_H := ⟨17, by omega⟩
    let rBitI : Fin R_H := ⟨18, by omega⟩
    ∃ tD ≤ 20 * (P * 2 ^ (R * s)) + 15 * R * s + 4 * P + 16 * R + 50, ∃ rD : Fin R_H → Nat,
      let b :=
        if (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) then
          if pc' < P then dpBits M x s t (packRegs s regs' * P + pc') else (false, decide (t ≠ 0), true)
        else (false, false, false)
      rD rBitE = b.1.toNat ∧ rD rBitH = b.2.1.toNat ∧ rD rBitI = b.2.2.toNat ∧
      (∀ r : Fin R_H, r.1 < 12 → rD r = regs r) ∧ Cfg.InSpace S' (oShift, rD) ∧
      (dpDetMachine M hR_pos hP_pos).RunsTo x S' tD (oDetJoin, regs) (oShift, rD) := by
  subst hoS hoDJ
  let H := dpDetMachine M hR_pos hP_pos; let R := M.numRegs; let P := M.prog.length; let R_H := 27 + R
  let hR : 27 + R ≤ R_H := le_refl _
  let rS : Fin R_H := ⟨0, by omega⟩; let rEval : Fin R_H := ⟨3, by omega⟩
  let rHalt : Fin R_H := ⟨4, by omega⟩; let rInSp : Fin R_H := ⟨5, by omega⟩
  let rNonZero : Fin R_H := ⟨11, by omega⟩; let rTmp1 : Fin R_H := ⟨12, by omega⟩
  let rTmp2 : Fin R_H := ⟨13, by omega⟩; let rCnt : Fin R_H := ⟨14, by omega⟩
  let rWork : Fin R_H := ⟨15, by omega⟩; let rBitE : Fin R_H := ⟨16, by omega⟩
  let rBitH : Fin R_H := ⟨17, by omega⟩; let rBitI : Fin R_H := ⟨18, by omega⟩
  let rIdx : Fin R_H := ⟨19, by omega⟩
  let sim := dpSimReg R R_H hR hR_pos
  have hsim_inj : ∀ a b, a < R → b < R → sim a = sim b → a = b := fun a b ha hb h => by
    dsimp [sim, dpSimReg] at h; simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at h; omega
  have hsim_ge27 : ∀ a, 27 ≤ (sim a).1 := fun a => by dsimp [sim, dpSimReg]; split_ifs <;> simp
  have hsim_ne : ∀ (r : Fin R_H), r.1 < 27 → ∀ a, sim a ≠ r := fun r hr a heq => by
    have := hsim_ge27 a; rw [heq] at this; omega
  have hlt12 : ∀ {r k : Fin R_H}, r.1 < 12 → 12 ≤ k.1 → r ≠ k := fun h1 h2 heq => by rw [heq] at h1; omega
  have h12_T1 : 12 ≤ rTmp1.1 := (by decide : 12 ≤ 12); have h12_T2 : 12 ≤ rTmp2.1 := (by decide : 12 ≤ 13)
  have h12_C : 12 ≤ rCnt.1 := (by decide : 12 ≤ 14); have h12_BE : 12 ≤ rBitE.1 := (by decide : 12 ≤ 16)
  have h12_BH : 12 ≤ rBitH.1 := (by decide : 12 ≤ 17); have h12_BI : 12 ≤ rBitI.1 := (by decide : 12 ≤ 18)
  have h12_I : 12 ≤ rIdx.1 := (by decide : 12 ≤ 19)
  let oShift := 44 + 16 * R + 6 * P; let oDetJoin := 122 + 16 * R + 10 * P
  let oDetInSp := oDetJoin + 6 * R; let oDetGeP := oDetInSp + 14
  let oDetLtP := oDetGeP + 5; let oDetOob := oDetLtP + 27 + 15 * R + 4 * P
  dsimp only [mkDPBlocks] at hbDetJ
  have hoSh_mk : 4 + 8 + 10 + 16 * R + 2 * P + 4 + 18 + 4 * P = oShift := by
    dsimp only [oShift]; omega
  have hoDJ_mk : oShift + 9 + 1 + 1 + 4 + 14 + 5 + 25 + 4 * P + 7 + 12 = oDetJoin := by
    dsimp only [oShift, oDetJoin]; omega
  rw [hoSh_mk, hoDJ_mk] at hbDetJ
  have hbD10 := dpDet_append_left hbDetJ; have hbD9 := dpDet_append_left hbD10
  have hbD8 := dpDet_append_left hbD9; have hbD7 := dpDet_append_left hbD8
  have hbD6 := dpDet_append_left hbD7; have hbD5 := dpDet_append_left hbD6
  have hbD4 := dpDet_append_left hbD5; have hbD3 := dpDet_append_left hbD4
  have hbD2 := dpDet_append_left hbD3; have hbD1 := dpDet_append_left hbD2
  have hbD1' : dpDetHasBlock H oDetJoin (List.map (Instr.toDetWord 0 0)
      (checkRegsPow2Chain rS rTmp1 rCnt sim 0 R oDetJoin oDetOob)) := by
    dsimp only [H]; exact dpDet_rw hbD1 rfl rfl
  have hShadowDetChk : HasBlock H.toShadowATM oDetJoin
      (checkRegsPow2Chain rS rTmp1 rCnt sim 0 R oDetJoin oDetOob) :=
    dpShadow _ hbD1' (fun ins hi => by
      have h1 := checkRegsPow2Chain_det_noInput rS rTmp1 rCnt sim 0 R oDetJoin oDetOob ins hi
      have h2 : ∀ idx k off qf ins', ins' ∈ checkRegsPow2Chain rS rTmp1 rCnt sim idx k off qf →
          ins' ≠ .accept ∧ ins' ≠ .reject := by
        intro idx k; induction k generalizing idx with
        | zero => intro _ _ _ h; cases h
        | succ k ih =>
          intro off qf _ h; rcases List.mem_append.mp h with ha | hb
          · exact (dp_allNoAcc_of_all (by dsimp only [checkLtPow2Block]; rfl) _ ha).2.2.2
          · exact ih _ _ _ _ hb
      have ha := h2 0 R oDetJoin oDetOob ins hi; exact ⟨h1.1.1, h1.1.2, h1.2, ha.1, ha.2⟩)
  have hbD3' : dpDetHasBlock H oDetJoin
      (((checkRegsPow2Chain rS rTmp1 rCnt sim 0 R oDetJoin oDetOob).map (Instr.toDetWord 0 0) ++
        [.setConst rTmp1 P (oDetInSp + 1)]) ++
        (cmpLtBlock rWork rTmp1 rTmp2 rCnt rIdx (oDetInSp + 1) oDetLtP oDetGeP).map (Instr.toDetWord 0 0)) := by
    dsimp only [H]; exact dpDet_rw hbD3 rfl rfl
  have hShadowDetCmp : HasBlock H.toShadowATM (oDetInSp + 1)
      (cmpLtBlock rWork rTmp1 rTmp2 rCnt rIdx (oDetInSp + 1) oDetLtP oDetGeP) :=
    dpShadow _ (dpDet_append_right (off' := oDetInSp + 1) hbD3'
        (by simp only [List.length_append, List.length_map, checkRegsPow2Chain_length, List.length_singleton]
            dsimp only [R, P, oDetJoin, oDetInSp]; omega))
      (dp_allNoAcc_of_all (by dsimp only [cmpLtBlock]; rfl))
  have hbD5' : dpDetHasBlock H oDetJoin
      (((((checkRegsPow2Chain rS rTmp1 rCnt sim 0 R oDetJoin oDetOob).map (Instr.toDetWord 0 0) ++
        [.setConst rTmp1 P (oDetInSp + 1)]) ++
        (cmpLtBlock rWork rTmp1 rTmp2 rCnt rIdx (oDetInSp + 1) oDetLtP oDetGeP).map (Instr.toDetWord 0 0)) ++
        [.setConst rBitE 0 (oDetGeP + 1), .setConst rBitI 1 (oDetGeP + 2),
         .branchZero rNonZero (oDetGeP + 3) (oDetGeP + 4), .setConst rBitH 0 oShift,
         .setConst rBitH 1 oShift, .setConst rTmp1 0 (oDetLtP + 1), .copy rCnt rS (oDetLtP + 2)]) ++
        (packRegsChain rTmp1 rCnt rTmp2 rIdx sim 0 R (oDetLtP + 2)).map (Instr.toDetWord 0 0)) := by
    dsimp only [H]; exact dpDet_rw hbD5 rfl rfl
  have hShadowDetPack : HasBlock H.toShadowATM (oDetLtP + 2)
      (packRegsChain rTmp1 rCnt rTmp2 rIdx sim 0 R (oDetLtP + 2)) :=
    dpShadow _ (dpDet_append_right (off' := oDetLtP + 2) hbD5'
        (by simp only [List.length_append, List.length_map, checkRegsPow2Chain_length,
              dp_cmpLtBlock_length, List.length_cons, List.length_nil]
            dsimp only [R, P, oDetJoin, oDetInSp, oDetGeP, oDetLtP]; omega))
      (fun ins hi => by
        have h1 := packRegsChain_det_noInput rTmp1 rCnt rTmp2 rIdx sim 0 R (oDetLtP + 2) ins hi
        have h2 : ∀ idx k off ins', ins' ∈ packRegsChain rTmp1 rCnt rTmp2 rIdx sim idx k off →
            ins' ≠ .accept ∧ ins' ≠ .reject := by
          intro idx k; induction k generalizing idx with
          | zero => intro _ _ h; cases h
          | succ k ih =>
            intro off _ h; rcases List.mem_append.mp h with ha | hb
            · exact ih _ _ _ ha
            · exact (dp_allNoAcc_of_all (by dsimp only [peelWordBlock, peelRevBitsBlock]; rfl) _ hb).2.2.2
        have ha := h2 0 R (oDetLtP + 2) ins hi; exact ⟨h1.1.1, h1.1.2, h1.2, ha.1, ha.2⟩)
  have hShadowDetMul : HasBlock H.toShadowATM (oDetLtP + 15 * R + 3)
      (addMultChain rIdx rTmp1 rTmp2 P (oDetLtP + 15 * R + 3)) :=
    dpShadow _ (dpDet_append_right (off' := oDetLtP + 15 * R + 3) hbD7
        (by dsimp only [R, P, oDetJoin, oDetInSp, oDetGeP, oDetLtP]; simp; omega))
      (dp_addMultChain_noAcc rIdx rTmp1 rTmp2 P (oDetLtP + 15 * R + 3))
  have hShadowDetReadE : HasBlock H.toShadowATM (oDetLtP + 15 * R + 4 * P + 3)
      (readBitBlock rEval rIdx rTmp1 rCnt rBitE (oDetLtP + 15 * R + 4 * P + 3)
        (oDetLtP + 15 * R + 4 * P + 11)) :=
    dpShadow _ (dpDet_append_right (off' := oDetLtP + 15 * R + 4 * P + 3) hbD8
        (by dsimp only [R, P, oDetJoin, oDetInSp, oDetGeP, oDetLtP]; simp; omega))
      (dp_readBitBlock_noAcc _ _ _ _ _ _ _)
  have hShadowDetReadH : HasBlock H.toShadowATM (oDetLtP + 15 * R + 4 * P + 11)
      (readBitBlock rHalt rIdx rTmp1 rCnt rBitH (oDetLtP + 15 * R + 4 * P + 11)
        (oDetLtP + 15 * R + 4 * P + 19)) :=
    dpShadow _ (dpDet_append_right (off' := oDetLtP + 15 * R + 4 * P + 11) hbD9
        (by dsimp only [R, P, oDetJoin, oDetInSp, oDetGeP, oDetLtP]; simp; omega))
      (dp_readBitBlock_noAcc _ _ _ _ _ _ _)
  have hShadowDetReadI : HasBlock H.toShadowATM (oDetLtP + 15 * R + 4 * P + 19)
      (readBitBlock rInSp rIdx rTmp1 rCnt rBitI (oDetLtP + 15 * R + 4 * P + 19) oShift) :=
    dpShadow _ (dpDet_append_right (off' := oDetLtP + 15 * R + 4 * P + 19) hbD10
        (by dsimp only [R, P, oDetJoin, oDetInSp, oDetGeP, oDetLtP]; simp; omega))
      (dp_readBitBlock_noAcc _ _ _ _ _ _ _)
  let N := P * 2 ^ (R * s)
  have hN_hi : N ≤ P * 2 ^ (R * S₀) := Nat.mul_le_mul_left P
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left R hs))
  obtain ⟨tChk, uChk, htChk, huChk, sChk⟩ := checkRegsPow2Chain_spec (H := H.toShadowATM)
    (Fin.ne_of_val_ne (by dsimp only [rS, rTmp1]; omega))
    (Fin.ne_of_val_ne (by dsimp only [rS, rCnt]; omega))
    (Fin.ne_of_val_ne (by dsimp only [rTmp1, rCnt]; omega))
    (fun a => ⟨hsim_ne rTmp1 (by dsimp only [rTmp1]; omega) a, hsim_ne rCnt (by dsimp only [rCnt]; omega) a⟩)
    R 0 oDetJoin oDetOob x.length S' regs hShadowDetChk hsp
  rw [hrS] at htChk sChk
  simp only [Nat.zero_add, R, hR_pos.ne', ↓reduceIte] at sChk
  let r1 := updateReg (updateReg regs rTmp1 uChk) rCnt 0
  have hsp1 : Cfg.InSpace S' (if ∀ j < R, regs (sim j) < 2 ^ s then oDetJoin + 6 * R else oDetOob, r1) :=
    dp_inSpace_pc (dp_inSpace_update (dp_inSpace_update hsp huChk) (Nat.two_pow_pos S'))
  have hsChk := DetWordMachine.RunsTo.ofShadow sChk
  have hiff_all : (∀ j < R, regs (sim j) < 2 ^ s) ↔
      (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) = true := by
    dsimp only [sim, R, R_H] at *; rw [List.all_eq_true]
    exact ⟨fun h j _ => by simp only [decide_eq_true_eq, ← hrSim j]; exact h j.1 j.2,
           fun h j hj => by simpa [hrSim ⟨j, hj⟩] using h ⟨j, hj⟩ (List.mem_finRange _)⟩
  dsimp only
  by_cases hAll : ∀ j < R, regs (sim j) < 2 ^ s
  · have hallT : (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) = true :=
      hiff_all.mp hAll
    have hpc_eq : (if ∀ j < R, regs (sim j) < 2 ^ s then oDetJoin + 6 * R else oDetOob) = oDetInSp := by
      dsimp only [oDetInSp]; rw [ite_eq_left_iff]; intro h; exact absurd hAll h
    rw [hpc_eq] at sChk hsp1 hsChk
    have pIS0 : H.prog[oDetInSp]? = some (.setConst rTmp1 P (oDetInSp + 1)) :=
      Nat.add_zero oDetInSp ▸ dpDet_get? (dpDet_append_right (off' := oDetInSp) hbD2
        (by dsimp only [R, P, oDetJoin, oDetInSp]; simp)) (i := 0) rfl
    let r2 := updateReg r1 rTmp1 P
    have hsp2 : Cfg.InSpace S' (oDetInSp + 1, r2) := dp_inSpace_update hsp1 hS'_P
    have sIS0 : H.RunsTo x S' 1 (oDetInSp, r1) (oDetInSp + 1, r2) := dpDet_single_setConst hsp1 pIS0
    obtain ⟨tC, v1, v2, vf, htC, hv1, hv2, hvf, sC⟩ := cmpLtBlock_spec (H := H.toShadowATM) (n := x.length)
      (Fin.ne_of_val_ne (by dsimp only [rTmp2, rCnt]; omega))
      (Fin.ne_of_val_ne (by dsimp only [rTmp2, rIdx]; omega))
      (Fin.ne_of_val_ne (by dsimp only [rCnt, rIdx]; omega))
      (Fin.ne_of_val_ne (by dsimp only [rWork, rTmp2]; omega))
      (Fin.ne_of_val_ne (by dsimp only [rTmp1, rTmp2]; omega))
      (Fin.ne_of_val_ne (by dsimp only [rWork, rCnt]; omega))
      (Fin.ne_of_val_ne (by dsimp only [rTmp1, rCnt]; omega))
      (Fin.ne_of_val_ne (by dsimp only [rWork, rIdx]; omega))
      (Fin.ne_of_val_ne (by dsimp only [rTmp1, rIdx]; omega)) hShadowDetCmp r2 hsp2 hS'_pos
    have hr2W : r2 rWork = min pc' P := by
      dsimp only [r2, r1]
      rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rWork, rTmp1]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rWork, rCnt]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rWork, rTmp1]; omega)), hrW]
    have hr2T : r2 rTmp1 = P := updateReg_same _ _ _
    rw [hr2W, hr2T] at htC sC
    let r3 := updateReg (updateReg (updateReg r2 rTmp2 v1) rCnt v2) rIdx vf
    have hsp3 : Cfg.InSpace S' (if min pc' P < P then oDetLtP else oDetGeP, r3) :=
      dp_inSpace_pc (dp_inSpace_update (dp_inSpace_update (dp_inSpace_update hsp2 hv1) hv2) hvf)
    have hsC := DetWordMachine.RunsTo.ofShadow sC
    have hpres3 : ∀ r : Fin R_H, r.1 < 12 → r3 r = regs r := fun r hr => by
      dsimp only [r3, r2, r1]
      rw [updateReg_ne _ (hlt12 hr h12_I), updateReg_ne _ (hlt12 hr h12_C),
          updateReg_ne _ (hlt12 hr h12_T2), updateReg_ne _ (hlt12 hr h12_T1),
          updateReg_ne _ (hlt12 hr h12_C), updateReg_ne _ (hlt12 hr h12_T1)]
    have hbw_le : max (bitWidth (min pc' P)) (bitWidth P) ≤ N := by
      have h1 : bitWidth (min pc' P) ≤ bitWidth P := bitWidth_mono (Nat.min_le_right _ _)
      have h2 : bitWidth P ≤ P := by have := dp_bitWidth_le_max_one P; omega
      have h3 : P ≤ N := Nat.le_mul_of_pos_right P (Nat.two_pow_pos _)
      omega
    by_cases hpc' : pc' < P
    · have hmin_lt : min pc' P < P := by omega
      have hmin_eq : min pc' P = pc' := Nat.min_eq_left (le_of_lt hpc')
      simp only [hmin_lt, ↓reduceIte] at sC hsp3 hsC
      have hbD4 := dpDet_append_right (off' := oDetGeP) hbD4
        (by dsimp only [R, oDetJoin, oDetInSp, oDetGeP]; simp; omega)
      have pLP0 : H.prog[oDetLtP]? = some (.setConst rTmp1 0 (oDetLtP + 1)) :=
        Nat.add_zero oDetLtP ▸ dpDet_get? hbD4 (i := 5) rfl
      have pLP1 : H.prog[oDetLtP + 1]? = some (.copy rCnt rS (oDetLtP + 2)) := dpDet_get? hbD4 (i := 6) rfl
      let r4 := updateReg (updateReg r3 rTmp1 0) rCnt s
      have hsp4 : Cfg.InSpace S' (oDetLtP + 2, r4) :=
        dp_inSpace_update (dp_inSpace_update hsp3 (Nat.two_pow_pos S')) (hs_lt s hs)
      have hr3S : updateReg r3 rTmp1 0 rS = s := by
        rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rS, rTmp1]; omega)),
            hpres3 rS (by dsimp [rS]; omega), hrS]
      have sLP01 : H.RunsTo x S' 2 (oDetLtP, r3) (oDetLtP + 2, r4) :=
        (dpDet_single_setConst hsp3 pLP0).trans
          (dpDet_single_copy (dp_inSpace_update hsp3 (Nat.two_pow_pos S')) pLP1 hr3S)
      have hr4_sim : ∀ j : Fin R, r4 (sim j.1) = regs' j := fun j => by
        dsimp only [r4, r3, r2, r1, R, R_H, sim] at *
        rw [updateReg_ne _ (hsim_ne rCnt (by dsimp [rCnt]; omega) j.1),
            updateReg_ne _ (hsim_ne rTmp1 (by dsimp [rTmp1]; omega) j.1),
            updateReg_ne _ (hsim_ne rIdx (by dsimp [rIdx]; omega) j.1),
            updateReg_ne _ (hsim_ne rCnt (by dsimp [rCnt]; omega) j.1),
            updateReg_ne _ (hsim_ne rTmp2 (by dsimp [rTmp2]; omega) j.1),
            updateReg_ne _ (hsim_ne rTmp1 (by dsimp [rTmp1]; omega) j.1),
            updateReg_ne _ (hsim_ne rCnt (by dsimp [rCnt]; omega) j.1),
            updateReg_ne _ (hsim_ne rTmp1 (by dsimp [rTmp1]; omega) j.1), hrSim j]
      have hr4_cnt : r4 rCnt = s := updateReg_same _ _ _
      have hr4_t1 : r4 rTmp1 = 0 := by
        dsimp only [r4]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp1, rCnt]; omega)), updateReg_same]
      obtain ⟨r5, hr5T, hr5O, hsp5, sPack⟩ := packRegsChain_spec (H := H.toShadowATM)
        (Fin.ne_of_val_ne (by dsimp [rTmp1, rTmp2]; omega)) (Fin.ne_of_val_ne (by dsimp [rTmp1, rIdx]; omega))
        (Fin.ne_of_val_ne (by dsimp [rTmp2, rIdx]; omega)) (Fin.ne_of_val_ne (by dsimp [rCnt, rTmp1]; omega))
        (Fin.ne_of_val_ne (by dsimp [rCnt, rTmp2]; omega)) (Fin.ne_of_val_ne (by dsimp [rCnt, rIdx]; omega))
        (fun a => ⟨hsim_ne rTmp1 (by dsimp [rTmp1]; omega) a, hsim_ne rCnt (by dsimp [rCnt]; omega) a,
          hsim_ne rTmp2 (by dsimp [rTmp2]; omega) a, hsim_ne rIdx (by dsimp [rIdx]; omega) a⟩)
        R 0 (oDetLtP + 2) x.length S' r4 hShadowDetPack hsp4
        (fun j => by rw [Nat.zero_add, hr4_cnt, hr4_sim j, ← hrSim j]; exact hAll j.1 j.2)
        (by rw [hr4_cnt, hr4_t1]; simpa using le_of_lt (hS'_2R s hs))
        (fun a b ha hb h => hsim_inj a b (by omega) (by omega) h)
      let r5' : Fin R_H → Nat := r5
      change r5' rTmp1 = _ at hr5T
      change ∀ (r : Fin R_H), r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rIdx → (∀ j < R, r ≠ sim (0 + j)) → r5' r = r4 r at hr5O
      change Cfg.InSpace S' (oDetLtP + 2 + 15 * R, r5') at hsp5
      rw [hr4_cnt] at hr5T sPack; rw [hr4_t1, Nat.mul_zero, Nat.add_zero] at hr5T
      have hr5T_eq : r5' rTmp1 = packRegs s regs' := by rw [hr5T]; congr 1; funext j; simpa [R] using hr4_sim j
      have hpk_lt : packRegs s regs' < 2 ^ (R * s) :=
        packRegs_lt s regs' (fun j => by rw [← hrSim j]; exact hAll j.1 j.2)
      have pCpy : H.prog[oDetLtP + 15 * R + 2]? = some (.copy rIdx rWork (oDetLtP + 15 * R + 3)) :=
        dpDet_get? (dpDet_append_right hbD6
          (by dsimp only [R, oDetJoin, oDetOob, oDetInSp, oDetGeP, oDetLtP]; simp; omega)) (i := 0) rfl
      have hr5W : r5' rWork = pc' := by
        rw [hr5O rWork (Fin.ne_of_val_ne (by dsimp [rWork, rTmp1]; omega))
              (Fin.ne_of_val_ne (by dsimp [rWork, rTmp2]; omega))
              (Fin.ne_of_val_ne (by dsimp [rWork, rIdx]; omega))
              (fun j hj => by rw [Nat.zero_add]; exact (hsim_ne rWork (by dsimp [rWork]; omega) j).symm)]
        dsimp only [r4, r3]
        rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rWork, rCnt]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rWork, rTmp1]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rWork, rIdx]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rWork, rCnt]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rWork, rTmp2]; omega)), hr2W, hmin_eq]
      have hsp5' : Cfg.InSpace S' (oDetLtP + 15 * R + 2, r5') := by
        rwa [show oDetLtP + 15 * R + 2 = oDetLtP + 2 + 15 * R by omega]
      let r6 : Fin R_H → Nat := updateReg r5' rIdx pc'
      have hsp6 : Cfg.InSpace S' (oDetLtP + 15 * R + 3, r6) := dp_inSpace_update hsp5' (lt_trans hpc' hS'_P)
      have sCpy : H.RunsTo x S' 1 (oDetLtP + 15 * R + 2, r5') (oDetLtP + 15 * R + 3, r6) :=
        dpDet_single_copy hsp5' pCpy hr5W
      have hr6I : r6 rIdx = pc' := updateReg_same _ _ _
      have hr6T : r6 rTmp1 = packRegs s regs' := by
        have hne0 : rTmp1.1 ≠ rIdx.1 := by dsimp only [rTmp1, rIdx]; omega
        exact (updateReg_ne r5' (Fin.ne_of_val_ne hne0) pc').trans hr5T_eq
      let idx' := pc' + P * packRegs s regs'
      have hidx_lt : idx' < N := by
        have hm := Nat.mul_le_mul_right P (Nat.succ_le_of_lt hpk_lt)
        rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm (packRegs s regs') P,
            Nat.mul_comm (2 ^ (R * s)) P] at hm
        exact Nat.lt_of_lt_of_le (by
          change pc' + P * packRegs s regs' < P * packRegs s regs' + P
          rw [Nat.add_comm pc']; exact Nat.add_lt_add_left hpc' (P * packRegs s regs')) hm
      have hidx_eq : idx' = packRegs s regs' * P + pc' := by dsimp [idx']; ring
      obtain ⟨uMul, huMul, sMul⟩ := addMultChain_spec (H := H.toShadowATM)
        (Fin.ne_of_val_ne (by dsimp [rIdx, rTmp2]; omega)) (Fin.ne_of_val_ne (by dsimp [rIdx, rTmp1]; omega))
        (Fin.ne_of_val_ne (by dsimp [rTmp1, rTmp2]; omega)) P (oDetLtP + 15 * R + 3) x.length S' r6
        hShadowDetMul hsp6 (by rw [hr6I, hr6T]; exact Nat.lt_of_lt_of_le hidx_lt (le_trans hN_hi (le_of_lt hS'_pow)))
      rw [hr6I, hr6T] at sMul
      let r7 := updateReg (updateReg r6 rTmp2 uMul) rIdx idx'
      have hsp7 : Cfg.InSpace S' (oDetLtP + 15 * R + 4 * P + 3, r7) :=
        dp_inSpace_update (dp_inSpace_update hsp6 huMul) (lt_of_lt_of_le hidx_lt (le_trans hN_hi (le_of_lt hS'_pow)))
      have hpres7 : ∀ r : Fin R_H, r.1 < 12 → r7 r = regs r := fun r hr => by
        dsimp only [r7, r6]
        rw [updateReg_ne _ (hlt12 hr h12_I), updateReg_ne _ (hlt12 hr h12_T2),
          updateReg_ne _ (hlt12 hr h12_I), hr5O r (hlt12 hr h12_T1)
            (hlt12 hr h12_T2) (hlt12 hr h12_I) (fun j _ => by rw [Nat.zero_add]; exact (hsim_ne r (by omega) j).symm)]
        dsimp only [r4]
        rw [updateReg_ne _ (hlt12 hr h12_C), updateReg_ne _ (hlt12 hr h12_T1)]
        exact hpres3 r hr
      have hrbE := DetWordMachine.RunsTo.ofShadow <| readBitBlock_spec (H := H.toShadowATM) (n := x.length)
        (Fin.ne_of_val_ne (by dsimp [rTmp1, rCnt]; omega)) (Fin.ne_of_val_ne (by dsimp [rIdx, rTmp1]; omega))
        (Fin.ne_of_val_ne (by dsimp [rTmp1, rBitE]; omega)) (Fin.ne_of_val_ne (by dsimp [rCnt, rBitE]; omega))
        hShadowDetReadE r7 hsp7 hS'_pos
      rw [show r7 rIdx = idx' from updateReg_same _ _ _, hpres7 rEval (by dsimp [rEval]; omega)] at hrbE
      let r8 := updateReg (updateReg (updateReg r7 rTmp1 (regs rEval / 2 ^ idx')) rCnt 0) rBitE
        ((regs rEval / 2 ^ idx') % 2)
      have hsp8 : Cfg.InSpace S' (oDetLtP + 15 * R + 4 * P + 11, r8) := dp_inSpace_update
        (dp_inSpace_update (dp_inSpace_update hsp7 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp rEval)))
          (Nat.two_pow_pos S')) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h1_lt)
      have hrbH := DetWordMachine.RunsTo.ofShadow <| readBitBlock_spec (H := H.toShadowATM) (n := x.length)
        (Fin.ne_of_val_ne (by dsimp [rTmp1, rCnt]; omega)) (Fin.ne_of_val_ne (by dsimp [rIdx, rTmp1]; omega))
        (Fin.ne_of_val_ne (by dsimp [rTmp1, rBitH]; omega)) (Fin.ne_of_val_ne (by dsimp [rCnt, rBitH]; omega))
        hShadowDetReadH r8 hsp8 hS'_pos
      have hr8I : r8 rIdx = idx' := by
        dsimp only [r8, r7]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rIdx, rBitE]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rIdx, rCnt]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rIdx, rTmp1]; omega)), updateReg_same]
      have hr8H : r8 rHalt = regs rHalt := by
        dsimp only [r8]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rHalt, rBitE]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rHalt, rCnt]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rHalt, rTmp1]; omega)), hpres7 rHalt (by dsimp [rHalt]; omega)]
      rw [hr8I, hr8H] at hrbH
      let r9 := updateReg (updateReg (updateReg r8 rTmp1 (regs rHalt / 2 ^ idx')) rCnt 0) rBitH
        ((regs rHalt / 2 ^ idx') % 2)
      have hsp9 : Cfg.InSpace S' (oDetLtP + 15 * R + 4 * P + 19, r9) := dp_inSpace_update
        (dp_inSpace_update (dp_inSpace_update hsp8 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp rHalt)))
          (Nat.two_pow_pos S')) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h1_lt)
      have hrbI := DetWordMachine.RunsTo.ofShadow <| readBitBlock_spec (H := H.toShadowATM) (n := x.length)
        (Fin.ne_of_val_ne (by dsimp [rTmp1, rCnt]; omega)) (Fin.ne_of_val_ne (by dsimp [rIdx, rTmp1]; omega))
        (Fin.ne_of_val_ne (by dsimp [rTmp1, rBitI]; omega)) (Fin.ne_of_val_ne (by dsimp [rCnt, rBitI]; omega))
        hShadowDetReadI r9 hsp9 hS'_pos
      have hr9I : r9 rIdx = idx' := by
        dsimp only [r9]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rIdx, rBitH]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rIdx, rCnt]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rIdx, rTmp1]; omega)), hr8I]
      have hr9In : r9 rInSp = regs rInSp := by
        dsimp only [r9, r8]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rInSp, rBitH]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rInSp, rCnt]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rInSp, rTmp1]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rInSp, rBitE]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rInSp, rCnt]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rInSp, rTmp1]; omega)), hpres7 rInSp (by dsimp [rInSp]; omega)]
      rw [hr9I, hr9In] at hrbI
      let r10 := updateReg (updateReg (updateReg r9 rTmp1 (regs rInSp / 2 ^ idx')) rCnt 0) rBitI
        ((regs rInSp / 2 ^ idx') % 2)
      have hsp10 : Cfg.InSpace S' (oShift, r10) := dp_inSpace_update
        (dp_inSpace_update (dp_inSpace_update hsp9 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp rInSp)))
          (Nat.two_pow_pos S')) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h1_lt)
      have hsPack' : H.RunsTo x S' (R * (10 * s + 5)) (oDetLtP + 2, r4) (oDetLtP + 15 * R + 2, r5') := by
        have h := DetWordMachine.RunsTo.ofShadow sPack
        rwa [show oDetLtP + 2 + 15 * R = oDetLtP + 15 * R + 2 by omega] at h
      have hsMul' : H.RunsTo x S' (P * (3 * packRegs s regs' + 2)) (oDetLtP + 15 * R + 3, r6)
          (oDetLtP + 15 * R + 4 * P + 3, r7) := by
        have h := DetWordMachine.RunsTo.ofShadow sMul
        rwa [show oDetLtP + 15 * R + 3 + 4 * P = oDetLtP + 15 * R + 4 * P + 3 by omega] at h
      have htot := ((((((((hsChk.trans sIS0).trans hsC).trans sLP01).trans hsPack').trans sCpy).trans
        hsMul').trans hrbE).trans hrbH).trans hrbI
      refine ⟨tChk + 1 + tC + 2 + R * (10 * s + 5) + 1 + P * (3 * packRegs s regs' + 2) +
          (3 * idx' + 5) + (3 * idx' + 5) + (3 * idx' + 5), ?_, r10, ?_, ?_, ?_, ?_, hsp10, htot⟩
      · have h3P : P * (3 * packRegs s regs' + 2) ≤ 3 * N + 2 * P := by
          dsimp [N]; have := Nat.mul_le_mul_left P (le_of_lt hpk_lt)
          rw [Nat.mul_add, show P * (3 * packRegs s regs') = 3 * (P * packRegs s regs') by ring]; omega
        have hidxN : idx' ≤ N := le_of_lt hidx_lt
        dsimp only [N, R, P] at *
        have hRs : M.numRegs * (10 * s + 5) = 10 * (M.numRegs * s) + 5 * M.numRegs := by ring
        have hRs2 : M.numRegs * (3 * s + 4) = 3 * (M.numRegs * s) + 4 * M.numRegs := by ring
        have hRs3 : 15 * M.numRegs * s = 15 * (M.numRegs * s) := by ring
        omega
      · dsimp only [r10, r9, r8]
        rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rBitI]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rCnt]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rTmp1]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rBitH]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rCnt]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rTmp1]; omega)),
          updateReg_same, ← hidx_eq]; dsimp only [R, P] at *; rw [hE.2 idx' hidx_lt]; simp [hallT, hpc']
      · dsimp only [r10, r9]
        rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitH, rBitI]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitH, rCnt]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitH, rTmp1]; omega)),
          updateReg_same, ← hidx_eq]; dsimp only [R, P] at *; rw [hH.2 idx' hidx_lt]; simp [hallT, hpc']
      · dsimp only [r10]; rw [updateReg_same, ← hidx_eq]
        dsimp only [R, P] at *; rw [hI.2 idx' hidx_lt]; simp [hallT, hpc']
      · intro r hr; dsimp only [r10, r9, r8]
        rw [updateReg_ne _ (hlt12 hr h12_BI), updateReg_ne _ (hlt12 hr h12_C), updateReg_ne _ (hlt12 hr h12_T1),
          updateReg_ne _ (hlt12 hr h12_BH), updateReg_ne _ (hlt12 hr h12_C), updateReg_ne _ (hlt12 hr h12_T1),
          updateReg_ne _ (hlt12 hr h12_BE), updateReg_ne _ (hlt12 hr h12_C), updateReg_ne _ (hlt12 hr h12_T1)]
        exact hpres7 r hr
    · have hmin_ge : ¬ min pc' P < P := by omega
      simp only [hmin_ge, ↓reduceIte] at sC hsp3 hsC
      have hbD4 := dpDet_append_right (off' := oDetGeP) hbD4
        (by dsimp only [R, oDetJoin, oDetInSp, oDetGeP]; simp; omega)
      have pG0 : H.prog[oDetGeP]? = some (.setConst rBitE 0 (oDetGeP + 1)) :=
        Nat.add_zero oDetGeP ▸ dpDet_get? hbD4 (i := 0) rfl
      have pG1 : H.prog[oDetGeP + 1]? = some (.setConst rBitI 1 (oDetGeP + 2)) := dpDet_get? hbD4 (i := 1) rfl
      have pG2 : H.prog[oDetGeP + 2]? = some (.branchZero rNonZero (oDetGeP + 3) (oDetGeP + 4)) :=
        dpDet_get? hbD4 (i := 2) rfl
      have pG3 : H.prog[oDetGeP + 3]? = some (.setConst rBitH 0 oShift) := dpDet_get? hbD4 (i := 3) rfl
      have pG4 : H.prog[oDetGeP + 4]? = some (.setConst rBitH 1 oShift) := dpDet_get? hbD4 (i := 4) rfl
      let r4 := updateReg (updateReg r3 rBitE 0) rBitI 1
      have hsp4 : Cfg.InSpace S' (oDetGeP + 2, r4) :=
        dp_inSpace_update (dp_inSpace_update hsp3 (Nat.two_pow_pos S')) h1_lt
      have hr4NZ : r4 rNonZero = (if t = 0 then 0 else 1) := by
        dsimp only [r4]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rNonZero, rBitI]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rNonZero, rBitE]; omega)),
          hpres3 rNonZero (by dsimp [rNonZero]; omega), hrNZ]
      have sG01 : H.RunsTo x S' 2 (oDetGeP, r3) (oDetGeP + 2, r4) :=
        (dpDet_single_setConst hsp3 pG0).trans
          (dpDet_single_setConst (dp_inSpace_update hsp3 (Nat.two_pow_pos S')) pG1)
      let r5 := updateReg r4 rBitH (decide (t ≠ 0)).toNat
      have hsp5 : Cfg.InSpace S' (oShift, r5) :=
        dp_inSpace_update hsp4 (Nat.lt_of_lt_of_le (Bool.toNat_lt _) h1_lt)
      have sG23 : H.RunsTo x S' 2 (oDetGeP + 2, r4) (oShift, r5) := by
        by_cases ht0 : t = 0
        · have hr5_eq : r5 = updateReg r4 rBitH 0 := by dsimp only [r5]; simp [ht0]
          rw [hr5_eq]
          exact (dpDet_single_branchZero_T hsp4 pG2 (by simp [hr4NZ, ht0])).trans
            (dpDet_single_setConst (dp_inSpace_pc hsp4) pG3)
        · have hr5_eq : r5 = updateReg r4 rBitH 1 := by dsimp only [r5]; simp [ht0]
          rw [hr5_eq]
          exact (dpDet_single_branchZero_F hsp4 pG2 (by simp [hr4NZ, ht0])).trans
            (dpDet_single_setConst (dp_inSpace_pc hsp4) pG4)
      refine ⟨tChk + 1 + tC + 2 + 2, ?_, r5,
        by dsimp only [r5, r4, P] at *
           rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rBitH]; omega)),
             updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitE, rBitI]; omega)), updateReg_same]
           simp [hallT, hpc'],
        by dsimp only [r5, P] at *; rw [updateReg_same]; simp [hallT, hpc'],
        by dsimp only [r5, r4, P] at *; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitI, rBitH]; omega)),
             updateReg_same]; simp [hallT, hpc'],
        fun r hr => by dsimp only [r5, r4]; rw [updateReg_ne _ (hlt12 hr h12_BH), updateReg_ne _ (hlt12 hr h12_BI),
          updateReg_ne _ (hlt12 hr h12_BE), hpres3 r hr],
        hsp5, (((hsChk.trans sIS0).trans hsC).trans sG01).trans sG23⟩
      · dsimp only [N, R, P] at *
        have h0N : 0 ≤ M.prog.length * 2 ^ (M.numRegs * s) := Nat.zero_le _
        have hRs1 : M.numRegs * (3 * s + 4) = 3 * (M.numRegs * s) + 4 * M.numRegs := by ring
        have hRs2 : 15 * M.numRegs * s = 15 * (M.numRegs * s) := by ring
        omega
  · have hallF : (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) = false := by
      cases hb : (List.finRange M.numRegs).all (fun j => decide (regs' j < 2 ^ s)) with
      | false => rfl | true => exact absurd (hiff_all.mpr hb) hAll
    have hpc_eq : (if ∀ j < R, regs (sim j) < 2 ^ s then oDetJoin + 6 * R else oDetOob) = oDetOob := by
      simp only [hAll, ↓reduceIte]
    rw [hpc_eq] at sChk hsp1 hsChk
    have hbOob := dpDet_append_right (off' := oDetOob) hbDetJ
      (by dsimp only [R, P, oDetJoin, oDetInSp, oDetGeP, oDetLtP, oDetOob]; simp; omega)
    have pO0 : H.prog[oDetOob]? = some (.setConst rBitE 0 (oDetOob + 1)) :=
      Nat.add_zero oDetOob ▸ dpDet_get? hbOob (i := 0) rfl
    have pO1 : H.prog[oDetOob + 1]? = some (.setConst rBitH 0 (oDetOob + 2)) := dpDet_get? hbOob (i := 1) rfl
    have pO2 : H.prog[oDetOob + 2]? = some (.setConst rBitI 0 (oDetOob + 3)) := dpDet_get? hbOob (i := 2) rfl
    have pO3 : H.prog[oDetOob + 3]? = some (.goto oShift) := dpDet_get? hbOob (i := 3) rfl
    let r20 := updateReg r1 rBitE 0; let r21 := updateReg r20 rBitH 0; let r2 := updateReg r21 rBitI 0
    have hsp20 : Cfg.InSpace S' (oDetOob + 1, r20) := dp_inSpace_update hsp1 (Nat.two_pow_pos S')
    have hsp21 : Cfg.InSpace S' (oDetOob + 2, r21) := dp_inSpace_update hsp20 (Nat.two_pow_pos S')
    have hsp2 : Cfg.InSpace S' (oShift, r2) := dp_inSpace_update hsp21 (Nat.two_pow_pos S')
    have sO : H.RunsTo x S' 4 (oDetOob, r1) (oShift, r2) :=
      (((dpDet_single_setConst hsp1 pO0).trans (dpDet_single_setConst hsp20 pO1)).trans
        (dpDet_single_setConst hsp21 pO2)).trans (dpDet_single_goto (dp_inSpace_pc hsp2) pO3)
    refine ⟨tChk + 4, ?_, r2,
      by dsimp only [r2, r21, r20]
         rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rBitE, rBitI]; omega)),
           updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rBitE, rBitH]; omega)), updateReg_same]; simp [hallF],
      by dsimp only [r2, r21]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rBitH, rBitI]; omega)),
           updateReg_same]; simp [hallF],
      by dsimp only [r2]; rw [updateReg_same]; simp [hallF],
      fun r hr => by dsimp only [r2, r21, r20, r1]; rw [updateReg_ne _ (hlt12 hr h12_BI),
        updateReg_ne _ (hlt12 hr h12_BH), updateReg_ne _ (hlt12 hr h12_BE),
        updateReg_ne _ (hlt12 hr h12_C), updateReg_ne _ (hlt12 hr h12_T1)],
      hsp2, hsChk.trans sO⟩
    · dsimp only [N, R, P] at *
      have h0N : 0 ≤ M.prog.length * 2 ^ (M.numRegs * s) := Nat.zero_le _
      have hRs1 : M.numRegs * (3 * s + 4) = 3 * (M.numRegs * s) + 4 * M.numRegs := by ring
      have hRs2 : 15 * M.numRegs * s = 15 * (M.numRegs * s) := by ring
      omega

/-- Verified specification for the existential/universal branch table-lookup block `bBranch`. -/
theorem dpDet_branchJoin_spec (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (hP_pos : 0 < M.prog.length)
    (x : Word) (S₀ S' oExistJoin oShift : Nat) (isU : Bool) (s t q₀ q₁ pack : Nat)
    (regs : Fin (27 + M.numRegs) → Nat)
    (hS'_pos : 1 ≤ S') (h1_lt : 1 < 2 ^ S')
    (hS'_pow : M.prog.length * 2 ^ (M.numRegs * S₀) < 2 ^ S') (hS'_P : M.prog.length < 2 ^ S')
    (hoEJ : oExistJoin = 53 + 16 * M.numRegs + 6 * M.prog.length)
    (hoSh : oShift = 44 + 16 * M.numRegs + 6 * M.prog.length)
    (hbBranch : dpDetHasBlock (dpDetMachine M hR_pos hP_pos) oExistJoin (mkDPBlocks M hR_pos).bBranch)
    (hs : s ≤ S₀) (hq0 : q₀ ≤ M.prog.length) (hq1 : q₁ ≤ M.prog.length)
    (hp : pack < 2 ^ (M.numRegs * s))
    (hT1 : regs ⟨12, by omega⟩ = q₀) (hT2 : regs ⟨13, by omega⟩ = q₁)
    (hrPk : regs ⟨9, by omega⟩ = pack) (hrNZ : regs ⟨11, by omega⟩ = (if t = 0 then 0 else 1))
    (hE : BitsMatch (regs ⟨3, by omega⟩) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).1))
    (hH : BitsMatch (regs ⟨4, by omega⟩) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.1))
    (hI : BitsMatch (regs ⟨5, by omega⟩) (M.prog.length * 2 ^ (M.numRegs * s)) (fun i => (dpBits M x s t i).2.2))
    (hsp : Cfg.InSpace S' (if isU then oExistJoin + 1 else oExistJoin, regs)) :
    let R := M.numRegs; let P := M.prog.length; let R_H := 27 + R
    let rBitE : Fin R_H := ⟨16, by omega⟩; let rBitH : Fin R_H := ⟨17, by omega⟩; let rBitI : Fin R_H := ⟨18, by omega⟩
    ∃ tB ≤ 42 * (P * 2 ^ (R * s)) + 8 * P + 90, ∃ rB : Fin R_H → Nat,
      let b₀ := if q₀ < P then dpBits M x s t (pack * P + q₀) else (false, decide (t ≠ 0), true)
      let b₁ := if q₁ < P then dpBits M x s t (pack * P + q₁) else (false, decide (t ≠ 0), true)
      rB rBitE = (if isU then b₀.1 && b₁.1 else b₀.1 || b₁.1).toNat ∧
      rB rBitH = (b₀.2.1 && b₁.2.1).toNat ∧ rB rBitI = (b₀.2.2 && b₁.2.2).toNat ∧
      (∀ r : Fin R_H, r.1 < 12 → rB r = regs r) ∧ Cfg.InSpace S' (oShift, rB) ∧
      (dpDetMachine M hR_pos hP_pos).RunsTo x S' tB
        (if isU then oExistJoin + 1 else oExistJoin, regs) (oShift, rB) := by
  subst hoEJ hoSh
  let H := dpDetMachine M hR_pos hP_pos; let R := M.numRegs; let P := M.prog.length; let R_H := 27 + R
  let rEval : Fin R_H := ⟨3, by omega⟩; let rHalt : Fin R_H := ⟨4, by omega⟩; let rInSp : Fin R_H := ⟨5, by omega⟩
  let rPack : Fin R_H := ⟨9, by omega⟩; let rNonZero : Fin R_H := ⟨11, by omega⟩
  let rTmp1 : Fin R_H := ⟨12, by omega⟩; let rTmp2 : Fin R_H := ⟨13, by omega⟩
  let rCnt : Fin R_H := ⟨14, by omega⟩; let rWork : Fin R_H := ⟨15, by omega⟩
  let rBitE : Fin R_H := ⟨16, by omega⟩; let rBitH : Fin R_H := ⟨17, by omega⟩
  let rBitI : Fin R_H := ⟨18, by omega⟩; let rIdx : Fin R_H := ⟨19, by omega⟩
  let rPass : Fin R_H := ⟨20, by omega⟩; let rIsU : Fin R_H := ⟨21, by omega⟩
  let rSaveQ1 : Fin R_H := ⟨22, by omega⟩; let rSaveE : Fin R_H := ⟨23, by omega⟩
  let rSaveH : Fin R_H := ⟨24, by omega⟩; let rSaveI : Fin R_H := ⟨25, by omega⟩
  have hlt12 : ∀ {r k : Fin R_H}, r.1 < 12 → 12 ≤ k.1 → r ≠ k := fun h1 h2 heq => by rw [heq] at h1; omega
  have h12_T1 : 12 ≤ rTmp1.1 := (by decide : 12 ≤ 12); have h12_T2 : 12 ≤ rTmp2.1 := (by decide : 12 ≤ 13)
  have h12_C : 12 ≤ rCnt.1 := (by decide : 12 ≤ 14); have h12_W : 12 ≤ rWork.1 := (by decide : 12 ≤ 15)
  have h12_BE : 12 ≤ rBitE.1 := (by decide : 12 ≤ 16); have h12_BH : 12 ≤ rBitH.1 := (by decide : 12 ≤ 17)
  have h12_BI : 12 ≤ rBitI.1 := (by decide : 12 ≤ 18); have h12_I : 12 ≤ rIdx.1 := (by decide : 12 ≤ 19)
  let oShift := 44 + 16 * R + 6 * P; let oExistJoin := 53 + 16 * R + 6 * P; let oUnivJoin := oExistJoin + 1
  let oBranchStart := oUnivJoin + 1; let oReadQ := oBranchStart + 4; let oReadOob := oReadQ + 14
  let oReadInBounds := oReadOob + 5; let oAfterReadQ := oReadInBounds + 25 + 4 * P; let oComb := oAfterReadQ + 7
  have hbBranch' := hbBranch; dsimp only [mkDPBlocks] at hbBranch'
  have hoSh_mk : 4 + 8 + 10 + 16 * R + 2 * P + 4 + 18 + 4 * P = oShift := by
    dsimp only [oShift]; omega
  have hoEJ_mk : oShift + 9 = oExistJoin := by
    dsimp only [oShift, oExistJoin]; omega
  rw [hoSh_mk, hoEJ_mk] at hbBranch'
  have hbB7 := dpDet_append_left hbBranch'; have hbB6 := dpDet_append_left hbB7
  have hbB5 := dpDet_append_left hbB6; have hbB4 := dpDet_append_left hbB5
  have hbB3 := dpDet_append_left hbB4; have hbB2 := dpDet_append_left hbB3; have hbB1 := dpDet_append_left hbB2
  have hReadQ : ∀ (s t q pack : Nat) (regs : Fin R_H → Nat),
      s ≤ S₀ → q ≤ P → pack < 2 ^ (R * s) → regs rPack = pack → regs rWork = q →
      regs rNonZero = (if t = 0 then 0 else 1) →
      BitsMatch (regs rEval) (P * 2 ^ (R * s)) (fun i => (dpBits M x s t i).1) →
      BitsMatch (regs rHalt) (P * 2 ^ (R * s)) (fun i => (dpBits M x s t i).2.1) →
      BitsMatch (regs rInSp) (P * 2 ^ (R * s)) (fun i => (dpBits M x s t i).2.2) →
      Cfg.InSpace S' (oReadQ, regs) →
      ∃ tQ ≤ 20 * (P * 2 ^ (R * s)) + 4 * P + 30, ∃ rQ : Fin R_H → Nat,
        let b := if q < P then dpBits M x s t (pack * P + q) else (false, decide (t ≠ 0), true)
        rQ rBitE = b.1.toNat ∧ rQ rBitH = b.2.1.toNat ∧ rQ rBitI = b.2.2.toNat ∧
        (∀ r, r ≠ rBitE → r ≠ rBitH → r ≠ rBitI → r ≠ rTmp1 → r ≠ rTmp2 →
          r ≠ rCnt → r ≠ rIdx → r ≠ rWork → rQ r = regs r) ∧
        Cfg.InSpace S' (oAfterReadQ, rQ) ∧ H.RunsTo x S' tQ (oReadQ, regs) (oAfterReadQ, rQ) := by
    intro s t q pack regs hs hq hp hrPk hrW hrNZ hE hH hI hsp
    have hRQ_eq : oReadQ = oExistJoin + 6 := by change ((((oExistJoin + 1) + 1) + 4) : Nat) = _; omega
    have hARQ_eq : oAfterReadQ = oExistJoin + 50 + 4 * P := by
      change ((((((oExistJoin + 1) + 1) + 4) + 14) + 5) + 25 + 4 * P : Nat) = _; omega
    rw [hRQ_eq] at hsp ⊢; rw [hARQ_eq]
    exact dpDet_readQ_spec M hR_pos hP_pos x S₀ S' oExistJoin s t q pack regs
      hS'_pos h1_lt hS'_pow hS'_P rfl hbBranch hs hq hp hrPk hrW hrNZ hE hH hI hsp
  have hbB1' : dpDetHasBlock H oExistJoin ([.setConst rIsU 0 oBranchStart, .setConst rIsU 1 oBranchStart,
      .setConst rPass 0 (oBranchStart + 1), .copy rSaveQ1 rTmp2 (oBranchStart + 2),
      .copy rWork rTmp1 (oBranchStart + 3), .goto oReadQ,
      .setConst rTmp1 P (oReadQ + 1)] : List (DetWordInstr R_H)) := by
    dsimp only [H]; exact dpDet_rw hbB1 rfl rfl
  have pJ0 : H.prog[oExistJoin]? = some (.setConst rIsU 0 oBranchStart) := dpDet_get? hbB1' (i := 0) rfl
  have pJ1 : H.prog[oUnivJoin]? = some (.setConst rIsU 1 oBranchStart) := by
    rw [show oUnivJoin = oExistJoin + 1 by rfl]; exact dpDet_get? hbB1' (i := 1) rfl
  have pBS0 : H.prog[oBranchStart]? = some (.setConst rPass 0 (oBranchStart + 1)) := by
    rw [show oBranchStart = oExistJoin + 2 by rfl]; exact dpDet_get? hbB1' (i := 2) rfl
  have pBS1 : H.prog[oBranchStart + 1]? = some (.copy rSaveQ1 rTmp2 (oBranchStart + 2)) := by
    rw [show oBranchStart + 1 = oExistJoin + 3 by rfl]; exact dpDet_get? hbB1' (i := 3) rfl
  have pBS2 : H.prog[oBranchStart + 2]? = some (.copy rWork rTmp1 (oBranchStart + 3)) := by
    rw [show oBranchStart + 2 = oExistJoin + 4 by rfl]; exact dpDet_get? hbB1' (i := 4) rfl
  have pBS3 : H.prog[oBranchStart + 3]? = some (.goto oReadQ) := by
    rw [show oBranchStart + 3 = oExistJoin + 5 by rfl]; exact dpDet_get? hbB1' (i := 5) rfl
  let r1 := updateReg regs rIsU isU.toNat
  have hsp1 : Cfg.InSpace S' (oBranchStart, r1) :=
    dp_inSpace_update hsp (by cases isU <;> [exact Nat.two_pow_pos S'; exact h1_lt])
  have sJ : H.RunsTo x S' 1 (if isU then oUnivJoin else oExistJoin, regs) (oBranchStart, r1) := by
    cases isU
    · exact dpDet_single_setConst hsp pJ0
    · exact dpDet_single_setConst hsp pJ1
  let r20 := updateReg r1 rPass 0; let r21 := updateReg r20 rSaveQ1 q₁; let r2 := updateReg r21 rWork q₀
  have hsp20 : Cfg.InSpace S' (oBranchStart + 1, r20) := dp_inSpace_update hsp1 (Nat.two_pow_pos S')
  have hsp21 : Cfg.InSpace S' (oBranchStart + 2, r21) := dp_inSpace_update hsp20 (by omega)
  have hsp2 : Cfg.InSpace S' (oReadQ, r2) := dp_inSpace_update hsp21 (by omega)
  have hr1T2 : r20 rTmp2 = q₁ := by
    dsimp [r20, r1]; rw [updateReg_ne _ (by simp [rTmp2, rPass]), updateReg_ne _ (by simp [rTmp2, rIsU]), hT2]
  have hr1T1 : r21 rTmp1 = q₀ := by
    dsimp [r21, r20, r1]; rw [updateReg_ne _ (by simp [rTmp1, rSaveQ1]),
      updateReg_ne _ (by simp [rTmp1, rPass]), updateReg_ne _ (by simp [rTmp1, rIsU]), hT1]
  have sBS : H.RunsTo x S' 4 (oBranchStart, r1) (oReadQ, r2) :=
    (((dpDet_single_setConst hsp1 pBS0).trans (dpDet_single_copy hsp20 pBS1 hr1T2)).trans
      (dpDet_single_copy hsp21 pBS2 hr1T1)).trans (dpDet_single_goto (dp_inSpace_pc hsp2) pBS3)
  have hpres2 : ∀ r : Fin R_H, r.1 < 12 → r ≠ rPass → r ≠ rIsU → r2 r = regs r := fun r hr hrP hrU => by
    dsimp [r2, r21, r20, r1]
    rw [updateReg_ne _ (hlt12 hr h12_W), updateReg_ne _ (hlt12 hr (by dsimp [rSaveQ1]; omega)),
      updateReg_ne _ hrP, updateReg_ne _ hrU]
  obtain ⟨tQ0, htQ0, rQ0, hrQ0E, hrQ0H, hrQ0I, hrQ0O, hspQ0, sQ0⟩ :=
    hReadQ s t q₀ pack r2 hs hq0 hp
      (hpres2 rPack (by simp [rPack]) (by simp [rPack, rPass]) (by simp [rPack, rIsU]) ▸ hrPk)
      (updateReg_same _ _ _)
      (hpres2 rNonZero (by simp [rNonZero]) (by simp [rNonZero, rPass]) (by simp [rNonZero, rIsU]) ▸ hrNZ)
      (by rw [hpres2 rEval (by simp [rEval]) (by simp [rEval, rPass]) (by simp [rEval, rIsU])]; exact hE)
      (by rw [hpres2 rHalt (by simp [rHalt]) (by simp [rHalt, rPass]) (by simp [rHalt, rIsU])]; exact hH)
      (by rw [hpres2 rInSp (by simp [rInSp]) (by simp [rInSp, rPass]) (by simp [rInSp, rIsU])]; exact hI) hsp2
  have hTail0 := dpDet_append_right (off' := oAfterReadQ) hbBranch'
    (by dsimp only [R, P, oExistJoin, oUnivJoin, oBranchStart, oReadQ, oReadOob, oReadInBounds, oAfterReadQ]
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
          dp_cmpLtBlock_length, addMultChain_length, readBitBlock_length]
        omega)
  have hTail : dpDetHasBlock H oAfterReadQ ([.branchZero rPass (oAfterReadQ + 1) oComb,
      .setConst rPass 1 (oAfterReadQ + 2), .copy rSaveE rBitE (oAfterReadQ + 3),
      .copy rSaveH rBitH (oAfterReadQ + 4), .copy rSaveI rBitI (oAfterReadQ + 5),
      .copy rWork rSaveQ1 (oAfterReadQ + 6), .goto oReadQ,
      .branchZero rSaveI (oComb + 1) (oComb + 2), .setConst rBitI 0 (oComb + 2),
      .branchZero rSaveH (oComb + 3) (oComb + 4), .setConst rBitH 0 (oComb + 4),
      .branchZero rIsU (oComb + 5) (oComb + 8), .branchZero rSaveE oShift (oComb + 6),
      .setConst rBitE 1 oShift, .goto oShift, .branchZero rSaveE (oComb + 9) oShift,
      .setConst rBitE 0 oShift, .goto oShift, .goto oShift] : List (DetWordInstr R_H)) := by
    dsimp only [H]; exact dpDet_rw hTail0 rfl rfl
  have pA0 : H.prog[oAfterReadQ]? = some (.branchZero rPass (oAfterReadQ + 1) oComb) :=
    Nat.add_zero oAfterReadQ ▸ dpDet_get? hTail (i := 0) rfl
  have pA1 : H.prog[oAfterReadQ + 1]? = some (.setConst rPass 1 (oAfterReadQ + 2)) := dpDet_get? hTail (i := 1) rfl
  have pA2 : H.prog[oAfterReadQ + 2]? = some (.copy rSaveE rBitE (oAfterReadQ + 3)) := dpDet_get? hTail (i := 2) rfl
  have pA3 : H.prog[oAfterReadQ + 3]? = some (.copy rSaveH rBitH (oAfterReadQ + 4)) := dpDet_get? hTail (i := 3) rfl
  have pA4 : H.prog[oAfterReadQ + 4]? = some (.copy rSaveI rBitI (oAfterReadQ + 5)) := dpDet_get? hTail (i := 4) rfl
  have pA5 : H.prog[oAfterReadQ + 5]? = some (.copy rWork rSaveQ1 (oAfterReadQ + 6)) := dpDet_get? hTail (i := 5) rfl
  have pA6 : H.prog[oAfterReadQ + 6]? = some (.goto oReadQ) := dpDet_get? hTail (i := 6) rfl
  have hrQ0Pass : rQ0 rPass = 0 := by
    rw [hrQ0O rPass (by simp [rPass, rBitE]) (by simp [rPass, rBitH]) (by simp [rPass, rBitI])
      (by simp [rPass, rTmp1]) (by simp [rPass, rTmp2]) (by simp [rPass, rCnt])
      (by simp [rPass, rIdx]) (by simp [rPass, rWork])]
    dsimp [r2, r21, r20]; rw [updateReg_ne _ (by simp [rPass, rWork]),
      updateReg_ne _ (by simp [rPass, rSaveQ1]), updateReg_same]
  have hrQ0SQ1 : rQ0 rSaveQ1 = q₁ := by
    rw [hrQ0O rSaveQ1 (by simp [rSaveQ1, rBitE]) (by simp [rSaveQ1, rBitH]) (by simp [rSaveQ1, rBitI])
      (by simp [rSaveQ1, rTmp1]) (by simp [rSaveQ1, rTmp2]) (by simp [rSaveQ1, rCnt])
      (by simp [rSaveQ1, rIdx]) (by simp [rSaveQ1, rWork])]
    dsimp [r2, r21]; rw [updateReg_ne _ (by simp [rSaveQ1, rWork]), updateReg_same]
  let rA1 := updateReg rQ0 rPass 1; let rA2 := updateReg rA1 rSaveE (rQ0 rBitE)
  let rA3 := updateReg rA2 rSaveH (rQ0 rBitH); let rA4 := updateReg rA3 rSaveI (rQ0 rBitI)
  let rA := updateReg rA4 rWork q₁
  have hspA1 : Cfg.InSpace S' (oAfterReadQ + 2, rA1) := dp_inSpace_update hspQ0 h1_lt
  have hspA2 : Cfg.InSpace S' (oAfterReadQ + 3, rA2) := dp_inSpace_update hspA1 (hspQ0 rBitE)
  have hspA3 : Cfg.InSpace S' (oAfterReadQ + 4, rA3) := dp_inSpace_update hspA2 (hspQ0 rBitH)
  have hspA4 : Cfg.InSpace S' (oAfterReadQ + 5, rA4) := dp_inSpace_update hspA3 (hspQ0 rBitI)
  have hspA : Cfg.InSpace S' (oReadQ, rA) := dp_inSpace_update hspA4 (by omega)
  have sA : H.RunsTo x S' 7 (oAfterReadQ, rQ0) (oReadQ, rA) := by
    have hrA1E : rA1 rBitE = rQ0 rBitE := by dsimp [rA1]; rw [updateReg_ne _ (by simp [rBitE, rPass])]
    have hrA2H : rA2 rBitH = rQ0 rBitH := by
      dsimp [rA2, rA1]; rw [updateReg_ne _ (by simp [rBitH, rSaveE]), updateReg_ne _ (by simp [rBitH, rPass])]
    have hrA3I : rA3 rBitI = rQ0 rBitI := by
      dsimp [rA3, rA2, rA1]; rw [updateReg_ne _ (by simp [rBitI, rSaveH]),
        updateReg_ne _ (by simp [rBitI, rSaveE]), updateReg_ne _ (by simp [rBitI, rPass])]
    have hrA4SQ1 : rA4 rSaveQ1 = q₁ := by
      dsimp [rA4, rA3, rA2, rA1]; rw [updateReg_ne _ (by simp [rSaveQ1, rSaveI]),
        updateReg_ne _ (by simp [rSaveQ1, rSaveH]), updateReg_ne _ (by simp [rSaveQ1, rSaveE]),
        updateReg_ne _ (by simp [rSaveQ1, rPass]), hrQ0SQ1]
    exact ((((((dpDet_single_branchZero_T hspQ0 pA0 hrQ0Pass).trans
      (dpDet_single_setConst (dp_inSpace_pc hspQ0) pA1)).trans
      (dpDet_single_copy hspA1 pA2 hrA1E)).trans
      (dpDet_single_copy hspA2 pA3 hrA2H)).trans
      (dpDet_single_copy hspA3 pA4 hrA3I)).trans
      (dpDet_single_copy hspA4 pA5 hrA4SQ1)).trans
      (dpDet_single_goto (dp_inSpace_pc hspA) pA6)
  have hpresA : ∀ r : Fin R_H, r.1 < 20 → r ≠ rWork → rA r = rQ0 r := fun r hr hrW => by
    dsimp [rA, rA4, rA3, rA2, rA1]
    rw [updateReg_ne _ hrW, updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rSaveI]; omega)),
      updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rSaveH]; omega)),
      updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rSaveE]; omega)),
      updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rPass]; omega))]
  have hpresA_regs : ∀ r : Fin R_H, r.1 < 12 → rA r = regs r := fun r hr => by
    rw [hpresA r (by omega) (hlt12 hr h12_W), hrQ0O r (hlt12 hr h12_BE) (hlt12 hr h12_BH) (hlt12 hr h12_BI)
      (hlt12 hr h12_T1) (hlt12 hr h12_T2) (hlt12 hr h12_C) (hlt12 hr h12_I) (hlt12 hr h12_W)]
    exact hpres2 r hr (hlt12 hr (by dsimp [rPass]; omega)) (hlt12 hr (by dsimp [rIsU]; omega))
  obtain ⟨tQ1, htQ1, rQ1, hrQ1E, hrQ1H, hrQ1I, hrQ1O, hspQ1, sQ1⟩ :=
    hReadQ s t q₁ pack rA hs hq1 hp (hpresA_regs rPack (by simp [rPack]) ▸ hrPk) (updateReg_same _ _ _)
      (hpresA_regs rNonZero (by simp [rNonZero]) ▸ hrNZ) (by rw [hpresA_regs rEval (by simp [rEval])]; exact hE)
      (by rw [hpresA_regs rHalt (by simp [rHalt])]; exact hH)
      (by rw [hpresA_regs rInSp (by simp [rInSp])]; exact hI) hspA
  have hrQ1_12 : ∀ r : Fin R_H, r.1 < 12 → rQ1 r = regs r := fun r hr => by
    rw [hrQ1O r (hlt12 hr h12_BE) (hlt12 hr h12_BH) (hlt12 hr h12_BI) (hlt12 hr h12_T1)
      (hlt12 hr h12_T2) (hlt12 hr h12_C) (hlt12 hr h12_I) (hlt12 hr h12_W)]; exact hpresA_regs r hr
  have hrQ1O_hi : ∀ r : Fin R_H, 20 ≤ r.1 → rQ1 r = rA r := fun r hr =>
    hrQ1O r (Fin.ne_of_val_ne (by dsimp [rBitE]; omega)) (Fin.ne_of_val_ne (by dsimp [rBitH]; omega))
      (Fin.ne_of_val_ne (by dsimp [rBitI]; omega)) (Fin.ne_of_val_ne (by dsimp [rTmp1]; omega))
      (Fin.ne_of_val_ne (by dsimp [rTmp2]; omega)) (Fin.ne_of_val_ne (by dsimp [rCnt]; omega))
      (Fin.ne_of_val_ne (by dsimp [rIdx]; omega)) (Fin.ne_of_val_ne (by dsimp [rWork]; omega))
  have hrQ1Pass : rQ1 rPass = 1 := by
    rw [hrQ1O_hi rPass (by dsimp [rPass]; omega)]
    dsimp [rA, rA4, rA3, rA2, rA1]; rw [updateReg_ne _ (by simp [rPass, rWork]),
      updateReg_ne _ (by simp [rPass, rSaveI]), updateReg_ne _ (by simp [rPass, rSaveH]),
      updateReg_ne _ (by simp [rPass, rSaveE]), updateReg_same]
  have hrQ1IsU : rQ1 rIsU = isU.toNat := by
    rw [hrQ1O_hi rIsU (by dsimp [rIsU]; omega)]
    dsimp [rA, rA4, rA3, rA2, rA1]; rw [updateReg_ne _ (by simp [rIsU, rWork]),
      updateReg_ne _ (by simp [rIsU, rSaveI]), updateReg_ne _ (by simp [rIsU, rSaveH]),
      updateReg_ne _ (by simp [rIsU, rSaveE]), updateReg_ne _ (by simp [rIsU, rPass])]
    rw [hrQ0O rIsU (by simp [rIsU, rBitE]) (by simp [rIsU, rBitH]) (by simp [rIsU, rBitI])
      (by simp [rIsU, rTmp1]) (by simp [rIsU, rTmp2]) (by simp [rIsU, rCnt])
      (by simp [rIsU, rIdx]) (by simp [rIsU, rWork])]
    dsimp [r2, r21, r20, r1]; rw [updateReg_ne _ (by simp [rIsU, rWork]), updateReg_ne _ (by simp [rIsU, rSaveQ1]),
      updateReg_ne _ (by simp [rIsU, rPass]), updateReg_same]
  have hrQ1SE : rQ1 rSaveE = rQ0 rBitE := by
    rw [hrQ1O_hi rSaveE (by dsimp [rSaveE]; omega)]
    dsimp [rA, rA4, rA3, rA2]; rw [updateReg_ne _ (by simp [rSaveE, rWork]),
      updateReg_ne _ (by simp [rSaveE, rSaveI]), updateReg_ne _ (by simp [rSaveE, rSaveH]), updateReg_same]
  have hrQ1SH : rQ1 rSaveH = rQ0 rBitH := by
    rw [hrQ1O_hi rSaveH (by dsimp [rSaveH]; omega)]
    dsimp [rA, rA4, rA3]; rw [updateReg_ne _ (by simp [rSaveH, rWork]),
      updateReg_ne _ (by simp [rSaveH, rSaveI]), updateReg_same]
  have hrQ1SI : rQ1 rSaveI = rQ0 rBitI := by
    rw [hrQ1O_hi rSaveI (by dsimp [rSaveI]; omega)]
    dsimp [rA, rA4]; rw [updateReg_ne _ (by simp [rSaveI, rWork]), updateReg_same]
  have pC0 : H.prog[oComb]? = some (.branchZero rSaveI (oComb + 1) (oComb + 2)) :=
    Nat.add_zero oComb ▸ dpDet_get? hTail (i := 7) rfl
  have pC1 : H.prog[oComb + 1]? = some (.setConst rBitI 0 (oComb + 2)) := dpDet_get? hTail (i := 8) rfl
  have pC2 : H.prog[oComb + 2]? = some (.branchZero rSaveH (oComb + 3) (oComb + 4)) := dpDet_get? hTail (i := 9) rfl
  have pC3 : H.prog[oComb + 3]? = some (.setConst rBitH 0 (oComb + 4)) := dpDet_get? hTail (i := 10) rfl
  have pC4 : H.prog[oComb + 4]? = some (.branchZero rIsU (oComb + 5) (oComb + 8)) := dpDet_get? hTail (i := 11) rfl
  have pC5 : H.prog[oComb + 5]? = some (.branchZero rSaveE oShift (oComb + 6)) := dpDet_get? hTail (i := 12) rfl
  have pC6 : H.prog[oComb + 6]? = some (.setConst rBitE 1 oShift) := dpDet_get? hTail (i := 13) rfl
  have pC8 : H.prog[oComb + 8]? = some (.branchZero rSaveE (oComb + 9) oShift) := dpDet_get? hTail (i := 15) rfl
  have pC9 : H.prog[oComb + 9]? = some (.setConst rBitE 0 oShift) := dpDet_get? hTail (i := 16) rfl
  have sA0 : H.RunsTo x S' 1 (oAfterReadQ, rQ1) (oComb, rQ1) :=
    dpDet_single_branchZero_F hspQ1 pA0 (by simp [hrQ1Pass])
  let b0 := if q₀ < P then dpBits M x s t (pack * P + q₀) else (false, decide (t ≠ 0), true)
  let b1 := if q₁ < P then dpBits M x s t (pack * P + q₁) else (false, decide (t ≠ 0), true)
  have hrQ1SI' : rQ1 rSaveI = b0.2.2.toNat := by dsimp only [b0]; rw [hrQ1SI, hrQ0I]
  let rC2 := updateReg rQ1 rBitI (b0.2.2 && b1.2.2).toNat
  have hspC2 : Cfg.InSpace S' (oComb + 2, rC2) :=
    dp_inSpace_update hspQ1 (by cases (b0.2.2 && b1.2.2) <;> [exact Nat.two_pow_pos S'; exact h1_lt])
  have sC02 : ∃ tI ≤ 2, H.RunsTo x S' tI (oComb, rQ1) (oComb + 2, rC2) := by
    cases hb0i : b0.2.2
    · have hrC2_eq : rC2 = updateReg rQ1 rBitI 0 := by dsimp [rC2]; simp [hb0i]
      rw [hrC2_eq]; exact ⟨2, by omega, (dpDet_single_branchZero_T (dp_inSpace_pc hspQ1) pC0
        (by simp [hrQ1SI', hb0i])).trans (dpDet_single_setConst (dp_inSpace_pc hspQ1) pC1)⟩
    · have hrC2_eq : rC2 = rQ1 := by dsimp [rC2]; simp [hb0i]; rw [← hrQ1I]; exact updateReg_self _ _
      rw [hrC2_eq]; exact ⟨1, by omega, dpDet_single_branchZero_F (dp_inSpace_pc hspQ1) pC0 (by simp [hrQ1SI', hb0i])⟩
  let rC4 := updateReg rC2 rBitH (b0.2.1 && b1.2.1).toNat
  have hspC4 : Cfg.InSpace S' (oComb + 4, rC4) :=
    dp_inSpace_update hspC2 (by cases (b0.2.1 && b1.2.1) <;> [exact Nat.two_pow_pos S'; exact h1_lt])
  have hrC2SH : rC2 rSaveH = b0.2.1.toNat := by
    dsimp [rC2]; rw [updateReg_ne _ (by simp [rSaveH, rBitI]), hrQ1SH, hrQ0H]
  have hrC2BH : rC2 rBitH = b1.2.1.toNat := by dsimp [rC2]; rw [updateReg_ne _ (by simp [rBitH, rBitI]), hrQ1H]
  have sC24 : ∃ tH ≤ 2, H.RunsTo x S' tH (oComb + 2, rC2) (oComb + 4, rC4) := by
    cases hb0h : b0.2.1
    · have hrC4_eq : rC4 = updateReg rC2 rBitH 0 := by dsimp [rC4]; simp [hb0h]
      rw [hrC4_eq]; exact ⟨2, by omega, (dpDet_single_branchZero_T hspC2 pC2
        (by simp [hrC2SH, hb0h])).trans (dpDet_single_setConst (dp_inSpace_pc hspC2) pC3)⟩
    · have hrC4_eq : rC4 = rC2 := by dsimp [rC4]; simp [hb0h]; rw [← hrC2BH]; exact updateReg_self _ _
      rw [hrC4_eq]; exact ⟨1, by omega, dpDet_single_branchZero_F hspC2 pC2 (by simp [hrC2SH, hb0h])⟩
  let rCF := updateReg rC4 rBitE (if isU then b0.1 && b1.1 else b0.1 || b1.1).toNat
  have hspCF : Cfg.InSpace S' (oShift, rCF) := dp_inSpace_update hspC4
    (by cases (if isU then b0.1 && b1.1 else b0.1 || b1.1) <;> [exact Nat.two_pow_pos S'; exact h1_lt])
  have hrC4IsU : rC4 rIsU = isU.toNat := by
    dsimp [rC4, rC2]; rw [updateReg_ne _ (by simp [rIsU, rBitH]), updateReg_ne _ (by simp [rIsU, rBitI]), hrQ1IsU]
  have hrC4SE : rC4 rSaveE = b0.1.toNat := by
    dsimp [rC4, rC2]
    rw [updateReg_ne _ (by simp [rSaveE, rBitH]), updateReg_ne _ (by simp [rSaveE, rBitI]), hrQ1SE, hrQ0E]
  have hrC4BE : rC4 rBitE = b1.1.toNat := by
    dsimp [rC4, rC2]; rw [updateReg_ne _ (by simp [rBitE, rBitH]), updateReg_ne _ (by simp [rBitE, rBitI]), hrQ1E]
  have sC4F : ∃ tE ≤ 3, H.RunsTo x S' tE (oComb + 4, rC4) (oShift, rCF) := by
    cases hu : isU <;> cases hb0e : b0.1
    · have hrCF_eq : rCF = rC4 := by dsimp [rCF]; simp [hu, hb0e]; rw [← hrC4BE]; exact updateReg_self _ _
      rw [hrCF_eq]; exact ⟨2, by omega, (dpDet_single_branchZero_T hspC4 pC4 (by simp [hrC4IsU, hu])).trans
        (dpDet_single_branchZero_T (dp_inSpace_pc hspC4) pC5 (by simp [hrC4SE, hb0e]))⟩
    · have hrCF_eq : rCF = updateReg rC4 rBitE 1 := by dsimp [rCF]; simp [hu, hb0e]
      rw [hrCF_eq]; exact ⟨3, by omega, ((dpDet_single_branchZero_T hspC4 pC4 (by simp [hrC4IsU, hu])).trans
        (dpDet_single_branchZero_F (dp_inSpace_pc hspC4) pC5 (by simp [hrC4SE, hb0e]))).trans
        (dpDet_single_setConst (dp_inSpace_pc hspC4) pC6)⟩
    · have hrCF_eq : rCF = updateReg rC4 rBitE 0 := by dsimp [rCF]; simp [hu, hb0e]
      rw [hrCF_eq]; exact ⟨3, by omega, ((dpDet_single_branchZero_F hspC4 pC4 (by simp [hrC4IsU, hu])).trans
        (dpDet_single_branchZero_T (dp_inSpace_pc hspC4) pC8 (by simp [hrC4SE, hb0e]))).trans
        (dpDet_single_setConst (dp_inSpace_pc hspC4) pC9)⟩
    · have hrCF_eq : rCF = rC4 := by dsimp [rCF]; simp [hu, hb0e]; rw [← hrC4BE]; exact updateReg_self _ _
      rw [hrCF_eq]; exact ⟨2, by omega, (dpDet_single_branchZero_F hspC4 pC4 (by simp [hrC4IsU, hu])).trans
        (dpDet_single_branchZero_F (dp_inSpace_pc hspC4) pC8 (by simp [hrC4SE, hb0e]))⟩
  obtain ⟨tI, htI, sCI⟩ := sC02; obtain ⟨tH, htH, sCH⟩ := sC24; obtain ⟨tE, htE, sCE⟩ := sC4F
  have htot := ((((((sJ.trans sBS).trans sQ0).trans sA).trans sQ1).trans sA0).trans ((sCI.trans sCH).trans sCE))
  refine ⟨1 + 4 + tQ0 + 7 + tQ1 + 1 + (tI + tH + tE), by dsimp only [R, P] at *; omega,
    rCF, updateReg_same _ _ _,
    by dsimp [rCF, rC4]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitH, rBitE]; omega)), updateReg_same],
    by dsimp [rCF, rC4, rC2]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitI, rBitE]; omega)),
      updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rBitI, rBitH]; omega)), updateReg_same],
    fun r hr => by
      dsimp [rCF, rC4, rC2]; rw [updateReg_ne _ (hlt12 hr h12_BE),
        updateReg_ne _ (hlt12 hr h12_BH), updateReg_ne _ (hlt12 hr h12_BI), hrQ1_12 r hr],
    hspCF, htot⟩


end PNP.Ruzzo81AtlasComplexityHelpers
