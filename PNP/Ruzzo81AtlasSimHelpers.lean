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

/-!
# Ruzzo (1981) Simulation Helpers (`PNP.Ruzzo81AtlasSimHelpers`)

Extended-connection path verification (`runPath`) for `atmCircuit` together with the
deterministic word-machine model (`DetWordMachine`), backtracking DFS simulator (`dfsSim_spec`),
and simultaneous-resource inclusion `ATISP(T, S) ⊆ DetDSPACE(O(T + S + log n))`.
-/

set_option autoImplicit false

namespace PNP.Ruzzo81AtlasHelpers.AtmECEnv

open PNP.Ruzzo81UniformCircuitCore
open PNP.Ruzzo81CircuitATMSimulationCore
open PNP.Ruzzo81UniformNCCharacterizationTheorem
open PNP.Ruzzo81AtlasHelpers

local macro "len_simp" : tactic =>
  `(tactic| simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero,
    checkRegsPow2Chain_length, pcDispChain_length, zeroRegsChain_length, packRegsChain_length,
    peelWordBlock_length, pad20_length, buildArmTable_length])

private theorem ite_true_of {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_false_of {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem runPathLoop (E : AtmECEnv) (n' g h : Nat) (p : ConnPath)
    (hq : E.q = .path n' g p h) (ds : ConnPath) (W_rem t : Nat) (isNeg : Bool) (pc : Nat)
    (sRegs : Fin E.M.numRegs → Nat) (regs : Fin E.H.numRegs → Nat)
    (ps : PathState E isNeg t pc sRegs ds regs)
    (hW : (if isNeg then 0 else if regs E.rNeedCheck = 0 then 0 else 1) +
        (t % E.Bv + ds.length) / E.Bv ≤ W_rem) :
    let P := E.M.prog.length
    let oLoopTop := E.oPathInit + 6 * E.M.numRegs + 4
    let gCur := encAtmGate E.Wv E.qBv t isNeg pc sRegs
    ∃ (tL : Nat) (regs' : Fin E.H.numRegs → Nat),
      tL ≤ W_rem * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) +
          ds.length * (2 * P + E.M.numRegs + 30) + (if isNeg then 0 else 8 * E.L + 10) +
          (10 * E.M.numRegs * E.L + 22 * E.L + 7 * E.b + 5 * E.M.numRegs + 21) ∧
      Cfg.InSpace E.S'
        (if (atmCircuit E.M E.kT E.S E.n).followPath gCur ds = some h then 2 else 1, regs') ∧
      E.H.DetRunsTo E.x.length E.S' tL (oLoopTop, regs)
        (if (atmCircuit E.M E.kT E.S E.n).followPath gCur ds = some h then 2 else 1, regs') := by
  have hP := E.hbPath; unfold atmPathBlock at hP
  have hbnd := E.totalBits_bounds; have hL := E.totalBits_succ_le_L
  have hL3 : 3 ≤ E.L := three_le_logBound E.Z E.n
  let P := E.M.prog.length
  let oPreTop := E.oPathInit + 6 * E.M.numRegs + 3; let oLoopTop := oPreTop + 1
  let oLoopPop := oLoopTop + 6 * E.M.numRegs + 5
  let oStepDone := oLoopPop + 2 * P + 7; let oNegFinish := oStepDone + 11
  let oPathTab := oNegFinish + E.M.numRegs + 3; let oPathDone := oPathTab + 20 * P
  have pb12 := hP.append_left; have pb11 := pb12.append_left; have pb10 := pb11.append_left
  have pb9 := pb10.append_left; have pb8 := pb9.append_left; have pb7 := pb8.append_left
  have pb6 := pb7.append_left; have pb5 := pb6.append_left; have pb4 := pb5.append_left
  have pb3 := pb4.append_left; have pb2 := pb3.append_left
  have hbTopBlock := hb_at (off' := oPreTop) pb2.append_right (by len_simp; dsimp only [oPreTop]; omega)
  have hbPowTop : HasBlock E.H (oLoopTop + 5) (checkRegsPow2Chain E.rBound E.rTmp1 E.rTmp2 E.regAt 0 E.M.numRegs
    (oLoopTop + 5) 1) :=
    hb_at pb3.append_right (by len_simp; dsimp only [oLoopTop]; omega)
  have hbPopHead := hb_at (off' := oLoopPop) pb4.append_right (by len_simp; dsimp only [oLoopPop, oLoopTop]; omega)
  have hbDisp : HasBlock E.H (oLoopPop + 6) (pcDispChain E.rTmp1 20 P (oLoopPop + 6) oPathTab 1) :=
    hb_at pb5.append_right (by len_simp; dsimp only [oLoopPop, oLoopTop]; omega)
  have hbStepD := hb_at (off' :=
    oStepDone) pb6.append_right (by len_simp; dsimp only [oStepDone, oLoopPop, oLoopTop, P]; omega)
  have hbNegZ : HasBlock E.H oNegFinish (zeroRegsChain E.regAt 0 E.M.numRegs oNegFinish) :=
    hb_at pb7.append_right (by len_simp; dsimp only [oNegFinish, oStepDone, oLoopPop, oLoopTop, P]; omega)
  have hbNegTail := hb_at (off' := oNegFinish + E.M.numRegs) pb8.append_right
    (by len_simp; dsimp only [oNegFinish, oStepDone, oLoopPop, oLoopTop, P]; omega)
  have hbTab : HasBlock E.H oPathTab (buildArmTable (pathArmInstrs E.M E.H.numRegs E.hR_H oStepDone oNegFinish) 0 P
    oPathTab) :=
    hb_at pb9.append_right (by len_simp; dsimp only [oPathTab, oNegFinish, oStepDone, oLoopPop, oLoopTop, P]; omega)
  have hTabLen : (buildArmTable (pathArmInstrs E.M E.H.numRegs E.hR_H oStepDone oNegFinish) 0 P oPathTab).length =
    20 * P :=
    buildArmTable_length _ (fun pc off => pathArmInstrs_length E.M E.H.numRegs E.hR_H _ _ pc off) _ _ _
  have hbDHead := hb_at (off' := oPathDone) pb10.append_right
    (by len_simp; rw [hTabLen]; dsimp only [oPathDone, oPathTab, oNegFinish, oStepDone, oLoopPop, oLoopTop, P]; omega)
  have hbPeel : HasBlock E.H (oPathDone + 4) (peelWordBlock E.rCurPC E.rWork E.rQB E.rTmp1 E.rTmp2 (oPathDone + 4)
    (oPathDone + 19)) :=
    hb_at pb11.append_right
      (by len_simp; rw [hTabLen]; dsimp only [oPathDone, oPathTab, oNegFinish, oStepDone, oLoopPop, oLoopTop, P]; omega)
  have hbPack : HasBlock E.H (oPathDone + 19) (packRegsChain E.rWork E.rW E.rTmp1 E.rTmp2 E.regAt 0 E.M.numRegs
    (oPathDone + 19)) :=
    hb_at pb12.append_right
      (by len_simp; rw [hTabLen]; dsimp only [oPathDone, oPathTab, oNegFinish, oStepDone, oLoopPop, oLoopTop, P]; omega)
  have hbCmp : HasBlock E.H (oPathDone + 19 + 15 * E.M.numRegs)
      (cmpEqBlock E.rWork E.rH E.rTmp1 E.rTmp2 (oPathDone + 19 + 15 * E.M.numRegs) 2 1) :=
    hb_at hP.append_right
      (by len_simp; rw [hTabLen]; dsimp only [oPathDone, oPathTab, oNegFinish, oStepDone, oLoopPop, oLoopTop, P]; omega)
  have runLoop : ∀ (ds : ConnPath) (W_rem t : Nat) (isNeg : Bool) (pc : Nat)
      (sRegs : Fin E.M.numRegs → Nat) (regs : Fin E.H.numRegs → Nat),
      PathState E isNeg t pc sRegs ds regs →
      (if isNeg then 0 else if regs E.rNeedCheck = 0 then 0 else 1) + (t % E.Bv + ds.length) / E.Bv ≤ W_rem →
      let gCur := encAtmGate E.Wv E.qBv t isNeg pc sRegs
      ∃ (tL : Nat) (regs' : Fin E.H.numRegs → Nat),
        tL ≤ W_rem * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) +
            ds.length * (2 * P + E.M.numRegs + 30) + (if isNeg then 0 else 8 * E.L + 10) +
            (10 * E.M.numRegs * E.L + 22 * E.L + 7 * E.b + 5 * E.M.numRegs + 21) ∧
        Cfg.InSpace E.S' (if (atmCircuit E.M E.kT E.S E.n).followPath gCur ds = some h then 2 else 1, regs') ∧
        E.H.DetRunsTo E.x.length E.S' tL (oLoopTop, regs)
          (if (atmCircuit E.M E.kT E.S E.n).followPath gCur ds = some h then 2 else 1, regs') := by
    intro ds; induction ds with
    | nil =>
      intro W_rem t isNeg pc sRegs regs ps _
      have sg_lt : encAtmGate E.Wv E.qBv t isNeg pc sRegs < (atmCircuit E.M E.kT E.S E.n).size := by
        rw [atmCircuit_size]; exact encAtmGate_lt ps.ht_lt ps.hpc_lt ps.hsRegs_W
      have s0 := (Reach.refl (n := E.x.length) (ps.hsp oLoopTop)).bzT (hb_get? hbTopBlock (i := 1) rfl) ps.hrRemSteps
      obtain ⟨tD, rD, htD, hspD, sD⟩ :=
        E.runPathDone n' g h p hq isNeg t pc sRegs regs ps oPathDone hbDHead hbPeel hbPack hbCmp
      have hfp : ((atmCircuit E.M E.kT E.S E.n).followPath (encAtmGate E.Wv E.qBv t isNeg pc sRegs) [] = some h) =
          (encAtmGate E.Wv E.qBv t isNeg pc sRegs = h) := by
        unfold RuzzoCircuit.followPath; simp only [sg_lt, ↓reduceIte, Option.some.injEq]
      simp only [hfp]; exact ⟨1 + tD, rD, by omega, hspD, s0.run.trans sD⟩
    | cons d ds' ih =>
      intro W_rem t isNeg pc sRegs regs ps hW
      have g_lt : encAtmGate E.Wv E.qBv t isNeg pc sRegs < (atmCircuit E.M E.kT E.S E.n).size := by
        rw [atmCircuit_size]; exact encAtmGate_lt ps.ht_lt ps.hpc_lt ps.hsRegs_W
      have g_dec := decAtmGate_encAtmGate (W := E.Wv) (qBits := E.qBv) (t := t) (isNeg := isNeg) ps.hpc_lt ps.hsRegs_W
      have hw : atmSlotWidth E.M E.kT E.S E.n = E.Wv := rfl
      have hqB : atmQBits E.M = E.qBv := rfl
      have s1 := (Reach.refl (n := E.x.length) (ps.hsp oLoopTop)).bzF (hb_get? hbTopBlock (i :=
        1) rfl) (by rw [ps.hrRemSteps]; simp)
      have fail_none : ∀ {tL rL},
        (atmCircuit E.M E.kT E.S E.n).followPath (encAtmGate E.Wv E.qBv t isNeg pc sRegs) (d :: ds') = none →
          tL ≤ W_rem * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) +
            (d :: ds').length * (2 * P + E.M.numRegs + 30) + (if isNeg then 0 else 8 * E.L + 10) +
            (10 * E.M.numRegs * E.L + 22 * E.L + 7 * E.b + 5 * E.M.numRegs + 21) →
          Cfg.InSpace E.S' (1, rL) → E.H.DetRunsTo E.x.length E.S' tL (oLoopTop, regs) (1, rL) →
          ∃ tL' r', tL' ≤ W_rem * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) +
            (d :: ds').length * (2 * P + E.M.numRegs + 30) + (if isNeg then 0 else 8 * E.L + 10) +
            (10 * E.M.numRegs * E.L + 22 * E.L + 7 * E.b + 5 * E.M.numRegs + 21) ∧
            Cfg.InSpace E.S' (if (atmCircuit E.M E.kT E.S E.n).followPath (encAtmGate E.Wv E.qBv t isNeg pc sRegs) (d
              :: ds') = some h then 2 else 1, r') ∧
            E.H.DetRunsTo E.x.length E.S' tL' (oLoopTop, regs)
              (if (atmCircuit E.M E.kT E.S E.n).followPath (encAtmGate E.Wv E.qBv t isNeg pc sRegs) (d :: ds') =
                some h then 2 else 1, r') :=
        fun hn htL hsL sL => by
          have hne : ¬ ((none : Option Nat) = some h) := by simp
          simp only [hn, hne, ↓reduceIte]; exact ⟨_, _, htL, hsL, sL⟩
      have follow_inact : ∀ (isN : Bool) (hi : isN =
        true ∨ ¬ (t + 1 < 2 ^ E.kTv) ∨ ¬ atmGateActive E.M E.kT E.S E.n t false pc sRegs),
          (atmCircuit E.M E.kT E.S E.n).followPath (encAtmGate E.Wv E.qBv t isN pc sRegs) (d :: ds') = none := by
        intro isN hi
        unfold RuzzoCircuit.followPath RuzzoCircuit.followDir
        have hdec : decAtmGate (atmSlotWidth E.M E.kT E.S E.n) (atmQBits E.M) E.M.numRegs
            (encAtmGate E.Wv E.qBv t isN pc sRegs) = (t, isN, pc, sRegs) :=
          decAtmGate_encAtmGate (W := E.Wv) (qBits := E.qBv) ps.hpc_lt ps.hsRegs_W
        have hg_k : ((atmCircuit E.M E.kT E.S E.n).gate (encAtmGate E.Wv E.qBv t isN pc sRegs)).kind = .constFalse ∨
            ∃ idx, ((atmCircuit E.M E.kT E.S E.n).gate (encAtmGate E.Wv E.qBv t isN pc sRegs)).kind = .input idx := by
          cases isN
          · refine Or.inl (atmGateKind_constFalse_of_inact E.M E.kT E.S E.n _ ?_)
            rcases hi with htf | ht | ha
            · cases htf
            · exact Or.inl ⟨by rw [hdec], by rw [hdec]; exact ht⟩
            · exact Or.inr (by rw [hdec]; exact ha)
          · rcases atmGateKind_neg E.M E.kT E.S E.n _ E.hR_pos (by rw [hdec]) with h1 | h2
            · exact Or.inr ⟨_, h1⟩
            · exact Or.inl h2
        rcases hg_k with hk | ⟨idx, hk⟩ <;> simp [hk]
      cases hNeg : isNeg
      · have s2 := s1.bzT (hb_get? hbTopBlock (i := 2) rfl) (by rw [ps.hrNeg, hNeg]; rfl)
        by_cases hrt : regs E.rRemT = 0
        · have ht1_false : ¬ (t + 1 < 2 ^ E.kTv) := by rw [ps.hrRemT] at hrt; omega
          have hn := follow_inact false (Or.inr (Or.inl ht1_false))
          subst hNeg; exact fail_none hn (by omega) (ps.hsp 1) (s2.bzT (hb_get? hbTopBlock (i := 3) rfl) hrt).run
        · have ht1 : t + 1 < 2 ^ E.kTv := by rw [ps.hrRemT] at hrt; omega
          have s3 := s2.bzF (hb_get? hbTopBlock (i := 3) rfl) hrt
          have psF : PathState E false t pc sRegs (d :: ds') regs := hNeg ▸ ps
          obtain ⟨tA, wUsed, rArm, hwUsed, htA, hPopRes⟩ := E.runPathPop oLoopTop oLoopPop oPathTab
            (by dsimp [oLoopPop]; omega) (p_at hbTopBlock (i := 4) rfl (by dsimp [oLoopTop]))
            (p_at hbTopBlock (i :=
              5) rfl (by dsimp [oLoopTop])) hbPowTop hbPopHead hbDisp W_rem t pc sRegs d ds' regs psF
            (by simpa [hNeg] using hW) ht1
          rcases hPopRes with ⟨hnact, hspF, sF⟩ | ⟨hact, spArm, hrA_Dir, hW_rem', hW_neg', sArm0⟩
          · have hn := follow_inact false (Or.inr (Or.inr hnact))
            subst hNeg; exact fail_none hn (by
              have hW' : (if regs E.rNeedCheck = 0 then 0 else 1) + (t % E.Bv + (d :: ds').length) / E.Bv ≤ W_rem := by
                simpa only [Bool.false_eq_true, ↓reduceIte] using hW
              have hwu_W : wUsed ≤ W_rem := Nat.le_trans hwUsed (Nat.le_trans (Nat.le_add_right _ _) hW')
              have h1 := Nat.mul_le_mul_right (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) hwu_W
              have h2 : 2 * E.M.prog.length + E.M.numRegs + 30 ≤ (d :: ds').length * (2 * P + E.M.numRegs + 30) := by
                dsimp [P]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
              dsimp only [Bool.false_eq_true, ↓reduceIte] at *; omega) hspF (s3.run.trans sF)
          · subst hNeg
            have hrA_Dir' : (match d with | .left => rArm E.rDir = 0 | .right => rArm E.rDir ≠ 0) := by
              cases d <;> simp [hrA_Dir]
            have hpcP : pc < P := hact.1; have henv := hact.2
            have hlt_S0_step : ∀ i : Fin E.M.numRegs, sRegs i < 2 ^ (E.S0v + t % E.Bv + 1) := spArm.hs_env1
            have hbArm : HasBlock E.H (oPathTab + 20 * pc)
                (pathArmInstrs E.M E.H.numRegs E.hR_H oStepDone oNegFinish pc (oPathTab + 20 * pc)) := by
              simpa using buildArmTable_hasBlock (pathArmInstrs E.M E.H.numRegs E.hR_H oStepDone oNegFinish)
                (fun j off => pathArmInstrs_length E.M E.H.numRegs E.hR_H oStepDone oNegFinish j off) P 0 oPathTab pc
                  hpcP hbTab
            have runNormal : ∀ {tArm pc' : Nat} {sRegs' : Fin E.M.numRegs → Nat} {rNext : Fin E.H.numRegs → Nat},
                tArm ≤ 2 → E.StepPre t pc' sRegs' ds' rNext →
                E.H.DetRunsTo E.x.length E.S' tArm (oPathTab + 20 * pc, rArm) (oStepDone, rNext) →
                (atmCircuit E.M E.kT E.S E.n).followDir (encAtmGate E.Wv E.qBv t false pc sRegs) d =
                  some (encAtmGate E.Wv E.qBv (t + 1) false pc' sRegs') →
                ∃ (tL' : Nat) (r' : Fin E.H.numRegs → Nat),
                  tL' ≤ W_rem * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) +
                    (d :: ds').length * (2 * P + E.M.numRegs + 30) + (8 * E.L + 10) +
                    (10 * E.M.numRegs * E.L + 22 * E.L + 7 * E.b + 5 * E.M.numRegs + 21) ∧
                  Cfg.InSpace E.S' (if (atmCircuit E.M E.kT E.S E.n).followPath
                    (encAtmGate E.Wv E.qBv t false pc sRegs) (d :: ds') = some h then 2 else 1, r') ∧
                  E.H.DetRunsTo E.x.length E.S' tL' (oLoopTop, regs)
                    (if (atmCircuit E.M E.kT E.S E.n).followPath
                      (encAtmGate E.Wv E.qBv t false pc sRegs) (d :: ds') = some h then 2 else 1, r') := by
              intro tArm pc' sRegs' rNext htArm spN sArm hdir
              obtain ⟨tS, rTop, htS, psTop, hWTop, sSD⟩ :=
                E.runStepDone oStepDone oLoopTop hbStepD t pc' sRegs' ds' rNext spN
              have hW' : (if regs E.rNeedCheck = 0 then 0 else 1) + (t % E.Bv + (ds'.length + 1)) / E.Bv ≤ W_rem := by
                simpa only [Bool.false_eq_true, ↓reduceIte, List.length_cons] using hW
              have hW_rem_sub : (t % E.Bv + (ds'.length + 1)) / E.Bv ≤ W_rem - wUsed := by
                split_ifs at hwUsed hW' <;> omega
              have hwu_W : wUsed ≤ W_rem := by
                have hdiv0 : 0 ≤ (t % E.Bv + (ds'.length + 1)) / E.Bv := Nat.zero_le _
                split_ifs at hwUsed hW' <;> omega
              obtain ⟨tTail, rEnd, htTail, hspEnd, sTail⟩ :=
                ih (W_rem - wUsed) (t + 1) false pc' sRegs' rTop psTop
                  (by simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_trans hWTop hW_rem_sub)
              have hfp' : (atmCircuit E.M E.kT E.S E.n).followPath (encAtmGate E.Wv E.qBv t false pc sRegs) (d :: ds') =
                  (atmCircuit E.M E.kT E.S E.n).followPath (encAtmGate E.Wv E.qBv (t + 1) false pc' sRegs') ds' := by
                rw [RuzzoCircuit.followPath, hdir]
              rw [hfp']
              have hW_mul : (W_rem - wUsed) * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) +
                  wUsed * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) ≤
                    W_rem * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) := by
                rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
              have hlen_mul : (d :: ds').length * (2 * P + E.M.numRegs + 30) =
                  ds'.length * (2 * P + E.M.numRegs + 30) + (2 * P + E.M.numRegs + 30) := by
                rw [List.length_cons, Nat.succ_mul]
              simp only [Bool.false_eq_true, ↓reduceIte] at htTail
              refine ⟨(3 + tA) + tArm + tS + tTail, rEnd, by omega, hspEnd, ?_⟩
              rw [show (3 + tA) + tArm + tS + tTail = 0 + 1 + 1 + 1 + tA + (tArm + tS) + tTail by omega]
              exact ((s3.run.trans sArm0).trans (sArm.trans sSD)).trans sTail
            have hget : E.M.prog[pc]? = some E.M.prog[pc] := List.getElem?_eq_getElem hpcP
            have hk_false := E.atmCircuitGate_active_false_kind hact ht1 ps.hpc_lt ps.hsRegs_W
            change ((atmCircuit E.M E.kT E.S E.n).gate (encAtmGate E.Wv E.qBv t false pc sRegs)).kind = _ at hk_false
            cases hM : E.M.prog[pc]? with
            | none => rw [hM] at hget; cases hget
            | some ins =>
                have hfail_none : ((atmCircuit E.M E.kT E.S E.n).followDir (encAtmGate E.Wv E.qBv t false pc sRegs) d =
                  none) →
                    pathArmInstrs E.M E.H.numRegs E.hR_H oStepDone oNegFinish pc (oPathTab + 20 * pc) =
                      pad20 [.goto 1] →
                    ∃ (tL' : Nat) (r' : Fin E.H.numRegs → Nat),
                      tL' ≤ W_rem * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) +
                        (d :: ds').length * (2 * P + E.M.numRegs + 30) + (8 * E.L + 10) +
                        (10 * E.M.numRegs * E.L + 22 * E.L + 7 * E.b + 5 * E.M.numRegs + 21) ∧
                      Cfg.InSpace E.S' (if (atmCircuit E.M E.kT E.S E.n).followPath
                        (encAtmGate E.Wv E.qBv t false pc sRegs) (d :: ds') = some h then 2 else 1, r') ∧
                      E.H.DetRunsTo E.x.length E.S' tL' (oLoopTop, regs)
                        (if (atmCircuit E.M E.kT E.S E.n).followPath
                          (encAtmGate E.Wv E.qBv t false pc sRegs) (d :: ds') = some h then 2 else 1, r') := by
                  intro hfd harm
                  have hn : (atmCircuit E.M E.kT E.S E.n).followPath (encAtmGate E.Wv E.qBv t false pc sRegs) (d ::
                    ds') = none := by
                    rw [RuzzoCircuit.followPath, hfd]
                  rw [harm] at hbArm
                  have sJ := (Reach.refl (n := E.x.length) (inSpace_pc spArm.hsp)).goto (hb_get? hbArm.append_left (i :=
                    0) rfl)
                  have hW' : (if regs E.rNeedCheck = 0 then 0 else 1) + (t % E.Bv + (ds'.length + 1)) / E.Bv ≤ W_rem :=
                    by
                    simpa only [Bool.false_eq_true, ↓reduceIte, List.length_cons] using hW
                  have hwu_W : wUsed ≤ W_rem := by
                    have hdiv0 : 0 ≤ (t % E.Bv + (ds'.length + 1)) / E.Bv := Nat.zero_le _
                    split_ifs at hwUsed hW' <;> omega
                  have hW_mul : wUsed * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) ≤
                    W_rem * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) :=
                    Nat.mul_le_mul_right _ hwu_W
                  have hlen_mul : 2 * P + E.M.numRegs + 30 ≤ (d :: ds').length * (2 * P + E.M.numRegs + 30) := by
                    simp only [List.length_cons]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos ds'.length)
                  have hfail := fail_none hn (by omega) sJ.hsp ((s3.run.trans sArm0).trans sJ.run)
                  simpa only [Bool.false_eq_true, ↓reduceIte] using hfail
                have hr0 : Reach E.H E.x.length E.S' (oPathTab + 20 * pc, rArm) 0 (oPathTab + 20 * pc) rArm :=
                  Reach.refl (inSpace_pc spArm.hsp)
                have runBr : ∀ (b1 : Instr E.H.numRegs) (q1 q2 : Nat)
                    (h12 : pathArmInstrs E.M E.H.numRegs E.hR_H oStepDone oNegFinish pc (oPathTab + 20 * pc) =
                      pad20 [b1, .setConst E.rCurPC q1 oStepDone, .setConst E.rCurPC q2 oStepDone])
                    (qc : Nat) (hqc : qc < 2 ^ E.qBv)
                    (sJ : E.H.DetRunsTo E.x.length E.S' 2 (oPathTab + 20 * pc, rArm) (oStepDone,
                      updateReg rArm E.rCurPC qc))
                    (hdir : (atmCircuit E.M E.kT E.S E.n).followDir (encAtmGate E.Wv E.qBv t false pc sRegs) d =
                      some (encAtmGate E.Wv E.qBv (t + 1) false qc sRegs)),
                    ∃ (tL' : Nat) (r' : Fin E.H.numRegs → Nat),
                      tL' ≤ W_rem * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) +
                        (d :: ds').length * (2 * P + E.M.numRegs + 30) + (8 * E.L + 10) +
                        (10 * E.M.numRegs * E.L + 22 * E.L + 7 * E.b + 5 * E.M.numRegs + 21) ∧
                      Cfg.InSpace E.S' (if (atmCircuit E.M E.kT E.S E.n).followPath
                        (encAtmGate E.Wv E.qBv t false pc sRegs) (d :: ds') = some h then 2 else 1, r') ∧
                      E.H.DetRunsTo E.x.length E.S' tL' (oLoopTop, regs)
                        (if (atmCircuit E.M E.kT E.S E.n).followPath
                          (encAtmGate E.Wv E.qBv t false pc sRegs) (d :: ds') = some h then 2 else 1, r') :=
                  fun _ _ _ _ qc hqc sJ hdir => runNormal (le_refl _) (spArm.updPC qc hqc) sJ hdir
                have runUnary : ∀ (dstR : Fin E.M.numRegs) (val q' : Nat) (ins0 : Instr E.H.numRegs),
                    val < 2 ^ (E.S0v + t % E.Bv + 1) →
                    pathArmInstrs E.M E.H.numRegs E.hR_H oStepDone oNegFinish pc (oPathTab + 20 * pc) =
                      pad20 [ins0, .setConst E.rCurPC (clampPC E.M q') oStepDone] →
                    (E.H.prog[oPathTab + 20 * pc]? = some ins0 →
                      E.H.stepNext E.x.length (oPathTab + 20 * pc, rArm) = .det (oPathTab + 20 * pc + 1,
                        updateReg rArm (E.regAt dstR.1) val)) →
                    (atmCircuit E.M E.kT E.S E.n).followDir (encAtmGate E.Wv E.qBv t false pc sRegs) d =
                      some (encAtmGate E.Wv E.qBv (t + 1) false (clampPC E.M q') (updateReg sRegs dstR val)) →
                    ∃ (tL' : Nat) (r' : Fin E.H.numRegs → Nat),
                      tL' ≤ W_rem * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) +
                        (d :: ds').length * (2 * P + E.M.numRegs + 30) + (8 * E.L + 10) +
                        (10 * E.M.numRegs * E.L + 22 * E.L + 7 * E.b + 5 * E.M.numRegs + 21) ∧
                      Cfg.InSpace E.S' (if (atmCircuit E.M E.kT E.S E.n).followPath
                        (encAtmGate E.Wv E.qBv t false pc sRegs) (d :: ds') = some h then 2 else 1, r') ∧
                      E.H.DetRunsTo E.x.length E.S' tL' (oLoopTop, regs)
                        (if (atmCircuit E.M E.kT E.S E.n).followPath
                          (encAtmGate E.Wv E.qBv t false pc sRegs) (d :: ds') = some h then 2 else 1, r') := by
                  intro dstR val q' ins0 hval_lt harm hstep hdir
                  have hmod : t % E.Bv < E.Bv := Nat.mod_lt _ (Nat.two_pow_pos _)
                  have hWL : E.Wv ≤ E.L := E.totalBits_le_parts.1
                  have hW_def : E.S0v + E.Bv = E.Wv := E.totalBits_bounds.2.2.1
                  have hS0' : E.S0v + t % E.Bv + 1 ≤ E.L := by omega
                  have hval_S' : val < 2 ^ E.S' := Nat.lt_trans hval_lt (E.pow_le_pow_S' hS0')
                  rw [harm] at hbArm
                  have p0 := hb_get? hbArm.append_left (i := 0) rfl
                  have p1 := hb_get? hbArm.append_left (i := 1) rfl
                  have s1 := hr0.step (hstep p0) (inSpace_update hr0.hsp hval_S')
                  have sJ := s1.setConst p1 (Nat.lt_trans (clampPC_lt _ _) (E.pow_le_pow_S' (by omega)))
                  exact runNormal (le_refl _) (spArm.updSlotPC dstR val (clampPC E.M q') hval_lt (clampPC_lt _ _))
                    sJ.run hdir
                have hfd_base := E.followDir_atmCircuit_active_false hact ht1 ps.hpc_lt ps.hsRegs_W d
                match ins with
                | .accept =>
                  exact hfail_none (by simpa [hM] using hfd_base) (by simp [pathArmInstrs, hM])
                | .reject =>
                  exact hfail_none (by simpa [hM] using hfd_base) (by simp [pathArmInstrs, hM])
                | .goto q =>
                  have harm : pathArmInstrs E.M E.H.numRegs E.hR_H oStepDone oNegFinish pc (oPathTab + 20 * pc) =
                      pad20 [.setConst E.rCurPC (clampPC E.M q) oStepDone] := by simp [pathArmInstrs, hM]
                  rw [harm] at hbArm
                  have sJ := hr0.setConst (hb_get? hbArm.append_left (i :=
                    0) rfl) (Nat.lt_trans (clampPC_lt _ _) (E.pow_le_pow_S' (by omega)))
                  exact runNormal (by omega) (spArm.updPC _ (clampPC_lt _ _)) sJ.run (by simpa [hM] using hfd_base)
                | .branchExist q₀ q₁ | .branchUniv q₀ q₁ =>
                  have harm : pathArmInstrs E.M E.H.numRegs E.hR_H oStepDone oNegFinish pc (oPathTab + 20 * pc) =
                      pad20 [.branchZero E.rDir (oPathTab + 20 * pc + 1) (oPathTab + 20 * pc + 2),
                        .setConst E.rCurPC (clampPC E.M q₀) oStepDone, .setConst E.rCurPC (clampPC E.M q₁) oStepDone] :=
                          by simp [pathArmInstrs, hM]
                  rw [harm] at hbArm
                  let qc := match d with | .left => clampPC E.M q₀ | .right => clampPC E.M q₁
                  have sJ : E.H.DetRunsTo E.x.length E.S' 2 (oPathTab + 20 * pc, rArm) (oStepDone,
                    updateReg rArm E.rCurPC qc) := by
                    cases hd : d
                    · have hdir0 : rArm E.rDir = 0 := by rw [hd] at hrA_Dir'; exact hrA_Dir'
                      have hstep1 := ((hr0.bzT (hb_get? hbArm.append_left (i := 0) rfl) hdir0).setConst
                        (hb_get? hbArm.append_left (i :=
                          1) rfl) (Nat.lt_trans (clampPC_lt _ _) (E.pow_le_pow_S' (by omega)))).run
                      simpa only [qc, hd] using hstep1
                    · have hdir1 : rArm E.rDir ≠ 0 := by rw [hd] at hrA_Dir'; exact hrA_Dir'
                      have hstep1 := ((hr0.bzF (hb_get? hbArm.append_left (i := 0) rfl) hdir1).setConst
                        (hb_get? hbArm.append_left (i :=
                          2) rfl) (Nat.lt_trans (clampPC_lt _ _) (E.pow_le_pow_S' (by omega)))).run
                      simpa only [qc, hd] using hstep1
                  exact runBr _ _ _ harm qc (by cases d <;> exact clampPC_lt _ _) sJ
                    (by dsimp only [qc]; rw [hfd_base, hM]; rfl)
                | .branchZero r qZ qP =>
                  have harm : pathArmInstrs E.M E.H.numRegs E.hR_H oStepDone oNegFinish pc (oPathTab + 20 * pc) =
                      pad20 [.branchZero (E.regAt r.1) (oPathTab + 20 * pc + 1) (oPathTab + 20 * pc + 2),
                        .setConst E.rCurPC (clampPC E.M qZ) oStepDone, .setConst E.rCurPC (clampPC E.M qP) oStepDone] :=
                          by
                    simp [pathArmInstrs, hM]; rfl
                  rw [harm] at hbArm
                  let qc := if sRegs r == 0 then clampPC E.M qZ else clampPC E.M qP
                  have sJ : E.H.DetRunsTo E.x.length E.S' 2 (oPathTab + 20 * pc, rArm) (oStepDone,
                    updateReg rArm E.rCurPC qc) := by
                    by_cases hz : sRegs r = 0
                    · simpa [qc, hz] using ((hr0.bzT (hb_get? hbArm.append_left (i :=
                      0) rfl) (by rw [spArm.hrSlots r.1 r.2, hz])).setConst
                        (hb_get? hbArm.append_left (i :=
                          1) rfl) (Nat.lt_trans (clampPC_lt _ _) (E.pow_le_pow_S' (by omega)))).run
                    · simpa [qc, beq_false_of_ne hz] using ((hr0.bzF (hb_get? hbArm.append_left (i := 0) rfl)
                        (by rw [spArm.hrSlots r.1 r.2]; exact hz)).setConst (hb_get? hbArm.append_left (i := 2) rfl)
                        (Nat.lt_trans (clampPC_lt _ _) (E.pow_le_pow_S' (by omega)))).run
                  exact runBr _ _ _ harm qc (by dsimp only [qc]; split_ifs <;> exact clampPC_lt _ _) sJ
                    (by simpa [hM, qc] using hfd_base)
                | .branchOdd r qE qO =>
                  have harm : pathArmInstrs E.M E.H.numRegs E.hR_H oStepDone oNegFinish pc (oPathTab + 20 * pc) =
                      pad20 [.branchOdd (E.regAt r.1) (oPathTab + 20 * pc + 1) (oPathTab + 20 * pc + 2),
                        .setConst E.rCurPC (clampPC E.M qE) oStepDone, .setConst E.rCurPC (clampPC E.M qO) oStepDone] :=
                          by
                    simp [pathArmInstrs, hM]; rfl
                  rw [harm] at hbArm
                  let qc := if sRegs r % 2 == 1 then clampPC E.M qO else clampPC E.M qE
                  have sJ : E.H.DetRunsTo E.x.length E.S' 2 (oPathTab + 20 * pc, rArm) (oStepDone,
                    updateReg rArm E.rCurPC qc) := by
                    by_cases ho : sRegs r % 2 = 1
                    · simpa [qc, ho] using ((hr0.boO (hb_get? hbArm.append_left (i := 0) rfl)
                        (by rw [spArm.hrSlots r.1 r.2]; exact ho)).setConst
                        (hb_get? hbArm.append_left (i :=
                          2) rfl) (Nat.lt_trans (clampPC_lt _ _) (E.pow_le_pow_S' (by omega)))).run
                    · have hev : sRegs r % 2 = 0 := by omega
                      simpa [qc, hev] using ((hr0.boE (hb_get? hbArm.append_left (i := 0) rfl)
                        (by rw [spArm.hrSlots r.1 r.2]; exact hev)).setConst
                        (hb_get? hbArm.append_left (i :=
                          1) rfl) (Nat.lt_trans (clampPC_lt _ _) (E.pow_le_pow_S' (by omega)))).run
                  exact runBr _ _ _ harm qc (by dsimp only [qc]; split_ifs <;> exact clampPC_lt _ _) sJ
                    (by simpa [hM, qc] using hfd_base)
                | .setConst dst v q =>
                  exact runUnary dst v q (.setConst (E.regAt dst.1) v (oPathTab + 20 * pc + 1))
                    (Nat.lt_of_lt_of_le (E.M.setConst_lt_constBound (List.mem_of_getElem? hM))
                      (Nat.pow_le_pow_right (by omega) (by dsimp [S0v, atmS0]; omega)))
                    (by simp [pathArmInstrs, hM]; rfl)
                    (fun p0 => by unfold RuzzoATM.stepNext; rw [p0])
                    (by simpa [hM] using hfd_base)
                | .copy dst src q =>
                  exact runUnary dst (sRegs src) q (.copy (E.regAt dst.1) (E.regAt src.1) (oPathTab + 20 * pc + 1))
                    (hlt_S0_step _) (by simp [pathArmInstrs, hM]; rfl)
                    (fun p0 => by unfold RuzzoATM.stepNext; rw [p0]; dsimp only; rw [spArm.hrSlots src.1 src.2])
                    (by simpa [hM] using hfd_base)
                | .loadLen dst q =>
                  exact runUnary dst E.n q (.loadLen (E.regAt dst.1) (oPathTab + 20 * pc + 1))
                    (Nat.lt_of_lt_of_le (lt_two_pow_bitWidth E.n)
                      (Nat.pow_le_pow_right (by omega) (by dsimp [S0v, atmS0]; omega)))
                    (by simp [pathArmInstrs, hM]; rfl)
                    (fun p0 => by unfold RuzzoATM.stepNext; rw [p0, E.hx_len])
                    (by simpa [hM] using hfd_base)
                | .shlBit dst bit q =>
                  exact runUnary dst (2 * sRegs dst + bit.toNat) q (.shlBit (E.regAt dst.1) bit (oPathTab + 20 * pc +
                    1))
                    (by have : bit.toNat ≤ 1 := by cases bit <;> simp
                        have hs := henv dst; change sRegs dst < 2 ^ (E.S0v + t % E.Bv) at hs; rw [Nat.pow_succ]; omega)
                    (by simp [pathArmInstrs, hM]; rfl)
                    (fun p0 => by unfold RuzzoATM.stepNext; rw [p0]; dsimp only; rw [spArm.hrSlots dst.1 dst.2])
                    (by simpa [hM] using hfd_base)
                | .shr dst q =>
                  exact runUnary dst (sRegs dst / 2) q (.shr (E.regAt dst.1) (oPathTab + 20 * pc + 1))
                    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hlt_S0_step _))
                    (by simp [pathArmInstrs, hM]; rfl)
                    (fun p0 => by unfold RuzzoATM.stepNext; rw [p0]; dsimp only; rw [spArm.hrSlots dst.1 dst.2])
                    (by simpa [hM] using hfd_base)
                | .inc dst q =>
                  exact runUnary dst (sRegs dst + 1) q (.inc (E.regAt dst.1) (oPathTab + 20 * pc + 1))
                    (by have hs := henv dst; change sRegs dst < 2 ^ (E.S0v + t % E.Bv) at hs; rw [Nat.pow_succ]; omega)
                    (by simp [pathArmInstrs, hM]; rfl)
                    (fun p0 => by unfold RuzzoATM.stepNext; rw [p0]; dsimp only; rw [spArm.hrSlots dst.1 dst.2])
                    (by simpa [hM] using hfd_base)
                | .dec dst q =>
                  exact runUnary dst (sRegs dst - 1) q (.dec (E.regAt dst.1) (oPathTab + 20 * pc + 1))
                    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hlt_S0_step _))
                    (by simp [pathArmInstrs, hM]; rfl)
                    (fun p0 => by unfold RuzzoATM.stepNext; rw [p0]; dsimp only; rw [spArm.hrSlots dst.1 dst.2])
                    (by simpa [hM] using hfd_base)
                | .checkInputBit idx isExp oob =>
                  have hW' : (if regs E.rNeedCheck = 0 then 0 else 1) + (t % E.Bv + (ds'.length + 1)) / E.Bv ≤ W_rem :=
                    by
                    simpa only [Bool.false_eq_true, ↓reduceIte, List.length_cons] using hW
                  have hwu_W : wUsed ≤ W_rem := by
                    have hdiv0 : 0 ≤ (t % E.Bv + (ds'.length + 1)) / E.Bv := Nat.zero_le _
                    split_ifs at hwUsed hW' <;> omega
                  have hW_mul1 : wUsed * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) ≤
                    W_rem * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) :=
                    Nat.mul_le_mul_right _ hwu_W
                  have hW_mul2 : (W_rem - wUsed) * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) +
                      wUsed * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) ≤
                        W_rem * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) := by
                    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
                  have hlen_mul : (d :: ds').length * (2 * P + E.M.numRegs + 30) =
                      ds'.length * (2 * P + E.M.numRegs + 30) + (2 * P + E.M.numRegs + 30) := by
                    rw [List.length_cons, Nat.succ_mul]
                  have hlen_ge : 2 * P + E.M.numRegs + 30 ≤ (d :: ds').length * (2 * P + E.M.numRegs + 30) := by omega
                  cases isExp
                  · have harm : pathArmInstrs E.M E.H.numRegs E.hR_H oStepDone oNegFinish pc (oPathTab + 20 * pc) =
                        pad20 (([.branchZero E.rDir (oPathTab + 20 * pc + 1) 1] ++
                          cmpLtBlock (E.regAt idx.1) E.rN E.rTmp1 E.rTmp2 E.rFlag
                            (oPathTab + 20 * pc + 1) (oPathTab + 20 * pc + 14) 1) ++
                          [.copy E.rWork (E.regAt idx.1) (oPathTab + 20 * pc + 15),
                            .setConst E.rIsNeg 1 (oPathTab + 20 * pc + 16),
                           .setConst E.rCurPC 0 (oPathTab + 20 * pc + 17), .goto oNegFinish]) := by
                      simp [pathArmInstrs, hM]; rfl
                    rw [harm] at hbArm
                    have hbA := hbArm.append_left
                    have p0 := hb_get? hbA.append_left.append_left (i := 0) rfl
                    cases d
                    · have hrD0 : rArm E.rDir = 0 := hrA_Dir'
                      have sB0 := hr0.bzT p0 hrD0
                      obtain ⟨hnot, tF, htF, rF, hspF, sF⟩ | ⟨hlt_n, tN, htN, rNeg, psNeg, sN⟩ :=
                        E.runPathCheckNeg oLoopTop oNegFinish (oPathTab + 20 * pc) hbNegZ hbNegTail t pc sRegs henv ds'
                          idx rArm spArm
                          (hb_at hbA.append_left.append_right (by simp)) (hb_at hbA.append_right (by simp)) sB0.hsp
                      · have hn : (atmCircuit E.M E.kT E.S E.n).followPath (encAtmGate E.Wv E.qBv t false pc sRegs)
                            (.left :: ds') = none := by
                          rw [RuzzoCircuit.followPath]; have hfd := hfd_base
                          rw [hM] at hfd; simp [hnot] at hfd; rw [hfd]
                        exact fail_none hn (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) hspF
                          ((s3.run.trans sArm0).trans (sB0.run.trans sF))
                      · obtain ⟨tTail, rEnd, htTail, hspEnd, sTail⟩ :=
                          ih (W_rem - wUsed) (t + 1) true 0 _ rNeg psNeg
                            (by simp only [↓reduceIte, Nat.zero_add]; exact hW_neg')
                        have hfp' : (atmCircuit E.M E.kT E.S E.n).followPath (encAtmGate E.Wv E.qBv t false pc sRegs)
                            (.left :: ds') =
                            (atmCircuit E.M E.kT E.S E.n).followPath (encAtmGate E.Wv E.qBv (t + 1) true 0
                              (fun (i : Fin E.M.numRegs) => if i.1 = 0 then sRegs idx else 0)) ds' := by
                          rw [RuzzoCircuit.followPath]; have hfd := hfd_base
                          rw [hM] at hfd; simp [hlt_n] at hfd; rw [hfd]
                        simp only [↓reduceIte, Nat.add_zero] at htTail
                        have htEx : (3 + tA) + 1 + tN + tTail ≤ W_rem * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) +
                            (Dir.left :: ds').length * (2 * P + E.M.numRegs + 30) + (8 * E.L + 10) +
                            (10 * E.M.numRegs * E.L + 22 * E.L + 7 * E.b + 5 * E.M.numRegs + 21) := by omega
                        have hspEx : Cfg.InSpace E.S' (if (atmCircuit E.M E.kT E.S E.n).followPath
                            (encAtmGate E.Wv E.qBv t false pc sRegs) (.left :: ds') = some h then 2 else 1, rEnd) := by
                          rw [hfp']; exact hspEnd
                        have hsEx : E.H.DetRunsTo E.x.length E.S' ((3 + tA) + 1 + tN + tTail) (oLoopTop, regs)
                            (if (atmCircuit E.M E.kT E.S E.n).followPath (encAtmGate E.Wv E.qBv t false pc sRegs)
                              (.left :: ds') = some h then 2 else 1, rEnd) := by
                          rw [show (3 + tA) + 1 + tN + tTail = 0 + 1 + 1 + 1 + tA + (1 + tN) + tTail by omega, hfp']
                          exact ((s3.run.trans sArm0).trans (sB0.run.trans sN)).trans sTail
                        exact ⟨(3 + tA) + 1 + tN + tTail, rEnd, htEx, hspEx, hsEx⟩
                    · have hrD1 : rArm E.rDir ≠ 0 := hrA_Dir'
                      have sB0 := hr0.bzF p0 hrD1
                      have hn : (atmCircuit E.M E.kT E.S E.n).followPath (encAtmGate E.Wv E.qBv t false pc sRegs)
                          (.right :: ds') = none := by
                        rw [RuzzoCircuit.followPath]; have hfd := hfd_base
                        rw [hM] at hfd; simp only [Bool.false_eq_true, ↓reduceIte] at hfd
                        by_cases hlt_n : sRegs idx < E.n <;> simp [hlt_n] at hfd <;> rw [hfd]
                      exact fail_none hn
                        (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) sB0.hsp
                        ((s3.run.trans sArm0).trans sB0.run)
                  · exact hfail_none (by simpa [hM] using hfd_base) (by simp [pathArmInstrs, hM])
      · have hn := follow_inact true (Or.inl rfl)
        have s2 := s1.bzF (hb_get? hbTopBlock (i := 2) rfl) (by rw [ps.hrNeg, hNeg]; decide)
        subst hNeg; exact fail_none hn (by omega) s2.hsp s2.run
  exact runLoop ds W_rem t isNeg pc sRegs regs ps hW

private theorem runPath_time_le (R P L pLen b tChk tL : Nat) (hL3 : 3 ≤ L) (hpL : pLen ≤ L)
    (htChk : tChk ≤ 3 * R * L + 4 * R)
    (htL : tL ≤ (2 * R) * (3 * R * L + 4 * R) + pLen * (2 * P + R + 30) + (8 * L + 10) +
        (10 * R * L + 22 * L + 7 * b + 5 * R + 21)) :
    3 + tChk + 1 + tL ≤
      (9 * R ^ 2 + 14 * R + 2 * P + 62) * L + 7 * b + 9 * R + 35 := by
  have h8 : 8 * R ^ 2 ≤ 3 * (R ^ 2 * L) := by
    have h8' : 8 ≤ 3 * L := by omega
    calc 8 * R ^ 2 = R ^ 2 * 8 := by ring
      _ ≤ R ^ 2 * (3 * L) := Nat.mul_le_mul_left _ h8'
      _ = 3 * (R ^ 2 * L) := by ring
  have hmul1 : (2 * R) * (3 * R * L + 4 * R) = 6 * (R ^ 2 * L) + 8 * R ^ 2 := by ring
  have hmul2 : (9 * R ^ 2 + 14 * R + 2 * P + 62) * L =
      9 * (R ^ 2 * L) + 14 * R * L + 2 * P * L + 62 * L := by ring
  have hmul3 : L * (2 * P + R + 30) = 2 * P * L + R * L + 30 * L := by ring
  have hp_len_mul : pLen * (2 * P + R + 30) ≤ L * (2 * P + R + 30) :=
    Nat.mul_le_mul_right _ hpL
  have h9' : 9 * (R ^ 2 * L) = 6 * (R ^ 2 * L) + 3 * (R ^ 2 * L) := by ring
  have hdist14 : 14 * R * L = 10 * R * L + 3 * R * L + R * L := by ring
  rw [hmul1] at htL
  omega

/-- Verify the path-query phase of `atmECMachine` along `p` from `g` to `h`. -/
theorem runPath (E : AtmECEnv) (n' g : Nat) (p : ConnPath) (h : Nat)
    (hq : E.q = .path n' g p h) (hp_len1 : 1 ≤ p.length) (hp_len_bw : p.length ≤ bitWidth (E.Z n'))
    (regs : Fin E.H.numRegs → Nat) (hp : E.HasParams regs) (_hg : encodeECQueryRegs E.q 2 < E.Z E.n)
    (hr_slots : ∀ j (hj : j < E.M.numRegs), regs (E.regAt j) = (decAtmGate E.Wv E.qBv E.M.numRegs g).2.2.2 ⟨j, hj⟩)
    (hr_T : regs E.rCurT = (decAtmGate E.Wv E.qBv E.M.numRegs g).1)
    (hr_Neg : regs E.rIsNeg = (decAtmGate E.Wv E.qBv E.M.numRegs g).2.1.toNat)
    (hr_PC : regs E.rCurPC = (decAtmGate E.Wv E.qBv E.M.numRegs g).2.2.1)
    (ht_lt : (decAtmGate E.Wv E.qBv E.M.numRegs g).1 < 2 ^ E.kTv)
    (hr_RemT : regs E.rRemT = (2 ^ E.kTv - 1) - (decAtmGate E.Wv E.qBv E.M.numRegs g).1)
    (hr_TModB : regs E.rTModB = (decAtmGate E.Wv E.qBv E.M.numRegs g).1 % E.Bv)
    (hr_ModRem : regs E.rModRem = (E.Bv - 1) - (decAtmGate E.Wv E.qBv E.M.numRegs g).1 % E.Bv)
    (hr_Bnd : regs E.rBound = E.S0v + (decAtmGate E.Wv E.qBv E.M.numRegs g).1 % E.Bv)
    (hsp : Cfg.InSpace E.S' (E.oPathInit, regs)) :
    ∃ (t : Nat) (regs' : Fin E.H.numRegs → Nat),
      t ≤ (9 * E.M.numRegs ^ 2 + 14 * E.M.numRegs + 2 * E.M.prog.length + 62) * E.L +
          7 * E.b + 9 * E.M.numRegs + 35 ∧
      Cfg.InSpace E.S' (if extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q then 2 else 1, regs') ∧
      E.H.DetRunsTo E.x.length E.S' t (E.oPathInit, regs)
        (if extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q then 2 else 1, regs') := by
  have hP := E.hbPath; unfold atmPathBlock at hP
  have hbnd := E.totalBits_bounds; have hL := E.totalBits_succ_le_L
  have hL3 : 3 ≤ E.L := three_le_logBound E.Z E.n
  let P := E.M.prog.length
  let oPreTop := E.oPathInit + 6 * E.M.numRegs + 3; let oLoopTop := oPreTop + 1
  have pb12 := hP.append_left; have pb11 := pb12.append_left; have pb10 := pb11.append_left
  have pb9 := pb10.append_left; have pb8 := pb9.append_left; have pb7 := pb8.append_left
  have pb6 := pb7.append_left; have pb5 := pb6.append_left; have pb4 := pb5.append_left
  have pb3 := pb4.append_left; have pb2 := pb3.append_left; have pb1 := pb2.append_left; have pb0 := pb1.append_left
  have hbPowInit : HasBlock E.H (E.oPathInit + 3)
      (checkRegsPow2Chain E.rBound E.rTmp1 E.rTmp2 E.regAt 0 E.M.numRegs (E.oPathInit + 3) 1) :=
    hb_at pb1.append_right (by simp)
  have hbTopBlock := hb_at (off' := oPreTop) pb2.append_right (by len_simp; dsimp only [oPreTop]; omega)
  have hn' : n' = E.n := by dsimp [n]; simp [hq, ECQuery.inputLen]
  have hp_L : p.length ≤ E.L := by
    rw [hn', ← E.totalBits_succ_eq_bw] at hp_len_bw; exact le_trans hp_len_bw E.totalBits_succ_le_L
  have hec_eq : extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q =
      decide ((atmCircuit E.M E.kT E.S E.n).followPath g p = some h) := by
    rw [hq]; unfold extendedConnLang atmCircuitFamily; dsimp only; rw [← hn']; simp [hp_len_bw]
  rw [hec_eq]
  let d0 := decAtmGate E.Wv E.qBv E.M.numRegs g
  let t0 := d0.1; let isNeg0 := d0.2.1; let pc0 := d0.2.2.1; let sRegs0 := d0.2.2.2
  have hg_enc : encAtmGate E.Wv E.qBv t0 isNeg0 pc0 sRegs0 = g := encAtmGate_decAtmGate _ _ _ _
  have hpc0_lt : pc0 < 2 ^ E.qBv := by dsimp [pc0, d0, decAtmGate]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have ht0_lt : t0 < 2 ^ E.kTv := ht_lt
  have hr0_Neg : regs E.rIsNeg = isNeg0.toNat := hr_Neg
  have hr0_RT : regs E.rRemT = (2 ^ E.kTv - 1) - t0 := hr_RemT
  have hr0_Bnd : regs E.rBound = E.S0v + t0 % E.Bv := hr_Bnd
  have hr0_T : regs E.rCurT = t0 := hr_T
  have hr0_PC : regs E.rCurPC = pc0 := hr_PC
  have hr0_TM : regs E.rTModB = t0 % E.Bv := hr_TModB
  have hr0_MR : regs E.rModRem = (E.Bv - 1) - t0 % E.Bv := hr_ModRem
  cases hp_cons : p with
  | nil => rw [hp_cons] at hp_len1; simp at hp_len1
  | cons dFirst dsRest =>
    have s0 := (Reach.refl (n := E.x.length) hsp).copy (hb_get? pb0 (i := 0) rfl)
      (v := (dFirst :: dsRest).length) (by rw [hp.hrPLen, hq, ← hp_cons]; rfl)
    cases hN0 : isNeg0
    · have s1 := s0.bzT (hb_get? pb0 (i := 1) rfl) (by rw [upd_ne _, hr0_Neg, hN0]; rfl)
      by_cases ht1_0 : t0 + 1 < 2 ^ E.kTv
      · have s2 := s1.bzF (hb_get? pb0 (i := 2) rfl) (by rw [upd_ne _, hr0_RT]; omega)
        obtain ⟨tChk, htChk, rChk, _, hPrC, sChk⟩ := s2.doCheckPow2 (bndV := E.S0v + t0 % E.Bv) nfin nfin nfin
          (fun a => ⟨(E.ctrl_ne_regAt (by dsimp; omega) a).symm, (E.ctrl_ne_regAt (by dsimp; omega) a).symm⟩)
          hbPowInit E.hR_pos (by rw [upd_ne _, hr0_Bnd])
        have hBL : E.S0v + t0 % E.Bv ≤ E.L := by have : t0 % E.Bv < E.Bv := Nat.mod_lt _ (Nat.two_pow_pos _); omega
        have htChk_L : tChk ≤ 3 * E.M.numRegs * E.L + 4 * E.M.numRegs := by
          calc tChk ≤ E.M.numRegs * (3 * (E.S0v + t0 % E.Bv) + 4) := htChk
            _ ≤ E.M.numRegs * (3 * E.L + 4) := Nat.mul_le_mul_left _ (by omega)
            _ = 3 * E.M.numRegs * E.L + 4 * E.M.numRegs := by ring
        have hr2_sl : ∀ j (hj : j < E.M.numRegs), s2.r (E.regAt j) = sRegs0 ⟨j, hj⟩ := fun j hj => by
          dsimp [Reach.r]; rw [updateReg_ne _ (E.ctrl_ne_regAt (by dsimp; omega) j).symm, hr_slots j hj]
        have hiff : (∀ j < E.M.numRegs, s2.r (E.regAt j) < 2 ^ (E.S0v + t0 % E.Bv)) ↔
            ∀ i : Fin E.M.numRegs, sRegs0 i < 2 ^ (E.S0v + t0 % E.Bv) :=
          ⟨fun h i => hr2_sl i.1 i.2 ▸ h i.1 i.2, fun h j hj => (hr2_sl j hj).symm ▸ h ⟨j, hj⟩⟩
        have hpre_eq : E.oPathInit + 3 + 6 * E.M.numRegs = oPreTop := by dsimp [oPreTop]; omega
        by_cases henv0 : ∀ i : Fin E.M.numRegs, sRegs0 i < 2 ^ (E.S0v + t0 % E.Bv)
        · have henv0' := hiff.mpr henv0
          split_ifs at sChk with hcond
          · rw [hpre_eq] at sChk
            have sInit := sChk.setConst (hb_get? hbTopBlock (i := 0) rfl) (Nat.two_pow_pos _)
            have hInit_pres : ∀ r : Fin E.H.numRegs, notIn r.1 [24, 25, 27, 28] → sInit.r r = regs r :=
              fun r ⟨h24, h25, h27, h28, _⟩ => by
                dsimp [Reach.r]; rw [upd_ne _ h24.symm, hPrC r (nfin h27) (nfin h28), upd_ne _ h25.symm]
            have hs0_W : ∀ i : Fin E.M.numRegs, sRegs0 i < 2 ^ E.Wv := fun i =>
              Nat.lt_of_lt_of_le (henv0 i) (Nat.pow_le_pow_right (by omega)
                (by have : t0 % E.Bv < E.Bv := Nat.mod_lt _ (Nat.two_pow_pos _); omega))
            have ps0 : PathState E false t0 pc0 sRegs0 p sInit.r :=
              ⟨hp.toPathBase.pres (fun r hr _ => hInit_pres r (notIn_le13 hr rfl)),
                fun _ => sInit.hsp,
                by
                  dsimp [Reach.r]
                  rw [upd_ne _, hPrC _ nfin nfin, updateReg_same]; exact congrArg List.length hp_cons.symm,
                by rw [hInit_pres E.rPCode (notIn_of_all rfl), hp.hrPCode, hq]; rfl,
                (hInit_pres E.rCurT (notIn_of_all rfl)).trans hr0_T,
                ht0_lt,
                (hInit_pres E.rRemT (notIn_of_all rfl)).trans hr0_RT,
                by rw [hInit_pres E.rIsNeg (notIn_of_all rfl), hr0_Neg, hN0],
                (hInit_pres E.rCurPC (notIn_of_all rfl)).trans hr0_PC,
                hpc0_lt,
                fun j hj => (hInit_pres (E.regAt j) (notIn_ge30 (E.regAt_bounds j).1 rfl)).trans (hr_slots j hj),
                hs0_W,
                fun _ => ⟨(hInit_pres E.rTModB (notIn_of_all rfl)).trans hr0_TM,
                  (hInit_pres E.rModRem (notIn_of_all rfl)).trans hr0_MR,
                  (hInit_pres E.rBound (notIn_of_all rfl)).trans hr0_Bnd⟩,
                fun _ => ⟨fun _ => henv0, fun h => False.elim (h (updateReg_same _ _ _))⟩,
                fun h => by cases h⟩
            have hW0 : (if (false : Bool) then 0 else if sInit.r E.rNeedCheck = 0 then 0 else 1) +
                (t0 % E.Bv + p.length) / E.Bv ≤ 2 * E.M.numRegs := by
              have hNC0 : sInit.r E.rNeedCheck = 0 := updateReg_same _ _ _
              simp only [Bool.false_eq_true, ↓reduceIte, hNC0, Nat.zero_add]
              have hmod_lt : t0 % E.Bv < E.Bv := Nat.mod_lt _ (Nat.two_pow_pos _)
              have htot_lt := hbnd.2.2.2.2.2.2
              have hp_tot : p.length ≤ E.totalBitsv + 1 := by rw [E.totalBits_succ_eq_bw, ← hn']; exact hp_len_bw
              have hdiv_lt : (t0 % E.Bv + p.length) / E.Bv < 2 * E.M.numRegs + 1 :=
                Nat.div_lt_of_lt_mul (by
                  have hmulB : E.Bv * (2 * E.M.numRegs + 1) = 2 * E.M.numRegs * E.Bv + E.Bv := by ring
                  rw [hmulB]; omega)
              omega
            obtain ⟨tL, rEnd, htL, hspEnd, sL⟩ :=
              E.runPathLoop n' g h p hq p (2 * E.M.numRegs) t0 false pc0 sRegs0 sInit.r ps0 hW0
            rw [← hN0, hg_enc, hp_cons] at hspEnd sL
            simp only [Bool.false_eq_true, ↓reduceIte] at htL
            have ht_bound := runPath_time_le E.M.numRegs E.M.prog.length E.L p.length E.b tChk tL
              hL3 hp_L htChk_L htL
            exact ⟨3 + tChk + 1 + tL, rEnd, ht_bound, by simpa [hp_cons] using hspEnd,
              by
                rw [show 3 + tChk + 1 + tL = 0 + 1 + 1 + 1 + tChk + 1 + tL by omega]
                simpa [hp_cons] using sInit.run.trans sL⟩
          · exact absurd henv0' (by simpa [Reach.r] using hcond)
        · split_ifs at sChk with hcond
          · exact absurd (hiff.mp (by simpa [Reach.r] using hcond)) henv0
          · have hfp_none : (atmCircuit E.M E.kT E.S E.n).followPath g p = none := by
              rw [hp_cons]; unfold RuzzoCircuit.followPath RuzzoCircuit.followDir
              have hg0 : ((atmCircuit E.M E.kT E.S E.n).gate g).kind = .constFalse :=
                atmGateKind_constFalse_of_inact E.M E.kT E.S E.n g
                  (Or.inr fun ha => henv0 (by
                    have hfa : (decAtmGate (atmSlotWidth E.M E.kT E.S E.n) (atmQBits E.M) E.M.numRegs g).2.1 = false :=
                      hN0
                    unfold atmGateActive at ha; rw [hfa] at ha
                    simpa [d0, t0, isNeg0, pc0, sRegs0, S0v, Wv, Bv, qBv] using ha.2))
              simp [hg0]
            rw [hp_cons] at hfp_none
            have hne : ¬ ((none : Option Nat) = some h) := by simp
            simp only [hfp_none, hne]
            have h0_9R : 0 ≤ 9 * E.M.numRegs ^ 2 * E.L := Nat.zero_le _
            have h0_2P : 0 ≤ 2 * E.M.prog.length * E.L := Nat.zero_le _
            have h3RL : 3 * E.M.numRegs * E.L ≤ 14 * E.M.numRegs * E.L := Nat.mul_le_mul_right _ (by omega)
            have hmul : (9 * E.M.numRegs ^ 2 + 14 * E.M.numRegs + 2 * E.M.prog.length + 62) * E.L =
                9 * E.M.numRegs ^ 2 * E.L + 14 * E.M.numRegs * E.L + 2 * E.M.prog.length * E.L + 62 * E.L := by ring
            exact ⟨_, rChk, by omega, sChk.hsp, sChk.run⟩
      · have sFail := s1.bzT (hb_get? pb0 (i := 2) rfl) (by rw [upd_ne _, hr0_RT]; omega)
        have hfp_none : (atmCircuit E.M E.kT E.S E.n).followPath g p = none := by
          rw [hp_cons]; unfold RuzzoCircuit.followPath RuzzoCircuit.followDir
          have hg0 : ((atmCircuit E.M E.kT E.S E.n).gate g).kind = .constFalse :=
            atmGateKind_constFalse_of_inact E.M E.kT E.S E.n g (Or.inl ⟨hN0, ht1_0⟩)
          simp [hg0]
        rw [hp_cons] at hfp_none
        have hne : ¬ ((none : Option Nat) = some h) := by simp
        simp only [hfp_none, hne]
        have h0_9R : 0 ≤ 9 * E.M.numRegs ^ 2 * E.L := Nat.zero_le _
        have h0_14R : 0 ≤ 14 * E.M.numRegs * E.L := Nat.zero_le _
        have h0_2P : 0 ≤ 2 * E.M.prog.length * E.L := Nat.zero_le _
        have hmul : (9 * E.M.numRegs ^ 2 + 14 * E.M.numRegs + 2 * E.M.prog.length + 62) * E.L =
            9 * E.M.numRegs ^ 2 * E.L + 14 * E.M.numRegs * E.L + 2 * E.M.prog.length * E.L + 62 * E.L := by ring
        exact ⟨_, _, by omega, sFail.hsp, sFail.run⟩
    · have sFail := s0.bzF (hb_get? pb0 (i := 1) rfl) (by rw [upd_ne _, hr0_Neg, hN0]; decide)
      have hfp_none : (atmCircuit E.M E.kT E.S E.n).followPath g p = none := by
        rw [hp_cons]; unfold RuzzoCircuit.followPath RuzzoCircuit.followDir
        rcases atmGateKind_neg E.M E.kT E.S E.n g E.hR_pos hN0 with hk | hk <;> simp [hk]
      rw [hp_cons] at hfp_none
      have hne : ¬ ((none : Option Nat) = some h) := by simp
      simp only [hfp_none, hne]
      have h0_9R : 0 ≤ 9 * E.M.numRegs ^ 2 * E.L := Nat.zero_le _
      have h0_14R : 0 ≤ 14 * E.M.numRegs * E.L := Nat.zero_le _
      have h0_2P : 0 ≤ 2 * E.M.prog.length * E.L := Nat.zero_le _
      have hmul : (9 * E.M.numRegs ^ 2 + 14 * E.M.numRegs + 2 * E.M.prog.length + 62) * E.L =
          9 * E.M.numRegs ^ 2 * E.L + 14 * E.M.numRegs * E.L + 2 * E.M.prog.length * E.L + 62 * E.L := by ring
      exact ⟨_, _, by omega, sFail.hsp, sFail.run⟩

end PNP.Ruzzo81AtlasHelpers.AtmECEnv

namespace PNP.Ruzzo81AtlasSimHelpers

open PNP.Ruzzo81UniformCircuitCore
open PNP.Ruzzo81CircuitATMSimulationCore
open PNP.Ruzzo81UniformNCCharacterizationTheorem
open PNP.Ruzzo81AtlasHelpers

/-! ## Section 2: Deterministic Word Machine & Simultaneous-Resource Inclusions -/

/-- Instruction set of a deterministic bit-register machine with branching input-bit queries.
Unlike `Instr`, `branchInputBit` reads `x[regs idxReg]` and continues computation rather than halting. -/
inductive DetWordInstr (R : Nat) where
  | accept
  | reject
  | branchInputBit (idxReg : Fin R) (qFalse qTrue qOob : Nat)
  | goto (q : Nat)
  | branchZero (reg : Fin R) (qZero qPos : Nat)
  | branchOdd (reg : Fin R) (qEven qOdd : Nat)
  | setConst (dst : Fin R) (val : Nat) (next : Nat)
  | copy (dst src : Fin R) (next : Nat)
  | loadLen (dst : Fin R) (next : Nat)
  | shlBit (dst : Fin R) (b : Bool) (next : Nat)
  | shr (dst : Fin R) (next : Nat)
  | inc (dst : Fin R) (next : Nat)
  | dec (dst : Fin R) (next : Nat)
  deriving DecidableEq, Repr

/-- Deterministic bit-register machine supporting branching input-bit queries. -/
structure DetWordMachine where
  -- Number of registers.
  numRegs : Nat
  -- Instruction sequence indexed by program counter.
  prog : List (DetWordInstr numRegs)
  deriving DecidableEq, Repr

/-- One-step classification of a `DetWordMachine` on word `x`. -/
inductive DetStepKind (R : Nat) where
  | acc
  | rej
  | next (c' : Cfg R)

/-- Classify one transition step of `M : DetWordMachine` on input word `x` and configuration `c`. -/
def DetWordMachine.step (M : DetWordMachine) (x : Word) (c : Cfg M.numRegs) :
    DetStepKind M.numRegs :=
  match M.prog[c.1]? with
  | none => .rej
  | some .accept => .acc
  | some .reject => .rej
  | some (.branchInputBit idx qF qT qOob) =>
    let i := c.2 idx
    if hi : i < x.length then
      .next (if x[i] then qT else qF, c.2)
    else
      .next (qOob, c.2)
  | some (.goto q) => .next (q, c.2)
  | some (.branchZero r qZ qP) => .next (if c.2 r == 0 then qZ else qP, c.2)
  | some (.branchOdd r qE qO) => .next (if c.2 r % 2 == 1 then qO else qE, c.2)
  | some (.setConst dst v q) => .next (q, updateReg c.2 dst v)
  | some (.copy dst src q) => .next (q, updateReg c.2 dst (c.2 src))
  | some (.loadLen dst q) => .next (q, updateReg c.2 dst x.length)
  | some (.shlBit dst b q) => .next (q, updateReg c.2 dst (2 * c.2 dst + b.toNat))
  | some (.shr dst q) => .next (q, updateReg c.2 dst (c.2 dst / 2))
  | some (.inc dst q) => .next (q, updateReg c.2 dst (c.2 dst + 1))
  | some (.dec dst q) => .next (q, updateReg c.2 dst (c.2 dst - 1))

/-- Bounded deterministic evaluation of `DetWordMachine` on input `x`. -/
def DetWordMachine.eval (M : DetWordMachine) (x : Word) : Nat → Cfg M.numRegs → Bool
  | 0, _ => false
  | fuel + 1, c =>
    match M.step x c with
    | .acc => true
    | .rej => false
    | .next c' => M.eval x fuel c'

/-- Predicate asserting `M : DetWordMachine` halts within `fuel` steps from `c`. -/
def DetWordMachine.HaltsIn (M : DetWordMachine) (x : Word) : Nat → Cfg M.numRegs → Prop
  | 0, _ => False
  | fuel + 1, c =>
    match M.step x c with
    | .acc | .rej => True
    | .next c' => M.HaltsIn x fuel c'

/-- Predicate asserting all registers along `M`'s run stay strictly below `2 ^ S`. -/
def DetWordMachine.SpaceBoundedRun (M : DetWordMachine) (x : Word) (S : Nat) :
    Nat → Cfg M.numRegs → Prop
  | 0, c => c.InSpace S
  | fuel + 1, c =>
    c.InSpace S ∧
      match M.step x c with
      | .acc | .rej => True
      | .next c' => M.SpaceBoundedRun x S fuel c'

/-- `M : DetWordMachine` decides language `L` in deterministic time `T` and space `S`. -/
def DetWordMachine.DecidesIn (M : DetWordMachine) (T S : Nat → Nat) (L : Word → Bool) : Prop :=
  ∀ x : Word,
    M.HaltsIn x (T x.length) (initWordCfg M.numRegs) ∧
    M.SpaceBoundedRun x (S x.length) (T x.length) (initWordCfg M.numRegs) ∧
    M.eval x (T x.length) (initWordCfg M.numRegs) = L x

/-- Deterministic time `O(T)` on `DetWordMachine` (`DetDTIME(O(T))`). -/
def InDetDTIME (T : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (M : DetWordMachine) (cT dT : Nat),
    ∀ x : Word,
      M.HaltsIn x (cT * T x.length + dT) (initWordCfg M.numRegs) ∧
      M.eval x (cT * T x.length + dT) (initWordCfg M.numRegs) = L x

/-- Deterministic space `O(S)` on `DetWordMachine` (`DetDSPACE(O(S))`, time `2^{O(S)}`). -/
def InDetDSPACE (S : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (M : DetWordMachine) (cT dT cS dS : Nat),
    M.DecidesIn (fun n => 2 ^ (cT * S n + dT)) (fun n => cS * S n + dS) L

/-- Deterministic logspace (`DetL = DetDSPACE(O(log n))`). -/
def InDetL (L : Word → Bool) : Prop :=
  InDetDSPACE bitWidth L

/-- Deterministic polynomial time (`DetP = ⋃_k DetDTIME(O((n + 1)^k))`). -/
def InDetP (L : Word → Bool) : Prop :=
  ∃ k : Nat, InDetDTIME (fun n => (n + 1) ^ k) L

/-- Multi-step space-bounded deterministic transition relation for `DetWordMachine`. -/
def DetWordMachine.RunsTo (M : DetWordMachine) (x : Word) (S : Nat) :
    Nat → Cfg M.numRegs → Cfg M.numRegs → Prop
  | 0, c₁, c₂ => c₁ = c₂
  | t + 1, c₁, c₂ =>
    c₁.InSpace S ∧ ∃ c', M.step x c₁ = .next c' ∧ M.RunsTo x S t c' c₂

/-- Reflexive zero-step `DetWordMachine.RunsTo`. -/
theorem DetWordMachine.RunsTo.refl {M : DetWordMachine} {x : Word} {S : Nat} (c : Cfg M.numRegs) :
    M.RunsTo x S 0 c c := rfl

/-- Single-step `DetWordMachine.RunsTo`. -/
theorem DetWordMachine.RunsTo.single {M : DetWordMachine} {x : Word} {S : Nat} {c₁ c₂ : Cfg M.numRegs}
    (hs : c₁.InSpace S) (hst : M.step x c₁ = .next c₂) :
    M.RunsTo x S 1 c₁ c₂ :=
  ⟨hs, c₂, hst, rfl⟩

/-- Transitivity of `DetWordMachine.RunsTo`. -/
theorem DetWordMachine.RunsTo.trans {M : DetWordMachine} {x : Word} {S t₁ t₂ : Nat}
    {c₁ c₂ c₃ : Cfg M.numRegs} (h₁ : M.RunsTo x S t₁ c₁ c₂) (h₂ : M.RunsTo x S t₂ c₂ c₃) :
    M.RunsTo x S (t₁ + t₂) c₁ c₃ := by
  induction t₁ generalizing c₁ with
  | zero => subst h₁; simpa using h₂
  | succ t₁ ih =>
    rcases h₁ with ⟨hs, c', hst, hrest⟩
    rw [show t₁ + 1 + t₂ = (t₁ + t₂) + 1 by omega]
    exact ⟨hs, c', hst, ih hrest⟩

/-- Monotonicity of `DetWordMachine.HaltsIn` in fuel. -/
theorem DetWordMachine.haltsIn_mono {M : DetWordMachine} {x : Word} {t₁ t₂ : Nat}
    {c : Cfg M.numRegs} (h : M.HaltsIn x t₁ c) (hle : t₁ ≤ t₂) : M.HaltsIn x t₂ c := by
  induction t₁ generalizing t₂ c with
  | zero => exact False.elim h
  | succ t₁ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      unfold DetWordMachine.HaltsIn at h ⊢
      cases hs : M.step x c with
      | acc | rej => trivial
      | next c' => rw [hs] at h; exact ih h (Nat.le_of_succ_le_succ hle)

/-- Monotonicity of `DetWordMachine.eval` in fuel once halted. -/
theorem DetWordMachine.eval_eq_of_haltsIn {M : DetWordMachine} {x : Word} {t₁ t₂ : Nat}
    {c : Cfg M.numRegs} (h : M.HaltsIn x t₁ c) (hle : t₁ ≤ t₂) :
    M.eval x t₂ c = M.eval x t₁ c := by
  induction t₁ generalizing t₂ c with
  | zero => exact False.elim h
  | succ t₁ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      unfold DetWordMachine.HaltsIn at h; unfold DetWordMachine.eval
      cases hs : M.step x c with
      | acc | rej => rfl
      | next c' => rw [hs] at h; exact ih h (Nat.le_of_succ_le_succ hle)

/-- Lift `DetWordMachine.RunsTo` to `HaltsIn`, `SpaceBoundedRun`, and `eval`. -/
theorem DetWordMachine.RunsTo.lift {M : DetWordMachine} {x : Word} {S t₁ t₂ : Nat}
    {c₁ c₂ : Cfg M.numRegs} (h : M.RunsTo x S t₁ c₁ c₂) :
    (M.HaltsIn x (t₁ + t₂) c₁ ↔ M.HaltsIn x t₂ c₂) ∧
    (M.SpaceBoundedRun x S (t₁ + t₂) c₁ ↔ M.SpaceBoundedRun x S t₂ c₂) ∧
    M.eval x (t₁ + t₂) c₁ = M.eval x t₂ c₂ := by
  induction t₁ generalizing c₁ with
  | zero => subst h; simp
  | succ t₁ ih =>
    rcases h with ⟨hs, c', hst, hrest⟩
    rw [show t₁ + 1 + t₂ = (t₁ + t₂) + 1 by omega]
    have hrec := ih hrest
    refine ⟨?_, ?_, ?_⟩
    · simp only [DetWordMachine.HaltsIn, hst]; exact hrec.1
    · simp only [DetWordMachine.SpaceBoundedRun, hst]
      exact ⟨fun h => hrec.2.1.mp h.2, fun h => ⟨hs, hrec.2.1.mpr h⟩⟩
    · simp only [DetWordMachine.eval, hst]; exact hrec.2.2

/-- Convert a deterministic `DetWordInstr` back into a `RuzzoATM` `Instr` (mapping
`branchInputBit` to `.reject`). -/
def DetWordInstr.toRuzzo {R : Nat} : DetWordInstr R → Instr R
  | .accept => .accept
  | .reject => .reject
  | .branchInputBit _ _ _ _ => .reject
  | .goto q => .goto q
  | .branchZero r qZ qP => .branchZero r qZ qP
  | .branchOdd r qE qO => .branchOdd r qE qO
  | .setConst d v q => .setConst d v q
  | .copy d s q => .copy d s q
  | .loadLen d q => .loadLen d q
  | .shlBit d b q => .shlBit d b q
  | .shr d q => .shr d q
  | .inc d q => .inc d q
  | .dec d q => .dec d q

/-- Shadow `RuzzoATM` induced by `M : DetWordMachine`. -/
def DetWordMachine.toShadowATM (M : DetWordMachine) : RuzzoATM :=
  ⟨M.numRegs, M.prog.map DetWordInstr.toRuzzo⟩

/-- Embed a deterministic `RuzzoATM` instruction (under `IsDet`) into `DetWordInstr`. -/
def Instr.toDetWord {R : Nat} (qAcc qRej : Nat) : Instr R → DetWordInstr R
  | .accept => .accept
  | .reject => .reject
  | .checkInputBit idx isExp oob =>
    let qEq := if isExp then qAcc else qRej
    let qNe := if isExp then qRej else qAcc
    .branchInputBit idx qNe qEq (if oob then qAcc else qRej)
  | .branchExist _ _ | .branchUniv _ _ => .reject
  | .goto q => .goto q
  | .branchZero r qZ qP => .branchZero r qZ qP
  | .branchOdd r qE qO => .branchOdd r qE qO
  | .setConst d v q => .setConst d v q
  | .copy d s q => .copy d s q
  | .loadLen d q => .loadLen d q
  | .shlBit d b q => .shlBit d b q
  | .shr d q => .shr d q
  | .inc d q => .inc d q
  | .dec d q => .dec d q

private theorem step_of_shadow_det {M : DetWordMachine} {x : Word} {c c' : Cfg M.numRegs}
    (h : M.toShadowATM.stepNext x.length c = .det c') :
    M.step x c = .next c' := by
  unfold RuzzoATM.stepNext DetWordMachine.toShadowATM at h
  dsimp only at h
  unfold DetWordMachine.step
  rw [List.getElem?_map] at h
  cases hg : M.prog[c.1]? with
  | none => rw [hg] at h; cases h
  | some ins =>
    rw [hg] at h
    cases ins <;> simp [DetWordInstr.toRuzzo] at h ⊢ <;> exact h

/-- Lift any `M.toShadowATM.DetRunsTo` run into a `DetWordMachine.RunsTo` run. -/
theorem DetWordMachine.RunsTo.ofShadow {M : DetWordMachine} {x : Word} {S t : Nat}
    {c₁ c₂ : Cfg M.numRegs} (h : M.toShadowATM.DetRunsTo x.length S t c₁ c₂) :
    M.RunsTo x S t c₁ c₂ := by
  induction t generalizing c₁ with
  | zero => exact h
  | succ t ih =>
    rcases h with ⟨hs, c', hstep, hrest⟩
    exact ⟨hs, c', step_of_shadow_det hstep, ih hrest⟩

/-- Clamp deterministic jump targets of `Instr` into `0..P` so out-of-range PCs land on `P`. -/
private def clampDetTarget {R : Nat} (P : Nat) : DetWordInstr R → DetWordInstr R
  | .accept => .accept
  | .reject => .reject
  | .branchInputBit i qF qT qO => .branchInputBit i qF qT qO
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

/-- Every halting-`checkInputBit` `InDTIME` language lies in `InDetDTIME`. -/
theorem inDTIME_subset_inDetDTIME {T : Nat → Nat} {L : Word → Bool} (h : InDTIME T L) :
    InDetDTIME T L := by
  obtain ⟨M, cT, dT, hdet, hdec⟩ := h
  let P := M.prog.length
  let f : Instr M.numRegs → DetWordInstr M.numRegs :=
    fun ins => clampDetTarget P (Instr.toDetWord (P + 1) P ins)
  let M' : DetWordMachine := ⟨M.numRegs, (M.prog.map f) ++ [.reject, .accept]⟩
  refine ⟨M', cT + 1, dT + 2, fun x => ?_⟩
  obtain ⟨hh, hev⟩ := hdec x
  have hm_len : (M.prog.map f).length = P := by simp [P]
  have hrej : M'.prog[P]? = some .reject := by
    dsimp [M']; rw [List.getElem?_append_right (by omega), hm_len, Nat.sub_self]; rfl
  have hacc : M'.prog[P + 1]? = some .accept := by
    dsimp [M']; rw [List.getElem?_append_right (by omega), hm_len]; simp
  have hlift : ∀ (t : Nat) (c : Cfg M.numRegs),
      M.HaltsIn x t c →
      M'.HaltsIn x (t + 2) (min c.1 P, c.2) ∧
      M'.eval x (t + 2) (min c.1 P, c.2) = M.eval x t c := by
    intro t
    induction t with
    | zero => intro _ hc; exact False.elim hc
    | succ t ih =>
      intro c hc
      have hr2 : M'.HaltsIn x (t + 2) (P, c.2) ∧ M'.eval x (t + 2) (P, c.2) = false := by
        have hs : M'.step x (P, c.2) = .rej := by simp [DetWordMachine.step, hrej]
        exact ⟨by unfold DetWordMachine.HaltsIn; rw [hs]; trivial,
               by unfold DetWordMachine.eval; rw [hs]⟩
      have ha2 : M'.HaltsIn x (t + 2) (P + 1, c.2) ∧ M'.eval x (t + 2) (P + 1, c.2) = true := by
        have hs : M'.step x (P + 1, c.2) = .acc := by simp [DetWordMachine.step, hacc]
        exact ⟨by unfold DetWordMachine.HaltsIn; rw [hs]; trivial,
               by unfold DetWordMachine.eval; rw [hs]⟩
      unfold RuzzoATM.HaltsIn at hc
      unfold RuzzoATM.eval
      cases hg : M.prog[c.1]? with
      | none =>
        have hc1 : P ≤ c.1 := List.getElem?_eq_none_iff.mp hg
        have hmin : min c.1 P = P := Nat.min_eq_right hc1
        simp only [RuzzoATM.stepNext, hg]
        rw [hmin]
        have hs : M'.step x (P, c.2) = .rej := by simp [DetWordMachine.step, hrej]
        exact ⟨by unfold DetWordMachine.HaltsIn; rw [hs]; trivial,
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
            simp [DetWordMachine.step, hget', f, Instr.toDetWord, clampDetTarget]
          exact ⟨by unfold DetWordMachine.HaltsIn; rw [hs]; trivial,
                 by unfold DetWordMachine.eval; rw [hs]; simp [RuzzoATM.stepNext, hg]⟩
        | reject =>
          have hs : M'.step x (c.1, c.2) = .rej := by
            simp [DetWordMachine.step, hget', f, Instr.toDetWord, clampDetTarget]
          exact ⟨by unfold DetWordMachine.HaltsIn; rw [hs]; trivial,
                 by unfold DetWordMachine.eval; rw [hs]; simp [RuzzoATM.stepNext, hg]⟩
        | checkInputBit idx isExp oob =>
          simp only [RuzzoATM.stepNext, hg]
          have hstep : M'.step x (c.1, c.2) =
              if hi : c.2 idx < x.length then
                .next (if x[c.2 idx] then (if isExp then P + 1 else P)
                  else (if isExp then P else P + 1), c.2)
              else .next (if oob then P + 1 else P, c.2) := by
            unfold DetWordMachine.step; rw [hget']; rfl
          unfold DetWordMachine.HaltsIn DetWordMachine.eval
          rw [hstep]
          by_cases hi : c.2 idx < x.length
          · simp only [hi, ↓reduceDIte]
            by_cases hx : x[c.2 idx] = true <;> cases isExp <;> simp [hx]
            · exact hr2
            · exact ha2
            · exact ha2
            · exact hr2
          · simp only [hi, ↓reduceDIte]
            cases oob <;> simp
            · exact hr2
            · exact ha2
        | branchZero r qZ qP =>
          simp only [RuzzoATM.stepNext, hg] at hc ⊢
          by_cases hcond : c.2 r == 0
          · simp only [hcond, ↓reduceIte] at hc ⊢
            obtain ⟨ih1, ih2⟩ := ih _ hc
            unfold DetWordMachine.HaltsIn DetWordMachine.eval
            rw [show M'.step x (c.1, c.2) = .next (min qZ P, c.2) from by
              unfold DetWordMachine.step; rw [hget']; simp [f, Instr.toDetWord, clampDetTarget, hcond]]
            exact ⟨ih1, ih2⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hc ⊢
            obtain ⟨ih1, ih2⟩ := ih _ hc
            unfold DetWordMachine.HaltsIn DetWordMachine.eval
            rw [show M'.step x (c.1, c.2) = .next (min qP P, c.2) from by
              unfold DetWordMachine.step; rw [hget']; simp [f, Instr.toDetWord, clampDetTarget, hcond]]
            exact ⟨ih1, ih2⟩
        | branchOdd r qE qO =>
          simp only [RuzzoATM.stepNext, hg] at hc ⊢
          by_cases hcond : c.2 r % 2 == 1
          · simp only [hcond, ↓reduceIte] at hc ⊢
            obtain ⟨ih1, ih2⟩ := ih _ hc
            unfold DetWordMachine.HaltsIn DetWordMachine.eval
            rw [show M'.step x (c.1, c.2) = .next (min qO P, c.2) from by
              unfold DetWordMachine.step; rw [hget']; simp [f, Instr.toDetWord, clampDetTarget, hcond]]
            exact ⟨ih1, ih2⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hc ⊢
            obtain ⟨ih1, ih2⟩ := ih _ hc
            unfold DetWordMachine.HaltsIn DetWordMachine.eval
            rw [show M'.step x (c.1, c.2) = .next (min qE P, c.2) from by
              unfold DetWordMachine.step; rw [hget']; simp [f, Instr.toDetWord, clampDetTarget, hcond]]
            exact ⟨ih1, ih2⟩
        | goto q | setConst dst v q
        | copy dst src q | loadLen dst q | shlBit dst b q | shr dst q | inc dst q | dec dst q =>
          all_goals
            simp only [RuzzoATM.stepNext, hg] at hc ⊢
            obtain ⟨ih1, ih2⟩ := ih _ hc
            unfold DetWordMachine.HaltsIn DetWordMachine.eval
            rw [show M'.step x (c.1, c.2) = .next _ from by
              unfold DetWordMachine.step; rw [hget']; rfl]
            exact ⟨ih1, ih2⟩
  obtain ⟨hH, hE⟩ := hlift _ (initWordCfg M.numRegs) hh
  have hmin0 : (min (initWordCfg M.numRegs).1 P, (initWordCfg M.numRegs).2) =
      initWordCfg M.numRegs := by simp [initWordCfg]
  rw [hmin0] at hH hE
  have hle : (cT * T x.length + dT) + 2 ≤ (cT + 1) * T x.length + (dT + 2) := by
    have : cT * T x.length ≤ (cT + 1) * T x.length := Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨M'.haltsIn_mono hH hle, (M'.eval_eq_of_haltsIn hH hle).trans (hE.trans hev)⟩

/-- Every halting-`checkInputBit` `InP` language lies in `InDetP`. -/
theorem inP_subset_inDetP {L : Word → Bool} (h : InP L) : InDetP L :=
  let ⟨k, hk⟩ := h; ⟨k, inDTIME_subset_inDetDTIME hk⟩

private def HasDetBlock (H : DetWordMachine) (off : Nat) (blk : List (DetWordInstr H.numRegs)) : Prop :=
  ∀ i (hi : i < blk.length), H.prog[off + i]? = some blk[i]

private theorem hasDetBlock_self (H : DetWordMachine) : HasDetBlock H 0 H.prog := by
  intro i hi; simp [hi]

private theorem HasDetBlock.append_left {H : DetWordMachine} {off : Nat}
    {a b : List (DetWordInstr H.numRegs)} (h : HasDetBlock H off (a ++ b)) : HasDetBlock H off a := by
  intro i hi; have h1 := h i (by simp; omega); rwa [List.getElem_append_left hi] at h1

private theorem HasDetBlock.append_right {H : DetWordMachine} {off : Nat}
    {a b : List (DetWordInstr H.numRegs)} (h : HasDetBlock H off (a ++ b)) :
    HasDetBlock H (off + a.length) b := by
  intro i hi
  have h1 := h (a.length + i) (by simp; omega)
  have hidx : off + a.length + i = off + (a.length + i) := by omega
  rw [hidx, h1, List.getElem_append_right (by omega : a.length ≤ a.length + i)]; simp

private theorem hasDetBlock_at {H : DetWordMachine} {off off' : Nat}
    {blk : List (DetWordInstr H.numRegs)} (h : HasDetBlock H off blk) (heq : off = off') :
    HasDetBlock H off' blk := heq ▸ h

private theorem hasDetBlock_tail {H : DetWordMachine} {off : Nat} (off' : Nat)
    {a b : List (DetWordInstr H.numRegs)} (h : HasDetBlock H off (a ++ b))
    (heq : off + a.length = off') :
    HasDetBlock H off' b := heq ▸ h.append_right

private theorem det_get? {H : DetWordMachine} {off i : Nat} {blk : List (DetWordInstr H.numRegs)}
    {ins : DetWordInstr H.numRegs} (h : HasDetBlock H off blk) (hi : blk[i]? = some ins) :
    H.prog[off + i]? = some ins := by
  have hl : i < blk.length := by
    cases hlen : blk.length with
    | zero => simp [hlen] at hi
    | succ m => by_contra hn; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  rw [List.getElem?_eq_getElem hl] at hi
  rw [h i hl]; exact congrArg some (Option.some.inj hi)

private theorem hasBlock_shadow_of_det {H : DetWordMachine} {off : Nat} (blk : List (Instr H.numRegs))
    (h : HasDetBlock H off (blk.map (Instr.toDetWord 0 0)))
    (hnd : ∀ ins ∈ blk, (∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁) ∧
      (∀ idx isExp oob, ins ≠ .checkInputBit idx isExp oob) ∧
      ins ≠ .accept ∧ ins ≠ .reject) :
    HasBlock H.toShadowATM off blk := by
  intro i hi
  have h1 := h i (by simp only [List.length_map]; exact hi)
  simp only [List.getElem_map] at h1
  unfold DetWordMachine.toShadowATM; dsimp only
  rw [List.getElem?_map, h1]
  have hins := hnd blk[i] (List.getElem_mem hi)
  cases hm : blk[i] with
  | accept => exact False.elim (hins.2.2.2.1 hm)
  | reject => exact False.elim (hins.2.2.2.2 hm)
  | checkInputBit _ _ _ => exact False.elim (hins.2.2.1 _ _ _ hm)
  | branchExist _ _ => exact False.elim (hins.1 _ _ hm)
  | branchUniv _ _ => exact False.elim (hins.2.1 _ _ hm)
  | goto _ | branchZero _ _ _ | branchOdd _ _ _ | setConst _ _ _ | copy _ _ _
  | loadLen _ _ | shlBit _ _ _ | shr _ _ | inc _ _ | dec _ _ =>
    simp [Instr.toDetWord, DetWordInstr.toRuzzo]

private def padDet (k : Nat) {R : Nat} (body : List (DetWordInstr R)) : List (DetWordInstr R) :=
  body ++ List.replicate (k - body.length) .reject

private theorem padDet_length {k R : Nat} {body : List (DetWordInstr R)} (hl : body.length ≤ k) :
    (padDet k body).length = k := by
  simp [padDet]; omega

private theorem det_get?_pad {H : DetWordMachine} {off i k : Nat}
    {body : List (DetWordInstr H.numRegs)} {ins : DetWordInstr H.numRegs}
    (h : HasDetBlock H off (padDet k body)) (hi : body[i]? = some ins) :
    H.prog[off + i]? = some ins := by
  have hl : i < body.length := by
    cases hlen : body.length with
    | zero => simp [hlen] at hi
    | succ m => by_contra hn; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  apply det_get? h
  rw [padDet, List.getElem?_append_left hl]
  exact hi

private def buildDetArmTable {R : Nat} (arm : Nat → Nat → List (DetWordInstr R)) :
    Nat → Nat → Nat → List (DetWordInstr R)
  | _, 0, _ => []
  | idx, k + 1, off => arm idx off ++ buildDetArmTable arm (idx + 1) k (off + (arm idx off).length)

private theorem buildDetArmTable_length {R : Nat} (arm : Nat → Nat → List (DetWordInstr R))
    {stride : Nat} (hs : ∀ i off, (arm i off).length = stride) (idx k off : Nat) :
    (buildDetArmTable arm idx k off).length = stride * k := by
  induction k generalizing idx off with
  | zero => simp [buildDetArmTable]
  | succ k ih => simp [buildDetArmTable, hs, ih, Nat.mul_succ, Nat.add_comm]

private theorem buildDetArmTable_hasBlock {H : DetWordMachine}
    (arm : Nat → Nat → List (DetWordInstr H.numRegs))
    {stride : Nat} (hs : ∀ i off, (arm i off).length = stride) :
    ∀ (k idx off j : Nat), j < k →
      HasDetBlock H off (buildDetArmTable arm idx k off) →
      HasDetBlock H (off + stride * j) (arm (idx + j) (off + stride * j)) := by
  intro k
  induction k with
  | zero => intro _ _ j hj _; omega
  | succ k ih =>
    intro idx off j hj hb
    cases j with
    | zero => simpa using hb.append_left
    | succ j =>
      have hrec := ih (idx + 1) (off + stride) j (by omega)
        (by have h1 := hb.append_right; rwa [hs] at h1)
      rwa [show off + stride + stride * j = off + stride * (j + 1) by rw [Nat.mul_succ]; omega,
           show idx + 1 + j = idx + (j + 1) by omega] at hrec

private def dfsSimReg (R R_H : Nat) (hR : 8 + R ≤ R_H) (i : Nat) : Fin R_H :=
  if h0 : 0 < R then ⟨8 + i % R, by have := Nat.mod_lt i h0; omega⟩ else ⟨0, by omega⟩

private def dfsDetStepArm (M : RuzzoATM) (R_H : Nat) (hR : 8 + M.numRegs ≤ R_H)
    (rPC : Fin R_H) (qDone : Nat) (ins : Instr M.numRegs) (off : Nat) : List (DetWordInstr R_H) :=
  let sim := dfsSimReg M.numRegs R_H hR
  match ins with
  | .goto q => [.setConst rPC (clampPC M q) qDone]
  | .branchZero r qZ qP =>
    [.branchZero (sim r.1) (off + 1) (off + 2),
     .setConst rPC (clampPC M qZ) qDone, .setConst rPC (clampPC M qP) qDone]
  | .branchOdd r qE qO =>
    [.branchOdd (sim r.1) (off + 1) (off + 2),
     .setConst rPC (clampPC M qE) qDone, .setConst rPC (clampPC M qO) qDone]
  | .setConst d v q => [.setConst (sim d.1) v (off + 1), .setConst rPC (clampPC M q) qDone]
  | .copy d s q => [.copy (sim d.1) (sim s.1) (off + 1), .setConst rPC (clampPC M q) qDone]
  | .loadLen d q => [.loadLen (sim d.1) (off + 1), .setConst rPC (clampPC M q) qDone]
  | .shlBit d b q => [.shlBit (sim d.1) b (off + 1), .setConst rPC (clampPC M q) qDone]
  | .shr d q => [.shr (sim d.1) (off + 1), .setConst rPC (clampPC M q) qDone]
  | .inc d q => [.inc (sim d.1) (off + 1), .setConst rPC (clampPC M q) qDone]
  | .dec d q => [.dec (sim d.1) (off + 1), .setConst rPC (clampPC M q) qDone]
  | _ => [.reject]

private def dfsDescArm (M : RuzzoATM) (R_H : Nat) (hR : 8 + M.numRegs ≤ R_H)
    (oDesc oRejRes oAccRes : Nat) (pc off : Nat) : List (DetWordInstr R_H) :=
  let sim := dfsSimReg M.numRegs R_H hR
  let rPC : Fin R_H := ⟨0, by omega⟩; let rPath : Fin R_H := ⟨1, by omega⟩
  let rLen : Fin R_H := ⟨2, by omega⟩
  padDet 8 <|
    match M.prog[pc]? with
    | none | some .reject => [.goto oRejRes]
    | some .accept => [.goto oAccRes]
    | some (.checkInputBit idx isExp oob) =>
      [.branchInputBit (sim idx.1) (if isExp then oRejRes else oAccRes)
        (if isExp then oAccRes else oRejRes) (if oob then oAccRes else oRejRes)]
    | some (.branchExist q₀ _) | some (.branchUniv q₀ _) =>
      [.shlBit rPath false (off + 1), .inc rLen (off + 2), .setConst rPC (clampPC M q₀) oDesc]
    | some ins => dfsDetStepArm M R_H hR rPC oDesc ins off

private theorem dfsDescArm_length (M : RuzzoATM) (R_H : Nat) (hR : 8 + M.numRegs ≤ R_H)
    (oDesc oRejRes oAccRes pc off : Nat) :
    (dfsDescArm M R_H hR oDesc oRejRes oAccRes pc off).length = 8 := by
  unfold dfsDescArm; apply padDet_length
  cases M.prog[pc]? with
  | none => simp
  | some ins => cases ins <;> simp [dfsDetStepArm]

private def dfsRepArm (M : RuzzoATM) (R_H : Nat) (hR : 8 + M.numRegs ≤ R_H)
    (oAscend oRepStep oGoRight oErr : Nat) (pc off : Nat) : List (DetWordInstr R_H) :=
  let rPC : Fin R_H := ⟨0, by omega⟩; let rRes : Fin R_H := ⟨3, by omega⟩
  let rPlay : Fin R_H := ⟨4, by omega⟩; let rCnt : Fin R_H := ⟨5, by omega⟩
  padDet 12 <|
    match M.prog[pc]? with
    | none | some .accept | some .reject | some (.checkInputBit _ _ _) => [.goto oErr]
    | some (.branchExist q₀ q₁) =>
      [.branchZero rCnt (off + 1) (off + 3),
       .branchZero rRes (off + 2) oAscend,
       .setConst rPC (clampPC M q₁) oGoRight,
       .dec rCnt (off + 4),
       .branchOdd rPlay (off + 5) (off + 7),
       .shr rPlay (off + 6), .setConst rPC (clampPC M q₀) oRepStep,
       .shr rPlay (off + 8), .setConst rPC (clampPC M q₁) oRepStep]
    | some (.branchUniv q₀ q₁) =>
      [.branchZero rCnt (off + 1) (off + 3),
       .branchZero rRes oAscend (off + 2),
       .setConst rPC (clampPC M q₁) oGoRight,
       .dec rCnt (off + 4),
       .branchOdd rPlay (off + 5) (off + 7),
       .shr rPlay (off + 6), .setConst rPC (clampPC M q₀) oRepStep,
       .shr rPlay (off + 8), .setConst rPC (clampPC M q₁) oRepStep]
    | some ins => dfsDetStepArm M R_H hR rPC oRepStep ins off

private theorem dfsRepArm_length (M : RuzzoATM) (R_H : Nat) (hR : 8 + M.numRegs ≤ R_H)
    (oAscend oRepStep oGoRight oErr pc off : Nat) :
    (dfsRepArm M R_H hR oAscend oRepStep oGoRight oErr pc off).length = 12 := by
  unfold dfsRepArm; apply padDet_length
  cases M.prog[pc]? with
  | none => simp
  | some ins => cases ins <;> simp [dfsDetStepArm]

private def dfsDetMachine (M : RuzzoATM) (hR_pos : 0 < M.numRegs) : DetWordMachine :=
  let R := M.numRegs; let R_H := 8 + R; let P := M.prog.length
  have hR : 8 + R ≤ R_H := le_refl _
  let rPC : Fin R_H := ⟨0, by omega⟩; let rPath : Fin R_H := ⟨1, by omega⟩
  let rLen : Fin R_H := ⟨2, by omega⟩; let rRes : Fin R_H := ⟨3, by omega⟩
  let rPlay : Fin R_H := ⟨4, by omega⟩; let rCnt : Fin R_H := ⟨5, by omega⟩
  let rTmp1 : Fin R_H := ⟨6, by omega⟩; let rTmp2 : Fin R_H := ⟨7, by omega⟩
  let sim := dfsSimReg R R_H hR
  let oDesc := 3
  let oRejRes := oDesc + 2 * P + 2
  let oAccRes := oRejRes + 1
  let oAscend := oRejRes + 2
  let oReplay := oAscend + 9
  let oRepStep := oReplay + 12 + R
  let oGoRight := oRepStep + 2 * P + 2
  let oDescTab := oGoRight + 3
  let oRepTab := oDescTab + 8 * P
  let prog : List (DetWordInstr R_H) :=
    [.setConst rPath 0 1, .setConst rLen 0 2, .setConst rPC 0 oDesc] ++
    ([.copy rTmp1 rPC (oDesc + 1)] ++
    ((pcDispChain rTmp1 8 P (oDesc + 1) oDescTab oRejRes).map (Instr.toDetWord 0 0) ++
    ([.setConst rRes 0 oAscend, .setConst rRes 1 oAscend] ++
    ([.branchZero rLen (oAscend + 1) (oAscend + 4),
      .branchZero rRes (oAscend + 2) (oAscend + 3),
      .reject, .accept,
      .branchOdd rPath (oAscend + 5) (oAscend + 7),
      .shr rPath (oAscend + 6), .dec rLen oReplay,
      .shr rPath (oAscend + 8), .dec rLen oAscend] ++
    ([.copy rTmp1 rPath (oReplay + 1), .copy rCnt rLen (oReplay + 2),
      .setConst rPlay 0 (oReplay + 3)] ++
    ((peelRevBitsBlock rTmp1 rPlay rCnt rTmp2 (oReplay + 3) (oReplay + 10)).map (Instr.toDetWord 0 0) ++
    ([.copy rCnt rLen (oReplay + 11), .setConst rPC 0 (oReplay + 12)] ++
    ((zeroRegsChain sim 0 R (oReplay + 12)).map (Instr.toDetWord 0 0) ++
    ([.copy rTmp1 rPC (oRepStep + 1)] ++
    ((pcDispChain rTmp1 12 P (oRepStep + 1) oRepTab (oAscend + 2)).map (Instr.toDetWord 0 0) ++
    ([.shlBit rPath true (oGoRight + 1), .inc rLen (oGoRight + 2), .goto oDesc] ++
    (buildDetArmTable (dfsDescArm M R_H hR oDesc oRejRes oAccRes) 0 P oDescTab ++
     buildDetArmTable (dfsRepArm M R_H hR oAscend oRepStep oGoRight (oAscend + 2)) 0 P oRepTab))))))))))))
  ⟨R_H, prog⟩

private def dfsReachCfg (M : RuzzoATM) (n : Nat) :
    Nat → Cfg M.numRegs → ConnPath → Cfg M.numRegs → Prop
  | 0, c₀, [], c₁ => c₀ = c₁
  | 0, _, _ :: _, _ => False
  | k + 1, c₀, ds, c₁ =>
    match M.stepNext n c₀ with
    | .det c' => dfsReachCfg M n k c' ds c₁
    | .exist cL cR | .univ cL cR =>
      match ds with
      | [] => False
      | .left :: rest => dfsReachCfg M n k cL rest c₁
      | .right :: rest => dfsReachCfg M n k cR rest c₁
    | _ => False

private theorem dfsReachCfg_len_le (M : RuzzoATM) (n : Nat) :
    ∀ (k : Nat) (c₀ : Cfg M.numRegs) (ds : ConnPath) (c₁ : Cfg M.numRegs),
      dfsReachCfg M n k c₀ ds c₁ → ds.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro c₀ ds c₁ hr
    cases ds with
    | nil => simp
    | cons _ _ => exact False.elim hr
  | succ k ih =>
    intro c₀ ds c₁ hr
    unfold dfsReachCfg at hr
    cases hst : M.stepNext n c₀ with
    | acc | rej | readBit _ _ _ => rw [hst] at hr; exact False.elim hr
    | det c' => rw [hst] at hr; exact Nat.le_trans (ih c' ds c₁ hr) (Nat.le_succ _)
    | exist cL cR | univ cL cR =>
      rw [hst] at hr
      cases ds with
      | nil => exact False.elim hr
      | cons d rest =>
        cases d <;> simp only [List.length_cons] <;> exact Nat.succ_le_succ (ih _ rest c₁ hr)

private theorem dfsReachCfg_append (M : RuzzoATM) (n : Nat) :
    ∀ (k₁ : Nat) (c₀ : Cfg M.numRegs) (ds₁ : ConnPath) (c₁ : Cfg M.numRegs)
      (d : Dir) (c₂ : Cfg M.numRegs),
      dfsReachCfg M n k₁ c₀ ds₁ c₁ →
      (∃ q₀ q₁, (M.stepNext n c₁ = .exist (q₀, c₁.2) (q₁, c₁.2) ∨
        M.stepNext n c₁ = .univ (q₀, c₁.2) (q₁, c₁.2)) ∧
        c₂ = (match d with | .left => q₀ | .right => q₁, c₁.2)) →
      dfsReachCfg M n (k₁ + 1) c₀ (ds₁ ++ [d]) c₂ := by
  intro k₁
  induction k₁ with
  | zero =>
    intro c₀ ds₁ c₁ d c₂ hr ⟨q₀, q₁, hs, hc2⟩
    cases ds₁ with
    | cons _ _ => exact False.elim hr
    | nil =>
      subst hr; simp only [List.nil_append, dfsReachCfg]
      rcases hs with h | h <;> rw [h] <;> cases d <;> exact hc2 ▸ rfl
  | succ k₁ ih =>
    intro c₀ ds₁ c₁ d c₂ hr hs
    unfold dfsReachCfg at hr ⊢
    cases hst : M.stepNext n c₀ with
    | acc | rej | readBit _ _ _ => rw [hst] at hr; exact False.elim hr
    | det c' => rw [hst] at hr; exact ih c' ds₁ c₁ d c₂ hr hs
    | exist cL cR =>
      rw [hst] at hr
      cases ds₁ with
      | nil => exact False.elim hr
      | cons d0 ds1 => cases d0 <;> simp only [List.cons_append] <;> exact ih _ ds1 c₁ d c₂ hr hs
    | univ cL cR =>
      rw [hst] at hr
      cases ds₁ with
      | nil => exact False.elim hr
      | cons d0 ds1 => cases d0 <;> simp only [List.cons_append] <;> exact ih _ ds1 c₁ d c₂ hr hs

private theorem dfsReachCfg_space (M : RuzzoATM) (x : Word) (S : Nat) :
    ∀ (k fuel : Nat) (c₀ : Cfg M.numRegs) (ds : ConnPath) (c₁ : Cfg M.numRegs),
      M.SpaceBoundedRun x S (k + fuel) c₀ →
      dfsReachCfg M x.length k c₀ ds c₁ →
      M.SpaceBoundedRun x S fuel c₁ := by
  intro k
  induction k with
  | zero =>
    intro fuel c₀ ds c₁ hsb hr
    cases ds with
    | nil => subst hr; simpa using hsb
    | cons _ _ => exact False.elim hr
  | succ k ih =>
    intro fuel c₀ ds c₁ hsb hr
    rw [show k + 1 + fuel = (k + fuel) + 1 by omega] at hsb
    unfold RuzzoATM.SpaceBoundedRun at hsb
    unfold dfsReachCfg at hr
    cases hst : M.stepNext x.length c₀ with
    | acc | rej | readBit _ _ _ => rw [hst] at hr; exact False.elim hr
    | det c' => rw [hst] at hsb hr; exact ih fuel c' ds c₁ hsb.2 hr
    | exist cL cR | univ cL cR =>
      rw [hst] at hsb hr
      cases ds with
      | nil => exact False.elim hr
      | cons d rest =>
        cases d
        · exact ih fuel cL rest c₁ hsb.2.1 hr
        · exact ih fuel cR rest c₁ hsb.2.2 hr

private theorem dfsSimReg_bounds (R R_H : Nat) (hR : 8 + R ≤ R_H) (hpos : 0 < R)
    (j : Nat) (hj : j < R) : (dfsSimReg R R_H hR j).1 = 8 + j := by
  simp [dfsSimReg, hpos, Nat.mod_eq_of_lt hj]

private theorem dfsSimReg_inj (R R_H : Nat) (hR : 8 + R ≤ R_H) (hpos : 0 < R) :
    ∀ a b, a < R → b < R → dfsSimReg R R_H hR a = dfsSimReg R R_H hR b → a = b := by
  intro a b ha hb h
  have := congrArg Fin.val h
  rw [dfsSimReg_bounds R R_H hR hpos a ha, dfsSimReg_bounds R R_H hR hpos b hb] at this
  omega

private theorem dfsSimReg_ne_ctrl (R R_H : Nat) (hR : 8 + R ≤ R_H) (hpos : 0 < R)
    (r : Fin R_H) (hr : r.1 < 8) (j : Nat) : dfsSimReg R R_H hR j ≠ r := by
  intro heq
  have := congrArg Fin.val heq
  simp only [dfsSimReg, hpos, ↓reduceDIte] at this
  omega

private theorem prog_clampPC_eq (M : RuzzoATM) (q : Nat) : M.prog[clampPC M q]? = M.prog[q]? := by
  unfold clampPC
  by_cases h : q < M.prog.length
  · simp [h]
  · simp [h]

private theorem spaceBoundedRun_inSpace {M : RuzzoATM} {x : Word} {S fuel : Nat}
    {c : Cfg M.numRegs} (h : M.SpaceBoundedRun x S fuel c) : c.InSpace S := by
  cases fuel with
  | zero => exact h
  | succ _ => exact h.1

private theorem detStep_spec (H : DetWordMachine) (M : RuzzoATM) (hR_pos : 0 < M.numRegs)
    (hR : 8 + M.numRegs ≤ H.numRegs) (x : Word) (S₀ S' : Nat)
    (hS'_clamp : ∀ q, clampPC M q < 2 ^ S')
    (hS'_ltS0 : ∀ v, v < 2 ^ S₀ → v < 2 ^ S')
    (hS'_n : x.length < 2 ^ S')
    (hS'_c : ∀ {pc : Nat} {dst : Fin M.numRegs} {v q : Nat}, M.prog[pc]? = some (Instr.setConst dst v q) → v < 2 ^ S')
    (qDone pc off : Nat) (ins : Instr M.numRegs) (regs : Fin H.numRegs → Nat)
    (c' : Cfg M.numRegs) (hins : M.prog[pc]? = some ins)
    (hblk : HasDetBlock H off (dfsDetStepArm M H.numRegs hR ⟨0, by omega⟩ qDone ins off))
    (hMstep : M.stepNext x.length (pc, fun j => regs (dfsSimReg M.numRegs H.numRegs hR j.1)) = .det c')
    (hc'_sp : c'.InSpace S₀) (hsp : Cfg.InSpace S' (off, regs)) :
    let rPC : Fin H.numRegs := ⟨0, by omega⟩
    let sim := dfsSimReg M.numRegs H.numRegs hR
    ∃ t ≤ 3, ∃ regs' : Fin H.numRegs → Nat,
      regs' rPC = clampPC M c'.1 ∧
      (∀ j : Fin M.numRegs, regs' (sim j.1) = c'.2 j) ∧
      (∀ r : Fin H.numRegs, r ≠ rPC → (∀ j : Fin M.numRegs, r ≠ sim j.1) → regs' r = regs r) ∧
      Cfg.InSpace S' (qDone, regs') ∧
      H.RunsTo x S' t (off, regs) (qDone, regs') := by
  intro rPC sim
  have hsim_inj : ∀ a b, a < M.numRegs → b < M.numRegs → sim a = sim b → a = b :=
    dfsSimReg_inj M.numRegs H.numRegs hR hR_pos
  have hne : ∀ (r : Fin H.numRegs), r.1 < 8 → ∀ j : Fin M.numRegs, sim j.1 ≠ r :=
    fun r hr j => dfsSimReg_ne_ctrl M.numRegs H.numRegs hR hR_pos r hr j.1
  have run1 : ∀ (v q' : Nat) (dst : Fin M.numRegs),
      H.step x (off, regs) = .next (off + 1, updateReg regs (sim dst.1) v) →
      H.prog[off + 1]? = some (.setConst rPC (clampPC M q') qDone) →
      v < 2 ^ S' →
      ∃ t ≤ 3, ∃ regs' : Fin H.numRegs → Nat,
        regs' rPC = clampPC M q' ∧
        (∀ j : Fin M.numRegs, regs' (sim j.1) = updateReg (fun i => regs (sim i.1)) dst v j) ∧
        (∀ r : Fin H.numRegs, r ≠ rPC → (∀ j : Fin M.numRegs, r ≠ sim j.1) → regs' r = regs r) ∧
        Cfg.InSpace S' (qDone, regs') ∧
        H.RunsTo x S' t (off, regs) (qDone, regs') := by
    intro v q' dst hs0 p1 hv
    let r1 := updateReg regs (sim dst.1) v
    let r2 := updateReg r1 rPC (clampPC M q')
    have hsp1 : Cfg.InSpace S' (off + 1, r1) := inSpace_update hsp hv
    have hs1 : H.step x (off + 1, r1) = .next (qDone, r2) := by
      unfold DetWordMachine.step; rw [p1]
    have hsp2 : Cfg.InSpace S' (qDone, r2) := inSpace_update hsp1 (hS'_clamp q')
    refine ⟨2, by omega, r2, updateReg_same _ _ _, fun j => ?_, fun r hr1 hr2 => ?_, hsp2,
      (DetWordMachine.RunsTo.single hsp hs0).trans (DetWordMachine.RunsTo.single hsp1 hs1)⟩
    · dsimp [r2, r1]; rw [updateReg_ne _ (hne rPC (by dsimp [rPC]; omega) j)]
      by_cases hj : j = dst
      · subst hj; simp [updateReg]
      · have hnj : sim j.1 ≠ sim dst.1 := fun heq =>
          hj (Fin.ext (hsim_inj j.1 dst.1 j.2 dst.2 heq))
        simp [updateReg, hj, hnj]
    · dsimp [r2, r1]; rw [updateReg_ne _ hr1, updateReg_ne _ (hr2 dst)]
  unfold RuzzoATM.stepNext at hMstep; rw [hins] at hMstep
  cases ins with
  | accept | reject | checkInputBit _ _ _ | branchExist _ _ | branchUniv _ _ =>
    simp at hMstep
  | goto q =>
    simp only [StepKind.det.injEq] at hMstep; subst hMstep
    have p0 : H.prog[off + 0]? = some (.setConst rPC (clampPC M q) qDone) :=
      det_get? hblk (i := 0) rfl
    have hs0 : H.step x (off, regs) = .next (qDone, updateReg regs rPC (clampPC M q)) := by
      unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]
    refine ⟨1, by omega, updateReg regs rPC (clampPC M q), updateReg_same _ _ _,
      fun j => updateReg_ne _ (hne rPC (by dsimp [rPC]; omega) j) _,
      fun r hr _ => updateReg_ne _ hr _,
      inSpace_update hsp (hS'_clamp q), DetWordMachine.RunsTo.single hsp hs0⟩
  | branchZero r qZ qP =>
    simp only [StepKind.det.injEq] at hMstep; subst hMstep
    have p0 : H.prog[off + 0]? = some (.branchZero (sim r.1) (off + 1) (off + 2)) :=
      det_get? hblk (i := 0) rfl
    have p1 : H.prog[off + 1]? = some (.setConst rPC (clampPC M qZ) qDone) :=
      det_get? hblk (i := 1) rfl
    have p2 : H.prog[off + 2]? = some (.setConst rPC (clampPC M qP) qDone) :=
      det_get? hblk (i := 2) rfl
    by_cases hz : regs (sim r.1) = 0
    · have hs0 : H.step x (off, regs) = .next (off + 1, regs) := by
        unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]; simp [hz]
      have hs1 : H.step x (off + 1, regs) = .next (qDone, updateReg regs rPC (clampPC M qZ)) := by
        unfold DetWordMachine.step; rw [p1]
      refine ⟨2, by omega, updateReg regs rPC (clampPC M qZ),
        by simp [sim, hz, updateReg_same],
        fun j => updateReg_ne _ (hne rPC (by dsimp [rPC]; omega) j) _,
        fun r' hr' _ => updateReg_ne _ hr' _,
        inSpace_update hsp (hS'_clamp qZ),
        (DetWordMachine.RunsTo.single hsp hs0).trans (DetWordMachine.RunsTo.single (inSpace_pc hsp) hs1)⟩
    · have hne0 : (regs (sim r.1) == 0) = false := beq_false_of_ne hz
      have hs0 : H.step x (off, regs) = .next (off + 2, regs) := by
        unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]; simp [hne0]
      have hs2 : H.step x (off + 2, regs) = .next (qDone, updateReg regs rPC (clampPC M qP)) := by
        unfold DetWordMachine.step; rw [p2]
      refine ⟨2, by omega, updateReg regs rPC (clampPC M qP),
        by simp [sim, hne0, updateReg_same],
        fun j => updateReg_ne _ (hne rPC (by dsimp [rPC]; omega) j) _,
        fun r' hr' _ => updateReg_ne _ hr' _,
        inSpace_update hsp (hS'_clamp qP),
        (DetWordMachine.RunsTo.single hsp hs0).trans (DetWordMachine.RunsTo.single (inSpace_pc hsp) hs2)⟩
  | branchOdd r qE qO =>
    simp only [StepKind.det.injEq] at hMstep; subst hMstep
    have p0 : H.prog[off + 0]? = some (.branchOdd (sim r.1) (off + 1) (off + 2)) :=
      det_get? hblk (i := 0) rfl
    have p1 : H.prog[off + 1]? = some (.setConst rPC (clampPC M qE) qDone) :=
      det_get? hblk (i := 1) rfl
    have p2 : H.prog[off + 2]? = some (.setConst rPC (clampPC M qO) qDone) :=
      det_get? hblk (i := 2) rfl
    by_cases ho : regs (sim r.1) % 2 = 1
    · have hs0 : H.step x (off, regs) = .next (off + 2, regs) := by
        unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]; simp [ho]
      have hs2 : H.step x (off + 2, regs) = .next (qDone, updateReg regs rPC (clampPC M qO)) := by
        unfold DetWordMachine.step; rw [p2]
      refine ⟨2, by omega, updateReg regs rPC (clampPC M qO),
        by simp [sim, ho, updateReg_same],
        fun j => updateReg_ne _ (hne rPC (by dsimp [rPC]; omega) j) _,
        fun r' hr' _ => updateReg_ne _ hr' _,
        inSpace_update hsp (hS'_clamp qO),
        (DetWordMachine.RunsTo.single hsp hs0).trans (DetWordMachine.RunsTo.single (inSpace_pc hsp) hs2)⟩
    · have hev : regs (sim r.1) % 2 = 0 := by omega
      have hs0 : H.step x (off, regs) = .next (off + 1, regs) := by
        unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]; simp [hev]
      have hs1 : H.step x (off + 1, regs) = .next (qDone, updateReg regs rPC (clampPC M qE)) := by
        unfold DetWordMachine.step; rw [p1]
      refine ⟨2, by omega, updateReg regs rPC (clampPC M qE),
        by simp [sim, hev, updateReg_same],
        fun j => updateReg_ne _ (hne rPC (by dsimp [rPC]; omega) j) _,
        fun r' hr' _ => updateReg_ne _ hr' _,
        inSpace_update hsp (hS'_clamp qE),
        (DetWordMachine.RunsTo.single hsp hs0).trans (DetWordMachine.RunsTo.single (inSpace_pc hsp) hs1)⟩
  | setConst d v q =>
    simp only [StepKind.det.injEq] at hMstep; subst hMstep
    have p0 : H.prog[off + 0]? = some (.setConst (sim d.1) v (off + 1)) :=
      det_get? hblk (i := 0) rfl
    have p1 : H.prog[off + 1]? = some (.setConst rPC (clampPC M q) qDone) :=
      det_get? hblk (i := 1) rfl
    exact run1 v q d (by unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]) p1 (hS'_c hins)
  | copy d s q =>
    simp only [StepKind.det.injEq] at hMstep; subst hMstep
    have p0 : H.prog[off + 0]? = some (.copy (sim d.1) (sim s.1) (off + 1)) :=
      det_get? hblk (i := 0) rfl
    have p1 : H.prog[off + 1]? = some (.setConst rPC (clampPC M q) qDone) :=
      det_get? hblk (i := 1) rfl
    exact run1 (regs (sim s.1)) q d
        (by unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]) p1 (hsp (sim s.1))
  | loadLen d q =>
    simp only [StepKind.det.injEq] at hMstep; subst hMstep
    have p0 : H.prog[off + 0]? = some (.loadLen (sim d.1) (off + 1)) :=
      det_get? hblk (i := 0) rfl
    have p1 : H.prog[off + 1]? = some (.setConst rPC (clampPC M q) qDone) :=
      det_get? hblk (i := 1) rfl
    exact run1 x.length q d (by unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]) p1 hS'_n
  | shlBit d b q =>
    simp only [StepKind.det.injEq] at hMstep; subst hMstep
    have p0 : H.prog[off + 0]? = some (.shlBit (sim d.1) b (off + 1)) :=
      det_get? hblk (i := 0) rfl
    have p1 : H.prog[off + 1]? = some (.setConst rPC (clampPC M q) qDone) :=
      det_get? hblk (i := 1) rfl
    have hv : 2 * regs (sim d.1) + b.toNat < 2 ^ S' := hS'_ltS0 _ (by simpa using hc'_sp d)
    exact run1 (2 * regs (sim d.1) + b.toNat) q d
      (by unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]) p1 hv
  | shr d q =>
    simp only [StepKind.det.injEq] at hMstep; subst hMstep
    have p0 : H.prog[off + 0]? = some (.shr (sim d.1) (off + 1)) :=
      det_get? hblk (i := 0) rfl
    have p1 : H.prog[off + 1]? = some (.setConst rPC (clampPC M q) qDone) :=
      det_get? hblk (i := 1) rfl
    exact run1 (regs (sim d.1) / 2) q d
      (by unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]) p1
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp (sim d.1)))
  | inc d q =>
    simp only [StepKind.det.injEq] at hMstep; subst hMstep
    have p0 : H.prog[off + 0]? = some (.inc (sim d.1) (off + 1)) :=
      det_get? hblk (i := 0) rfl
    have p1 : H.prog[off + 1]? = some (.setConst rPC (clampPC M q) qDone) :=
      det_get? hblk (i := 1) rfl
    have hv : regs (sim d.1) + 1 < 2 ^ S' := hS'_ltS0 _ (by simpa using hc'_sp d)
    exact run1 (regs (sim d.1) + 1) q d
      (by unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]) p1 hv
  | dec d q =>
    simp only [StepKind.det.injEq] at hMstep; subst hMstep
    have p0 : H.prog[off + 0]? = some (.dec (sim d.1) (off + 1)) :=
      det_get? hblk (i := 0) rfl
    have p1 : H.prog[off + 1]? = some (.setConst rPC (clampPC M q) qDone) :=
      det_get? hblk (i := 1) rfl
    exact run1 (regs (sim d.1) - 1) q d
      (by unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]) p1
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hsp (sim d.1)))

private theorem detDisp_spec (H : DetWordMachine) (hR : 8 ≤ H.numRegs) (x : Word)
    (P S' off stride offTab qOob : Nat) (regs : Fin H.numRegs → Nat)
    (hcopy : H.prog[off]? = some (.copy ⟨6, by omega⟩ ⟨0, by omega⟩ (off + 1)))
    (hblk : HasDetBlock H (off + 1)
      ((pcDispChain ⟨6, by omega⟩ stride P (off + 1) offTab qOob).map (Instr.toDetWord 0 0)))
    (hsp : Cfg.InSpace S' (off, regs)) :
    let rPC : Fin H.numRegs := ⟨0, by omega⟩
    let rTmp1 : Fin H.numRegs := ⟨6, by omega⟩
    ∃ t ≤ 2 * P + 2, ∃ regs' : Fin H.numRegs → Nat,
      (∀ r : Fin H.numRegs, r ≠ rTmp1 → regs' r = regs r) ∧
      Cfg.InSpace S' (if regs rPC < P then offTab + stride * regs rPC else qOob, regs') ∧
      H.RunsTo x S' t (off, regs)
        (if regs rPC < P then offTab + stride * regs rPC else qOob, regs') := by
  intro rPC rTmp1
  let r1 := updateReg regs rTmp1 (regs rPC)
  have hsp1 : Cfg.InSpace S' (off + 1, r1) := inSpace_update hsp (hsp rPC)
  have hs0 : H.step x (off, regs) = .next (off + 1, r1) := by
    unfold DetWordMachine.step; rw [hcopy]
  have hnd : ∀ ins ∈ pcDispChain rTmp1 stride P (off + 1) offTab qOob,
      (∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁) ∧
      (∀ i isExp oob, ins ≠ .checkInputBit i isExp oob) ∧ ins ≠ .accept ∧ ins ≠ .reject := by
    intro ins hins
    have hdn := pcDispChain_det_noInput rTmp1 stride P (off + 1) offTab qOob ins hins
    have hna : ∀ m o1 oT (hi : ins ∈ pcDispChain rTmp1 stride m o1 oT qOob),
        ins ≠ .accept ∧ ins ≠ .reject := by
      intro m
      induction m with
      | zero => intro o1 oT hi; simp [pcDispChain] at hi; rw [hi]; exact ⟨by simp, by simp⟩
      | succ m ih =>
        intro o1 oT hi
        rcases List.mem_append.mp hi with ha | hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> exact ⟨by simp, by simp⟩
        · exact ih _ _ hb
    exact ⟨hdn.1.1, hdn.1.2, hdn.2, (hna P (off + 1) offTab hins).1, (hna P (off + 1) offTab hins).2⟩
  have hsb := hasBlock_shadow_of_det _ hblk hnd
  obtain ⟨tD, htD, hrD⟩ := pcDispChain_spec (H := H.toShadowATM) (tmp := rTmp1) (stride := stride)
    P (off + 1) offTab qOob x.length S' r1 hsb hsp1
  have hrD' : H.RunsTo x S' tD (off + 1, r1)
      (if r1 rTmp1 < P then offTab + stride * r1 rTmp1 else qOob, updateReg r1 rTmp1 (r1 rTmp1 - P)) :=
    DetWordMachine.RunsTo.ofShadow hrD
  have hr1t : r1 rTmp1 = regs rPC := updateReg_same _ _ _
  rw [hr1t] at hrD'
  let r2 := updateReg r1 rTmp1 (regs rPC - P)
  refine ⟨1 + tD, by omega, r2, fun r hr => ?_, ?_, (DetWordMachine.RunsTo.single hsp hs0).trans hrD'⟩
  · dsimp [r2, r1]; rw [updateReg_ne _ hr, updateReg_ne _ hr]
  · exact inSpace_update hsp1 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hsp rPC))

private theorem dfsSim_spec (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (x : Word)
    (S₀ t₀ : Nat) (hh₀ : M.HaltsIn x t₀ (initWordCfg M.numRegs))
    (hsb₀ : M.SpaceBoundedRun x S₀ t₀ (initWordCfg M.numRegs)) :
    let H := dfsDetMachine M hR_pos
    let S' := max t₀ S₀ + bitWidth x.length + bitWidth (M.prog.length + 1) + M.constBound + 4
    let W := (t₀ + 1) * (2 * M.prog.length + 12) + M.numRegs + 25
    ∃ t ≤ 2 ^ t₀ * (2 * W) + 6,
      H.HaltsIn x t (initWordCfg H.numRegs) ∧
      H.SpaceBoundedRun x S' t (initWordCfg H.numRegs) ∧
      H.eval x t (initWordCfg H.numRegs) = M.eval x t₀ (initWordCfg M.numRegs) := by
  intro H S' W
  let R := M.numRegs; let R_H := H.numRegs; let P := M.prog.length
  have hR : 8 + R ≤ R_H := by dsimp [R_H, H, dfsDetMachine]; omega
  let rPC : Fin R_H := ⟨0, by omega⟩; let rPath : Fin R_H := ⟨1, by omega⟩
  let rLen : Fin R_H := ⟨2, by omega⟩; let rRes : Fin R_H := ⟨3, by omega⟩
  let rPlay : Fin R_H := ⟨4, by omega⟩; let rCnt : Fin R_H := ⟨5, by omega⟩
  let rTmp1 : Fin R_H := ⟨6, by omega⟩; let rTmp2 : Fin R_H := ⟨7, by omega⟩
  let sim := dfsSimReg R R_H hR
  have hsim_inj : ∀ a b, a < R → b < R → sim a = sim b → a = b :=
    dfsSimReg_inj R R_H hR hR_pos
  have hne : ∀ (r : Fin R_H), r.1 < 8 → ∀ j : Fin R, sim j.1 ≠ r :=
    fun r hr j => dfsSimReg_ne_ctrl R R_H hR hR_pos r hr j.1
  let oDesc := 3; let oRejRes := oDesc + 2 * P + 2; let oAccRes := oRejRes + 1
  let oAscend := oRejRes + 2; let oReplay := oAscend + 9
  let oRepStep := oReplay + 12 + R; let oGoRight := oRepStep + 2 * P + 2
  let oDescTab := oGoRight + 3; let oRepTab := oDescTab + 8 * P
  have hbH : HasDetBlock H 0 H.prog := hasDetBlock_self H
  have hpLen : ∀ qOff, (pcDispChain rTmp1 8 P (oDesc + 1) oDescTab qOff).length = 2 * P + 1 :=
    fun _ => pcDispChain_length _ _ _ _ _ _
  have hS'_clamp : ∀ q, clampPC M q < 2 ^ S' := fun q =>
    Nat.lt_of_lt_of_le (clampPC_lt M q)
      (Nat.pow_le_pow_right (by omega) (by dsimp [S', atmQBits, P]; omega))
  have hS'_ltS0 : ∀ v, v < 2 ^ S₀ → v < 2 ^ S' := fun v hv =>
    Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by dsimp [S']; omega))
  have hS'_powT : 2 ^ t₀ ≤ 2 ^ S' :=
    Nat.pow_le_pow_right (by omega) (by dsimp [S']; omega)
  have hbSplit := hbH
  dsimp only [H, dfsDetMachine] at hbSplit
  have hS'_gt1 : 1 < 2 ^ S' :=
    Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by dsimp [S']; omega))
  have hbBoot : HasDetBlock H 0 [.setConst rPath 0 1, .setConst rLen 0 2, .setConst rPC 0 oDesc] :=
    hbSplit.append_left
  have hbS1 := hasDetBlock_tail oDesc hbSplit rfl
  have hbDescCopy : H.prog[oDesc]? = some (.copy rTmp1 rPC (oDesc + 1)) :=
    det_get? hbS1.append_left (i := 0) rfl
  have hbS2 := hasDetBlock_tail (oDesc + 1) hbS1 rfl
  have hbDescDisp : HasDetBlock H (oDesc + 1)
      ((pcDispChain rTmp1 8 P (oDesc + 1) oDescTab oRejRes).map (Instr.toDetWord 0 0)) :=
    hbS2.append_left
  have hbS3 := hasDetBlock_tail oRejRes hbS2 (by
      rw [List.length_map, pcDispChain_length]; dsimp [oRejRes]; omega)
  have hbRejRes : HasDetBlock H oRejRes [.setConst rRes 0 oAscend, .setConst rRes 1 oAscend] :=
    hbS3.append_left
  have hbS4 := hasDetBlock_tail oAscend hbS3 rfl
  have hbAsc : HasDetBlock H oAscend
      [.branchZero rLen (oAscend + 1) (oAscend + 4),
       .branchZero rRes (oAscend + 2) (oAscend + 3),
       .reject, .accept,
       .branchOdd rPath (oAscend + 5) (oAscend + 7),
       .shr rPath (oAscend + 6), .dec rLen oReplay,
       .shr rPath (oAscend + 8), .dec rLen oAscend] :=
    hbS4.append_left
  have hbS5 := hasDetBlock_tail oReplay hbS4 rfl
  have hbRepInit : HasDetBlock H oReplay
      [.copy rTmp1 rPath (oReplay + 1), .copy rCnt rLen (oReplay + 2),
       .setConst rPlay 0 (oReplay + 3)] :=
    hbS5.append_left
  have hbS6 := hasDetBlock_tail (oReplay + 3) hbS5 rfl
  have hbPeelRev : HasDetBlock H (oReplay + 3)
      ((peelRevBitsBlock rTmp1 rPlay rCnt rTmp2 (oReplay + 3) (oReplay + 10)).map
        (Instr.toDetWord 0 0)) :=
    hbS6.append_left
  have hbS7 := hasDetBlock_tail (oReplay + 10) hbS6 (by simp [peelRevBitsBlock])
  have hbRepMid : HasDetBlock H (oReplay + 10)
      [.copy rCnt rLen (oReplay + 11), .setConst rPC 0 (oReplay + 12)] :=
    hbS7.append_left
  have hbS8 := hasDetBlock_tail (oReplay + 12) hbS7 rfl
  have hbRepZero : HasDetBlock H (oReplay + 12)
      ((zeroRegsChain sim 0 R (oReplay + 12)).map (Instr.toDetWord 0 0)) :=
    hbS8.append_left
  have hbS9 := hasDetBlock_tail oRepStep hbS8 (by
      rw [List.length_map, zeroRegsChain_length])
  have hbRepCopy : H.prog[oRepStep]? = some (.copy rTmp1 rPC (oRepStep + 1)) :=
    det_get? hbS9.append_left (i := 0) rfl
  have hbS10 := hasDetBlock_tail (oRepStep + 1) hbS9 rfl
  have hbRepDisp : HasDetBlock H (oRepStep + 1)
      ((pcDispChain rTmp1 12 P (oRepStep + 1) oRepTab (oAscend + 2)).map
        (Instr.toDetWord 0 0)) :=
    hbS10.append_left
  have hbS11 := hasDetBlock_tail oGoRight hbS10 (by
      rw [List.length_map, pcDispChain_length]; dsimp [oGoRight]; omega)
  have hbGoRight : HasDetBlock H oGoRight
      [.shlBit rPath true (oGoRight + 1), .inc rLen (oGoRight + 2), .goto oDesc] :=
    hbS11.append_left
  have hbS12 := hasDetBlock_tail oDescTab hbS11 rfl
  have hbDescTab : HasDetBlock H oDescTab
      (buildDetArmTable (dfsDescArm M R_H hR oDesc oRejRes oAccRes) 0 P oDescTab) :=
    hbS12.append_left
  have hbRepTab : HasDetBlock H oRepTab
      (buildDetArmTable (dfsRepArm M R_H hR oAscend oRepStep oGoRight (oAscend + 2)) 0 P oRepTab) :=
    hasDetBlock_at hbS12.append_right (by
      rw [buildDetArmTable_length _
        (fun pc off => dfsDescArm_length M (8 + M.numRegs) (le_refl _) oDesc oRejRes oAccRes pc off)])
  have hDetStep := detStep_spec H M hR_pos hR x S₀ S'
    hS'_clamp hS'_ltS0
    (Nat.lt_of_lt_of_le (lt_two_pow_bitWidth x.length) (Nat.pow_le_pow_right (by omega) (by dsimp [S']; omega)))
    (fun {pc dst v q} heq => Nat.lt_of_lt_of_le (M.setConst_lt_constBound (List.mem_of_getElem? heq))
      (Nat.pow_le_pow_right (by omega) (by dsimp [S']; omega)))
  have hDisp := detDisp_spec H (by dsimp [H, dfsDetMachine]; omega) x P S'
  have hReplay : ∀ (k₁ : Nat) (ds₁ : ConnPath) (c₁ : Cfg R) (res : Bool) (regs : Fin R_H → Nat),
      k₁ < t₀ →
      dfsReachCfg M x.length k₁ (initWordCfg R) ds₁ c₁ →
      (∃ q₀ q₁, M.stepNext x.length c₁ = .exist (q₀, c₁.2) (q₁, c₁.2) ∨
        M.stepNext x.length c₁ = .univ (q₀, c₁.2) (q₁, c₁.2)) →
      regs rPath = encodePath ds₁.reverse →
      regs rLen = ds₁.length →
      regs rRes = res.toNat →
      Cfg.InSpace S' (oReplay, regs) →
      ∃ t ≤ W, ∃ qOut regs',
        (match M.stepNext x.length c₁ with
        | .exist (q₀, _) (q₁, _) =>
          if res then qOut = oAscend ∧ regs' rRes = 1 ∧ regs' rPath = encodePath ds₁.reverse ∧
            regs' rLen = ds₁.length
          else qOut = oDesc ∧ regs' rPC = clampPC M q₁ ∧
            regs' rPath = encodePath (ds₁ ++ [Dir.right]).reverse ∧ regs' rLen = ds₁.length + 1 ∧
            (∀ j : Fin R, regs' (sim j.1) = c₁.2 j)
        | .univ (q₀, _) (q₁, _) =>
          if res then qOut = oDesc ∧ regs' rPC = clampPC M q₁ ∧
            regs' rPath = encodePath (ds₁ ++ [Dir.right]).reverse ∧ regs' rLen = ds₁.length + 1 ∧
            (∀ j : Fin R, regs' (sim j.1) = c₁.2 j)
          else qOut = oAscend ∧ regs' rRes = 0 ∧ regs' rPath = encodePath ds₁.reverse ∧
            regs' rLen = ds₁.length
        | _ => False) ∧
        Cfg.InSpace S' (qOut, regs') ∧
        H.RunsTo x S' t (oReplay, regs) (qOut, regs') := by
    intro k₁ ds₁ c₁ res regs hk₁ hreach hbr hrPath hrLen hrRes hsp
    have hds_le : ds₁.length ≤ k₁ := dfsReachCfg_len_le M x.length k₁ _ ds₁ c₁ hreach
    have pI0 : H.prog[oReplay + 0]? = some (.copy rTmp1 rPath (oReplay + 1)) := det_get? hbRepInit (i := 0) rfl
    have pI1 : H.prog[oReplay + 1]? = some (.copy rCnt rLen (oReplay + 2)) := det_get? hbRepInit (i := 1) rfl
    have pI2 : H.prog[oReplay + 2]? = some (.setConst rPlay 0 (oReplay + 3)) := det_get? hbRepInit (i := 2) rfl
    let rI1 := updateReg regs rTmp1 (regs rPath)
    let rI2 := updateReg rI1 rCnt (regs rLen)
    let rI3 := updateReg rI2 rPlay 0
    have hspI1 : Cfg.InSpace S' (oReplay + 1, rI1) := inSpace_update hsp (hsp rPath)
    have hspI2 : Cfg.InSpace S' (oReplay + 2, rI2) := inSpace_update hspI1 (hspI1 rLen)
    have hspI3 : Cfg.InSpace S' (oReplay + 3, rI3) := inSpace_update hspI2 (Nat.two_pow_pos _)
    have hsInit : H.RunsTo x S' 3 (oReplay, regs) (oReplay + 3, rI3) :=
      (DetWordMachine.RunsTo.single hsp
          (by unfold DetWordMachine.step; rw [Nat.add_zero] at pI0; rw [pI0]; try rfl)).trans
        ((DetWordMachine.RunsTo.single hspI1 (by unfold DetWordMachine.step; rw [pI1]; try rfl)).trans
          (DetWordMachine.RunsTo.single hspI2 (by unfold DetWordMachine.step; rw [pI2]; try rfl)))
    have hndPeel : ∀ ins ∈ peelRevBitsBlock rTmp1 rPlay rCnt rTmp2 (oReplay + 3) (oReplay + 10),
        (∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁) ∧
        (∀ i isExp oob, ins ≠ .checkInputBit i isExp oob) ∧ ins ≠ .accept ∧ ins ≠ .reject := by
      intro ins hins
      simp only [peelRevBitsBlock, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ _ => by simp, by simp, by simp⟩
    have hfitPeel : 2 ^ rI3 rCnt * (rI3 rPlay + 1) ≤ 2 ^ S' := by
      have hc : rI3 rCnt = ds₁.length := by
        dsimp [rI3, rI2, rI1]; simp [rPlay, rCnt, rLen, hrLen]
      have hp : rI3 rPlay = 0 := updateReg_same _ _ _
      rw [hc, hp, Nat.add_zero, Nat.mul_one]
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hS'_powT
    have hPeelS := peelRevBitsBlock_spec (H := H.toShadowATM) (n := x.length)
      (by simp [Fin.ext_iff, rTmp1, rPlay] : rTmp1 ≠ rPlay)
      (by simp [Fin.ext_iff, rTmp1, rTmp2] : rTmp1 ≠ rTmp2)
      (by simp [Fin.ext_iff, rPlay, rTmp2] : rPlay ≠ rTmp2)
      (by simp [Fin.ext_iff, rCnt, rTmp2] : rCnt ≠ rTmp2)
      (by simp [Fin.ext_iff, rCnt, rTmp1] : rCnt ≠ rTmp1)
      (by simp [Fin.ext_iff, rCnt, rPlay] : rCnt ≠ rPlay)
      (hasBlock_shadow_of_det _ hbPeelRev hndPeel) rI3 hspI3 hfitPeel
    have hPeel := DetWordMachine.RunsTo.ofShadow hPeelS
    let rP4 := updateReg (updateReg (updateReg rI3 rTmp2 0) rTmp1 (rI3 rTmp1 / 2 ^ rI3 rCnt))
      rPlay (peelRevVal (rI3 rCnt) (rI3 rTmp1) (rI3 rPlay))
    have hrCnt_eq : rI3 rCnt = ds₁.length := by
      dsimp [rI3, rI2, rI1]; simp [rPlay, rCnt, rLen, hrLen]
    have hrP4_play : rP4 rPlay = encodePath ds₁ := by
      have hsrc : rI3 rTmp1 = encodePath ds₁.reverse := by
        dsimp [rI3, rI2, rI1]; simp [rPlay, rCnt, rTmp1, rLen, hrPath]
      have hdst : rI3 rPlay = 0 := updateReg_same _ _ _
      dsimp [rP4]; rw [updateReg_same, hrCnt_eq, hsrc, hdst]
      exact peelRevVal_encodePath_reverse ds₁
    have hspP4 : Cfg.InSpace S' (oReplay + 10, rP4) := by
      have h1 : Cfg.InSpace S' (oReplay + 10, updateReg rI3 rTmp2 0) :=
        inSpace_update hspI3 (Nat.two_pow_pos _)
      have h2 : Cfg.InSpace S'
          (oReplay + 10, updateReg (updateReg rI3 rTmp2 0) rTmp1 (rI3 rTmp1 / 2 ^ rI3 rCnt)) :=
        inSpace_update h1 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hspI3 rTmp1))
      dsimp only [rP4]; refine inSpace_update h2 ?_
      rw [hrCnt_eq, show rI3 rTmp1 = encodePath ds₁.reverse from by
        dsimp [rI3, rI2, rI1]; simp [rPlay, rCnt, rTmp1, rLen, hrPath],
        show rI3 rPlay = 0 from updateReg_same _ _ _, peelRevVal_encodePath_reverse]
      exact Nat.lt_of_lt_of_le (encodePath_lt_two_pow ds₁)
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hS'_powT)
    have pM0 : H.prog[oReplay + 10 + 0]? = some (.copy rCnt rLen (oReplay + 11)) := det_get? hbRepMid (i := 0) rfl
    have pM1 : H.prog[oReplay + 10 + 1]? = some (.setConst rPC 0 (oReplay + 12)) := det_get? hbRepMid (i := 1) rfl
    let rM1 := updateReg rP4 rCnt (rP4 rLen)
    let rM2 := updateReg rM1 rPC 0
    have hspM1 : Cfg.InSpace S' (oReplay + 11, rM1) := inSpace_update hspP4 (hspP4 rLen)
    have hspM2 : Cfg.InSpace S' (oReplay + 12, rM2) := inSpace_update hspM1 (Nat.two_pow_pos _)
    have hsMid : H.RunsTo x S' 2 (oReplay + 10, rP4) (oReplay + 12, rM2) :=
      (DetWordMachine.RunsTo.single hspP4
          (by unfold DetWordMachine.step; rw [Nat.add_zero] at pM0; rw [pM0]; try rfl)).trans
        (DetWordMachine.RunsTo.single hspM1 (by unfold DetWordMachine.step; rw [pM1]; try rfl))
    have hndZero : ∀ ins ∈ zeroRegsChain sim 0 R (oReplay + 12),
        (∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁) ∧
        (∀ i isExp oob, ins ≠ .checkInputBit i isExp oob) ∧ ins ≠ .accept ∧ ins ≠ .reject := by
      intro ins hins
      have h1 := zeroRegsChain_det_noInput sim 0 R (oReplay + 12) ins hins
      have hna : ∀ m off' (hi : ins ∈ zeroRegsChain sim off' m (oReplay + 12 + off')),
          ins ≠ .accept ∧ ins ≠ .reject := by
        intro m
        induction m with
        | zero => intro off' hi; simp [zeroRegsChain] at hi
        | succ m ih =>
          intro off' hi
          rcases List.mem_cons.mp hi with rfl | hb
          · exact ⟨by simp, by simp⟩
          · exact ih (off' + 1) (by simpa [Nat.add_assoc] using hb)
      exact ⟨h1.1.1, h1.1.2, h1.2, (hna R 0 hins).1, (hna R 0 hins).2⟩
    obtain ⟨rZ, hzZ, hoZ, hspZ, hsZeroS⟩ := zeroRegsChain_spec (H := H.toShadowATM)
      (regAt := sim) R 0 (oReplay + 12) x.length S' rM2
      (hasBlock_shadow_of_det _ hbRepZero hndZero) hspM2
      (fun a b ha hb => hsim_inj a b (by omega) (by omega))
    have hsZero : H.RunsTo x S' R (oReplay + 12, rM2) (oRepStep, rZ) := by
      have h1 := DetWordMachine.RunsTo.ofShadow hsZeroS
      rwa [show oReplay + 12 + R = oRepStep from rfl] at h1
    have hspZ' : Cfg.InSpace S' (oRepStep, rZ) := by
      rwa [show oReplay + 12 + R = oRepStep from rfl] at hspZ
    have hRepLoop : ∀ (k₂ k_done : Nat) (ds_pre ds_rem : ConnPath) (c_cur : Cfg R)
        (regs_cur : Fin R_H → Nat),
        k_done + k₂ = k₁ → ds_pre ++ ds_rem = ds₁ →
        dfsReachCfg M x.length k_done (initWordCfg R) ds_pre c_cur →
        dfsReachCfg M x.length k₂ c_cur ds_rem c₁ →
        regs_cur rPC = clampPC M c_cur.1 →
        regs_cur rCnt = ds_rem.length →
        regs_cur rPlay = encodePath ds_rem →
        regs_cur rPath = encodePath ds₁.reverse →
        regs_cur rLen = ds₁.length →
        regs_cur rRes = res.toNat →
        (∀ j : Fin R, regs_cur (sim j.1) = c_cur.2 j) →
        Cfg.InSpace S' (oRepStep, regs_cur) →
        ∃ t ≤ (k₂ + 1) * (2 * P + 7) + 4, ∃ qOut regs',
          (match M.stepNext x.length c₁ with
          | .exist (q₀, _) (q₁, _) =>
            if res then qOut = oAscend ∧ regs' rRes = 1 ∧ regs' rPath = encodePath ds₁.reverse ∧
              regs' rLen = ds₁.length
            else qOut = oDesc ∧ regs' rPC = clampPC M q₁ ∧
              regs' rPath = encodePath (ds₁ ++ [Dir.right]).reverse ∧ regs' rLen = ds₁.length + 1 ∧
              (∀ j : Fin R, regs' (sim j.1) = c₁.2 j)
          | .univ (q₀, _) (q₁, _) =>
            if res then qOut = oDesc ∧ regs' rPC = clampPC M q₁ ∧
              regs' rPath = encodePath (ds₁ ++ [Dir.right]).reverse ∧ regs' rLen = ds₁.length + 1 ∧
              (∀ j : Fin R, regs' (sim j.1) = c₁.2 j)
            else qOut = oAscend ∧ regs' rRes = 0 ∧ regs' rPath = encodePath ds₁.reverse ∧
              regs' rLen = ds₁.length
          | _ => False) ∧
          Cfg.InSpace S' (qOut, regs') ∧
          H.RunsTo x S' t (oRepStep, regs_cur) (qOut, regs') := by
      intro k₂
      induction k₂ with
      | zero =>
        intro k_done ds_pre ds_rem c_cur regs_cur hk hkds _ hr2 hrPC hrCnt hrPlay hrP hrL hrR hsim hspC
        cases ds_rem with
        | cons _ _ => exact False.elim hr2
        | nil =>
          rcases hr2 with rfl
          have hZeroArm : ∀ (isU : Bool) (q₀ q₁ : Nat),
              M.prog[c_cur.1]? = some (if isU then .branchUniv q₀ q₁ else .branchExist q₀ q₁) →
              ∃ t ≤ 2 * P + 7 + 4, ∃ qOut regs',
                (if (res != isU) then
                   qOut = oAscend ∧ regs' rRes = res.toNat ∧ regs' rPath = encodePath ds₁.reverse ∧
                     regs' rLen = ds₁.length
                 else
                   qOut = oDesc ∧ regs' rPC = clampPC M q₁ ∧
                     regs' rPath = encodePath (ds₁ ++ [Dir.right]).reverse ∧ regs' rLen = ds₁.length + 1 ∧
                     (∀ j : Fin R, regs' (sim j.1) = c_cur.2 j)) ∧
                Cfg.InSpace S' (qOut, regs') ∧ H.RunsTo x S' t (oRepStep, regs_cur) (qOut, regs') := by
            intro isU q₀ q₁ hg_c1
            have hc1_lt : c_cur.1 < P := (List.getElem?_eq_some_iff.mp hg_c1).1
            obtain ⟨tD, htD, rD, hoD, hspD, hsD⟩ := hDisp oRepStep 12 oRepTab (oAscend + 2) regs_cur
              hbRepCopy hbRepDisp hspC
            have hIf : (if regs_cur rPC < P then oRepTab + 12 * regs_cur rPC else oAscend + 2) =
                oRepTab + 12 * c_cur.1 := by
              have hc1' : c_cur.1 < M.prog.length := hc1_lt
              have : regs_cur rPC = c_cur.1 := by rw [hrPC, clampPC]; simp [hc1']
              simp [this, hc1_lt]
            change Cfg.InSpace S' (if regs_cur rPC < P then oRepTab + 12 * regs_cur rPC else oAscend + 2, rD) at hspD
            change H.RunsTo x S' tD (oRepStep, regs_cur)
              (if regs_cur rPC < P then oRepTab + 12 * regs_cur rPC else oAscend + 2, rD) at hsD
            rw [hIf] at hspD hsD
            have hbArm := buildDetArmTable_hasBlock (H := H)
              (dfsRepArm M R_H hR oAscend oRepStep oGoRight (oAscend + 2))
              (fun pc off => dfsRepArm_length M R_H hR oAscend oRepStep oGoRight (oAscend + 2) pc off)
              P 0 oRepTab c_cur.1 hc1_lt hbRepTab
            rw [Nat.zero_add] at hbArm
            have p0 : H.prog[oRepTab + 12 * c_cur.1 + 0]? =
                some (.branchZero rCnt (oRepTab + 12 * c_cur.1 + 1) (oRepTab + 12 * c_cur.1 + 3)) := by
              cases isU <;> exact det_get?_pad (by simpa [dfsRepArm, hg_c1] using hbArm) (i := 0) rfl
            have p1 : H.prog[oRepTab + 12 * c_cur.1 + 1]? =
                some (if isU then .branchZero rRes oAscend (oRepTab + 12 * c_cur.1 + 2)
                  else .branchZero rRes (oRepTab + 12 * c_cur.1 + 2) oAscend) := by
              cases isU <;> exact det_get?_pad (by simpa [dfsRepArm, hg_c1] using hbArm) (i := 1) rfl
            have p2 : H.prog[oRepTab + 12 * c_cur.1 + 2]? =
                some (.setConst rPC (clampPC M q₁) oGoRight) := by
              cases isU <;> exact det_get?_pad (by simpa [dfsRepArm, hg_c1] using hbArm) (i := 2) rfl
            have hcnt0 : rD rCnt = 0 := by
              rw [hoD rCnt (by simp [Fin.ext_iff, rCnt])]; exact hrCnt
            have hs_bz0 : H.step x (oRepTab + 12 * c_cur.1, rD) =
                .next (oRepTab + 12 * c_cur.1 + 1, rD) := by
              unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]; simp [hcnt0]
            have hresD : rD rRes = res.toNat := by
              rw [hoD rRes (by simp [Fin.ext_iff, rRes])]; exact hrR
            have hrP_D : rD rPath = encodePath ds₁.reverse := by
              rw [hoD rPath (by simp [Fin.ext_iff, rPath])]; exact hrP
            have hrL_D : rD rLen = ds₁.length := by
              rw [hoD rLen (by simp [Fin.ext_iff, rLen])]; exact hrL
            by_cases hDone : res != isU
            · have hs_bz1 : H.step x (oRepTab + 12 * c_cur.1 + 1, rD) = .next (oAscend, rD) := by
                unfold DetWordMachine.step; rw [p1]
                cases isU <;> cases res <;>
                  first | exact absurd hDone (by decide) | simp [hresD]
              refine ⟨tD + 2, by omega, oAscend, rD, ?_, inSpace_pc hspD,
                hsD.trans ((DetWordMachine.RunsTo.single hspD hs_bz0).trans
                  (DetWordMachine.RunsTo.single (inSpace_pc hspD) hs_bz1))⟩
              simp [hDone, hresD, hrP_D, hrL_D]
            · have hs_bz1 : H.step x (oRepTab + 12 * c_cur.1 + 1, rD) =
                  .next (oRepTab + 12 * c_cur.1 + 2, rD) := by
                unfold DetWordMachine.step; rw [p1]
                cases isU <;> cases res <;>
                  first | exact absurd (by decide) hDone | simp [hresD]
              let rS := updateReg rD rPC (clampPC M q₁)
              have hs_s2 : H.step x (oRepTab + 12 * c_cur.1 + 2, rD) = .next (oGoRight, rS) := by
                unfold DetWordMachine.step; rw [p2]
              have hspS : Cfg.InSpace S' (oGoRight, rS) := inSpace_update (inSpace_pc hspD) (hS'_clamp q₁)
              have g0 : H.prog[oGoRight + 0]? = some (.shlBit rPath true (oGoRight + 1)) :=
                  det_get? hbGoRight (i := 0) rfl
              have g1 : H.prog[oGoRight + 1]? = some (.inc rLen (oGoRight + 2)) := det_get? hbGoRight (i := 1) rfl
              have g2 : H.prog[oGoRight + 2]? = some (.goto oDesc) := det_get? hbGoRight (i := 2) rfl
              let rG1 := updateReg rS rPath (2 * rS rPath + 1)
              let rG2 := updateReg rG1 rLen (rG1 rLen + 1)
              have hrP_S : rS rPath = encodePath ds₁.reverse := by
                dsimp [rS]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPath, rPC])]; exact hrP_D
              have hrL_G1 : rG1 rLen = ds₁.length := by
                dsimp [rG1, rS]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPath]),
                  updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPC])]; exact hrL_D
              have hspG1 : Cfg.InSpace S' (oGoRight + 1, rG1) := by
                refine inSpace_update hspS ?_
                rw [hrP_S]
                have hlen1 : ds₁.length + 1 ≤ t₀ := by omega
                have henc : encodePath (ds₁ ++ [Dir.right]).reverse = 2 * encodePath ds₁.reverse + 1 := by
                  simp [List.reverse_append, encodePath]
                have hlt' : 2 * encodePath ds₁.reverse + 1 < 2 ^ (ds₁.length + 1) := by
                  simpa [← henc, List.length_reverse] using encodePath_lt_two_pow (ds₁ ++ [Dir.right]).reverse
                exact Nat.lt_of_lt_of_le hlt' (Nat.le_trans (Nat.pow_le_pow_right (by omega) hlen1) hS'_powT)
              have hspG2 : Cfg.InSpace S' (oDesc, rG2) := by
                refine inSpace_update hspG1 ?_; rw [hrL_G1]
                exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self
                  (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hS'_powT)
              have hg_step : H.RunsTo x S' 3 (oGoRight, rS) (oDesc, rG2) :=
                (DetWordMachine.RunsTo.single hspS
                    (by unfold DetWordMachine.step; rw [Nat.add_zero] at g0; rw [g0]; try rfl)).trans
                  ((DetWordMachine.RunsTo.single hspG1
                      (by unfold DetWordMachine.step; rw [g1]; try rfl)).trans
                    (DetWordMachine.RunsTo.single (inSpace_pc hspG2)
                      (by unfold DetWordMachine.step; rw [g2]; try rfl)))
              refine ⟨tD + 6, by omega, oDesc, rG2, ?_, hspG2,
                hsD.trans ((DetWordMachine.RunsTo.single hspD hs_bz0).trans
                  ((DetWordMachine.RunsTo.single (inSpace_pc hspD) hs_bz1).trans
                    ((DetWordMachine.RunsTo.single (inSpace_pc hspD) hs_s2).trans hg_step)))⟩
              simp only [hDone, Bool.false_eq_true, ↓reduceIte]
              refine ⟨trivial, ?_, ?_, ?_, ?_⟩
              · dsimp [rG2, rG1, rS]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPC, rLen]),
                  updateReg_ne _ (by simp [Fin.ext_iff, rPC, rPath]), updateReg_same]
              · dsimp [rG2, rG1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPath, rLen]),
                  updateReg_same, hrP_S]; simp [List.reverse_append, encodePath]
              · dsimp [rG2]; rw [updateReg_same, hrL_G1]
              · intro j; dsimp [rG2, rG1, rS]
                rw [updateReg_ne _ (hne rLen (by dsimp [rLen]; omega) j),
                    updateReg_ne _ (hne rPath (by dsimp [rPath]; omega) j),
                    updateReg_ne _ (hne rPC (by dsimp [rPC]; omega) j),
                    hoD (sim j.1) (hne rTmp1 (by dsimp [rTmp1]; omega) j), hsim j]
          rcases hbr with ⟨q₀, q₁, hs_c1 | hs_c1⟩
          · have hg_c1 : M.prog[c_cur.1]? = some (.branchExist q₀ q₁) := by
              unfold RuzzoATM.stepNext at hs_c1
              cases hg : M.prog[c_cur.1]? with
              | none => simp [hg] at hs_c1
              | some ins => cases ins <;> simp [hg] at hs_c1; rcases hs_c1 with ⟨rfl, rfl⟩; rfl
            obtain ⟨t, ht, qOut, regs', hres, hspO, hRun⟩ := hZeroArm false q₀ q₁ hg_c1
            refine ⟨t, by simpa using ht, qOut, regs', ?_, hspO, hRun⟩
            rw [hs_c1]; cases res <;> simpa using hres
          · have hg_c1 : M.prog[c_cur.1]? = some (.branchUniv q₀ q₁) := by
              unfold RuzzoATM.stepNext at hs_c1
              cases hg : M.prog[c_cur.1]? with
              | none => simp [hg] at hs_c1
              | some ins => cases ins <;> simp [hg] at hs_c1; rcases hs_c1 with ⟨rfl, rfl⟩; rfl
            obtain ⟨t, ht, qOut, regs', hres, hspO, hRun⟩ := hZeroArm true q₀ q₁ hg_c1
            refine ⟨t, by simpa using ht, qOut, regs', ?_, hspO, hRun⟩
            rw [hs_c1]; cases res <;> simpa using hres
      | succ k₂ ih =>
        intro k_done ds_pre ds_rem c_cur regs_cur hk hkds hr1 hr2 hrPC hrCnt hrPlay hrP hrL hrR hsim hspC
        have hcur_lt : c_cur.1 < P := by
          unfold dfsReachCfg at hr2
          cases hg : M.prog[c_cur.1]? with
          | none => simp [RuzzoATM.stepNext, hg] at hr2
          | some ins => exact (List.getElem?_eq_some_iff.mp hg).1
        obtain ⟨ins, hg_cur⟩ : ∃ ins, M.prog[c_cur.1]? = some ins :=
          ⟨_, List.getElem?_eq_getElem hcur_lt⟩
        obtain ⟨tD, htD, rD, hoD, hspD, hsD⟩ := hDisp oRepStep 12 oRepTab (oAscend + 2) regs_cur
          hbRepCopy hbRepDisp hspC
        have hIf : (if regs_cur rPC < P then oRepTab + 12 * regs_cur rPC else oAscend + 2) =
            oRepTab + 12 * c_cur.1 := by
          have hc1' : c_cur.1 < M.prog.length := hcur_lt
          have : regs_cur rPC = c_cur.1 := by rw [hrPC, clampPC]; simp [hc1']
          simp [this, hcur_lt]
        change Cfg.InSpace S' (if regs_cur rPC < P then oRepTab + 12 * regs_cur rPC else oAscend + 2, rD) at hspD
        change H.RunsTo x S' tD (oRepStep, regs_cur)
          (if regs_cur rPC < P then oRepTab + 12 * regs_cur rPC else oAscend + 2, rD) at hsD
        rw [hIf] at hspD hsD
        have hbArm := buildDetArmTable_hasBlock (H := H)
          (dfsRepArm M R_H hR oAscend oRepStep oGoRight (oAscend + 2))
          (fun pc off => dfsRepArm_length M R_H hR oAscend oRepStep oGoRight (oAscend + 2) pc off)
          P 0 oRepTab c_cur.1 hcur_lt hbRepTab
        rw [Nat.zero_add] at hbArm
        have hsp_rem : M.SpaceBoundedRun x S₀ (t₀ - k_done) c_cur :=
          dfsReachCfg_space M x S₀ k_done (t₀ - k_done) (initWordCfg R) ds_pre c_cur
            (by rwa [show k_done + (t₀ - k_done) = t₀ by omega]) hr1
        unfold dfsReachCfg at hr2
        have hSuccBranch : ∀ (isU : Bool) (q₀ q₁ : Nat) (d : Dir) (rest : ConnPath),
            M.prog[c_cur.1]? = some (if isU then .branchUniv q₀ q₁ else .branchExist q₀ q₁) →
            (if isU then M.stepNext x.length c_cur = .univ (q₀, c_cur.2) (q₁, c_cur.2)
             else M.stepNext x.length c_cur = .exist (q₀, c_cur.2) (q₁, c_cur.2)) →
            ds_rem = d :: rest →
            dfsReachCfg M x.length k₂ (match d with | .left => q₀ | .right => q₁, c_cur.2) rest c₁ →
            ∃ t ≤ (k₂ + 1 + 1) * (2 * P + 7) + 4, ∃ qOut regs',
              (match M.stepNext x.length c₁ with
              | .exist (q₀, _) (q₁, _) =>
                if res then qOut = oAscend ∧ regs' rRes = 1 ∧ regs' rPath = encodePath ds₁.reverse ∧
                  regs' rLen = ds₁.length
                else qOut = oDesc ∧ regs' rPC = clampPC M q₁ ∧
                  regs' rPath = encodePath (ds₁ ++ [Dir.right]).reverse ∧ regs' rLen = ds₁.length + 1 ∧
                  (∀ j : Fin R, regs' (sim j.1) = c₁.2 j)
              | .univ (q₀, _) (q₁, _) =>
                if res then qOut = oDesc ∧ regs' rPC = clampPC M q₁ ∧
                  regs' rPath = encodePath (ds₁ ++ [Dir.right]).reverse ∧ regs' rLen = ds₁.length + 1 ∧
                  (∀ j : Fin R, regs' (sim j.1) = c₁.2 j)
                else qOut = oAscend ∧ regs' rRes = 0 ∧ regs' rPath = encodePath ds₁.reverse ∧
                  regs' rLen = ds₁.length
              | _ => False) ∧
              Cfg.InSpace S' (qOut, regs') ∧
              H.RunsTo x S' t (oRepStep, regs_cur) (qOut, regs') := by
          intro isU q₀ q₁ d rest hg_b hst_b hd_eq hr2_next
          subst hd_eq
          have p0 : H.prog[oRepTab + 12 * c_cur.1 + 0]? =
              some (.branchZero rCnt (oRepTab + 12 * c_cur.1 + 1) (oRepTab + 12 * c_cur.1 + 3)) := by
            cases isU <;> exact det_get?_pad (by simpa [dfsRepArm, hg_b] using hbArm) (i := 0) rfl
          have p3 : H.prog[oRepTab + 12 * c_cur.1 + 3]? =
              some (.dec rCnt (oRepTab + 12 * c_cur.1 + 4)) := by
            cases isU <;> exact det_get?_pad (by simpa [dfsRepArm, hg_b] using hbArm) (i := 3) rfl
          have p4 : H.prog[oRepTab + 12 * c_cur.1 + 4]? =
              some (.branchOdd rPlay (oRepTab + 12 * c_cur.1 + 5) (oRepTab + 12 * c_cur.1 + 7)) := by
            cases isU <;> exact det_get?_pad (by simpa [dfsRepArm, hg_b] using hbArm) (i := 4) rfl
          have p5 : H.prog[oRepTab + 12 * c_cur.1 + 5]? =
              some (.shr rPlay (oRepTab + 12 * c_cur.1 + 6)) := by
            cases isU <;> exact det_get?_pad (by simpa [dfsRepArm, hg_b] using hbArm) (i := 5) rfl
          have p6 : H.prog[oRepTab + 12 * c_cur.1 + 6]? =
              some (.setConst rPC (clampPC M q₀) oRepStep) := by
            cases isU <;> exact det_get?_pad (by simpa [dfsRepArm, hg_b] using hbArm) (i := 6) rfl
          have p7 : H.prog[oRepTab + 12 * c_cur.1 + 7]? =
              some (.shr rPlay (oRepTab + 12 * c_cur.1 + 8)) := by
            cases isU <;> exact det_get?_pad (by simpa [dfsRepArm, hg_b] using hbArm) (i := 7) rfl
          have p8 : H.prog[oRepTab + 12 * c_cur.1 + 8]? =
              some (.setConst rPC (clampPC M q₁) oRepStep) := by
            cases isU <;> exact det_get?_pad (by simpa [dfsRepArm, hg_b] using hbArm) (i := 8) rfl
          have hcnt_nz : rD rCnt = rest.length + 1 := by
            rw [hoD rCnt (by simp [Fin.ext_iff, rCnt]), hrCnt, List.length_cons]
          have hplay_eq : rD rPlay = encodePath (d :: rest) := by
            rw [hoD rPlay (by simp [Fin.ext_iff, rPlay]), hrPlay]
          have hs0 : H.step x (oRepTab + 12 * c_cur.1, rD) =
              .next (oRepTab + 12 * c_cur.1 + 3, rD) := by
            unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]; simp [hcnt_nz]
          let rD1 := updateReg rD rCnt rest.length
          have hspD1 : Cfg.InSpace S' (oRepTab + 12 * c_cur.1 + 4, rD1) :=
            inSpace_update (inSpace_pc hspD) (by have hlt := hspD rCnt; dsimp only at hlt; rw [hcnt_nz] at hlt; omega)
          have hs1 : H.step x (oRepTab + 12 * c_cur.1 + 3, rD) =
              .next (oRepTab + 12 * c_cur.1 + 4, rD1) := by
            unfold DetWordMachine.step; rw [p3]; simp [hcnt_nz, rD1]
          let rD2 := updateReg rD1 rPlay (encodePath rest)
          have hr1' : dfsReachCfg M x.length (k_done + 1) (initWordCfg R) (ds_pre ++ [d])
              (match d with | .left => q₀ | .right => q₁, c_cur.2) :=
            dfsReachCfg_append M x.length k_done (initWordCfg R) ds_pre c_cur d
              (match d with | .left => q₀ | .right => q₁, c_cur.2) hr1
              ⟨q₀, q₁, by cases isU <;> [exact Or.inl hst_b; exact Or.inr hst_b], by cases d <;> rfl⟩
          have hds_app : (ds_pre ++ [d]) ++ rest = ds₁ := by
            rw [List.append_assoc, List.singleton_append]; exact hkds
          have hStepD : ∀ (qTarget : Nat) (oShr oPc : Nat),
              H.step x (oRepTab + 12 * c_cur.1 + 4, rD1) = .next (oShr, rD1) →
              H.prog[oShr]? = some (.shr rPlay oPc) →
              H.prog[oPc]? = some (.setConst rPC (clampPC M qTarget) oRepStep) →
              rD1 rPlay / 2 = encodePath rest →
              let rD3 := updateReg rD2 rPC (clampPC M qTarget)
              Cfg.InSpace S' (oRepStep, rD3) ∧
              H.RunsTo x S' 3 (oRepTab + 12 * c_cur.1 + 4, rD1) (oRepStep, rD3) := by
            intro qTarget oShr oPc hs2 pShr pPc hdiv rD3
            have hspD2 : Cfg.InSpace S' (oPc, rD2) :=
              inSpace_update hspD1 (hdiv ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hspD1 rPlay))
            have hs3 : H.step x (oShr, rD1) = .next (oPc, rD2) := by
              unfold DetWordMachine.step; rw [pShr]; simp [hdiv, rD2]
            have hspD3 : Cfg.InSpace S' (oRepStep, rD3) := inSpace_update hspD2 (hS'_clamp qTarget)
            have hs4 : H.step x (oPc, rD2) = .next (oRepStep, rD3) := by
              unfold DetWordMachine.step; rw [pPc]
            exact ⟨hspD3, (DetWordMachine.RunsTo.single hspD1 hs2).trans
              ((DetWordMachine.RunsTo.single (inSpace_pc hspD1) hs3).trans
                (DetWordMachine.RunsTo.single hspD2 hs4))⟩
          have hrD1_play : rD1 rPlay = encodePath (d :: rest) := by
            dsimp [rD1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPlay, rCnt]), hplay_eq]
          cases d with
          | left =>
            have hmod0 : rD1 rPlay % 2 = 0 := by rw [hrD1_play, encodePath]; omega
            have hdiv0 : rD1 rPlay / 2 = encodePath rest := by rw [hrD1_play, encodePath]; omega
            let rD3 := updateReg rD2 rPC (clampPC M q₀)
            obtain ⟨hspD3, hs34⟩ := hStepD q₀ (oRepTab + 12 * c_cur.1 + 5) (oRepTab + 12 * c_cur.1 + 6)
              (by unfold DetWordMachine.step; rw [p4]; simp [hmod0]) p5 p6 hdiv0
            obtain ⟨tRec, htRec, qOut, regs', hresRec, hspRec, hsRec⟩ :=
              ih (k_done + 1) (ds_pre ++ [Dir.left]) rest (q₀, c_cur.2) rD3 (by omega) hds_app hr1' hr2_next
                (updateReg_same _ _ _)
                (by dsimp [rD3, rD2, rD1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rCnt, rPC]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rCnt, rPlay]), updateReg_same])
                (by dsimp [rD3, rD2]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPlay, rPC]), updateReg_same])
                (by dsimp [rD3, rD2, rD1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPath, rPC]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rPath, rPlay]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rPath, rCnt]),
                    hoD rPath (by simp [Fin.ext_iff, rPath]), hrP])
                (by dsimp [rD3, rD2, rD1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPC]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPlay]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rLen, rCnt]),
                    hoD rLen (by simp [Fin.ext_iff, rLen]), hrL])
                (by dsimp [rD3, rD2, rD1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rRes, rPC]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rRes, rPlay]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rRes, rCnt]),
                    hoD rRes (by simp [Fin.ext_iff, rRes]), hrR])
                (fun j => by
                  dsimp [rD3, rD2, rD1]
                  rw [updateReg_ne _ (hne rPC (by dsimp [rPC]; omega) j),
                      updateReg_ne _ (hne rPlay (by dsimp [rPlay]; omega) j),
                      updateReg_ne _ (hne rCnt (by dsimp [rCnt]; omega) j),
                      hoD (sim j.1) (hne rTmp1 (by dsimp [rTmp1]; omega) j), hsim j])
                hspD3
            have hmul : (k₂ + 1 + 1) * (2 * P + 7) = (k₂ + 1) * (2 * P + 7) + (2 * P + 7) := by ring
            exact ⟨tD + 5 + tRec, by omega, qOut, regs', hresRec, hspRec,
              by rw [show tD + 5 + tRec = tD + (1 + (1 + (3 + tRec))) by omega]
                 exact hsD.trans ((DetWordMachine.RunsTo.single hspD hs0).trans
                   ((DetWordMachine.RunsTo.single (inSpace_pc hspD) hs1).trans (hs34.trans hsRec)))⟩
          | right =>
            have hmod1 : rD1 rPlay % 2 = 1 := by rw [hrD1_play, encodePath]; omega
            have hdiv1 : rD1 rPlay / 2 = encodePath rest := by rw [hrD1_play, encodePath]; omega
            let rD3 := updateReg rD2 rPC (clampPC M q₁)
            obtain ⟨hspD3, hs34⟩ := hStepD q₁ (oRepTab + 12 * c_cur.1 + 7) (oRepTab + 12 * c_cur.1 + 8)
              (by unfold DetWordMachine.step; rw [p4]; simp [hmod1]) p7 p8 hdiv1
            obtain ⟨tRec, htRec, qOut, regs', hresRec, hspRec, hsRec⟩ :=
              ih (k_done + 1) (ds_pre ++ [Dir.right]) rest (q₁, c_cur.2) rD3 (by omega) hds_app hr1' hr2_next
                (updateReg_same _ _ _)
                (by dsimp [rD3, rD2, rD1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rCnt, rPC]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rCnt, rPlay]), updateReg_same])
                (by dsimp [rD3, rD2]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPlay, rPC]), updateReg_same])
                (by dsimp [rD3, rD2, rD1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPath, rPC]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rPath, rPlay]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rPath, rCnt]),
                    hoD rPath (by simp [Fin.ext_iff, rPath]), hrP])
                (by dsimp [rD3, rD2, rD1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPC]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPlay]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rLen, rCnt]),
                    hoD rLen (by simp [Fin.ext_iff, rLen]), hrL])
                (by dsimp [rD3, rD2, rD1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rRes, rPC]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rRes, rPlay]),
                    updateReg_ne _ (by simp [Fin.ext_iff, rRes, rCnt]),
                    hoD rRes (by simp [Fin.ext_iff, rRes]), hrR])
                (fun j => by
                  dsimp [rD3, rD2, rD1]
                  rw [updateReg_ne _ (hne rPC (by dsimp [rPC]; omega) j),
                      updateReg_ne _ (hne rPlay (by dsimp [rPlay]; omega) j),
                      updateReg_ne _ (hne rCnt (by dsimp [rCnt]; omega) j),
                      hoD (sim j.1) (hne rTmp1 (by dsimp [rTmp1]; omega) j), hsim j])
                hspD3
            have hmul : (k₂ + 1 + 1) * (2 * P + 7) = (k₂ + 1) * (2 * P + 7) + (2 * P + 7) := by ring
            exact ⟨tD + 5 + tRec, by omega, qOut, regs', hresRec, hspRec,
              by rw [show tD + 5 + tRec = tD + (1 + (1 + (3 + tRec))) by omega]
                 exact hsD.trans ((DetWordMachine.RunsTo.single hspD hs0).trans
                   ((DetWordMachine.RunsTo.single (inSpace_pc hspD) hs1).trans (hs34.trans hsRec)))⟩
        cases hst : M.stepNext x.length c_cur with
        | acc | rej | readBit _ _ _ => rw [hst] at hr2; exact False.elim hr2
        | det c' =>
          rw [hst] at hr2
          have hsb_next : M.SpaceBoundedRun x S₀ (t₀ - (k_done + 1)) c' := by
            have htmp := hsp_rem
            rw [show t₀ - k_done = (t₀ - (k_done + 1)) + 1 by omega] at htmp
            unfold RuzzoATM.SpaceBoundedRun at htmp; rw [hst] at htmp; exact htmp.2
          have hbStep : HasDetBlock H (oRepTab + 12 * c_cur.1)
              (dfsDetStepArm M R_H hR rPC oRepStep ins (oRepTab + 12 * c_cur.1)) := by
            have h1 := hbArm; unfold dfsRepArm at h1; rw [hg_cur] at h1
            unfold RuzzoATM.stepNext at hst; rw [hg_cur] at hst
            cases ins <;> simp at hst
            all_goals exact (hasDetBlock_at h1 rfl).append_left
          have hMstep' : M.stepNext x.length (c_cur.1, fun j => rD (sim j.1)) = .det c' := by
            have heq : (fun j : Fin R => rD (sim j.1)) = c_cur.2 := funext fun j => by
              rw [hoD (sim j.1) (hne rTmp1 (by dsimp [rTmp1]; omega) j), hsim j]
            have hceq : (c_cur.1, fun j : Fin R => rD (sim j.1)) = c_cur := Prod.ext rfl heq
            rw [hceq]; exact hst
          obtain ⟨tS, htS, rS, hrS_pc, hrS_sim, hrS_other, hspS, hsS⟩ :=
            hDetStep oRepStep c_cur.1 (oRepTab + 12 * c_cur.1) ins rD c' hg_cur hbStep hMstep'
              (spaceBoundedRun_inSpace hsb_next) hspD
          have hr1' : dfsReachCfg M x.length (k_done + 1) (initWordCfg R) ds_pre c' := by
            suffices hgen : ∀ (k : Nat) (c0 : Cfg R) (ds_p : ConnPath),
                dfsReachCfg M x.length k c0 ds_p c_cur →
                dfsReachCfg M x.length (k + 1) c0 ds_p c' from
              hgen k_done (initWordCfg R) ds_pre hr1
            intro k
            induction k with
            | zero =>
              intro c0 ds_p h
              cases ds_p with
              | cons _ _ => exact False.elim h
              | nil => subst h; simp [dfsReachCfg, hst]
            | succ m ihm =>
              intro c0 ds_p h
              unfold dfsReachCfg at h ⊢
              cases hm : M.stepNext x.length c0 with
              | acc | rej | readBit _ _ _ => rw [hm] at h; exact False.elim h
              | det c'' => rw [hm] at h; exact ihm c'' ds_p h
              | exist _ _ | univ _ _ =>
                rw [hm] at h
                cases ds_p with
                | nil => exact False.elim h
                | cons d_p rest_p => cases d_p <;> exact ihm _ rest_p h
          obtain ⟨tRec, htRec, qOut, regs', hresRec, hspRec, hsRec⟩ :=
            ih (k_done + 1) ds_pre ds_rem c' rS (by omega) hkds hr1' hr2 hrS_pc
              (by rw [hrS_other rCnt (by simp [Fin.ext_iff, rCnt])
                        (fun j => (hne rCnt (by dsimp [rCnt]; omega) j).symm),
                      hoD rCnt (by simp [Fin.ext_iff, rCnt]), hrCnt])
              (by rw [hrS_other rPlay (by simp [Fin.ext_iff, rPlay])
                        (fun j => (hne rPlay (by dsimp [rPlay]; omega) j).symm),
                      hoD rPlay (by simp [Fin.ext_iff, rPlay]), hrPlay])
              (by rw [hrS_other rPath (by simp [Fin.ext_iff, rPath])
                        (fun j => (hne rPath (by dsimp [rPath]; omega) j).symm),
                      hoD rPath (by simp [Fin.ext_iff, rPath]), hrP])
              (by rw [hrS_other rLen (by simp [Fin.ext_iff, rLen])
                        (fun j => (hne rLen (by dsimp [rLen]; omega) j).symm),
                      hoD rLen (by simp [Fin.ext_iff, rLen]), hrL])
              (by rw [hrS_other rRes (by simp [Fin.ext_iff, rRes])
                        (fun j => (hne rRes (by dsimp [rRes]; omega) j).symm),
                      hoD rRes (by simp [Fin.ext_iff, rRes]), hrR])
              hrS_sim hspS
          have hmul : (k₂ + 1 + 1) * (2 * P + 7) = (k₂ + 1) * (2 * P + 7) + (2 * P + 7) := by ring
          exact ⟨tD + tS + tRec, by omega, qOut, regs', hresRec, hspRec,
            (hsD.trans hsS).trans hsRec⟩
        | exist cL cR =>
          rw [hst] at hr2
          cases ds_rem with
          | nil => exact False.elim hr2
          | cons d rest =>
            have hg_ex : ∃ q₀ q₁, M.prog[c_cur.1]? = some (.branchExist q₀ q₁) ∧
                cL = (q₀, c_cur.2) ∧ cR = (q₁, c_cur.2) := by
              unfold RuzzoATM.stepNext at hst
              cases hg : M.prog[c_cur.1]? with
              | none => simp [hg] at hst
              | some ins0 => cases ins0 <;> simp [hg] at hst; exact ⟨_, _, rfl, hst.1.symm, hst.2.symm⟩
            rcases hg_ex with ⟨q₀, q₁, hg_b, rfl, rfl⟩
            exact hSuccBranch false q₀ q₁ d rest hg_b hst rfl (by cases d <;> exact hr2)
        | univ cL cR =>
          rw [hst] at hr2
          cases ds_rem with
          | nil => exact False.elim hr2
          | cons d rest =>
            have hg_un : ∃ q₀ q₁, M.prog[c_cur.1]? = some (.branchUniv q₀ q₁) ∧
                cL = (q₀, c_cur.2) ∧ cR = (q₁, c_cur.2) := by
              unfold RuzzoATM.stepNext at hst
              cases hg : M.prog[c_cur.1]? with
              | none => simp [hg] at hst
              | some ins0 => cases ins0 <;> simp [hg] at hst; exact ⟨_, _, rfl, hst.1.symm, hst.2.symm⟩
            rcases hg_un with ⟨q₀, q₁, hg_b, rfl, rfl⟩
            exact hSuccBranch true q₀ q₁ d rest hg_b hst rfl (by cases d <;> exact hr2)
    have hrZ_pc : rZ rPC = 0 := by
      rw [hoZ rPC (fun j hj => by rw [Nat.zero_add]; exact (hne rPC (by dsimp [rPC]; omega) ⟨j, hj⟩).symm)]
      exact updateReg_same _ _ _
    have hrZ_pc' : rZ rPC = clampPC M (initWordCfg R).1 := by
      rw [hrZ_pc]; dsimp [initWordCfg, clampPC]; by_cases h0 : 0 < M.prog.length <;> (simp [h0]; try omega)
    have hrZ_cnt : rZ rCnt = ds₁.length := by
      rw [hoZ rCnt (fun j hj => by rw [Nat.zero_add]; exact (hne rCnt (by dsimp [rCnt]; omega) ⟨j, hj⟩).symm)]
      dsimp [rM2, rM1, rP4]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rCnt, rPC]), updateReg_same]
      rw [updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPlay]),
          updateReg_ne _ (by simp [Fin.ext_iff, rLen, rTmp1]),
          updateReg_ne _ (by simp [Fin.ext_iff, rLen, rTmp2])]
      dsimp [rI3, rI2, rI1]
      rw [updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPlay]),
          updateReg_ne _ (by simp [Fin.ext_iff, rLen, rCnt]),
          updateReg_ne _ (by simp [Fin.ext_iff, rLen, rTmp1])]
      exact hrLen
    have hrZ_play : rZ rPlay = encodePath ds₁ := by
      rw [hoZ rPlay (fun j hj => by rw [Nat.zero_add]; exact (hne rPlay (by dsimp [rPlay]; omega) ⟨j, hj⟩).symm)]
      dsimp [rM2, rM1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPlay, rPC]),
        updateReg_ne _ (by simp [Fin.ext_iff, rPlay, rCnt])]; exact hrP4_play
    have hrZ_path : rZ rPath = encodePath ds₁.reverse := by
      rw [hoZ rPath (fun j hj => by rw [Nat.zero_add]; exact (hne rPath (by dsimp [rPath]; omega) ⟨j, hj⟩).symm)]
      dsimp [rM2, rM1, rP4, rI3, rI2, rI1]
      rw [updateReg_ne _ (by simp [Fin.ext_iff, rPath, rPC]),
          updateReg_ne _ (by simp [Fin.ext_iff, rPath, rCnt]),
          updateReg_ne _ (by simp [Fin.ext_iff, rPath, rPlay]),
          updateReg_ne _ (by simp [Fin.ext_iff, rPath, rTmp1]),
          updateReg_ne _ (by simp [Fin.ext_iff, rPath, rTmp2]),
          updateReg_ne _ (by simp [Fin.ext_iff, rPath, rPlay]),
          updateReg_ne _ (by simp [Fin.ext_iff, rPath, rCnt]),
          updateReg_ne _ (by simp [Fin.ext_iff, rPath, rTmp1])]; exact hrPath
    have hrZ_len : rZ rLen = ds₁.length := by
      rw [hoZ rLen (fun j hj => by rw [Nat.zero_add]; exact (hne rLen (by dsimp [rLen]; omega) ⟨j, hj⟩).symm)]
      dsimp [rM2, rM1, rP4, rI3, rI2, rI1]
      rw [updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPC]),
          updateReg_ne _ (by simp [Fin.ext_iff, rLen, rCnt]),
          updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPlay]),
          updateReg_ne _ (by simp [Fin.ext_iff, rLen, rTmp1]),
          updateReg_ne _ (by simp [Fin.ext_iff, rLen, rTmp2]),
          updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPlay]),
          updateReg_ne _ (by simp [Fin.ext_iff, rLen, rCnt]),
          updateReg_ne _ (by simp [Fin.ext_iff, rLen, rTmp1])]; exact hrLen
    have hrZ_res : rZ rRes = res.toNat := by
      rw [hoZ rRes (fun j hj => by rw [Nat.zero_add]; exact (hne rRes (by dsimp [rRes]; omega) ⟨j, hj⟩).symm)]
      dsimp [rM2, rM1, rP4, rI3, rI2, rI1]
      rw [updateReg_ne _ (by simp [Fin.ext_iff, rRes, rPC]),
          updateReg_ne _ (by simp [Fin.ext_iff, rRes, rCnt]),
          updateReg_ne _ (by simp [Fin.ext_iff, rRes, rPlay]),
          updateReg_ne _ (by simp [Fin.ext_iff, rRes, rTmp1]),
          updateReg_ne _ (by simp [Fin.ext_iff, rRes, rTmp2]),
          updateReg_ne _ (by simp [Fin.ext_iff, rRes, rPlay]),
          updateReg_ne _ (by simp [Fin.ext_iff, rRes, rCnt]),
          updateReg_ne _ (by simp [Fin.ext_iff, rRes, rTmp1])]; exact hrRes
    have hrZ_sim : ∀ j : Fin R, rZ (sim j.1) = (initWordCfg R).2 j := fun j => by
      have := hzZ j.1 j.2
      simp only [Nat.zero_add] at this; rw [this]; rfl
    obtain ⟨tL, htL, qOut, regs', hresL, hspL, hsL⟩ :=
      hRepLoop k₁ 0 [] ds₁ (initWordCfg R) rZ (Nat.zero_add _) rfl rfl hreach
        hrZ_pc' hrZ_cnt hrZ_play hrZ_path hrZ_len hrZ_res hrZ_sim hspZ'
    have hT_le : 3 + (5 * rI3 rCnt + 2) + 2 + R + tL ≤ W := by
      have h1 : 5 * rI3 rCnt ≤ (t₀ + 1) * 5 := by rw [hrCnt_eq]; omega
      have h2 : (k₁ + 1) * (2 * P + 7) ≤ (t₀ + 1) * (2 * P + 7) := Nat.mul_le_mul_right _ (by omega)
      have h3 : (t₀ + 1) * (2 * P + 7) + (t₀ + 1) * 5 = (t₀ + 1) * (2 * P + 12) := by ring
      have htL' : tL ≤ (k₁ + 1) * (2 * P + 7) + 4 := htL
      dsimp [W, P, R] at *; omega
    exact ⟨3 + (5 * rI3 rCnt + 2) + 2 + R + tL, hT_le, qOut, regs', hresL, hspL,
      by simpa [Nat.add_assoc] using ((hsInit.trans hPeel).trans hsMid).trans (hsZero.trans hsL)⟩
  have hDescend_ind : ∀ (fuel k₁ : Nat) (ds : ConnPath) (c : Cfg R) (regs : Fin R_H → Nat),
      k₁ + fuel ≤ t₀ →
      dfsReachCfg M x.length k₁ (initWordCfg R) ds c →
      M.HaltsIn x fuel c →
      M.SpaceBoundedRun x S₀ fuel c →
      regs rPC = clampPC M c.1 →
      regs rPath = encodePath ds.reverse →
      regs rLen = ds.length →
      (∀ j : Fin R, regs (sim j.1) = c.2 j) →
      Cfg.InSpace S' (oDesc, regs) →
      ∃ t ≤ (2 ^ fuel - 1) * (2 * W), ∃ regs' : Fin R_H → Nat,
        regs' rPath = encodePath ds.reverse ∧
        regs' rLen = ds.length ∧
        regs' rRes = (M.eval x fuel c).toNat ∧
        Cfg.InSpace S' (oAscend, regs') ∧
        H.RunsTo x S' t (oDesc, regs) (oAscend, regs') := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ hh; exact False.elim hh
    | succ fuel ih =>
      intro k₁ ds c regs hkfuel hreach hh hsb hrPC hrP hrL hsim hsp
      have hpow_ge : 1 ≤ 2 ^ fuel := Nat.one_le_two_pow
      have hW_ge : 2 * P + 37 ≤ W := by
        have h1 : 1 * (2 * M.prog.length + 12) ≤ (t₀ + 1) * (2 * M.prog.length + 12) :=
          Nat.mul_le_mul_right _ (Nat.succ_pos t₀)
        rw [Nat.one_mul] at h1
        dsimp [W, P]; omega
      have hW_arith : ∀ a, a ≤ 2 * ((2 ^ fuel - 1) * (2 * W)) + 2 * W →
          a ≤ (2 ^ (fuel + 1) - 1) * (2 * W) := by
        intro a ha
        have h2 : 2 * ((2 ^ fuel - 1) * (2 * W)) + 2 * W = (2 * (2 ^ fuel - 1) + 1) * (2 * W) := by ring
        have h3 : 2 * (2 ^ fuel - 1) + 1 = 2 ^ (fuel + 1) - 1 := by rw [Nat.pow_succ]; omega
        rw [h3] at h2; omega
      obtain ⟨tD, htD, rD, hoD, hspD, hsD⟩ := hDisp oDesc 8 oDescTab oRejRes regs
        hbDescCopy hbDescDisp hsp
      have hrD_pc : rD rPC = clampPC M c.1 := by
        rw [hoD rPC (by simp [Fin.ext_iff, rPC])]; exact hrPC
      have hrD_P : rD rPath = encodePath ds.reverse := by
        rw [hoD rPath (by simp [Fin.ext_iff, rPath])]; exact hrP
      have hrD_L : rD rLen = ds.length := by
        rw [hoD rLen (by simp [Fin.ext_iff, rLen])]; exact hrL
      have hrD_sim : ∀ j : Fin R, rD (sim j.1) = c.2 j := fun j => by
        rw [hoD (sim j.1) (hne rTmp1 (by dsimp [rTmp1]; omega) j), hsim j]
      have hfinish_res : ∀ (b : Bool) (qRes : Nat) (tPre : Nat) (rPre : Fin R_H → Nat),
          qRes = (if b then oAccRes else oRejRes) →
          tPre ≤ 2 * P + 3 →
          rPre rPath = encodePath ds.reverse → rPre rLen = ds.length →
          Cfg.InSpace S' (qRes, rPre) → H.RunsTo x S' tPre (oDesc, regs) (qRes, rPre) →
          ∃ t ≤ (2 ^ (fuel + 1) - 1) * (2 * W), ∃ regs' : Fin R_H → Nat,
            regs' rPath = encodePath ds.reverse ∧ regs' rLen = ds.length ∧
            regs' rRes = b.toNat ∧ Cfg.InSpace S' (oAscend, regs') ∧
            H.RunsTo x S' t (oDesc, regs) (oAscend, regs') := by
        intro b qRes tPre rPre hq htPre hrPP hrLP hspPre hsPre
        let rFin := updateReg rPre rRes b.toNat
        have hspFin : Cfg.InSpace S' (oAscend, rFin) :=
          inSpace_update hspPre
            (Nat.lt_of_lt_of_le (by cases b <;> decide : b.toNat < 2) hS'_gt1)
        have pRes : H.prog[qRes]? = some (.setConst rRes b.toNat oAscend) := by
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.toNat_true, Bool.toNat_false] at hq ⊢ <;>
            subst hq
          · exact det_get? hbRejRes (i := 0) rfl
          · exact det_get? hbRejRes (i := 1) rfl
        have hsRes : H.step x (qRes, rPre) = .next (oAscend, rFin) := by
          unfold DetWordMachine.step; rw [pRes]; try rfl
        have hle : tPre + 1 ≤ (2 ^ (fuel + 1) - 1) * (2 * W) := by
          apply hW_arith; omega
        refine ⟨tPre + 1, hle, rFin,
          by dsimp [rFin]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPath, rRes])]; exact hrPP,
          by dsimp [rFin]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rLen, rRes])]; exact hrLP,
          updateReg_same _ _ _, hspFin, hsPre.trans (DetWordMachine.RunsTo.single hspPre hsRes)⟩
      unfold RuzzoATM.HaltsIn at hh
      unfold RuzzoATM.SpaceBoundedRun at hsb
      unfold RuzzoATM.eval
      unfold RuzzoATM.stepNext at hh hsb ⊢
      cases hg : M.prog[c.1]? with
      | none =>
        have hc_ge : P ≤ c.1 := List.getElem?_eq_none_iff.mp hg
        have hc_ge' : M.prog.length ≤ c.1 := hc_ge
        have hnot : ¬ regs rPC < P := by dsimp only [P]; rw [hrPC, clampPC]; simp [Nat.not_lt_of_le hc_ge']
        change Cfg.InSpace S' (if regs rPC < P then oDescTab + 8 * regs rPC else oRejRes, rD) at hspD
        change H.RunsTo x S' tD (oDesc, regs)
          (if regs rPC < P then oDescTab + 8 * regs rPC else oRejRes, rD) at hsD
        simp only [hnot, ↓reduceIte] at hspD hsD
        simpa [RuzzoATM.stepNext, hg] using
          hfinish_res false oRejRes tD rD rfl (by omega) hrD_P hrD_L hspD hsD
      | some ins =>
        have hc_lt : c.1 < P := (List.getElem?_eq_some_iff.mp hg).1
        have hIf : (if regs rPC < P then oDescTab + 8 * regs rPC else oRejRes) =
            oDescTab + 8 * c.1 := by
          have hc_lt' : c.1 < M.prog.length := hc_lt
          have : regs rPC = c.1 := by rw [hrPC, clampPC]; simp [hc_lt']
          simp [this, hc_lt]
        change Cfg.InSpace S' (if regs rPC < P then oDescTab + 8 * regs rPC else oRejRes, rD) at hspD
        change H.RunsTo x S' tD (oDesc, regs)
          (if regs rPC < P then oDescTab + 8 * regs rPC else oRejRes, rD) at hsD
        rw [hIf] at hspD hsD
        have hbArm := buildDetArmTable_hasBlock (H := H)
          (dfsDescArm M R_H hR oDesc oRejRes oAccRes)
          (fun pc off => dfsDescArm_length M R_H hR oDesc oRejRes oAccRes pc off)
          P 0 oDescTab c.1 hc_lt hbDescTab
        rw [Nat.zero_add] at hbArm
        have hDescBranch : ∀ (isU : Bool) (q₀ q₁ : Nat),
            ins = (if isU then .branchUniv q₀ q₁ else .branchExist q₀ q₁) →
            M.HaltsIn x fuel (q₀, c.2) ∧ M.HaltsIn x fuel (q₁, c.2) →
            M.SpaceBoundedRun x S₀ fuel (q₀, c.2) ∧ M.SpaceBoundedRun x S₀ fuel (q₁, c.2) →
            ∃ t ≤ (2 ^ (fuel + 1) - 1) * (2 * W), ∃ regs' : Fin R_H → Nat,
              regs' rPath = encodePath ds.reverse ∧
              regs' rLen = ds.length ∧
              regs' rRes = (if isU then M.eval x fuel (q₀, c.2) && M.eval x fuel (q₁, c.2)
                            else M.eval x fuel (q₀, c.2) || M.eval x fuel (q₁, c.2)).toNat ∧
              Cfg.InSpace S' (oAscend, regs') ∧
              H.RunsTo x S' t (oDesc, regs) (oAscend, regs') := by
          intro isU q₀ q₁ hins ⟨hhL, hhR⟩ ⟨hsbL, hsbR⟩
          have hg_b : M.prog[c.1]? = some (if isU then .branchUniv q₀ q₁ else .branchExist q₀ q₁) :=
            hins ▸ hg
          have p0 : H.prog[oDescTab + 8 * c.1 + 0]? =
              some (.shlBit rPath false (oDescTab + 8 * c.1 + 1)) := by
            cases isU <;> exact det_get?_pad (by simpa [dfsDescArm, hg_b] using hbArm) (i := 0) rfl
          have p1 : H.prog[oDescTab + 8 * c.1 + 1]? =
              some (.inc rLen (oDescTab + 8 * c.1 + 2)) := by
            cases isU <;> exact det_get?_pad (by simpa [dfsDescArm, hg_b] using hbArm) (i := 1) rfl
          have p2 : H.prog[oDescTab + 8 * c.1 + 2]? =
              some (.setConst rPC (clampPC M q₀) oDesc) := by
            cases isU <;> exact det_get?_pad (by simpa [dfsDescArm, hg_b] using hbArm) (i := 2) rfl
          let rL1 := updateReg rD rPath (2 * rD rPath)
          let rL2 := updateReg rL1 rLen (rL1 rLen + 1)
          let rL3 := updateReg rL2 rPC (clampPC M q₀)
          have hencL : encodePath (ds ++ [Dir.left]).reverse = 2 * encodePath ds.reverse := by
            simp [List.reverse_append, encodePath]
          have hrL1_len : rL1 rLen = ds.length := by
            dsimp [rL1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPath]), hrD_L]
          have hspL1 : Cfg.InSpace S' (oDescTab + 8 * c.1 + 1, rL1) := by
            refine inSpace_update (inSpace_pc hspD) ?_
            rw [hrD_P, ← hencL]
            exact Nat.lt_of_lt_of_le (encodePath_lt_two_pow _)
              (Nat.le_trans (Nat.pow_le_pow_right (by omega)
                (by simp; have := dfsReachCfg_len_le M _ _ _ _ _ hreach; omega)) hS'_powT)
          have hspL2 : Cfg.InSpace S' (oDescTab + 8 * c.1 + 2, rL2) := by
            refine inSpace_update hspL1 ?_; rw [hrL1_len]
            exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self
              (Nat.le_trans (Nat.pow_le_pow_right (by omega)
                (by have := dfsReachCfg_len_le M _ _ _ _ _ hreach; omega)) hS'_powT)
          have hspL3 : Cfg.InSpace S' (oDesc, rL3) := inSpace_update hspL2 (hS'_clamp q₀)
          have hsL_pre : H.RunsTo x S' 3 (oDescTab + 8 * c.1, rD) (oDesc, rL3) :=
            (DetWordMachine.RunsTo.single hspD
                (by unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]; try (dsimp only; rfl))).trans
              ((DetWordMachine.RunsTo.single hspL1
                  (by unfold DetWordMachine.step; rw [p1])).trans
                (DetWordMachine.RunsTo.single hspL2
                  (by unfold DetWordMachine.step; rw [p2])))
          have hst_b : if isU then M.stepNext x.length c = .univ (q₀, c.2) (q₁, c.2)
                       else M.stepNext x.length c = .exist (q₀, c.2) (q₁, c.2) := by
            cases isU <;> simp [RuzzoATM.stepNext, hg_b]
          have hrReachL := dfsReachCfg_append M x.length k₁ (initWordCfg R) ds c Dir.left (q₀, c.2) hreach
            ⟨q₀, q₁, by cases isU <;> [exact Or.inl hst_b; exact Or.inr hst_b], rfl⟩
          obtain ⟨t1, ht1, rA1, hrA1_P, hrA1_L, hrA1_R, hspA1, hsA1⟩ :=
            ih (k₁ + 1) (ds ++ [Dir.left]) (q₀, c.2) rL3 (by omega) hrReachL hhL hsbL
              (updateReg_same _ _ _)
              (by dsimp [rL3, rL2, rL1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPath, rPC]),
                  updateReg_ne _ (by simp [Fin.ext_iff, rPath, rLen]), updateReg_same, hrD_P, hencL])
              (by dsimp [rL3, rL2]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPC]),
                  updateReg_same, hrL1_len]; simp)
              (fun j => by
                dsimp [rL3, rL2, rL1]
                rw [updateReg_ne _ (hne rPC (by dsimp [rPC]; omega) j),
                    updateReg_ne _ (hne rLen (by dsimp [rLen]; omega) j),
                    updateReg_ne _ (hne rPath (by dsimp [rPath]; omega) j), hrD_sim j])
              hspL3
          have a0 : H.prog[oAscend + 0]? = some (.branchZero rLen (oAscend + 1) (oAscend + 4)) :=
              det_get? hbAsc (i := 0) rfl
          have a4 : H.prog[oAscend + 4]? = some (.branchOdd rPath (oAscend + 5) (oAscend + 7)) :=
              det_get? hbAsc (i := 4) rfl
          have a5 : H.prog[oAscend + 5]? = some (.shr rPath (oAscend + 6)) := det_get? hbAsc (i := 5) rfl
          have a6 : H.prog[oAscend + 6]? = some (.dec rLen oReplay) := det_get? hbAsc (i := 6) rfl
          have hA1_len : rA1 rLen = ds.length + 1 := by rw [hrA1_L]; simp
          have hA1_even : rA1 rPath % 2 = 0 := by rw [hrA1_P, hencL]; omega
          have hA1_div : rA1 rPath / 2 = encodePath ds.reverse := by rw [hrA1_P, hencL]; omega
          let rUp1 := updateReg rA1 rPath (encodePath ds.reverse)
          let rUp2 := updateReg rUp1 rLen ds.length
          have hspUp1 : Cfg.InSpace S' (oAscend + 6, rUp1) :=
            inSpace_update (inSpace_pc hspA1) (hA1_div ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hspA1 rPath))
          have hspUp2 : Cfg.InSpace S' (oReplay, rUp2) :=
            inSpace_update hspUp1 (by have hlt := hspA1 rLen; dsimp only at hlt; rw [hA1_len] at hlt; omega)
          have hsUp : H.RunsTo x S' 4 (oAscend, rA1) (oReplay, rUp2) :=
            (DetWordMachine.RunsTo.single hspA1
                (by unfold DetWordMachine.step; rw [Nat.add_zero] at a0; rw [a0]; dsimp only; simp [hA1_len])).trans
              ((DetWordMachine.RunsTo.single (inSpace_pc hspA1 : Cfg.InSpace S' (oAscend + 4, rA1))
                  (by unfold DetWordMachine.step; dsimp only; rw [a4]; dsimp only; simp [hA1_even])).trans
                ((DetWordMachine.RunsTo.single (inSpace_pc hspA1 : Cfg.InSpace S' (oAscend + 5, rA1))
                    (by unfold DetWordMachine.step; dsimp only; rw [a5]; dsimp only; simp [hA1_div, rUp1])).trans
                  (DetWordMachine.RunsTo.single hspUp1
                    (by unfold DetWordMachine.step; dsimp only; rw [a6]; dsimp only [rUp1]
                        rw [updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPath]), hA1_len]; simp [rUp2, rUp1]))))
          obtain ⟨tRep, htRep, qOut, regsRep, hRepSpec, hspRep, hsRep⟩ :=
            hReplay k₁ ds c (M.eval x fuel (q₀, c.2)) rUp2 (by omega) hreach
              ⟨q₀, q₁, by cases isU <;> [exact Or.inl hst_b; exact Or.inr hst_b]⟩
              (by dsimp [rUp2, rUp1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPath, rLen]), updateReg_same])
              (updateReg_same _ _ _)
              (by dsimp [rUp2, rUp1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rRes, rLen]),
                  updateReg_ne _ (by simp [Fin.ext_iff, rRes, rPath]), hrA1_R])
              hspUp2
          simp only [RuzzoATM.stepNext, hg_b] at hRepSpec
          by_cases hbDone : M.eval x fuel (q₀, c.2) != isU
          · have hSpec : qOut = oAscend ∧ regsRep rRes = (M.eval x fuel (q₀, c.2)).toNat ∧
                regsRep rPath = encodePath ds.reverse ∧ regsRep rLen = ds.length := by
              cases isU <;> cases hbq : M.eval x fuel (q₀, c.2) <;>
                rw [hbq] at hbDone hRepSpec <;>
                first | exact absurd hbDone (by decide) | exact hRepSpec
            rcases hSpec with ⟨rfl, hres, hrRepP, hrRepL⟩
            have hbool_eq : (if isU then M.eval x fuel (q₀, c.2) && M.eval x fuel (q₁, c.2)
                else M.eval x fuel (q₀, c.2) || M.eval x fuel (q₁, c.2)) = M.eval x fuel (q₀, c.2) := by
              cases isU <;> cases hbq : M.eval x fuel (q₀, c.2) <;>
                rw [hbq] at hbDone <;> first | exact absurd hbDone (by decide) | simp
            rw [hbool_eq]
            exact ⟨tD + 3 + t1 + 4 + tRep, hW_arith _ (by omega), regsRep, hrRepP, hrRepL, hres,
              hspRep, (((hsD.trans hsL_pre).trans hsA1).trans hsUp).trans hsRep⟩
          · have hSpec : qOut = oDesc ∧ regsRep rPC = clampPC M q₁ ∧
                regsRep rPath = encodePath (ds ++ [Dir.right]).reverse ∧ regsRep rLen = ds.length + 1 ∧
                (∀ j : Fin R, regsRep (sim j.1) = c.2 j) := by
              cases isU <;> cases hbq : M.eval x fuel (q₀, c.2) <;>
                rw [hbq] at hbDone hRepSpec <;>
                first | exact absurd (by decide) hbDone | exact hRepSpec
            rcases hSpec with ⟨rfl, hrRepPC, hrRepP, hrRepL, hrRepSim⟩
            have hrReachR := dfsReachCfg_append M x.length k₁ (initWordCfg R) ds c Dir.right (q₁, c.2) hreach
              ⟨q₀, q₁, by cases isU <;> [exact Or.inl hst_b; exact Or.inr hst_b], rfl⟩
            obtain ⟨t2, ht2, rA2, hrA2_P, hrA2_L, hrA2_R, hspA2, hsA2⟩ :=
              ih (k₁ + 1) (ds ++ [Dir.right]) (q₁, c.2) regsRep (by omega) hrReachR hhR hsbR
                hrRepPC hrRepP (by rw [hrRepL]; simp) hrRepSim hspRep
            have a7 : H.prog[oAscend + 7]? = some (.shr rPath (oAscend + 8)) := det_get? hbAsc (i := 7) rfl
            have a8 : H.prog[oAscend + 8]? = some (.dec rLen oAscend) := det_get? hbAsc (i := 8) rfl
            have hA2_len : rA2 rLen = ds.length + 1 := by rw [hrA2_L]; simp
            have hencR : encodePath (ds ++ [Dir.right]).reverse = 2 * encodePath ds.reverse + 1 := by
              simp [List.reverse_append, encodePath]
            have hA2_odd : rA2 rPath % 2 = 1 := by rw [hrA2_P, hencR]; omega
            have hA2_div : rA2 rPath / 2 = encodePath ds.reverse := by rw [hrA2_P, hencR]; omega
            let rDn1 := updateReg rA2 rPath (encodePath ds.reverse)
            let rDn2 := updateReg rDn1 rLen ds.length
            have hspDn1 : Cfg.InSpace S' (oAscend + 8, rDn1) :=
              inSpace_update (inSpace_pc hspA2) (hA2_div ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hspA2 rPath))
            have hspDn2 : Cfg.InSpace S' (oAscend, rDn2) :=
              inSpace_update hspDn1 (by have hlt := hspA2 rLen; dsimp only at hlt; rw [hA2_len] at hlt; omega)
            have hsDn : H.RunsTo x S' 4 (oAscend, rA2) (oAscend, rDn2) :=
              (DetWordMachine.RunsTo.single hspA2
                  (by unfold DetWordMachine.step; rw [Nat.add_zero] at a0; rw [a0]; dsimp only; simp [hA2_len])).trans
                ((DetWordMachine.RunsTo.single (inSpace_pc hspA2 : Cfg.InSpace S' (oAscend + 4, rA2))
                    (by unfold DetWordMachine.step; dsimp only; rw [a4]; dsimp only; simp [hA2_odd])).trans
                  ((DetWordMachine.RunsTo.single (inSpace_pc hspA2 : Cfg.InSpace S' (oAscend + 7, rA2))
                      (by unfold DetWordMachine.step; dsimp only; rw [a7]; dsimp only; simp [hA2_div, rDn1])).trans
                    (DetWordMachine.RunsTo.single hspDn1
                      (by unfold DetWordMachine.step; dsimp only; rw [a8]; dsimp only [rDn1]
                          rw [updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPath]), hA2_len]; simp [rDn2, rDn1]))))
            have hbool_eq : (if isU then M.eval x fuel (q₀, c.2) && M.eval x fuel (q₁, c.2)
                else M.eval x fuel (q₀, c.2) || M.eval x fuel (q₁, c.2)) = M.eval x fuel (q₁, c.2) := by
              cases isU <;> cases hbq : M.eval x fuel (q₀, c.2) <;>
                rw [hbq] at hbDone <;> first | exact absurd (by decide) hbDone | simp
            rw [hbool_eq]
            exact ⟨tD + 3 + t1 + 4 + tRep + t2 + 4, hW_arith _ (by omega), rDn2,
              by dsimp [rDn2, rDn1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPath, rLen]), updateReg_same],
              updateReg_same _ _ _,
              by dsimp [rDn2, rDn1]
                 rw [updateReg_ne _ (by simp [Fin.ext_iff, rRes, rLen]),
                   updateReg_ne _ (by simp [Fin.ext_iff, rRes, rPath]), hrA2_R],
              hspDn2, ((((((hsD.trans hsL_pre).trans hsA1).trans hsUp).trans hsRep).trans hsA2).trans hsDn)⟩
        have hDetCase : ∀ (ins' : Instr R) (c' : Cfg R),
            M.prog[c.1]? = some ins' →
            M.stepNext x.length c = .det c' →
            M.HaltsIn x fuel c' →
            M.SpaceBoundedRun x S₀ fuel c' →
            HasDetBlock H (oDescTab + 8 * c.1)
              (dfsDetStepArm M R_H hR rPC oDesc ins' (oDescTab + 8 * c.1)) →
            ∃ t ≤ (2 ^ (fuel + 1) - 1) * (2 * W), ∃ regs' : Fin R_H → Nat,
              regs' rPath = encodePath ds.reverse ∧ regs' rLen = ds.length ∧
              regs' rRes = (M.eval x fuel c').toNat ∧ Cfg.InSpace S' (oAscend, regs') ∧
              H.RunsTo x S' t (oDesc, regs) (oAscend, regs') := by
          intro ins' c' hg' hst_eq hh' hsb' hbStep
          have hMstep' : M.stepNext x.length (c.1, fun j => rD (sim j.1)) = .det c' := by
            have heq : (fun j : Fin R => rD (sim j.1)) = c.2 := funext hrD_sim
            have hceq : (c.1, fun j : Fin R => rD (sim j.1)) = c := Prod.ext rfl heq
            rw [hceq]; exact hst_eq
          obtain ⟨tS, htS, rS, hrS_pc, hrS_sim, hrS_other, hspS, hsS⟩ :=
            hDetStep oDesc c.1 (oDescTab + 8 * c.1) ins' rD c' hg' hbStep hMstep'
              (spaceBoundedRun_inSpace hsb') hspD
          have hrReach' : dfsReachCfg M x.length (k₁ + 1) (initWordCfg R) ds c' := by
            suffices hgen : ∀ (k : Nat) (c0 : Cfg R) (ds_p : ConnPath),
                dfsReachCfg M x.length k c0 ds_p c →
                dfsReachCfg M x.length (k + 1) c0 ds_p c' from
              hgen k₁ (initWordCfg R) ds hreach
            intro k
            induction k with
            | zero =>
              intro c0 ds_p h
              cases ds_p with
              | cons _ _ => exact False.elim h
              | nil => subst h; simp [dfsReachCfg, hst_eq]
            | succ m ihm =>
              intro c0 ds_p h
              unfold dfsReachCfg at h ⊢
              cases hm : M.stepNext x.length c0 with
              | acc | rej | readBit _ _ _ => rw [hm] at h; exact False.elim h
              | det c'' => rw [hm] at h; exact ihm c'' ds_p h
              | exist _ _ | univ _ _ =>
                rw [hm] at h
                cases ds_p with
                | nil => exact False.elim h
                | cons d_p rest_p => cases d_p <;> exact ihm _ rest_p h
          obtain ⟨t1, ht1, rA, hrA_P, hrA_L, hrA_R, hspA, hsA⟩ :=
            ih (k₁ + 1) ds c' rS (by omega) hrReach' hh' hsb' hrS_pc
              (by rw [hrS_other rPath (by simp [Fin.ext_iff, rPath])
                    (fun j => (hne rPath (by dsimp [rPath]; omega) j).symm), hrD_P])
              (by rw [hrS_other rLen (by simp [Fin.ext_iff, rLen])
                    (fun j => (hne rLen (by dsimp [rLen]; omega) j).symm), hrD_L])
              hrS_sim hspS
          exact ⟨tD + tS + t1, hW_arith _ (by omega), rA, hrA_P, hrA_L, hrA_R, hspA,
            (hsD.trans hsS).trans hsA⟩
        cases ins with
        | accept =>
          have hbArm' := hbArm; unfold dfsDescArm at hbArm'; rw [hg] at hbArm'
          have p0 : H.prog[oDescTab + 8 * c.1 + 0]? = some (.goto oAccRes) :=
            det_get?_pad hbArm' (i := 0) rfl
          have hs0 : H.step x (oDescTab + 8 * c.1, rD) = .next (oAccRes, rD) := by
            unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]; try rfl
          simpa [RuzzoATM.stepNext, hg] using
            hfinish_res true oAccRes (tD + 1) rD rfl (by omega) hrD_P hrD_L (inSpace_pc hspD)
              (hsD.trans (DetWordMachine.RunsTo.single hspD hs0))
        | reject =>
          have hbArm' := hbArm; unfold dfsDescArm at hbArm'; rw [hg] at hbArm'
          have p0 : H.prog[oDescTab + 8 * c.1 + 0]? = some (.goto oRejRes) :=
            det_get?_pad hbArm' (i := 0) rfl
          have hs0 : H.step x (oDescTab + 8 * c.1, rD) = .next (oRejRes, rD) := by
            unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]; try rfl
          simpa [RuzzoATM.stepNext, hg] using
            hfinish_res false oRejRes (tD + 1) rD rfl (by omega) hrD_P hrD_L (inSpace_pc hspD)
              (hsD.trans (DetWordMachine.RunsTo.single hspD hs0))
        | checkInputBit idx isExp oob =>
          have hbArm' := hbArm; unfold dfsDescArm at hbArm'; rw [hg] at hbArm'
          have p0 : H.prog[oDescTab + 8 * c.1 + 0]? = some (.branchInputBit (sim idx.1)
              (if isExp then oRejRes else oAccRes) (if isExp then oAccRes else oRejRes)
              (if oob then oAccRes else oRejRes)) :=
            det_get?_pad hbArm' (i := 0) rfl
          dsimp only
          have hidx : rD (sim idx.1) = c.2 idx := hrD_sim idx
          by_cases hi : c.2 idx < x.length
          · have hs0 : H.step x (oDescTab + 8 * c.1, rD) =
                .next (if x[c.2 idx] then (if isExp then oAccRes else oRejRes)
                  else (if isExp then oRejRes else oAccRes), rD) := by
              unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]; simp [hidx, hi]
            have hres_bool : (if hi : c.2 idx < x.length then x[c.2 idx] == isExp else oob) =
                if x[c.2 idx] then isExp else !isExp := by
              simp [hi]; cases x[c.2 idx] <;> cases isExp <;> rfl
            rw [hres_bool]
            have hq : (if x[c.2 idx] then (if isExp then oAccRes else oRejRes)
                else (if isExp then oRejRes else oAccRes)) =
                if (if x[c.2 idx] then isExp else !isExp) then oAccRes else oRejRes := by
              cases x[c.2 idx] <;> cases isExp <;> rfl
            exact hfinish_res _ _ (tD + 1) rD hq (by omega) hrD_P hrD_L (inSpace_pc hspD)
              (hsD.trans (DetWordMachine.RunsTo.single hspD hs0))
          · have hs0 : H.step x (oDescTab + 8 * c.1, rD) =
                .next (if oob then oAccRes else oRejRes, rD) := by
              unfold DetWordMachine.step; rw [Nat.add_zero] at p0; rw [p0]; simp [hidx, hi]
            simp only [hi, ↓reduceDIte]
            exact hfinish_res oob _ (tD + 1) rD rfl (by omega) hrD_P hrD_L (inSpace_pc hspD)
              (hsD.trans (DetWordMachine.RunsTo.single hspD hs0))
        | branchExist q₀ q₁ =>
          simp only [hg] at hh hsb
          exact hDescBranch false q₀ q₁ rfl hh hsb.2
        | branchUniv q₀ q₁ =>
          simp only [hg] at hh hsb
          exact hDescBranch true q₀ q₁ rfl hh hsb.2
        | goto _ | branchZero _ _ _ | branchOdd _ _ _ | setConst _ _ _ | copy _ _ _
        | loadLen _ _ | shlBit _ _ _ | shr _ _ | inc _ _ | dec _ _ =>
          all_goals
            simp only [hg] at hh hsb ⊢
            exact hDetCase _ _ hg (by simp [RuzzoATM.stepNext, hg]) hh hsb.2
              (by have h1 := hbArm; unfold dfsDescArm at h1; rw [hg] at h1
                  exact (hasDetBlock_at h1 rfl).append_left)
  let r0 : Fin R_H → Nat := (initWordCfg H.numRegs).2
  have hsp0 : Cfg.InSpace S' (0, r0) := fun _ => Nat.two_pow_pos S'
  have pb0 : H.prog[0]? = some (.setConst rPath 0 1) := det_get? hbBoot (i := 0) rfl
  have pb1 : H.prog[1]? = some (.setConst rLen 0 2) := det_get? hbBoot (i := 1) rfl
  have pb2 : H.prog[2]? = some (.setConst rPC 0 oDesc) := det_get? hbBoot (i := 2) rfl
  let rB1 := updateReg r0 rPath 0
  let rB2 := updateReg rB1 rLen 0
  let rB3 := updateReg rB2 rPC 0
  have hsB1 : Cfg.InSpace S' (1, rB1) := inSpace_update hsp0 (Nat.two_pow_pos _)
  have hsB2 : Cfg.InSpace S' (2, rB2) := inSpace_update hsB1 (Nat.two_pow_pos _)
  have hsB3 : Cfg.InSpace S' (oDesc, rB3) := inSpace_update hsB2 (Nat.two_pow_pos _)
  have hsBoot : H.RunsTo x S' 3 (initWordCfg H.numRegs) (oDesc, rB3) :=
    (DetWordMachine.RunsTo.single hsp0
        (by unfold DetWordMachine.step; rw [pb0]; try rfl)).trans
      ((DetWordMachine.RunsTo.single hsB1 (by unfold DetWordMachine.step; rw [pb1]; try rfl)).trans
        (DetWordMachine.RunsTo.single hsB2 (by unfold DetWordMachine.step; rw [pb2]; try rfl)))
  obtain ⟨tD, htD, rA, _, hrA_L, hrA_R, hspA, hsDesc⟩ :=
    hDescend_ind t₀ 0 [] (initWordCfg R) rB3 (by omega) rfl hh₀ hsb₀
      (by
        dsimp [rB3, initWordCfg, clampPC]; rw [updateReg_same]
        by_cases h0 : 0 < M.prog.length <;> (simp [h0]; try omega))
      (by dsimp [rB3, rB2, rB1]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rPath, rPC]),
          updateReg_ne _ (by simp [Fin.ext_iff, rPath, rLen]), updateReg_same]; rfl)
      (by dsimp [rB3, rB2]; rw [updateReg_ne _ (by simp [Fin.ext_iff, rLen, rPC]), updateReg_same])
      (fun j => by
        dsimp only [rB3, rB2, rB1]
        rw [updateReg_ne _ (hne rPC (by dsimp [rPC]; omega) j),
            updateReg_ne _ (hne rLen (by dsimp [rLen]; omega) j),
            updateReg_ne _ (hne rPath (by dsimp [rPath]; omega) j)]
        rfl)
      hsB3
  have a0 : H.prog[oAscend + 0]? = some (.branchZero rLen (oAscend + 1) (oAscend + 4)) := det_get? hbAsc (i := 0) rfl
  have a1 : H.prog[oAscend + 1]? = some (.branchZero rRes (oAscend + 2) (oAscend + 3)) := det_get? hbAsc (i := 1) rfl
  have a2 : H.prog[oAscend + 2]? = some .reject := det_get? hbAsc (i := 2) rfl
  have a3 : H.prog[oAscend + 3]? = some .accept := det_get? hbAsc (i := 3) rfl
  have hrA_L0 : rA rLen = 0 := hrA_L
  have hsA0 : H.step x (oAscend, rA) = .next (oAscend + 1, rA) := by
    unfold DetWordMachine.step; rw [Nat.add_zero] at a0; rw [a0]; simp [hrA_L0]
  have hsFinal : H.HaltsIn x 3 (oAscend, rA) ∧ H.SpaceBoundedRun x S' 3 (oAscend, rA) ∧
      H.eval x 3 (oAscend, rA) = M.eval x t₀ (initWordCfg M.numRegs) := by
    cases hb : M.eval x t₀ (initWordCfg M.numRegs) with
    | false =>
      have hres0 : rA rRes = 0 := by rw [hrA_R, hb]; rfl
      have hs1 : H.step x (oAscend + 1, rA) = .next (oAscend + 2, rA) := by
        unfold DetWordMachine.step; rw [a1]; simp [hres0]
      have hs2 : H.step x (oAscend + 2, rA) = .rej := by
        unfold DetWordMachine.step; rw [a2]
      refine ⟨?_, ?_, ?_⟩
      · simp only [DetWordMachine.HaltsIn, hsA0, hs1, hs2]
      · refine ⟨hspA, ?_⟩; rw [hsA0]; refine ⟨inSpace_pc hspA, ?_⟩; rw [hs1]
        refine ⟨inSpace_pc hspA, ?_⟩; rw [hs2]; trivial
      · simp only [DetWordMachine.eval, hsA0, hs1, hs2]
    | true =>
      have hres1 : rA rRes = 1 := by rw [hrA_R, hb]; rfl
      have hs1 : H.step x (oAscend + 1, rA) = .next (oAscend + 3, rA) := by
        unfold DetWordMachine.step; rw [a1]; simp [hres1]
      have hs2 : H.step x (oAscend + 3, rA) = .acc := by
        unfold DetWordMachine.step; rw [a3]
      refine ⟨?_, ?_, ?_⟩
      · simp only [DetWordMachine.HaltsIn, hsA0, hs1, hs2]
      · refine ⟨hspA, ?_⟩; rw [hsA0]; refine ⟨inSpace_pc hspA, ?_⟩; rw [hs1]
        refine ⟨inSpace_pc hspA, ?_⟩; rw [hs2]; trivial
      · simp only [DetWordMachine.eval, hsA0, hs1, hs2]
  have hTotal := (hsBoot.trans hsDesc).lift (t₂ := 3)
  have hle_tot : 3 + tD + 3 ≤ 2 ^ t₀ * (2 * W) + 6 := by
    have : (2 ^ t₀ - 1) ≤ 2 ^ t₀ := Nat.sub_le _ _
    have hmul : (2 ^ t₀ - 1) * (2 * W) ≤ 2 ^ t₀ * (2 * W) := Nat.mul_le_mul_right _ this
    omega
  exact ⟨3 + tD + 3, hle_tot, hTotal.1.mpr hsFinal.1, hTotal.2.1.mpr hsFinal.2.1,
    hTotal.2.2.trans hsFinal.2.2⟩

private theorem spaceBoundedRun_mono {M : DetWordMachine} {x : Word} {S₁ S₂ t : Nat}
    {c : Cfg M.numRegs} (hle : S₁ ≤ S₂) (h : M.SpaceBoundedRun x S₁ t c) :
    M.SpaceBoundedRun x S₂ t c := by
  induction t generalizing c with
  | zero => exact fun r => Nat.lt_of_lt_of_le (h r) (Nat.pow_le_pow_right (by omega) hle)
  | succ t ih =>
    rcases h with ⟨hsp, hrest⟩
    refine ⟨fun r => Nat.lt_of_lt_of_le (hsp r) (Nat.pow_le_pow_right (by omega) hle), ?_⟩
    cases hs : M.step x c with
    | acc | rej => trivial
    | next c' => rw [hs] at hrest; exact ih hrest

private def padInstrRegs {R R' : Nat} (h : R ≤ R') : Instr R → Instr R'
  | .accept => .accept
  | .reject => .reject
  | .checkInputBit i e o => .checkInputBit ⟨i.1, by omega⟩ e o
  | .branchExist q₀ q₁ => .branchExist q₀ q₁
  | .branchUniv q₀ q₁ => .branchUniv q₀ q₁
  | .goto q => .goto q
  | .branchZero r q₀ q₁ => .branchZero ⟨r.1, by omega⟩ q₀ q₁
  | .branchOdd r q₀ q₁ => .branchOdd ⟨r.1, by omega⟩ q₀ q₁
  | .setConst d v q => .setConst ⟨d.1, by omega⟩ v q
  | .copy d s q => .copy ⟨d.1, by omega⟩ ⟨s.1, by omega⟩ q
  | .loadLen d q => .loadLen ⟨d.1, by omega⟩ q
  | .shlBit d b q => .shlBit ⟨d.1, by omega⟩ b q
  | .shr d q => .shr ⟨d.1, by omega⟩ q
  | .inc d q => .inc ⟨d.1, by omega⟩ q
  | .dec d q => .dec ⟨d.1, by omega⟩ q

private def padAtmPos (M : RuzzoATM) : RuzzoATM :=
  ⟨max 1 M.numRegs, M.prog.map (padInstrRegs (le_max_right 1 M.numRegs))⟩

private theorem padAtmPos_preserves (M : RuzzoATM) (x : Word) (S t : Nat) :
    ((padAtmPos M).HaltsIn x t (initWordCfg (padAtmPos M).numRegs) ↔
      M.HaltsIn x t (initWordCfg M.numRegs)) ∧
    ((padAtmPos M).SpaceBoundedRun x S t (initWordCfg (padAtmPos M).numRegs) ↔
      M.SpaceBoundedRun x S t (initWordCfg M.numRegs)) ∧
    (padAtmPos M).eval x t (initWordCfg (padAtmPos M).numRegs) =
      M.eval x t (initWordCfg M.numRegs) := by
  have hle : M.numRegs ≤ max 1 M.numRegs := le_max_right 1 M.numRegs
  let Mp : RuzzoATM := ⟨max 1 M.numRegs, M.prog.map (padInstrRegs hle)⟩
  have hcfg : ∀ (t' : Nat) (pc : Nat) (rp : Fin (max 1 M.numRegs) → Nat) (r : Fin M.numRegs → Nat),
      (∀ j : Fin M.numRegs, rp ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩ = r j) →
      (∀ j : Fin (max 1 M.numRegs), ¬ j.1 < M.numRegs → rp j = 0) →
      (Mp.HaltsIn x t' (pc, rp) ↔ M.HaltsIn x t' (pc, r)) ∧
      (Mp.SpaceBoundedRun x S t' (pc, rp) ↔ M.SpaceBoundedRun x S t' (pc, r)) ∧
      Mp.eval x t' (pc, rp) = M.eval x t' (pc, r) := by
    intro t'
    induction t' with
    | zero =>
      intro pc rp r heq hzero
      refine ⟨Iff.rfl, ⟨fun hs j => lt_of_eq_of_lt (heq j).symm (hs ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩),
        fun hs j => by
          dsimp only
          by_cases hj : j.1 < M.numRegs
          · have hj_eq : j = ⟨j.1, Nat.lt_of_lt_of_le hj hle⟩ := Fin.ext rfl
            have heq_j := heq ⟨j.1, hj⟩; dsimp only at heq_j
            rw [hj_eq, heq_j]; exact hs _
          · rw [hzero j hj]; exact Nat.two_pow_pos S⟩, rfl⟩
    | succ t' ih =>
      intro pc rp r heq hzero
      have hst : Mp.prog[pc]? = (M.prog[pc]?).map (padInstrRegs hle) := by
        dsimp [Mp]; rw [List.getElem?_map]
      unfold RuzzoATM.HaltsIn RuzzoATM.SpaceBoundedRun RuzzoATM.eval RuzzoATM.stepNext
      rw [hst]
      cases hg : M.prog[pc]? with
      | none =>
        refine ⟨Iff.rfl, ⟨fun ⟨h1, h⟩ => ⟨fun j => lt_of_eq_of_lt (heq j).symm
            (h1 ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩), h⟩,
          fun ⟨h1, h⟩ => ⟨fun j => by
            dsimp only
            by_cases hj : j.1 < M.numRegs
            · have hj_eq : j = ⟨j.1, Nat.lt_of_lt_of_le hj hle⟩ := Fin.ext rfl
              have heq_j := heq ⟨j.1, hj⟩; dsimp only at heq_j
              rw [hj_eq, heq_j]; exact h1 _
            · rw [hzero j hj]; exact Nat.two_pow_pos S, h⟩⟩, rfl⟩
      | some ins =>
        have hin_sp : Cfg.InSpace S (pc, rp) ↔ Cfg.InSpace S (pc, r) :=
          ⟨fun hs j => lt_of_eq_of_lt (heq j).symm (hs ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩), fun hs j => by
            dsimp only
            by_cases hj : j.1 < M.numRegs
            · have hj_eq : j = ⟨j.1, Nat.lt_of_lt_of_le hj hle⟩ := Fin.ext rfl
              have heq_j := heq ⟨j.1, hj⟩; dsimp only at heq_j
              rw [hj_eq, heq_j]; exact hs _
            · rw [hzero j hj]; exact Nat.two_pow_pos S⟩
        have hdetUpd : ∀ (d : Fin M.numRegs) {vp v : Nat} (hv : vp = v) (pc' : Nat),
            (Mp.HaltsIn x t' (pc', updateReg rp ⟨d.1, Nat.lt_of_lt_of_le d.2 hle⟩ vp) ↔
              M.HaltsIn x t' (pc', updateReg r d v)) ∧
            (Mp.SpaceBoundedRun x S t' (pc', updateReg rp ⟨d.1, Nat.lt_of_lt_of_le d.2 hle⟩ vp) ↔
              M.SpaceBoundedRun x S t' (pc', updateReg r d v)) ∧
            Mp.eval x t' (pc', updateReg rp ⟨d.1, Nat.lt_of_lt_of_le d.2 hle⟩ vp) =
              M.eval x t' (pc', updateReg r d v) := fun d vp v hv pc' => hv ▸
          ih pc' _ _
            (fun j => by
              by_cases hj : j = d
              · subst hj; simp [updateReg]
              · have hne : (⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩ : Fin (max 1 M.numRegs)) ≠
                    ⟨d.1, Nat.lt_of_lt_of_le d.2 hle⟩ := fun h =>
                  hj (Fin.ext (congrArg (fun z : Fin (max 1 M.numRegs) => z.1) h))
                simp [updateReg, hj, hne, heq j])
            (fun j hnj => by
              have hne : j ≠ ⟨d.1, Nat.lt_of_lt_of_le d.2 hle⟩ := fun h => by
                apply hnj; rw [congrArg Fin.val h]; exact d.2
              simp [updateReg, hne, hzero j hnj])
        cases ins <;> simp only [Option.map_some, padInstrRegs]
        · exact ⟨by simp, by simp [hin_sp], by simp⟩
        · exact ⟨by simp, by simp [hin_sp], by simp⟩
        · rename_i idx _ _; simp only [heq idx]
          exact ⟨by simp, by simp [hin_sp], by simp⟩
        · exact ⟨and_congr (ih _ _ _ heq hzero).1 (ih _ _ _ heq hzero).1,
                 and_congr hin_sp (and_congr (ih _ _ _ heq hzero).2.1 (ih _ _ _ heq hzero).2.1),
                 congrArg₂ (· || ·) (ih _ _ _ heq hzero).2.2 (ih _ _ _ heq hzero).2.2⟩
        · exact ⟨and_congr (ih _ _ _ heq hzero).1 (ih _ _ _ heq hzero).1,
                 and_congr hin_sp (and_congr (ih _ _ _ heq hzero).2.1 (ih _ _ _ heq hzero).2.1),
                 congrArg₂ (· && ·) (ih _ _ _ heq hzero).2.2 (ih _ _ _ heq hzero).2.2⟩
        · exact ⟨(ih _ _ _ heq hzero).1, and_congr hin_sp (ih _ _ _ heq hzero).2.1,
                 (ih _ _ _ heq hzero).2.2⟩
        · rename_i reg _ _; simp only [heq reg]
          exact ⟨(ih _ _ _ heq hzero).1, and_congr hin_sp (ih _ _ _ heq hzero).2.1,
                 (ih _ _ _ heq hzero).2.2⟩
        · rename_i reg _ _; simp only [heq reg]
          exact ⟨(ih _ _ _ heq hzero).1, and_congr hin_sp (ih _ _ _ heq hzero).2.1,
                 (ih _ _ _ heq hzero).2.2⟩
        · rename_i dst val q
          have h1 := hdetUpd dst (vp := val) (v := val) rfl q; exact ⟨h1.1, and_congr hin_sp h1.2.1, h1.2.2⟩
        · rename_i dst src q
          have h1 := hdetUpd dst (heq src) q
          exact ⟨h1.1, and_congr hin_sp h1.2.1, h1.2.2⟩
        · rename_i dst q
          have h1 := hdetUpd dst (vp := x.length) (v := x.length) rfl q
          exact ⟨h1.1, and_congr hin_sp h1.2.1, h1.2.2⟩
        · rename_i dst b q
          have h1 := hdetUpd dst (congrArg (fun z => 2 * z + b.toNat) (heq dst)) q
          exact ⟨h1.1, and_congr hin_sp h1.2.1, h1.2.2⟩
        · rename_i dst q
          have h1 := hdetUpd dst (congrArg (· / 2) (heq dst)) q
          exact ⟨h1.1, and_congr hin_sp h1.2.1, h1.2.2⟩
        · rename_i dst q
          have h1 := hdetUpd dst (congrArg (· + 1) (heq dst)) q
          exact ⟨h1.1, and_congr hin_sp h1.2.1, h1.2.2⟩
        · rename_i dst q
          have h1 := hdetUpd dst (congrArg (· - 1) (heq dst)) q
          exact ⟨h1.1, and_congr hin_sp h1.2.1, h1.2.2⟩
  exact hcfg t 0 _ _ (fun _ => rfl) (fun _ _ => rfl)

private theorem det_spaceBoundedRun_mono_time {M : DetWordMachine} {x : Word} {S t₁ t₂ : Nat}
    {c : Cfg M.numRegs} (hh : M.HaltsIn x t₁ c) (hs : M.SpaceBoundedRun x S t₁ c) (hle : t₁ ≤ t₂) :
    M.SpaceBoundedRun x S t₂ c := by
  induction t₁ generalizing t₂ c with
  | zero => exact False.elim hh
  | succ t₁ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      unfold DetWordMachine.HaltsIn at hh
      unfold DetWordMachine.SpaceBoundedRun at hs ⊢
      refine ⟨hs.1, ?_⟩
      cases hst : M.step x c with
      | acc | rej => trivial
      | next c' => rw [hst] at hh hs; exact ih hh hs.2 (Nat.le_of_succ_le_succ hle)

/-- Monotonicity of `InDetDSPACE` under linear-affine space bounds. -/
theorem inDetDSPACE_mono {S₁ S₂ : Nat → Nat} {L : Word → Bool}
    (hS : ∃ a b, ∀ n, S₁ n ≤ a * S₂ n + b) (h : InDetDSPACE S₁ L) : InDetDSPACE S₂ L := by
  obtain ⟨M, cT, dT, cS, dS, hdec⟩ := h
  obtain ⟨a, b, hS⟩ := hS
  refine ⟨M, cT * a, cT * b + dT, cS * a, cS * b + dS, fun x => ?_⟩
  obtain ⟨hh, hs, hev⟩ := hdec x
  have hn := hS x.length
  have ht_le : cT * S₁ x.length + dT ≤ (cT * a) * S₂ x.length + (cT * b + dT) := by
    have := Nat.mul_le_mul_left cT hn; rw [Nat.mul_add, ← Nat.mul_assoc] at this; omega
  have hs_le : cS * S₁ x.length + dS ≤ (cS * a) * S₂ x.length + (cS * b + dS) := by
    have := Nat.mul_le_mul_left cS hn; rw [Nat.mul_add, ← Nat.mul_assoc] at this; omega
  have hpow : 2 ^ (cT * S₁ x.length + dT) ≤ 2 ^ ((cT * a) * S₂ x.length + (cT * b + dT)) :=
    Nat.pow_le_pow_right (by omega) ht_le
  exact ⟨M.haltsIn_mono hh hpow,
    spaceBoundedRun_mono hs_le (det_spaceBoundedRun_mono_time hh hs hpow),
    (M.eval_eq_of_haltsIn hh hpow).trans hev⟩

/-- Monotonicity of `InDetDTIME` under linear-affine time bounds. -/
theorem inDetDTIME_mono {T₁ T₂ : Nat → Nat} {L : Word → Bool}
    (hT : ∃ a b, ∀ n, T₁ n ≤ a * T₂ n + b) (h : InDetDTIME T₁ L) : InDetDTIME T₂ L := by
  obtain ⟨M, cT, dT, hdec⟩ := h
  obtain ⟨a, b, hT⟩ := hT
  refine ⟨M, cT * a, cT * b + dT, fun x => ?_⟩
  obtain ⟨hh, hev⟩ := hdec x
  have ht_le : cT * T₁ x.length + dT ≤ (cT * a) * T₂ x.length + (cT * b + dT) := by
    have := Nat.mul_le_mul_left cT (hT x.length); rw [Nat.mul_add, ← Nat.mul_assoc] at this; omega
  exact ⟨M.haltsIn_mono hh ht_le, (M.eval_eq_of_haltsIn hh ht_le).trans hev⟩

/-- **Ruzzo (1981), Simultaneous-Resource Inclusion (Part 1): `ATISP(T, S) ⊆ DetDSPACE(O(T + S + log n))`.**
Simulating an alternating `(T, S)`-bounded Turing machine by bounded-depth backtracking DFS on
`DetWordMachine` takes deterministic space `O(T + S + log n)` and deterministic time
`2^{O(T + S + log n)}`. -/
theorem atisp_subset_detDSPACE {T S : Nat → Nat} {L : Word → Bool}
    (h : InATISP T S L) : InDetDSPACE (fun n => T n + S n + bitWidth n) L := by
  obtain ⟨M, cT, dT, cS, dS, hdec⟩ := h
  let Mp := padAtmPos M
  have hR_pos : 0 < Mp.numRegs := by simp [Mp, padAtmPos]
  let H := dfsDetMachine Mp hR_pos
  let cS' := cT + cS + 1
  let dS' := dT + dS + bitWidth (Mp.prog.length + 1) + Mp.constBound + 4
  let K := 2 * Mp.prog.length + 12 + Mp.numRegs + 25
  let dW := bitWidth K + 3
  let cT' := 2 * cT
  let dT' := 2 * dT + dW + 4
  refine ⟨H, cT', dT', cS', dS', fun x => ?_⟩
  let n := x.length
  let t₀ := cT * T n + dT
  let S₀ := cS * S n + dS
  obtain ⟨hh₀, hsb₀, hev₀⟩ := hdec x
  have hpres := padAtmPos_preserves M x S₀ t₀
  obtain ⟨t, ht_le, hhH, hsbH, hevH⟩ :=
    dfsSim_spec Mp hR_pos x S₀ t₀ (hpres.1.mpr hh₀) (hpres.2.1.mpr hsb₀)
  let S_hi := cS' * (T n + S n + bitWidth n) + dS'
  let W := (t₀ + 1) * (2 * Mp.prog.length + 12) + Mp.numRegs + 25
  have hS_le : max t₀ S₀ + bitWidth n + bitWidth (Mp.prog.length + 1) + Mp.constBound + 4 ≤ S_hi := by
    have h1 : t₀ ≤ cT * (T n + S n + bitWidth n) + dT := by
      dsimp [t₀]; have := Nat.mul_le_mul_left cT (by omega : T n ≤ T n + S n + bitWidth n); omega
    have h2 : S₀ ≤ cS * (T n + S n + bitWidth n) + dS := by
      dsimp [S₀]; have := Nat.mul_le_mul_left cS (by omega : S n ≤ T n + S n + bitWidth n); omega
    have hmax : max t₀ S₀ ≤ (cT + cS) * (T n + S n + bitWidth n) + (dT + dS) := by
      rw [Nat.add_mul]; exact max_le (by omega) (by omega)
    dsimp [S_hi, cS', dS']; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  have ht_exp : t ≤ 2 ^ (cT' * (T n + S n + bitWidth n) + dT') := by
    have hsucc : ∀ k : Nat, k + 1 ≤ 2 ^ k := by
      intro k; induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; omega
    have hW_le : W ≤ (t₀ + 1) * K := by
      dsimp [W, K]
      have h1 : Mp.numRegs + 25 ≤ (t₀ + 1) * (Mp.numRegs + 25) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos t₀)
      have h2 : (t₀ + 1) * (2 * Mp.prog.length + 12) + (t₀ + 1) * (Mp.numRegs + 25) =
          (t₀ + 1) * (2 * Mp.prog.length + 12 + Mp.numRegs + 25) := by ring
      omega
    have hK_lt : K < 2 ^ bitWidth K := lt_two_pow_bitWidth K
    have h2W : 2 * W ≤ 2 ^ (t₀ + bitWidth K + 2) := by
      have hmul : 2 * W ≤ 2 * (2 ^ t₀ * 2 ^ bitWidth K) :=
        Nat.mul_le_mul_left 2 (Nat.le_trans hW_le (Nat.mul_le_mul (hsucc t₀) (Nat.le_of_lt hK_lt)))
      have hpow : 2 * (2 ^ t₀ * 2 ^ bitWidth K) = 2 ^ (t₀ + bitWidth K + 1) := by
        rw [Nat.pow_add, Nat.pow_add]; ring
      exact Nat.le_trans (hmul.trans_eq hpow) (Nat.pow_le_pow_right (by omega) (by omega))
    have htot1 : 2 ^ t₀ * (2 * W) + 6 ≤ 2 ^ (2 * t₀ + bitWidth K + 4) := by
      have hm : 2 ^ t₀ * (2 * W) ≤ 2 ^ t₀ * 2 ^ (t₀ + bitWidth K + 2) := Nat.mul_le_mul_left _ h2W
      rw [← Nat.pow_add] at hm
      have hbwK : 1 ≤ bitWidth K := bitWidth_pos K
      have hpos : 8 ≤ 2 ^ (t₀ + (t₀ + bitWidth K + 2)) :=
        Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
      have hadd : 2 ^ (t₀ + (t₀ + bitWidth K + 2)) + 6 ≤ 2 ^ (t₀ + (t₀ + bitWidth K + 2) + 1) := by
        rw [Nat.pow_succ]; omega
      have hexp : t₀ + (t₀ + bitWidth K + 2) + 1 ≤ 2 * t₀ + bitWidth K + 4 := by omega
      exact Nat.le_trans (Nat.add_le_add_right hm 6)
        (Nat.le_trans hadd (Nat.pow_le_pow_right (by omega) hexp))
    have ht2 : 2 * t₀ + bitWidth K + 4 ≤ cT' * (T n + S n + bitWidth n) + dT' := by
      have h1 : t₀ ≤ cT * (T n + S n + bitWidth n) + dT := by
        dsimp [t₀]; have := Nat.mul_le_mul_left cT (by omega : T n ≤ T n + S n + bitWidth n); omega
      dsimp [cT', dT', dW]; rw [Nat.mul_assoc]; omega
    exact Nat.le_trans ht_le (Nat.le_trans htot1 (Nat.pow_le_pow_right (by omega) ht2))
  exact ⟨H.haltsIn_mono hhH ht_exp,
    spaceBoundedRun_mono hS_le (det_spaceBoundedRun_mono_time hhH hsbH ht_exp),
    (H.eval_eq_of_haltsIn hhH ht_exp).trans (hevH.trans (hpres.2.2.trans hev₀))⟩

/-- **Ruzzo (1981) Corollary: `ALOGTIME ⊆ DetL`.**
Every alternating log-time language lies in deterministic logspace (`DetL`). -/
theorem alogtime_subset_detL {L : Word → Bool} (h : InALOGTIME L) : InDetL L :=
  inDetDSPACE_mono ⟨3, 0, fun n => by omega⟩ (atisp_subset_detDSPACE h)


end PNP.Ruzzo81AtlasSimHelpers
