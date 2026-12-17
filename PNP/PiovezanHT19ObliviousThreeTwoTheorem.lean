/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import PNP.PiovezanHT19DLSAModelCore
import PNP.PiovezanHT19InitAndTaskImpossCore
import PNP.PiovezanHT19TaskImpossibilityCore

/-!
# Oblivious `(3, 2)`-DLSA Consensus Power and Task Separation (OPODIS 2019, Section 3)

Mechanization of Section 3 of:
- Felipe de Azevedo Piovezan, Vassos Hadzilacos, and Sam Toueg,
  *"On Deterministic Linearizable Set Agreement Objects"*,
  *23rd International Conference on Principles of Distributed Systems (OPODIS 2019)*,
  LIPIcs Vol. 153, Article No. 16, pp. 16:1–16:15,
  `doi:10.4230/LIPIcs.OPODIS.2019.16`.

## Contents

1. **Two-Consensus Solvability, Client Well-Formedness, and Task-to-Object Composition:**
   - `CanSolve2ConsensusFrom`, `CanSolve2Consensus`, `ClientWellFormed`, `BgaPortSafe`,
     `bga94_clientWellFormed`.
   - `ObjImplFromSATask`, `ImplValid`, `composeImplWithProto`, and `composed_solves_2consensus`:
     any `ClientWellFormed` 2-consensus protocol over `O` composed with a wait-free linearizable
     implementation of `O` from one-shot `(n, k)`-SA task copies `T` solves 2-consensus over `T`.
2. **Oblivious Notice Relation, `Observation 12`, `IsGoodObliv`, and `Lemma 14`:**
   - `NoticesOblivAfter`, `NoticesObliv`, `observation12`, `IsGoodObliv`, and
     `lemma14_obliv_good_solves_2consensus` (via `twoOpConsensusProto` and `bga94_solves_2consensus`).
3. **Three-Operation Consensus Gadget and Linearizability Classification:**
   - Shared `threeOpConsensusProto` gadget unifying `Lemma 17` and `Theorem 19` over `Option V`
     registers, `threeOpConsensusProto_bgaPortSafe`, phase invariants (`threeOpPPhase`,
     `threeOpQPhase`, `ThreeOpInv`), progress rank (`threeOpRank`), and Footnote-2
     linearizability classifier `threeOp_lin_classify` (completing `solves_2consensus`,
     `Lemmas 15–18`, `Theorems 19–22`, and sharpness controls in the follow-on module).
-/

set_option autoImplicit false

namespace PNP.PiovezanHT19ObliviousThreeTwoTheorem

open PNP.PiovezanHT19DLSAModelCore
open PNP.PiovezanHT19InitAndTaskImpossCore
open PNP.PiovezanHT19TaskImpossibilityCore

/-! ## Section 1: Two-Consensus Solvability, Client Well-Formedness, and Composition -/

section ConsensusAndComposition

/-- An object specification `O` solves 2-consensus from initialization prefix `S₀` if some
2-process protocol `P` over `O` and shared registers satisfies `P.Solves2Consensus O S₀`. -/
def CanSolve2ConsensusFrom {n : ℕ} {V : Type} (O : PortedSpec n V) (S₀ : SeqExec n V) : Prop :=
  ∃ (RegIdx RegVal : Type) (_ : DecidableEq RegIdx)
    (P : TwoProcObjProto n V RegIdx RegVal), P.Solves2Consensus O S₀

/-- An object specification `O` solves 2-consensus from an uninitialized state (`S₀ = []`). -/
def CanSolve2Consensus {n : ℕ} {V : Type} (O : PortedSpec n V) : Prop :=
  CanSolve2ConsensusFrom O []

/-- Uninitialized 2-consensus follows from any valid finite initialization prefix `S₀` via
`bga94_solves_2consensus`. -/
theorem canSolve2Consensus_of_from {n : ℕ} {V : Type} {O : PortedSpec n V}
    {S₀ : SeqExec n V} (hS₀ : validSeq O S₀) (hFrom : CanSolve2ConsensusFrom O S₀) :
    CanSolve2Consensus O := by
  rcases hFrom with ⟨RegIdx, RegVal, _, P, hP⟩
  exact ⟨BgaReg RegIdx, BgaVal V RegVal, inferInstance, bga94UninitProto S₀ P,
    bga94_solves_2consensus O hS₀ P hP⟩

/-- Client well-formedness predicate for a `TwoProcObjProto`: whenever an undecided process `pid`
in an admissible reachable configuration poses `.invObj port val`, `pid` has no pending object call
and `port` is free; whenever it poses `.waitResp`, it has an active pending object call. -/
def ClientWellFormed {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcObjProto n V RegIdx RegVal) (O : PortedSpec n V) (S₀ : SeqExec n V) : Prop :=
  ∀ inp C pid, P.ReachableAdm O S₀ inp C → P.decided (C.procState pid) = none →
    (∀ port val, P.nextAct pid (C.procState pid) = .invObj port val →
      C.pending pid = none ∧ (∀ q op, C.pending q = some op → op.2.1 ≠ port) ∧
      P.nextAct pid (P.stepFn pid (C.procState pid) none) = .waitResp) ∧
    (P.nextAct pid (C.procState pid) = .waitResp →
      ∃ id port val, C.pending pid = some (id, port, val))

/-- Port-safety discipline for an initialized protocol `P` wrapped inside `bga94UninitProto`:
`pid = 0` uses port `pi`, `pid = 1` uses port `pj ≠ pi`, and local boolean `pPend` tracks whether a
process currently awaits an object response. -/
structure BgaPortSafe {n : ℕ} {V RegIdx RegVal : Type}
    (P : TwoProcObjProto n V RegIdx RegVal) (pi pj : Fin n) where
  -- The two assigned ports are distinct.
  ports_ne : pi ≠ pj
  -- Local tracking predicate indicating whether `pid` has an in-flight object call.
  isPending : Fin 2 → P.State → Bool
  -- Initial process states have no in-flight object call.
  init_false : ∀ pid v, isPending pid (P.initState pid v) = false
  -- Invocations occur only when idle and exclusively on the process's assigned port.
  inv_safe : ∀ pid s port val, P.decided s = none → P.nextAct pid s = .invObj port val →
    isPending pid s = false ∧ port = (if pid = 0 then pi else pj) ∧
    P.nextAct pid (P.stepFn pid s none) = .waitResp
  -- Wait actions occur only when an invocation is in flight.
  wait_safe : ∀ pid s, P.decided s = none → P.nextAct pid s = .waitResp →
    isPending pid s = true
  -- `stepFn` updates `isPending` accurately across all non-decided transitions.
  step_pending : ∀ pid s res, P.decided s = none →
    match P.nextAct pid s with
    | .invObj _ _ => isPending pid (P.stepFn pid s none) = true
    | .waitResp => isPending pid (P.stepFn pid s res) = false
    | .writeReg _ _ | .readReg _ | .decide _ | .halted =>
      isPending pid (P.stepFn pid s res) = isPending pid s

private def bgaWFInv {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {S₀ : SeqExec n V} {P : TwoProcObjProto n V RegIdx RegVal} {pi pj : Fin n}
    (hsafe : BgaPortSafe P pi pj) (C : TwoProcObjConfig (bga94UninitProto S₀ P)) : Prop :=
  (C.regs .regA = .flag false →
    (match C.procState 1 with
    | .qWriteRq _ | .qWriteB _ | .qReadA _ | .decided _ => C.pending 1 = none
    | _ => False) ∧
    match C.procState 0 with
    | .pWriteRp _ | .pInitInv _ _ => C.pending 0 = none
    | .pInitWait _ _ => ∃ id pt v, C.pending 0 = some (id, pt, v)
    | _ => False) ∧
  (C.regs .regA = .flag true →
    (match C.procState 0 with
    | .pReadB _ | .pReadRq _ | .decided _ => C.pending 0 = none
    | .runP s =>
      (C.pending 0 = none ↔ hsafe.isPending 0 s = false) ∧
      (∀ op, C.pending 0 = some op → op.2.1 = pi)
    | _ => False) ∧
    (match C.procState 1 with
    | .qWriteRq _ | .qWriteB _ | .qReadA _ | .qReadRp _ | .decided _ => C.pending 1 = none
    | .runP s =>
      (C.pending 1 = none ↔ hsafe.isPending 1 s = false) ∧
      (∀ op, C.pending 1 = some op → op.2.1 = pj)
    | _ => False)) ∧
  (C.regs .regA = .flag false ∨ C.regs .regA = .flag true)

private theorem bgaWFInv_of_reachable {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {O : PortedSpec n V} {S₀ : SeqExec n V} {P : TwoProcObjProto n V RegIdx RegVal}
    {pi pj : Fin n} (hsafe : BgaPortSafe P pi pj) {inp : Fin 2 → V}
    {C : TwoProcObjConfig (bga94UninitProto S₀ P)}
    (hC : (bga94UninitProto S₀ P).ReachableAdm O [] inp C) :
    bgaWFInv (S₀ := S₀) hsafe C := by
  induction hC with
  | init =>
    refine ⟨fun _ => ⟨rfl, rfl⟩,
      fun h => by simp [TwoProcObjProto.initConfig, bga94UninitProto, bgaInitReg] at h,
      Or.inl rfl⟩
  | @step C e _ hen ih =>
    rcases e with ⟨pid, respOpt⟩
    rcases ih with ⟨hFalse, hTrue, hFlag⟩
    by_cases hdec : (bga94UninitProto S₀ P).decided (C.procState pid) = none
    · by_cases hpid : pid = 0
      · subst hpid
        cases hs0 : C.procState 0 with
        | pWriteRp vp =>
          have hA : C.regs .regA = .flag false := by
            rcases hFlag with h | h
            · exact h
            · have := (hTrue h).1; rw [hs0] at this; exact False.elim this
          have hF := hFalse hA; rw [hs0] at hF
          simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
            hs0] at hen
          subst hen
          refine ⟨fun _ => ⟨?_, ?_⟩, fun h => (by
            simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0, hA] at h),
            Or.inl (by simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0, hA])⟩
          · rw [(bga94UninitProto S₀ P).step_procState_ne C (0, none) (by simp)]
            simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0]
            exact hF.1
          · simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn, hs0,
              Function.update_self]
            exact hF.2
        | pInitInv vp rem =>
          have hA : C.regs .regA = .flag false := by
            rcases hFlag with h | h
            · exact h
            · have := (hTrue h).1; rw [hs0] at this; exact False.elim this
          have hF := hFalse hA; rw [hs0] at hF
          cases rem with
          | nil =>
            simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
              hs0] at hen
            subst hen
            have hA' : ((bga94UninitProto S₀ P).step C (0, none)).regs .regA = .flag true := by
              simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0,
                Function.update_self]
            refine ⟨fun h => (by rw [hA'] at h; cases h), fun _ => ⟨?_, ?_⟩, Or.inr hA'⟩
            · simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn, hs0,
                Function.update_self]
              exact hF.2
            · rw [(bga94UninitProto S₀ P).step_procState_ne C (0, none) (by simp)]
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0]
              cases h1 : C.procState 1 <;> rw [h1] at hF <;> first | exact False.elim hF.1 | exact hF.1
          | cons hd tl =>
            rcases hd with ⟨pt, v, u⟩
            simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
              hs0] at hen
            rcases hen with ⟨rfl, _, _⟩
            have hA' : ((bga94UninitProto S₀ P).step C (0, none)).regs .regA = .flag false := by
              simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0, hA]
            refine ⟨fun _ => ⟨?_, ?_⟩, fun h => (by rw [hA'] at h; cases h), Or.inl hA'⟩
            · rw [(bga94UninitProto S₀ P).step_procState_ne C (0, none) (by simp)]
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0,
                Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
              exact hF.1
            · simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn, hs0,
                Function.update_self]
        | pInitWait vp rem =>
          have hA : C.regs .regA = .flag false := by
            rcases hFlag with h | h
            · exact h
            · have := (hTrue h).1; rw [hs0] at this; exact False.elim this
          have hF := hFalse hA; rw [hs0] at hF
          simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
            hs0] at hen
          rcases hen with ⟨⟨id, pt, v, u, hpend, rfl⟩, _⟩
          have hA' : ((bga94UninitProto S₀ P).step C (0, some u)).regs .regA = .flag false := by
            simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0, hpend, hA]
          refine ⟨fun _ => ⟨?_, ?_⟩, fun h => (by rw [hA'] at h; cases h), Or.inl hA'⟩
          · rw [(bga94UninitProto S₀ P).step_procState_ne C (0, some u) (by simp)]
            simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0, hpend,
              Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
            exact hF.1
          · simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn, hs0,
              hpend, Function.update_self]
        | pReadB vp =>
          have hA : C.regs .regA = .flag true := by
            rcases hFlag with h | h
            · have := (hFalse h).2; rw [hs0] at this; exact False.elim this
            · exact h
          have hT := hTrue hA; rw [hs0] at hT
          simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
            hs0] at hen
          subst hen
          have hA' : ((bga94UninitProto S₀ P).step C (0, none)).regs .regA = .flag true := by
            simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0, hA]
          refine ⟨fun h => (by rw [hA'] at h; cases h), fun _ => ⟨?_, ?_⟩, Or.inr hA'⟩
          · simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
              hs0, Function.update_self]
            cases C.regs .regB with
            | flag b =>
              cases b
              · simp [hT.1]
              · simp [hT.1]
            | optV _ | inner _ => simp [hT.1]
          · rw [(bga94UninitProto S₀ P).step_procState_ne C (0, none) (by simp)]
            simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0]
            exact hT.2
        | pReadRq vp =>
          have hA : C.regs .regA = .flag true := by
            rcases hFlag with h | h
            · have := (hFalse h).2; rw [hs0] at this; exact False.elim this
            · exact h
          have hT := hTrue hA; rw [hs0] at hT
          simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
            hs0] at hen
          subst hen
          have hA' : ((bga94UninitProto S₀ P).step C (0, none)).regs .regA = .flag true := by
            simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0, hA]
          refine ⟨fun h => (by rw [hA'] at h; cases h), fun _ => ⟨?_, ?_⟩, Or.inr hA'⟩
          · simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
              hs0, Function.update_self]
            cases C.regs .rq with
            | optV ov => cases ov <;> simp [hsafe.init_false, hT.1]
            | flag _ | inner _ => simp [hT.1]
          · rw [(bga94UninitProto S₀ P).step_procState_ne C (0, none) (by simp)]
            simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0]
            exact hT.2
        | runP s =>
          have hA : C.regs .regA = .flag true := by
            rcases hFlag with h | h
            · have := (hFalse h).2; rw [hs0] at this; exact False.elim this
            · exact h
          have hT := hTrue hA; rw [hs0] at hT
          simp only [bga94UninitProto, bgaDecided, hs0] at hdec
          have hStepP := hsafe.step_pending 0 s
          have hA' : ((bga94UninitProto S₀ P).step C (0, respOpt)).regs .regA = .flag true := by
            simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0, hdec]
            cases P.nextAct 0 s with
            | writeReg r rv =>
              simp [hA]
            | readReg _ | invObj _ _ | decide _ | halted => exact hA
            | waitResp => cases C.pending 0 <;> cases respOpt <;> exact hA
          have h1Keep :
              ((bga94UninitProto S₀ P).step C (0, respOpt)).procState 1 = C.procState 1 ∧
              ((bga94UninitProto S₀ P).step C (0, respOpt)).pending 1 = C.pending 1 := by
            refine ⟨(bga94UninitProto S₀ P).step_procState_ne C (0, respOpt) (by simp), ?_⟩
            simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0, hdec]
            cases P.nextAct 0 s with
            | writeReg _ _ | readReg _ | decide _ | halted => rfl
            | invObj _ _ | waitResp =>
              cases C.pending 0 <;> cases respOpt <;> simp
          refine ⟨fun h => (by rw [hA'] at h; cases h), fun _ => ⟨?_, ?_⟩, Or.inr hA'⟩
          · cases hact : P.nextAct 0 s with
            | writeReg r rv =>
              have hsp := hStepP none hdec; rw [hact] at hsp; dsimp only at hsp
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
                hs0, hdec, hact, Function.update_self]
              simpa [hsp] using hT.1
            | readReg r =>
              cases hreg : C.regs (.inner r) with
              | inner rv =>
                have hsp := hStepP (some (.inl rv)) hdec; rw [hact] at hsp; dsimp only at hsp
                simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct,
                  bgaStepFn, hs0, hdec, hact, hreg, Function.update_self]
                simpa [hsp] using hT.1
              | optV _ | flag _ =>
                have hsp := hStepP none hdec; rw [hact] at hsp; dsimp only at hsp
                simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct,
                  bgaStepFn, hs0, hdec, hact, hreg, Function.update_self]
                simpa [hsp] using hT.1
            | invObj pt val =>
              have hinv := hsafe.inv_safe 0 s pt val hdec hact
              have hsp := hStepP none hdec; rw [hact] at hsp; dsimp only at hsp
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
                hs0, hdec, hact, Function.update_self]
              refine ⟨by simp [hsp], fun op hop => ?_⟩
              injection hop with hop'; subst hop'
              exact hinv.2.1
            | waitResp =>
              simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
                hs0, hdec, hact] at hen
              rcases hen with ⟨⟨id, pt, val, u, hp, rfl⟩, _⟩
              have hsp := hStepP (some (.inr u)) hdec; rw [hact] at hsp; dsimp only at hsp
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
                hs0, hdec, hact, hp, Function.update_self]
              refine ⟨by simp [hsp], fun op hop => by cases hop⟩
            | decide v =>
              have hsp := hStepP none hdec; rw [hact] at hsp; dsimp only at hsp
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
                hs0, hdec, hact, Function.update_self]
              simpa [hsp] using hT.1
            | halted =>
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs0, hdec,
                hact]
              exact hT.1
          · rw [h1Keep.1, h1Keep.2]; exact hT.2
        | decided _ =>
          simp [bga94UninitProto, bgaDecided, hs0] at hdec
        | qWriteRq _ | qWriteB _ | qReadA _ | qReadRp _ =>
          rcases hFlag with h | h
          · have := (hFalse h).2; rw [hs0] at this; exact False.elim this
          · have := (hTrue h).1; rw [hs0] at this; exact False.elim this
      · have hpid1 : pid = 1 := Fin.ext (by omega)
        subst hpid1
        cases hs1 : C.procState 1 with
        | qWriteRq vq =>
          rcases hFlag with hA | hA
          · have hF := hFalse hA; rw [hs1] at hF
            simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
              hs1] at hen
            subst hen
            have hA' : ((bga94UninitProto S₀ P).step C (1, none)).regs .regA = .flag false := by
              simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1, hA]
            refine ⟨fun _ => ⟨?_, ?_⟩, fun h => (by rw [hA'] at h; cases h), Or.inl hA'⟩
            · simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn, hs1,
                Function.update_self, hF.1]
            · rw [(bga94UninitProto S₀ P).step_procState_ne C (1, none) (by simp)]
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1]
              exact hF.2
          · have hT := hTrue hA; rw [hs1] at hT
            simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
              hs1] at hen
            subst hen
            have hA' : ((bga94UninitProto S₀ P).step C (1, none)).regs .regA = .flag true := by
              simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1, hA]
            refine ⟨fun h => (by rw [hA'] at h; cases h), fun _ => ⟨?_, ?_⟩, Or.inr hA'⟩
            · rw [(bga94UninitProto S₀ P).step_procState_ne C (1, none) (by simp)]
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1]
              exact hT.1
            · simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn, hs1,
                Function.update_self, hT.2]
        | qWriteB vq =>
          rcases hFlag with hA | hA
          · have hF := hFalse hA; rw [hs1] at hF
            simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
              hs1] at hen
            subst hen
            have hA' : ((bga94UninitProto S₀ P).step C (1, none)).regs .regA = .flag false := by
              simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1, hA]
            refine ⟨fun _ => ⟨?_, ?_⟩, fun h => (by rw [hA'] at h; cases h), Or.inl hA'⟩
            · simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn, hs1,
                Function.update_self, hF.1]
            · rw [(bga94UninitProto S₀ P).step_procState_ne C (1, none) (by simp)]
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1]
              exact hF.2
          · have hT := hTrue hA; rw [hs1] at hT
            simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
              hs1] at hen
            subst hen
            have hA' : ((bga94UninitProto S₀ P).step C (1, none)).regs .regA = .flag true := by
              simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1, hA]
            refine ⟨fun h => (by rw [hA'] at h; cases h), fun _ => ⟨?_, ?_⟩, Or.inr hA'⟩
            · rw [(bga94UninitProto S₀ P).step_procState_ne C (1, none) (by simp)]
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1]
              exact hT.1
            · simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn, hs1,
                Function.update_self, hT.2]
        | qReadA vq =>
          rcases hFlag with hA | hA
          · have hF := hFalse hA; rw [hs1] at hF
            simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
              hs1] at hen
            subst hen
            have hA' : ((bga94UninitProto S₀ P).step C (1, none)).regs .regA = .flag false := by
              simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1, hA]
            refine ⟨fun _ => ⟨?_, ?_⟩, fun h => (by rw [hA'] at h; cases h), Or.inl hA'⟩
            · simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn, hs1,
                hA, Function.update_self, hF.1]
            · rw [(bga94UninitProto S₀ P).step_procState_ne C (1, none) (by simp)]
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1]
              exact hF.2
          · have hT := hTrue hA; rw [hs1] at hT
            simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
              hs1] at hen
            subst hen
            have hA' : ((bga94UninitProto S₀ P).step C (1, none)).regs .regA = .flag true := by
              simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1, hA]
            refine ⟨fun h => (by rw [hA'] at h; cases h), fun _ => ⟨?_, ?_⟩, Or.inr hA'⟩
            · rw [(bga94UninitProto S₀ P).step_procState_ne C (1, none) (by simp)]
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1]
              exact hT.1
            · simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn, hs1,
                hA, Function.update_self, hT.2]
        | qReadRp vq =>
          have hA : C.regs .regA = .flag true := by
            rcases hFlag with h | h
            · have := (hFalse h).1; rw [hs1] at this; exact False.elim this
            · exact h
          have hT := hTrue hA; rw [hs1] at hT
          simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
            hs1] at hen
          subst hen
          have hA' : ((bga94UninitProto S₀ P).step C (1, none)).regs .regA = .flag true := by
            simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1, hA]
          refine ⟨fun h => (by rw [hA'] at h; cases h), fun _ => ⟨?_, ?_⟩, Or.inr hA'⟩
          · rw [(bga94UninitProto S₀ P).step_procState_ne C (1, none) (by simp)]
            simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1]
            exact hT.1
          · simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
              hs1, Function.update_self]
            cases C.regs .rp with
            | optV ov =>
              cases ov
              · simp [hT.2]
              · simp [hsafe.init_false, hT.2]
            | flag _ | inner _ => simp [hT.2]
        | runP s =>
          have hA : C.regs .regA = .flag true := by
            rcases hFlag with h | h
            · have := (hFalse h).1; rw [hs1] at this; exact False.elim this
            · exact h
          have hT := hTrue hA; rw [hs1] at hT
          simp only [bga94UninitProto, bgaDecided, hs1] at hdec
          have hStepP := hsafe.step_pending 1 s
          have hA' : ((bga94UninitProto S₀ P).step C (1, respOpt)).regs .regA = .flag true := by
            simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1, hdec]
            cases P.nextAct 1 s with
            | writeReg r rv =>
              simp [hA]
            | readReg _ | invObj _ _ | decide _ | halted => exact hA
            | waitResp => cases C.pending 1 <;> cases respOpt <;> exact hA
          have h0Keep :
              ((bga94UninitProto S₀ P).step C (1, respOpt)).procState 0 = C.procState 0 ∧
              ((bga94UninitProto S₀ P).step C (1, respOpt)).pending 0 = C.pending 0 := by
            refine ⟨(bga94UninitProto S₀ P).step_procState_ne C (1, respOpt) (by simp), ?_⟩
            simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1, hdec]
            cases P.nextAct 1 s with
            | writeReg _ _ | readReg _ | decide _ | halted => rfl
            | invObj _ _ | waitResp =>
              cases C.pending 1 <;> cases respOpt <;> simp
          refine ⟨fun h => (by rw [hA'] at h; cases h), fun _ => ⟨?_, ?_⟩, Or.inr hA'⟩
          · rw [h0Keep.1, h0Keep.2]; exact hT.1
          · cases hact : P.nextAct 1 s with
            | writeReg r rv =>
              have hsp := hStepP none hdec; rw [hact] at hsp; dsimp only at hsp
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
                hs1, hdec, hact, Function.update_self]
              simpa [hsp] using hT.2
            | readReg r =>
              cases hreg : C.regs (.inner r) with
              | inner rv =>
                have hsp := hStepP (some (.inl rv)) hdec; rw [hact] at hsp; dsimp only at hsp
                simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct,
                  bgaStepFn, hs1, hdec, hact, hreg, Function.update_self]
                simpa [hsp] using hT.2
              | optV _ | flag _ =>
                have hsp := hStepP none hdec; rw [hact] at hsp; dsimp only at hsp
                simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct,
                  bgaStepFn, hs1, hdec, hact, hreg, Function.update_self]
                simpa [hsp] using hT.2
            | invObj pt val =>
              have hinv := hsafe.inv_safe 1 s pt val hdec hact
              have hsp := hStepP none hdec; rw [hact] at hsp; dsimp only at hsp
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
                hs1, hdec, hact, Function.update_self]
              refine ⟨by simp [hsp], fun op hop => ?_⟩
              injection hop with hop'; subst hop'
              exact hinv.2.1
            | waitResp =>
              simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
                hs1, hdec, hact] at hen
              rcases hen with ⟨⟨id, pt, val, u, hp, rfl⟩, _⟩
              have hsp := hStepP (some (.inr u)) hdec; rw [hact] at hsp; dsimp only at hsp
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
                hs1, hdec, hact, hp, Function.update_self]
              refine ⟨by simp [hsp], fun op hop => by cases hop⟩
            | decide v =>
              have hsp := hStepP none hdec; rw [hact] at hsp; dsimp only at hsp
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
                hs1, hdec, hact, Function.update_self]
              simpa [hsp] using hT.2
            | halted =>
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs1, hdec,
                hact]
              exact hT.2
        | decided _ =>
          simp [bga94UninitProto, bgaDecided, hs1] at hdec
        | pWriteRp _ | pInitInv _ _ | pInitWait _ _ | pReadB _ | pReadRq _ =>
          rcases hFlag with hA | hA
          · have := (hFalse hA).1; rw [hs1] at this; exact False.elim this
          · have := (hTrue hA).2; rw [hs1] at this; exact False.elim this
    · cases hd : (bga94UninitProto S₀ P).decided (C.procState pid) with
      | none => exact False.elim (hdec hd)
      | some _ =>
        have hnoop : (bga94UninitProto S₀ P).step C (pid, respOpt) = C := by
          simp [TwoProcObjProto.step, hd]
        rw [hnoop]; exact ⟨hFalse, hTrue, hFlag⟩

/-- Any `BgaPortSafe` protocol `P` wrapped inside `bga94UninitProto S₀ P` yields a
`ClientWellFormed` uninitialized 2-process protocol. -/
theorem bga94_clientWellFormed {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (O : PortedSpec n V) (S₀ : SeqExec n V) (P : TwoProcObjProto n V RegIdx RegVal)
    {pi pj : Fin n} (hsafe : BgaPortSafe P pi pj) :
    ClientWellFormed (bga94UninitProto S₀ P) O [] := by
  intro inp C pid hC hnd
  have hwf := bgaWFInv_of_reachable hsafe hC
  rcases hwf with ⟨hFalse, hTrue, hFlag⟩
  by_cases hp : pid = 0
  · subst hp
    refine ⟨fun port val hact => ?_, fun hact => ?_⟩
    · cases hs0 : C.procState 0 with
      | pInitInv vp rem =>
        cases rem with
        | nil => simp [bga94UninitProto, bgaNextAct, hs0] at hact
        | cons _ _ =>
          have hA : C.regs .regA = .flag false := by
            rcases hFlag with h | h
            · exact h
            · have := (hTrue h).1; rw [hs0] at this; exact False.elim this
          have hF := hFalse hA; rw [hs0] at hF
          refine ⟨hF.2, fun q op hop => ?_, rfl⟩
          by_cases hq : q = 0
          · subst hq; rw [hF.2] at hop; cases hop
          · have hq1 : q = 1 := Fin.ext (by omega)
            subst hq1
            cases hs1 : C.procState 1 <;> rw [hs1] at hF <;>
              first | exact False.elim hF.1 | (rw [hF.1] at hop; cases hop)
      | runP s =>
        have hA : C.regs .regA = .flag true := by
          rcases hFlag with h | h
          · have := (hFalse h).2; rw [hs0] at this; exact False.elim this
          · exact h
        have hT := hTrue hA; rw [hs0] at hT
        simp only [bga94UninitProto, bgaDecided, hs0] at hnd
        simp only [bga94UninitProto, bgaNextAct, hs0] at hact
        cases hna : P.nextAct 0 s with
        | invObj pt val' =>
          rw [hna] at hact
          injection hact with hpt _
          subst hpt
          have hinv := hsafe.inv_safe 0 s pt val' hnd hna
          have hp0 : C.pending 0 = none := hT.1.1.2 hinv.1
          refine ⟨hp0, fun q op hop => ?_, ?_⟩
          · by_cases hq : q = 0
            · subst hq; rw [hp0] at hop; cases hop
            · have hq1 : q = 1 := Fin.ext (by omega)
              subst hq1
              rcases hT with ⟨_, h1⟩
              cases hs1 : C.procState 1 <;> rw [hs1] at h1
              · exact False.elim h1
              · exact False.elim h1
              · exact False.elim h1
              · exact False.elim h1
              · exact False.elim h1
              · rw [h1] at hop; cases hop
              · rw [h1] at hop; cases hop
              · rw [h1] at hop; cases hop
              · rw [h1] at hop; cases hop
              · have h1p := h1.2 op hop
                have hpt0 : pt = pi := hinv.2.1
                rw [h1p, hpt0]; exact hsafe.ports_ne.symm
              · rw [h1] at hop; cases hop
          · simp [bga94UninitProto, bgaNextAct, bgaStepFn, hinv.2.2]
        | writeReg _ _ | readReg _ | waitResp | decide _ | halted =>
          rw [hna] at hact; cases hact
      | pWriteRp _ | pInitWait _ _ | pReadB _ | pReadRq _ | qWriteRq _ | qWriteB _
      | qReadA _ | qReadRp _ | decided _ =>
        simp [bga94UninitProto, bgaNextAct, hs0] at hact
    · cases hs0 : C.procState 0 with
      | pInitWait vp rem =>
        have hA : C.regs .regA = .flag false := by
          rcases hFlag with h | h
          · exact h
          · have := (hTrue h).1; rw [hs0] at this; exact False.elim this
        have hF := hFalse hA; rw [hs0] at hF
        exact hF.2
      | runP s =>
        have hA : C.regs .regA = .flag true := by
          rcases hFlag with h | h
          · have := (hFalse h).2; rw [hs0] at this; exact False.elim this
          · exact h
        have hT := hTrue hA; rw [hs0] at hT
        simp only [bga94UninitProto, bgaDecided, hs0] at hnd
        simp only [bga94UninitProto, bgaNextAct, hs0] at hact
        cases hna : P.nextAct 0 s <;> rw [hna] at hact <;> try (cases hact)
        have hw := hsafe.wait_safe 0 s hnd hna
        cases hp0 : C.pending 0 with
        | none => have := hT.1.1.1 hp0; rw [hw] at this; cases this
        | some op => exact ⟨op.1, op.2.1, op.2.2, rfl⟩
      | pInitInv _ rem =>
        cases rem <;> simp [bga94UninitProto, bgaNextAct, hs0] at hact
      | pWriteRp _ | pReadB _ | pReadRq _ | qWriteRq _ | qWriteB _
      | qReadA _ | qReadRp _ | decided _ =>
        simp [bga94UninitProto, bgaNextAct, hs0] at hact
  · have hp1 : pid = 1 := Fin.ext (by omega)
    subst hp1
    refine ⟨fun port val hact => ?_, fun hact => ?_⟩
    · cases hs1 : C.procState 1 with
      | runP s =>
        have hA : C.regs .regA = .flag true := by
          rcases hFlag with h | h
          · have := (hFalse h).1; rw [hs1] at this; exact False.elim this
          · exact h
        have hT := hTrue hA; rw [hs1] at hT
        simp only [bga94UninitProto, bgaDecided, hs1] at hnd
        simp only [bga94UninitProto, bgaNextAct, hs1] at hact
        cases hna : P.nextAct 1 s with
        | invObj pt val' =>
          rw [hna] at hact
          injection hact with hpt _
          subst hpt
          have hinv := hsafe.inv_safe 1 s pt val' hnd hna
          have hp1e : C.pending 1 = none := hT.2.1.2 hinv.1
          refine ⟨hp1e, fun q op hop => ?_, ?_⟩
          · by_cases hq : q = 1
            · subst hq; rw [hp1e] at hop; cases hop
            · have hq0 : q = 0 := Fin.ext (by omega)
              subst hq0
              rcases hT with ⟨h0, _⟩
              cases hs0 : C.procState 0 <;> rw [hs0] at h0
              · exact False.elim h0
              · exact False.elim h0
              · exact False.elim h0
              · rw [h0] at hop; cases hop
              · rw [h0] at hop; cases hop
              · exact False.elim h0
              · exact False.elim h0
              · exact False.elim h0
              · exact False.elim h0
              · have h0p := h0.2 op hop
                have hpt1 : pt = pj := hinv.2.1
                rw [h0p, hpt1]; exact hsafe.ports_ne
              · rw [h0] at hop; cases hop
          · simp [bga94UninitProto, bgaNextAct, bgaStepFn, hinv.2.2]
        | writeReg _ _ | readReg _ | waitResp | decide _ | halted =>
          rw [hna] at hact; cases hact
      | pWriteRp _ | pInitInv _ _ | pInitWait _ _ | pReadB _ | pReadRq _ =>
        rcases hFlag with hA | hA
        · have := (hFalse hA).1; rw [hs1] at this; exact False.elim this
        · have := (hTrue hA).2; rw [hs1] at this; exact False.elim this
      | qWriteRq _ | qWriteB _ | qReadA _ | qReadRp _ | decided _ =>
        simp [bga94UninitProto, bgaNextAct, hs1] at hact
    · cases hs1 : C.procState 1 with
      | runP s =>
        have hA : C.regs .regA = .flag true := by
          rcases hFlag with h | h
          · have := (hFalse h).1; rw [hs1] at this; exact False.elim this
          · exact h
        have hT := hTrue hA; rw [hs1] at hT
        simp only [bga94UninitProto, bgaDecided, hs1] at hnd
        simp only [bga94UninitProto, bgaNextAct, hs1] at hact
        cases hna : P.nextAct 1 s <;> rw [hna] at hact <;> try (cases hact)
        have hw := hsafe.wait_safe 1 s hnd hna
        cases hp1e : C.pending 1 with
        | none => have := hT.2.1.1 hp1e; rw [hw] at this; cases this
        | some op => exact ⟨op.1, op.2.1, op.2.2, rfl⟩
      | pWriteRp _ | pInitInv _ _ | pInitWait _ _ | pReadB _ | pReadRq _ =>
        rcases hFlag with hA | hA
        · have := (hFalse hA).1; rw [hs1] at this; exact False.elim this
        · have := (hTrue hA).2; rw [hs1] at this; exact False.elim this
      | qWriteRq _ | qWriteB _ | qReadA _ | qReadRp _ | decided _ =>
        simp [bga94UninitProto, bgaNextAct, hs1] at hact

private theorem fin2_cases (pid : Fin 2) : pid = 0 ∨ pid = 1 := by
  rcases pid with ⟨i, hi⟩
  match i with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private def twoOpIsPending {V : Type} : Fin 2 → TwoOpState V → Bool
  | 0, .pWait _ => true
  | 1, .qWait _ => true
  | _, _ => false

private theorem twoOp_isPending_step_pWait {n : ℕ} {V : Type} [DecidableEq V]
    (pi pj : Fin n) (a a0 b b0 : V) (pid pid' : Fin 2) (vp : V)
    (res : Option (Sum (Option V) V)) :
    twoOpIsPending pid' ((twoOpConsensusProto pi pj a a0 b b0).stepFn pid (.pWait vp) res) =
      false := by
  rcases fin2_cases pid' with rfl | rfl <;> rcases res with _ | (_ | _)
  · rfl
  · rename_i ov; cases ov <;> rfl
  · rename_i u
    change twoOpIsPending 0 (if u = a0 then .pReadOwn vp else .pReadOther vp) = false
    by_cases hu : u = a0 <;> simp [hu, twoOpIsPending]
  · rfl
  · rename_i ov; cases ov <;> rfl
  · rename_i u
    change twoOpIsPending 1 (if u = a0 then .pReadOwn vp else .pReadOther vp) = false
    by_cases hu : u = a0 <;> simp [hu, twoOpIsPending]

private theorem twoOp_isPending_step_qWait {n : ℕ} {V : Type} [DecidableEq V]
    (pi pj : Fin n) (a a0 b b0 : V) (pid pid' : Fin 2) (vq : V)
    (res : Option (Sum (Option V) V)) :
    twoOpIsPending pid' ((twoOpConsensusProto pi pj a a0 b b0).stepFn pid (.qWait vq) res) =
      false := by
  rcases fin2_cases pid' with rfl | rfl <;> rcases res with _ | (_ | _)
  · rfl
  · rename_i ov; cases ov <;> rfl
  · rename_i u
    change twoOpIsPending 0 (if u = b0 then .qReadOwn vq else .qReadOther vq) = false
    by_cases hu : u = b0 <;> simp [hu, twoOpIsPending]
  · rfl
  · rename_i ov; cases ov <;> rfl
  · rename_i u
    change twoOpIsPending 1 (if u = b0 then .qReadOwn vq else .qReadOther vq) = false
    by_cases hu : u = b0 <;> simp [hu, twoOpIsPending]

/-- `twoOpConsensusProto` satisfies `BgaPortSafe` on its assigned distinct ports `pi ≠ pj`. -/
def twoOpConsensusProto_bgaPortSafe {n : ℕ} {V : Type} [DecidableEq V]
    {pi pj : Fin n} (hne : pi ≠ pj) (a a0 b b0 : V) :
    BgaPortSafe (twoOpConsensusProto pi pj a a0 b b0) pi pj where
  ports_ne := hne
  isPending := twoOpIsPending
  init_false pid v := by
    rcases fin2_cases pid with rfl | rfl <;> rfl
  inv_safe pid st port val _ hact := by
    rcases fin2_cases pid with rfl | rfl
    · cases st with
      | pInv _ =>
        change TwoProcObjAct.invObj pi a = .invObj port val at hact
        injection hact with hpt _; subst hpt
        exact ⟨rfl, rfl, rfl⟩
      | pWrite _ | pWait _ | pReadOwn _ | pReadOther _
      | qWrite _ | qInv _ | qWait _ | qReadOwn _ | qReadOther _ | decided _ => cases hact
    · cases st with
      | qInv _ =>
        change TwoProcObjAct.invObj pj b = .invObj port val at hact
        injection hact with hpt _; subst hpt
        exact ⟨rfl, rfl, rfl⟩
      | pWrite _ | pInv _ | pWait _ | pReadOwn _ | pReadOther _
      | qWrite _ | qWait _ | qReadOwn _ | qReadOther _ | decided _ => cases hact
  wait_safe pid st _ hact := by
    rcases fin2_cases pid with rfl | rfl
    · cases st with
      | pWait _ => rfl
      | pWrite _ | pInv _ | pReadOwn _ | pReadOther _
      | qWrite _ | qInv _ | qWait _ | qReadOwn _ | qReadOther _ | decided _ => cases hact
    · cases st with
      | qWait _ => rfl
      | pWrite _ | pInv _ | pWait _ | pReadOwn _ | pReadOther _
      | qWrite _ | qInv _ | qReadOwn _ | qReadOther _ | decided _ => cases hact
  step_pending pid st res _ := by
    rcases fin2_cases pid with rfl | rfl
    · cases st with
      | pWait vp => exact twoOp_isPending_step_pWait pi pj a a0 b b0 0 0 vp res
      | qWait vq => exact twoOp_isPending_step_qWait pi pj a a0 b b0 0 0 vq res
      | pWrite _ | pInv _ | qWrite _ | qInv _ | decided _ => rfl
      | pReadOwn _ | pReadOther _ | qReadOwn _ | qReadOther _ =>
        rcases res with _ | (ov | _)
        · rfl
        · cases ov <;> rfl
        · rfl
    · cases st with
      | pWait vp => exact twoOp_isPending_step_pWait pi pj a a0 b b0 1 1 vp res
      | qWait vq => exact twoOp_isPending_step_qWait pi pj a a0 b b0 1 1 vq res
      | pWrite _ | pInv _ | qWrite _ | qInv _ | decided _ => rfl
      | pReadOwn _ | pReadOther _ | qReadOwn _ | qReadOther _ =>
        rcases res with _ | (ov | _)
        · rfl
        · cases ov <;> rfl
        · rfl

/-- A 2-process wait-free linearizable implementation of an `n`-ported object `O` over domain `V`
using shared atomic registers and copies (`TaskCopy`) of a one-shot `(n, k)`-SA task `T`. -/
structure ObjImplFromSATask {n : ℕ} {V : Type} (O T : PortedSpec n V) where
  -- Identifier type for one-shot `(n, k)`-SA task copies.
  TaskCopy : Type
  -- Decidable equality on task-copy identifiers.
  [decTaskCopy : DecidableEq TaskCopy]
  -- Shared register index type.
  RegIdx : Type
  -- Decidable equality on register indices.
  [decRegIdx : DecidableEq RegIdx]
  -- Shared register value type.
  RegVal : Type
  -- Fixed distinct task ports assigned to the two processes.
  portOf : Fin 2 → Fin n
  -- The two assigned task ports are distinct.
  portOf_inj : portOf 0 ≠ portOf 1
  -- Per-process persistent implementation state across object calls.
  ProcState : Type
  -- Initial shared register state.
  initReg : RegIdx → RegVal
  -- Initial persistent local state for each process.
  initProc : Fin 2 → ProcState
  -- Enter `ProposeSA(port, val)` on `O` for process `pid`.
  beginCall : Fin 2 → ProcState → Fin n → V → ProcState
  -- Returns `some u` once the current `ProposeSA` call has produced response `u`, else `none`.
  callResult : ProcState → Option V
  -- Next atomic task/register action executed inside an active `ProposeSA` call.
  nextAct : Fin 2 → ProcState → TwoProcTaskAct TaskCopy V RegIdx RegVal
  -- Local state transition for `Impl`.
  stepFn : Fin 2 → ProcState → Option (Sum RegVal V) → ProcState

attribute [instance] ObjImplFromSATask.decTaskCopy ObjImplFromSATask.decRegIdx

/-- Global configuration of a 2-process object implementation `Impl` driven by well-formed
sequential calls on each port of `O`. -/
structure ImplConfig {n : ℕ} {V : Type} {O T : PortedSpec n V}
    (Impl : ObjImplFromSATask O T) where
  -- Shared atomic registers of `Impl`.
  regs : Impl.RegIdx → Impl.RegVal
  -- Per-process persistent local state.
  procState : Fin 2 → Impl.ProcState
  -- Active call `(opId, port, val)` on `O` for each process, if any.
  activeCall : Fin 2 → Option (ℕ × Fin n × V)
  -- Next fresh invocation ID on `O`.
  objNextId : ℕ
  -- Chronological concurrent history on `O`.
  objHist : List (ObjEvent n V)
  -- Active pending one-shot task invocation per process.
  taskPending : Fin 2 → Option (ℕ × Impl.TaskCopy × V)
  -- Per-process per-copy one-shot guard on `T`.
  taskCalled : Fin 2 → Impl.TaskCopy → Bool
  -- Next fresh invocation ID on task copies.
  taskNextId : ℕ
  -- Chronological history per copy of `T`.
  taskHist : Impl.TaskCopy → List (ObjEvent n V)

/-- Moves of a universal well-formed 2-process driver over `Impl`. -/
inductive ImplMove (n : ℕ) (V : Type) where
  | invoke (pid : Fin 2) (port : Fin n) (val : V)
  | taskStep (pid : Fin 2) (respOpt : Option V)
  | finish (pid : Fin 2)

/-- Initial universal configuration of `Impl`. -/
def ImplConfig.init {n : ℕ} {V : Type} {O T : PortedSpec n V}
    (Impl : ObjImplFromSATask O T) : ImplConfig Impl where
  regs := Impl.initReg
  procState := Impl.initProc
  activeCall := fun _ => none
  objNextId := 0
  objHist := []
  taskPending := fun _ => none
  taskCalled := fun _ _ => false
  taskNextId := 0
  taskHist _ := []

/-- Apply one internal task/register step of `Impl` for process `pid`. -/
def ImplConfig.applyTaskStep {n : ℕ} {V : Type} {O T : PortedSpec n V}
    (Impl : ObjImplFromSATask O T) (C : ImplConfig Impl) (pid : Fin 2)
    (respOpt : Option V) : ImplConfig Impl :=
  let s := C.procState pid
  match Impl.nextAct pid s with
  | .writeReg r val =>
    { C with
      regs := Function.update C.regs r val
      procState := Function.update C.procState pid (Impl.stepFn pid s none) }
  | .readReg r =>
    { C with
      procState := Function.update C.procState pid
        (Impl.stepFn pid s (some (.inl (C.regs r)))) }
  | .invTask copy val =>
    { C with
      procState := Function.update C.procState pid (Impl.stepFn pid s none)
      taskPending := Function.update C.taskPending pid (some (C.taskNextId, copy, val))
      taskCalled := Function.update C.taskCalled pid
        (Function.update (C.taskCalled pid) copy true)
      taskNextId := C.taskNextId + 1
      taskHist := Function.update C.taskHist copy
        (C.taskHist copy ++ [.inv C.taskNextId (Impl.portOf pid) val]) }
  | .waitTask copy =>
    match C.taskPending pid, respOpt with
    | some (id, c, _), some u =>
      if c = copy then
        { C with
          procState := Function.update C.procState pid (Impl.stepFn pid s (some (.inr u)))
          taskPending := Function.update C.taskPending pid none
          taskHist := Function.update C.taskHist copy
            (C.taskHist copy ++ [.resp id (Impl.portOf pid) u]) }
      else C
    | _, _ => C
  | .decide _ => C
  | .halted => C

/-- Apply a universal driver move `m` to `C`. -/
def ImplConfig.applyMove {n : ℕ} {V : Type} {O T : PortedSpec n V}
    (Impl : ObjImplFromSATask O T) (C : ImplConfig Impl) (m : ImplMove n V) :
    ImplConfig Impl :=
  match m with
  | .invoke pid port val =>
    { C with
      procState := Function.update C.procState pid (Impl.beginCall pid (C.procState pid) port val)
      activeCall := Function.update C.activeCall pid (some (C.objNextId, port, val))
      objNextId := C.objNextId + 1
      objHist := C.objHist ++ [.inv C.objNextId port val] }
  | .taskStep pid respOpt => C.applyTaskStep Impl pid respOpt
  | .finish pid =>
    match C.activeCall pid, Impl.callResult (C.procState pid) with
    | some (id, port, _), some u =>
      { C with
        activeCall := Function.update C.activeCall pid none
        objHist := C.objHist ++ [.resp id port u] }
    | _, _ => C

/-- Admissibility condition for a universal driver move `m` over `Impl` and task `T`. -/
def ImplEnabled {n : ℕ} {V : Type} {O T : PortedSpec n V}
    (Impl : ObjImplFromSATask O T) (C : ImplConfig Impl) (m : ImplMove n V) : Prop :=
  match m with
  | .invoke pid port _ =>
    C.activeCall pid = none ∧ ∀ q op, C.activeCall q = some op → op.2.1 ≠ port
  | .taskStep pid respOpt =>
    C.activeCall pid ≠ none ∧ Impl.callResult (C.procState pid) = none ∧
    match Impl.nextAct pid (C.procState pid) with
    | .invTask copy _ =>
      respOpt = none ∧ C.taskPending pid = none ∧ C.taskCalled pid copy = false
    | .waitTask copy =>
      (∃ id v u, C.taskPending pid = some (id, copy, v) ∧ respOpt = some u) ∧
      Nonempty (Footnote2LinWitness T [] ((C.applyTaskStep Impl pid respOpt).taskHist copy))
    | _ => respOpt = none
  | .finish pid =>
    ∃ id port val u, C.activeCall pid = some (id, port, val) ∧
      Impl.callResult (C.procState pid) = some u

/-- Reachable configuration of `Impl` under admissible well-formed moves. -/
inductive ImplReachable {n : ℕ} {V : Type} {O T : PortedSpec n V}
    (Impl : ObjImplFromSATask O T) : ImplConfig Impl → Prop where
  | init : ImplReachable Impl (ImplConfig.init Impl)
  | step {C : ImplConfig Impl} (m : ImplMove n V) :
      ImplReachable Impl C → ImplEnabled Impl C m →
      ImplReachable Impl (C.applyMove Impl m)

/-- Correctness contract for `Impl : ObjImplFromSATask O T`: one-shot task discipline,
Footnote-2 linearizability against `O`, and wait-free termination of every `ProposeSA` call. -/
structure ImplValid {n : ℕ} {V : Type} {O T : PortedSpec n V}
    (Impl : ObjImplFromSATask O T) : Prop where
  -- Each process uses each task copy at most once and never waits without a pending task call.
  oneShot : ∀ C pid, ImplReachable Impl C → C.activeCall pid ≠ none →
    Impl.callResult (C.procState pid) = none →
    (∀ copy val, Impl.nextAct pid (C.procState pid) = .invTask copy val →
      C.taskPending pid = none ∧ C.taskCalled pid copy = false) ∧
    (∀ copy, Impl.nextAct pid (C.procState pid) = .waitTask copy →
      ∃ id v, C.taskPending pid = some (id, copy, v))
  -- Every reachable well-formed execution on `O` is Footnote-2 linearizable against `(O, [])`.
  linearizable : ∀ C, ImplReachable Impl C → Nonempty (Footnote2LinWitness O [] C.objHist)
  -- Every active call taking infinitely many internal steps eventually produces a result.
  waitFree : ∀ (Cseq : ℕ → ImplConfig Impl) (moves : ℕ → ImplMove n V) (pid : Fin 2) (t₀ : ℕ),
    Cseq 0 = ImplConfig.init Impl →
    (∀ t, ImplEnabled Impl (Cseq t) (moves t) ∧ Cseq (t + 1) = (Cseq t).applyMove Impl (moves t)) →
    (∀ t ≥ t₀, (Cseq t).activeCall pid ≠ none) →
    (∀ k, ∃ t ≥ k, ∃ ro, moves t = .taskStep pid ro) →
    ∃ t ≥ t₀, (Impl.callResult ((Cseq t).procState pid)).isSome

private abbrev ComposedRegIdx (PRegIdx ImplRegIdx : Type) : Type :=
  Option (Sum PRegIdx ImplRegIdx)

private abbrev ComposedRegVal (PRegVal ImplRegVal : Type) : Type :=
  Sum Unit (Sum PRegVal ImplRegVal)

private abbrev ComposedState (PState ImplProcState : Type) : Type :=
  PState × Bool × ImplProcState

private def composedNextAct {n : ℕ} {V PRegIdx PRegVal : Type}
    {O T : PortedSpec n V} (P : TwoProcObjProto n V PRegIdx PRegVal)
    (Impl : ObjImplFromSATask O T) (pid : Fin 2)
    (st : ComposedState P.State Impl.ProcState) :
    TwoProcTaskAct Impl.TaskCopy V (ComposedRegIdx PRegIdx Impl.RegIdx)
      (ComposedRegVal PRegVal Impl.RegVal) :=
  match P.decided st.1 with
  | some _ => .halted
  | none =>
    if st.2.1 then
      match Impl.callResult st.2.2 with
      | some _ => .writeReg none (.inl ())
      | none =>
        match Impl.nextAct pid st.2.2 with
        | .writeReg r rv => .writeReg (some (.inr r)) (.inr (.inr rv))
        | .readReg r => .readReg (some (.inr r))
        | .invTask copy v => .invTask copy v
        | .waitTask copy => .waitTask copy
        | .decide _ => .halted
        | .halted => .halted
    else
      match P.nextAct pid st.1 with
      | .writeReg r rv => .writeReg (some (.inl r)) (.inr (.inl rv))
      | .readReg r => .readReg (some (.inl r))
      | .invObj _ _ => .writeReg none (.inl ())
      | .waitResp => .halted
      | .decide v => .decide v
      | .halted => .halted

private def composedStepFn {n : ℕ} {V PRegIdx PRegVal : Type}
    {O T : PortedSpec n V} (P : TwoProcObjProto n V PRegIdx PRegVal)
    (Impl : ObjImplFromSATask O T) (pid : Fin 2)
    (st : ComposedState P.State Impl.ProcState)
    (res : Option (Sum (ComposedRegVal PRegVal Impl.RegVal) V)) :
    ComposedState P.State Impl.ProcState :=
  if st.2.1 then
    match Impl.callResult st.2.2 with
    | some u => (P.stepFn pid st.1 (some (.inr u)), false, st.2.2)
    | none =>
      let res' : Option (Sum Impl.RegVal V) :=
        match res with
        | some (.inl (.inr (.inr rv))) => some (.inl rv)
        | some (.inr u) => some (.inr u)
        | _ => none
      (st.1, true, Impl.stepFn pid st.2.2 res')
  else
    match P.nextAct pid st.1 with
    | .invObj port val =>
      (P.stepFn pid st.1 none, true, Impl.beginCall pid st.2.2 port val)
    | _ =>
      let res' : Option (Sum PRegVal V) :=
        match res with
        | some (.inl (.inr (.inl rv))) => some (.inl rv)
        | _ => none
      (P.stepFn pid st.1 res', false, st.2.2)

/-- Compose a 2-process object protocol `P` with an implementation `Impl` of `O` from task `T`,
yielding a `TwoProcSATaskProto` accessing `T` and shared registers. -/
def composeImplWithProto {n : ℕ} {V PRegIdx PRegVal : Type}
    {O T : PortedSpec n V} (P : TwoProcObjProto n V PRegIdx PRegVal)
    (Impl : ObjImplFromSATask O T) :
    TwoProcSATaskProto n Impl.TaskCopy V (ComposedRegIdx PRegIdx Impl.RegIdx)
      (ComposedRegVal PRegVal Impl.RegVal) where
  State := ComposedState P.State Impl.ProcState
  portOf := Impl.portOf
  portOf_inj := Impl.portOf_inj
  initReg r :=
    match r with
    | none => .inl ()
    | some (.inl rp) => .inr (.inl (P.initReg rp))
    | some (.inr ri) => .inr (.inr (Impl.initReg ri))
  initState pid v := (P.initState pid v, false, Impl.initProc pid)
  decided st := P.decided st.1
  nextAct := composedNextAct P Impl
  stepFn := composedStepFn P Impl
  stepFn_decided_mono pid st res v hd := by
    dsimp only [composedStepFn]
    cases hcall : st.2.1 with
    | true =>
      simp only [↓reduceIte]
      cases hres : Impl.callResult st.2.2 with
      | some u => exact P.stepFn_decided_mono pid st.1 (some (.inr u)) v hd
      | none => exact hd
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases P.nextAct pid st.1 <;> exact P.stepFn_decided_mono pid st.1 _ v hd

private structure ComposedSim {n : ℕ} {V PRegIdx PRegVal : Type} [DecidableEq PRegIdx]
    {O T : PortedSpec n V} (P : TwoProcObjProto n V PRegIdx PRegVal)
    (Impl : ObjImplFromSATask O T) (inp : Fin 2 → V)
    (C_c : TwoProcSATaskConfig (composeImplWithProto P Impl))
    (C_p : TwoProcObjConfig P) (C_i : ImplConfig Impl) : Prop where
  reachP : P.ReachableAdm O [] inp C_p
  reachI : ImplReachable Impl C_i
  regsP : ∀ r, C_c.regs (some (.inl r)) = .inr (.inl (C_p.regs r))
  regsI : ∀ r, C_c.regs (some (.inr r)) = .inr (.inr (C_i.regs r))
  stateP : ∀ pid, (C_c.procState pid).1 = C_p.procState pid
  stateI : ∀ pid, (C_c.procState pid).2.2 = C_i.procState pid
  inCallEq : ∀ pid, (C_c.procState pid).2.1 = true ↔ C_i.activeCall pid ≠ none
  inCallWait : ∀ pid, (C_c.procState pid).2.1 = true → P.nextAct pid (C_p.procState pid) = .waitResp
  activePending : ∀ pid, C_i.activeCall pid = C_p.pending pid
  histEq : C_c.hist = C_i.taskHist
  objHistEq : C_i.objHist = C_p.hist
  objNextEq : C_i.objNextId = C_p.nextId
  taskPendEq : C_c.pending = C_i.taskPending
  taskCalEq : C_c.called = C_i.taskCalled
  taskNextEq : C_c.nextId = C_i.taskNextId

private theorem composedSim_init {n : ℕ} {V PRegIdx PRegVal : Type} [DecidableEq PRegIdx]
    {O T : PortedSpec n V} (P : TwoProcObjProto n V PRegIdx PRegVal)
    (Impl : ObjImplFromSATask O T) (inp : Fin 2 → V) :
    ComposedSim P Impl inp ((composeImplWithProto P Impl).initConfig inp)
      (P.initConfig inp) (ImplConfig.init Impl) where
  reachP := .init
  reachI := .init
  regsP _ := rfl
  regsI _ := rfl
  stateP _ := rfl
  stateI _ := rfl
  inCallEq _ := ⟨fun h => (by cases h), fun h => False.elim (h rfl)⟩
  inCallWait _ h := by cases h
  activePending _ := rfl
  histEq := rfl
  objHistEq := rfl
  objNextEq := rfl
  taskPendEq := rfl
  taskCalEq := rfl
  taskNextEq := rfl

private def ComposedProgress {n : ℕ} {V PRegIdx PRegVal : Type}
    {O T : PortedSpec n V} (P : TwoProcObjProto n V PRegIdx PRegVal)
    (Impl : ObjImplFromSATask O T)
    (C_c : TwoProcSATaskConfig (composeImplWithProto P Impl))
    (C_p : TwoProcObjConfig P) (C_i : ImplConfig Impl) (pid : Fin 2)
    (pStep : Option (Fin 2 × Option V)) (iMove : Option (ImplMove n V)) : Prop :=
  (∀ ep, pStep = some ep → ep.1 = pid) ∧
  (∀ m, iMove = some m →
    match m with | .invoke q _ _ | .taskStep q _ | .finish q => q = pid) ∧
  (P.decided (C_p.procState pid) = none →
    ((C_c.procState pid).2.1 = false → ∃ ep, pStep = some ep) ∧
    ((C_c.procState pid).2.1 = true →
      (Impl.callResult (C_i.procState pid) = none → ∃ ro, iMove = some (.taskStep pid ro)) ∧
      (Impl.callResult (C_i.procState pid) ≠ none → ∃ ep, pStep = some ep)))

private theorem composedProgress_decided {n : ℕ} {V PRegIdx PRegVal : Type}
    {O T : PortedSpec n V} {P : TwoProcObjProto n V PRegIdx PRegVal}
    {Impl : ObjImplFromSATask O T}
    {C_c : TwoProcSATaskConfig (composeImplWithProto P Impl)}
    {C_p : TwoProcObjConfig P} {C_i : ImplConfig Impl} {pid : Fin 2} {v : V}
    (hdec : P.decided (C_p.procState pid) = some v) :
    ComposedProgress P Impl C_c C_p C_i pid none none := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro hnd; rw [hdec] at hnd; cases hnd

private theorem composedProgress_true_some {n : ℕ} {V PRegIdx PRegVal : Type}
    {O T : PortedSpec n V} {P : TwoProcObjProto n V PRegIdx PRegVal}
    {Impl : ObjImplFromSATask O T}
    {C_c : TwoProcSATaskConfig (composeImplWithProto P Impl)}
    {C_p : TwoProcObjConfig P} {C_i : ImplConfig Impl} {pid : Fin 2} {u : V}
    (hin : (C_c.procState pid).2.1 = true) (hres : Impl.callResult (C_i.procState pid) = some u) :
    ComposedProgress P Impl C_c C_p C_i pid (some (pid, some u)) (some (.finish pid)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ep h; injection h with heq; exact congrArg Prod.fst heq.symm
  · intro m h; injection h with heq; subst heq; rfl
  · intro _
    refine ⟨fun hf => (by rw [hin] at hf; cases hf), fun _ => ⟨fun hnr => ?_, ?_⟩⟩
    · rw [hres] at hnr; cases hnr
    · exact fun _ => ⟨(pid, some u), rfl⟩

private theorem composedProgress_true_none {n : ℕ} {V PRegIdx PRegVal : Type}
    {O T : PortedSpec n V} {P : TwoProcObjProto n V PRegIdx PRegVal}
    {Impl : ObjImplFromSATask O T}
    {C_c : TwoProcSATaskConfig (composeImplWithProto P Impl)}
    {C_p : TwoProcObjConfig P} {C_i : ImplConfig Impl} {pid : Fin 2}
    (hin : (C_c.procState pid).2.1 = true) (hres : Impl.callResult (C_i.procState pid) = none)
    (ro : Option V) :
    ComposedProgress P Impl C_c C_p C_i pid none (some (.taskStep pid ro)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro m h; injection h with heq; subst heq; rfl
  · intro _
    refine ⟨fun hf => (by rw [hin] at hf; cases hf), fun _ => ⟨fun _ => ⟨ro, rfl⟩, ?_⟩⟩
    exact fun hne => False.elim (hne hres)

private theorem composedProgress_false {n : ℕ} {V PRegIdx PRegVal : Type}
    {O T : PortedSpec n V} {P : TwoProcObjProto n V PRegIdx PRegVal}
    {Impl : ObjImplFromSATask O T}
    {C_c : TwoProcSATaskConfig (composeImplWithProto P Impl)}
    {C_p : TwoProcObjConfig P} {C_i : ImplConfig Impl} {pid : Fin 2}
    (hin : (C_c.procState pid).2.1 = false) :
    ComposedProgress P Impl C_c C_p C_i pid (some (pid, none)) none := by
  refine ⟨?_, ?_, ?_⟩
  · intro ep h; injection h with heq; exact congrArg Prod.fst heq.symm
  · intro _ h; cases h
  · intro _
    exact ⟨fun _ => ⟨(pid, none), rfl⟩, fun ht => (by rw [hin] at ht; cases ht)⟩

private theorem composedSim_step {n : ℕ} {V PRegIdx PRegVal : Type} [DecidableEq PRegIdx]
    {O T : PortedSpec n V} {P : TwoProcObjProto n V PRegIdx PRegVal}
    {Impl : ObjImplFromSATask O T} (hWF : ClientWellFormed P O []) (hV : ImplValid Impl)
    {inp : Fin 2 → V}
    {C_c : TwoProcSATaskConfig (composeImplWithProto P Impl)}
    {C_p : TwoProcObjConfig P} {C_i : ImplConfig Impl}
    (hSim : ComposedSim P Impl inp C_c C_p C_i) (e : Fin 2 × Option V)
    (hen : (composeImplWithProto P Impl).StepEnabled T C_c e) :
    ∃ (C_p' : TwoProcObjConfig P) (C_i' : ImplConfig Impl) (pStep : Option (Fin 2 × Option V))
      (iMove : Option (ImplMove n V)),
      (match pStep with
       | none => C_p' = C_p
       | some ep => P.StepEnabled O [] C_p ep ∧ C_p' = P.step C_p ep) ∧
      (match iMove with
       | none => C_i' = C_i
       | some m => ImplEnabled Impl C_i m ∧ C_i' = C_i.applyMove Impl m) ∧
      ComposedProgress P Impl C_c C_p C_i e.1 pStep iMove ∧
      ComposedSim P Impl inp ((composeImplWithProto P Impl).step C_c e) C_p' C_i' := by
  rcases e with ⟨pid, respOpt⟩
  have hstP := hSim.stateP pid
  have hstI := hSim.stateI pid
  have hAct := hSim.activePending pid
  have hcEq := hSim.inCallEq pid
  cases hdec : P.decided (C_p.procState pid) with
  | some v =>
    have hdecC : (composeImplWithProto P Impl).decided (C_c.procState pid) = some v := by
      simp [composeImplWithProto, hstP, hdec]
    have hnoop : (composeImplWithProto P Impl).step C_c (pid, respOpt) = C_c := by
      simp [TwoProcSATaskProto.step, hdecC]
    rw [hnoop]
    exact ⟨C_p, C_i, none, none, rfl, rfl, composedProgress_decided hdec, hSim⟩
  | none =>
    have hdecC : (composeImplWithProto P Impl).decided (C_c.procState pid) = none := by
      simp [composeImplWithProto, hstP, hdec]
    have hdec1 : P.decided (C_c.procState pid).1 = none := hstP ▸ hdec
    cases hin : (C_c.procState pid).2.1 with
    | true =>
      have hActNe : C_i.activeCall pid ≠ none := hcEq.1 hin
      have hPendNe : C_p.pending pid ≠ none := hAct ▸ hActNe
      cases hres : Impl.callResult (C_i.procState pid) with
      | some u =>
        have hresC : Impl.callResult (C_c.procState pid).2.2 = some u := hstI ▸ hres
        simp only [TwoProcSATaskProto.StepEnabled, composeImplWithProto, hdec1,
          composedNextAct, hin, hresC, ↓reduceIte] at hen
        subst hen
        cases hap : C_i.activeCall pid with
        | none => exact False.elim (hActNe hap)
        | some op =>
          rcases op with ⟨id, port, val⟩
          have hPendP : C_p.pending pid = some (id, port, val) := hAct.symm.trans hap
          have hmEn : ImplEnabled Impl C_i (.finish pid) := ⟨id, port, val, u, hap, hres⟩
          let C_i' := C_i.applyMove Impl (.finish pid)
          have hRI' : ImplReachable Impl C_i' := .step (.finish pid) hSim.reachI hmEn
          have hLin' : Nonempty (Footnote2LinWitness O [] C_i'.objHist) := hV.linearizable C_i' hRI'
          have hWait : P.nextAct pid (C_p.procState pid) = .waitResp := hSim.inCallWait pid hin
          have hHistP : (P.step C_p (pid, some u)).hist = C_i'.objHist := by
            simp only [TwoProcObjProto.step, hdec, hWait, hPendP, C_i', ImplConfig.applyMove,
              hap, hres, hSim.objHistEq]
          have hepEn : P.StepEnabled O [] C_p (pid, some u) := by
            simp only [TwoProcObjProto.StepEnabled, hdec, hWait]
            exact ⟨⟨id, port, val, u, hPendP, rfl⟩, hHistP ▸ hLin'⟩
          let C_p' := P.step C_p (pid, some u)
          refine ⟨C_p', C_i', some (pid, some u), some (.finish pid),
            ⟨hepEn, rfl⟩, ⟨hmEn, rfl⟩, composedProgress_true_some hin hres, ?_⟩
          simp only [TwoProcSATaskProto.step, composeImplWithProto, hdec1, composedNextAct,
            composedStepFn, hin, hresC, ↓reduceIte]
          refine ⟨.step (pid, some u) hSim.reachP hepEn, hRI', ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r
            simp only [Function.update_of_ne
              (by simp : (some (.inl r) : ComposedRegIdx PRegIdx Impl.RegIdx) ≠ none)]
            simpa [C_p', TwoProcObjProto.step, hdec, hWait, hPendP] using hSim.regsP r
          · intro r
            simp only [Function.update_of_ne
              (by simp : (some (.inr r) : ComposedRegIdx PRegIdx Impl.RegIdx) ≠ none)]
            simpa [C_i', ImplConfig.applyMove, hap, hres] using hSim.regsI r
          · intro q; by_cases hqp : q = pid
            · subst hqp
              simp [Function.update_self, C_p', TwoProcObjProto.step, hdec, hWait, hPendP, hstP]
            · simp [Function.update_of_ne hqp, C_p',
                P.step_procState_ne C_p (pid, some u) hqp, hSim.stateP q]
          · intro q; by_cases hqp : q = pid
            · subst hqp
              simp [Function.update_self, C_i', ImplConfig.applyMove, hap, hres, hstI]
            · simp [Function.update_of_ne hqp, C_i', ImplConfig.applyMove, hap, hres, hSim.stateI q]
          · intro q; by_cases hqp : q = pid
            · subst hqp
              simp [Function.update_self, C_i', ImplConfig.applyMove, hap, hres]
            · simp [Function.update_of_ne hqp, C_i', ImplConfig.applyMove, hap, hres,
                hSim.inCallEq q]
          · intro q hq; by_cases hqp : q = pid
            · subst hqp; simp [Function.update_self] at hq
            · simp only [Function.update_of_ne hqp] at hq
              rw [P.step_procState_ne C_p (pid, some u) hqp]
              exact hSim.inCallWait q hq
          · intro q; by_cases hqp : q = pid
            · subst hqp
              simp [C_i', ImplConfig.applyMove, hap, hres, C_p', TwoProcObjProto.step, hdec,
                hWait, hPendP, Function.update_self]
            · simp [C_i', ImplConfig.applyMove, hap, hres, C_p', TwoProcObjProto.step, hdec,
                hWait, hPendP, Function.update_of_ne hqp, hSim.activePending q]
          · simp [C_i', ImplConfig.applyMove, hap, hres, hSim.histEq]
          · simp [C_i', ImplConfig.applyMove, hap, hres, C_p', TwoProcObjProto.step, hdec,
              hWait, hPendP, hSim.objHistEq]
          · simp [C_i', ImplConfig.applyMove, hap, hres, C_p', TwoProcObjProto.step, hdec,
              hWait, hPendP, hSim.objNextEq]
          · simp [C_i', ImplConfig.applyMove, hap, hres, hSim.taskPendEq]
          · simp [C_i', ImplConfig.applyMove, hap, hres, hSim.taskCalEq]
          · simp [C_i', ImplConfig.applyMove, hap, hres, hSim.taskNextEq]
      | none =>
        have hresC : Impl.callResult (C_c.procState pid).2.2 = none := hstI ▸ hres
        have hnaEq : Impl.nextAct pid (C_c.procState pid).2.2 = Impl.nextAct pid (C_i.procState pid) :=
          congrArg (Impl.nextAct pid) hstI
        have hiEn : ImplEnabled Impl C_i (.taskStep pid respOpt) := by
          simp only [ImplEnabled, ne_eq, hActNe, not_false_eq_true, hres, true_and]
          simp only [TwoProcSATaskProto.StepEnabled, composeImplWithProto, hdec1,
            composedNextAct, hin, hresC, ↓reduceIte] at hen
          cases hna : Impl.nextAct pid (C_i.procState pid) with
          | writeReg _ _ | readReg _ =>
            rw [hnaEq, hna] at hen; exact hen
          | invTask copy val =>
            rw [hnaEq, hna] at hen
            simpa [hSim.taskPendEq, hSim.taskCalEq] using hen
          | waitTask copy =>
            rw [hnaEq, hna] at hen
            rcases hen with ⟨⟨id, v, u', hpendC, rfl⟩, hLinT⟩
            have hpend : C_i.taskPending pid = some (id, copy, v) := hSim.taskPendEq ▸ hpendC
            refine ⟨⟨id, v, u', hpend, rfl⟩, ?_⟩
            have hhist : ((C_i.applyTaskStep Impl pid (some u')).taskHist copy) =
                ((composeImplWithProto P Impl).step C_c (pid, some u')).hist copy := by
              simp only [ImplConfig.applyTaskStep, TwoProcSATaskProto.step, composeImplWithProto,
                hdec1, composedNextAct, hin, hresC, hnaEq, hna, hpend, hpendC, ↓reduceIte,
                hSim.histEq]
            exact hhist ▸ hLinT
          | decide _ | halted =>
            rw [hnaEq, hna] at hen; exact hen
        let C_i' := C_i.applyMove Impl (.taskStep pid respOpt)
        have hRI' : ImplReachable Impl C_i' := .step (.taskStep pid respOpt) hSim.reachI hiEn
        refine ⟨C_p, C_i', none, some (.taskStep pid respOpt), rfl, ⟨hiEn, rfl⟩,
          composedProgress_true_none hin hres respOpt, ?_⟩
        cases hna : Impl.nextAct pid (C_i.procState pid) with
        | writeReg r rv =>
          simp only [TwoProcSATaskProto.step, composeImplWithProto, hdec1, composedNextAct,
            composedStepFn, hin, hresC, hnaEq, hna, ↓reduceIte]
          refine ⟨hSim.reachP, hRI', ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r'
            simp only [Function.update_of_ne
              (by simp : (some (.inl r') : ComposedRegIdx PRegIdx Impl.RegIdx) ≠ some (.inr r))]
            exact hSim.regsP r'
          · intro r'
            by_cases hr : r' = r
            · subst hr; simp [Function.update_self, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna]
            · simp [Function.update_of_ne (by simp [hr] : (some (.inr r') :
                ComposedRegIdx PRegIdx Impl.RegIdx) ≠ some (.inr r)),
                C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna,
                Function.update_of_ne hr, hSim.regsI r']
          · intro q; by_cases hqp : q = pid <;> simp [Function.update, hqp, hSim.stateP]
          · intro q; by_cases hqp : q = pid
            · subst hqp; simp [Function.update_self, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hstI]
            · simp [Function.update_of_ne hqp, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hSim.stateI q]
          · intro q; by_cases hqp : q = pid
            · subst hqp; simp [Function.update_self, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hActNe]
            · simp [Function.update_of_ne hqp, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hSim.inCallEq q]
          · intro q hq; by_cases hqp : q = pid
            · subst hqp; exact hSim.inCallWait q hin
            · simp only [Function.update_of_ne hqp] at hq
              exact hSim.inCallWait q hq
          · intro q; simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna,
              hSim.activePending q]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.histEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.objHistEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.objNextEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.taskPendEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.taskCalEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.taskNextEq]
        | readReg r =>
          have hrEq := hSim.regsI r
          simp only [TwoProcSATaskProto.step, composeImplWithProto, hdec1, composedNextAct,
            composedStepFn, hin, hresC, hnaEq, hna, ↓reduceIte]
          rw [hrEq]
          dsimp only
          refine ⟨hSim.reachP, hRI', hSim.regsP, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r'; simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.regsI r']
          · intro q; by_cases hqp : q = pid <;> simp [Function.update, hqp, hSim.stateP]
          · intro q; by_cases hqp : q = pid
            · subst hqp; simp [Function.update_self, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hstI]
            · simp [Function.update_of_ne hqp, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hSim.stateI q]
          · intro q; by_cases hqp : q = pid
            · subst hqp; simp [Function.update_self, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hActNe]
            · simp [Function.update_of_ne hqp, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hSim.inCallEq q]
          · intro q hq; by_cases hqp : q = pid
            · subst hqp; exact hSim.inCallWait q hin
            · simp only [Function.update_of_ne hqp] at hq
              exact hSim.inCallWait q hq
          · intro q; simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna,
              hSim.activePending q]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.histEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.objHistEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.objNextEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.taskPendEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.taskCalEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.taskNextEq]
        | invTask copy val =>
          simp only [TwoProcSATaskProto.step, composeImplWithProto, hdec1, composedNextAct,
            composedStepFn, hin, hresC, hnaEq, hna, ↓reduceIte]
          refine ⟨hSim.reachP, hRI', hSim.regsP, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r'; simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.regsI r']
          · intro q; by_cases hqp : q = pid <;> simp [Function.update, hqp, hSim.stateP]
          · intro q; by_cases hqp : q = pid
            · subst hqp; simp [Function.update_self, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hstI]
            · simp [Function.update_of_ne hqp, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hSim.stateI q]
          · intro q; by_cases hqp : q = pid
            · subst hqp; simp [Function.update_self, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hActNe]
            · simp [Function.update_of_ne hqp, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hSim.inCallEq q]
          · intro q hq; by_cases hqp : q = pid
            · subst hqp; exact hSim.inCallWait q hin
            · simp only [Function.update_of_ne hqp] at hq
              exact hSim.inCallWait q hq
          · intro q; simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna,
              hSim.activePending q]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.histEq,
              hSim.taskNextEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.objHistEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.objNextEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.taskPendEq,
              hSim.taskNextEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.taskCalEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hSim.taskNextEq]
        | waitTask copy =>
          simp only [ImplEnabled, hna] at hiEn
          rcases hiEn with ⟨_, _, ⟨⟨id, v, u, hpend, rfl⟩, _⟩⟩
          have hpendC : C_c.pending pid = some (id, copy, v) := hSim.taskPendEq ▸ hpend
          simp only [TwoProcSATaskProto.step, composeImplWithProto, hdec1, composedNextAct,
            composedStepFn, hin, hresC, hnaEq, hna, hpendC, ↓reduceIte]
          refine ⟨hSim.reachP, hRI', hSim.regsP, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r'; simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hpend,
              hSim.regsI r']
          · intro q; by_cases hqp : q = pid <;> simp [Function.update, hqp, hSim.stateP]
          · intro q; by_cases hqp : q = pid
            · subst hqp; simp [Function.update_self, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hpend, hstI]
            · simp [Function.update_of_ne hqp, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hpend, hSim.stateI q]
          · intro q; by_cases hqp : q = pid
            · subst hqp; simp [Function.update_self, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hpend, hActNe]
            · simp [Function.update_of_ne hqp, C_i', ImplConfig.applyMove,
                ImplConfig.applyTaskStep, hna, hpend, hSim.inCallEq q]
          · intro q hq; by_cases hqp : q = pid
            · subst hqp; exact hSim.inCallWait q hin
            · simp only [Function.update_of_ne hqp] at hq
              exact hSim.inCallWait q hq
          · intro q; simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hpend,
              hSim.activePending q]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hpend, hSim.histEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hpend, hSim.objHistEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hpend, hSim.objNextEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hpend, hSim.taskPendEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hpend, hSim.taskCalEq]
          · simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna, hpend, hSim.taskNextEq]
        | decide _ | halted =>
          have hstepC : (composeImplWithProto P Impl).step C_c (pid, respOpt) = C_c := by
            simp only [TwoProcSATaskProto.step, composeImplWithProto, composedNextAct,
              hdec1, hin, hresC, hnaEq, hna, ↓reduceIte]
            rfl
          have hstepI : C_i' = C_i := by
            simp [C_i', ImplConfig.applyMove, ImplConfig.applyTaskStep, hna]
          rw [hstepC, hstepI]
          exact hSim
    | false =>
      have hActNone : C_i.activeCall pid = none := by
        by_contra hne
        have := hcEq.2 hne; rw [hin] at this; cases this
      have hPendNone : C_p.pending pid = none := hAct.symm.trans hActNone
      have hnaEq : P.nextAct pid (C_c.procState pid).1 = P.nextAct pid (C_p.procState pid) :=
        congrArg (P.nextAct pid) hstP
      have hWFpid := hWF inp C_p pid hSim.reachP hdec
      cases hna : P.nextAct pid (C_p.procState pid) with
      | writeReg r rv =>
        simp only [TwoProcSATaskProto.StepEnabled, composeImplWithProto, hdec1,
          composedNextAct, hin, hnaEq, hna, Bool.false_eq_true, ↓reduceIte] at hen
        subst hen
        have hepEn : P.StepEnabled O [] C_p (pid, none) := by
          simp [TwoProcObjProto.StepEnabled, hdec, hna]
        let C_p' := P.step C_p (pid, none)
        simp only [TwoProcSATaskProto.step, composeImplWithProto, hdec1, composedNextAct,
          composedStepFn, hin, hnaEq, hna, Bool.false_eq_true, ↓reduceIte]
        refine ⟨C_p', C_i, some (pid, none), none, ⟨hepEn, rfl⟩, rfl,
          composedProgress_false hin, .step (pid, none) hSim.reachP hepEn, hSim.reachI, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, hSim.histEq, ?_, ?_, hSim.taskPendEq, hSim.taskCalEq,
          hSim.taskNextEq⟩
        · intro r'
          by_cases hr : r' = r
          · subst hr; simp [Function.update_self, C_p', TwoProcObjProto.step, hdec, hna]
          · simp [Function.update_of_ne (by simp [hr] : (some (.inl r') :
              ComposedRegIdx PRegIdx Impl.RegIdx) ≠ some (.inl r)),
              C_p', TwoProcObjProto.step, hdec, hna, Function.update_of_ne hr, hSim.regsP r']
        · intro r'
          simp only [Function.update_of_ne
            (by simp : (some (.inr r') : ComposedRegIdx PRegIdx Impl.RegIdx) ≠ some (.inl r))]
          exact hSim.regsI r'
        · intro q; by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self, C_p', TwoProcObjProto.step, hdec, hna, hstP]
          · dsimp only
            rw [Function.update_of_ne hqp, P.step_procState_ne C_p (pid, none) hqp]
            exact hSim.stateP q
        · intro q; by_cases hqp : q = pid <;> simp [Function.update, hqp, hSim.stateI]
        · intro q; by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self, hActNone]
          · simp [Function.update_of_ne hqp, hSim.inCallEq q]
        · intro q hq; by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self] at hq
          · simp only [Function.update_of_ne hqp] at hq
            rw [P.step_procState_ne C_p (pid, none) hqp]
            exact hSim.inCallWait q hq
        · intro q
          simp [C_p', TwoProcObjProto.step, hdec, hna, hSim.activePending q]
        · simp [C_p', TwoProcObjProto.step, hdec, hna, hSim.objHistEq]
        · simp [C_p', TwoProcObjProto.step, hdec, hna, hSim.objNextEq]
      | readReg r =>
        simp only [TwoProcSATaskProto.StepEnabled, composeImplWithProto, hdec1,
          composedNextAct, hin, hnaEq, hna, Bool.false_eq_true, ↓reduceIte] at hen
        subst hen
        have hepEn : P.StepEnabled O [] C_p (pid, none) := by
          simp [TwoProcObjProto.StepEnabled, hdec, hna]
        let C_p' := P.step C_p (pid, none)
        have hrEq := hSim.regsP r
        simp only [TwoProcSATaskProto.step, composeImplWithProto, hdec1, composedNextAct,
          composedStepFn, hin, hnaEq, hna, Bool.false_eq_true, ↓reduceIte]
        rw [hrEq]
        dsimp only
        refine ⟨C_p', C_i, some (pid, none), none, ⟨hepEn, rfl⟩, rfl,
          composedProgress_false hin, .step (pid, none) hSim.reachP hepEn, hSim.reachI, ?_,
          hSim.regsI, ?_, ?_, ?_, ?_, ?_, hSim.histEq, ?_, ?_, hSim.taskPendEq, hSim.taskCalEq,
          hSim.taskNextEq⟩
        · intro r'; simp [C_p', TwoProcObjProto.step, hdec, hna, hSim.regsP r']
        · intro q; by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self, C_p', TwoProcObjProto.step, hdec, hna, hstP]
          · dsimp only
            rw [Function.update_of_ne hqp, P.step_procState_ne C_p (pid, none) hqp]
            exact hSim.stateP q
        · intro q; by_cases hqp : q = pid <;> simp [Function.update, hqp, hSim.stateI]
        · intro q; by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self, hActNone]
          · simp [Function.update_of_ne hqp, hSim.inCallEq q]
        · intro q hq; by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self] at hq
          · simp only [Function.update_of_ne hqp] at hq
            rw [P.step_procState_ne C_p (pid, none) hqp]
            exact hSim.inCallWait q hq
        · intro q; simp [C_p', TwoProcObjProto.step, hdec, hna, hSim.activePending q]
        · simp [C_p', TwoProcObjProto.step, hdec, hna, hSim.objHistEq]
        · simp [C_p', TwoProcObjProto.step, hdec, hna, hSim.objNextEq]
      | invObj port val =>
        simp only [TwoProcSATaskProto.StepEnabled, composeImplWithProto, hdec1,
          composedNextAct, hin, hnaEq, hna, Bool.false_eq_true, ↓reduceIte] at hen
        subst hen
        have hWFInv := hWFpid.1 port val hna
        have hepEn : P.StepEnabled O [] C_p (pid, none) := by
          simp only [TwoProcObjProto.StepEnabled, hdec, hna, hPendNone]
          exact ⟨trivial, trivial, hWFInv.2.1⟩
        have hmEn : ImplEnabled Impl C_i (.invoke pid port val) := by
          refine ⟨hActNone, fun q op hop => hWFInv.2.1 q op (hSim.activePending q ▸ hop)⟩
        let C_p' := P.step C_p (pid, none)
        let C_i' := C_i.applyMove Impl (.invoke pid port val)
        have hNextWait : P.nextAct pid (C_p'.procState pid) = .waitResp := by
          simpa [C_p', TwoProcObjProto.step, hdec, hna, Function.update_self] using hWFInv.2.2
        simp only [TwoProcSATaskProto.step, composeImplWithProto, hdec1, composedNextAct,
          composedStepFn, hin, hnaEq, hna, Bool.false_eq_true, ↓reduceIte]
        refine ⟨C_p', C_i', some (pid, none), some (.invoke pid port val), ⟨hepEn, rfl⟩,
          ⟨hmEn, rfl⟩,
          ⟨fun ep h => by injection h with heq; exact congrArg Prod.fst heq.symm,
           fun m h => by injection h with heq; subst heq; rfl,
           fun _ => ⟨fun _ => ⟨(pid, none), rfl⟩, fun ht => by rw [hin] at ht; cases ht⟩⟩,
          .step (pid, none) hSim.reachP hepEn,
          .step (.invoke pid port val) hSim.reachI hmEn,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSim.histEq, ?_, ?_, hSim.taskPendEq, hSim.taskCalEq,
          hSim.taskNextEq⟩
        · intro r'
          simp only [Function.update_of_ne
            (by simp : (some (.inl r') : ComposedRegIdx PRegIdx Impl.RegIdx) ≠ none)]
          simp [C_p', TwoProcObjProto.step, hdec, hna, hSim.regsP r']
        · intro r'
          simp only [Function.update_of_ne
            (by simp : (some (.inr r') : ComposedRegIdx PRegIdx Impl.RegIdx) ≠ none)]
          simp [C_i', ImplConfig.applyMove, hSim.regsI r']
        · intro q; by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self, C_p', TwoProcObjProto.step, hdec, hna, hstP]
          · dsimp only
            rw [Function.update_of_ne hqp, P.step_procState_ne C_p (pid, none) hqp]
            exact hSim.stateP q
        · intro q; by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self, C_i', ImplConfig.applyMove, hstI]
          · simp [Function.update_of_ne hqp, C_i', ImplConfig.applyMove, hSim.stateI q]
        · intro q; by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self, C_i', ImplConfig.applyMove]
          · simp [Function.update_of_ne hqp, C_i', ImplConfig.applyMove, hSim.inCallEq q]
        · intro q hq; by_cases hqp : q = pid
          · subst hqp; exact hNextWait
          · simp only [Function.update_of_ne hqp] at hq
            rw [P.step_procState_ne C_p (pid, none) hqp]
            exact hSim.inCallWait q hq
        · intro q; by_cases hqp : q = pid
          · subst hqp
            simp [C_i', ImplConfig.applyMove, C_p', TwoProcObjProto.step, hdec, hna,
              Function.update_self, hSim.objNextEq]
          · simp [C_i', ImplConfig.applyMove, C_p', TwoProcObjProto.step, hdec, hna,
              Function.update_of_ne hqp, hSim.activePending q]
        · simp [C_i', ImplConfig.applyMove, C_p', TwoProcObjProto.step, hdec, hna,
            hSim.objNextEq, hSim.objHistEq]
        · simp [C_i', ImplConfig.applyMove, C_p', TwoProcObjProto.step, hdec, hna,
            hSim.objNextEq]
      | waitResp =>
        obtain ⟨id, pt, val, hpend⟩ := hWFpid.2 hna
        rw [hPendNone] at hpend; cases hpend
      | decide v =>
        simp only [TwoProcSATaskProto.StepEnabled, composeImplWithProto, hdec1,
          composedNextAct, hin, hnaEq, hna, Bool.false_eq_true, ↓reduceIte] at hen
        subst hen
        have hepEn : P.StepEnabled O [] C_p (pid, none) := by
          simp [TwoProcObjProto.StepEnabled, hdec, hna]
        let C_p' := P.step C_p (pid, none)
        simp only [TwoProcSATaskProto.step, composeImplWithProto, hdec1, composedNextAct,
          composedStepFn, hin, hnaEq, hna, Bool.false_eq_true, ↓reduceIte]
        refine ⟨C_p', C_i, some (pid, none), none, ⟨hepEn, rfl⟩, rfl,
          composedProgress_false hin, .step (pid, none) hSim.reachP hepEn, hSim.reachI, ?_,
          hSim.regsI, ?_, ?_, ?_, ?_, ?_, hSim.histEq, ?_, ?_, hSim.taskPendEq, hSim.taskCalEq,
          hSim.taskNextEq⟩
        · intro r'; simp [C_p', TwoProcObjProto.step, hdec, hna, hSim.regsP r']
        · intro q; by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self, C_p', TwoProcObjProto.step, hdec, hna, hstP]
          · dsimp only
            rw [Function.update_of_ne hqp, P.step_procState_ne C_p (pid, none) hqp]
            exact hSim.stateP q
        · intro q; by_cases hqp : q = pid <;> simp [Function.update, hqp, hSim.stateI]
        · intro q; by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self, hActNone]
          · simp [Function.update_of_ne hqp, hSim.inCallEq q]
        · intro q hq; by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self] at hq
          · simp only [Function.update_of_ne hqp] at hq
            rw [P.step_procState_ne C_p (pid, none) hqp]
            exact hSim.inCallWait q hq
        · intro q; simp [C_p', TwoProcObjProto.step, hdec, hna, hSim.activePending q]
        · simp [C_p', TwoProcObjProto.step, hdec, hna, hSim.objHistEq]
        · simp [C_p', TwoProcObjProto.step, hdec, hna, hSim.objNextEq]
      | halted =>
        simp only [TwoProcSATaskProto.StepEnabled, composeImplWithProto, hdec1,
          composedNextAct, hin, hnaEq, hna, Bool.false_eq_true, ↓reduceIte] at hen
        subst hen
        have hepEn : P.StepEnabled O [] C_p (pid, none) := by
          simp [TwoProcObjProto.StepEnabled, hdec, hna]
        have hstepP : P.step C_p (pid, none) = C_p := by
          simp [TwoProcObjProto.step, hdec, hna]
        have hstepC : (composeImplWithProto P Impl).step C_c (pid, none) = C_c := by
          simp only [TwoProcSATaskProto.step, composeImplWithProto, composedNextAct,
            hdec1, hin, hnaEq, hna, Bool.false_eq_true, ↓reduceIte]
          rfl
        rw [hstepC]
        exact ⟨C_p, C_i, some (pid, none), none, ⟨hepEn, hstepP.symm⟩, rfl,
          composedProgress_false hin, hSim⟩

private theorem composedSim_reachable {n : ℕ} {V PRegIdx PRegVal : Type} [DecidableEq PRegIdx]
    {O T : PortedSpec n V} {P : TwoProcObjProto n V PRegIdx PRegVal}
    {Impl : ObjImplFromSATask O T} (hWF : ClientWellFormed P O []) (hV : ImplValid Impl)
    {inp : Fin 2 → V} {C_c : TwoProcSATaskConfig (composeImplWithProto P Impl)}
    (hC : (composeImplWithProto P Impl).ReachableAdm T inp C_c) :
    ∃ C_p C_i, ComposedSim P Impl inp C_c C_p C_i := by
  induction hC with
  | init => exact ⟨P.initConfig inp, ImplConfig.init Impl, composedSim_init P Impl inp⟩
  | @step C_c e _ hen ih =>
    rcases ih with ⟨C_p, C_i, hSim⟩
    rcases composedSim_step hWF hV hSim e hen with ⟨C_p', C_i', _, _, _, _, _, hSim'⟩
    exact ⟨C_p', C_i', hSim'⟩

private theorem satask_step_procState_ne {n : ℕ} {TaskCopy V RegIdx RegVal : Type}
    [DecidableEq TaskCopy] [DecidableEq RegIdx]
    (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal) (C : TwoProcSATaskConfig P)
    (e : Fin 2 × Option V) {q : Fin 2} (hne : q ≠ e.1) :
    (P.step C e).procState q = C.procState q := by
  simp only [TwoProcSATaskProto.step]
  cases P.decided (C.procState e.1) with
  | some _ => rfl
  | none =>
    cases P.nextAct e.1 (C.procState e.1) with
    | writeReg _ _ | readReg _ | invTask _ _ | decide _ => simp [Function.update_of_ne hne]
    | halted => rfl
    | waitTask copy =>
      cases C.pending e.1 with
      | none => rfl
      | some tp =>
        cases e.2 with
        | none => rfl
        | some _ => by_cases hc : tp.2.1 = copy <;> simp [hc, Function.update_of_ne hne]

private noncomputable def compressIdx {α : Type} (g : ℕ → Option α)
    (hgInf : ∀ k, ∃ t ≥ k, (g t).isSome) : ℕ → ℕ
  | 0 => Nat.find (hgInf 0)
  | m + 1 => Nat.find (hgInf (compressIdx g hgInf m + 1))

private theorem compressIdx_isSome {α : Type} (g : ℕ → Option α)
    (hgInf : ∀ k, ∃ t ≥ k, (g t).isSome) (m : ℕ) :
    (g (compressIdx g hgInf m)).isSome := by
  cases m with
  | zero => exact (Nat.find_spec (hgInf 0)).2
  | succ m => exact (Nat.find_spec (hgInf (compressIdx g hgInf m + 1))).2

private theorem compressIdx_step_lt {α : Type} (g : ℕ → Option α)
    (hgInf : ∀ k, ∃ t ≥ k, (g t).isSome) (m : ℕ) :
    compressIdx g hgInf m < compressIdx g hgInf (m + 1) := by
  have hge := (Nat.find_spec (hgInf (compressIdx g hgInf m + 1))).1
  simpa [compressIdx] using Nat.lt_of_succ_le hge

private theorem compressIdx_lt_of_lt {α : Type} (g : ℕ → Option α)
    (hgInf : ∀ k, ∃ t ≥ k, (g t).isSome) {m n : ℕ} (h : m < n) :
    compressIdx g hgInf m < compressIdx g hgInf n := by
  induction h with
  | refl => exact compressIdx_step_lt g hgInf m
  | step _ ih => exact lt_trans ih (compressIdx_step_lt g hgInf _)

private theorem compressIdx_mono {α : Type} (g : ℕ → Option α)
    (hgInf : ∀ k, ∃ t ≥ k, (g t).isSome) {m n : ℕ} (h : m ≤ n) :
    compressIdx g hgInf m ≤ compressIdx g hgInf n := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (compressIdx_lt_of_lt g hgInf hlt)

private theorem compressIdx_ge_id {α : Type} (g : ℕ → Option α)
    (hgInf : ∀ k, ∃ t ≥ k, (g t).isSome) (m : ℕ) :
    m ≤ compressIdx g hgInf m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (compressIdx_step_lt g hgInf m))

private theorem compressIdx_gap_none {α : Type} (g : ℕ → Option α)
    (hgInf : ∀ k, ∃ t ≥ k, (g t).isSome) :
    (∀ s < compressIdx g hgInf 0, g s = none) ∧
    (∀ m s, compressIdx g hgInf m < s → s < compressIdx g hgInf (m + 1) → g s = none) := by
  refine ⟨fun s hs => ?_, fun m s hlo hhi => ?_⟩
  · have hm : ¬ (s ≥ 0 ∧ (g s).isSome) := Nat.find_min (hgInf 0) hs
    cases hg : g s with
    | none => rfl
    | some _ => exact False.elim (hm ⟨Nat.zero_le _, by simp [hg]⟩)
  · have hm : ¬ (s ≥ compressIdx g hgInf m + 1 ∧ (g s).isSome) :=
      Nat.find_min (hgInf (compressIdx g hgInf m + 1)) hhi
    cases hg : g s with
    | none => rfl
    | some _ => exact False.elim (hm ⟨Nat.succ_le_of_lt hlo, by simp [hg]⟩)

private theorem compressIdx_surj {α : Type} (g : ℕ → Option α)
    (hgInf : ∀ k, ∃ t ≥ k, (g t).isSome) {t : ℕ} (ht : (g t).isSome) :
    ∃ m, compressIdx g hgInf m = t := by
  classical
  have hex : ∃ m, t ≤ compressIdx g hgInf m := ⟨t, compressIdx_ge_id g hgInf t⟩
  let m := Nat.find hex
  have hle : t ≤ compressIdx g hgInf m := Nat.find_spec hex
  refine ⟨m, Nat.le_antisymm ?_ hle⟩
  by_contra hlt
  have hlt' : t < compressIdx g hgInf m := Nat.lt_of_not_ge hlt
  have hgap := compressIdx_gap_none g hgInf
  cases hm : m with
  | zero =>
    rw [hm] at hlt'
    have hnone := hgap.1 t hlt'
    rw [hnone] at ht; simp at ht
  | succ m' =>
    have hltm : m' < m := by omega
    have hprev : ¬ (t ≤ compressIdx g hgInf m') := Nat.find_min hex hltm
    rw [hm] at hlt'
    have hnone := hgap.2 m' t (Nat.lt_of_not_ge hprev) hlt'
    rw [hnone] at ht; simp at ht

private theorem seq_stutter_eq {α β : Type} (g : ℕ → Option α) (X : ℕ → β)
    (hNone : ∀ t, g t = none → X (t + 1) = X t) :
    ∀ a d, (∀ s, a ≤ s → s < a + d → g s = none) → X (a + d) = X a
  | _, 0, _ => rfl
  | a, d + 1, h =>
    (hNone (a + d) (h (a + d) (Nat.le_add_right _ _) (Nat.lt_succ_self _))).trans
      (seq_stutter_eq g X hNone a d fun s hs₁ hs₂ =>
        h s hs₁ (lt_trans hs₂ (Nat.lt_succ_self _)))

private theorem compressIdx_zero_seq {α β : Type} (g : ℕ → Option α) (X : ℕ → β)
    (hgInf : ∀ k, ∃ t ≥ k, (g t).isSome) (hNone : ∀ t, g t = none → X (t + 1) = X t) :
    X (compressIdx g hgInf 0) = X 0 := by
  have h := seq_stutter_eq g X hNone 0 (compressIdx g hgInf 0) fun s _ hs =>
    (compressIdx_gap_none g hgInf).1 s (by simpa using hs)
  simpa using h

private theorem compressIdx_step_seq {α β : Type} (g : ℕ → Option α) (X : ℕ → β)
    (hgInf : ∀ k, ∃ t ≥ k, (g t).isSome) (hNone : ∀ t, g t = none → X (t + 1) = X t)
    (stepFn : β → α → β) (hSome : ∀ t a, g t = some a → X (t + 1) = stepFn (X t) a) (m : ℕ) :
    X (compressIdx g hgInf (m + 1)) =
      stepFn (X (compressIdx g hgInf m))
        ((g (compressIdx g hgInf m)).get (compressIdx_isSome g hgInf m)) := by
  have hlt := compressIdx_step_lt g hgInf m
  have hsm : g (compressIdx g hgInf m) =
      some ((g (compressIdx g hgInf m)).get (compressIdx_isSome g hgInf m)) := by simp
  have h1 := hSome (compressIdx g hgInf m) _ hsm
  have hstut := seq_stutter_eq g X hNone (compressIdx g hgInf m + 1)
    (compressIdx g hgInf (m + 1) - (compressIdx g hgInf m + 1)) fun s hs₁ hs₂ =>
      (compressIdx_gap_none g hgInf).2 m s (Nat.lt_of_succ_le hs₁) (by omega)
  have heq : compressIdx g hgInf m + 1 +
      (compressIdx g hgInf (m + 1) - (compressIdx g hgInf m + 1)) =
      compressIdx g hgInf (m + 1) := by omega
  rw [heq] at hstut
  exact hstut.trans h1

private theorem composed_step_inCall_preserved {n : ℕ} {V PRegIdx PRegVal : Type}
    [DecidableEq PRegIdx] {O T : PortedSpec n V} (P : TwoProcObjProto n V PRegIdx PRegVal)
    (Impl : ObjImplFromSATask O T) (C_c : TwoProcSATaskConfig (composeImplWithProto P Impl))
    (pid : Fin 2) (ro : Option V) (hnd : P.decided (C_c.procState pid).1 = none)
    (hin : (C_c.procState pid).2.1 = true)
    (hres : Impl.callResult (C_c.procState pid).2.2 = none) :
    (((composeImplWithProto P Impl).step C_c (pid, ro)).procState pid).2.1 = true := by
  cases hna : Impl.nextAct pid (C_c.procState pid).2.2 with
  | writeReg r rv =>
    simp [TwoProcSATaskProto.step, composeImplWithProto, hnd, composedNextAct,
      composedStepFn, hin, hres, hna, Function.update_self]
  | readReg r =>
    simp [TwoProcSATaskProto.step, composeImplWithProto, hnd, composedNextAct,
      composedStepFn, hin, hres, hna, Function.update_self]
  | invTask copy val =>
    simp [TwoProcSATaskProto.step, composeImplWithProto, hnd, composedNextAct,
      composedStepFn, hin, hres, hna, Function.update_self]
  | waitTask copy =>
    simp only [TwoProcSATaskProto.step, composeImplWithProto, hnd, composedNextAct,
      composedStepFn, hin, hres, hna, ↓reduceIte]
    cases C_c.pending pid with
    | none => simp [hin]
    | some tp =>
      cases ro with
      | none => simp [hin]
      | some u =>
        by_cases hc : tp.2.1 = copy <;> simp [hc, hin, Function.update_self]
  | decide _ | halted =>
    simp [TwoProcSATaskProto.step, composeImplWithProto, hnd, composedNextAct,
      hin, hres, hna]

private noncomputable def composedSimTrace {n : ℕ} {V PRegIdx PRegVal : Type} [DecidableEq PRegIdx]
    {O T : PortedSpec n V} {P : TwoProcObjProto n V PRegIdx PRegVal}
    {Impl : ObjImplFromSATask O T} (hWF : ClientWellFormed P O []) (hV : ImplValid Impl)
    {inp : Fin 2 → V} {run : ℕ → Fin 2 × Option V}
    {Cseq : ℕ → TwoProcSATaskConfig (composeImplWithProto P Impl)}
    (hC0 : Cseq 0 = (composeImplWithProto P Impl).initConfig inp)
    (hStep : ∀ t, (composeImplWithProto P Impl).StepEnabled T (Cseq t) (run t) ∧
      Cseq (t + 1) = (composeImplWithProto P Impl).step (Cseq t) (run t)) :
    (t : ℕ) → Σ' (C_p : TwoProcObjConfig P) (C_i : ImplConfig Impl),
      ComposedSim P Impl inp (Cseq t) C_p C_i
  | 0 => ⟨P.initConfig inp, ImplConfig.init Impl, hC0.symm ▸ composedSim_init P Impl inp⟩
  | t + 1 =>
    let acc := composedSimTrace hWF hV hC0 hStep t
    let hex := composedSim_step hWF hV acc.2.2 (run t) (hStep t).1
    ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex),
      (hStep t).2.symm ▸ (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec hex)))).2.2.2⟩

/-- **Theorem (`ComposeImpl`):** Composing a `ClientWellFormed` 2-consensus protocol `P` over `O`
with any valid implementation `Impl : ObjImplFromSATask O T` yields a `OneShotDisciplined`
2-consensus protocol over `T`. -/
theorem composed_solves_2consensus {n : ℕ} {V PRegIdx PRegVal : Type} [DecidableEq PRegIdx]
    {O T : PortedSpec n V} (P : TwoProcObjProto n V PRegIdx PRegVal)
    (Impl : ObjImplFromSATask O T) (hWF : ClientWellFormed P O []) (hV : ImplValid Impl)
    (hSol : P.Solves2Consensus O []) :
    (composeImplWithProto P Impl).OneShotDisciplined T ∧
    (composeImplWithProto P Impl).Solves2Consensus T := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
  · intro inp C_c pid hC hnd
    obtain ⟨C_p, C_i, hSim⟩ := composedSim_reachable hWF hV hC
    have hndP : P.decided (C_c.procState pid).1 = none := hnd
    cases hin : (C_c.procState pid).2.1 with
    | false =>
      simp only [composeImplWithProto, composedNextAct, hndP, hin, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro copy val hna
        cases hnaP : P.nextAct pid (C_c.procState pid).1 <;> rw [hnaP] at hna <;> cases hna
      · intro copy hna
        cases hnaP : P.nextAct pid (C_c.procState pid).1 <;> rw [hnaP] at hna <;> cases hna
    | true =>
      have hActNe : C_i.activeCall pid ≠ none := (hSim.inCallEq pid).1 hin
      cases hres : Impl.callResult (C_c.procState pid).2.2 with
      | some _ =>
        simp only [composeImplWithProto, composedNextAct, hndP, hin, hres, ↓reduceIte]
        refine ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      | none =>
        have hresI : Impl.callResult (C_i.procState pid) = none := (hSim.stateI pid) ▸ hres
        have hOS := hV.oneShot C_i pid hSim.reachI hActNe hresI
        simp only [composeImplWithProto, composedNextAct, hndP, hin, hres, ↓reduceIte]
        constructor
        · intro copy val hna
          cases hnaI : Impl.nextAct pid (C_c.procState pid).2.2 with
          | invTask copy' val' =>
            rw [hnaI] at hna
            injection hna with hcp hv; subst copy' val'
            rw [hSim.stateI pid] at hnaI
            simpa [hSim.taskPendEq, hSim.taskCalEq] using hOS.1 copy val hnaI
          | writeReg _ _ | readReg _ | waitTask _ | decide _ | halted =>
            rw [hnaI] at hna; cases hna
        · intro copy hna
          cases hnaI : Impl.nextAct pid (C_c.procState pid).2.2 with
          | waitTask copy' =>
            rw [hnaI] at hna
            injection hna with hcp; subst copy'
            rw [hSim.stateI pid] at hnaI
            simpa [hSim.taskPendEq] using hOS.2 copy hnaI
          | writeReg _ _ | readReg _ | invTask _ _ | decide _ | halted =>
            rw [hnaI] at hna; cases hna
  · intro inp C_c p q u v hC hp hq
    obtain ⟨C_p, _, hSim⟩ := composedSim_reachable hWF hV hC
    dsimp [composeImplWithProto] at hp hq
    rw [hSim.stateP p] at hp; rw [hSim.stateP q] at hq
    exact hSol.agreement inp C_p p q u v hSim.reachP hp hq
  · intro inp C_c p v hC hp
    obtain ⟨C_p, _, hSim⟩ := composedSim_reachable hWF hV hC
    dsimp [composeImplWithProto] at hp
    rw [hSim.stateP p] at hp
    exact hSol.validity inp C_p p v hSim.reachP hp
  · intro inp run Cseq hC0 hStep p hpInf
    classical
    let stepPair := composedSimTrace hWF hV hC0 hStep
    let CpSeq : ℕ → TwoProcObjConfig P := fun t => (stepPair t).1
    let CiSeq : ℕ → ImplConfig Impl := fun t => (stepPair t).2.1
    have hSimSeq : ∀ t, ComposedSim P Impl inp (Cseq t) (CpSeq t) (CiSeq t) :=
      fun t => (stepPair t).2.2
    let pStepSeq : ℕ → Option (Fin 2 × Option V) := fun t =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (composedSim_step hWF hV (hSimSeq t) (run t) (hStep t).1)))
    let iMoveSeq : ℕ → Option (ImplMove n V) := fun t =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (composedSim_step hWF hV (hSimSeq t) (run t) (hStep t).1))))
    have hRel : ∀ t,
        (match pStepSeq t with
         | none => CpSeq (t + 1) = CpSeq t
         | some ep => P.StepEnabled O [] (CpSeq t) ep ∧ CpSeq (t + 1) = P.step (CpSeq t) ep) ∧
        (match iMoveSeq t with
         | none => CiSeq (t + 1) = CiSeq t
         | some m => ImplEnabled Impl (CiSeq t) m ∧
             CiSeq (t + 1) = (CiSeq t).applyMove Impl m) ∧
        ComposedProgress P Impl (Cseq t) (CpSeq t) (CiSeq t) (run t).1
          (pStepSeq t) (iMoveSeq t) := fun t => by
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (composedSim_step hWF hV (hSimSeq t) (run t) (hStep t).1))))
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
    by_contra hNoDec
    have hNoDecP : ∀ t, P.decided ((CpSeq t).procState p) = none := by
      intro t
      have ht : ¬ (P.decided ((CpSeq t).procState p)).isSome := by
        intro hs
        apply hNoDec
        refine ⟨t, ?_⟩
        dsimp [composeImplWithProto]
        rw [(hSimSeq t).stateP p]
        exact hs
      cases hd : P.decided ((CpSeq t).procState p) with
      | none => rfl
      | some v => simp [hd] at ht
    by_cases hpPInf : ∀ k, ∃ t ≥ k, ∃ ep, pStepSeq t = some ep ∧ ep.1 = p
    · have hpStepInf : ∀ k, ∃ t ≥ k, (pStepSeq t).isSome := fun k => by
        obtain ⟨t, htk, ep, hps, _⟩ := hpPInf k
        exact ⟨t, htk, by simp [hps]⟩
      let idx := compressIdx pStepSeq hpStepInf
      let Cp' : ℕ → TwoProcObjConfig P := fun m => CpSeq (idx m)
      let pRun' : ℕ → Fin 2 × Option V := fun m =>
        (pStepSeq (idx m)).get (compressIdx_isSome pStepSeq hpStepInf m)
      have hNoneP : ∀ t, pStepSeq t = none → CpSeq (t + 1) = CpSeq t := fun t ht => by
        have := (hRel t).1; rw [ht] at this; exact this
      have hSomeP : ∀ t ep, pStepSeq t = some ep → CpSeq (t + 1) = P.step (CpSeq t) ep :=
        fun t ep ht => by have := (hRel t).1; rw [ht] at this; exact this.2
      have hCp0' : Cp' 0 = P.initConfig inp :=
        compressIdx_zero_seq pStepSeq CpSeq hpStepInf hNoneP
      have hStepP' : ∀ m, P.StepEnabled O [] (Cp' m) (pRun' m) ∧
          Cp' (m + 1) = P.step (Cp' m) (pRun' m) := fun m => by
        have hsm : pStepSeq (idx m) = some (pRun' m) := by simp [pRun']
        have hr := (hRel (idx m)).1
        rw [hsm] at hr
        exact ⟨hr.1, compressIdx_step_seq pStepSeq CpSeq hpStepInf hNoneP P.step hSomeP m⟩
      have hInfP' : ∀ k, ∃ m ≥ k, (pRun' m).1 = p := fun k => by
        obtain ⟨t, htk, ep, hps, hep⟩ := hpPInf (idx k)
        obtain ⟨m, hm⟩ := compressIdx_surj pStepSeq hpStepInf (t := t) (by simp [hps])
        have hkm : k ≤ m := by
          by_contra hlt
          have hlt_val := compressIdx_lt_of_lt pStepSeq hpStepInf (Nat.lt_of_not_ge hlt)
          rw [hm] at hlt_val
          exact False.elim (Nat.not_le_of_lt hlt_val htk)
        have hpr : pRun' m = ep := by
          apply Option.some.inj
          calc some (pRun' m) = pStepSeq (idx m) := by simp [pRun']
            _ = pStepSeq t := by dsimp only [idx]; rw [hm]
            _ = some ep := hps
        exact ⟨m, hkm, hpr ▸ hep⟩
      obtain ⟨m, hmDec⟩ := hSol.waitFree inp pRun' Cp' hCp0' hStepP' p hInfP'
      rw [hNoDecP (idx m)] at hmDec; simp at hmDec
    · obtain ⟨t₀, ht₀⟩ : ∃ t₀, ∀ t ≥ t₀, ∀ ep, pStepSeq t = some ep → ep.1 ≠ p := by
        by_contra hno
        apply hpPInf
        intro k
        by_contra hkno
        exact hno ⟨k, fun t htk ep hps hep => hkno ⟨t, htk, ep, hps, hep⟩⟩
      obtain ⟨t₁, ht₁, hr₁⟩ := hpInf t₀
      have hNoPStep : ∀ t ≥ t₀, (run t).1 = p → pStepSeq t = none := fun t hge hrp => by
        cases hps : pStepSeq t with
        | none => rfl
        | some ep =>
          have hep := ((hRel t).2.2.1 ep hps).trans hrp
          exact False.elim (ht₀ t hge ep hps hep)
      have hInCall₁ : ((Cseq t₁).procState p).2.1 = true := by
        cases hbc : ((Cseq t₁).procState p).2.1 with
        | true => rfl
        | false =>
          have hprog := ((hRel t₁).2.2.2.2 (hr₁.symm ▸ hNoDecP t₁)).1 (hr₁.symm ▸ hbc)
          obtain ⟨ep, hep⟩ := hprog
          rw [hNoPStep t₁ ht₁ hr₁] at hep; cases hep
      have hInCallAll : ∀ d, ((Cseq (t₁ + d)).procState p).2.1 = true := by
        intro d
        induction d with
        | zero => exact hInCall₁
        | succ d ih =>
          by_cases hrp : (run (t₁ + d)).1 = p
          · have hprog := (hRel (t₁ + d)).2.2.2.2 (hrp.symm ▸ hNoDecP (t₁ + d))
            have hresNone : Impl.callResult ((CiSeq (t₁ + d)).procState p) = none := by
              by_contra hne
              obtain ⟨ep, hep⟩ := (hprog.2 (hrp.symm ▸ ih)).2 (hrp.symm ▸ hne)
              rw [hNoPStep (t₁ + d) (by omega) hrp] at hep; cases hep
            have hndC : P.decided (((Cseq (t₁ + d)).procState p).1) = none := by
              rw [(hSimSeq (t₁ + d)).stateP p]; exact hNoDecP (t₁ + d)
            have hresC : Impl.callResult (((Cseq (t₁ + d)).procState p).2.2) = none := by
              rw [(hSimSeq (t₁ + d)).stateI p]; exact hresNone
            rw [← Nat.add_assoc, (hStep (t₁ + d)).2]
            have hr' := hrp
            rcases hrun : run (t₁ + d) with ⟨pid_r, ro_r⟩
            have hpeq : pid_r = p := by simpa [hrun] using hr'
            subst hpeq
            exact composed_step_inCall_preserved P Impl (Cseq (t₁ + d)) pid_r ro_r hndC ih hresC
          · have hne : p ≠ (run (t₁ + d)).1 := fun heq => hrp heq.symm
            rw [← Nat.add_assoc, (hStep (t₁ + d)).2, satask_step_procState_ne _ _ _ hne]; exact ih
      have hiTaskInf : ∀ k, ∃ t ≥ k, ∃ ro, iMoveSeq t = some (.taskStep p ro) := fun k => by
        obtain ⟨t, htk, hrp⟩ := hpInf (max k t₁)
        have ht1 : t₁ ≤ t := le_trans (le_max_right _ _) htk
        have ht0 : t₀ ≤ t := le_trans ht₁ ht1
        have hInT : ((Cseq t).procState p).2.1 = true := by
          have := hInCallAll (t - t₁)
          have heq : t₁ + (t - t₁) = t := by omega
          rwa [heq] at this
        have hprog := ((hRel t).2.2.2.2 (hrp.symm ▸ hNoDecP t)).2 (hrp.symm ▸ hInT)
        have hresNone : Impl.callResult ((CiSeq t).procState p) = none := by
          by_contra hne
          obtain ⟨ep, hep⟩ := hprog.2 (hrp.symm ▸ hne)
          rw [hNoPStep t ht0 hrp] at hep; cases hep
        obtain ⟨ro, hro⟩ := hprog.1 (hrp.symm ▸ hresNone)
        exact ⟨t, le_trans (le_max_left _ _) htk, ro, hrp ▸ hro⟩
      have hiMoveInf : ∀ k, ∃ t ≥ k, (iMoveSeq t).isSome := fun k => by
        obtain ⟨t, htk, ro, hts⟩ := hiTaskInf k
        exact ⟨t, htk, by simp [hts]⟩
      let idxI := compressIdx iMoveSeq hiMoveInf
      let Ci' : ℕ → ImplConfig Impl := fun m => CiSeq (idxI m)
      let iMove' : ℕ → ImplMove n V := fun m =>
        (iMoveSeq (idxI m)).get (compressIdx_isSome iMoveSeq hiMoveInf m)
      have hNoneI : ∀ t, iMoveSeq t = none → CiSeq (t + 1) = CiSeq t := fun t ht => by
        have := (hRel t).2.1; rw [ht] at this; exact this
      have hSomeI : ∀ t m, iMoveSeq t = some m → CiSeq (t + 1) = (CiSeq t).applyMove Impl m :=
        fun t m ht => by have := (hRel t).2.1; rw [ht] at this; exact this.2
      have hCi0' : Ci' 0 = ImplConfig.init Impl :=
        compressIdx_zero_seq iMoveSeq CiSeq hiMoveInf hNoneI
      have hStepI' : ∀ m, ImplEnabled Impl (Ci' m) (iMove' m) ∧
          Ci' (m + 1) = (Ci' m).applyMove Impl (iMove' m) := fun m => by
        have hsm : iMoveSeq (idxI m) = some (iMove' m) := by simp [iMove']
        have hr := (hRel (idxI m)).2.1
        rw [hsm] at hr
        exact ⟨hr.1, compressIdx_step_seq iMoveSeq CiSeq hiMoveInf hNoneI
          (fun C m => C.applyMove Impl m) hSomeI m⟩
      obtain ⟨ro₁, hro₁⟩ := (fun h => h) (by
        have hprog := ((hRel t₁).2.2.2.2 (hr₁.symm ▸ hNoDecP t₁)).2 (hr₁.symm ▸ hInCall₁)
        have hresNone : Impl.callResult ((CiSeq t₁).procState p) = none := by
          by_contra hne
          obtain ⟨ep, hep⟩ := hprog.2 (hr₁.symm ▸ hne)
          rw [hNoPStep t₁ ht₁ hr₁] at hep; cases hep
        exact hr₁ ▸ hprog.1 (hr₁.symm ▸ hresNone))
      obtain ⟨m₁, hm₁⟩ := compressIdx_surj iMoveSeq hiMoveInf (t := t₁) (by simp [hro₁])
      have hActiveI' : ∀ m ≥ m₁, (Ci' m).activeCall p ≠ none := fun m hmm => by
        have hle : t₁ ≤ idxI m := by
          rw [← hm₁]; exact compressIdx_mono iMoveSeq hiMoveInf hmm
        have hInM : ((Cseq (idxI m)).procState p).2.1 = true := by
          have := hInCallAll (idxI m - t₁)
          have heq : t₁ + (idxI m - t₁) = idxI m := by omega
          rwa [heq] at this
        exact ((hSimSeq (idxI m)).inCallEq p).1 hInM
      have hTaskInfI' : ∀ k, ∃ m ≥ k, ∃ ro, iMove' m = .taskStep p ro := fun k => by
        obtain ⟨t, htk, ro, hts⟩ := hiTaskInf (idxI k)
        obtain ⟨m, hm⟩ := compressIdx_surj iMoveSeq hiMoveInf (t := t) (by simp [hts])
        have hkm : k ≤ m := by
          by_contra hlt
          have hlt_val := compressIdx_lt_of_lt iMoveSeq hiMoveInf (Nat.lt_of_not_ge hlt)
          rw [hm] at hlt_val
          exact False.elim (Nat.not_le_of_lt hlt_val htk)
        have him : iMove' m = .taskStep p ro := by
          apply Option.some.inj
          calc some (iMove' m) = iMoveSeq (idxI m) := by simp [iMove']
            _ = iMoveSeq t := by dsimp only [idxI]; rw [hm]
            _ = some (.taskStep p ro) := hts
        exact ⟨m, hkm, ro, him⟩
      obtain ⟨m₂, hm₂, hresSome⟩ := hV.waitFree Ci' iMove' p m₁ hCi0' hStepI' hActiveI' hTaskInfI'
      let t₂ := idxI m₂
      have ht2_ge_t1 : t₁ ≤ t₂ := by
        rw [← hm₁]; exact compressIdx_mono iMoveSeq hiMoveInf hm₂
      have hex3 := hpInf t₂
      let t₃ := Nat.find hex3
      have ht3_spec := Nat.find_spec hex3
      have hStateKeep : ∀ d, ∀ hle : t₂ + d ≤ t₃,
          (Cseq (t₂ + d)).procState p = (Cseq t₂).procState p := by
        intro d hle
        induction d with
        | zero => rfl
        | succ d ih =>
          have hlt : t₂ + d < t₃ := by omega
          have hne_run : (run (t₂ + d)).1 ≠ p := fun heq =>
            Nat.find_min hex3 hlt ⟨by omega, heq⟩
          rw [← Nat.add_assoc, (hStep (t₂ + d)).2, satask_step_procState_ne _ _ _ hne_run.symm]
          exact ih (by omega)
      have hState32 := hStateKeep (t₃ - t₂) (by omega)
      have heq3 : t₂ + (t₃ - t₂) = t₃ := by omega
      rw [heq3] at hState32
      have hIn3 : ((Cseq t₃).procState p).2.1 = true := by
        have := hInCallAll (t₃ - t₁)
        have heq : t₁ + (t₃ - t₁) = t₃ := by omega
        rwa [heq] at this
      have hresNe3 : Impl.callResult ((CiSeq t₃).procState p) ≠ none := by
        rw [← (hSimSeq t₃).stateI p, hState32, (hSimSeq t₂).stateI p]
        intro hnone
        change (Impl.callResult ((CiSeq (idxI m₂)).procState p)).isSome = true at hresSome
        rw [hnone] at hresSome; cases hresSome
      obtain ⟨ep, hep⟩ :=
        (((hRel t₃).2.2.2.2 (ht3_spec.2.symm ▸ hNoDecP t₃)).2
          (ht3_spec.2.symm ▸ hIn3)).2 (ht3_spec.2.symm ▸ hresNe3)
      rw [hNoPStep t₃ (by omega) ht3_spec.2] at hep; cases hep

/-- **Main Bridge (`Section 3`, `composeImplWithProto` × `saTask_2consensus_impossible`):**
No `ClientWellFormed` 2-consensus protocol `P` over an object `O` can have a valid wait-free
linearizable implementation from one-shot `(n, k)`-SA task `A*_{n,2}` (for `n ≥ 1`, `k ≥ 2`). -/
theorem no_impl_from_aStar_of_wellFormed_2consensus {n k : ℕ} {V : Type} [DecidableEq V]
    (hn : 1 ≤ n) (hk : 2 ≤ k) {a b : V} (hab : a ≠ b)
    {O : PortedSpec n V} {PRegIdx PRegVal : Type} [DecidableEq PRegIdx]
    (P : TwoProcObjProto n V PRegIdx PRegVal)
    (hWF : ClientWellFormed P O []) (hSol : P.Solves2Consensus O []) :
    ¬ ∃ Impl : ObjImplFromSATask O (aStarPortedSpec n V), ImplValid Impl := by
  rintro ⟨Impl, hV⟩
  obtain ⟨hDisc, hCompSol⟩ := composed_solves_2consensus P Impl hWF hV hSol
  exact (saTask_2consensus_impossible (k := k) hn hk hab (composeImplWithProto P Impl) hDisc).2
    hCompSol

end ConsensusAndComposition

/-! ## Section 2: Oblivious Notice Relation, `Observation 12`, `IsGoodObliv`, and `Lemma 14` -/

section ObliviousNoticeAndLemma14

/-- Under obliviousness, two sequential extensions of port-equivalent prefixes with the same input
value produce identical response values regardless of ports. -/
theorem obliv_stripPorts_det {n : ℕ} {V : Type} {O : PortedSpec n V}
    (hobl : IsOblivious O) {S₁ S₂ : SeqExec n V} (hst : stripPorts S₁ = stripPorts S₂)
    {p₁ p₂ : Fin n} {v u₁ u₂ : V}
    (h₁ : validSeq O (S₁ ++ [(p₁, v, u₁)])) (h₂ : validSeq O (S₂ ++ [(p₂, v, u₂)])) :
    u₁ = u₂ := by
  have h₁' : validSeq O (S₂ ++ [(p₁, v, u₁)]) := by
    refine (hobl (S₁ ++ [(p₁, v, u₁)]) (S₂ ++ [(p₁, v, u₁)]) ?_).1 h₁
    simp only [stripPorts, List.map_append] at hst ⊢
    rw [hst]
  have h₁'' : validSeq O (S₂ ++ [(p₂, v, u₁)]) :=
    isOblivious_implies_lastStepPortInvariant O hobl S₂ p₁ p₂ v u₁ h₁'
  exact seq_deterministic O h₁'' h₂

/-- Under obliviousness, changing the ports of two consecutive trailing operations preserves
`validSeq`. -/
theorem obliv_two_port_swap {n : ℕ} {V : Type} {O : PortedSpec n V}
    (hobl : IsOblivious O) {S : SeqExec n V} {q₁ p₁ q₂ p₂ : Fin n} {b b' a a' : V}
    (h : validSeq O (S ++ [(q₁, b, b'), (p₁, a, a')])) :
    validSeq O (S ++ [(q₂, b, b'), (p₂, a, a')]) :=
  (hobl (S ++ [(q₁, b, b'), (p₁, a, a')]) (S ++ [(q₂, b, b'), (p₂, a, a')])
    (by simp [stripPorts])).1 h

/-- Oblivious notice relation after sequential prefix `S` (`Definition 11`, OPODIS 2019):
`a →_S b` (`a` notices `b` after `S`) when a sequential `ProposeSA(b)` immediately preceding
`ProposeSA(a)` changes `ProposeSA(a)`'s return value compared to invoking `ProposeSA(a)` directly
after `S`. Proposals `a` and `b` are unconstrained (`a = b` is permitted). -/
def NoticesOblivAfter {n : ℕ} {V : Type} (O : PortedSpec n V) (S : SeqExec n V)
    (a b : V) : Prop :=
  ∃ p q : Fin n, p ≠ q ∧
    ∀ b' a' a'' : V,
      validSeq O (S ++ [(q, b, b'), (p, a, a')]) →
      validSeq O (S ++ [(p, a, a'')]) →
      a' ≠ a''

/-- Uninitialized oblivious notice relation `a → b` (`NoticesOblivAfter O [] a b`). -/
def NoticesObliv {n : ℕ} {V : Type} (O : PortedSpec n V) (a b : V) : Prop :=
  NoticesOblivAfter O [] a b

/-- Under obliviousness and a valid prefix `S` (with `n ≥ 2`), `NoticesOblivAfter O S a b` is
port-independent and equivalent to the existence of a witnessing single-extension / two-extension
pair with differing outputs for `a`. -/
theorem noticesOblivAfter_iff_exists {n : ℕ} {V : Type} {O : PortedSpec n V}
    (hobl : IsOblivious O) (hn : 2 ≤ n) {S : SeqExec n V} (hS : validSeq O S) (a b : V) :
    NoticesOblivAfter O S a b ↔
      ∃ p q : Fin n, p ≠ q ∧ ∃ b' a' a'' : V,
        validSeq O (S ++ [(q, b, b'), (p, a, a')]) ∧
        validSeq O (S ++ [(p, a, a'')]) ∧ a' ≠ a'' := by
  let p0 : Fin n := ⟨0, by omega⟩
  let q0 : Fin n := ⟨1, by omega⟩
  have hpq0 : p0 ≠ q0 := by simp [p0, q0, Fin.ext_iff]
  constructor
  · rintro ⟨p, q, hpq, hnot⟩
    obtain ⟨b', hb'⟩ := seq_total O hS q b
    obtain ⟨a', ha'⟩ := seq_total O hb' p a
    obtain ⟨a'', ha''⟩ := seq_total O hS p a
    have htwo : validSeq O (S ++ [(q, b, b'), (p, a, a')]) := by
      simpa [List.append_assoc] using ha'
    exact ⟨p, q, hpq, b', a', a'', htwo, ha'', hnot b' a' a'' htwo ha''⟩
  · rintro ⟨p, q, hpq, b', a', a'', htwo, ha'', hne⟩
    refine ⟨p0, q0, hpq0, fun b₁ a₁ a₁'' htwo₁ ha₁'' => ?_⟩
    have htwo_sw : validSeq O (S ++ [(q, b, b₁), (p, a, a₁)]) :=
      obliv_two_port_swap hobl htwo₁
    have hpre₁ : validSeq O ((S ++ [(q, b, b₁)]) ++ [(p, a, a₁)]) := by
      simpa [List.append_assoc] using htwo_sw
    have hpre : validSeq O ((S ++ [(q, b, b')]) ++ [(p, a, a')]) := by
      simpa [List.append_assoc] using htwo
    have hb_eq : b₁ = b' :=
      seq_deterministic O (validSeq_prefix O hpre₁) (validSeq_prefix O hpre)
    subst hb_eq
    have ha₁_eq : a₁ = a' := seq_deterministic O hpre₁ hpre
    have ha₁''_eq : a₁'' = a'' := obliv_stripPorts_det hobl rfl ha₁'' ha''
    rw [ha₁_eq, ha₁''_eq]
    exact hne

/-- Port-universal elimination of `NoticesOblivAfter` under obliviousness. -/
theorem noticesOblivAfter_forall {n : ℕ} {V : Type} {O : PortedSpec n V}
    (hobl : IsOblivious O) {S : SeqExec n V} {a b : V} (hnot : NoticesOblivAfter O S a b)
    {p q : Fin n} {b' a' a'' : V}
    (h₁ : validSeq O (S ++ [(q, b, b'), (p, a, a')]))
    (h₂ : validSeq O (S ++ [(p, a, a'')])) :
    a' ≠ a'' := by
  rcases hnot with ⟨p₀, q₀, _, hfor⟩
  have h₁' : validSeq O (S ++ [(q₀, b, b'), (p₀, a, a')]) := obliv_two_port_swap hobl h₁
  have h₂' : validSeq O (S ++ [(p₀, a, a'')]) :=
    isOblivious_implies_lastStepPortInvariant O hobl S p p₀ a a'' h₂
  exact hfor b' a' a'' h₁' h₂'

/-- Port-universal elimination of `¬ NoticesOblivAfter` under obliviousness (`a' = a''`). -/
theorem not_noticesOblivAfter_eq {n : ℕ} {V : Type} {O : PortedSpec n V}
    (hobl : IsOblivious O) (hn : 2 ≤ n) {S : SeqExec n V} (hS : validSeq O S) {a b : V}
    (hno : ¬ NoticesOblivAfter O S a b) {p q : Fin n} {b' a' a'' : V}
    (h₁ : validSeq O (S ++ [(q, b, b'), (p, a, a')]))
    (h₂ : validSeq O (S ++ [(p, a, a'')])) :
    a' = a'' := by
  by_contra hne
  apply hno
  rw [noticesOblivAfter_iff_exists hobl hn hS a b]
  let p0 : Fin n := ⟨0, by omega⟩
  let q0 : Fin n := ⟨1, by omega⟩
  have hpq0 : p0 ≠ q0 := by simp [p0, q0, Fin.ext_iff]
  exact ⟨p0, q0, hpq0, b', a', a'', obliv_two_port_swap hobl h₁,
    isOblivious_implies_lastStepPortInvariant O hobl S p p0 a a'' h₂, hne⟩

/-- Uninitialized response identity: in an oblivious DLSA, any single operation `[(p, a, a'')]`
returns `a'' = a` (`SeqValidity`). -/
theorem obliv_first_resp_eq {n k : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n k V)
    {p : Fin n} {a a'' : V} (h : validSeq O.toPortedSpec [(p, a, a'')]) :
    a'' = a := by
  have hv := O.seq_validity [(p, a, a'')] h
  simp only [SeqValidity, SeqValidityFrom, List.not_mem_nil, or_false] at hv
  exact hv.1

/-- **`Observation 12` (OPODIS 2019, §3):**
For distinct proposals `a ≠ b` on an oblivious `(n, k)`-DLSA with `n ≥ 2`:
1. `a → b` iff `(b, b)(a, b)` is valid on all ports `q, p`;
2. `a ↛ b` iff `(b, b)(a, a)` is valid on all ports `q, p`. -/
theorem observation12 {n k : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n k V)
    (hobl : IsOblivious O.toPortedSpec) (hn : 2 ≤ n) {a b : V} (hab : a ≠ b) :
    (NoticesObliv O.toPortedSpec a b ↔
      ∀ q p : Fin n, validSeq O.toPortedSpec [(q, b, b), (p, a, b)]) ∧
    (¬ NoticesObliv O.toPortedSpec a b ↔
      ∀ q p : Fin n, validSeq O.toPortedSpec [(q, b, b), (p, a, a)]) := by
  let p0 : Fin n := ⟨0, by omega⟩
  let q0 : Fin n := ⟨1, by omega⟩
  have hpq0 : p0 ≠ q0 := by simp [p0, q0, Fin.ext_iff]
  have hInit : validSeq O.toPortedSpec [] := trivial
  obtain ⟨b', hb'⟩ := seq_total O.toPortedSpec hInit q0 b
  obtain ⟨a', ha'⟩ := seq_total O.toPortedSpec hb' p0 a
  have htwo : validSeq O.toPortedSpec [(q0, b, b'), (p0, a, a')] := by simpa using ha'
  obtain ⟨hb_eq, ha_cases⟩ := observation10 O hobl htwo
  subst b'
  obtain ⟨a'', ha''⟩ := seq_total O.toPortedSpec hInit p0 a
  have ha''_eq : a'' = a := obliv_first_resp_eq O (by simpa using ha'')
  subst a''
  have ha1 : validSeq O.toPortedSpec [(p0, a, a)] := by simpa using ha''
  constructor
  · constructor
    · intro hnot q p
      have hne : a' ≠ a :=
        noticesOblivAfter_forall hobl hnot (by simpa using htwo) (by simpa using ha1)
      have ha'_eq : a' = b := ha_cases.elim id (fun h => False.elim (hne h))
      subst a'
      exact obliv_two_port_swap hobl (S := []) htwo
    · intro hval
      rw [NoticesObliv, noticesOblivAfter_iff_exists hobl hn hInit a b]
      exact ⟨p0, q0, hpq0, b, b, a, by simpa using hval q0 p0, by simpa using ha1, hab.symm⟩
  · constructor
    · intro hno q p
      have heq : a' = a :=
        not_noticesOblivAfter_eq hobl hn hInit hno (by simpa using htwo) (by simpa using ha1)
      subst heq
      exact obliv_two_port_swap hobl (S := []) htwo
    · intro hval hnot
      have hne : a ≠ a :=
        noticesOblivAfter_forall hobl hnot (by simpa using hval q0 p0) (by simpa using ha1)
      exact hne rfl

/-- Decidable-free dichotomy for `Observation 12` (`a ≠ b`): either `a → b` with `(b, b)(a, b)`
valid on all ports, or `a ↛ b` with `(b, b)(a, a)` valid on all ports. -/
theorem observation12_dichotomy {n k : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n k V)
    (hobl : IsOblivious O.toPortedSpec) (hn : 2 ≤ n) {a b : V} (hab : a ≠ b) :
    (NoticesObliv O.toPortedSpec a b ∧
      ∀ q p : Fin n, validSeq O.toPortedSpec [(q, b, b), (p, a, b)]) ∨
    (¬ NoticesObliv O.toPortedSpec a b ∧
      ∀ q p : Fin n, validSeq O.toPortedSpec [(q, b, b), (p, a, a)]) := by
  by_cases h : NoticesObliv O.toPortedSpec a b
  · exact Or.inl ⟨h, ((observation12 O hobl hn hab).1).1 h⟩
  · exact Or.inr ⟨h, ((observation12 O hobl hn hab).2).1 h⟩

/-- `Good` predicate for an oblivious `PortedSpec` (`Definition 13`, OPODIS 2019): there exists a
valid sequential prefix `S` and values `a, b` mutually noticing each other (`a →_S b` and
`b →_S a`). -/
def IsGoodObliv {n : ℕ} {V : Type} (O : PortedSpec n V) : Prop :=
  ∃ S : SeqExec n V, validSeq O S ∧ ∃ a b : V,
    NoticesOblivAfter O S a b ∧ NoticesOblivAfter O S b a

/-- If `O` is not good (`¬ IsGoodObliv O`), then `· →_S ·` is asymmetric on every valid prefix
`S` (including irreflexivity `¬ (b →_S b)`). -/
theorem not_good_obliv_not_symm {n : ℕ} {V : Type} {O : PortedSpec n V}
    (hNotGood : ¬ IsGoodObliv O) {S : SeqExec n V} (hS : validSeq O S) {a b : V}
    (hab : NoticesOblivAfter O S a b) : ¬ NoticesOblivAfter O S b a :=
  fun hba => hNotGood ⟨S, hS, a, b, hab, hba⟩

/-- **`Lemma 14` (OPODIS 2019, §3):**
Any `Good` oblivious specification `O` with `n ≥ 2` solves 2-consensus from `[]` via a
`ClientWellFormed` 2-process protocol (`twoOpConsensusProto` composed with `bga94UninitProto`). -/
theorem lemma14_obliv_good_solves_2consensus {n : ℕ} {V : Type} [DecidableEq V]
    (O : PortedSpec n V) (hobl : IsOblivious O) (hn : 2 ≤ n) (hGood : IsGoodObliv O) :
    CanSolve2Consensus O ∧
    ∃ (RegIdx RegVal : Type) (_ : DecidableEq RegIdx)
      (P : TwoProcObjProto n V RegIdx RegVal),
      ClientWellFormed P O [] ∧ P.Solves2Consensus O [] := by
  rcases hGood with ⟨S₀, hS₀, a, b, hab, hba⟩
  let pi : Fin n := ⟨0, by omega⟩
  let pj : Fin n := ⟨1, by omega⟩
  have hne : pi ≠ pj := by simp [pi, pj, Fin.ext_iff]
  obtain ⟨a0, ha0⟩ := seq_total O hS₀ pi a
  obtain ⟨b0, hb0⟩ := seq_total O hS₀ pj b
  obtain ⟨a00, ha00⟩ := seq_total O hb0 pi a
  obtain ⟨b00, hb00⟩ := seq_total O ha0 pj b
  have h1 : validSeq O (S₀ ++ [(pj, b, b0), (pi, a, a00)]) := by
    simpa [List.append_assoc] using ha00
  have h2 : validSeq O (S₀ ++ [(pi, a, a0), (pj, b, b00)]) := by
    simpa [List.append_assoc] using hb00
  have ha_ne : a0 ≠ a00 :=
    (noticesOblivAfter_forall hobl hab h1 ha0).symm
  have hb_ne : b0 ≠ b00 :=
    (noticesOblivAfter_forall hobl hba h2 hb0).symm
  have hInit := twoOpConsensusProto_solves_2consensus O hS₀ hne ha_ne hb_ne h2 h1
  let P_uninit := bga94UninitProto S₀ (twoOpConsensusProto pi pj a a0 b b0)
  have hSol := bga94_solves_2consensus O hS₀ (twoOpConsensusProto pi pj a a0 b b0) hInit
  have hWF := bga94_clientWellFormed O S₀ (twoOpConsensusProto pi pj a a0 b b0)
    (twoOpConsensusProto_bgaPortSafe hne a a0 b b0)
  exact ⟨⟨BgaReg TwoOpReg, BgaVal V (Option V), inferInstance, P_uninit, hSol⟩,
    ⟨BgaReg TwoOpReg, BgaVal V (Option V), inferInstance, P_uninit, hWF, hSol⟩⟩

end ObliviousNoticeAndLemma14

/-! ## Section 3: Shared Three-Operation Consensus Gadget and Classification -/

section ThreeOpGadget

/-- Register indices for `threeOpConsensusProto`: two `Option V` proposal registers (`rp`, `rq`). -/
inductive ThreeOpReg where
  | rp
  | rq
  deriving DecidableEq

/-- Local process state for `threeOpConsensusProto` (unifying `Lemma 17` and `Theorem 19`). -/
inductive ThreeOpState (V : Type) where
  | pWrite (vp : V)
  | pInv (vp : V)
  | pWait (vp : V)
  | pReadOwn (vp : V)
  | pReadOther (vp : V)
  | qWrite (vq : V)
  | qInv1 (vq : V)
  | qWait1 (vq : V)
  | qInv2 (vq : V)
  | qWait2 (vq : V)
  | qReadOwn (vq : V)
  | qReadOther (vq : V)
  | decided (v : V)

/-- Decided-value projection for `ThreeOpState`. -/
def threeOpDecided {V : Type} : ThreeOpState V → Option V
  | .decided v => some v
  | _ => none

/-- Next protocol action for `threeOpConsensusProto` given process ID and state. -/
def threeOpNextAct {n : ℕ} {V : Type} (pi pj : Fin n) (opP opQ1 opQ2 : V) :
    Fin 2 → ThreeOpState V → TwoProcObjAct n V ThreeOpReg (Option V)
  | 0, .pWrite vp => .writeReg .rp (some vp)
  | 0, .pInv _ => .invObj pi opP
  | 0, .pWait _ => .waitResp
  | 0, .pReadOwn _ => .readReg .rp
  | 0, .pReadOther _ => .readReg .rq
  | 1, .qWrite vq => .writeReg .rq (some vq)
  | 1, .qInv1 _ => .invObj pj opQ1
  | 1, .qWait1 _ => .waitResp
  | 1, .qInv2 _ => .invObj pj opQ2
  | 1, .qWait2 _ => .waitResp
  | 1, .qReadOwn _ => .readReg .rq
  | 1, .qReadOther _ => .readReg .rp
  | _, _ => .halted

/-- Local state transition function for `threeOpConsensusProto`. -/
def threeOpStepFn {V : Type} [DecidableEq V] (opP : V) (qChooseP : V → Bool) :
    Fin 2 → ThreeOpState V → Option (Sum (Option V) V) → ThreeOpState V
  | _, .pWrite vp, _ => .pInv vp
  | _, .pInv vp, _ => .pWait vp
  | _, .pWait vp, some (.inr u) => if u = opP then .pReadOwn vp else .pReadOther vp
  | _, .pWait vp, _ => .pReadOwn vp
  | _, .pReadOwn _vp, some (.inl (some w)) => .decided w
  | _, .pReadOwn vp, _ => .decided vp
  | _, .pReadOther _vp, some (.inl (some w)) => .decided w
  | _, .pReadOther vp, _ => .decided vp
  | _, .qWrite vq, _ => .qInv1 vq
  | _, .qInv1 vq, _ => .qWait1 vq
  | _, .qWait1 vq, _ => .qInv2 vq
  | _, .qInv2 vq, _ => .qWait2 vq
  | _, .qWait2 vq, some (.inr u) => if qChooseP u then .qReadOther vq else .qReadOwn vq
  | _, .qWait2 vq, _ => .qReadOwn vq
  | _, .qReadOwn _vq, some (.inl (some w)) => .decided w
  | _, .qReadOwn vq, _ => .decided vq
  | _, .qReadOther _vq, some (.inl (some w)) => .decided w
  | _, .qReadOther vq, _ => .decided vq
  | _, .decided v, _ => .decided v

/-- Shared 3-operation 2-consensus protocol (`Lemma 17` and `Theorem 19`): process `0` proposes
`opP` on `pi`, checking `ret = opP`; process `1` proposes `opQ1` then `opQ2` on `pj`, choosing
`rp` iff `qChooseP ret = true`. -/
def threeOpConsensusProto {n : ℕ} {V : Type} [DecidableEq V] (pi pj : Fin n)
    (opP opQ1 opQ2 : V) (qChooseP : V → Bool) :
    TwoProcObjProto n V ThreeOpReg (Option V) where
  State := ThreeOpState V
  initReg _ := none
  initState pid v := if pid = 0 then .pWrite v else .qWrite v
  decided := threeOpDecided
  nextAct := threeOpNextAct pi pj opP opQ1 opQ2
  stepFn := threeOpStepFn opP qChooseP
  stepFn_decided_mono pid st res v hd := by
    cases st with
    | decided w => exact hd
    | pWrite _ | pInv _ | pWait _ | pReadOwn _ | pReadOther _
    | qWrite _ | qInv1 _ | qWait1 _ | qInv2 _ | qWait2 _ | qReadOwn _ | qReadOther _ =>
      simp [threeOpDecided] at hd

/-- Pending-invocation predicate for `BgaPortSafe` on `threeOpConsensusProto`. -/
def threeOpIsPending {V : Type} : Fin 2 → ThreeOpState V → Bool
  | 0, .pWait _ => true
  | 1, .qWait1 _ => true
  | 1, .qWait2 _ => true
  | _, _ => false

/-- `threeOpConsensusProto` satisfies `BgaPortSafe` on its assigned distinct ports `pi ≠ pj`. -/
def threeOpConsensusProto_bgaPortSafe {n : ℕ} {V : Type} [DecidableEq V]
    {pi pj : Fin n} (hne : pi ≠ pj) (opP opQ1 opQ2 : V) (qChooseP : V → Bool) :
    BgaPortSafe (threeOpConsensusProto pi pj opP opQ1 opQ2 qChooseP) pi pj where
  ports_ne := hne
  isPending := threeOpIsPending
  init_false pid v := by rcases fin2_cases pid with rfl | rfl <;> rfl
  inv_safe pid st port val _ hact := by
    rcases fin2_cases pid with rfl | rfl <;> cases st with
    | pInv _ | qInv1 _ | qInv2 _ =>
      first
      | (dsimp only [threeOpConsensusProto, threeOpNextAct] at hact
         injection hact with hpt _; subst hpt; exact ⟨rfl, rfl, rfl⟩)
      | (dsimp only [threeOpConsensusProto, threeOpNextAct] at hact; cases hact)
    | pWrite _ | pWait _ | pReadOwn _ | pReadOther _
    | qWrite _ | qWait1 _ | qWait2 _ | qReadOwn _ | qReadOther _ | decided _ =>
      dsimp only [threeOpConsensusProto, threeOpNextAct] at hact; cases hact
  wait_safe pid st _ hact := by
    rcases fin2_cases pid with rfl | rfl <;> cases st with
    | pWait _ | qWait1 _ | qWait2 _ =>
      first | rfl | (dsimp only [threeOpConsensusProto, threeOpNextAct] at hact; cases hact)
    | pWrite _ | pInv _ | pReadOwn _ | pReadOther _
    | qWrite _ | qInv1 _ | qInv2 _ | qReadOwn _ | qReadOther _ | decided _ =>
      dsimp only [threeOpConsensusProto, threeOpNextAct] at hact; cases hact
  step_pending pid st res _ := by
    rcases fin2_cases pid with rfl | rfl <;> cases st with
    | pWait vp =>
      rcases res with _ | (ov | u)
      · rfl
      · cases ov <;> rfl
      · dsimp only [threeOpConsensusProto, threeOpNextAct, threeOpStepFn]
        by_cases hu : u = opP <;> simp [hu, threeOpIsPending]
    | qWait2 vq =>
      rcases res with _ | (ov | u)
      · rfl
      · cases ov <;> rfl
      · dsimp only [threeOpConsensusProto, threeOpNextAct, threeOpStepFn]
        by_cases hq : qChooseP u <;> simp [hq, threeOpIsPending]
    | pReadOwn _ | pReadOther _ | qReadOwn _ | qReadOther _ =>
      rcases res with _ | (ov | _)
      · rfl
      · cases ov <;> rfl
      · rfl
    | pWrite _ | pInv _ | qWrite _ | qInv1 _ | qWait1 _ | qInv2 _ | decided _ => rfl

/-- Decreasing per-process progress rank proving wait-freedom of `threeOpConsensusProto`. -/
def threeOpRank {V : Type} : Fin 2 → ThreeOpState V → ℕ
  | 0, .pWrite _ => 4
  | 0, .pInv _ => 3
  | 0, .pWait _ => 2
  | 0, .pReadOwn _ | 0, .pReadOther _ => 1
  | 1, .qWrite _ => 6
  | 1, .qInv1 _ => 5
  | 1, .qWait1 _ => 4
  | 1, .qInv2 _ => 3
  | 1, .qWait2 _ => 2
  | 1, .qReadOwn _ | 1, .qReadOther _ => 1
  | _, _ => 0

/-- Inductive phase invariant for process `0` (`pi`) in `threeOpConsensusProto`. -/
def threeOpPPhase {n : ℕ} {V : Type} (pi : Fin n) (opP : V) (inp : Fin 2 → V)
    (st : ThreeOpState V) (rp : Option V) (pend0 : Option (ℕ × Fin n × V))
    (H : List (ObjEvent n V)) : Prop :=
  match st with
  | .pWrite vp =>
    vp = inp 0 ∧ rp = none ∧ pend0 = none ∧
    (∀ id v, .inv id pi v ∉ H) ∧ (∀ id u, .resp id pi u ∉ H)
  | .pInv vp =>
    vp = inp 0 ∧ rp = some (inp 0) ∧ pend0 = none ∧
    (∀ id v, .inv id pi v ∉ H) ∧ (∀ id u, .resp id pi u ∉ H)
  | .pWait vp =>
    vp = inp 0 ∧ rp = some (inp 0) ∧
    (∃ id, pend0 = some (id, pi, opP) ∧ .inv id pi opP ∈ H) ∧
    (∀ id u, .resp id pi u ∉ H)
  | .pReadOwn vp =>
    vp = inp 0 ∧ rp = some (inp 0) ∧ pend0 = none ∧ ∃ id, .resp id pi opP ∈ H
  | .pReadOther vp =>
    vp = inp 0 ∧ rp = some (inp 0) ∧ pend0 = none ∧ ∃ id u, .resp id pi u ∈ H ∧ u ≠ opP
  | .decided w =>
    rp = some (inp 0) ∧ pend0 = none ∧
    ((w = inp 0 ∧ ∃ id, .resp id pi opP ∈ H) ∨
      (w = inp 1 ∧ ∃ id u, .resp id pi u ∈ H ∧ u ≠ opP))
  | _ => False

/-- Inductive phase invariant for process `1` (`pj`) in `threeOpConsensusProto`. -/
def threeOpQPhase {n : ℕ} {V : Type} (pj : Fin n) (opQ1 opQ2 : V) (qChooseP : V → Bool)
    (inp : Fin 2 → V) (st : ThreeOpState V) (rq : Option V) (pend1 : Option (ℕ × Fin n × V))
    (H : List (ObjEvent n V)) : Prop :=
  match st with
  | .qWrite vq =>
    vq = inp 1 ∧ rq = none ∧ pend1 = none ∧
    (∀ id v, .inv id pj v ∉ H) ∧ (∀ id u, .resp id pj u ∉ H)
  | .qInv1 vq =>
    vq = inp 1 ∧ rq = some (inp 1) ∧ pend1 = none ∧
    (∀ id v, .inv id pj v ∉ H) ∧ (∀ id u, .resp id pj u ∉ H)
  | .qWait1 vq =>
    vq = inp 1 ∧ rq = some (inp 1) ∧
    (∃ id1, pend1 = some (id1, pj, opQ1) ∧ .inv id1 pj opQ1 ∈ H ∧
      ∀ id v, .inv id pj v ∈ H → id = id1 ∧ v = opQ1) ∧
    (∀ id u, .resp id pj u ∉ H)
  | .qInv2 vq =>
    vq = inp 1 ∧ rq = some (inp 1) ∧ pend1 = none ∧
    (∃ id1 u1, .inv id1 pj opQ1 ∈ H ∧ .resp id1 pj u1 ∈ H ∧
      (∀ id v, .inv id pj v ∈ H → id = id1 ∧ v = opQ1) ∧ ∀ id u, .resp id pj u ∈ H → id = id1)
  | .qWait2 vq =>
    vq = inp 1 ∧ rq = some (inp 1) ∧
    (∃ id1 u1 id2, id1 ≠ id2 ∧ .inv id1 pj opQ1 ∈ H ∧ .resp id1 pj u1 ∈ H ∧
      pend1 = some (id2, pj, opQ2) ∧ .inv id2 pj opQ2 ∈ H ∧ Precedes H id1 id2 ∧
      (∀ id v, .inv id pj v ∈ H → (id = id1 ∧ v = opQ1) ∨ (id = id2 ∧ v = opQ2)) ∧
      (∀ id u, .resp id pj u ∈ H → id = id1))
  | .qReadOwn vq =>
    vq = inp 1 ∧ rq = some (inp 1) ∧ pend1 = none ∧
    (∃ id1 u1 id2 u2, id1 ≠ id2 ∧ .inv id1 pj opQ1 ∈ H ∧ .resp id1 pj u1 ∈ H ∧
      .inv id2 pj opQ2 ∈ H ∧ .resp id2 pj u2 ∈ H ∧ Precedes H id1 id2 ∧ qChooseP u2 = false ∧
      (∀ id v, .inv id pj v ∈ H → (id = id1 ∧ v = opQ1) ∨ (id = id2 ∧ v = opQ2)) ∧
      (∀ id u, .resp id pj u ∈ H → id = id1 ∨ id = id2))
  | .qReadOther vq =>
    vq = inp 1 ∧ rq = some (inp 1) ∧ pend1 = none ∧
    (∃ id1 u1 id2 u2, id1 ≠ id2 ∧ .inv id1 pj opQ1 ∈ H ∧ .resp id1 pj u1 ∈ H ∧
      .inv id2 pj opQ2 ∈ H ∧ .resp id2 pj u2 ∈ H ∧ Precedes H id1 id2 ∧ qChooseP u2 = true ∧
      (∀ id v, .inv id pj v ∈ H → (id = id1 ∧ v = opQ1) ∨ (id = id2 ∧ v = opQ2)) ∧
      (∀ id u, .resp id pj u ∈ H → id = id1 ∨ id = id2))
  | .decided w =>
    rq = some (inp 1) ∧ pend1 = none ∧
    (∃ id1 u1 id2 u2, id1 ≠ id2 ∧ .inv id1 pj opQ1 ∈ H ∧ .resp id1 pj u1 ∈ H ∧
      .inv id2 pj opQ2 ∈ H ∧ .resp id2 pj u2 ∈ H ∧ Precedes H id1 id2 ∧
      (∀ id v, .inv id pj v ∈ H → (id = id1 ∧ v = opQ1) ∨ (id = id2 ∧ v = opQ2)) ∧
      (∀ id u, .resp id pj u ∈ H → id = id1 ∨ id = id2) ∧
      ((w = inp 0 ∧ qChooseP u2 = true) ∨ (w = inp 1 ∧ qChooseP u2 = false)))
  | _ => False

/-- Appending an object event on ports other than `pi` preserves `threeOpPPhase`. -/
theorem threeOpPPhase_append {n : ℕ} {V : Type} {pi : Fin n} {opP : V}
    {inp : Fin 2 → V} {st : ThreeOpState V} {rp : Option V} {pend0 : Option (ℕ × Fin n × V)}
    {H : List (ObjEvent n V)} {ev : ObjEvent n V}
    (hnoInv : ∀ id v, ev = .inv id pi v → False)
    (hnoResp : ∀ id u, ev = .resp id pi u → False)
    (hp : threeOpPPhase pi opP inp st rp pend0 H) :
    threeOpPPhase pi opP inp st rp pend0 (H ++ [ev]) := by
  have hm : ∀ x, x ∈ H → x ∈ H ++ [ev] := fun _ hx => List.mem_append_left [ev] hx
  have hni : (∀ id v, .inv id pi v ∉ H) → ∀ id v, .inv id pi v ∉ H ++ [ev] := fun h id v hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h id v hx
    · simp only [List.mem_singleton] at hx; exact hnoInv id v hx.symm
  have hnr : (∀ id u, .resp id pi u ∉ H) → ∀ id u, .resp id pi u ∉ H ++ [ev] := fun h id u hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h id u hx
    · simp only [List.mem_singleton] at hx; exact hnoResp id u hx.symm
  cases st with
  | pWrite _ | pInv _ => exact ⟨hp.1, hp.2.1, hp.2.2.1, hni hp.2.2.2.1, hnr hp.2.2.2.2⟩
  | pWait _ => exact ⟨hp.1, hp.2.1, ⟨hp.2.2.1.choose, hp.2.2.1.choose_spec.1,
      hm _ hp.2.2.1.choose_spec.2⟩, hnr hp.2.2.2⟩
  | pReadOwn _ => exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.choose, hm _ hp.2.2.2.choose_spec⟩
  | pReadOther _ =>
    obtain ⟨id, u, hmem, hne⟩ := hp.2.2.2
    exact ⟨hp.1, hp.2.1, hp.2.2.1, id, u, hm _ hmem, hne⟩
  | decided _ =>
    rcases hp.2.2 with ⟨rfl, id, hmem⟩ | ⟨rfl, id, u, hmem, hne⟩
    · exact ⟨hp.1, hp.2.1, Or.inl ⟨rfl, id, hm _ hmem⟩⟩
    · exact ⟨hp.1, hp.2.1, Or.inr ⟨rfl, id, u, hm _ hmem, hne⟩⟩
  | _ => exact hp

/-- Appending an object event on ports other than `pj` preserves `threeOpQPhase`. -/
theorem threeOpQPhase_append {n : ℕ} {V : Type} {pj : Fin n} {opQ1 opQ2 : V}
    {qChooseP : V → Bool} {inp : Fin 2 → V} {st : ThreeOpState V} {rq : Option V}
    {pend1 : Option (ℕ × Fin n × V)} {H : List (ObjEvent n V)} {ev : ObjEvent n V}
    (hnoInv : ∀ id v, ev = .inv id pj v → False)
    (hnoResp : ∀ id u, ev = .resp id pj u → False)
    (hq : threeOpQPhase pj opQ1 opQ2 qChooseP inp st rq pend1 H) :
    threeOpQPhase pj opQ1 opQ2 qChooseP inp st rq pend1 (H ++ [ev]) := by
  have hm : ∀ x, x ∈ H → x ∈ H ++ [ev] := fun _ hx => List.mem_append_left [ev] hx
  have hni : (∀ id v, .inv id pj v ∉ H) → ∀ id v, .inv id pj v ∉ H ++ [ev] := fun h id v hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h id v hx
    · simp only [List.mem_singleton] at hx; exact hnoInv id v hx.symm
  have hnr : (∀ id u, .resp id pj u ∉ H) → ∀ id u, .resp id pj u ∉ H ++ [ev] := fun h id u hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h id u hx
    · simp only [List.mem_singleton] at hx; exact hnoResp id u hx.symm
  have hfInv : ∀ {P : ℕ → V → Prop}, (∀ id v, .inv id pj v ∈ H → P id v) →
      ∀ id v, .inv id pj v ∈ H ++ [ev] → P id v := fun h id v hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h id v hx
    · simp only [List.mem_singleton] at hx; exact False.elim (hnoInv id v hx.symm)
  have hfResp : ∀ {P : ℕ → Prop}, (∀ id u, .resp id pj u ∈ H → P id) →
      ∀ id u, .resp id pj u ∈ H ++ [ev] → P id := fun h id u hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h id u hx
    · simp only [List.mem_singleton] at hx; exact False.elim (hnoResp id u hx.symm)
  cases st with
  | qWrite _ | qInv1 _ => exact ⟨hq.1, hq.2.1, hq.2.2.1, hni hq.2.2.2.1, hnr hq.2.2.2.2⟩
  | qWait1 _ =>
    obtain ⟨id1, hp, hi, huni⟩ := hq.2.2.1
    exact ⟨hq.1, hq.2.1, ⟨id1, hp, hm _ hi, hfInv huni⟩, hnr hq.2.2.2⟩
  | qInv2 _ =>
    obtain ⟨id1, u1, hi, hr, huni, hunr⟩ := hq.2.2.2
    exact ⟨hq.1, hq.2.1, hq.2.2.1, id1, u1, hm _ hi, hm _ hr, hfInv huni, hfResp hunr⟩
  | qWait2 _ =>
    obtain ⟨id1, u1, id2, hne, hi1, hr1, hp, hi2, hpr, huni, hunr⟩ := hq.2.2
    exact ⟨hq.1, hq.2.1, id1, u1, id2, hne, hm _ hi1, hm _ hr1, hp, hm _ hi2,
      precedes_append_right hpr, hfInv huni, hfResp hunr⟩
  | qReadOwn _ =>
    obtain ⟨id1, u1, id2, u2, hne, hi1, hr1, hi2, hr2, hpr, hch, huni, hunr⟩ := hq.2.2.2
    exact ⟨hq.1, hq.2.1, hq.2.2.1, id1, u1, id2, u2, hne, hm _ hi1, hm _ hr1, hm _ hi2,
      hm _ hr2, precedes_append_right hpr, hch, hfInv huni, hfResp hunr⟩
  | qReadOther _ =>
    obtain ⟨id1, u1, id2, u2, hne, hi1, hr1, hi2, hr2, hpr, hch, huni, hunr⟩ := hq.2.2.2
    exact ⟨hq.1, hq.2.1, hq.2.2.1, id1, u1, id2, u2, hne, hm _ hi1, hm _ hr1, hm _ hi2,
      hm _ hr2, precedes_append_right hpr, hch, hfInv huni, hfResp hunr⟩
  | decided _ =>
    obtain ⟨id1, u1, id2, u2, hne, hi1, hr1, hi2, hr2, hpr, huni, hunr, hw⟩ := hq.2.2
    exact ⟨hq.1, hq.2.1, id1, u1, id2, u2, hne, hm _ hi1, hm _ hr1, hm _ hi2, hm _ hr2,
      precedes_append_right hpr, hfInv huni, hfResp hunr, hw⟩
  | _ => exact hq

/-- Combined reachable configuration invariant for `threeOpConsensusProto`. -/
structure ThreeOpInv {n : ℕ} {V : Type} [DecidableEq V] (pi pj : Fin n)
    (opP opQ1 opQ2 : V) (qChooseP : V → Bool) (inp : Fin 2 → V)
    (C : TwoProcObjConfig (threeOpConsensusProto pi pj opP opQ1 opQ2 qChooseP)) : Prop where
  pPhase : threeOpPPhase pi opP inp (C.procState 0) (C.regs .rp) (C.pending 0) C.hist
  qPhase : threeOpQPhase pj opQ1 opQ2 qChooseP inp (C.procState 1) (C.regs .rq) (C.pending 1) C.hist
  invIn : ∀ id pt v, .inv id pt v ∈ C.hist →
    (pt = pi ∧ v = opP ∧ C.regs .rp = some (inp 0)) ∨
    (pt = pj ∧ (v = opQ1 ∨ v = opQ2) ∧ C.regs .rq = some (inp 1))
  uniqPi : ∀ id₁ id₂ v₁ v₂, .inv id₁ pi v₁ ∈ C.hist → .inv id₂ pi v₂ ∈ C.hist → id₁ = id₂

/-- Extracts `opQ1`/`opQ2` operation-ID bounds and precedence on port `pj` from `threeOpQPhase`. -/
theorem threeOpQPhase_pj {n : ℕ} {V : Type} {pj : Fin n} {opQ1 opQ2 : V}
    {qChooseP : V → Bool} {inp : Fin 2 → V} {st : ThreeOpState V} {rq : Option V}
    {pend1 : Option (ℕ × Fin n × V)} {H : List (ObjEvent n V)}
    (hq : threeOpQPhase pj opQ1 opQ2 qChooseP inp st rq pend1 H) :
    ∃ id1 id2 : ℕ, id1 ≠ id2 ∧
      (∀ id v, .inv id pj v ∈ H → (id = id1 ∧ v = opQ1) ∨ (id = id2 ∧ v = opQ2)) ∧
      (∀ v, .inv id2 pj v ∈ H → (∃ u1, .resp id1 pj u1 ∈ H) ∧ Precedes H id1 id2) := by
  cases st with
  | qWrite _ | qInv1 _ =>
    exact ⟨0, 1, by omega, fun id v hm => False.elim (hq.2.2.2.1 id v hm),
      fun v hm => False.elim (hq.2.2.2.1 1 v hm)⟩
  | qWait1 _ =>
    obtain ⟨id1, _, _, huni⟩ := hq.2.2.1
    exact ⟨id1, id1 + 1, by omega, fun id v hm => Or.inl (huni id v hm),
      fun v hm => by have := (huni (id1 + 1) v hm).1; omega⟩
  | qInv2 _ =>
    obtain ⟨id1, u1, _, _, huni, _⟩ := hq.2.2.2
    exact ⟨id1, id1 + 1, by omega, fun id v hm => Or.inl (huni id v hm),
      fun v hm => by have := (huni (id1 + 1) v hm).1; omega⟩
  | qWait2 _ =>
    obtain ⟨id1, u1, id2, hne, _, hr1, _, _, hpr, huni, _⟩ := hq.2.2
    exact ⟨id1, id2, hne, huni, fun _ _ => ⟨⟨u1, hr1⟩, hpr⟩⟩
  | qReadOwn _ | qReadOther _ =>
    obtain ⟨id1, u1, id2, _, hne, _, hr1, _, _, hpr, _, huni, _⟩ := hq.2.2.2
    exact ⟨id1, id2, hne, huni, fun _ _ => ⟨⟨u1, hr1⟩, hpr⟩⟩
  | decided _ =>
    obtain ⟨id1, u1, id2, _, hne, _, hr1, _, _, hpr, huni, _, _⟩ := hq.2.2
    exact ⟨id1, id2, hne, huni, fun _ _ => ⟨⟨u1, hr1⟩, hpr⟩⟩
  | _ => exact False.elim hq

/-- Classifies linearized `threeOpConsensusProto` executions against distinguishing sequences
`h123`, `h213`, and `h231`. -/
theorem threeOp_lin_classify {n : ℕ} {V : Type} [DecidableEq V]
    {O : PortedSpec n V} {S₀ : SeqExec n V} {pi pj : Fin n} (hne : pi ≠ pj)
    {opP opQ1 opQ2 : V} {qChooseP : V → Bool}
    {rP1 rQ1_1 rQ2_1 rQ1_2 rP2 rQ2_2 rQ1_3 rQ2_3 rP3 : V}
    (hp1 : rP1 = opP) (hq21 : qChooseP rQ2_1 = true)
    (hp2 : rP2 ≠ opP) (hq22 : qChooseP rQ2_2 = false)
    (hp3 : rP3 ≠ opP) (hq23 : qChooseP rQ2_3 = false)
    (h123 : validSeq O (S₀ ++ [(pi, opP, rP1), (pj, opQ1, rQ1_1), (pj, opQ2, rQ2_1)]))
    (h213 : validSeq O (S₀ ++ [(pj, opQ1, rQ1_2), (pi, opP, rP2), (pj, opQ2, rQ2_2)]))
    (h231 : validSeq O (S₀ ++ [(pj, opQ1, rQ1_3), (pj, opQ2, rQ2_3), (pi, opP, rP3)]))
    {H : List (ObjEvent n V)} {rp rq : Option V} {v0 v1 : V}
    (hInvIn : ∀ id pt v, .inv id pt v ∈ H →
      (pt = pi ∧ v = opP ∧ rp = some v0) ∨ (pt = pj ∧ (v = opQ1 ∨ v = opQ2) ∧ rq = some v1))
    (hUniqPi : ∀ id₁ id₂ v₁ v₂, .inv id₁ pi v₁ ∈ H → .inv id₂ pi v₂ ∈ H → id₁ = id₂)
    {id1 id2 : ℕ} (hid12 : id1 ≠ id2)
    (hBound : ∀ id v, .inv id pj v ∈ H → (id = id1 ∧ v = opQ1) ∨ (id = id2 ∧ v = opQ2))
    (hPj2 : ∀ v, .inv id2 pj v ∈ H → (∃ u1, .resp id1 pj u1 ∈ H) ∧ Precedes H id1 id2)
    (W : Footnote2LinWitness O S₀ H) :
    (∀ id u, .resp id pi u ∈ H → u = opP ∨ (u ≠ opP ∧ rq = some v1)) ∧
    (∀ w, .resp id2 pj w ∈ H → (qChooseP w = true ∧ rp = some v0) ∨ qChooseP w = false) ∧
    (∀ idp u w, .resp idp pi u ∈ H → .resp id2 pj w ∈ H →
      (u = opP ∧ qChooseP w = true) ∨ (u ≠ opP ∧ qChooseP w = false)) := by
  let kind (e : ℕ × Fin n × V × V) : ℕ :=
    if e.2.1 = pi then 0 else if e.1 = id1 then 1 else 2
  have hklt : ∀ e, kind e < 3 := fun e => by dsimp [kind]; split_ifs <;> omega
  have hStepProp : ∀ e ∈ W.linSteps,
      (e.2.1 = pi ∧ e.2.2.1 = opP ∧ rp = some v0) ∨
      (e.2.1 = pj ∧ ((e.1 = id1 ∧ e.2.2.1 = opQ1) ∨
        (e.1 = id2 ∧ e.2.2.1 = opQ2 ∧ (∃ u1, .resp id1 pj u1 ∈ H) ∧ Precedes H id1 id2)) ∧
        rq = some v1) := fun e he => by
    have hm := W.inv_mem e he
    rcases hInvIn e.1 e.2.1 e.2.2.1 hm with ⟨hpi, hv, hrp⟩ | ⟨hpj, _, hrq⟩
    · exact Or.inl ⟨hpi, hv, hrp⟩
    · rcases hBound e.1 e.2.2.1 (hpj ▸ hm) with ⟨h1eq, hv1⟩ | ⟨h2eq, hv2⟩
      · exact Or.inr ⟨hpj, Or.inl ⟨h1eq, hv1⟩, hrq⟩
      · obtain ⟨hu1, hpr⟩ := hPj2 e.2.2.1 (h2eq ▸ hpj ▸ hm)
        exact Or.inr ⟨hpj, Or.inr ⟨h2eq, hv2, hu1, hpr⟩, hrq⟩
  have hKindInj : ∀ e₁ ∈ W.linSteps, ∀ e₂ ∈ W.linSteps,
      kind e₁ = kind e₂ → e₁.1 = e₂.1 := by
    intro e₁ he₁ e₂ he₂ hk
    rcases hStepProp e₁ he₁ with ⟨h1, _⟩ | ⟨h1, h1', _⟩ <;>
      rcases hStepProp e₂ he₂ with ⟨h2, _⟩ | ⟨h2, h2', _⟩
    · exact hUniqPi e₁.1 e₂.1 e₁.2.2.1 e₂.2.2.1 (h1 ▸ W.inv_mem e₁ he₁) (h2 ▸ W.inv_mem e₂ he₂)
    · exfalso; simp only [kind, h1, h2, hne.symm, ↓reduceIte] at hk; split_ifs at hk
    · exfalso; simp only [kind, h1, h2, hne.symm, ↓reduceIte] at hk; split_ifs at hk
    · rcases h1' with ⟨h1eq, _⟩ | ⟨h1eq, _⟩ <;> rcases h2' with ⟨h2eq, _⟩ | ⟨h2eq, _⟩
      · exact h1eq.trans h2eq.symm
      · exfalso; simp only [kind, h1, h2, hne.symm, h1eq, h2eq, hid12.symm, ↓reduceIte] at hk
        omega
      · exfalso; simp only [kind, h1, h2, hne.symm, h1eq, h2eq, hid12.symm, ↓reduceIte] at hk
        omega
      · exact h1eq.trans h2eq.symm
  have hBef : ∀ e ∈ W.linSteps, e.2.1 = pj → e.1 = id2 →
      ListBefore (W.linSteps.map Prod.fst) id1 id2 := by
    intro e he hpj hid
    have hm := W.inv_mem e he
    rw [hpj, hid] at hm
    obtain ⟨⟨u1, hr1⟩, hpr⟩ := hPj2 _ hm
    obtain ⟨v1', he1⟩ := W.resp_mem id1 pj u1 hr1
    have hr := W.real_time (id1, pj, v1', u1) he1 e he (by simpa [hid] using hpr)
    simpa [hid] using hr
  have hMemBef : ∀ xs (x y : ℕ), ListBefore xs x y → x ∈ xs ∧ y ∈ xs := by
    intro xs x y hb
    induction xs with
    | nil => cases hb
    | cons z zs ih =>
      rcases hb with ⟨rfl, hy⟩ | hr
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hy⟩
      · exact ⟨List.mem_cons_of_mem _ (ih hr).1, List.mem_cons_of_mem _ (ih hr).2⟩
  have hNoQ2Head : ∀ e rest, W.linSteps = e :: rest → ¬ (e.2.1 = pj ∧ e.1 = id2) := by
    intro e rest hls ⟨hpj, hid⟩
    have hlb := hBef e (hls ▸ List.mem_cons_self) hpj hid
    rw [hls, List.map_cons, ListBefore] at hlb
    rcases hlb with ⟨heq, _⟩ | hrest
    · exact hid12 (heq.symm.trans hid)
    · have hnd := W.nodup_ids; rw [hls, List.map_cons, List.nodup_cons] at hnd
      exact hnd.1 (hid ▸ (hMemBef _ _ _ hrest).2)
  have hPjOfId1 : ∀ {x : ℕ × Fin n × V × V}, x ∈ W.linSteps → x.1 = id1 →
      (∃ u1, .resp id1 pj u1 ∈ H) → x.2.1 = pj := by
    intro x hxm hxid ⟨u1, hr1⟩
    obtain ⟨v1', he1⟩ := W.resp_mem id1 pj u1 hr1
    have hidx : ∀ {l : List (ℕ × Fin n × V × V)}, (l.map Prod.fst).Nodup →
        ∀ a, a ∈ l → ∀ b, b ∈ l → a.1 = b.1 → a = b := by
      intro l hnd a ha b hb heq
      induction l with
      | nil => cases ha
      | cons z zs ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
        · rfl
        · exact False.elim (hnd.1 (heq ▸ List.mem_map.2 ⟨b, hb', rfl⟩))
        · exact False.elim (hnd.1 (heq.symm ▸ List.mem_map.2 ⟨a, ha', rfl⟩))
        · exact ih hnd.2 ha' hb'
    have hxeq := hidx W.nodup_ids x hxm (id1, pj, v1', u1) he1 hxid
    exact congrArg (fun t => t.2.1) hxeq
  have hNoFour : ∀ a b c d rest, W.linSteps = a :: b :: c :: d :: rest → False := by
    intro a b c d rest hls
    have hnd := W.nodup_ids; rw [hls] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    have hka : a ∈ W.linSteps := hls ▸ by simp
    have hkb : b ∈ W.linSteps := hls ▸ by simp
    have hkc : c ∈ W.linSteps := hls ▸ by simp
    have hkd : d ∈ W.linSteps := hls ▸ by simp
    have hab : kind a ≠ kind b := fun h => hnd.1.1 (hKindInj a hka b hkb h)
    have hac : kind a ≠ kind c := fun h => hnd.1.2.1 (hKindInj a hka c hkc h)
    have had : kind a ≠ kind d := fun h => hnd.1.2.2.1 (hKindInj a hka d hkd h)
    have hbc : kind b ≠ kind c := fun h => hnd.2.1.1 (hKindInj b hkb c hkc h)
    have hbd : kind b ≠ kind d := fun h => hnd.2.1.2.1 (hKindInj b hkb d hkd h)
    have hcd : kind c ≠ kind d := fun h => hnd.2.2.1.1 (hKindInj c hkc d hkd h)
    have ha3 := hklt a; have hb3 := hklt b; have hc3 := hklt c; have hd3 := hklt d
    omega
  have h1a : validSeq O (S₀ ++ [(pi, opP, rP1)]) :=
    validSeq_prefix O (by simpa [List.append_assoc] using h123)
  have h12 : validSeq O (S₀ ++ [(pi, opP, rP1), (pj, opQ1, rQ1_1)]) :=
    validSeq_prefix O (by simpa [List.append_assoc] using h123)
  have h2q : validSeq O (S₀ ++ [(pj, opQ1, rQ1_2)]) :=
    validSeq_prefix O (by simpa [List.append_assoc] using h213)
  have h21 : validSeq O (S₀ ++ [(pj, opQ1, rQ1_2), (pi, opP, rP2)]) :=
    validSeq_prefix O (by simpa [List.append_assoc] using h213)
  have h23 : validSeq O (S₀ ++ [(pj, opQ1, rQ1_3), (pj, opQ2, rQ2_3)]) :=
    validSeq_prefix O (by simpa [List.append_assoc] using h231)
  have hQ1det : rQ1_3 = rQ1_2 := seq_deterministic O
    (validSeq_prefix O (by simpa [List.append_assoc] using h231)) h2q
  have hLeadP : ∀ e rest, W.linSteps = e :: rest → e.2.1 = pi → e.2.2.2 = rP1 := by
    intro e rest hls hp
    rcases hStepProp e (hls ▸ List.mem_cons_self) with ⟨_, ha, _⟩ | ⟨hpj, _⟩
    · have hseq := W.seq_valid; rw [hls, List.map_cons] at hseq
      have he2 : e.2 = (pi, opP, e.2.2.2) := Prod.ext hp (Prod.ext ha rfl)
      rw [he2] at hseq
      exact seq_deterministic O (validSeq_prefix O (by simpa [List.append_assoc] using hseq)) h1a
    · exact False.elim (hne (hp.symm.trans hpj))
  have hLeadQ1 : ∀ e rest, W.linSteps = e :: rest → e.2.1 = pj →
      e.1 = id1 ∧ e.2.2.1 = opQ1 ∧ e.2.2.2 = rQ1_2 := by
    intro e rest hls hpj
    rcases hStepProp e (hls ▸ List.mem_cons_self) with ⟨hpi, _⟩ | ⟨_, hpr, _⟩
    · exact False.elim (hne (hpi.symm.trans hpj))
    · rcases hpr with ⟨h1eq, hv1⟩ | ⟨h2eq, _⟩
      · have hseq := W.seq_valid; rw [hls, List.map_cons] at hseq
        have he2 : e.2 = (pj, opQ1, e.2.2.2) := Prod.ext hpj (Prod.ext hv1 rfl)
        rw [he2] at hseq
        exact ⟨h1eq, hv1, seq_deterministic O
          (validSeq_prefix O (by simpa [List.append_assoc] using hseq)) h2q⟩
      · exact False.elim (hNoQ2Head e rest hls ⟨hpj, h2eq⟩)
  have hShape :
      ((∀ e ∈ W.linSteps, e.2.1 = pi → e.2.2.2 = rP1) ∧
       (∀ e ∈ W.linSteps, e.2.1 = pj → e.1 = id2 → e.2.2.2 = rQ2_1 ∧ rp = some v0)) ∨
      (rq = some v1 ∧
       (∀ e ∈ W.linSteps, e.2.1 = pi → e.2.2.2 = rP2 ∨ e.2.2.2 = rP3) ∧
       (∀ e ∈ W.linSteps, e.2.1 = pj → e.1 = id2 →
         e.2.2.2 = rQ2_2 ∨ e.2.2.2 = rQ2_3)) := by
    cases hls : W.linSteps with
    | nil => exact Or.inl ⟨(by intro _ hm; cases hm), (by intro _ hm; cases hm)⟩
    | cons a rest =>
      have hma : a ∈ W.linSteps := hls ▸ List.mem_cons_self
      have hnd := W.nodup_ids; rw [hls, List.map_cons, List.nodup_cons] at hnd
      rcases hStepProp a hma with ⟨hapi, haop, har⟩ | ⟨hapj, ha', hrq⟩
      · refine Or.inl ⟨fun e he hpi => ?_, fun e he hpj hid => ?_⟩
        · have heq := hUniqPi e.1 a.1 e.2.2.1 a.2.2.1
            (hpi ▸ W.inv_mem e (hls ▸ he)) (hapi ▸ W.inv_mem a hma)
          rcases List.mem_cons.1 he with hea | hm
          · rw [hea]; exact hLeadP a rest hls hapi
          · exact False.elim (hnd.1 (heq ▸ List.mem_map.2 ⟨e, hm, rfl⟩))
        · have hlb := hBef e (hls ▸ he) hpj hid
          cases hrest : rest with
          | nil =>
            rw [hrest] at he
            rcases List.mem_singleton.1 he with hea
            exact False.elim (hne (hapi.symm.trans (hea ▸ hpj)))
          | cons b rest2 =>
            have hab : a.1 ≠ b.1 := fun h => hnd.1 (h ▸ hrest ▸ List.mem_cons_self)
            have hmb : b ∈ W.linSteps := hls ▸ hrest ▸ List.mem_cons_of_mem _ List.mem_cons_self
            cases hrest2 : rest2 with
            | nil =>
              rw [hrest, hrest2] at he
              rw [hls, hrest, hrest2] at hlb
              rcases List.mem_cons.1 he with hea | he'
              · exact False.elim (hne (hapi.symm.trans (hea ▸ hpj)))
              · obtain heb : e = b := List.mem_singleton.1 he'
                simp only [List.map_cons, List.map_nil, ListBefore, List.mem_singleton] at hlb
                rcases hlb with ⟨ha1, _⟩ | ⟨_, hfls⟩ | hfls
                · rcases hStepProp b hmb with ⟨hbp, _⟩ | ⟨_, hb', _⟩
                  · exact False.elim (hne (hbp.symm.trans (heb ▸ hpj)))
                  · rcases hb' with ⟨hb1, _⟩ | ⟨_, _, hu1, _⟩
                    · exact False.elim (hid12 (hb1.symm.trans (heb ▸ hid)))
                    · exact False.elim (hne (hapi.symm.trans (hPjOfId1 hma ha1 hu1)))
                · cases hfls
                · exact False.elim hfls
            | cons c rest3 =>
              cases hrest3 : rest3 with
              | cons d rest4 =>
                exact False.elim (hNoFour a b c d rest4 (by rw [hls, hrest, hrest2, hrest3]))
              | nil =>
                have hnd2 := hnd.2; rw [hrest, List.map_cons, List.nodup_cons] at hnd2
                have hac : a.1 ≠ c.1 := fun h =>
                  hnd.1 (h ▸ hrest ▸ hrest2 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                have hbc : b.1 ≠ c.1 := fun h => hnd2.1 (h ▸ hrest2 ▸ List.mem_cons_self)
                have hmc : c ∈ W.linSteps := hls ▸ hrest ▸ hrest2 ▸
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                have hec : e = c := by
                  rw [hrest, hrest2, hrest3] at he
                  rw [hls, hrest, hrest2, hrest3] at hlb
                  rcases List.mem_cons.1 he with hea | he'
                  · exact False.elim (hne (hapi.symm.trans (hea ▸ hpj)))
                  · rcases List.mem_cons.1 he' with heb | he''
                    · simp only [List.map_cons, List.map_nil, ListBefore,
                        List.mem_cons] at hlb
                      rcases hlb with ⟨ha1, _⟩ | ⟨hb1, _⟩ | ⟨_, hfls⟩ | hfls
                      · rcases hStepProp b hmb with ⟨hbp, _⟩ | ⟨_, hb', _⟩
                        · exact False.elim (hne (hbp.symm.trans (heb ▸ hpj)))
                        · rcases hb' with ⟨hb1', _⟩ | ⟨_, _, hu1, _⟩
                          · exact False.elim (hid12 (hb1'.symm.trans (heb ▸ hid)))
                          · exact False.elim (hne (hapi.symm.trans (hPjOfId1 hma ha1 hu1)))
                      · exact False.elim (hid12 (hb1.symm.trans (heb ▸ hid)))
                      · cases hfls
                      · exact False.elim hfls
                    · exact List.mem_singleton.1 he''
                have hbpj : b.2.1 = pj ∧ b.1 = id1 ∧ b.2.2.1 = opQ1 := by
                  rcases hStepProp b hmb with ⟨hbpi, _⟩ | ⟨hbpj, hb', _⟩
                  · exact False.elim (hab (hUniqPi a.1 b.1 _ _
                      (hapi ▸ W.inv_mem a hma) (hbpi ▸ W.inv_mem b hmb)))
                  · rcases hb' with ⟨hb1, hbv⟩ | ⟨hb2, _⟩
                    · exact ⟨hbpj, hb1, hbv⟩
                    · exact False.elim (hbc (hb2.trans (hec ▸ hid).symm))
                have hcv : c.2.2.1 = opQ2 := by
                  rcases hStepProp c hmc with ⟨hpi, _⟩ | ⟨_, hc', _⟩
                  · exact False.elim (hne (hpi.symm.trans (hec ▸ hpj)))
                  · rcases hc' with ⟨hc1, _⟩ | ⟨_, hcv, _⟩
                    · exact False.elim (hid12 (hc1.symm.trans (hec ▸ hid)))
                    · exact hcv
                have har1 := hLeadP a [b, c] (by rw [hls, hrest, hrest2, hrest3]) hapi
                have hseq := W.seq_valid; rw [hls, hrest, hrest2, hrest3] at hseq
                have hae : a.2 = (pi, opP, rP1) := Prod.ext hapi (Prod.ext haop har1)
                have hpre3 : validSeq O (((S₀ ++ [a.2]) ++ [b.2]) ++ [c.2]) := by
                  simpa [List.append_assoc, List.map_cons] using hseq
                have hpre2 := validSeq_prefix O hpre3
                have hb2 : b.2 = (pj, opQ1, b.2.2.2) := Prod.ext hbpj.1 (Prod.ext hbpj.2.2 rfl)
                have hbe_pre : validSeq O ((S₀ ++ [(pi, opP, rP1)]) ++
                    [(pj, opQ1, b.2.2.2)]) := by
                  have h' := hpre2; rw [List.append_assoc, hae, hb2] at h'
                  simpa [List.append_assoc] using h'
                have hbr : b.2.2.2 = rQ1_1 := seq_deterministic O hbe_pre
                  (by simpa [List.append_assoc] using h12)
                have hbe : b.2 = (pj, opQ1, rQ1_1) := Prod.ext hbpj.1 (Prod.ext hbpj.2.2 hbr)
                have hce : c.2 = (pj, opQ2, c.2.2.2) := Prod.ext (hec ▸ hpj) (Prod.ext hcv rfl)
                have h3 : validSeq O ((S₀ ++ [(pi, opP, rP1), (pj, opQ1, rQ1_1)]) ++
                    [(pj, opQ2, c.2.2.2)]) := by
                  have h' := hpre3; rw [hae, hbe, hce] at h'
                  simpa [List.append_assoc] using h'
                have h123' : validSeq O ((S₀ ++ [(pi, opP, rP1), (pj, opQ1, rQ1_1)]) ++
                    [(pj, opQ2, rQ2_1)]) := by simpa [List.append_assoc] using h123
                rw [hec]; exact ⟨seq_deterministic O h3 h123', har⟩
      · obtain ⟨ha1, haq, har⟩ := hLeadQ1 a rest hls hapj
        refine Or.inr ⟨hrq, fun e he hpi => ?_, fun e he hpj hid => ?_⟩
        · cases hrest : rest with
          | nil =>
            rw [hrest] at he; obtain hea := List.mem_singleton.1 he
            exact False.elim (hne ((hea ▸ hpi).symm.trans hapj))
          | cons b rest2 =>
            have hab : a.1 ≠ b.1 := fun h => hnd.1 (h ▸ hrest ▸ List.mem_cons_self)
            have hmb : b ∈ W.linSteps := hls ▸ hrest ▸ List.mem_cons_of_mem _ List.mem_cons_self
            cases hrest2 : rest2 with
            | nil =>
              rw [hrest, hrest2] at he
              rcases List.mem_cons.1 he with hea | he'
              · exact False.elim (hne ((hea ▸ hpi).symm.trans hapj))
              · obtain heb : e = b := List.mem_singleton.1 he'
                rcases hStepProp b hmb with ⟨_, hbop, _⟩ | ⟨hbpj, _⟩
                · have hseq := W.seq_valid; rw [hls, hrest, hrest2] at hseq
                  have hae : a.2 = (pj, opQ1, rQ1_2) := Prod.ext hapj (Prod.ext haq har)
                  have hbe : b.2 = (pi, opP, b.2.2.2) :=
                    Prod.ext (heb ▸ hpi) (Prod.ext hbop rfl)
                  have h21a : validSeq O ((S₀ ++ [(pj, opQ1, rQ1_2)]) ++
                      [(pi, opP, b.2.2.2)]) := by
                    have h' : validSeq O ((S₀ ++ [a.2]) ++ [b.2]) := by
                      simpa [List.append_assoc, List.map_cons] using hseq
                    rw [hae, hbe] at h'; exact h'
                  rw [heb]; exact Or.inl
                    (seq_deterministic O h21a (by simpa [List.append_assoc] using h21))
                · exact False.elim (hne ((heb ▸ hpi).symm.trans hbpj))
            | cons c rest3 =>
              cases hrest3 : rest3 with
              | cons d rest4 =>
                exact False.elim (hNoFour a b c d rest4 (by rw [hls, hrest, hrest2, hrest3]))
              | nil =>
                have hnd2 := hnd.2; rw [hrest, List.map_cons, List.nodup_cons] at hnd2
                have hac : a.1 ≠ c.1 := fun h =>
                  hnd.1 (h ▸ hrest ▸ hrest2 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                have hbc : b.1 ≠ c.1 := fun h => hnd2.1 (h ▸ hrest2 ▸ List.mem_cons_self)
                have hmc : c ∈ W.linSteps := hls ▸ hrest ▸ hrest2 ▸
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                rw [hrest, hrest2, hrest3] at he
                rcases List.mem_cons.1 he with hea | he'
                · exact False.elim (hne ((hea ▸ hpi).symm.trans hapj))
                · rcases List.mem_cons.1 he' with heb | he''
                  · rcases hStepProp b hmb with ⟨_, hbop, _⟩ | ⟨hbpj, _⟩
                    · have hseq := W.seq_valid; rw [hls, hrest, hrest2, hrest3] at hseq
                      have hpre2 := validSeq_prefix O
                        (by simpa [List.append_assoc, List.map_cons] using hseq :
                          validSeq O (((S₀ ++ [a.2]) ++ [b.2]) ++ [c.2]))
                      have hae : a.2 = (pj, opQ1, rQ1_2) := Prod.ext hapj (Prod.ext haq har)
                      have hbe : b.2 = (pi, opP, b.2.2.2) :=
                        Prod.ext (heb ▸ hpi) (Prod.ext hbop rfl)
                      have h21a : validSeq O ((S₀ ++ [(pj, opQ1, rQ1_2)]) ++
                          [(pi, opP, b.2.2.2)]) := by
                        have h' := hpre2; rw [hae, hbe] at h'
                        simpa [List.append_assoc] using h'
                      rw [heb]; exact Or.inl
                        (seq_deterministic O h21a (by simpa [List.append_assoc] using h21))
                    · exact False.elim (hne ((heb ▸ hpi).symm.trans hbpj))
                  · obtain hec : e = c := List.mem_singleton.1 he''
                    rcases hStepProp c hmc with ⟨_, hcop, _⟩ | ⟨hcpj, _⟩
                    · rcases hStepProp b hmb with ⟨hbpi, _⟩ | ⟨hbpj, hb', _⟩
                      · exact False.elim (hbc (hUniqPi b.1 c.1 _ _
                          (hbpi ▸ W.inv_mem b hmb) ((hec ▸ hpi) ▸ W.inv_mem c hmc)))
                      · rcases hb' with ⟨hb1, _⟩ | ⟨_, hbv, _⟩
                        · exact False.elim (hab (ha1.trans hb1.symm))
                        · have hseq := W.seq_valid; rw [hls, hrest, hrest2, hrest3] at hseq
                          have hpre3 : validSeq O (((S₀ ++ [a.2]) ++ [b.2]) ++ [c.2]) := by
                            simpa [List.append_assoc, List.map_cons] using hseq
                          have hpre2 := validSeq_prefix O hpre3
                          have hae : a.2 = (pj, opQ1, rQ1_3) :=
                            Prod.ext hapj (Prod.ext haq (har.trans hQ1det.symm))
                          have hb2 : b.2 = (pj, opQ2, b.2.2.2) := Prod.ext hbpj (Prod.ext hbv rfl)
                          have hb_pre : validSeq O ((S₀ ++ [(pj, opQ1, rQ1_3)]) ++
                              [(pj, opQ2, b.2.2.2)]) := by
                            have h' := hpre2; rw [hae, hb2] at h'
                            simpa [List.append_assoc] using h'
                          have hbr : b.2.2.2 = rQ2_3 := seq_deterministic O hb_pre
                            (by simpa [List.append_assoc] using h23)
                          have hbe : b.2 = (pj, opQ2, rQ2_3) := Prod.ext hbpj (Prod.ext hbv hbr)
                          have hce : c.2 = (pi, opP, c.2.2.2) :=
                            Prod.ext (hec ▸ hpi) (Prod.ext hcop rfl)
                          have h3 : validSeq O ((S₀ ++ [(pj, opQ1, rQ1_3), (pj, opQ2, rQ2_3)]) ++
                              [(pi, opP, c.2.2.2)]) := by
                            have h' := hpre3; rw [hae, hbe, hce] at h'
                            simpa [List.append_assoc] using h'
                          rw [hec]; exact Or.inr
                            (seq_deterministic O h3 (by simpa [List.append_assoc] using h231))
                    · exact False.elim (hne ((hec ▸ hpi).symm.trans hcpj))
        · cases hrest : rest with
          | nil =>
            rw [hrest] at he; obtain hea := List.mem_singleton.1 he
            exact False.elim (hid12 (ha1.symm.trans (hea ▸ hid)))
          | cons b rest2 =>
            have hab : a.1 ≠ b.1 := fun h => hnd.1 (h ▸ hrest ▸ List.mem_cons_self)
            have hmb : b ∈ W.linSteps := hls ▸ hrest ▸ List.mem_cons_of_mem _ List.mem_cons_self
            cases hrest2 : rest2 with
            | nil =>
              rw [hrest, hrest2] at he
              rcases List.mem_cons.1 he with hea | he'
              · exact False.elim (hid12 (ha1.symm.trans (hea ▸ hid)))
              · obtain heb : e = b := List.mem_singleton.1 he'
                rcases hStepProp b hmb with ⟨hpi, _⟩ | ⟨_, hb', _⟩
                · exact False.elim (hne (hpi.symm.trans (heb ▸ hpj)))
                · rcases hb' with ⟨hb1, _⟩ | ⟨_, hbv, _⟩
                  · exact False.elim (hid12 (hb1.symm.trans (heb ▸ hid)))
                  · have hseq := W.seq_valid; rw [hls, hrest, hrest2] at hseq
                    have hae : a.2 = (pj, opQ1, rQ1_3) :=
                      Prod.ext hapj (Prod.ext haq (har.trans hQ1det.symm))
                    have hbe : b.2 = (pj, opQ2, b.2.2.2) :=
                      Prod.ext (heb ▸ hpj) (Prod.ext hbv rfl)
                    have h2a : validSeq O ((S₀ ++ [(pj, opQ1, rQ1_3)]) ++
                        [(pj, opQ2, b.2.2.2)]) := by
                      have h' : validSeq O ((S₀ ++ [a.2]) ++ [b.2]) := by
                        simpa [List.append_assoc, List.map_cons] using hseq
                      rw [hae, hbe] at h'; exact h'
                    rw [heb]; exact Or.inr
                      (seq_deterministic O h2a (by simpa [List.append_assoc] using h23))
            | cons c rest3 =>
              cases hrest3 : rest3 with
              | cons d rest4 =>
                exact False.elim (hNoFour a b c d rest4 (by rw [hls, hrest, hrest2, hrest3]))
              | nil =>
                have hnd2 := hnd.2; rw [hrest, List.map_cons, List.nodup_cons] at hnd2
                have hac : a.1 ≠ c.1 := fun h =>
                  hnd.1 (h ▸ hrest ▸ hrest2 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                have hbc : b.1 ≠ c.1 := fun h => hnd2.1 (h ▸ hrest2 ▸ List.mem_cons_self)
                have hmc : c ∈ W.linSteps := hls ▸ hrest ▸ hrest2 ▸
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                rw [hrest, hrest2, hrest3] at he
                rcases List.mem_cons.1 he with hea | he'
                · exact False.elim (hid12 (ha1.symm.trans (hea ▸ hid)))
                · rcases List.mem_cons.1 he' with heb | he''
                  · rcases hStepProp b hmb with ⟨hpi, _⟩ | ⟨_, hb', _⟩
                    · exact False.elim (hne (hpi.symm.trans (heb ▸ hpj)))
                    · rcases hb' with ⟨hb1, _⟩ | ⟨_, hbv, _⟩
                      · exact False.elim (hid12 (hb1.symm.trans (heb ▸ hid)))
                      · have hseq := W.seq_valid; rw [hls, hrest, hrest2, hrest3] at hseq
                        have hpre2 := validSeq_prefix O
                          (by simpa [List.append_assoc, List.map_cons] using hseq :
                            validSeq O (((S₀ ++ [a.2]) ++ [b.2]) ++ [c.2]))
                        have hae : a.2 = (pj, opQ1, rQ1_3) :=
                          Prod.ext hapj (Prod.ext haq (har.trans hQ1det.symm))
                        have hbe : b.2 = (pj, opQ2, b.2.2.2) :=
                          Prod.ext (heb ▸ hpj) (Prod.ext hbv rfl)
                        have h2a : validSeq O ((S₀ ++ [(pj, opQ1, rQ1_3)]) ++
                            [(pj, opQ2, b.2.2.2)]) := by
                          have h' := hpre2; rw [hae, hbe] at h'
                          simpa [List.append_assoc] using h'
                        rw [heb]; exact Or.inr
                          (seq_deterministic O h2a (by simpa [List.append_assoc] using h23))
                  · obtain hec : e = c := List.mem_singleton.1 he''
                    rcases hStepProp c hmc with ⟨hpi, _⟩ | ⟨_, hc', _⟩
                    · exact False.elim (hne (hpi.symm.trans (hec ▸ hpj)))
                    · rcases hc' with ⟨hc1, _⟩ | ⟨_, hcv, _⟩
                      · exact False.elim (hid12 (hc1.symm.trans (hec ▸ hid)))
                      · have hbpi : b.2.1 = pi ∧ b.2.2.1 = opP := by
                          rcases hStepProp b hmb with ⟨hpi, hbv, _⟩ | ⟨_, hb', _⟩
                          · exact ⟨hpi, hbv⟩
                          · rcases hb' with ⟨hb1, _⟩ | ⟨hb2, _⟩
                            · exact False.elim (hab (ha1.trans hb1.symm))
                            · exact False.elim (hbc (hb2.trans (hec ▸ hid).symm))
                        have hseq := W.seq_valid; rw [hls, hrest, hrest2, hrest3] at hseq
                        have hpre3 : validSeq O (((S₀ ++ [a.2]) ++ [b.2]) ++ [c.2]) := by
                          simpa [List.append_assoc, List.map_cons] using hseq
                        have hpre2 := validSeq_prefix O hpre3
                        have hae : a.2 = (pj, opQ1, rQ1_2) := Prod.ext hapj (Prod.ext haq har)
                        have hb2 : b.2 = (pi, opP, b.2.2.2) := Prod.ext hbpi.1 (Prod.ext hbpi.2 rfl)
                        have hb_pre : validSeq O ((S₀ ++ [(pj, opQ1, rQ1_2)]) ++
                            [(pi, opP, b.2.2.2)]) := by
                          have h' := hpre2; rw [hae, hb2] at h'
                          simpa [List.append_assoc] using h'
                        have hbr : b.2.2.2 = rP2 := seq_deterministic O hb_pre
                          (by simpa [List.append_assoc] using h21)
                        have hbe : b.2 = (pi, opP, rP2) := Prod.ext hbpi.1 (Prod.ext hbpi.2 hbr)
                        have hce : c.2 = (pj, opQ2, c.2.2.2) :=
                          Prod.ext (hec ▸ hpj) (Prod.ext hcv rfl)
                        have h3 : validSeq O ((S₀ ++ [(pj, opQ1, rQ1_2), (pi, opP, rP2)]) ++
                            [(pj, opQ2, c.2.2.2)]) := by
                          have h' := hpre3; rw [hae, hbe, hce] at h'
                          simpa [List.append_assoc] using h'
                        rw [hec]; exact Or.inl
                          (seq_deterministic O h3 (by simpa [List.append_assoc] using h213))
  refine ⟨?_, ?_, ?_⟩
  · intro id u hu
    obtain ⟨v, hv⟩ := W.resp_mem id pi u hu
    rcases hShape with ⟨hPi, _⟩ | ⟨hrq, hPi, _⟩
    · exact Or.inl ((hPi _ hv rfl).trans hp1)
    · refine Or.inr ⟨?_, hrq⟩
      rcases hPi _ hv rfl with rfl | rfl <;> assumption
  · intro w hw
    obtain ⟨v, hv⟩ := W.resp_mem id2 pj w hw
    rcases hShape with ⟨_, hQ2⟩ | ⟨_, _, hQ2⟩
    · obtain ⟨rfl, hrp⟩ := hQ2 _ hv rfl rfl
      exact Or.inl ⟨hq21, hrp⟩
    · refine Or.inr ?_
      rcases hQ2 _ hv rfl rfl with rfl | rfl <;> assumption
  · intro idp u w hu hw
    obtain ⟨vp, hvp⟩ := W.resp_mem idp pi u hu
    obtain ⟨v2, hv2⟩ := W.resp_mem id2 pj w hw
    rcases hShape with ⟨hPi, hQ2⟩ | ⟨_, hPi, hQ2⟩
    · have hw : w = rQ2_1 := (hQ2 _ hv2 rfl rfl).1
      exact Or.inl ⟨(hPi _ hvp rfl).trans hp1, by rw [hw]; exact hq21⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rcases hPi _ hvp rfl with rfl | rfl <;> assumption
      · rcases hQ2 _ hv2 rfl rfl with rfl | rfl <;> assumption

end ThreeOpGadget
