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
import PNP.PiovezanHT19ObliviousThreeTwoTheorem

/-!
# Oblivious `(3, 2)`-DLSA Consensus Separation and Sharpness Controls (OPODIS 2019, Section 3)

Completes Section 3 of:
- Felipe de Azevedo Piovezan, Vassos Hadzilacos, and Sam Toueg,
  *"On Deterministic Linearizable Set Agreement Objects"*,
  *23rd International Conference on Principles of Distributed Systems (OPODIS 2019)*,
  LIPIcs Vol. 153, Article No. 16, pp. 16:1–16:15,
  `doi:10.4230/LIPIcs.OPODIS.2019.16`.

## Contents

1. **Three-Operation Consensus Gadget Completion:**
   - `CanSolve2ConsensusWF`, `canSolve2Consensus_of_wf`, `canSolve2Consensus_and_wf_of_bgaSafe`.
   - `threeOpInv_of_reachable` and `threeOpConsensusProto_solves_2consensus`, completing
     `threeOpConsensusProto` from `PNP.PiovezanHT19ObliviousThreeTwoTheorem`.
2. **Oblivious `(3, 2)`-DLSA Theorems (`Lemmas 15–18`, `Theorem 19`, `Observation 20`,
   `Corollary 21`, `Theorem 22`):**
   - `lemma15_obliv_not_good_notice` and `lemma16_obliv_cycle` (`observation20_obliv_cycle`).
   - `lemma17_obliv_three_op_agreement` and `lemma18_obliv_third_op_v`.
   - `theorem19_oblivious_3_2_dlsa_solves_2consensus`,
     `corollary21_oblivious_n_2_dlsa_solves_2consensus`, and
     `theorem22_no_oblivious_dlsa_equiv_n_2_task`.
3. **Self-Notice and Two-Value Domain Sharpness Controls:**
   - `aStar_self_notice_witness`: explicit `b →_S b` self-notice witness on `aStarPortedSpec`.
   - `idPortedSpec`, `idDLSASpec`, and `idDLSASpec_no_2consensus`: proves that restricting the
     proposal domain to `|V| = 2` (`Bool`) admits an oblivious `(n, 2)`-DLSA object that
     cannot solve 2-consensus via any well-formed protocol.
-/

set_option autoImplicit false

namespace PNP.PiovezanHT19ObliviousSepTheorem

open PNP.PiovezanHT19DLSAModelCore
open PNP.PiovezanHT19InitAndTaskImpossCore
open PNP.PiovezanHT19TaskImpossibilityCore
open PNP.PiovezanHT19ObliviousThreeTwoTheorem

/-! ## Section 1: Three-Operation Consensus Protocol Correctness -/

section ThreeOpCompletion

/-- An object specification `O` solves 2-consensus from `[]` via a `ClientWellFormed`
2-process protocol. -/
def CanSolve2ConsensusWF {n : ℕ} {V : Type} (O : PortedSpec n V) : Prop :=
  ∃ (RegIdx RegVal : Type) (_ : DecidableEq RegIdx)
    (P : TwoProcObjProto n V RegIdx RegVal),
    ClientWellFormed P O [] ∧ P.Solves2Consensus O []

/-- Every `CanSolve2ConsensusWF` witness implies `CanSolve2Consensus`. -/
theorem canSolve2Consensus_of_wf {n : ℕ} {V : Type} {O : PortedSpec n V}
    (h : CanSolve2ConsensusWF O) : CanSolve2Consensus O := by
  rcases h with ⟨RegIdx, RegVal, inst, P, _, hSol⟩
  exact ⟨RegIdx, RegVal, inst, P, hSol⟩

/-- Any `BgaPortSafe` initialized protocol solving 2-consensus from `S₀` yields both
`CanSolve2Consensus` and `CanSolve2ConsensusWF` via `bga94UninitProto`. -/
theorem canSolve2Consensus_and_wf_of_bgaSafe {n : ℕ} {V RegIdx RegVal : Type}
    [DecidableEq RegIdx] {O : PortedSpec n V} {S₀ : SeqExec n V} (hS₀ : validSeq O S₀)
    {pi pj : Fin n} {P : TwoProcObjProto n V RegIdx RegVal}
    (hsafe : BgaPortSafe P pi pj) (hSol : P.Solves2Consensus O S₀) :
    CanSolve2Consensus O ∧ CanSolve2ConsensusWF O := by
  let P_uninit := bga94UninitProto S₀ P
  have hUninit := bga94_solves_2consensus O hS₀ P hSol
  have hWF := bga94_clientWellFormed O S₀ P hsafe
  exact ⟨⟨BgaReg RegIdx, BgaVal V RegVal, inferInstance, P_uninit, hUninit⟩,
    ⟨BgaReg RegIdx, BgaVal V RegVal, inferInstance, P_uninit, hWF, hUninit⟩⟩

private theorem fin2_eq_zero_or_one (pid : Fin 2) : pid = 0 ∨ pid = 1 := by
  rcases pid with ⟨i, hi⟩
  match i with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private theorem threeOpPPhase_append_inv_pj {n : ℕ} {V : Type} {pi pj : Fin n} (hne : pi ≠ pj)
    {opP : V} {inp : Fin 2 → V} {st : ThreeOpState V} {rp : Option V}
    {pend0 : Option (ℕ × Fin n × V)} {H : List (ObjEvent n V)} {id : ℕ} {v : V}
    (hp : threeOpPPhase pi opP inp st rp pend0 H) :
    threeOpPPhase pi opP inp st rp pend0 (H ++ [.inv id pj v]) :=
  threeOpPPhase_append
    (fun _ _ h => by injection h with _ hpt _; exact hne hpt.symm)
    (fun _ _ h => by cases h) hp

private theorem threeOpPPhase_append_resp_pj {n : ℕ} {V : Type} {pi pj : Fin n} (hne : pi ≠ pj)
    {opP : V} {inp : Fin 2 → V} {st : ThreeOpState V} {rp : Option V}
    {pend0 : Option (ℕ × Fin n × V)} {H : List (ObjEvent n V)} {id : ℕ} {u : V}
    (hp : threeOpPPhase pi opP inp st rp pend0 H) :
    threeOpPPhase pi opP inp st rp pend0 (H ++ [.resp id pj u]) :=
  threeOpPPhase_append
    (fun _ _ h => by cases h)
    (fun _ _ h => by injection h with _ hpt _; exact hne hpt.symm) hp

private theorem threeOpQPhase_append_inv_pi {n : ℕ} {V : Type} {pi pj : Fin n} (hne : pi ≠ pj)
    {opQ1 opQ2 : V} {qChooseP : V → Bool} {inp : Fin 2 → V} {st : ThreeOpState V}
    {rq : Option V} {pend1 : Option (ℕ × Fin n × V)} {H : List (ObjEvent n V)}
    {id : ℕ} {v : V}
    (hq : threeOpQPhase pj opQ1 opQ2 qChooseP inp st rq pend1 H) :
    threeOpQPhase pj opQ1 opQ2 qChooseP inp st rq pend1 (H ++ [.inv id pi v]) :=
  threeOpQPhase_append
    (fun _ _ h => by injection h with _ hpt _; exact hne hpt)
    (fun _ _ h => by cases h) hq

private theorem threeOpQPhase_append_resp_pi {n : ℕ} {V : Type} {pi pj : Fin n} (hne : pi ≠ pj)
    {opQ1 opQ2 : V} {qChooseP : V → Bool} {inp : Fin 2 → V} {st : ThreeOpState V}
    {rq : Option V} {pend1 : Option (ℕ × Fin n × V)} {H : List (ObjEvent n V)}
    {id : ℕ} {u : V}
    (hq : threeOpQPhase pj opQ1 opQ2 qChooseP inp st rq pend1 H) :
    threeOpQPhase pj opQ1 opQ2 qChooseP inp st rq pend1 (H ++ [.resp id pi u]) :=
  threeOpQPhase_append
    (fun _ _ h => by cases h)
    (fun _ _ h => by injection h with _ hpt _; exact hne hpt) hq

/-- Inductive reachability invariant for `threeOpConsensusProto`. -/
theorem threeOpInv_of_reachable {n : ℕ} {V : Type} [DecidableEq V]
    {O : PortedSpec n V} {S₀ : SeqExec n V} (hS₀ : validSeq O S₀)
    {pi pj : Fin n} (hne : pi ≠ pj) {opP opQ1 opQ2 : V} {qChooseP : V → Bool}
    {rP1 rQ1_1 rQ2_1 rQ1_2 rP2 rQ2_2 rQ1_3 rQ2_3 rP3 : V}
    (hp1 : rP1 = opP) (hq21 : qChooseP rQ2_1 = true)
    (hp2 : rP2 ≠ opP) (hq22 : qChooseP rQ2_2 = false)
    (hp3 : rP3 ≠ opP) (hq23 : qChooseP rQ2_3 = false)
    (h123 : validSeq O (S₀ ++ [(pi, opP, rP1), (pj, opQ1, rQ1_1), (pj, opQ2, rQ2_1)]))
    (h213 : validSeq O (S₀ ++ [(pj, opQ1, rQ1_2), (pi, opP, rP2), (pj, opQ2, rQ2_2)]))
    (h231 : validSeq O (S₀ ++ [(pj, opQ1, rQ1_3), (pj, opQ2, rQ2_3), (pi, opP, rP3)]))
    {inp : Fin 2 → V}
    {C : TwoProcObjConfig (threeOpConsensusProto pi pj opP opQ1 opQ2 qChooseP)}
    (hC : (threeOpConsensusProto pi pj opP opQ1 opQ2 qChooseP).ReachableAdm O S₀ inp C) :
    ThreeOpInv pi pj opP opQ1 opQ2 qChooseP inp C := by
  let P := threeOpConsensusProto pi pj opP opQ1 opQ2 qChooseP
  induction hC with
  | init =>
    refine ⟨?_, ?_, fun _ _ _ h => by simp [TwoProcObjProto.initConfig] at h,
      fun _ _ _ _ h => by simp [TwoProcObjProto.initConfig] at h⟩
    · simp [TwoProcObjProto.initConfig, threeOpConsensusProto, threeOpPPhase]
    · simp [TwoProcObjProto.initConfig, threeOpConsensusProto, threeOpQPhase]
  | @step C e hRC hen ih =>
    have hReachInv := P.reachableAdm_invariants O hS₀ inp hRC
    rcases e with ⟨pid, respOpt⟩
    rcases fin2_eq_zero_or_one pid with rfl | rfl
    · cases hs0 : C.procState 0 with
      | decided w =>
        have hStepEq : P.step C (0, respOpt) = C := by
          simp only [P, TwoProcObjProto.step, threeOpConsensusProto, threeOpDecided, hs0]; rfl
        rw [hStepEq]; exact ih
      | qWrite _ | qInv1 _ | qWait1 _ | qInv2 _ | qWait2 _ | qReadOwn _ | qReadOther _ =>
        have hp := ih.pPhase; simp only [threeOpPPhase, hs0] at hp
      | pWrite vp =>
        have hp := ih.pPhase; simp only [threeOpPPhase, hs0] at hp
        rcases hp with ⟨rfl, hRp, hP0, hNoInv, hNoResp⟩
        simp only [TwoProcObjProto.StepEnabled, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs0] at hen
        subst hen
        let C' := P.step C (0, none)
        have hF : C'.procState 0 = .pInv (inp 0) ∧ C'.procState 1 = C.procState 1 ∧
            C'.regs .rp = some (inp 0) ∧ C'.regs .rq = C.regs .rq ∧
            C'.pending = C.pending ∧ C'.hist = C.hist := by
          dsimp only [C', P]
          rw [TwoProcObjProto.step]
          simp only [threeOpConsensusProto, threeOpDecided, threeOpNextAct, threeOpStepFn, hs0]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            Function.update_self _ _ _, Function.update_of_ne (by rintro ⟨⟩) _ _,
            trivial, trivial⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hF.1, hF.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2]
          exact ⟨rfl, rfl, hP0, hNoInv, hNoResp⟩
        · rw [hF.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2]; exact ih.qPhase
        · intro id pt v hm; rw [hF.2.2.2.2.2] at hm
          rcases ih.invIn id pt v hm with ⟨rfl, rfl, _⟩ | ⟨rfl, hv, hRqOld⟩
          · exact Or.inl ⟨rfl, rfl, hF.2.2.1⟩
          · exact Or.inr ⟨rfl, hv, hF.2.2.2.1.trans hRqOld⟩
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂; rw [hF.2.2.2.2.2] at hm₁ hm₂
          exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
      | pInv vp =>
        have hp := ih.pPhase; simp only [threeOpPPhase, hs0] at hp
        rcases hp with ⟨rfl, hRp, hP0, hNoInv, hNoResp⟩
        simp only [TwoProcObjProto.StepEnabled, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs0] at hen
        rcases hen with ⟨rfl, _, _⟩
        let C' := P.step C (0, none)
        have hF : C'.procState 0 = .pWait (inp 0) ∧ C'.procState 1 = C.procState 1 ∧
            C'.regs = C.regs ∧ C'.pending 0 = some (C.nextId, pi, opP) ∧
            C'.pending 1 = C.pending 1 ∧ C'.hist = C.hist ++ [.inv C.nextId pi opP] := by
          dsimp only [C', P]
          rw [TwoProcObjProto.step]
          simp only [threeOpConsensusProto, threeOpDecided, threeOpNextAct, threeOpStepFn, hs0]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, Function.update_self _ _ _, Function.update_of_ne (by decide) _ _, trivial⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hF.1, hF.2.2.1]
          refine ⟨rfl, hRp, ⟨C.nextId, hF.2.2.2.1, ?_⟩, fun id u hm => ?_⟩
          · rw [hF.2.2.2.2.2]; exact List.mem_append_right _ List.mem_cons_self
          · rw [hF.2.2.2.2.2] at hm; rcases List.mem_append.1 hm with hm | hm
            · exact hNoResp id u hm
            · simp at hm
        · rw [hF.2.1, hF.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2]
          exact threeOpQPhase_append_inv_pi hne ih.qPhase
        · intro id pt v hm; rw [hF.2.2.2.2.2] at hm
          rcases List.mem_append.1 hm with hm | hm
          · rw [hF.2.2.1]; exact ih.invIn id pt v hm
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
            rcases hm with ⟨_, rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, hF.2.2.1 ▸ hRp⟩
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂; rw [hF.2.2.2.2.2] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
          · exact False.elim (hNoInv id₁ v₁ hm₁)
          · exact False.elim (hNoInv id₂ v₂ hm₂)
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁ hm₂
            exact hm₁.1.trans hm₂.1.symm
      | pWait vp =>
        have hp := ih.pPhase; simp only [threeOpPPhase, hs0] at hp
        rcases hp with ⟨rfl, hRp, ⟨id0, hPend0C, hInv0C⟩, hNoResp⟩
        simp only [TwoProcObjProto.StepEnabled, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs0] at hen
        rcases hen with ⟨⟨id', pt', v', u, hPendEq, rfl⟩, ⟨W'⟩⟩
        rw [hPend0C] at hPendEq; injection hPendEq with hEq
        have hid' : id' = id0 := (congrArg Prod.fst hEq).symm
        have hpt' : pt' = pi := (congrArg (fun x => x.2.1) hEq).symm
        subst id'; subst pt'
        let C' := P.step C (0, some u)
        have hF : C'.procState 0 =
              (if u = opP then .pReadOwn (inp 0) else .pReadOther (inp 0)) ∧
            C'.procState 1 = C.procState 1 ∧ C'.regs = C.regs ∧ C'.pending 0 = none ∧
            C'.pending 1 = C.pending 1 ∧ C'.hist = C.hist ++ [.resp id0 pi u] := by
          dsimp only [C', P]
          rw [TwoProcObjProto.step]
          simp only [threeOpConsensusProto, threeOpDecided, threeOpNextAct, threeOpStepFn,
            hs0, hPend0C]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, Function.update_self _ _ _, Function.update_of_ne (by decide) _ _, trivial⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · by_cases hua : u = opP
          · subst hua
            have hSt0' : C'.procState 0 = .pReadOwn (inp 0) := hF.1.trans (ite_eq_left rfl)
            rw [hSt0', hF.2.2.1, hF.2.2.2.1]
            refine ⟨rfl, hRp, rfl, id0, ?_⟩
            rw [hF.2.2.2.2.2]; exact List.mem_append_right _ List.mem_cons_self
          · have hSt0' : C'.procState 0 = .pReadOther (inp 0) := hF.1.trans (ite_eq_right hua)
            rw [hSt0', hF.2.2.1, hF.2.2.2.1]
            refine ⟨rfl, hRp, rfl, id0, u, ?_, hua⟩
            rw [hF.2.2.2.2.2]; exact List.mem_append_right _ List.mem_cons_self
        · rw [hF.2.1, hF.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2]
          exact threeOpQPhase_append_resp_pi hne ih.qPhase
        · intro id pt v hm; rw [hF.2.2.2.2.2] at hm
          rcases List.mem_append.1 hm with hm | hm
          · rw [hF.2.2.1]; exact ih.invIn id pt v hm
          · simp at hm
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂; rw [hF.2.2.2.2.2] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
          · simp at hm₂
          · simp at hm₁
          · simp at hm₁
      | pReadOwn vp =>
        have hp := ih.pPhase; simp only [threeOpPPhase, hs0] at hp
        rcases hp with ⟨rfl, hRp, hP0, ⟨id, hm⟩⟩
        simp only [TwoProcObjProto.StepEnabled, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs0] at hen
        subst hen
        let C' := P.step C (0, none)
        have hF : C'.procState 0 = .decided (inp 0) ∧ C'.procState 1 = C.procState 1 ∧
            C'.regs = C.regs ∧ C'.pending = C.pending ∧ C'.hist = C.hist := by
          dsimp only [C', P]
          rw [TwoProcObjProto.step]
          simp only [threeOpConsensusProto, threeOpDecided, threeOpNextAct, threeOpStepFn, hs0, hRp]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, trivial, trivial⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hF.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2]; exact ⟨hRp, hP0, Or.inl ⟨rfl, id, hm⟩⟩
        · rw [hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2]; exact ih.qPhase
        · rw [hF.2.2.1, hF.2.2.2.2]; exact ih.invIn
        · rw [hF.2.2.2.2]; exact ih.uniqPi
      | pReadOther vp =>
        have hp := ih.pPhase; simp only [threeOpPPhase, hs0] at hp
        rcases hp with ⟨rfl, hRp, hP0, ⟨id, u, hm, hua⟩⟩
        simp only [TwoProcObjProto.StepEnabled, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs0] at hen
        subst hen
        obtain ⟨W⟩ := hReachInv.1
        obtain ⟨id1, id2, hid12, hBound, hPj2⟩ := threeOpQPhase_pj ih.qPhase
        have hCl := threeOp_lin_classify hne hp1 hq21 hp2 hq22 hp3 hq23 h123 h213 h231
          ih.invIn ih.uniqPi hid12 hBound hPj2 W
        rcases hCl.1 id u hm with rfl | ⟨_, hRq⟩
        · exact False.elim (hua rfl)
        · let C' := P.step C (0, none)
          have hF : C'.procState 0 = .decided (inp 1) ∧ C'.procState 1 = C.procState 1 ∧
              C'.regs = C.regs ∧ C'.pending = C.pending ∧ C'.hist = C.hist := by
            dsimp only [C', P]
            rw [TwoProcObjProto.step]
            simp only [threeOpConsensusProto, threeOpDecided, threeOpNextAct, threeOpStepFn,
              hs0, hRq]
            exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
              trivial, trivial, trivial⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hF.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2]
            exact ⟨hRp, hP0, Or.inr ⟨rfl, id, u, hm, hua⟩⟩
          · rw [hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2]; exact ih.qPhase
          · rw [hF.2.2.1, hF.2.2.2.2]; exact ih.invIn
          · rw [hF.2.2.2.2]; exact ih.uniqPi
    · cases hs1 : C.procState 1 with
      | decided w =>
        have hStepEq : P.step C (1, respOpt) = C := by
          simp only [P, TwoProcObjProto.step, threeOpConsensusProto, threeOpDecided, hs1]; rfl
        rw [hStepEq]; exact ih
      | pWrite _ | pInv _ | pWait _ | pReadOwn _ | pReadOther _ =>
        have hq := ih.qPhase; simp only [threeOpQPhase, hs1] at hq
      | qWrite vq =>
        have hq := ih.qPhase; simp only [threeOpQPhase, hs1] at hq
        rcases hq with ⟨rfl, hRq, hP1, hNoInv, hNoResp⟩
        simp only [TwoProcObjProto.StepEnabled, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs1] at hen
        subst hen
        let C' := P.step C (1, none)
        have hF : C'.procState 1 = .qInv1 (inp 1) ∧ C'.procState 0 = C.procState 0 ∧
            C'.regs .rq = some (inp 1) ∧ C'.regs .rp = C.regs .rp ∧
            C'.pending = C.pending ∧ C'.hist = C.hist := by
          dsimp only [C', P]
          rw [TwoProcObjProto.step]
          simp only [threeOpConsensusProto, threeOpDecided, threeOpNextAct, threeOpStepFn, hs1]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            Function.update_self _ _ _, Function.update_of_ne (by rintro ⟨⟩) _ _,
            trivial, trivial⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hF.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2]; exact ih.pPhase
        · rw [hF.1, hF.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2]
          exact ⟨rfl, rfl, hP1, hNoInv, hNoResp⟩
        · intro id pt v hm; rw [hF.2.2.2.2.2] at hm
          rcases ih.invIn id pt v hm with ⟨rfl, rfl, hRpOld⟩ | ⟨rfl, hv, _⟩
          · exact Or.inl ⟨rfl, rfl, hF.2.2.2.1.trans hRpOld⟩
          · exact Or.inr ⟨rfl, hv, hF.2.2.1⟩
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂; rw [hF.2.2.2.2.2] at hm₁ hm₂
          exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
      | qInv1 vq =>
        have hq := ih.qPhase; simp only [threeOpQPhase, hs1] at hq
        rcases hq with ⟨rfl, hRq, hP1, hNoInv, hNoResp⟩
        simp only [TwoProcObjProto.StepEnabled, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs1] at hen
        rcases hen with ⟨rfl, _, _⟩
        let C' := P.step C (1, none)
        have hF : C'.procState 1 = .qWait1 (inp 1) ∧ C'.procState 0 = C.procState 0 ∧
            C'.regs = C.regs ∧ C'.pending 1 = some (C.nextId, pj, opQ1) ∧
            C'.pending 0 = C.pending 0 ∧ C'.hist = C.hist ++ [.inv C.nextId pj opQ1] := by
          dsimp only [C', P]
          rw [TwoProcObjProto.step]
          simp only [threeOpConsensusProto, threeOpDecided, threeOpNextAct, threeOpStepFn, hs1]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, Function.update_self _ _ _, Function.update_of_ne (by decide) _ _, trivial⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hF.2.1, hF.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2]
          exact threeOpPPhase_append_inv_pj hne ih.pPhase
        · rw [hF.1, hF.2.2.1]
          refine ⟨rfl, hRq, ⟨C.nextId, hF.2.2.2.1, ?_, fun id v hm => ?_⟩, fun id u hm => ?_⟩
          · rw [hF.2.2.2.2.2]; exact List.mem_append_right _ List.mem_cons_self
          · rw [hF.2.2.2.2.2] at hm; rcases List.mem_append.1 hm with hm | hm
            · exact False.elim (hNoInv id v hm)
            · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
              exact ⟨hm.1, hm.2.2⟩
          · rw [hF.2.2.2.2.2] at hm; rcases List.mem_append.1 hm with hm | hm
            · exact hNoResp id u hm
            · simp at hm
        · intro id pt v hm; rw [hF.2.2.2.2.2] at hm
          rcases List.mem_append.1 hm with hm | hm
          · rw [hF.2.2.1]; exact ih.invIn id pt v hm
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
            rcases hm with ⟨_, rfl, rfl⟩; exact Or.inr ⟨rfl, Or.inl rfl, hF.2.2.1 ▸ hRq⟩
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂; rw [hF.2.2.2.2.2] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₂
            exact False.elim (hne hm₂.2.1)
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁
            exact False.elim (hne hm₁.2.1)
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁
            exact False.elim (hne hm₁.2.1)
      | qWait1 vq =>
        have hq := ih.qPhase; simp only [threeOpQPhase, hs1] at hq
        rcases hq with ⟨rfl, hRq, ⟨id1, hPend1C, hInv1C, hUniInv⟩, hNoResp⟩
        simp only [TwoProcObjProto.StepEnabled, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs1] at hen
        rcases hen with ⟨⟨id', pt', v', u1, hPendEq, rfl⟩, ⟨W'⟩⟩
        rw [hPend1C] at hPendEq; injection hPendEq with hEq
        have hid' : id' = id1 := (congrArg Prod.fst hEq).symm
        have hpt' : pt' = pj := (congrArg (fun x => x.2.1) hEq).symm
        subst id'; subst pt'
        let C' := P.step C (1, some u1)
        have hF : C'.procState 1 = .qInv2 (inp 1) ∧ C'.procState 0 = C.procState 0 ∧
            C'.regs = C.regs ∧ C'.pending 1 = none ∧ C'.pending 0 = C.pending 0 ∧
            C'.hist = C.hist ++ [.resp id1 pj u1] := by
          dsimp only [C', P]
          rw [TwoProcObjProto.step]
          simp only [threeOpConsensusProto, threeOpDecided, threeOpNextAct, threeOpStepFn,
            hs1, hPend1C]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, Function.update_self _ _ _, Function.update_of_ne (by decide) _ _, trivial⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hF.2.1, hF.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2]
          exact threeOpPPhase_append_resp_pj hne ih.pPhase
        · rw [hF.1, hF.2.2.1, hF.2.2.2.1]
          refine ⟨rfl, hRq, rfl, id1, u1, ?_, ?_, ?_, ?_⟩
          · rw [hF.2.2.2.2.2]; exact List.mem_append_left _ hInv1C
          · rw [hF.2.2.2.2.2]; exact List.mem_append_right _ List.mem_cons_self
          · intro id v hm; rw [hF.2.2.2.2.2] at hm
            rcases List.mem_append.1 hm with hm | hm
            · exact hUniInv id v hm
            · simp at hm
          · intro id u hm; rw [hF.2.2.2.2.2] at hm
            rcases List.mem_append.1 hm with hm | hm
            · exact False.elim (hNoResp id u hm)
            · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm; exact hm.1
        · intro id pt v hm; rw [hF.2.2.2.2.2] at hm
          rcases List.mem_append.1 hm with hm | hm
          · rw [hF.2.2.1]; exact ih.invIn id pt v hm
          · simp at hm
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂; rw [hF.2.2.2.2.2] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
          · simp at hm₂
          · simp at hm₁
          · simp at hm₁
      | qInv2 vq =>
        have hq := ih.qPhase; simp only [threeOpQPhase, hs1] at hq
        rcases hq with ⟨rfl, hRq, hP1, ⟨id1, u1, hInv1C, hResp1C, hUniInv, hUniResp⟩⟩
        simp only [TwoProcObjProto.StepEnabled, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs1] at hen
        rcases hen with ⟨rfl, _, _⟩
        obtain ⟨active, hwf, _⟩ := hReachInv.2.1
        have hwfP := wellFormedEnd_props hwf
        have hid1Lt : id1 < C.nextId := hwfP.1 id1 pj opQ1 hInv1C
        let C' := P.step C (1, none)
        have hF : C'.procState 1 = .qWait2 (inp 1) ∧ C'.procState 0 = C.procState 0 ∧
            C'.regs = C.regs ∧ C'.pending 1 = some (C.nextId, pj, opQ2) ∧
            C'.pending 0 = C.pending 0 ∧ C'.hist = C.hist ++ [.inv C.nextId pj opQ2] := by
          dsimp only [C', P]
          rw [TwoProcObjProto.step]
          simp only [threeOpConsensusProto, threeOpDecided, threeOpNextAct, threeOpStepFn, hs1]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, Function.update_self _ _ _, Function.update_of_ne (by decide) _ _, trivial⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hF.2.1, hF.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2]
          exact threeOpPPhase_append_inv_pj hne ih.pPhase
        · rw [hF.1, hF.2.2.1]
          refine ⟨rfl, hRq, id1, u1, C.nextId, by omega, ?_, ?_, hF.2.2.2.1, ?_, ?_, ?_, ?_⟩
          · rw [hF.2.2.2.2.2]; exact List.mem_append_left _ hInv1C
          · rw [hF.2.2.2.2.2]; exact List.mem_append_left _ hResp1C
          · rw [hF.2.2.2.2.2]; exact List.mem_append_right _ List.mem_cons_self
          · rw [hF.2.2.2.2.2]; exact precedes_append_inv_of_resp hResp1C
          · intro id v hm; rw [hF.2.2.2.2.2] at hm
            rcases List.mem_append.1 hm with hm | hm
            · exact Or.inl (hUniInv id v hm)
            · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
              exact Or.inr ⟨hm.1, hm.2.2⟩
          · intro id u hm; rw [hF.2.2.2.2.2] at hm
            rcases List.mem_append.1 hm with hm | hm
            · exact hUniResp id u hm
            · simp at hm
        · intro id pt v hm; rw [hF.2.2.2.2.2] at hm
          rcases List.mem_append.1 hm with hm | hm
          · rw [hF.2.2.1]; exact ih.invIn id pt v hm
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
            rcases hm with ⟨_, rfl, rfl⟩; exact Or.inr ⟨rfl, Or.inr rfl, hF.2.2.1 ▸ hRq⟩
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂; rw [hF.2.2.2.2.2] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₂
            exact False.elim (hne hm₂.2.1)
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁
            exact False.elim (hne hm₁.2.1)
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁
            exact False.elim (hne hm₁.2.1)
      | qWait2 vq =>
        have hq := ih.qPhase; simp only [threeOpQPhase, hs1] at hq
        rcases hq with ⟨rfl, hRq, ⟨id1, u1, id2, hid12, hInv1C, hResp1C, hPend1C, hInv2C,
          hPrecC, hUniInv, hUniResp⟩⟩
        simp only [TwoProcObjProto.StepEnabled, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs1] at hen
        rcases hen with ⟨⟨id', pt', v', w, hPendEq, rfl⟩, ⟨W'⟩⟩
        rw [hPend1C] at hPendEq; injection hPendEq with hEq
        have hid' : id' = id2 := (congrArg Prod.fst hEq).symm
        have hpt' : pt' = pj := (congrArg (fun x => x.2.1) hEq).symm
        subst id'; subst pt'
        let C' := P.step C (1, some w)
        have hF : C'.procState 1 =
              (if qChooseP w then .qReadOther (inp 1) else .qReadOwn (inp 1)) ∧
            C'.procState 0 = C.procState 0 ∧ C'.regs = C.regs ∧ C'.pending 1 = none ∧
            C'.pending 0 = C.pending 0 ∧ C'.hist = C.hist ++ [.resp id2 pj w] := by
          dsimp only [C', P]
          rw [TwoProcObjProto.step]
          simp only [threeOpConsensusProto, threeOpDecided, threeOpNextAct, threeOpStepFn,
            hs1, hPend1C]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, Function.update_self _ _ _, Function.update_of_ne (by decide) _ _, trivial⟩
        have hShared : id1 ≠ id2 ∧ .inv id1 pj opQ1 ∈ C'.hist ∧ .resp id1 pj u1 ∈ C'.hist ∧
            .inv id2 pj opQ2 ∈ C'.hist ∧ .resp id2 pj w ∈ C'.hist ∧
            Precedes C'.hist id1 id2 ∧
            (∀ id v, .inv id pj v ∈ C'.hist → (id = id1 ∧ v = opQ1) ∨ (id = id2 ∧ v = opQ2)) ∧
            (∀ id u, .resp id pj u ∈ C'.hist → id = id1 ∨ id = id2) := by
          rw [hF.2.2.2.2.2]
          refine ⟨hid12, List.mem_append_left _ hInv1C, List.mem_append_left _ hResp1C,
            List.mem_append_left _ hInv2C, List.mem_append_right _ List.mem_cons_self,
            precedes_append_right hPrecC, ?_, ?_⟩
          · intro id v hm; rcases List.mem_append.1 hm with hm | hm
            · exact hUniInv id v hm
            · simp at hm
          · intro id u hm; rcases List.mem_append.1 hm with hm | hm
            · exact Or.inl (hUniResp id u hm)
            · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm; exact Or.inr hm.1
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hF.2.1, hF.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2]
          exact threeOpPPhase_append_resp_pj hne ih.pPhase
        · by_cases hch : qChooseP w = true
          · have hSt1' : C'.procState 1 = .qReadOther (inp 1) := hF.1.trans (ite_eq_left hch)
            rw [hSt1', hF.2.2.1, hF.2.2.2.1]
            exact ⟨rfl, hRq, rfl, id1, u1, id2, w, hShared.1, hShared.2.1, hShared.2.2.1,
              hShared.2.2.2.1, hShared.2.2.2.2.1, hShared.2.2.2.2.2.1, hch,
              hShared.2.2.2.2.2.2.1, hShared.2.2.2.2.2.2.2⟩
          · have hchf : qChooseP w = false := Bool.eq_false_iff.2 hch
            have hSt1' : C'.procState 1 = .qReadOwn (inp 1) := hF.1.trans (ite_eq_right hch)
            rw [hSt1', hF.2.2.1, hF.2.2.2.1]
            exact ⟨rfl, hRq, rfl, id1, u1, id2, w, hShared.1, hShared.2.1, hShared.2.2.1,
              hShared.2.2.2.1, hShared.2.2.2.2.1, hShared.2.2.2.2.2.1, hchf,
              hShared.2.2.2.2.2.2.1, hShared.2.2.2.2.2.2.2⟩
        · intro id pt v hm; rw [hF.2.2.2.2.2] at hm
          rcases List.mem_append.1 hm with hm | hm
          · rw [hF.2.2.1]; exact ih.invIn id pt v hm
          · simp at hm
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂; rw [hF.2.2.2.2.2] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
          · simp at hm₂
          · simp at hm₁
          · simp at hm₁
      | qReadOwn vq =>
        have hq := ih.qPhase; simp only [threeOpQPhase, hs1] at hq
        rcases hq with ⟨rfl, hRq, hP1, ⟨id1, u1, id2, u2, hid12, hInv1C, hResp1C, hInv2C,
          hResp2C, hPrecC, hch, hUniInv, hUniResp⟩⟩
        simp only [TwoProcObjProto.StepEnabled, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs1] at hen
        subst hen
        let C' := P.step C (1, none)
        have hF : C'.procState 1 = .decided (inp 1) ∧ C'.procState 0 = C.procState 0 ∧
            C'.regs = C.regs ∧ C'.pending = C.pending ∧ C'.hist = C.hist := by
          dsimp only [C', P]
          rw [TwoProcObjProto.step]
          simp only [threeOpConsensusProto, threeOpDecided, threeOpNextAct, threeOpStepFn, hs1, hRq]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, trivial, trivial⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2]; exact ih.pPhase
        · rw [hF.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2]
          exact ⟨hRq, hP1, id1, u1, id2, u2, hid12, hInv1C, hResp1C, hInv2C, hResp2C,
            hPrecC, hUniInv, hUniResp, Or.inr ⟨rfl, hch⟩⟩
        · rw [hF.2.2.1, hF.2.2.2.2]; exact ih.invIn
        · rw [hF.2.2.2.2]; exact ih.uniqPi
      | qReadOther vq =>
        have hq := ih.qPhase; simp only [threeOpQPhase, hs1] at hq
        rcases hq with ⟨rfl, hRq, hP1, ⟨id1, u1, id2, u2, hid12, hInv1C, hResp1C, hInv2C,
          hResp2C, hPrecC, hch, hUniInv, hUniResp⟩⟩
        simp only [TwoProcObjProto.StepEnabled, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs1] at hen
        subst hen
        obtain ⟨W⟩ := hReachInv.1
        have hCl := threeOp_lin_classify hne hp1 hq21 hp2 hq22 hp3 hq23 h123 h213 h231
          ih.invIn ih.uniqPi hid12 hUniInv (fun _ _ => ⟨⟨u1, hResp1C⟩, hPrecC⟩) W
        rcases hCl.2.1 u2 hResp2C with ⟨_, hRp⟩ | hfalse
        · let C' := P.step C (1, none)
          have hF : C'.procState 1 = .decided (inp 0) ∧ C'.procState 0 = C.procState 0 ∧
              C'.regs = C.regs ∧ C'.pending = C.pending ∧ C'.hist = C.hist := by
            dsimp only [C', P]
            rw [TwoProcObjProto.step]
            simp only [threeOpConsensusProto, threeOpDecided, threeOpNextAct, threeOpStepFn,
              hs1, hRp]
            exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
              trivial, trivial, trivial⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2]; exact ih.pPhase
          · rw [hF.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2]
            exact ⟨hRq, hP1, id1, u1, id2, u2, hid12, hInv1C, hResp1C, hInv2C, hResp2C,
              hPrecC, hUniInv, hUniResp, Or.inl ⟨rfl, hch⟩⟩
          · rw [hF.2.2.1, hF.2.2.2.2]; exact ih.invIn
          · rw [hF.2.2.2.2]; exact ih.uniqPi
        · rw [hch] at hfalse; cases hfalse

/-- **Shared Three-Operation Consensus Theorem (`Lemma 17` & `Theorem 19`):**
Given a valid prefix `S₀`, distinct ports `pi ≠ pj`, and distinguishing sequential extensions
`h123`, `h213`, `h231` matching `qChooseP`, `threeOpConsensusProto` solves 2-consensus from
`(O, S₀)`. -/
theorem threeOpConsensusProto_solves_2consensus {n : ℕ} {V : Type} [DecidableEq V]
    (O : PortedSpec n V) {S₀ : SeqExec n V} (hS₀ : validSeq O S₀)
    {pi pj : Fin n} (hne : pi ≠ pj) {opP opQ1 opQ2 : V} (qChooseP : V → Bool)
    {rP1 rQ1_1 rQ2_1 rQ1_2 rP2 rQ2_2 rQ1_3 rQ2_3 rP3 : V}
    (hp1 : rP1 = opP) (hq21 : qChooseP rQ2_1 = true)
    (hp2 : rP2 ≠ opP) (hq22 : qChooseP rQ2_2 = false)
    (hp3 : rP3 ≠ opP) (hq23 : qChooseP rQ2_3 = false)
    (h123 : validSeq O (S₀ ++ [(pi, opP, rP1), (pj, opQ1, rQ1_1), (pj, opQ2, rQ2_1)]))
    (h213 : validSeq O (S₀ ++ [(pj, opQ1, rQ1_2), (pi, opP, rP2), (pj, opQ2, rQ2_2)]))
    (h231 : validSeq O (S₀ ++ [(pj, opQ1, rQ1_3), (pj, opQ2, rQ2_3), (pi, opP, rP3)])) :
    (threeOpConsensusProto pi pj opP opQ1 opQ2 qChooseP).Solves2Consensus O S₀ := by
  let P := threeOpConsensusProto pi pj opP opQ1 opQ2 qChooseP
  refine ⟨?_, ?_, ?_⟩
  · intro inp C p q u v hC hdu hdv
    have hInv := threeOpInv_of_reachable hS₀ hne hp1 hq21 hp2 hq22 hp3 hq23 h123 h213 h231 hC
    obtain ⟨W⟩ := (P.reachableAdm_invariants O hS₀ inp hC).1
    have hDecP : ∀ w, P.decided (C.procState 0) = some w →
        (w = inp 0 ∧ ∃ id, .resp id pi opP ∈ C.hist) ∨
        (w = inp 1 ∧ ∃ id r, .resp id pi r ∈ C.hist ∧ r ≠ opP) := by
      intro w hw
      have hp := hInv.pPhase
      cases hs : C.procState 0 <;> rw [hs] at hw <;>
        try (change (none : Option V) = some w at hw; cases hw)
      injection hw with hw'; subst hw'
      simp only [threeOpPPhase, hs] at hp
      exact hp.2.2
    have hDecQ : ∀ w, P.decided (C.procState 1) = some w →
        ∃ id1 u1 id2 u2, id1 ≠ id2 ∧ .inv id1 pj opQ1 ∈ C.hist ∧ .resp id1 pj u1 ∈ C.hist ∧
          .inv id2 pj opQ2 ∈ C.hist ∧ .resp id2 pj u2 ∈ C.hist ∧ Precedes C.hist id1 id2 ∧
          (∀ id v, .inv id pj v ∈ C.hist → (id = id1 ∧ v = opQ1) ∨ (id = id2 ∧ v = opQ2)) ∧
          ((w = inp 0 ∧ qChooseP u2 = true) ∨ (w = inp 1 ∧ qChooseP u2 = false)) := by
      intro w hw
      have hq := hInv.qPhase
      cases hs : C.procState 1 <;> rw [hs] at hw <;>
        try (change (none : Option V) = some w at hw; cases hw)
      injection hw with hw'; subst hw'
      simp only [threeOpQPhase, hs] at hq
      obtain ⟨id1, u1, id2, u2, hid12, hi1, hr1, hi2, hr2, hpr, huni, _, hwq⟩ := hq.2.2
      exact ⟨id1, u1, id2, u2, hid12, hi1, hr1, hi2, hr2, hpr, huni, hwq⟩
    have hMatch : ∀ {vp vq},
        ((vp = inp 0 ∧ ∃ id, .resp id pi opP ∈ C.hist) ∨
          (vp = inp 1 ∧ ∃ id r, .resp id pi r ∈ C.hist ∧ r ≠ opP)) →
        (∃ id1 u1 id2 u2, id1 ≠ id2 ∧ .inv id1 pj opQ1 ∈ C.hist ∧ .resp id1 pj u1 ∈ C.hist ∧
          .inv id2 pj opQ2 ∈ C.hist ∧ .resp id2 pj u2 ∈ C.hist ∧ Precedes C.hist id1 id2 ∧
          (∀ id v, .inv id pj v ∈ C.hist → (id = id1 ∧ v = opQ1) ∨ (id = id2 ∧ v = opQ2)) ∧
          ((vq = inp 0 ∧ qChooseP u2 = true) ∨ (vq = inp 1 ∧ qChooseP u2 = false))) →
        vp = vq := by
      intro vp vq hdp ⟨id1, u1, id2, u2, hid12, _, hr1, _, hr2, hpr, huni, hdq⟩
      have hCl := threeOp_lin_classify hne hp1 hq21 hp2 hq22 hp3 hq23 h123 h213 h231
        hInv.invIn hInv.uniqPi hid12 huni (fun _ _ => ⟨⟨u1, hr1⟩, hpr⟩) W
      rcases hdp with ⟨rfl, idp, hmp⟩ | ⟨rfl, idp, r, hmp, hrne⟩ <;>
        rcases hdq with ⟨rfl, hqt⟩ | ⟨rfl, hqf⟩
      · rfl
      · rcases hCl.2.2 idp opP u2 hmp hr2 with ⟨_, hbad⟩ | ⟨hbad, _⟩
        · rw [hbad] at hqf; cases hqf
        · exact False.elim (hbad rfl)
      · rcases hCl.2.2 idp r u2 hmp hr2 with ⟨hbad, _⟩ | ⟨_, hbad⟩
        · exact False.elim (hrne hbad)
        · rw [hbad] at hqt; cases hqt
      · rfl
    rcases fin2_eq_zero_or_one p with rfl | rfl <;>
      rcases fin2_eq_zero_or_one q with rfl | rfl
    · rw [hdu] at hdv; injection hdv
    · exact hMatch (hDecP u hdu) (hDecQ v hdv)
    · exact (hMatch (hDecP v hdv) (hDecQ u hdu)).symm
    · rw [hdu] at hdv; injection hdv
  · intro inp C p v hC hdv
    have hInv := threeOpInv_of_reachable hS₀ hne hp1 hq21 hp2 hq22 hp3 hq23 h123 h213 h231 hC
    rcases fin2_eq_zero_or_one p with rfl | rfl
    · have hp := hInv.pPhase
      cases hs : C.procState 0 <;> rw [hs] at hdv <;>
        try (change (none : Option V) = some v at hdv; cases hdv)
      injection hdv with hv'; subst hv'
      simp only [threeOpPPhase, hs] at hp
      rcases hp.2.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
    · have hq := hInv.qPhase
      cases hs : C.procState 1 <;> rw [hs] at hdv <;>
        try (change (none : Option V) = some v at hdv; cases hdv)
      injection hdv with hv'; subst hv'
      simp only [threeOpQPhase, hs] at hq
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwq⟩ := hq.2.2
      rcases hwq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  · refine stepRank_implies_waitFree P O S₀ threeOpRank (fun inp C p respOpt hRC hnd hen => ?_)
    have hInv := threeOpInv_of_reachable hS₀ hne hp1 hq21 hp2 hq22 hp3 hq23 h123 h213 h231 hRC
    rcases fin2_eq_zero_or_one p with rfl | rfl
    · have hp := hInv.pPhase
      cases hs : C.procState 0 <;> simp only [threeOpPPhase, hs] at hp
      case decided => simp [P, threeOpConsensusProto, threeOpDecided, hs] at hnd
      case pWrite =>
        simp only [TwoProcObjProto.StepEnabled, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs] at hen
        subst hen
        simp [P, threeOpConsensusProto, TwoProcObjProto.step, threeOpDecided, threeOpNextAct,
          threeOpStepFn, hs, threeOpRank]
      case pInv =>
        simp only [TwoProcObjProto.StepEnabled, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs] at hen
        rcases hen with ⟨rfl, _, _⟩
        simp [P, threeOpConsensusProto, TwoProcObjProto.step, threeOpDecided, threeOpNextAct,
          threeOpStepFn, hs, threeOpRank]
      case pWait =>
        simp only [TwoProcObjProto.StepEnabled, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs] at hen
        rcases hen with ⟨⟨id0, pt0, v0, u, hPend, rfl⟩, _⟩
        simp only [TwoProcObjProto.step, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, threeOpStepFn, hs, hPend, Function.update_self]
        by_cases hu : u = opP <;> simp [hu, threeOpRank]
      case pReadOwn =>
        simp only [TwoProcObjProto.StepEnabled, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs] at hen
        subst hen
        simp [P, threeOpConsensusProto, TwoProcObjProto.step, threeOpDecided, threeOpNextAct,
          threeOpStepFn, hs, hp.2.1, threeOpRank]
      case pReadOther =>
        simp only [TwoProcObjProto.StepEnabled, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs] at hen
        subst hen
        simp only [TwoProcObjProto.step, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, threeOpStepFn, hs, Function.update_self]
        cases C.regs .rq <;> simp [threeOpRank]
    · have hq := hInv.qPhase
      cases hs : C.procState 1 <;> simp only [threeOpQPhase, hs] at hq
      case decided => simp [P, threeOpConsensusProto, threeOpDecided, hs] at hnd
      case qWrite =>
        simp only [TwoProcObjProto.StepEnabled, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs] at hen
        subst hen
        simp [P, threeOpConsensusProto, TwoProcObjProto.step, threeOpDecided, threeOpNextAct,
          threeOpStepFn, hs, threeOpRank]
      case qInv1 =>
        simp only [TwoProcObjProto.StepEnabled, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs] at hen
        rcases hen with ⟨rfl, _, _⟩
        simp [P, threeOpConsensusProto, TwoProcObjProto.step, threeOpDecided, threeOpNextAct,
          threeOpStepFn, hs, threeOpRank]
      case qWait1 =>
        simp only [TwoProcObjProto.StepEnabled, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs] at hen
        rcases hen with ⟨⟨id1, pt1, v1, u1, hPend, rfl⟩, _⟩
        simp [P, threeOpConsensusProto, TwoProcObjProto.step, threeOpDecided, threeOpNextAct,
          threeOpStepFn, hs, hPend, threeOpRank]
      case qInv2 =>
        simp only [TwoProcObjProto.StepEnabled, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs] at hen
        rcases hen with ⟨rfl, _, _⟩
        simp [P, threeOpConsensusProto, TwoProcObjProto.step, threeOpDecided, threeOpNextAct,
          threeOpStepFn, hs, threeOpRank]
      case qWait2 =>
        simp only [TwoProcObjProto.StepEnabled, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs] at hen
        rcases hen with ⟨⟨id2, pt2, v2, u2, hPend, rfl⟩, _⟩
        simp only [TwoProcObjProto.step, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, threeOpStepFn, hs, hPend, Function.update_self]
        by_cases hch : qChooseP u2 = true <;> simp [hch, threeOpRank]
      case qReadOwn =>
        simp only [TwoProcObjProto.StepEnabled, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs] at hen
        subst hen
        simp [P, threeOpConsensusProto, TwoProcObjProto.step, threeOpDecided, threeOpNextAct,
          threeOpStepFn, hs, hq.2.1, threeOpRank]
      case qReadOther =>
        simp only [TwoProcObjProto.StepEnabled, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, hs] at hen
        subst hen
        simp only [TwoProcObjProto.step, P, threeOpConsensusProto, threeOpDecided,
          threeOpNextAct, threeOpStepFn, hs, Function.update_self]
        cases C.regs .rp <;> simp [threeOpRank]

end ThreeOpCompletion

/-! ## Section 2: Oblivious `(3, 2)`-DLSA Theorems (`Lemmas 15–18`, `Theorems 19–22`) -/

section ObliviousSeparation

/-- From `2`-agreement on a valid sequence `S` containing distinct responses `r₁ ≠ r₂`, any third
response `x` appearing in `S` must equal `r₁` or `r₂`. -/
private theorem dlsa_two_agree_mem {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    {S : SeqExec n V} (hS : validSeq O.toPortedSpec S)
    (t₁ t₂ t₃ : SeqStep n V) (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (ht₃ : t₃ ∈ S)
    (hne : t₁.2.2 ≠ t₂.2.2) : t₃.2.2 = t₁.2.2 ∨ t₃.2.2 = t₂.2.2 := by
  by_contra hno
  have h13 : t₃.2.2 ≠ t₁.2.2 := fun h => hno (Or.inl h)
  have h23 : t₃.2.2 ≠ t₂.2.2 := fun h => hno (Or.inr h)
  have hsub : ({t₁.2.2, t₂.2.2, t₃.2.2} : Finset V) ⊆ (S.map (fun t => t.2.2)).toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [List.mem_toFinset, List.mem_map]
    rcases hz with rfl | rfl | rfl
    · exact ⟨t₁, ht₁, rfl⟩
    · exact ⟨t₂, ht₂, rfl⟩
    · exact ⟨t₃, ht₃, rfl⟩
  have hcard3 : ({t₁.2.2, t₂.2.2, t₃.2.2} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23.symm]
    · simp [hne, h13.symm]
  have hagree := O.seq_agreement S hS
  have hle := Finset.card_le_card hsub
  rw [hcard3] at hle
  exact absurd (le_trans hle hagree) (by omega)

/-- **`Lemma 15` (OPODIS 2019, §3):**
If an oblivious `(n, 2)`-DLSA (`n ≥ 2`) is not good, then for all distinct proposals `u, v, w`,
`v ↛ u` implies `w → u`. -/
theorem lemma15_obliv_not_good_notice {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    (hobl : IsOblivious O.toPortedSpec) (hn : 2 ≤ n) (hNotGood : ¬ IsGoodObliv O.toPortedSpec)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hvn : ¬ NoticesObliv O.toPortedSpec v u) :
    NoticesObliv O.toPortedSpec w u := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  have huvSeq : validSeq O.toPortedSpec [(p0, u, u), (p1, v, v)] :=
    ((observation12 O hobl hn huv.symm).2.1 hvn) p0 p1
  obtain ⟨x, hx⟩ := seq_total O.toPortedSpec huvSeq p0 w
  have hxEq : x = u ∨ x = v :=
    dlsa_two_agree_mem O hx (p0, u, u) (p1, v, v) (p0, w, x)
      (by simp) (by simp) (by simp) huv
  have hxw : x ≠ w := hxEq.elim (fun h => h ▸ huw) (fun h => h ▸ hvw)
  by_contra hwn
  have huwSeq : validSeq O.toPortedSpec [(p0, u, u), (p1, w, w)] :=
    ((observation12 O hobl hn huw.symm).2.1 hwn) p0 p1
  obtain ⟨y, hy⟩ := seq_total O.toPortedSpec huwSeq p0 v
  have hyEq : y = u ∨ y = w :=
    dlsa_two_agree_mem O hy (p0, u, u) (p1, w, w) (p0, v, y)
      (by simp) (by simp) (by simp) huw
  have hyv : y ≠ v := hyEq.elim (fun h => h ▸ huv) (fun h => h ▸ hvw.symm)
  let S : SeqExec n V := [(p0, u, u)]
  have hS : validSeq O.toPortedSpec S :=
    validSeq_prefix O.toPortedSpec (S₁ := S) (S₂ := [(p1, v, v)]) huvSeq
  have huvSeq0 : validSeq O.toPortedSpec (S ++ [(p0, v, v)]) :=
    (hobl [(p0, u, u), (p1, v, v)] (S ++ [(p0, v, v)]) (by simp [S, stripPorts])).1 huvSeq
  have hvwS : NoticesOblivAfter O.toPortedSpec S v w := by
    rw [noticesOblivAfter_iff_exists hobl hn hS v w]
    exact ⟨p0, p1, hp01, w, y, v, by simpa [S] using hy, huvSeq0, hyv⟩
  have huwSeq0 : validSeq O.toPortedSpec (S ++ [(p0, w, w)]) :=
    (hobl [(p0, u, u), (p1, w, w)] (S ++ [(p0, w, w)]) (by simp [S, stripPorts])).1 huwSeq
  have hwvS : NoticesOblivAfter O.toPortedSpec S w v := by
    rw [noticesOblivAfter_iff_exists hobl hn hS w v]
    exact ⟨p0, p1, hp01, v, x, w, by simpa [S] using hx, huwSeq0, hxw⟩
  exact hNotGood ⟨S, hS, v, w, hvwS, hwvS⟩

/-- **`Lemma 16` (OPODIS 2019, §3):**
If an oblivious `(n, 2)`-DLSA (`n ≥ 2`) is not good and `v ↛ u` for distinct `u, v, w`, then the
notice relation forms the directed 3-cycle `w → u → v → w` with no reverse edges. -/
theorem lemma16_obliv_cycle {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    (hobl : IsOblivious O.toPortedSpec) (hn : 2 ≤ n) (hNotGood : ¬ IsGoodObliv O.toPortedSpec)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hvn : ¬ NoticesObliv O.toPortedSpec v u) :
    NoticesObliv O.toPortedSpec w u ∧
    ¬ NoticesObliv O.toPortedSpec u w ∧
    NoticesObliv O.toPortedSpec v w ∧
    ¬ NoticesObliv O.toPortedSpec w v ∧
    NoticesObliv O.toPortedSpec u v := by
  have hInit : validSeq O.toPortedSpec [] := trivial
  have hwu := lemma15_obliv_not_good_notice O hobl hn hNotGood huv huw hvw hvn
  have huwN := not_good_obliv_not_symm hNotGood hInit hwu
  have hvw' := lemma15_obliv_not_good_notice O hobl hn hNotGood huw.symm hvw.symm huv huwN
  have hwvN := not_good_obliv_not_symm hNotGood hInit hvw'
  have huv' := lemma15_obliv_not_good_notice O hobl hn hNotGood hvw huv.symm huw.symm hwvN
  exact ⟨hwu, huwN, hvw', hwvN, huv'⟩

/-- **`Observation 20` (OPODIS 2019, §3):**
Specialization of `Lemma 16` to distinct proposals `a, b, c` when `b ↛ a`. -/
theorem observation20_obliv_cycle {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    (hobl : IsOblivious O.toPortedSpec) (hn : 2 ≤ n) (hNotGood : ¬ IsGoodObliv O.toPortedSpec)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hba : ¬ NoticesObliv O.toPortedSpec b a) :
    NoticesObliv O.toPortedSpec c a ∧
    ¬ NoticesObliv O.toPortedSpec a c ∧
    NoticesObliv O.toPortedSpec b c ∧
    ¬ NoticesObliv O.toPortedSpec c b ∧
    NoticesObliv O.toPortedSpec a b :=
  lemma16_obliv_cycle O hobl hn hNotGood hab hac hbc hba

private theorem lemma17_wf {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    (hobl : IsOblivious O.toPortedSpec) (hn : 2 ≤ n)
    (hNotSol : ¬ CanSolve2ConsensusWF O.toPortedSpec)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hNotice : NoticesObliv O.toPortedSpec u v) :
    ∃ x : V, x ≠ w ∧
      (∀ q₁ q₂ q₃ : Fin n, validSeq O.toPortedSpec [(q₁, v, v), (q₂, u, v), (q₃, w, x)]) ∧
      (∀ q₁ q₂ q₃ : Fin n, validSeq O.toPortedSpec [(q₁, u, u), (q₂, v, v), (q₃, w, x)]) := by
  have hNotGood : ¬ IsGoodObliv O.toPortedSpec := fun hG =>
    hNotSol (lemma14_obliv_good_solves_2consensus O.toPortedSpec hobl hn hG).2
  have hInit : validSeq O.toPortedSpec [] := trivial
  have hvuN := not_good_obliv_not_symm hNotGood hInit hNotice
  have hwvN : ¬ NoticesObliv O.toPortedSpec w v :=
    (lemma16_obliv_cycle O hobl hn hNotGood huv huw hvw hvuN).2.2.2.1
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  have hvu_uv : validSeq O.toPortedSpec [(p1, v, v), (p0, u, v)] :=
    ((observation12 O hobl hn huv).1.1 hNotice) p1 p0
  obtain ⟨x, hx⟩ := seq_total O.toPortedSpec hvu_uv p1 w
  have huv_vv : validSeq O.toPortedSpec [(p0, u, u), (p1, v, v)] :=
    ((observation12 O hobl hn huv.symm).2.1 hvuN) p0 p1
  obtain ⟨x', hx'⟩ := seq_total O.toPortedSpec huv_vv p1 w
  have hx'Eq : x' = u ∨ x' = v :=
    dlsa_two_agree_mem O hx' (p0, u, u) (p1, v, v) (p1, w, x')
      (by simp) (by simp) (by simp) huv
  have hx'w : x' ≠ w := hx'Eq.elim (fun h => h ▸ huw) (fun h => h ▸ hvw)
  have hvw_ww : validSeq O.toPortedSpec [(p1, v, v), (p1, w, w)] :=
    ((observation12 O hobl hn hvw.symm).2.1 hwvN) p1 p1
  obtain ⟨z, hz⟩ := seq_total O.toPortedSpec hvw_ww p0 u
  have hzEq : z = v ∨ z = w :=
    dlsa_two_agree_mem O hz (p1, v, v) (p1, w, w) (p0, u, z)
      (by simp) (by simp) (by simp) hvw
  have hzu : z ≠ u := hzEq.elim (fun h => h ▸ huv.symm) (fun h => h ▸ huw.symm)
  have hxx' : x = x' := by
    by_contra hne
    let qChoose : V → Bool := fun r => decide (r = x')
    have hq21 : qChoose x' = true := by simp [qChoose]
    have hq22 : qChoose x = false := by simp [qChoose, hne]
    have hq23 : qChoose w = false := by simp [qChoose, hx'w.symm]
    have hSol := threeOpConsensusProto_solves_2consensus O.toPortedSpec hInit hp01 qChoose
      rfl hq21 huv.symm hq22 hzu hq23
      (by simpa using hx') (by simpa using hx) (by simpa using hz)
    exact hNotSol (canSolve2Consensus_and_wf_of_bgaSafe hInit
      (threeOpConsensusProto_bgaPortSafe hp01 u v w qChoose) hSol).2
  rcases hxx' with rfl
  refine ⟨x, hx'w, fun q₁ q₂ q₃ => ?_, fun q₁ q₂ q₃ => ?_⟩
  · exact (hobl [(p1, v, v), (p0, u, v), (p1, w, x)]
      [(q₁, v, v), (q₂, u, v), (q₃, w, x)] (by simp [stripPorts])).1 (by simpa using hx)
  · exact (hobl [(p0, u, u), (p1, v, v), (p1, w, x)]
      [(q₁, u, u), (q₂, v, v), (q₃, w, x)] (by simp [stripPorts])).1 (by simpa using hx')

/-- **`Lemma 17` (OPODIS 2019, §3):**
If an oblivious `(n, 2)`-DLSA `O` (`n ≥ 2`) cannot solve 2-consensus, then for all distinct
`u, v, w` with `u → v`, `(v, v)(u, v)(w, x)` and `(u, u)(v, v)(w, x)` agree on the same
response `x ≠ w` across all port assignments. -/
theorem lemma17_obliv_three_op_agreement {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    (hobl : IsOblivious O.toPortedSpec) (hn : 2 ≤ n)
    (hNotSol : ¬ CanSolve2Consensus O.toPortedSpec)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hNotice : NoticesObliv O.toPortedSpec u v) :
    ∃ x : V, x ≠ w ∧
      (∀ q₁ q₂ q₃ : Fin n, validSeq O.toPortedSpec [(q₁, v, v), (q₂, u, v), (q₃, w, x)]) ∧
      (∀ q₁ q₂ q₃ : Fin n, validSeq O.toPortedSpec [(q₁, u, u), (q₂, v, v), (q₃, w, x)]) :=
  lemma17_wf O hobl hn (fun h => hNotSol (canSolve2Consensus_of_wf h)) huv huw hvw hNotice

private theorem lemma18_wf {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    (hobl : IsOblivious O.toPortedSpec) (hn : 2 ≤ n)
    (hNotSol : ¬ CanSolve2ConsensusWF O.toPortedSpec)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hNotice : NoticesObliv O.toPortedSpec u v) :
    ∀ q₁ q₂ q₃ : Fin n, validSeq O.toPortedSpec [(q₁, v, v), (q₂, w, w), (q₃, u, v)] := by
  have hNotGood : ¬ IsGoodObliv O.toPortedSpec := fun hG =>
    hNotSol (lemma14_obliv_good_solves_2consensus O.toPortedSpec hobl hn hG).2
  have hInit : validSeq O.toPortedSpec [] := trivial
  have hvuN := not_good_obliv_not_symm hNotGood hInit hNotice
  have hwvN : ¬ NoticesObliv O.toPortedSpec w v :=
    (lemma16_obliv_cycle O hobl hn hNotGood huv huw hvw hvuN).2.2.2.1
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  have hvw_ww : validSeq O.toPortedSpec [(p0, v, v), (p1, w, w)] :=
    ((observation12 O hobl hn hvw.symm).2.1 hwvN) p0 p1
  obtain ⟨x0, hx0⟩ := seq_total O.toPortedSpec hvw_ww p0 u
  have hx0Eq : x0 = v ∨ x0 = w :=
    dlsa_two_agree_mem O hx0 (p0, v, v) (p1, w, w) (p0, u, x0)
      (by simp) (by simp) (by simp) hvw
  have hx0v : x0 = v := by
    rcases hx0Eq with hxv | hxw
    · exact hxv
    · exfalso
      rw [hxw] at hx0
      obtain ⟨x, hxw', h17, _⟩ := lemma17_wf O hobl hn hNotSol huv huw hvw hNotice
      have h17' := h17 p0 p1 p0
      have huv' : validSeq O.toPortedSpec [(p0, v, v), (p1, u, v)] :=
        ((observation12 O hobl hn huv).1.1 hNotice) p0 p1
      let S : SeqExec n V := [(p0, v, v)]
      have hS : validSeq O.toPortedSpec S :=
        validSeq_prefix O.toPortedSpec (S₁ := S) (S₂ := [(p1, w, w)]) hvw_ww
      have huv'0 : validSeq O.toPortedSpec (S ++ [(p0, u, v)]) :=
        (hobl [(p0, v, v), (p1, u, v)] (S ++ [(p0, u, v)]) (by simp [S, stripPorts])).1 huv'
      have hvw_ww0 : validSeq O.toPortedSpec (S ++ [(p0, w, w)]) :=
        (hobl [(p0, v, v), (p1, w, w)] (S ++ [(p0, w, w)]) (by simp [S, stripPorts])).1 hvw_ww
      have huwS : NoticesOblivAfter O.toPortedSpec S u w := by
        rw [noticesOblivAfter_iff_exists hobl hn hS u w]
        exact ⟨p0, p1, hp01, w, w, v, by simpa [S] using hx0, huv'0, hvw.symm⟩
      have hwuS : NoticesOblivAfter O.toPortedSpec S w u := by
        rw [noticesOblivAfter_iff_exists hobl hn hS w u]
        exact ⟨p0, p1, hp01, v, x, w, by simpa [S] using h17', hvw_ww0, hxw'⟩
      exact hNotGood ⟨S, hS, u, w, huwS, hwuS⟩
  rw [hx0v] at hx0
  intro q₁ q₂ q₃
  exact (hobl [(p0, v, v), (p1, w, w), (p0, u, v)]
    [(q₁, v, v), (q₂, w, w), (q₃, u, v)] (by simp [stripPorts])).1 (by simpa using hx0)

/-- **`Lemma 18` (OPODIS 2019, §3):**
If an oblivious `(n, 2)`-DLSA `O` (`n ≥ 2`) cannot solve 2-consensus, then for all distinct
`u, v, w` with `u → v`, `(v, v)(w, w)(u, v)` is valid on all port triples. -/
theorem lemma18_obliv_third_op_v {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    (hobl : IsOblivious O.toPortedSpec) (hn : 2 ≤ n)
    (hNotSol : ¬ CanSolve2Consensus O.toPortedSpec)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hNotice : NoticesObliv O.toPortedSpec u v) :
    ∀ q₁ q₂ q₃ : Fin n, validSeq O.toPortedSpec [(q₁, v, v), (q₂, w, w), (q₃, u, v)] :=
  lemma18_wf O hobl hn (fun h => hNotSol (canSolve2Consensus_of_wf h)) huv huw hvw hNotice

private theorem theorem19_directed {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    (hobl : IsOblivious O.toPortedSpec) (hn : 2 ≤ n)
    (hNotSol : ¬ CanSolve2ConsensusWF O.toPortedSpec)
    (hNotGood : ¬ IsGoodObliv O.toPortedSpec)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hba : ¬ NoticesObliv O.toPortedSpec b a) : False := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  have hObs20 := observation20_obliv_cycle O hobl hn hNotGood hab hac hbc hba
  have hca : NoticesObliv O.toPortedSpec c a := hObs20.1
  have hbcNotice : NoticesObliv O.toPortedSpec b c := hObs20.2.2.1
  have hEq6pre : validSeq O.toPortedSpec [(p0, a, a), (p1, b, b), (p1, c, a)] :=
    lemma18_wf O hobl hn hNotSol hac.symm hbc.symm hab hca p0 p1 p1
  obtain ⟨b', hb'⟩ := seq_total O.toPortedSpec hEq6pre p1 b
  have hb'Eq : b' = a ∨ b' = b :=
    dlsa_two_agree_mem O hb' (p0, a, a) (p1, b, b) (p1, b, b')
      (by simp) (by simp) (by simp) hab
  have hb'c : b' ≠ c := hb'Eq.elim (fun h => h ▸ hac) (fun h => h ▸ hbc)
  have h_bc : validSeq O.toPortedSpec [(p0, c, c), (p0, a, a), (p1, b, c)] :=
    lemma18_wf O hobl hn hNotSol hbc hab.symm hac.symm hbcNotice p0 p0 p1
  obtain ⟨x, hxb, h17_ac, h17_ca⟩ := lemma17_wf O hobl hn hNotSol hac.symm hbc.symm hab hca
  have hxc : x = c := by
    have ha := h17_ca p0 p0 p1
    have hpre : validSeq O.toPortedSpec ([(p0, c, c), (p0, a, a)] ++ [(p1, b, c)]) := by
      simpa using h_bc
    have hpre' : validSeq O.toPortedSpec ([(p0, c, c), (p0, a, a)] ++ [(p1, b, x)]) := by
      simpa using ha
    exact seq_deterministic O.toPortedSpec hpre' hpre
  rw [hxc] at h17_ac
  have h_acb : validSeq O.toPortedSpec [(p0, a, a), (p0, c, a), (p1, b, c)] := h17_ac p0 p0 p1
  obtain ⟨y, hy⟩ := seq_total O.toPortedSpec h_acb p0 b
  have hyEq : y = a ∨ y = c :=
    dlsa_two_agree_mem O hy (p0, a, a) (p1, b, c) (p0, b, y)
      (by simp) (by simp) (by simp) hac
  have hyc : y = c := by
    rcases hyEq with hy_a | hy_c
    · exfalso
      rw [hy_a] at hy
      let S : SeqExec n V := [(p0, a, a), (p0, c, a)]
      have hS : validSeq O.toPortedSpec S :=
        validSeq_prefix O.toPortedSpec (S₁ := S) (S₂ := [(p1, b, c)]) (by simpa [S] using h_acb)
      have hbbS : NoticesOblivAfter O.toPortedSpec S b b := by
        rw [noticesOblivAfter_iff_exists hobl hn hS b b]
        have h_acb0 : validSeq O.toPortedSpec (S ++ [(p0, b, c)]) :=
          (hobl [(p0, a, a), (p0, c, a), (p1, b, c)] (S ++ [(p0, b, c)])
            (by simp [S, stripPorts])).1 (by simpa [S] using h_acb)
        exact ⟨p0, p1, hp01, c, a, c, by simpa [S] using hy, h_acb0, hac⟩
      exact hNotGood ⟨S, hS, b, b, hbbS, hbbS⟩
    · exact hy_c
  rw [hyc] at hy
  let S₀ : SeqExec n V := [(p0, a, a)]
  have hS₀ : validSeq O.toPortedSpec S₀ :=
    validSeq_prefix O.toPortedSpec (S₁ := S₀) (S₂ := [(p1, b, b), (p1, c, a)])
      (by simpa [S₀] using hEq6pre)
  have h123 : validSeq O.toPortedSpec
      (S₀ ++ [(p0, b, b), (p1, c, a), (p1, b, b')]) :=
    (hobl [(p0, a, a), (p1, b, b), (p1, c, a), (p1, b, b')]
      (S₀ ++ [(p0, b, b), (p1, c, a), (p1, b, b')]) (by simp [S₀, stripPorts])).1
      (by simpa using hb')
  have h213 : validSeq O.toPortedSpec
      (S₀ ++ [(p1, c, a), (p0, b, c), (p1, b, c)]) :=
    (hobl [(p0, a, a), (p0, c, a), (p1, b, c), (p0, b, c)]
      (S₀ ++ [(p1, c, a), (p0, b, c), (p1, b, c)]) (by simp [S₀, stripPorts])).1
      (by simpa using hy)
  have h231 : validSeq O.toPortedSpec
      (S₀ ++ [(p1, c, a), (p1, b, c), (p0, b, c)]) :=
    (hobl [(p0, a, a), (p0, c, a), (p1, b, c), (p0, b, c)]
      (S₀ ++ [(p1, c, a), (p1, b, c), (p0, b, c)]) (by simp [S₀, stripPorts])).1
      (by simpa using hy)
  let qChoose : V → Bool := fun r => !decide (r = c)
  have hq21 : qChoose b' = true := by simp [qChoose, hb'c]
  have hq22 : qChoose c = false := by simp [qChoose]
  have hSol := threeOpConsensusProto_solves_2consensus O.toPortedSpec hS₀ hp01 qChoose
    rfl hq21 hbc.symm hq22 hbc.symm hq22 h123 h213 h231
  exact hNotSol (canSolve2Consensus_and_wf_of_bgaSafe hS₀
    (threeOpConsensusProto_bgaPortSafe hp01 b c b qChoose) hSol).2

/-- Every oblivious `(n, 2)`-DLSA (`n ≥ 2`) with at least three distinct proposal values
solves 2-consensus from `[]` via a `ClientWellFormed` protocol. -/
theorem oblivious_n_2_dlsa_solves_2consensus {n : ℕ} {V : Type} [DecidableEq V]
    (O : DLSASpec n 2 V) (hobl : IsOblivious O.toPortedSpec) (hn : 2 ≤ n)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    CanSolve2Consensus O.toPortedSpec ∧ CanSolve2ConsensusWF O.toPortedSpec := by
  have hWF : CanSolve2ConsensusWF O.toPortedSpec := by
    by_contra hNotSol
    have hNotGood : ¬ IsGoodObliv O.toPortedSpec := fun hG =>
      hNotSol (lemma14_obliv_good_solves_2consensus O.toPortedSpec hobl hn hG).2
    by_cases hba : NoticesObliv O.toPortedSpec b a
    · have habN := not_good_obliv_not_symm hNotGood
        (by simp [validSeq, validSeqFrom] : validSeq O.toPortedSpec []) hba
      exact theorem19_directed O hobl hn hNotSol hNotGood hab.symm hbc hac habN
    · exact theorem19_directed O hobl hn hNotSol hNotGood hab hac hbc hba
  exact ⟨canSolve2Consensus_of_wf hWF, hWF⟩

/-- **`Theorem 19` (OPODIS 2019, §3):**
Every oblivious `(3, 2)`-DLSA object with at least three distinct proposal values solves
2-consensus from `[]` via a `ClientWellFormed` protocol. -/
theorem theorem19_oblivious_3_2_dlsa_solves_2consensus {V : Type} [DecidableEq V]
    (O : DLSASpec 3 2 V) (hobl : IsOblivious O.toPortedSpec)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    CanSolve2Consensus O.toPortedSpec ∧ CanSolve2ConsensusWF O.toPortedSpec :=
  oblivious_n_2_dlsa_solves_2consensus O hobl (by omega) hab hac hbc

/-- Extract three pairwise distinct elements from any finite type of cardinality `≥ 3`. -/
theorem exists_three_distinct_of_card_ge {V : Type} [Fintype V] [DecidableEq V]
    (hcard : 3 ≤ Fintype.card V) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hpos1 : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_univ]; omega)
  obtain ⟨a, ha⟩ := hpos1
  have hcard2 : 2 ≤ ((Finset.univ : Finset V).erase a).card := by
    rw [Finset.card_erase_of_mem ha, Finset.card_univ]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < ((Finset.univ : Finset V).erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.1 hb).1
  have hcard3 : 1 ≤ (((Finset.univ : Finset V).erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ :=
    Finset.card_pos.1 (by omega : 0 < (((Finset.univ : Finset V).erase a).erase b).card)
  have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
  have hca : c ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
  exact ⟨a, b, c, hba.symm, hca.symm, hcb.symm⟩

/-- **`Corollary 21` (OPODIS 2019, §3):**
For all `n ≥ 3`, every oblivious `(n, 2)`-DLSA object (with `|V| ≥ n`, or any three distinct
values) solves 2-consensus from `[]` via a `ClientWellFormed` protocol. -/
theorem corollary21_oblivious_n_2_dlsa_solves_2consensus {n : ℕ} {V : Type}
    [Fintype V] [DecidableEq V]
    (hn : 3 ≤ n) (hcard : n ≤ Fintype.card V)
    (O : DLSASpec n 2 V) (hobl : IsOblivious O.toPortedSpec) :
    CanSolve2Consensus O.toPortedSpec ∧ CanSolve2ConsensusWF O.toPortedSpec := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_three_distinct_of_card_ge (V := V) (by omega)
  exact oblivious_n_2_dlsa_solves_2consensus O hobl (by omega) hab hac hbc

/-- **`Theorem 22` (OPODIS 2019, §3):**
For all `n ≥ 3` and `|V| ≥ n`, no oblivious `(n, 2)`-DLSA object `O` is equivalent to the
`(n, 2)`-SA task: specifically, `aStarPortedSpec n V` is a valid `(n, 2)`-SA task, yet `O`
admits no valid wait-free linearizable implementation from one-shot copies of `aStarPortedSpec n V`. -/
theorem theorem22_no_oblivious_dlsa_equiv_n_2_task {n : ℕ} {V : Type}
    [Fintype V] [DecidableEq V]
    (hn : 3 ≤ n) (hcard : n ≤ Fintype.card V)
    (O : DLSASpec n 2 V) (hobl : IsOblivious O.toPortedSpec) :
    ValidSATaskSpec n 2 V (aStarPortedSpec n V) ∧
    ¬ ∃ Impl : ObjImplFromSATask O.toPortedSpec (aStarPortedSpec n V), ImplValid Impl := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_three_distinct_of_card_ge (V := V) (by omega)
  obtain ⟨_, RegIdx, RegVal, _, P, hWF, hSol⟩ :=
    oblivious_n_2_dlsa_solves_2consensus O hobl (by omega) hab hac hbc
  exact ⟨aStar_validSATaskSpec n 2 (by omega) (by omega) V,
    no_impl_from_aStar_of_wellFormed_2consensus (k := 2) (by omega) (by omega) hab P hWF hSol⟩

end ObliviousSeparation

/-! ## Section 3: Self-Notice Witness and `|I| = 2` Domain Sharpness Controls -/

section SharpnessControls

/-- **Self-Notice Witness (`b →_S b`):**
In `aStarPortedSpec n V` (`n ≥ 2`) for any `a ≠ b`, after prefix `S = [(p0, a, a)]`, `b` notices
itself (`NoticesOblivAfter (aStarPortedSpec n V) S b b`), confirming `Definition 11` requires
unconstrained `a, b`. -/
theorem aStar_self_notice_witness {n : ℕ} {V : Type} (hn : 2 ≤ n) {a b : V} (hab : a ≠ b) :
    let p0 : Fin n := ⟨0, by omega⟩
    let S : SeqExec n V := [(p0, a, a)]
    validSeq (aStarPortedSpec n V) S ∧
    NoticesOblivAfter (aStarPortedSpec n V) S b b ∧
    IsGoodObliv (aStarPortedSpec n V) := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  let S : SeqExec n V := [(p0, a, a)]
  have hS : validSeq (aStarPortedSpec n V) S := by
    simp [S, validSeq, validSeqFrom, aStarPortedSpec]
  have htwo : validSeq (aStarPortedSpec n V) (S ++ [(p1, b, b), (p0, b, a)]) := by
    simp [S, validSeq, validSeqFrom, aStarPortedSpec]
  have hone : validSeq (aStarPortedSpec n V) (S ++ [(p0, b, b)]) := by
    simp [S, validSeq, validSeqFrom, aStarPortedSpec]
  have hSelf : NoticesOblivAfter (aStarPortedSpec n V) S b b := by
    rw [noticesOblivAfter_iff_exists (aStar_isOblivious n V) hn hS b b]
    exact ⟨p0, p1, hp01, b, a, b, htwo, hone, hab⟩
  exact ⟨hS, hSelf, ⟨S, hS, b, b, hSelf, hSelf⟩⟩

/-- Identity `n`-ported specification: every `ProposeSA(v)` operation unconditionally returns `v`. -/
def idPortedSpec (n : ℕ) (V : Type) : PortedSpec n V where
  Dom := Unit
  init := ()
  spec _ pv := ((), pv.2)

/-- `idPortedSpec` is oblivious (`stripPorts` invariant). -/
theorem id_isOblivious (n : ℕ) (V : Type) : IsOblivious (idPortedSpec n V) := by
  intro S₁ S₂ hstrip
  suffices h : ∀ S₁ S₂ : SeqExec n V, stripPorts S₁ = stripPorts S₂ →
      (validSeq (idPortedSpec n V) S₁ ↔ validSeq (idPortedSpec n V) S₂) from
    h S₁ S₂ hstrip
  intro S₁
  induction S₁ with
  | nil =>
    intro S₂ hst
    cases S₂ with
    | nil => exact Iff.rfl
    | cons _ _ => simp [stripPorts] at hst
  | cons t₁ r₁ ih =>
    intro S₂ hst
    cases S₂ with
    | nil => simp [stripPorts] at hst
    | cons t₂ r₂ =>
      rcases t₁ with ⟨p₁, v₁, u₁⟩
      rcases t₂ with ⟨p₂, v₂, u₂⟩
      simp only [stripPorts, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hst
      rcases hst with ⟨⟨rfl, rfl⟩, hrest⟩
      simp only [validSeq, validSeqFrom, idPortedSpec]
      exact and_congr Iff.rfl (ih r₂ hrest)

private theorem id_validSeqFrom_iff {n : ℕ} {V : Type} (s : Unit) (S : SeqExec n V) :
    validSeqFrom (idPortedSpec n V) s S ↔ ∀ t ∈ S, t.2.2 = t.2.1 := by
  cases s
  induction S with
  | nil => simp [validSeqFrom]
  | cons t rest ih =>
    rcases t with ⟨p, v, u⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    change (v = u ∧ validSeqFrom (idPortedSpec n V) PUnit.unit rest) ↔ _
    rw [ih]
    exact and_congr eq_comm Iff.rfl

/-- Over the 2-element domain `Bool`, `idPortedSpec n Bool` is an oblivious `(n, 2)`-DLSA object
for every `n ≥ 1` (`|I| = 2` sharpness control). -/
def idDLSASpec (n : ℕ) (hn : 1 ≤ n) : DLSASpec n 2 Bool where
  toPortedSpec := idPortedSpec n Bool
  hn := hn
  hk := by decide
  seq_validity S hS := by
    have hId := (id_validSeqFrom_iff () S).1 hS
    clear hS
    suffices hgen : ∀ (S' : SeqExec n Bool) (seen : List Bool),
        (∀ t ∈ S', t.2.2 = t.2.1) → SeqValidityFrom seen S' from hgen S [] hId
    intro S'
    induction S' with
    | nil => intro _ _; trivial
    | cons t rest ih =>
      intro seen hAll
      rcases t with ⟨p, v, u⟩
      exact ⟨Or.inl (hAll (p, v, u) List.mem_cons_self),
        ih (v :: seen) (fun x hx => hAll x (List.mem_cons_of_mem _ hx))⟩
  seq_agreement S _ := by
    have hsub : (S.map (fun t => t.2.2)).toFinset ⊆ ({false, true} : Finset Bool) := by
      intro x _
      cases x <;> simp
    exact le_trans (Finset.card_le_card hsub) (by decide)

private def idHistSteps {n : ℕ} {V : Type} : List (ObjEvent n V) → List (ℕ × Fin n × V × V)
  | [] => []
  | .inv id pt v :: rest => (id, pt, v, v) :: idHistSteps rest
  | .resp _ _ _ :: rest => idHistSteps rest

private theorem idHistSteps_append {n : ℕ} {V : Type} (H₁ H₂ : List (ObjEvent n V)) :
    idHistSteps (H₁ ++ H₂) = idHistSteps H₁ ++ idHistSteps H₂ := by
  induction H₁ with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [idHistSteps, ih]

private theorem idHist_linWitness {n : ℕ} {V : Type}
    {H : List (ObjEvent n V)}
    (h3 : ∀ id pt u, .resp id pt u ∈ H → .inv id pt u ∈ H)
    (hNodup : ((idHistSteps H).map Prod.fst).Nodup)
    (h4 : ∀ a b, Precedes H a b → ListBefore ((idHistSteps H).map Prod.fst) a b) :
    Nonempty (Footnote2LinWitness (idPortedSpec n V) [] H) := by
  have hInvMem : ∀ e ∈ idHistSteps H, .inv e.1 e.2.1 e.2.2.1 ∈ H ∧ e.2.2.2 = e.2.2.1 := by
    intro e he
    clear h3 hNodup h4
    induction H with
    | nil => simp [idHistSteps] at he
    | cons ev rest ih =>
      cases ev with
      | resp _ _ _ =>
        simp only [idHistSteps] at he
        obtain ⟨hm, heq⟩ := ih he
        exact ⟨List.mem_cons_of_mem _ hm, heq⟩
      | inv id pt v =>
        simp only [idHistSteps] at he
        rcases List.mem_cons.1 he with rfl | he'
        · exact ⟨List.mem_cons_self, rfl⟩
        · obtain ⟨hm, heq⟩ := ih he'
          exact ⟨List.mem_cons_of_mem _ hm, heq⟩
  refine ⟨{
    linSteps := idHistSteps H
    nodup_ids := hNodup
    inv_mem := fun e he => (hInvMem e he).1
    resp_mem := fun id pt u hr => by
      have hinv := h3 id pt u hr
      clear h3 hNodup h4 hInvMem hr
      induction H with
      | nil => cases hinv
      | cons ev rest ih =>
        cases ev with
        | resp _ _ _ =>
          simp only [idHistSteps]
          rcases List.mem_cons.1 hinv with h | h
          · cases h
          · exact ih h
        | inv id' pt' v' =>
          simp only [idHistSteps]
          rcases List.mem_cons.1 hinv with hEq | hrest
          · injection hEq with hid hpt hv; subst hid; subst hpt; subst hv
            exact ⟨u, List.mem_cons_self⟩
          · obtain ⟨v, hv⟩ := ih hrest
            exact ⟨v, List.mem_cons_of_mem _ hv⟩
    seq_valid := by
      simp only [List.nil_append]
      rw [validSeq]
      change validSeqFrom (idPortedSpec n V) () _
      rw [id_validSeqFrom_iff]
      intro t ht
      rcases List.mem_map.1 ht with ⟨e, he, rfl⟩
      exact (hInvMem e he).2
    real_time := fun e₁ _ e₂ _ hp => h4 e₁.1 e₂.1 hp
  }⟩

private abbrev rwOfIdProto {n : ℕ} {V RegIdx RegVal : Type}
    (v₀ : V) (P : TwoProcObjProto n V RegIdx RegVal) :
    TwoProcRWProto V RegIdx RegVal where
  State := P.State × Option V
  initReg := P.initReg
  initState pid v := (P.initState pid v, none)
  decided st := P.decided st.1
  nextAct pid st :=
    match P.nextAct pid st.1 with
    | .writeReg r val => .writeReg r val
    | .readReg r => .readReg r
    | .invObj _ _ => .decide v₀
    | .waitResp => .decide v₀
    | .decide val => .decide val
    | .halted => .halted
  stepFn pid st res :=
    match P.nextAct pid st.1 with
    | .writeReg _ _ => (P.stepFn pid st.1 none, st.2)
    | .readReg _ => (P.stepFn pid st.1 (res.map Sum.inl), st.2)
    | .invObj _ val => (P.stepFn pid st.1 none, some val)
    | .waitResp => (P.stepFn pid st.1 (st.2.map Sum.inr), none)
    | .decide _ => (P.stepFn pid st.1 none, st.2)
    | .halted => st
  stepFn_decided_mono pid st res v hd := by
    cases P.nextAct pid st.1 <;> dsimp only <;>
      try exact P.stepFn_decided_mono pid st.1 _ v hd
    exact hd

private theorem id_rw_step_procState_ne {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) (C : TwoProcRWConfig P) {p q : Fin 2} (hne : q ≠ p) :
    (P.step C p).procState q = C.procState q := by
  simp only [TwoProcRWProto.step]
  cases P.decided (C.procState p) with
  | some _ => rfl
  | none => cases P.nextAct p (C.procState p) <;> simp [Function.update_of_ne hne]

private structure IdProtoSim {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (v₀ : V) (P : TwoProcObjProto n V RegIdx RegVal) (inp : Fin 2 → V)
    (C_rw : TwoProcRWConfig (rwOfIdProto v₀ P)) (C_o : TwoProcObjConfig P) : Prop where
  reach : P.ReachableAdm (idPortedSpec n V) [] inp C_o
  regsEq : C_o.regs = C_rw.regs
  stateEq : ∀ pid : Fin 2, C_o.procState pid = (C_rw.procState pid).1
  pendEq : ∀ pid id pt v, C_o.pending pid = some (id, pt, v) →
    (C_rw.procState pid).2 = some v ∧ .inv id pt v ∈ C_o.hist
  histInv :
    (∀ id pt v, .inv id pt v ∈ C_o.hist → id < C_o.nextId) ∧
    (∀ id pt₁ pt₂ v₁ v₂, .inv id pt₁ v₁ ∈ C_o.hist → .inv id pt₂ v₂ ∈ C_o.hist →
      pt₁ = pt₂ ∧ v₁ = v₂) ∧
    (∀ id pt u, .resp id pt u ∈ C_o.hist → .inv id pt u ∈ C_o.hist) ∧
    ((idHistSteps C_o.hist).map Prod.fst).Nodup ∧
    (∀ a b, Precedes C_o.hist a b → ListBefore ((idHistSteps C_o.hist).map Prod.fst) a b)

private theorem mem_idHistSteps_fst {n : ℕ} {V : Type} {H : List (ObjEvent n V)}
    {id : ℕ} {pt : Fin n} {v : V} (hm : .inv id pt v ∈ H) :
    id ∈ (idHistSteps H).map Prod.fst := by
  induction H with
  | nil => cases hm
  | cons ev rest ih =>
    cases ev with
    | resp _ _ _ =>
      rcases List.mem_cons.1 hm with h | h
      · cases h
      · exact ih h
    | inv _ _ _ =>
      rcases List.mem_cons.1 hm with h | hrest
      · injection h with hid _ _; subst hid; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hrest)

private theorem exists_inv_of_idHistSteps_fst {n : ℕ} {V : Type} {H : List (ObjEvent n V)}
    {id : ℕ} (hm : id ∈ (idHistSteps H).map Prod.fst) :
    ∃ pt v, .inv id pt v ∈ H := by
  induction H with
  | nil => simp [idHistSteps] at hm
  | cons ev rest ih =>
    cases ev with
    | resp _ _ _ =>
      obtain ⟨pt, v, h⟩ := ih hm
      exact ⟨pt, v, List.mem_cons_of_mem _ h⟩
    | inv id' pt' v' =>
      simp only [idHistSteps, List.map_cons, List.mem_cons] at hm
      rcases hm with rfl | hrest
      · exact ⟨pt', v', List.mem_cons_self⟩
      · obtain ⟨pt, v, h⟩ := ih hrest
        exact ⟨pt, v, List.mem_cons_of_mem _ h⟩

private theorem idProto_sim_step {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {v₀ : V} {P : TwoProcObjProto n V RegIdx RegVal}
    (hWF : ClientWellFormed P (idPortedSpec n V) [])
    {inp : Fin 2 → V} {C_rw : TwoProcRWConfig (rwOfIdProto v₀ P)} {C_o : TwoProcObjConfig P}
    (hSim : IdProtoSim v₀ P inp C_rw C_o) (pid : Fin 2) :
    ∃ ro, P.StepEnabled (idPortedSpec n V) [] C_o (pid, ro) ∧
      IdProtoSim v₀ P inp ((rwOfIdProto v₀ P).step C_rw pid) (P.step C_o (pid, ro)) := by
  cases hdec : P.decided (C_o.procState pid) with
  | some v =>
    have hdecRW : (rwOfIdProto v₀ P).decided (C_rw.procState pid) = some v := by
      simp [rwOfIdProto, ← hSim.stateEq pid, hdec]
    have hStepRW : (rwOfIdProto v₀ P).step C_rw pid = C_rw := by
      rw [TwoProcRWProto.step, hdecRW]
    have hStepO : P.step C_o (pid, none) = C_o := by
      rw [TwoProcObjProto.step]; simp [hdec]
    have henO : P.StepEnabled (idPortedSpec n V) [] C_o (pid, none) := by
      simp [TwoProcObjProto.StepEnabled, hdec]
    refine ⟨none, henO, ?_⟩
    rw [hStepRW, hStepO]; exact hSim
  | none =>
    have hdecRW : (rwOfIdProto v₀ P).decided (C_rw.procState pid) = none := by
      simp [rwOfIdProto, ← hSim.stateEq pid, hdec]
    have hWFpid := hWF inp C_o pid hSim.reach hdec
    cases hna : P.nextAct pid (C_o.procState pid) with
    | writeReg r val =>
      have henO : P.StepEnabled (idPortedSpec n V) [] C_o (pid, none) := by
        simp [TwoProcObjProto.StepEnabled, hdec, hna]
      have hStepRW : (rwOfIdProto v₀ P).step C_rw pid =
          { regs := Function.update C_rw.regs r val
            procState := Function.update C_rw.procState pid
              (P.stepFn pid (C_o.procState pid) none, (C_rw.procState pid).2) } := by
        rw [TwoProcRWProto.step, hdecRW]
        dsimp only [rwOfIdProto]
        simp only [← hSim.stateEq pid, hna]
      have hStepO : P.step C_o (pid, none) =
          { C_o with
            regs := Function.update C_o.regs r val
            procState := Function.update C_o.procState pid
              (P.stepFn pid (C_o.procState pid) none) } := by
        rw [TwoProcObjProto.step]; simp [hdec, hna]
      refine ⟨none, henO, .step (pid, none) hSim.reach henO, ?_, ?_, ?_, ?_⟩
      · rw [hStepRW, hStepO, hSim.regsEq]
      · intro q; by_cases hqp : q = pid
        · subst hqp; rw [hStepRW, hStepO]; simp [Function.update_self]
        · rw [id_rw_step_procState_ne _ _ hqp, P.step_procState_ne _ _ hqp, hSim.stateEq q]
      · intro q id pt v hq
        have hq' : C_o.pending q = some (id, pt, v) := by rw [hStepO] at hq; exact hq
        obtain ⟨hv1, hv2⟩ := hSim.pendEq q id pt v hq'
        refine ⟨?_, by rw [hStepO]; exact hv2⟩
        by_cases hqp : q = pid
        · subst hqp; rw [hStepRW]; simp [Function.update_self, hv1]
        · rw [id_rw_step_procState_ne _ _ hqp]; exact hv1
      · rw [hStepO]; exact hSim.histInv
    | readReg r =>
      have henO : P.StepEnabled (idPortedSpec n V) [] C_o (pid, none) := by
        simp [TwoProcObjProto.StepEnabled, hdec, hna]
      have hStepRW : (rwOfIdProto v₀ P).step C_rw pid =
          { regs := C_rw.regs
            procState := Function.update C_rw.procState pid
              (P.stepFn pid (C_o.procState pid) (some (.inl (C_rw.regs r))),
                (C_rw.procState pid).2) } := by
        rw [TwoProcRWProto.step, hdecRW]
        dsimp only [rwOfIdProto]
        simp only [← hSim.stateEq pid, hna]
        rfl
      have hStepO : P.step C_o (pid, none) =
          { C_o with
            procState := Function.update C_o.procState pid
              (P.stepFn pid (C_o.procState pid) (some (.inl (C_o.regs r)))) } := by
        rw [TwoProcObjProto.step]; simp [hdec, hna]
      refine ⟨none, henO, .step (pid, none) hSim.reach henO, ?_, ?_, ?_, ?_⟩
      · rw [hStepRW, hStepO, hSim.regsEq]
      · intro q; by_cases hqp : q = pid
        · subst hqp; rw [hStepRW, hStepO]; simp [Function.update_self, hSim.regsEq]
        · rw [id_rw_step_procState_ne _ _ hqp, P.step_procState_ne _ _ hqp, hSim.stateEq q]
      · intro q id pt v hq
        have hq' : C_o.pending q = some (id, pt, v) := by rw [hStepO] at hq; exact hq
        obtain ⟨hv1, hv2⟩ := hSim.pendEq q id pt v hq'
        refine ⟨?_, by rw [hStepO]; exact hv2⟩
        by_cases hqp : q = pid
        · subst hqp; rw [hStepRW]; simp [Function.update_self, hv1]
        · rw [id_rw_step_procState_ne _ _ hqp]; exact hv1
      · rw [hStepO]; exact hSim.histInv
    | invObj port val =>
      obtain ⟨hPendNone, hPortFree, _⟩ := hWFpid.1 port val hna
      have henO : P.StepEnabled (idPortedSpec n V) [] C_o (pid, none) := by
        simp only [TwoProcObjProto.StepEnabled, hdec, hna]
        exact ⟨trivial, hPendNone, hPortFree⟩
      have hStepRW : (rwOfIdProto v₀ P).step C_rw pid =
          { regs := C_rw.regs
            procState := Function.update C_rw.procState pid
              (P.stepFn pid (C_o.procState pid) none, some val) } := by
        rw [TwoProcRWProto.step, hdecRW]
        dsimp only [rwOfIdProto]
        simp only [← hSim.stateEq pid, hna]
      have hStepO : P.step C_o (pid, none) =
          { C_o with
            procState := Function.update C_o.procState pid
              (P.stepFn pid (C_o.procState pid) none)
            pending := Function.update C_o.pending pid (some (C_o.nextId, port, val))
            nextId := C_o.nextId + 1
            hist := C_o.hist ++ [.inv C_o.nextId port val] } := by
        rw [TwoProcObjProto.step]; simp [hdec, hna]
      obtain ⟨hi1, hi2, hi3, hiNd, hiPr⟩ := hSim.histInv
      refine ⟨none, henO, .step (pid, none) hSim.reach henO, ?_, ?_, ?_, ?_⟩
      · rw [hStepRW, hStepO, hSim.regsEq]
      · intro q; by_cases hqp : q = pid
        · subst hqp; rw [hStepRW, hStepO]; simp [Function.update_self]
        · rw [id_rw_step_procState_ne _ _ hqp, P.step_procState_ne _ _ hqp, hSim.stateEq q]
      · intro q id pt v hq
        rw [hStepO] at hq
        by_cases hqp : q = pid
        · subst hqp
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, rfl, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [hStepRW]; simp [Function.update_self]
          · rw [hStepO]; exact List.mem_append_right _ List.mem_cons_self
        · simp only [Function.update_of_ne hqp] at hq
          obtain ⟨hv1, hv2⟩ := hSim.pendEq q id pt v hq
          refine ⟨?_, ?_⟩
          · rw [id_rw_step_procState_ne _ _ hqp]; exact hv1
          · rw [hStepO]; exact List.mem_append_left _ hv2
      · rw [hStepO]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro id pt v hm
          rcases List.mem_append.1 hm with hm | hm
          · exact Nat.lt_succ_of_lt (hi1 id pt v hm)
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
            rcases hm with ⟨rfl, rfl, rfl⟩
            dsimp only
            omega
        · intro id pt₁ pt₂ v₁ v₂ hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact hi2 id pt₁ pt₂ v₁ v₂ hm₁ hm₂
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₂
            have := hi1 id pt₁ v₁ hm₁; omega
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁
            have := hi1 id pt₂ v₂ hm₂; omega
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁ hm₂
            exact ⟨hm₁.2.1.trans hm₂.2.1.symm, hm₁.2.2.trans hm₂.2.2.symm⟩
        · intro id pt u hm
          rcases List.mem_append.1 hm with hm | hm
          · exact List.mem_append_left _ (hi3 id pt u hm)
          · simp at hm
        · rw [idHistSteps_append, idHistSteps, List.map_append, List.nodup_append]
          refine ⟨hiNd, List.nodup_singleton C_o.nextId, fun a ha b hb heq => ?_⟩
          simp only [idHistSteps, List.map_cons, List.map_nil, List.mem_singleton] at hb
          subst hb; subst heq
          obtain ⟨pt', v', hm'⟩ := exists_inv_of_idHistSteps_fst ha
          have := hi1 C_o.nextId pt' v' hm'; omega
        · intro a b hp
          rw [idHistSteps_append, idHistSteps, List.map_append]
          have hp' : Precedes C_o.hist a b ∨
              (∃ pt u, .resp a pt u ∈ C_o.hist ∧ b = C_o.nextId) := by
            clear hi1 hi2 hi3 hiNd hiPr hSim hWF hWFpid hPendNone hPortFree
              hStepRW hStepO henO
            generalize C_o.hist = H at hp
            induction H with
            | nil => simp [Precedes] at hp
            | cons ev rest ih =>
              cases ev with
              | inv _ _ _ =>
                simp only [List.cons_append, Precedes] at hp
                rcases ih hp with hp'' | ⟨pt', u', hm', hb⟩
                · exact Or.inl hp''
                · exact Or.inr ⟨pt', u', List.mem_cons_of_mem _ hm', hb⟩
              | resp i pt u =>
                simp only [List.cons_append, Precedes] at hp
                rcases hp with ⟨rfl, q, w, hm⟩ | hp'
                · rcases List.mem_append.1 hm with hm' | hm'
                  · exact Or.inl (Or.inl ⟨rfl, q, w, hm'⟩)
                  · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm'
                    exact Or.inr ⟨pt, u, List.mem_cons_self, hm'.1⟩
                · rcases ih hp' with hp'' | ⟨pt', u', hm', hb⟩
                  · exact Or.inl (Or.inr hp'')
                  · exact Or.inr ⟨pt', u', List.mem_cons_of_mem _ hm', hb⟩
          rcases hp' with hp'' | ⟨pt, u, hresp, rfl⟩
          · exact listBefore_append_right (hiPr a b hp'')
          · exact listBefore_append_last (mem_idHistSteps_fst (hi3 a pt u hresp))
    | waitResp =>
      obtain ⟨id, pt, v, hPend⟩ := hWFpid.2 hna
      obtain ⟨hCache, hInvMem⟩ := hSim.pendEq pid id pt v hPend
      have hStepRW : (rwOfIdProto v₀ P).step C_rw pid =
          { regs := C_rw.regs
            procState := Function.update C_rw.procState pid
              (P.stepFn pid (C_o.procState pid) (some (.inr v)), none) } := by
        rw [TwoProcRWProto.step, hdecRW]
        dsimp only [rwOfIdProto]
        simp only [← hSim.stateEq pid, hna, hCache]
        rfl
      have hStepO : P.step C_o (pid, some v) =
          { C_o with
            procState := Function.update C_o.procState pid
              (P.stepFn pid (C_o.procState pid) (some (.inr v)))
            pending := Function.update C_o.pending pid none
            hist := C_o.hist ++ [.resp id pt v] } := by
        rw [TwoProcObjProto.step]; simp [hdec, hna, hPend]
      obtain ⟨hi1, hi2, hi3, hiNd, hiPr⟩ := hSim.histInv
      have hWit :
          Nonempty (Footnote2LinWitness (idPortedSpec n V) [] (P.step C_o (pid, some v)).hist) := by
        rw [hStepO]
        apply idHist_linWitness
        · intro id' pt' u' hm
          rcases List.mem_append.1 hm with hm | hm
          · exact List.mem_append_left _ (hi3 id' pt' u' hm)
          · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
            rcases hm with ⟨rfl, rfl, rfl⟩
            exact List.mem_append_left _ hInvMem
        · simpa [idHistSteps_append, idHistSteps] using hiNd
        · intro a b hp
          rw [precedes_append_resp_iff] at hp
          simpa [idHistSteps_append, idHistSteps] using hiPr a b hp
      have henO : P.StepEnabled (idPortedSpec n V) [] C_o (pid, some v) := by
        simp only [TwoProcObjProto.StepEnabled, hdec, hna]
        exact ⟨⟨id, pt, v, v, hPend, rfl⟩, hWit⟩
      refine ⟨some v, henO, .step (pid, some v) hSim.reach henO, ?_, ?_, ?_, ?_⟩
      · rw [hStepRW, hStepO, hSim.regsEq]
      · intro q; by_cases hqp : q = pid
        · subst hqp; rw [hStepRW, hStepO]; simp [Function.update_self]
        · rw [id_rw_step_procState_ne _ _ hqp, P.step_procState_ne _ _ hqp, hSim.stateEq q]
      · intro q id' pt' v' hq
        rw [hStepO] at hq
        by_cases hqp : q = pid
        · subst hqp; simp at hq
        · simp only [Function.update_of_ne hqp] at hq
          obtain ⟨hv1, hv2⟩ := hSim.pendEq q id' pt' v' hq
          refine ⟨?_, ?_⟩
          · rw [id_rw_step_procState_ne _ _ hqp]; exact hv1
          · rw [hStepO]; exact List.mem_append_left _ hv2
      · rw [hStepO]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro id' pt' v' hm
          rcases List.mem_append.1 hm with hm | hm
          · exact hi1 id' pt' v' hm
          · simp at hm
        · intro id' pt₁ pt₂ v₁ v₂ hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact hi2 id' pt₁ pt₂ v₁ v₂ hm₁ hm₂
          · simp at hm₂
          · simp at hm₁
          · simp at hm₁
        · intro id' pt' u' hm
          rcases List.mem_append.1 hm with hm | hm
          · exact List.mem_append_left _ (hi3 id' pt' u' hm)
          · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
            rcases hm with ⟨rfl, rfl, rfl⟩
            exact List.mem_append_left _ hInvMem
        · simpa [idHistSteps_append, idHistSteps] using hiNd
        · intro a b hp
          rw [precedes_append_resp_iff] at hp
          simpa [idHistSteps_append, idHistSteps] using hiPr a b hp
    | decide val =>
      have henO : P.StepEnabled (idPortedSpec n V) [] C_o (pid, none) := by
        simp [TwoProcObjProto.StepEnabled, hdec, hna]
      have hStepRW : (rwOfIdProto v₀ P).step C_rw pid =
          { regs := C_rw.regs
            procState := Function.update C_rw.procState pid
              (P.stepFn pid (C_o.procState pid) none, (C_rw.procState pid).2) } := by
        rw [TwoProcRWProto.step, hdecRW]
        dsimp only [rwOfIdProto]
        simp only [← hSim.stateEq pid, hna]
      have hStepO : P.step C_o (pid, none) =
          { C_o with
            procState := Function.update C_o.procState pid
              (P.stepFn pid (C_o.procState pid) none) } := by
        rw [TwoProcObjProto.step]; simp [hdec, hna]
      refine ⟨none, henO, .step (pid, none) hSim.reach henO, ?_, ?_, ?_, ?_⟩
      · rw [hStepRW, hStepO, hSim.regsEq]
      · intro q; by_cases hqp : q = pid
        · subst hqp; rw [hStepRW, hStepO]; simp [Function.update_self]
        · rw [id_rw_step_procState_ne _ _ hqp, P.step_procState_ne _ _ hqp, hSim.stateEq q]
      · intro q id pt v hq
        have hq' : C_o.pending q = some (id, pt, v) := by rw [hStepO] at hq; exact hq
        obtain ⟨hv1, hv2⟩ := hSim.pendEq q id pt v hq'
        refine ⟨?_, by rw [hStepO]; exact hv2⟩
        by_cases hqp : q = pid
        · subst hqp; rw [hStepRW]; simp [Function.update_self, hv1]
        · rw [id_rw_step_procState_ne _ _ hqp]; exact hv1
      · rw [hStepO]; exact hSim.histInv
    | halted =>
      have henO : P.StepEnabled (idPortedSpec n V) [] C_o (pid, none) := by
        simp [TwoProcObjProto.StepEnabled, hdec, hna]
      have hStepRW : (rwOfIdProto v₀ P).step C_rw pid = C_rw := by
        rw [TwoProcRWProto.step, hdecRW]
        dsimp only [rwOfIdProto]
        simp only [← hSim.stateEq pid, hna]
      have hStepO : P.step C_o (pid, none) = C_o := by
        rw [TwoProcObjProto.step]; simp [hdec, hna]
      refine ⟨none, henO, ?_⟩
      rw [hStepRW, hStepO]; exact hSim

/-- **`|I| ≥ 3` Domain Sharpness Negative Control:**
No `ClientWellFormed` 2-process protocol over `idPortedSpec n V` can solve 2-consensus when `V`
contains two distinct values `a ≠ b`. -/
theorem idPortedSpec_no_2consensus_wf {n : ℕ} {V : Type} {a b : V} (hab : a ≠ b) :
    ¬ CanSolve2ConsensusWF (idPortedSpec n V) := by
  rintro ⟨RegIdx, RegVal, inst, P, hWF, hSol⟩
  have hSimInit : ∀ inp,
      IdProtoSim a P inp ((rwOfIdProto a P).initConfig inp) (P.initConfig inp) := fun inp =>
    ⟨.init, rfl, fun _ => rfl, fun _ _ _ _ h => by simp [TwoProcObjProto.initConfig] at h,
     fun _ _ _ h => by simp [TwoProcObjProto.initConfig] at h,
     fun _ _ _ _ _ h => by simp [TwoProcObjProto.initConfig] at h,
     fun _ _ _ h => by simp [TwoProcObjProto.initConfig] at h,
     by simp [TwoProcObjProto.initConfig, idHistSteps],
     fun _ _ h => by simp [TwoProcObjProto.initConfig, Precedes] at h⟩
  have hReachSim : ∀ inp (sched : List (Fin 2)),
      ∃ C_o, IdProtoSim a P inp ((rwOfIdProto a P).exec ((rwOfIdProto a P).initConfig inp) sched)
        C_o := by
    intro inp sched
    suffices h : ∀ (C_rw : TwoProcRWConfig (rwOfIdProto a P)) (C_o : TwoProcObjConfig P),
        IdProtoSim a P inp C_rw C_o →
        ∃ C_o', IdProtoSim a P inp ((rwOfIdProto a P).exec C_rw sched) C_o' from
      h ((rwOfIdProto a P).initConfig inp) (P.initConfig inp) (hSimInit inp)
    induction sched with
    | nil => intro C_rw C_o hSim; exact ⟨C_o, hSim⟩
    | cons pid rest ih =>
      intro C_rw C_o hSim
      obtain ⟨_, _, hSim'⟩ := idProto_sim_step hWF hSim pid
      exact ih ((rwOfIdProto a P).step C_rw pid) _ hSim'
  have hRW : (rwOfIdProto a P).Solves2Consensus := by
    refine ⟨?_, ?_, ?_⟩
    · intro inp C_rw p q u v ⟨sched, hsched⟩ hdp hdq
      subst hsched
      obtain ⟨C_o, hSim⟩ := hReachSim inp sched
      have hp : P.decided (C_o.procState p) = some u := by rw [hSim.stateEq p]; exact hdp
      have hq : P.decided (C_o.procState q) = some v := by rw [hSim.stateEq q]; exact hdq
      exact hSol.agreement inp C_o p q u v hSim.reach hp hq
    · intro inp C_rw p v ⟨sched, hsched⟩ hdp
      subst hsched
      obtain ⟨C_o, hSim⟩ := hReachSim inp sched
      have hp : P.decided (C_o.procState p) = some v := by rw [hSim.stateEq p]; exact hdp
      exact hSol.validity inp C_o p v hSim.reach hp
    · intro inp runRW CseqRW h0RW hstepRW p hinf
      classical
      let simSeq : (t : ℕ) →
          { C_o : TwoProcObjConfig P // IdProtoSim a P inp (CseqRW t) C_o } :=
        Nat.rec ⟨P.initConfig inp, h0RW ▸ hSimInit inp⟩ (fun t acc =>
          let hex := idProto_sim_step hWF acc.2 (runRW t)
          ⟨P.step acc.1 (runRW t, Classical.choose hex),
            (hstepRW t).symm ▸ (Classical.choose_spec hex).2⟩)
      let runO : ℕ → Fin 2 × Option V := fun t =>
        (runRW t, Classical.choose (idProto_sim_step hWF (simSeq t).2 (runRW t)))
      let CseqO : ℕ → TwoProcObjConfig P := fun t => (simSeq t).1
      have hStepO : ∀ t, P.StepEnabled (idPortedSpec n V) [] (CseqO t) (runO t) ∧
          CseqO (t + 1) = P.step (CseqO t) (runO t) := fun t => by
        have hspec := Classical.choose_spec (idProto_sim_step hWF (simSeq t).2 (runRW t))
        exact ⟨hspec.1, rfl⟩
      obtain ⟨t, ht⟩ := hSol.waitFree inp runO CseqO rfl hStepO p hinf
      refine ⟨t, ?_⟩
      dsimp only [rwOfIdProto]
      rw [← (simSeq t).2.stateEq p]; exact ht
  exact twoProc_rw_consensus_impossible (rwOfIdProto a P) hab hRW

/-- **`|I| = 2` Domain Sharpness Control (`idDLSASpec`):**
For every `n ≥ 1`, `idDLSASpec n hn` is an oblivious `(n, 2)`-DLSA object over `Bool` (`|V| = 2`)
that cannot solve 2-consensus via any `ClientWellFormed` protocol, proving `|V| ≥ 3` is sharp for
`Theorem 19` and `Corollary 21`. -/
theorem idDLSASpec_no_2consensus (n : ℕ) (hn : 1 ≤ n) :
    IsOblivious (idDLSASpec n hn).toPortedSpec ∧
    ¬ CanSolve2ConsensusWF (idDLSASpec n hn).toPortedSpec :=
  ⟨id_isOblivious n Bool, idPortedSpec_no_2consensus_wf (a := false) (b := true) Bool.false_ne_true⟩

end SharpnessControls

end PNP.PiovezanHT19ObliviousSepTheorem
