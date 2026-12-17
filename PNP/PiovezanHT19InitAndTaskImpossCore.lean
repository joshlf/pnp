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

/-!
# Initialization Reduction, Shared Protocol Gadgets, and `(n, 2)`-SA Impossibility

Inline `0`-black-box infrastructure for Piovezan–Hadzilacos–Toueg (OPODIS 2019,
`doi:10.4230/LIPIcs.OPODIS.2019.16`):
1. **Inline Object-Initialization Reduction (Section 6, Borowsky–Gafni–Afek 1994):**
   - `bga94UninitProto` and `bga94_solves_2consensus` eliminate finite initialization prefixes `S₀`
     via the 4-register splitter-and-input-swap reduction (`R_p, R_q : Option V`, `A, B : Bool`),
     plus `bga94_noSwap_counterexample` showing agreement fails when input swapping is omitted.
2. **Shared Two-Operation Consensus Gadget:**
   - `twoOpConsensusProto` and `twoOpConsensusProto_solves_2consensus` unify the 2-operation
     notice-order consensus protocols used by `Lemma 14` and `Lemma 27`.
3. **Inline 2-Process RW Register Bivalence and `(n, 2)`-SA Task Elimination (Borowsky–Gafni 1993):**
   - `twoProc_rw_consensus_impossible`: self-contained 2-process atomic read/write register
     bivalence proof.
   - `aStarOracle`: explicit `(n, 2)`-SA task oracle behaving as `id` on 2-process single-port task
     executions (`saTask_2consensus_impossible`), contrasted with 3-port multi-shot consensus.
-/

set_option autoImplicit false

namespace PNP.PiovezanHT19InitAndTaskImpossCore

open PNP.PiovezanHT19DLSAModelCore

section BGA94Reduction


/-- Registers used by the BGA94 uninitialized-object splitter reduction: two shared `Option V`
proposal registers (`rp`, `rq`), two `Bool` splitter flags (`regA`, `regB`), and all registers
of the underlying initialized protocol `P`. -/
inductive BgaReg (RegIdx : Type) where
  | rp
  | rq
  | regA
  | regB
  | inner (r : RegIdx)
  deriving DecidableEq

/-- Register values used by `BgaReg`. -/
inductive BgaVal (V RegVal : Type) where
  | optV (v : Option V)
  | flag (b : Bool)
  | inner (rv : RegVal)
  deriving DecidableEq

/-- Local process state for the BGA94 uninitialized-object reduction wrapping `P.State`. -/
inductive BgaState (State : Type) (n : ℕ) (V : Type) where
  | pWriteRp (vp : V)
  | pInitInv (vp : V) (rem : SeqExec n V)
  | pInitWait (vp : V) (rem : SeqExec n V)
  | pReadB (vp : V)
  | pReadRq (vp : V)
  | qWriteRq (vq : V)
  | qWriteB (vq : V)
  | qReadA (vq : V)
  | qReadRp (vq : V)
  | runP (s : State)
  | decided (v : V)

/-- Local decision extractor for `BgaState`. -/
def bgaDecided {State : Type} {n : ℕ} {V : Type} (pDecided : State → Option V) :
    BgaState State n V → Option V
  | .runP s => pDecided s
  | .decided v => some v
  | _ => none

/-- Initial register map for `bga94UninitProto`. -/
def bgaInitReg {RegIdx RegVal V : Type} (initReg : RegIdx → RegVal) :
    BgaReg RegIdx → BgaVal V RegVal
  | .rp => .optV none
  | .rq => .optV none
  | .regA => .flag false
  | .regB => .flag false
  | .inner r => .inner (initReg r)

/-- Next action poised by a process in `bga94UninitProto`. -/
def bgaNextAct {n : ℕ} {V RegIdx RegVal : Type}
    (P : TwoProcObjProto n V RegIdx RegVal) (pid : Fin 2) :
    BgaState P.State n V → TwoProcObjAct n V (BgaReg RegIdx) (BgaVal V RegVal)
  | .pWriteRp vp => .writeReg .rp (.optV (some vp))
  | .pInitInv _ [] => .writeReg .regA (.flag true)
  | .pInitInv _ ((pt, v, _) :: _) => .invObj pt v
  | .pInitWait _ _ => .waitResp
  | .pReadB _ => .readReg .regB
  | .pReadRq _ => .readReg .rq
  | .qWriteRq vq => .writeReg .rq (.optV (some vq))
  | .qWriteB _ => .writeReg .regB (.flag true)
  | .qReadA _ => .readReg .regA
  | .qReadRp _ => .readReg .rp
  | .runP s =>
    match P.nextAct pid s with
    | .writeReg r rv => .writeReg (.inner r) (.inner rv)
    | .readReg r => .readReg (.inner r)
    | .invObj pt v => .invObj pt v
    | .waitResp => .waitResp
    | .decide v => .decide v
    | .halted => .halted
  | .decided _ => .halted

/-- Local state update for `bga94UninitProto`. -/
def bgaStepFn {n : ℕ} {V RegIdx RegVal : Type}
    (S₀ : SeqExec n V) (P : TwoProcObjProto n V RegIdx RegVal) (pid : Fin 2)
    (st : BgaState P.State n V) (res : Option (Sum (BgaVal V RegVal) V)) :
    BgaState P.State n V :=
  match st with
  | .pWriteRp vp => .pInitInv vp S₀
  | .pInitInv vp [] => .pReadB vp
  | .pInitInv vp (_ :: rest) => .pInitWait vp rest
  | .pInitWait vp rest => .pInitInv vp rest
  | .pReadB vp =>
    match res with
    | some (.inl (.flag false)) => .decided vp
    | _ => .pReadRq vp
  | .pReadRq vp =>
    match res with
    | some (.inl (.optV (some vq))) => .runP (P.initState pid vq)
    | _ => .decided vp
  | .qWriteRq vq => .qWriteB vq
  | .qWriteB vq => .qReadA vq
  | .qReadA vq =>
    match res with
    | some (.inl (.flag false)) => .decided vq
    | _ => .qReadRp vq
  | .qReadRp vq =>
    match res with
    | some (.inl (.optV (some vp))) => .runP (P.initState pid vp)
    | _ => .decided vq
  | .runP s =>
    let resP : Option (Sum RegVal V) :=
      match res with
      | some (.inl (.inner rv)) => some (.inl rv)
      | some (.inr u) => some (.inr u)
      | _ => none
    .runP (P.stepFn pid s resP)
  | .decided v => .decided v

/-- Inline Borowsky–Gafni–Afek (1994) splitter-and-input-swap reduction compiling any 2-consensus
protocol `P` over initialized `(O, S₀)` into a 2-consensus protocol over uninitialized `(O, [])`. -/
def bga94UninitProto {n : ℕ} {V RegIdx RegVal : Type}
    (S₀ : SeqExec n V) (P : TwoProcObjProto n V RegIdx RegVal) :
    TwoProcObjProto n V (BgaReg RegIdx) (BgaVal V RegVal) where
  State := BgaState P.State n V
  initReg := bgaInitReg P.initReg
  initState pid v := if pid = 0 then .pWriteRp v else .qWriteRq v
  decided := bgaDecided P.decided
  nextAct := bgaNextAct P
  stepFn := bgaStepFn S₀ P
  stepFn_decided_mono pid st res v hd := by
    cases st with
    | runP s =>
      simp only [bgaDecided] at hd
      simp only [bgaStepFn, bgaDecided]
      exact P.stepFn_decided_mono pid s _ v hd
    | decided w => exact hd
    | _ => simp [bgaDecided] at hd

private theorem bga_init_wait_resp_eq {n : ℕ} {V : Type} {O : PortedSpec n V}
    {pref : SeqExec n V} {pt : Fin n} {v u u' : V}
    (hval : validSeq O (pref ++ [(pt, v, u)]))
    (hW : Nonempty (Footnote2LinWitness O []
      (seqHist 0 pref ++ [.inv pref.length pt v, .resp pref.length pt u']))) :
    u' = u := by
  rcases hW with ⟨W⟩
  have hmin : HasMinId (0 + pref.length)
      [.inv pref.length pt v, .resp pref.length pt u'] := by
    refine ⟨fun id q w hm => ?_, fun id q w hm => ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with h | h
      · injection h with hid; omega
      · cases h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with h | h
      · cases h
      · injection h with hid; omega
  obtain ⟨W'⟩ := peelSeqHist pref 0 [] [.inv pref.length pt v, .resp pref.length pt u']
    (validSeq_prefix O hval) hmin W
  obtain ⟨v', hv'⟩ := W'.resp_mem pref.length pt u' (by simp)
  cases hls : W'.linSteps with
  | nil => rw [hls] at hv'; simp at hv'
  | cons hd tl =>
    have hhdInv := W'.inv_mem hd (hls ▸ List.mem_cons_self)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hhdInv
    rcases hhdInv with hhdEq | hbad
    · injection hhdEq with hid hpt hv
      have hnd := W'.nodup_ids
      rw [hls, List.map_cons, List.nodup_cons] at hnd
      rw [hls] at hv'
      rcases List.mem_cons.1 hv' with heq | htl
      · have hhd4 : hd.2.2.2 = u' := (congrArg (fun x => x.2.2.2) heq).symm
        have hsq := W'.seq_valid
        rw [hls, List.map_cons] at hsq
        have hhdSnd : hd.2 = (pt, v, u') := by
          rcases hd with ⟨_, _, _, _⟩; exact Prod.ext hpt (Prod.ext hv hhd4)
        rw [hhdSnd] at hsq
        have h1 : validSeq O (pref ++ [(pt, v, u')]) :=
          validSeq_prefix O (by simpa [List.append_assoc] using hsq)
        exact seq_deterministic O h1 hval
      · exact False.elim (hnd.1 (hid ▸ List.mem_map.2 ⟨_, htl, rfl⟩))
    · cases hbad

private theorem bga_lin_project {n : ℕ} {V : Type} {O : PortedSpec n V} {S₀ : SeqExec n V}
    (hS₀ : validSeq O S₀) {H' : List (ObjEvent n V)}
    (hW : Nonempty (Footnote2LinWitness O [] (seqHist 0 S₀ ++ shiftHist S₀.length H'))) :
    Nonempty (Footnote2LinWitness O S₀ H') := by
  rcases hW with ⟨W⟩
  have hmin : HasMinId (0 + S₀.length) (shiftHist S₀.length H') := by
    simpa using shiftHist_hasMinId S₀.length H'
  obtain ⟨W₁⟩ := peelSeqHist S₀ 0 [] (shiftHist S₀.length H') (by simpa using hS₀) hmin W
  exact unshiftLinWitness W₁

private def bgaSwappedInp {V : Type} (inp : Fin 2 → V) : Fin 2 → V :=
  fun i => if i = 0 then inp 1 else inp 0

private def bgaShiftPending {n : ℕ} {V : Type} (k : ℕ)
    (op : Option (ℕ × Fin n × V)) : Option (ℕ × Fin n × V) :=
  op.map (fun t => (k + t.1, t.2))

private def bgaPPhase {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (S₀ : SeqExec n V) (P : TwoProcObjProto n V RegIdx RegVal) (inp : Fin 2 → V)
    (C : TwoProcObjConfig (bga94UninitProto S₀ P)) (C_P : TwoProcObjConfig P) : Prop :=
  match C.procState 0 with
  | .pWriteRp vp =>
    vp = inp 0 ∧ C.regs .regA = .flag false ∧ C.regs .rp = .optV none ∧
    C.pending 0 = none ∧ C.pending 1 = none ∧ C.nextId = 0 ∧ C.hist = [] ∧
    C_P = P.initConfig (bgaSwappedInp inp)
  | .pInitInv vp rem =>
    vp = inp 0 ∧ C.regs .regA = .flag false ∧ C.regs .rp = .optV (some (inp 0)) ∧
    C.pending 0 = none ∧ C.pending 1 = none ∧
    (∃ pref, pref ++ rem = S₀ ∧ C.nextId = pref.length ∧ C.hist = seqHist 0 pref) ∧
    C_P = P.initConfig (bgaSwappedInp inp)
  | .pInitWait vp rem =>
    vp = inp 0 ∧ C.regs .regA = .flag false ∧ C.regs .rp = .optV (some (inp 0)) ∧
    C.pending 1 = none ∧
    (∃ pref pt v u, pref ++ ((pt, v, u) :: rem) = S₀ ∧ C.nextId = pref.length + 1 ∧
      C.hist = seqHist 0 pref ++ [.inv pref.length pt v] ∧
      C.pending 0 = some (pref.length, pt, v)) ∧
    C_P = P.initConfig (bgaSwappedInp inp)
  | .pReadB vp =>
    vp = inp 0 ∧ C.regs .regA = .flag true ∧ C.regs .rp = .optV (some (inp 0)) ∧
    C_P.procState 0 = P.initState 0 (inp 1) ∧ C_P.pending 0 = none
  | .pReadRq vp =>
    vp = inp 0 ∧ C.regs .regA = .flag true ∧ C.regs .regB = .flag true ∧
    C.regs .rp = .optV (some (inp 0)) ∧
    C_P.procState 0 = P.initState 0 (inp 1) ∧ C_P.pending 0 = none
  | .decided vp =>
    vp = inp 0 ∧ C.regs .regA = .flag true ∧ C.regs .rp = .optV (some (inp 0)) ∧
    C_P.procState 0 = P.initState 0 (inp 1) ∧ C_P.pending 0 = none
  | .runP s =>
    C.regs .regA = .flag true ∧ C.regs .rp = .optV (some (inp 0)) ∧ C_P.procState 0 = s
  | _ => False

private def bgaQPhase {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (S₀ : SeqExec n V) (P : TwoProcObjProto n V RegIdx RegVal) (inp : Fin 2 → V)
    (C : TwoProcObjConfig (bga94UninitProto S₀ P)) (C_P : TwoProcObjConfig P) : Prop :=
  match C.procState 1 with
  | .qWriteRq vq =>
    vq = inp 1 ∧ C.regs .rq = .optV none ∧ C.regs .regB = .flag false ∧
    C_P.procState 1 = P.initState 1 (inp 0) ∧ C_P.pending 1 = none
  | .qWriteB vq =>
    vq = inp 1 ∧ C.regs .rq = .optV (some (inp 1)) ∧ C.regs .regB = .flag false ∧
    C_P.procState 1 = P.initState 1 (inp 0) ∧ C_P.pending 1 = none
  | .qReadA vq =>
    vq = inp 1 ∧ C.regs .rq = .optV (some (inp 1)) ∧ C.regs .regB = .flag true ∧
    C_P.procState 1 = P.initState 1 (inp 0) ∧ C_P.pending 1 = none
  | .qReadRp vq =>
    vq = inp 1 ∧ C.regs .regA = .flag true ∧
    C.regs .rq = .optV (some (inp 1)) ∧ C.regs .regB = .flag true ∧
    C_P.procState 1 = P.initState 1 (inp 0) ∧ C_P.pending 1 = none
  | .decided vq =>
    vq = inp 1 ∧ C.regs .rq = .optV (some (inp 1)) ∧ C.regs .regB = .flag true ∧
    C_P.procState 1 = P.initState 1 (inp 0) ∧ C_P.pending 1 = none
  | .runP s =>
    C.regs .regA = .flag true ∧ C.regs .rq = .optV (some (inp 1)) ∧
    C.regs .regB = .flag true ∧ C_P.procState 1 = s
  | _ => False

private def bgaNotDecidedPair {State : Type} {n : ℕ} {V : Type}
    (s₀ s₁ : BgaState State n V) : Prop :=
  (∃ v₀, s₀ = .decided v₀) → ∀ v₁, s₁ ≠ .decided v₁

private structure BgaSim {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (O : PortedSpec n V) (S₀ : SeqExec n V) (P : TwoProcObjProto n V RegIdx RegVal)
    (inp : Fin 2 → V) (C : TwoProcObjConfig (bga94UninitProto S₀ P))
    (C_P : TwoProcObjConfig P) : Prop where
  reachP : P.ReachableAdm O S₀ (bgaSwappedInp inp) C_P
  pPhase : bgaPPhase S₀ P inp C C_P
  qPhase : bgaQPhase S₀ P inp C C_P
  noBothFast : bgaNotDecidedPair (C.procState 0) (C.procState 1)
  postSync : C.regs .regA = .flag true →
    C.nextId = S₀.length + C_P.nextId ∧
    C.hist = seqHist 0 S₀ ++ shiftHist S₀.length C_P.hist ∧
    (∀ r, C.regs (.inner r) = .inner (C_P.regs r)) ∧
    (∀ pid, C.pending pid = bgaShiftPending S₀.length (C_P.pending pid))
  preInner : C.regs .regA = .flag false → ∀ r, C.regs (.inner r) = .inner (P.initReg r)
  pSoloIfQIdle : (∀ s, C.procState 1 ≠ .runP s) →
    P.ReachableSolo O S₀ (bgaSwappedInp inp) 0 C_P
  qSoloIfPIdle : (∀ s, C.procState 0 ≠ .runP s) →
    P.ReachableSolo O S₀ (bgaSwappedInp inp) 1 C_P

private theorem bgaQPhase_preserve {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {S₀ : SeqExec n V} {P : TwoProcObjProto n V RegIdx RegVal} {inp : Fin 2 → V}
    {C C' : TwoProcObjConfig (bga94UninitProto S₀ P)} {C_P C_P' : TwoProcObjConfig P}
    (hQ : bgaQPhase S₀ P inp C C_P)
    (hSt : C'.procState 1 = C.procState 1)
    (hRq : C'.regs .rq = C.regs .rq) (hB : C'.regs .regB = C.regs .regB)
    (hA : C.regs .regA = .flag true → C'.regs .regA = .flag true)
    (hPSt : C_P'.procState 1 = C_P.procState 1) (hPPend : C_P'.pending 1 = C_P.pending 1) :
    bgaQPhase S₀ P inp C' C_P' := by
  simp only [bgaQPhase] at hQ ⊢
  rw [hSt]
  cases hs1 : C.procState 1 with
  | qWriteRq _ =>
    simp only [hs1] at hQ ⊢
    exact ⟨hQ.1, hRq ▸ hQ.2.1, hB ▸ hQ.2.2.1, hPSt ▸ hQ.2.2.2.1, hPPend ▸ hQ.2.2.2.2⟩
  | qWriteB _ =>
    simp only [hs1] at hQ ⊢
    exact ⟨hQ.1, hRq ▸ hQ.2.1, hB ▸ hQ.2.2.1, hPSt ▸ hQ.2.2.2.1, hPPend ▸ hQ.2.2.2.2⟩
  | qReadA _ =>
    simp only [hs1] at hQ ⊢
    exact ⟨hQ.1, hRq ▸ hQ.2.1, hB ▸ hQ.2.2.1, hPSt ▸ hQ.2.2.2.1, hPPend ▸ hQ.2.2.2.2⟩
  | qReadRp _ =>
    simp only [hs1] at hQ ⊢
    exact ⟨hQ.1, hA hQ.2.1, hRq ▸ hQ.2.2.1, hB ▸ hQ.2.2.2.1, hPSt ▸ hQ.2.2.2.2.1,
      hPPend ▸ hQ.2.2.2.2.2⟩
  | runP _ =>
    simp only [hs1] at hQ ⊢
    exact ⟨hA hQ.1, hRq ▸ hQ.2.1, hB ▸ hQ.2.2.1, hPSt ▸ hQ.2.2.2⟩
  | decided _ =>
    simp only [hs1] at hQ ⊢
    exact ⟨hQ.1, hRq ▸ hQ.2.1, hB ▸ hQ.2.2.1, hPSt ▸ hQ.2.2.2.1, hPPend ▸ hQ.2.2.2.2⟩
  | pWriteRp _ | pInitInv _ _ | pInitWait _ _ | pReadB _ | pReadRq _ =>
    simp only [hs1] at hQ

private theorem bgaPPhase_preserve {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {S₀ : SeqExec n V} {P : TwoProcObjProto n V RegIdx RegVal} {inp : Fin 2 → V}
    {C C' : TwoProcObjConfig (bga94UninitProto S₀ P)} {C_P C_P' : TwoProcObjConfig P}
    (hP : bgaPPhase S₀ P inp C C_P)
    (hSt : C'.procState 0 = C.procState 0)
    (hA : C'.regs .regA = C.regs .regA) (hRp : C'.regs .rp = C.regs .rp)
    (hB : C.regs .regB = .flag true → C'.regs .regB = .flag true)
    (hPend0 : C'.pending 0 = C.pending 0)
    (hPre : C.regs .regA = .flag false →
      C'.pending 1 = C.pending 1 ∧ C'.nextId = C.nextId ∧ C'.hist = C.hist ∧ C_P' = C_P)
    (hPSt : C_P'.procState 0 = C_P.procState 0) (hPPend : C_P'.pending 0 = C_P.pending 0) :
    bgaPPhase S₀ P inp C' C_P' := by
  simp only [bgaPPhase] at hP ⊢
  rw [hSt]
  cases hs0 : C.procState 0 with
  | pWriteRp _ =>
    simp only [hs0] at hP ⊢
    obtain ⟨hP1, hNid, hHist, hCP⟩ := hPre hP.2.1
    exact ⟨hP.1, hA ▸ hP.2.1, hRp ▸ hP.2.2.1, hPend0 ▸ hP.2.2.2.1,
      hP1 ▸ hP.2.2.2.2.1, hNid ▸ hP.2.2.2.2.2.1, hHist ▸ hP.2.2.2.2.2.2.1,
      hCP ▸ hP.2.2.2.2.2.2.2⟩
  | pInitInv _ _ =>
    simp only [hs0] at hP ⊢
    obtain ⟨hP1, hNid, hHist, hCP⟩ := hPre hP.2.1
    refine ⟨hP.1, hA ▸ hP.2.1, hRp ▸ hP.2.2.1, hPend0 ▸ hP.2.2.2.1,
      hP1 ▸ hP.2.2.2.2.1, ?_, hCP ▸ hP.2.2.2.2.2.2⟩
    rcases hP.2.2.2.2.2.1 with ⟨pref, hS, hN, hH⟩
    exact ⟨pref, hS, hNid ▸ hN, hHist ▸ hH⟩
  | pInitWait _ _ =>
    simp only [hs0] at hP ⊢
    obtain ⟨hP1, hNid, hHist, hCP⟩ := hPre hP.2.1
    refine ⟨hP.1, hA ▸ hP.2.1, hRp ▸ hP.2.2.1, hP1 ▸ hP.2.2.2.1, ?_, hCP ▸ hP.2.2.2.2.2⟩
    rcases hP.2.2.2.2.1 with ⟨pref, pt, v, u, hS, hN, hH, hPend⟩
    exact ⟨pref, pt, v, u, hS, hNid ▸ hN, hHist ▸ hH, hPend0 ▸ hPend⟩
  | pReadB _ =>
    simp only [hs0] at hP ⊢
    exact ⟨hP.1, hA ▸ hP.2.1, hRp ▸ hP.2.2.1, hPSt ▸ hP.2.2.2.1, hPPend ▸ hP.2.2.2.2⟩
  | pReadRq _ =>
    simp only [hs0] at hP ⊢
    exact ⟨hP.1, hA ▸ hP.2.1, hB hP.2.2.1, hRp ▸ hP.2.2.2.1,
      hPSt ▸ hP.2.2.2.2.1, hPPend ▸ hP.2.2.2.2.2⟩
  | runP _ =>
    simp only [hs0] at hP ⊢
    exact ⟨hA ▸ hP.1, hRp ▸ hP.2.1, hPSt ▸ hP.2.2⟩
  | decided _ =>
    simp only [hs0] at hP ⊢
    exact ⟨hP.1, hA ▸ hP.2.1, hRp ▸ hP.2.2.1, hPSt ▸ hP.2.2.2.1, hPPend ▸ hP.2.2.2.2⟩
  | qWriteRq _ | qWriteB _ | qReadA _ | qReadRp _ =>
    simp only [hs0] at hP

private theorem bgaSim_runP_step {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {O : PortedSpec n V} {S₀ : SeqExec n V} (hS₀ : validSeq O S₀)
    {P : TwoProcObjProto n V RegIdx RegVal} {inp : Fin 2 → V}
    {C : TwoProcObjConfig (bga94UninitProto S₀ P)} {C_P : TwoProcObjConfig P}
    (hSim : BgaSim O S₀ P inp C C_P) (pid : Fin 2) (s : P.State)
    (hs : C.procState pid = .runP s) (respOpt : Option V)
    (hen : (bga94UninitProto S₀ P).StepEnabled O [] C (pid, respOpt)) :
    P.StepEnabled O S₀ C_P (pid, respOpt) ∧
      BgaSim O S₀ P inp ((bga94UninitProto S₀ P).step C (pid, respOpt)) (P.step C_P (pid, respOpt)) := by
  rcases hSim with ⟨hReachP, hP, hQ, hNoBoth, hSync, hPreInner, hPSolo, hQSolo⟩
  have hA : C.regs .regA = .flag true := by
    by_cases hp : pid = 0
    · subst hp; simp only [bgaPPhase, hs] at hP; exact hP.1
    · have hp1 : pid = 1 := Fin.ext (by omega)
      subst hp1; simp only [bgaQPhase, hs] at hQ; exact hQ.1
  obtain ⟨hNid, hHist, hInner, hPend⟩ := hSync hA
  have hCPState : C_P.procState pid = s := by
    by_cases hp : pid = 0
    · subst hp; simp only [bgaPPhase, hs] at hP; exact hP.2.2
    · have hp1 : pid = 1 := Fin.ext (by omega)
      subst hp1; simp only [bgaQPhase, hs] at hQ; exact hQ.2.2.2
  have hPendMap : ∀ q op, C.pending q = some op →
      ∃ opP, C_P.pending q = some opP ∧ op = (S₀.length + opP.1, opP.2) := by
    intro q op hq
    rw [hPend q] at hq
    cases hqp : C_P.pending q with
    | none => simp [bgaShiftPending, hqp] at hq
    | some opP =>
      simp only [bgaShiftPending, hqp, Option.map_some, Option.some.injEq] at hq
      exact ⟨opP, rfl, hq.symm⟩
  have henP : P.StepEnabled O S₀ C_P (pid, respOpt) := by
    simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct, hs] at hen
    simp only [TwoProcObjProto.StepEnabled, hCPState]
    cases hdec : P.decided s with
    | some _ => simp only [hdec] at hen; exact hen
    | none =>
      simp only [hdec] at hen
      cases hact : P.nextAct pid s with
      | writeReg _ _ | readReg _ | decide _ | halted => simp only [hact] at hen; exact hen
      | invObj pt val =>
        simp only [hact] at hen
        rcases hen with ⟨rfl, hpnone, hfree⟩
        refine ⟨rfl, ?_, ?_⟩
        · cases hcp : C_P.pending pid with
          | none => rfl
          | some op =>
            have hp := hPend pid
            rw [hcp, hpnone] at hp; simp [bgaShiftPending] at hp
        · intro q op hq hpt
          have hp := hPend q
          rw [hq] at hp
          exact hfree q (S₀.length + op.1, op.2) hp hpt
      | waitResp =>
        simp only [hact] at hen
        rcases hen with ⟨⟨idB, ptB, vB, uB, hpB, rfl⟩, hW⟩
        obtain ⟨opP, hcpP, heqOp⟩ := hPendMap pid (idB, ptB, vB) hpB
        rcases opP with ⟨idP, ptP, vP⟩
        injection heqOp with hidEq hptv
        injection hptv with hptEq hvEq
        subst hptEq
        refine ⟨⟨idP, ptB, vP, uB, hcpP, rfl⟩, bga_lin_project hS₀ ?_⟩
        have hstepHist : ((bga94UninitProto S₀ P).step C (pid, some uB)).hist =
            seqHist 0 S₀ ++ shiftHist S₀.length (P.step C_P (pid, some uB)).hist := by
          simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct,
            hs, hdec, hact, hpB, hCPState, hcpP, hHist, shiftHist, List.map_append,
            List.map_singleton, shiftEvent, hidEq, List.append_assoc]
        rw [← hstepHist]
        exact hW
  let C' := (bga94UninitProto S₀ P).step C (pid, respOpt)
  let C_P' := P.step C_P (pid, respOpt)
  have hS_step : C'.procState pid = .runP (C_P'.procState pid) := by
    dsimp only [C', C_P']
    simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
      hs, hCPState]
    cases hdec : P.decided s with
    | some _ => rw [hs, hCPState]
    | none =>
      cases hact : P.nextAct pid s with
      | writeReg _ _ | invObj _ _ | decide _ => simp [Function.update_self]
      | readReg r => simp [hInner r, Function.update_self]
      | halted => rw [hs, hCPState]
      | waitResp =>
        rw [hPend pid]
        cases hcp : C_P.pending pid with
        | none =>
          cases respOpt <;>
            (simp only [bgaShiftPending, Option.map_none]; rw [hs, hCPState])
        | some _ =>
          cases respOpt with
          | none => simp only [bgaShiftPending, Option.map_some]; rw [hs, hCPState]
          | some _ => simp [bgaShiftPending, Function.update_self]
  have hRegKeep : ∀ (g : BgaReg RegIdx), (∀ r, g ≠ .inner r) → C'.regs g = C.regs g := by
    intro g hg
    dsimp only [C']
    simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, hs]
    cases hdec : P.decided s with
    | some _ => rfl
    | none =>
      cases P.nextAct pid s with
      | writeReg r _ => exact Function.update_of_ne (hg r) _ _
      | readReg _ | invObj _ _ | decide _ | halted => rfl
      | waitResp =>
        cases C.pending pid <;> cases respOpt <;> rfl
  have hA' : C'.regs .regA = .flag true :=
    (hRegKeep .regA (fun _ h => by cases h)).trans hA
  have hSync' : C'.nextId = S₀.length + C_P'.nextId ∧
      C'.hist = seqHist 0 S₀ ++ shiftHist S₀.length C_P'.hist ∧
      (∀ r, C'.regs (.inner r) = .inner (C_P'.regs r)) ∧
      (∀ q, C'.pending q = bgaShiftPending S₀.length (C_P'.pending q)) := by
    dsimp only [C', C_P']
    simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
      hs, hCPState]
    cases hdec : P.decided s with
    | some _ => exact ⟨hNid, hHist, hInner, hPend⟩
    | none =>
      cases hact : P.nextAct pid s with
      | writeReg r rv =>
        refine ⟨hNid, hHist, fun r' => ?_, hPend⟩
        by_cases hrr : r' = r
        · subst hrr; simp [Function.update_self]
        · simp [Function.update_of_ne (show BgaReg.inner r' ≠ .inner r by
              intro h; cases h; exact hrr rfl), Function.update_of_ne hrr, hInner r']
      | readReg _ | decide _ | halted => exact ⟨hNid, hHist, hInner, hPend⟩
      | invObj pt val =>
        simp only
        refine ⟨by omega, ?_, hInner, fun q => ?_⟩
        · simp [hHist, shiftHist, List.map_append, shiftEvent, hNid]
        · by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self, bgaShiftPending, hNid]
          · simp [Function.update_of_ne hqp, hPend q]
      | waitResp =>
        simp only [TwoProcObjProto.StepEnabled, hCPState, hdec, hact] at henP
        rcases henP with ⟨⟨idP, ptP, vP, uP, hcpP, rfl⟩, _⟩
        have hcpB := hPend pid
        rw [hcpP] at hcpB
        simp only [bgaShiftPending, Option.map_some] at hcpB
        simp only [hcpB, hcpP]
        refine ⟨hNid, ?_, hInner, fun q => ?_⟩
        · simp [hHist, shiftHist, List.map_append, shiftEvent]
        · by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self, bgaShiftPending]
          · simp [Function.update_of_ne hqp, hPend q]
  refine ⟨henP, ⟨.step (pid, respOpt) hReachP henP, ?_, ?_, ?_, fun _ => hSync', ?_, ?_, ?_⟩⟩
  · by_cases hp : pid = 0
    · subst hp
      simp only [bgaPPhase]
      rw [hS_step]
      have hRp : C.regs .rp = .optV (some (inp 0)) := by
        simp only [bgaPPhase, hs] at hP; exact hP.2.1
      exact ⟨hA', (hRegKeep .rp (fun _ h => by cases h)).trans hRp, rfl⟩
    · have hp1 : pid = 1 := Fin.ext (by omega)
      subst hp1
      refine bgaPPhase_preserve hP ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact (bga94UninitProto S₀ P).step_procState_ne C (1, respOpt) (by simp)
      · exact hRegKeep .regA (fun _ h => by cases h)
      · exact hRegKeep .rp (fun _ h => by cases h)
      · intro hB; exact (hRegKeep .regB (fun _ h => by cases h)).trans hB
      · have hP0' := hSync'.2.2.2 0
        have hP0 := hPend 0
        have hCP0 : C_P'.pending 0 = C_P.pending 0 := by
          change (P.step C_P (1, respOpt)).pending 0 = C_P.pending 0
          simp only [TwoProcObjProto.step, hCPState]
          cases hdec : P.decided s with
          | some _ => rfl
          | none =>
            cases P.nextAct 1 s with
            | writeReg _ _ | readReg _ | decide _ | halted => rfl
            | invObj _ _ => simp [Function.update_of_ne]
            | waitResp =>
              cases C_P.pending 1 <;> cases respOpt <;>
                simp [Function.update_of_ne]
        rw [hP0', hCP0, ← hP0]
      · intro hF; rw [hA] at hF; cases hF
      · exact P.step_procState_ne C_P (1, respOpt) (by simp)
      · simp only [TwoProcObjProto.step, hCPState]
        cases hdec : P.decided s with
        | some _ => rfl
        | none =>
          cases P.nextAct 1 s with
          | writeReg _ _ | readReg _ | decide _ | halted => rfl
          | invObj _ _ => simp [Function.update_of_ne]
          | waitResp =>
            cases C_P.pending 1 <;> cases respOpt <;>
              simp [Function.update_of_ne]
  · by_cases hp : pid = 0
    · subst hp
      refine bgaQPhase_preserve hQ ?_ ?_ ?_ ?_ ?_ ?_
      · exact (bga94UninitProto S₀ P).step_procState_ne C (0, respOpt) (by simp)
      · exact hRegKeep .rq (fun _ h => by cases h)
      · exact hRegKeep .regB (fun _ h => by cases h)
      · intro _; exact hA'
      · exact P.step_procState_ne C_P (0, respOpt) (by simp)
      · simp only [TwoProcObjProto.step, hCPState]
        cases hdec : P.decided s with
        | some _ => rfl
        | none =>
          cases P.nextAct 0 s with
          | writeReg _ _ | readReg _ | decide _ | halted => rfl
          | invObj _ _ => simp [Function.update_of_ne]
          | waitResp =>
            cases C_P.pending 0 <;> cases respOpt <;>
              simp [Function.update_of_ne]
    · have hp1 : pid = 1 := Fin.ext (by omega)
      subst hp1
      simp only [bgaQPhase]
      rw [hS_step]
      have hQ' : C.regs .rq = .optV (some (inp 1)) ∧ C.regs .regB = .flag true := by
        simp only [bgaQPhase, hs] at hQ; exact ⟨hQ.2.1, hQ.2.2.1⟩
      exact ⟨hA', (hRegKeep .rq (fun _ h => by cases h)).trans hQ'.1,
        (hRegKeep .regB (fun _ h => by cases h)).trans hQ'.2, rfl⟩
  · intro ⟨v₀, hv₀⟩ v₁ hv₁
    by_cases hp : pid = 0
    · subst hp
      have : C'.procState 0 = .runP (C_P'.procState 0) := hS_step
      rw [this] at hv₀; cases hv₀
    · have hp1 : pid = 1 := Fin.ext (by omega)
      subst hp1
      have : C'.procState 1 = .runP (C_P'.procState 1) := hS_step
      rw [this] at hv₁; cases hv₁
  · intro hF; rw [hA'] at hF; cases hF
  · intro hQIdle
    by_cases hp : pid = 0
    · subst hp
      refine .step respOpt (hPSolo fun t ht => ?_) henP
      rw [(bga94UninitProto S₀ P).step_procState_ne C (0, respOpt) (by simp)] at hQIdle
      exact hQIdle t ht
    · have hp1 : pid = 1 := Fin.ext (by omega)
      subst hp1
      exact False.elim (hQIdle _ hS_step)
  · intro hPIdle
    by_cases hp : pid = 0
    · subst hp
      exact False.elim (hPIdle _ hS_step)
    · have hp1 : pid = 1 := Fin.ext (by omega)
      subst hp1
      refine .step respOpt (hQSolo fun t ht => ?_) henP
      rw [(bga94UninitProto S₀ P).step_procState_ne C (1, respOpt) (by simp)] at hPIdle
      exact hPIdle t ht

private theorem bga_fin0_ne_1 : (0 : Fin 2) ≠ 1 := by decide
private theorem bga_fin1_ne_0 : (1 : Fin 2) ≠ 0 := by decide

private theorem bgaQPhase_regB_is_flag {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {S₀ : SeqExec n V} {P : TwoProcObjProto n V RegIdx RegVal} {inp : Fin 2 → V}
    {C : TwoProcObjConfig (bga94UninitProto S₀ P)} {C_P : TwoProcObjConfig P}
    (hQ : bgaQPhase S₀ P inp C C_P) : ∃ b, C.regs .regB = .flag b := by
  cases hs1 : C.procState 1 with
  | qWriteRq _ => simp only [bgaQPhase, hs1] at hQ; exact ⟨false, hQ.2.2.1⟩
  | qWriteB _ => simp only [bgaQPhase, hs1] at hQ; exact ⟨false, hQ.2.2.1⟩
  | qReadA _ => simp only [bgaQPhase, hs1] at hQ; exact ⟨true, hQ.2.2.1⟩
  | qReadRp _ => simp only [bgaQPhase, hs1] at hQ; exact ⟨true, hQ.2.2.2.1⟩
  | runP _ => simp only [bgaQPhase, hs1] at hQ; exact ⟨true, hQ.2.2.1⟩
  | decided _ => simp only [bgaQPhase, hs1] at hQ; exact ⟨true, hQ.2.2.1⟩
  | pWriteRp _ | pInitInv _ _ | pInitWait _ _ | pReadB _ | pReadRq _ =>
    simp only [bgaQPhase, hs1] at hQ

private theorem bgaPPhase_regA_is_flag {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {S₀ : SeqExec n V} {P : TwoProcObjProto n V RegIdx RegVal} {inp : Fin 2 → V}
    {C : TwoProcObjConfig (bga94UninitProto S₀ P)} {C_P : TwoProcObjConfig P}
    (hP : bgaPPhase S₀ P inp C C_P) : ∃ b, C.regs .regA = .flag b := by
  cases hs0 : C.procState 0 with
  | pWriteRp _ => simp only [bgaPPhase, hs0] at hP; exact ⟨false, hP.2.1⟩
  | pInitInv _ _ => simp only [bgaPPhase, hs0] at hP; exact ⟨false, hP.2.1⟩
  | pInitWait _ _ => simp only [bgaPPhase, hs0] at hP; exact ⟨false, hP.2.1⟩
  | pReadB _ => simp only [bgaPPhase, hs0] at hP; exact ⟨true, hP.2.1⟩
  | pReadRq _ => simp only [bgaPPhase, hs0] at hP; exact ⟨true, hP.2.1⟩
  | decided _ => simp only [bgaPPhase, hs0] at hP; exact ⟨true, hP.2.1⟩
  | runP _ => simp only [bgaPPhase, hs0] at hP; exact ⟨true, hP.1⟩
  | qWriteRq _ | qWriteB _ | qReadA _ | qReadRp _ =>
    simp only [bgaPPhase, hs0] at hP

private theorem bgaQPhase_rq_of_regB {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {S₀ : SeqExec n V} {P : TwoProcObjProto n V RegIdx RegVal} {inp : Fin 2 → V}
    {C : TwoProcObjConfig (bga94UninitProto S₀ P)} {C_P : TwoProcObjConfig P}
    (hQ : bgaQPhase S₀ P inp C C_P) (hB : C.regs .regB = .flag true) :
    C.regs .rq = .optV (some (inp 1)) := by
  cases hs1 : C.procState 1 with
  | qWriteRq _ | qWriteB _ =>
    simp only [bgaQPhase, hs1] at hQ
    exact absurd (hB.symm.trans hQ.2.2.1) (by rintro h; exact Bool.noConfusion (BgaVal.flag.inj h))
  | qReadA _ | decided _ => simp only [bgaQPhase, hs1] at hQ; exact hQ.2.1
  | qReadRp _ => simp only [bgaQPhase, hs1] at hQ; exact hQ.2.2.1
  | runP _ => simp only [bgaQPhase, hs1] at hQ; exact hQ.2.1
  | pWriteRp _ | pInitInv _ _ | pInitWait _ _ | pReadB _ | pReadRq _ =>
    simp only [bgaQPhase, hs1] at hQ

private theorem bgaPPhase_rp_of_regA {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {S₀ : SeqExec n V} {P : TwoProcObjProto n V RegIdx RegVal} {inp : Fin 2 → V}
    {C : TwoProcObjConfig (bga94UninitProto S₀ P)} {C_P : TwoProcObjConfig P}
    (hP : bgaPPhase S₀ P inp C C_P) (hA : C.regs .regA = .flag true) :
    C.regs .rp = .optV (some (inp 0)) := by
  cases hs0 : C.procState 0 with
  | pWriteRp _ | pInitInv _ _ | pInitWait _ _ =>
    simp only [bgaPPhase, hs0] at hP
    exact absurd (hA.symm.trans hP.2.1) (by rintro h; exact Bool.noConfusion (BgaVal.flag.inj h))
  | pReadB _ | decided _ => simp only [bgaPPhase, hs0] at hP; exact hP.2.2.1
  | pReadRq _ => simp only [bgaPPhase, hs0] at hP; exact hP.2.2.2.1
  | runP _ => simp only [bgaPPhase, hs0] at hP; exact hP.2.1
  | qWriteRq _ | qWriteB _ | qReadA _ | qReadRp _ =>
    simp only [bgaPPhase, hs0] at hP

private theorem bgaSim_nonRunP_step {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {O : PortedSpec n V} {S₀ : SeqExec n V} (hS₀ : validSeq O S₀)
    {P : TwoProcObjProto n V RegIdx RegVal} {inp : Fin 2 → V}
    {C : TwoProcObjConfig (bga94UninitProto S₀ P)} {C_P : TwoProcObjConfig P}
    (hSim : BgaSim O S₀ P inp C C_P)
    (pid : Fin 2) (hNotRun : ∀ s, C.procState pid ≠ .runP s) (respOpt : Option V)
    (hen : (bga94UninitProto S₀ P).StepEnabled O [] C (pid, respOpt)) :
    BgaSim O S₀ P inp ((bga94UninitProto S₀ P).step C (pid, respOpt)) C_P := by
  obtain ⟨hReachP, hP, hQ, hNoBoth, hSync, hPreInner, hPSolo, hQSolo⟩ := hSim
  by_cases hpid : pid = 0
  · subst hpid
    cases hs0 : C.procState 0 with
    | runP s => exact False.elim (hNotRun s hs0)
    | pWriteRp vp =>
      simp only [bgaPPhase, hs0] at hP
      rcases hP with ⟨rfl, hA, hRp, hP0, hP1, hNidC, hHistC, hCP⟩
      simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
        hs0] at hen
      subst hen
      let C' := (bga94UninitProto S₀ P).step C (0, none)
      have hFields : C'.procState 0 = .pInitInv (inp 0) S₀ ∧ C'.procState 1 = C.procState 1 ∧
          C'.regs .rp = .optV (some (inp 0)) ∧ (∀ g, g ≠ .rp → C'.regs g = C.regs g) ∧
          C'.pending = C.pending ∧ C'.nextId = C.nextId ∧ C'.hist = C.hist := by
        simp only [C', TwoProcObjProto.step, bga94UninitProto, hs0, bgaDecided, bgaNextAct,
          bgaStepFn]
        exact ⟨Function.update_self _ _ _, Function.update_of_ne bga_fin1_ne_0 _ _,
          Function.update_self _ _ _, fun g hg => Function.update_of_ne hg _ _,
          trivial, trivial, trivial⟩
      rcases hFields with ⟨hSt0, hSt1, hRegRp, hRegKeep, hPend, hNid', hHist'⟩
      change BgaSim O S₀ P inp C' C_P
      refine ⟨hReachP, ?_, ?_, ?_, ?_, ?_, fun h => hPSolo (hSt1 ▸ h),
        fun _ => hQSolo (fun s ht => by rw [hs0] at ht; cases ht)⟩
      · simp only [bgaPPhase, hSt0]
        rw [hPend, hNid', hHist']
        exact ⟨trivial, (hRegKeep .regA (by rintro ⟨⟩)).trans hA, hRegRp, hP0, hP1,
          ⟨[], rfl, hNidC, hHistC⟩, hCP⟩
      · exact bgaQPhase_preserve hQ hSt1 (hRegKeep .rq (by rintro ⟨⟩))
          (hRegKeep .regB (by rintro ⟨⟩))
          (fun h => (hRegKeep .regA (by rintro ⟨⟩)).trans h) rfl rfl
      · simp only [bgaNotDecidedPair, hSt0]; rintro ⟨_, h⟩; cases h
      · intro hF; rw [hRegKeep .regA (by rintro ⟨⟩), hA] at hF; cases hF
      · intro _ r; rw [hRegKeep (.inner r) (by rintro ⟨⟩)]; exact hPreInner hA r
    | pInitInv vp rem =>
      simp only [bgaPPhase, hs0] at hP
      rcases hP with ⟨rfl, hA, hRp, hP0, hP1, ⟨pref, hPrefEq, hNidC, hHistC⟩, hCP⟩
      cases rem with
      | nil =>
        simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
          hs0] at hen
        subst hen
        have hPrefS0 : pref = S₀ := by simpa using hPrefEq
        rw [hPrefS0] at hNidC hHistC
        let C' := (bga94UninitProto S₀ P).step C (0, none)
        have hFields : C'.procState 0 = .pReadB (inp 0) ∧ C'.procState 1 = C.procState 1 ∧
            C'.regs .regA = .flag true ∧ (∀ g, g ≠ .regA → C'.regs g = C.regs g) ∧
            C'.pending = C.pending ∧ C'.nextId = C.nextId ∧ C'.hist = C.hist := by
          simp only [C', TwoProcObjProto.step, bga94UninitProto, hs0, bgaDecided, bgaNextAct,
            bgaStepFn]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne bga_fin1_ne_0 _ _,
            Function.update_self _ _ _, fun g hg => Function.update_of_ne hg _ _,
            trivial, trivial, trivial⟩
        rcases hFields with ⟨hSt0, hSt1, hRegA, hRegKeep, hPend, hNid', hHist'⟩
        change BgaSim O S₀ P inp C' C_P
        refine ⟨hReachP, ?_, ?_, ?_, ?_, ?_, fun h => hPSolo (hSt1 ▸ h),
          fun _ => hQSolo (fun s ht => by rw [hs0] at ht; cases ht)⟩
        · simp only [bgaPPhase, hSt0]; rw [hCP]
          exact ⟨trivial, hRegA, (hRegKeep .rp (by rintro ⟨⟩)).trans hRp,
            by simp [TwoProcObjProto.initConfig, bgaSwappedInp], rfl⟩
        · exact bgaQPhase_preserve hQ hSt1 (hRegKeep .rq (by rintro ⟨⟩))
            (hRegKeep .regB (by rintro ⟨⟩)) (fun _ => hRegA) rfl rfl
        · simp only [bgaNotDecidedPair, hSt0]; rintro ⟨_, h⟩; cases h
        · intro _
          rw [hCP, hNid', hHist', hNidC, hHistC]
          simp only [TwoProcObjProto.initConfig, shiftHist, List.map_nil, List.append_nil]
          refine ⟨rfl, trivial, fun r => ?_, fun q => ?_⟩
          · rw [hRegKeep (.inner r) (by rintro ⟨⟩)]; exact hPreInner hA r
          · rw [hPend]
            cases q using Fin.cases with
            | zero => simp [hP0, bgaShiftPending]
            | succ j =>
              cases j using Fin.cases with
              | zero => simp [hP1, bgaShiftPending]
              | succ k => exact Fin.elim0 k
        · intro hF; rw [hRegA] at hF; cases hF
      | cons t rest =>
        rcases t with ⟨pt, v, u⟩
        simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
          hs0] at hen
        rcases hen with ⟨rfl, _, _⟩
        let C' := (bga94UninitProto S₀ P).step C (0, none)
        have hFields : C'.procState 0 = .pInitWait (inp 0) rest ∧ C'.procState 1 = C.procState 1 ∧
            C'.regs = C.regs ∧ C'.pending 0 = some (C.nextId, pt, v) ∧
            C'.pending 1 = C.pending 1 ∧ C'.nextId = C.nextId + 1 ∧
            C'.hist = C.hist ++ [.inv C.nextId pt v] := by
          simp only [C', TwoProcObjProto.step, bga94UninitProto, hs0, bgaDecided, bgaNextAct,
            bgaStepFn]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne bga_fin1_ne_0 _ _, trivial,
            Function.update_self _ _ _, Function.update_of_ne bga_fin1_ne_0 _ _, trivial, trivial⟩
        rcases hFields with ⟨hSt0, hSt1, hRegs, hPend0, hPend1, hNid', hHist'⟩
        change BgaSim O S₀ P inp C' C_P
        refine ⟨hReachP, ?_, ?_, ?_, ?_, ?_, fun h => hPSolo (hSt1 ▸ h),
          fun _ => hQSolo (fun s ht => by rw [hs0] at ht; cases ht)⟩
        · simp only [bgaPPhase, hSt0]; rw [hRegs, hPend1]
          exact ⟨trivial, hA, hRp, hP1, ⟨pref, pt, v, u, hPrefEq, by rw [hNid', hNidC],
            by rw [hHist', hHistC, hNidC], by rw [hPend0, hNidC]⟩, hCP⟩
        · exact bgaQPhase_preserve hQ hSt1 (by rw [hRegs]) (by rw [hRegs])
            (fun h => by rw [hRegs]; exact h) rfl rfl
        · simp only [bgaNotDecidedPair, hSt0]; rintro ⟨_, h⟩; cases h
        · intro hF; rw [hRegs, hA] at hF; cases hF
        · intro _ r; rw [hRegs]; exact hPreInner hA r
    | pInitWait vp rem =>
      simp only [bgaPPhase, hs0] at hP
      rcases hP with ⟨rfl, hA, hRp, hP1, ⟨pref, pt, v, u, hPrefEq, hNidC, hHistC, hPend0C⟩, hCP⟩
      simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
        hs0] at hen
      rcases hen with ⟨⟨id0, pt0, v0, u', hPendEq, rfl⟩, hW⟩
      rw [hPend0C] at hPendEq
      injection hPendEq with hEq
      have hid0 : id0 = pref.length := (congrArg Prod.fst hEq).symm
      have hpt0 : pt0 = pt := (congrArg (fun x => x.2.1) hEq).symm
      have hv0 : v0 = v := (congrArg (fun x => x.2.2) hEq).symm
      rw [hid0, hpt0, hv0] at *
      have hvalPref : validSeq O (pref ++ [(pt, v, u)]) :=
        validSeq_prefix O (by rw [← hPrefEq] at hS₀; simpa [List.append_assoc] using hS₀)
      have hW' : Nonempty (Footnote2LinWitness O []
          (seqHist 0 pref ++ [.inv pref.length pt v, .resp pref.length pt u'])) := by
        simpa [TwoProcObjProto.step, bga94UninitProto, hs0, bgaDecided, bgaNextAct, hPend0C,
          hHistC, List.append_assoc] using hW
      have hu' : u' = u := bga_init_wait_resp_eq hvalPref hW'
      rw [hu'] at *
      let C' := (bga94UninitProto S₀ P).step C (0, some u)
      have hFields : C'.procState 0 = .pInitInv (inp 0) rem ∧ C'.procState 1 = C.procState 1 ∧
          C'.regs = C.regs ∧ C'.pending 0 = none ∧ C'.pending 1 = C.pending 1 ∧
          C'.nextId = C.nextId ∧ C'.hist = C.hist ++ [.resp pref.length pt u] := by
        simp only [C', TwoProcObjProto.step, bga94UninitProto, hs0, bgaDecided, bgaNextAct,
          bgaStepFn, hPend0C]
        exact ⟨Function.update_self _ _ _, Function.update_of_ne bga_fin1_ne_0 _ _, trivial,
          Function.update_self _ _ _, Function.update_of_ne bga_fin1_ne_0 _ _, trivial, trivial⟩
      rcases hFields with ⟨hSt0, hSt1, hRegs, hPend0, hPend1, hNid', hHist'⟩
      change BgaSim O S₀ P inp C' C_P
      refine ⟨hReachP, ?_, ?_, ?_, ?_, ?_, fun h => hPSolo (hSt1 ▸ h),
        fun _ => hQSolo (fun s ht => by rw [hs0] at ht; cases ht)⟩
      · simp only [bgaPPhase, hSt0]; rw [hRegs, hPend0, hPend1]
        refine ⟨trivial, hA, hRp, rfl, hP1, ⟨pref ++ [(pt, v, u)], ?_, by simp [hNid', hNidC], ?_⟩,
          hCP⟩
        · simpa [List.append_assoc] using hPrefEq
        · clear hW hW'
          have hseq : ∀ b (s : SeqExec n V),
              seqHist b s ++ [.inv (b + s.length) pt v, .resp (b + s.length) pt u] =
              seqHist b (s ++ [(pt, v, u)]) := by
            intro b s; induction s generalizing b with
            | nil => simp [seqHist]
            | cons y ys ihy =>
              rcases y with ⟨py, vy, uy⟩
              simp only [seqHist, List.cons_append, List.length_cons]
              simpa [Nat.add_assoc, Nat.add_comm 1 ys.length] using ihy (b + 1)
          rw [hHist', hHistC, List.append_assoc]
          simpa using hseq 0 pref
      · exact bgaQPhase_preserve hQ hSt1 (by rw [hRegs]) (by rw [hRegs])
          (fun h => by rw [hRegs]; exact h) rfl rfl
      · simp only [bgaNotDecidedPair, hSt0]; rintro ⟨_, h⟩; cases h
      · intro hF; rw [hRegs, hA] at hF; cases hF
      · intro _ r; rw [hRegs]; exact hPreInner hA r
    | pReadB vp =>
      simp only [bgaPPhase, hs0] at hP
      rcases hP with ⟨rfl, hA, hRp, hCP0, hCPP0⟩
      simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
        hs0] at hen
      subst hen
      let C' := (bga94UninitProto S₀ P).step C (0, none)
      change BgaSim O S₀ P inp C' C_P
      cases hB : C.regs .regB with
      | optV _ | inner _ =>
        obtain ⟨b, hb⟩ := bgaQPhase_regB_is_flag hQ; rw [hb] at hB; cases hB
      | flag b =>
        cases b
        · have hFields : C'.procState 0 = .decided (inp 0) ∧ C'.procState 1 = C.procState 1 ∧
              C'.regs = C.regs ∧ C'.pending = C.pending ∧
              C'.nextId = C.nextId ∧ C'.hist = C.hist := by
            simp only [C', TwoProcObjProto.step, bga94UninitProto, hs0, bgaDecided, bgaNextAct,
              bgaStepFn, hB]
            exact ⟨Function.update_self _ _ _, Function.update_of_ne bga_fin1_ne_0 _ _,
              trivial, trivial, trivial, trivial⟩
          rcases hFields with ⟨hSt0, hSt1, hRegs, hPend, hNid', hHist'⟩
          refine ⟨hReachP, ?_, ?_, ?_, ?_, ?_, fun h => hPSolo (hSt1 ▸ h),
            fun _ => hQSolo (fun s ht => by rw [hs0] at ht; cases ht)⟩
          · simp only [bgaPPhase, hSt0, hRegs]; exact ⟨trivial, hA, hRp, hCP0, hCPP0⟩
          · exact bgaQPhase_preserve hQ hSt1 (by rw [hRegs]) (by rw [hRegs])
              (fun h => by rw [hRegs]; exact h) rfl rfl
          · simp only [bgaNotDecidedPair, hSt0, hSt1]
            intro _ v₁ hv₁
            simp only [bgaQPhase, hv₁] at hQ
            exact Bool.noConfusion (BgaVal.flag.inj (hB.symm.trans hQ.2.2.1))
          · rw [hRegs, hPend, hNid', hHist']; exact hSync
          · rw [hRegs]; exact hPreInner
        · have hFields : C'.procState 0 = .pReadRq (inp 0) ∧ C'.procState 1 = C.procState 1 ∧
              C'.regs = C.regs ∧ C'.pending = C.pending ∧
              C'.nextId = C.nextId ∧ C'.hist = C.hist := by
            simp only [C', TwoProcObjProto.step, bga94UninitProto, hs0, bgaDecided, bgaNextAct,
              bgaStepFn, hB]
            exact ⟨Function.update_self _ _ _, Function.update_of_ne bga_fin1_ne_0 _ _,
              trivial, trivial, trivial, trivial⟩
          rcases hFields with ⟨hSt0, hSt1, hRegs, hPend, hNid', hHist'⟩
          refine ⟨hReachP, ?_, ?_, ?_, ?_, ?_, fun h => hPSolo (hSt1 ▸ h),
            fun _ => hQSolo (fun s ht => by rw [hs0] at ht; cases ht)⟩
          · simp only [bgaPPhase, hSt0, hRegs]; exact ⟨trivial, hA, hB, hRp, hCP0, hCPP0⟩
          · exact bgaQPhase_preserve hQ hSt1 (by rw [hRegs]) (by rw [hRegs])
              (fun h => by rw [hRegs]; exact h) rfl rfl
          · simp only [bgaNotDecidedPair, hSt0]; rintro ⟨_, h⟩; cases h
          · rw [hRegs, hPend, hNid', hHist']; exact hSync
          · rw [hRegs]; exact hPreInner
    | pReadRq vp =>
      simp only [bgaPPhase, hs0] at hP
      rcases hP with ⟨rfl, hA, hB, hRp, hCP0, hCPP0⟩
      simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
        hs0] at hen
      subst hen
      have hRq := bgaQPhase_rq_of_regB hQ hB
      let C' := (bga94UninitProto S₀ P).step C (0, none)
      have hFields : C'.procState 0 = .runP (P.initState 0 (inp 1)) ∧
          C'.procState 1 = C.procState 1 ∧ C'.regs = C.regs ∧ C'.pending = C.pending ∧
          C'.nextId = C.nextId ∧ C'.hist = C.hist := by
        simp only [C', TwoProcObjProto.step, bga94UninitProto, hs0, bgaDecided, bgaNextAct,
          bgaStepFn, hRq]
        exact ⟨Function.update_self _ _ _, Function.update_of_ne bga_fin1_ne_0 _ _,
          trivial, trivial, trivial, trivial⟩
      rcases hFields with ⟨hSt0, hSt1, hRegs, hPend, hNid', hHist'⟩
      change BgaSim O S₀ P inp C' C_P
      refine ⟨hReachP, ?_, ?_, ?_, ?_, ?_, ?_, fun hPIdle => ?_⟩
      · simp only [bgaPPhase, hSt0, hRegs]; exact ⟨hA, hRp, hCP0⟩
      · exact bgaQPhase_preserve hQ hSt1 (by rw [hRegs]) (by rw [hRegs])
          (fun h => by rw [hRegs]; exact h) rfl rfl
      · simp only [bgaNotDecidedPair, hSt0]; rintro ⟨_, h⟩; cases h
      · rw [hRegs, hPend, hNid', hHist']; exact hSync
      · rw [hRegs]; exact hPreInner
      · intro hQIdle; rw [hSt1] at hQIdle; exact hPSolo hQIdle
      · exact False.elim (hPIdle (P.initState 0 (inp 1)) hSt0)
    | decided vp =>
      simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, hs0] at hen
      subst hen
      have hStepEq : (bga94UninitProto S₀ P).step C (0, none) = C := by
        simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, hs0]; first | done | exact rfl
      rw [hStepEq]
      exact ⟨hReachP, hP, hQ, hNoBoth, hSync, hPreInner, hPSolo, hQSolo⟩
    | qWriteRq _ | qWriteB _ | qReadA _ | qReadRp _ =>
      simp [bgaPPhase, hs0] at hP
  · have hpid1 : pid = 1 := Fin.ext (by omega)
    subst hpid1
    cases hs1 : C.procState 1 with
    | runP s => exact False.elim (hNotRun s hs1)
    | qWriteRq vq =>
      simp only [bgaQPhase, hs1] at hQ
      rcases hQ with ⟨rfl, hRq, hB, hCP1, hCPP1⟩
      simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
        hs1] at hen
      subst hen
      let C' := (bga94UninitProto S₀ P).step C (1, none)
      have hFields : C'.procState 1 = .qWriteB (inp 1) ∧ C'.procState 0 = C.procState 0 ∧
          C'.regs .rq = .optV (some (inp 1)) ∧ (∀ g, g ≠ .rq → C'.regs g = C.regs g) ∧
          C'.pending = C.pending ∧ C'.nextId = C.nextId ∧ C'.hist = C.hist := by
        simp only [C', TwoProcObjProto.step, bga94UninitProto, hs1, bgaDecided, bgaNextAct,
          bgaStepFn]
        exact ⟨Function.update_self _ _ _, Function.update_of_ne bga_fin0_ne_1 _ _,
          Function.update_self _ _ _, fun g hg => Function.update_of_ne hg _ _,
          trivial, trivial, trivial⟩
      rcases hFields with ⟨hSt1, hSt0, hRegRq, hRegKeep, hPend, hNid', hHist'⟩
      change BgaSim O S₀ P inp C' C_P
      refine ⟨hReachP, ?_, ?_, ?_, ?_, ?_,
        fun _ => hPSolo (fun s ht => by rw [hs1] at ht; cases ht), ?_⟩
      · exact bgaPPhase_preserve hP hSt0 (hRegKeep .regA (by rintro ⟨⟩))
          (hRegKeep .rp (by rintro ⟨⟩)) (fun h => (hRegKeep .regB (by rintro ⟨⟩)).trans h)
          (by rw [hPend]) (fun _ => ⟨by rw [hPend], hNid', hHist', rfl⟩) rfl rfl
      · simp only [bgaQPhase, hSt1]
        exact ⟨trivial, hRegRq, (hRegKeep .regB (by rintro ⟨⟩)).trans hB, hCP1, hCPP1⟩
      · simp only [bgaNotDecidedPair, hSt1]; intro _ v₁ hv₁; cases hv₁
      · intro hA'
        rw [hRegKeep .regA (by rintro ⟨⟩)] at hA'
        obtain ⟨hN, hH, hIn, hPe⟩ := hSync hA'
        rw [hPend, hNid', hHist']
        exact ⟨hN, hH, fun r => by rw [hRegKeep (.inner r) (by rintro ⟨⟩)]; exact hIn r, hPe⟩
      · intro hF r
        rw [hRegKeep .regA (by rintro ⟨⟩)] at hF
        rw [hRegKeep (.inner r) (by rintro ⟨⟩)]
        exact hPreInner hF r
      · intro hPIdle; rw [hSt0] at hPIdle; exact hQSolo hPIdle
    | qWriteB vq =>
      simp only [bgaQPhase, hs1] at hQ
      rcases hQ with ⟨rfl, hRq, hB, hCP1, hCPP1⟩
      simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
        hs1] at hen
      subst hen
      let C' := (bga94UninitProto S₀ P).step C (1, none)
      have hFields : C'.procState 1 = .qReadA (inp 1) ∧ C'.procState 0 = C.procState 0 ∧
          C'.regs .regB = .flag true ∧ (∀ g, g ≠ .regB → C'.regs g = C.regs g) ∧
          C'.pending = C.pending ∧ C'.nextId = C.nextId ∧ C'.hist = C.hist := by
        simp only [C', TwoProcObjProto.step, bga94UninitProto, hs1, bgaDecided, bgaNextAct,
          bgaStepFn]
        exact ⟨Function.update_self _ _ _, Function.update_of_ne bga_fin0_ne_1 _ _,
          Function.update_self _ _ _, fun g hg => Function.update_of_ne hg _ _,
          trivial, trivial, trivial⟩
      rcases hFields with ⟨hSt1, hSt0, hRegB, hRegKeep, hPend, hNid', hHist'⟩
      change BgaSim O S₀ P inp C' C_P
      refine ⟨hReachP, ?_, ?_, ?_, ?_, ?_,
        fun _ => hPSolo (fun s ht => by rw [hs1] at ht; cases ht), ?_⟩
      · exact bgaPPhase_preserve hP hSt0 (hRegKeep .regA (by rintro ⟨⟩))
          (hRegKeep .rp (by rintro ⟨⟩)) (fun _ => hRegB)
          (by rw [hPend]) (fun _ => ⟨by rw [hPend], hNid', hHist', rfl⟩) rfl rfl
      · simp only [bgaQPhase, hSt1]
        exact ⟨trivial, (hRegKeep .rq (by rintro ⟨⟩)).trans hRq, hRegB, hCP1, hCPP1⟩
      · simp only [bgaNotDecidedPair, hSt1]; intro _ v₁ hv₁; cases hv₁
      · intro hA'
        rw [hRegKeep .regA (by rintro ⟨⟩)] at hA'
        obtain ⟨hN, hH, hIn, hPe⟩ := hSync hA'
        rw [hPend, hNid', hHist']
        exact ⟨hN, hH, fun r => by rw [hRegKeep (.inner r) (by rintro ⟨⟩)]; exact hIn r, hPe⟩
      · intro hF r
        rw [hRegKeep .regA (by rintro ⟨⟩)] at hF
        rw [hRegKeep (.inner r) (by rintro ⟨⟩)]
        exact hPreInner hF r
      · intro hPIdle; rw [hSt0] at hPIdle; exact hQSolo hPIdle
    | qReadA vq =>
      simp only [bgaQPhase, hs1] at hQ
      rcases hQ with ⟨rfl, hRq, hB, hCP1, hCPP1⟩
      simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
        hs1] at hen
      subst hen
      let C' := (bga94UninitProto S₀ P).step C (1, none)
      change BgaSim O S₀ P inp C' C_P
      cases hA : C.regs .regA with
      | optV _ | inner _ =>
        obtain ⟨b, hb⟩ := bgaPPhase_regA_is_flag hP; rw [hb] at hA; cases hA
      | flag b =>
        cases b
        · have hFields : C'.procState 1 = .decided (inp 1) ∧ C'.procState 0 = C.procState 0 ∧
              C'.regs = C.regs ∧ C'.pending = C.pending ∧
              C'.nextId = C.nextId ∧ C'.hist = C.hist := by
            simp only [C', TwoProcObjProto.step, bga94UninitProto, hs1, bgaDecided, bgaNextAct,
              bgaStepFn, hA]
            exact ⟨Function.update_self _ _ _, Function.update_of_ne bga_fin0_ne_1 _ _,
              trivial, trivial, trivial, trivial⟩
          rcases hFields with ⟨hSt1, hSt0, hRegs, hPend, hNid', hHist'⟩
          refine ⟨hReachP, ?_, ?_, ?_, ?_, ?_,
            fun _ => hPSolo (fun s ht => by rw [hs1] at ht; cases ht), ?_⟩
          · exact bgaPPhase_preserve hP hSt0 (by rw [hRegs]) (by rw [hRegs])
              (fun h => by rw [hRegs]; exact h) (by rw [hPend])
              (fun _ => ⟨by rw [hPend], hNid', hHist', rfl⟩) rfl rfl
          · simp only [bgaQPhase, hSt1, hRegs]; exact ⟨trivial, hRq, hB, hCP1, hCPP1⟩
          · simp only [bgaNotDecidedPair, hSt0, hSt1]
            intro ⟨v₀, hv₀⟩ _ _
            simp only [bgaPPhase, hv₀] at hP
            exact Bool.noConfusion (BgaVal.flag.inj (hA.symm.trans hP.2.1))
          · rw [hRegs, hPend, hNid', hHist']; exact hSync
          · rw [hRegs]; exact hPreInner
          · intro hPIdle; rw [hSt0] at hPIdle; exact hQSolo hPIdle
        · have hFields : C'.procState 1 = .qReadRp (inp 1) ∧ C'.procState 0 = C.procState 0 ∧
              C'.regs = C.regs ∧ C'.pending = C.pending ∧
              C'.nextId = C.nextId ∧ C'.hist = C.hist := by
            simp only [C', TwoProcObjProto.step, bga94UninitProto, hs1, bgaDecided, bgaNextAct,
              bgaStepFn, hA]
            exact ⟨Function.update_self _ _ _, Function.update_of_ne bga_fin0_ne_1 _ _,
              trivial, trivial, trivial, trivial⟩
          rcases hFields with ⟨hSt1, hSt0, hRegs, hPend, hNid', hHist'⟩
          refine ⟨hReachP, ?_, ?_, ?_, ?_, ?_,
            fun _ => hPSolo (fun s ht => by rw [hs1] at ht; cases ht), ?_⟩
          · exact bgaPPhase_preserve hP hSt0 (by rw [hRegs]) (by rw [hRegs])
              (fun h => by rw [hRegs]; exact h) (by rw [hPend])
              (fun _ => ⟨by rw [hPend], hNid', hHist', rfl⟩) rfl rfl
          · simp only [bgaQPhase, hSt1, hRegs]; exact ⟨trivial, hA, hRq, hB, hCP1, hCPP1⟩
          · simp only [bgaNotDecidedPair, hSt1]; intro _ v₁ hv₁; cases hv₁
          · rw [hRegs, hPend, hNid', hHist']; exact hSync
          · rw [hRegs]; exact hPreInner
          · intro hPIdle; rw [hSt0] at hPIdle; exact hQSolo hPIdle
    | qReadRp vq =>
      simp only [bgaQPhase, hs1] at hQ
      rcases hQ with ⟨rfl, hA, hRq, hB, hCP1, hCPP1⟩
      simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
        hs1] at hen
      subst hen
      have hRp := bgaPPhase_rp_of_regA hP hA
      let C' := (bga94UninitProto S₀ P).step C (1, none)
      have hFields : C'.procState 1 = .runP (P.initState 1 (inp 0)) ∧
          C'.procState 0 = C.procState 0 ∧ C'.regs = C.regs ∧ C'.pending = C.pending ∧
          C'.nextId = C.nextId ∧ C'.hist = C.hist := by
        simp only [C', TwoProcObjProto.step, bga94UninitProto, hs1, bgaDecided, bgaNextAct,
          bgaStepFn, hRp]
        exact ⟨Function.update_self _ _ _, Function.update_of_ne bga_fin0_ne_1 _ _,
          trivial, trivial, trivial, trivial⟩
      rcases hFields with ⟨hSt1, hSt0, hRegs, hPend, hNid', hHist'⟩
      change BgaSim O S₀ P inp C' C_P
      refine ⟨hReachP, ?_, ?_, ?_, ?_, ?_, fun hQIdle => ?_, ?_⟩
      · exact bgaPPhase_preserve hP hSt0 (by rw [hRegs]) (by rw [hRegs])
          (fun h => by rw [hRegs]; exact h) (by rw [hPend])
          (fun hF => by rw [hA] at hF; cases hF) rfl rfl
      · simp only [bgaQPhase, hSt1, hRegs]; exact ⟨hA, hRq, hB, hCP1⟩
      · simp only [bgaNotDecidedPair, hSt1]; intro _ v₁ hv₁; cases hv₁
      · rw [hRegs, hPend, hNid', hHist']; exact hSync
      · rw [hRegs]; exact hPreInner
      · exact False.elim (hQIdle (P.initState 1 (inp 0)) hSt1)
      · intro hPIdle; rw [hSt0] at hPIdle; exact hQSolo hPIdle
    | decided vq =>
      simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, hs1] at hen
      subst hen
      have hStepEq : (bga94UninitProto S₀ P).step C (1, none) = C := by
        simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, hs1]; first | done | exact rfl
      rw [hStepEq]
      exact ⟨hReachP, hP, hQ, hNoBoth, hSync, hPreInner, hPSolo, hQSolo⟩
    | pWriteRp _ | pInitInv _ _ | pInitWait _ _ | pReadB _ | pReadRq _ =>
      simp [bgaQPhase, hs1] at hQ

private theorem bgaSim_of_reachable {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {O : PortedSpec n V} {S₀ : SeqExec n V} (hS₀ : validSeq O S₀)
    {P : TwoProcObjProto n V RegIdx RegVal} {inp : Fin 2 → V}
    {C : TwoProcObjConfig (bga94UninitProto S₀ P)}
    (hC : (bga94UninitProto S₀ P).ReachableAdm O [] inp C) :
    ∃ C_P : TwoProcObjConfig P, BgaSim O S₀ P inp C C_P := by
  induction hC with
  | init =>
    refine ⟨P.initConfig (bgaSwappedInp inp), ⟨.init, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨_, h⟩; cases h
    · intro h; cases h
    · intro _ r; rfl
    · intro _; exact .init
    · intro _; exact .init
  | @step C e _ hen ih =>
    rcases ih with ⟨C_P, hSim⟩
    rcases e with ⟨pid, respOpt⟩
    cases hs : C.procState pid with
    | runP s =>
      exact ⟨P.step C_P (pid, respOpt), (bgaSim_runP_step hS₀ hSim pid s hs respOpt hen).2⟩
    | pWriteRp _ | pInitInv _ _ | pInitWait _ _ | pReadB _ | pReadRq _
    | qWriteRq _ | qWriteB _ | qReadA _ | qReadRp _ | decided _ =>
      exact ⟨C_P, bgaSim_nonRunP_step hS₀ hSim pid
        (fun s hst => by rw [hs] at hst; cases hst) respOpt hen⟩

private def bgaPreambleRank {State : Type} {n : ℕ} {V : Type} (S₀ : SeqExec n V) :
    Fin 2 → BgaState State n V → ℕ
  | 0, .pWriteRp _ => 2 * S₀.length + 6
  | 0, .pInitInv _ rem => 2 * rem.length + 3
  | 0, .pInitWait _ rem => 2 * rem.length + 4
  | 0, .pReadB _ => 2
  | 0, .pReadRq _ => 1
  | 1, .qWriteRq _ => 4
  | 1, .qWriteB _ => 3
  | 1, .qReadA _ => 2
  | 1, .qReadRp _ => 1
  | _, _ => 0

private theorem bga_seq_runP_sim {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {O : PortedSpec n V} {S₀ : SeqExec n V} (hS₀ : validSeq O S₀)
    {P : TwoProcObjProto n V RegIdx RegVal} {inp : Fin 2 → V}
    {run : ℕ → Fin 2 × Option V} {Cseq : ℕ → TwoProcObjConfig (bga94UninitProto S₀ P)}
    (h0 : Cseq 0 = (bga94UninitProto S₀ P).initConfig inp)
    (hstep : ∀ t, (bga94UninitProto S₀ P).StepEnabled O [] (Cseq t) (run t) ∧
      Cseq (t + 1) = (bga94UninitProto S₀ P).step (Cseq t) (run t))
    (t : ℕ) :
    BgaSim O S₀ P inp (Cseq t)
      (Nat.rec (P.initConfig (bgaSwappedInp inp))
        (fun k acc =>
          match (Cseq k).procState (run k).1 with
          | .runP _ => P.step acc (run k)
          | _ => acc)
        t) := by
  let C_P_seq : ℕ → TwoProcObjConfig P := Nat.rec (P.initConfig (bgaSwappedInp inp))
    (fun k acc =>
      match (Cseq k).procState (run k).1 with
      | .runP _ => P.step acc (run k)
      | _ => acc)
  change BgaSim O S₀ P inp (Cseq t) (C_P_seq t)
  induction t with
  | zero =>
    rw [h0]
    refine ⟨.init, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨_, h⟩; cases h
    · intro h; cases h
    · intro _ r; rfl
    · intro _; exact .init
    · intro _; exact .init
  | succ t ih =>
    have hstepT := hstep t
    rw [hstepT.2]
    cases hs : (Cseq t).procState (run t).1 with
    | runP s =>
      have hC_P_next : C_P_seq (t + 1) = P.step (C_P_seq t) (run t) := by
        change (match (Cseq t).procState (run t).1 with
          | .runP _ => P.step (C_P_seq t) (run t) | _ => C_P_seq t) = P.step (C_P_seq t) (run t)
        rw [hs]
      rw [hC_P_next]
      exact (bgaSim_runP_step hS₀ ih (run t).1 s hs (run t).2 hstepT.1).2
    | pWriteRp _ | pInitInv _ _ | pInitWait _ _ | pReadB _ | pReadRq _
    | qWriteRq _ | qWriteB _ | qReadA _ | qReadRp _ | decided _ =>
      have hC_P_next : C_P_seq (t + 1) = C_P_seq t := by
        change (match (Cseq t).procState (run t).1 with
          | .runP _ => P.step (C_P_seq t) (run t) | _ => C_P_seq t) = C_P_seq t
        rw [hs]
      rw [hC_P_next]
      exact bgaSim_nonRunP_step hS₀ ih (run t).1
        (fun s hst => by rw [hst] at hs; cases hs) (run t).2 hstepT.1

private theorem bga_preamble_eventually_runP {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {O : PortedSpec n V} {S₀ : SeqExec n V} (hS₀ : validSeq O S₀)
    {P : TwoProcObjProto n V RegIdx RegVal} {inp : Fin 2 → V}
    {run : ℕ → Fin 2 × Option V} {Cseq : ℕ → TwoProcObjConfig (bga94UninitProto S₀ P)}
    (h0 : Cseq 0 = (bga94UninitProto S₀ P).initConfig inp)
    (hstep : ∀ t, (bga94UninitProto S₀ P).StepEnabled O [] (Cseq t) (run t) ∧
      Cseq (t + 1) = (bga94UninitProto S₀ P).step (Cseq t) (run t))
    {pid : Fin 2} (hinf : ∀ k, ∃ t ≥ k, (run t).1 = pid)
    (hNoDec : ∀ t, (bga94UninitProto S₀ P).decided ((Cseq t).procState pid) = none) :
    ∃ t₀, ∀ t ≥ t₀, ∃ s, (Cseq t).procState pid = .runP s := by
  have hStayRun : ∀ t s, (Cseq t).procState pid = .runP s →
      ∀ t' ≥ t, ∃ s', (Cseq t').procState pid = .runP s' := by
    intro t s hs t' ht'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht'
    induction d generalizing s with
    | zero => exact ⟨s, hs⟩
    | succ d ih =>
      obtain ⟨s₁, hs₁⟩ := ih s hs (by omega)
      rw [← Nat.add_assoc, (hstep (t + d)).2]
      by_cases he : (run (t + d)).1 = pid
      · have hru : run (t + d) = (pid, (run (t + d)).2) := Prod.ext he rfl
        rw [hru]
        cases hdec : P.decided s₁ with
        | some _ =>
          simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, hs₁, hdec]
          exact ⟨s₁, rfl⟩
        | none =>
          cases hact : P.nextAct pid s₁ with
          | writeReg _ _ | readReg _ | invObj _ _ | decide _ =>
            simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
              hs₁, hdec, hact, Function.update_self]
          | halted =>
            simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct,
              hs₁, hdec, hact]
            exact ⟨s₁, rfl⟩
          | waitResp =>
            cases hpend : (Cseq (t + d)).pending pid with
            | none =>
              simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct,
                hs₁, hdec, hact, hpend]
            | some _ =>
              cases hresp : (run (t + d)).2 with
              | none =>
                simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct,
                  hs₁, hdec, hact, hpend]
              | some _ =>
                simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
                  hs₁, hdec, hact, hpend, Function.update_self]
      · rw [(bga94UninitProto S₀ P).step_procState_ne _ _ (Ne.symm he)]
        exact ⟨s₁, hs₁⟩
  suffices hgen : ∀ r t, bgaPreambleRank S₀ pid ((Cseq t).procState pid) ≤ r →
      ∃ t' ≥ t, ∃ s, (Cseq t').procState pid = .runP s by
    obtain ⟨t₀, _, s, hs⟩ := hgen (bgaPreambleRank S₀ pid ((Cseq 0).procState pid)) 0 le_rfl
    exact ⟨t₀, hStayRun t₀ s hs⟩
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro t hr
    have hnDec := hNoDec t
    have hSimT := bga_seq_runP_sim hS₀ h0 hstep t
    by_cases hrun : ∃ s, (Cseq t).procState pid = .runP s
    · exact ⟨t, le_rfl, hrun⟩
    · have hpos : 0 < bgaPreambleRank S₀ pid ((Cseq t).procState pid) := by
        by_cases hp : pid = 0
        · subst hp
          have hP := hSimT.pPhase
          cases hs : (Cseq t).procState 0 with
          | pWriteRp _ | pReadB _ | pReadRq _ => simp [bgaPreambleRank]
          | pInitInv _ _ | pInitWait _ _ => simp [bgaPreambleRank]
          | runP _ => exact False.elim (hrun ⟨_, hs⟩)
          | decided _ => simp [bga94UninitProto, bgaDecided, hs] at hnDec
          | qWriteRq _ | qWriteB _ | qReadA _ | qReadRp _ => simp only [bgaPPhase, hs] at hP
        · have hp1 : pid = 1 := Fin.ext (by omega)
          subst hp1
          have hQ := hSimT.qPhase
          cases hs : (Cseq t).procState 1 with
          | qWriteRq _ | qWriteB _ | qReadA _ | qReadRp _ => simp [bgaPreambleRank]
          | runP _ => exact False.elim (hrun ⟨_, hs⟩)
          | decided _ => simp [bga94UninitProto, bgaDecided, hs] at hnDec
          | pWriteRp _ | pInitInv _ _ | pInitWait _ _ | pReadB _ | pReadRq _ =>
            simp only [bgaQPhase, hs] at hQ
      obtain ⟨t₁, ht₁ge, hpid1⟩ := hinf t
      classical
      let Sset : Finset ℕ := (Finset.Icc t t₁).filter (fun m => (run m).1 = pid)
      have hne : Sset.Nonempty := ⟨t₁, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨ht₁ge, le_rfl⟩, hpid1⟩⟩
      let m := Sset.min' hne
      have hm := Finset.mem_filter.1 (Sset.min'_mem hne)
      have hmIcc := Finset.mem_Icc.1 hm.1
      have hprev : ∀ j, t ≤ j → j < m → (run j).1 ≠ pid := fun j hj1 hj2 hjp =>
        Nat.not_lt_of_ge (Finset.min'_le Sset j
          (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj1, le_trans (le_of_lt hj2) hmIcc.2⟩, hjp⟩)) hj2
      have hm_le : t ≤ m := hmIcc.1
      have hst : (Cseq m).procState pid = (Cseq t).procState pid := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm_le
        have hstay : ∀ l, (∀ j, t ≤ j → j < t + l → (run j).1 ≠ pid) →
            (Cseq (t + l)).procState pid = (Cseq t).procState pid := by
          intro l hl
          induction l with
          | zero => rfl
          | succ l ihl =>
            have hno : (Cseq (t + l + 1)).procState pid = (Cseq (t + l)).procState pid := by
              rw [(hstep (t + l)).2]
              exact (bga94UninitProto S₀ P).step_procState_ne _ _
                (hl (t + l) (by omega) (by omega)).symm
            exact hno.trans (ihl (fun j hj1 hj2 => hl j hj1 (by omega)))
        rw [hk]
        exact hstay k (hk ▸ hprev)
      have hdrop : bgaPreambleRank S₀ pid ((Cseq (m + 1)).procState pid) <
          bgaPreambleRank S₀ pid ((Cseq m).procState pid) := by
        have hSimM := bga_seq_runP_sim hS₀ h0 hstep m
        have hNoDecM1 := hNoDec (m + 1)
        rw [(hstep m).2] at hNoDecM1 ⊢
        have hru : run m = (pid, (run m).2) := Prod.ext hm.2 rfl
        rw [hru] at hNoDecM1 ⊢
        by_cases hp : pid = 0
        · subst hp
          have hPm := hSimM.pPhase
          cases hsm : (Cseq m).procState 0 with
          | pWriteRp vp =>
            simp only [bgaPPhase, hsm] at hPm
            simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn, hsm,
              Function.update_self, bgaPreambleRank]
          | pInitInv vp rem =>
            simp only [bgaPPhase, hsm] at hPm
            cases hrem : rem with
            | nil =>
              simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
                hsm, hrem, Function.update_self, bgaPreambleRank]
            | cons _ rest =>
              simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
                hsm, hrem, Function.update_self, bgaPreambleRank]; omega
          | pInitWait vp rem =>
            simp only [bgaPPhase, hsm] at hPm
            obtain ⟨pref, pt, v, u, _, _, _, hPend0⟩ := hPm.2.2.2.2.1
            have henM := (hstep m).1
            rw [hru] at henM
            simp only [TwoProcObjProto.StepEnabled, bga94UninitProto, bgaDecided, bgaNextAct,
              hsm] at henM
            rcases henM with ⟨⟨_, _, _, u', _, hresp⟩, _⟩
            simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
              hsm, hPend0, hresp, Function.update_self, bgaPreambleRank]
          | pReadB vp =>
            simp only [bgaPPhase, hsm] at hPm
            have hstep0 : ((bga94UninitProto S₀ P).step (Cseq m) (0, (run m).2)).procState 0 =
                match (Cseq m).regs .regB with
                | .flag false => .decided vp
                | _ => .pReadRq vp := by
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
                hsm, Function.update_self]
              cases (Cseq m).regs .regB with
              | flag b => cases b <;> rfl
              | optV _ | inner _ => rfl
            cases hB : (Cseq m).regs .regB with
            | flag b =>
              cases b
              · rw [hstep0, hB] at hNoDecM1
                simp [bga94UninitProto, bgaDecided] at hNoDecM1
              · simp [hstep0, hB, bgaPreambleRank]
            | optV _ | inner _ =>
              obtain ⟨b, hb⟩ := bgaQPhase_regB_is_flag hSimM.qPhase
              rw [hb] at hB; cases hB
          | pReadRq vp =>
            simp only [bgaPPhase, hsm] at hPm
            have hRq := bgaQPhase_rq_of_regB hSimM.qPhase hPm.2.2.1
            simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
              hsm, hRq, Function.update_self, bgaPreambleRank]
          | runP _ => exact False.elim (hrun ⟨_, hst ▸ hsm⟩)
          | decided _ => have := hNoDec m; simp [bga94UninitProto, bgaDecided, hsm] at this
          | qWriteRq _ | qWriteB _ | qReadA _ | qReadRp _ => simp only [bgaPPhase, hsm] at hPm
        · have hp1 : pid = 1 := Fin.ext (by omega)
          subst hp1
          have hQm := hSimM.qPhase
          cases hsm : (Cseq m).procState 1 with
          | qWriteRq vq =>
            simp only [bgaQPhase, hsm] at hQm
            simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn, hsm,
              Function.update_self, bgaPreambleRank]
          | qWriteB vq =>
            simp only [bgaQPhase, hsm] at hQm
            simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn, hsm,
              Function.update_self, bgaPreambleRank]
          | qReadA vq =>
            simp only [bgaQPhase, hsm] at hQm
            have hstep1 : ((bga94UninitProto S₀ P).step (Cseq m) (1, (run m).2)).procState 1 =
                match (Cseq m).regs .regA with
                | .flag false => .decided vq
                | _ => .qReadRp vq := by
              simp only [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
                hsm, Function.update_self]
              cases (Cseq m).regs .regA with
              | flag b => cases b <;> rfl
              | optV _ | inner _ => rfl
            cases hA : (Cseq m).regs .regA with
            | flag b =>
              cases b
              · rw [hstep1, hA] at hNoDecM1
                simp [bga94UninitProto, bgaDecided] at hNoDecM1
              · simp [hstep1, hA, bgaPreambleRank]
            | optV _ | inner _ =>
              obtain ⟨b, hb⟩ := bgaPPhase_regA_is_flag hSimM.pPhase
              rw [hb] at hA; cases hA
          | qReadRp vq =>
            simp only [bgaQPhase, hsm] at hQm
            have hRp := bgaPPhase_rp_of_regA hSimM.pPhase hQm.2.1
            simp [TwoProcObjProto.step, bga94UninitProto, bgaDecided, bgaNextAct, bgaStepFn,
              hsm, hRp, Function.update_self, bgaPreambleRank]
          | runP _ => exact False.elim (hrun ⟨_, hst ▸ hsm⟩)
          | decided _ => have := hNoDec m; simp [bga94UninitProto, bgaDecided, hsm] at this
          | pWriteRp _ | pInitInv _ _ | pInitWait _ _ | pReadB _ | pReadRq _ =>
            simp only [bgaQPhase, hsm] at hQm
      obtain ⟨t', ht'ge, ht'run⟩ := ih _ (by rw [hst] at hdrop; omega) (m + 1) le_rfl
      exact ⟨t', by omega, ht'run⟩

/-- **BGA94 Uninitialized-Object Theorem (`Section 6`):**
If `P` solves 2-consensus using `(O, S₀)` (for a valid sequential prefix `S₀`), then
`bga94UninitProto S₀ P` solves 2-consensus using uninitialized `(O, [])`. -/
theorem bga94_solves_2consensus {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (O : PortedSpec n V) {S₀ : SeqExec n V} (hS₀ : validSeq O S₀)
    (P : TwoProcObjProto n V RegIdx RegVal) (hP : P.Solves2Consensus O S₀) :
    (bga94UninitProto S₀ P).Solves2Consensus O [] := by
  refine ⟨?_, ?_, ?_⟩
  · intro inp C p q u v hC hdu hdv
    obtain ⟨C_P, hSim⟩ := bgaSim_of_reachable hS₀ hC
    have hDecMap : ∀ (r : Fin 2) (w : V), (bga94UninitProto S₀ P).decided (C.procState r) = some w →
        (∃ s, C.procState r = .runP s ∧ P.decided (C_P.procState r) = some w) ∨
        (C.procState r = .decided (inp r)) ∧ w = inp r := by
      intro r w hdw
      by_cases hr : r = 0
      · subst hr
        have hp := hSim.pPhase
        cases hs : C.procState 0 with
        | runP s =>
          simp only [bga94UninitProto, bgaDecided, hs] at hdw
          simp only [bgaPPhase, hs] at hp
          exact Or.inl ⟨_, rfl, hp.2.2 ▸ hdw⟩
        | decided _ =>
          simp only [bga94UninitProto, bgaDecided, hs] at hdw
          simp only [bgaPPhase, hs] at hp
          injection hdw with hweq
          exact Or.inr ⟨congrArg BgaState.decided hp.1, hp.1 ▸ hweq.symm⟩
        | _ => simp [bga94UninitProto, bgaDecided, hs] at hdw
      · have hr1 : r = 1 := Fin.ext (by omega)
        subst hr1
        have hq := hSim.qPhase
        cases hs : C.procState 1 with
        | runP s =>
          simp only [bga94UninitProto, bgaDecided, hs] at hdw
          simp only [bgaQPhase, hs] at hq
          exact Or.inl ⟨_, rfl, hq.2.2.2 ▸ hdw⟩
        | decided _ =>
          simp only [bga94UninitProto, bgaDecided, hs] at hdw
          simp only [bgaQPhase, hs] at hq
          injection hdw with hweq
          exact Or.inr ⟨congrArg BgaState.decided hq.1, hq.1 ▸ hweq.symm⟩
        | _ => simp [bga94UninitProto, bgaDecided, hs] at hdw
    rcases hDecMap p u hdu with ⟨sp, hsp, hPup⟩ | ⟨hfp, rfl⟩ <;>
      rcases hDecMap q v hdv with ⟨sq, hsq, hPvq⟩ | ⟨hfq, rfl⟩
    · exact hP.agreement (bgaSwappedInp inp) C_P p q u v hSim.reachP hPup hPvq
    · by_cases hp0 : p = 0
      · subst hp0
        have hq1 : q = 1 := by
          by_contra hq0
          have : q = 0 := Fin.ext (by omega)
          subst this; rw [hsp] at hfq; cases hfq
        subst hq1
        have hSolo := hSim.pSoloIfQIdle (fun s ht => by rw [hfq] at ht; cases ht)
        have hSoloU := P.solo_validity O S₀ (hP.validity) hSolo hPup
        simpa [bgaSwappedInp] using hSoloU
      · have hp1 : p = 1 := Fin.ext (by omega)
        subst hp1
        have hq0 : q = 0 := by
          by_contra hq1
          have : q = 1 := Fin.ext (by omega)
          subst this; rw [hsp] at hfq; cases hfq
        subst hq0
        have hSolo := hSim.qSoloIfPIdle (fun s ht => by rw [hfq] at ht; cases ht)
        have hSoloU := P.solo_validity O S₀ (hP.validity) hSolo hPup
        simpa [bgaSwappedInp] using hSoloU
    · by_cases hq0 : q = 0
      · subst hq0
        have hp1 : p = 1 := by
          by_contra hp0
          have : p = 0 := Fin.ext (by omega)
          subst this; rw [hsq] at hfp; cases hfp
        subst hp1
        have hSolo := hSim.pSoloIfQIdle (fun s ht => by rw [hfp] at ht; cases ht)
        have hSoloV := P.solo_validity O S₀ (hP.validity) hSolo hPvq
        simpa [bgaSwappedInp] using hSoloV.symm
      · have hq1 : q = 1 := Fin.ext (by omega)
        subst hq1
        have hp0 : p = 0 := by
          by_contra hp1
          have : p = 1 := Fin.ext (by omega)
          subst this; rw [hsq] at hfp; cases hfp
        subst hp0
        have hSolo := hSim.qSoloIfPIdle (fun s ht => by rw [hfp] at ht; cases ht)
        have hSoloV := P.solo_validity O S₀ (hP.validity) hSolo hPvq
        simpa [bgaSwappedInp] using hSoloV.symm
    · by_cases hpq : p = q
      · subst hpq; rfl
      · exfalso
        by_cases hp0 : p = 0
        · subst hp0
          have hq1 : q = 1 := Fin.ext (by omega)
          subst hq1
          exact hSim.noBothFast ⟨inp 0, hfp⟩ (inp 1) hfq
        · have hp1 : p = 1 := Fin.ext (by omega)
          subst hp1
          have hq0 : q = 0 := Fin.ext (by omega)
          subst hq0
          exact hSim.noBothFast ⟨inp 0, hfq⟩ (inp 1) hfp
  · intro inp C p v hC hdv
    obtain ⟨C_P, hSim⟩ := bgaSim_of_reachable hS₀ hC
    by_cases hp0 : p = 0
    · subst hp0
      have hp := hSim.pPhase
      cases hs : C.procState 0 with
      | runP s =>
        simp only [bga94UninitProto, bgaDecided, hs] at hdv
        simp only [bgaPPhase, hs] at hp
        rcases hP.validity (bgaSwappedInp inp) C_P 0 v hSim.reachP (hp.2.2 ▸ hdv) with h0 | h1
        · exact Or.inr (by simpa [bgaSwappedInp] using h0)
        · exact Or.inl (by simpa [bgaSwappedInp] using h1)
      | decided _ =>
        simp only [bga94UninitProto, bgaDecided, hs] at hdv
        simp only [bgaPPhase, hs] at hp
        injection hdv with hveq
        exact Or.inl (hp.1 ▸ hveq.symm)
      | _ => simp [bga94UninitProto, bgaDecided, hs] at hdv
    · have hp1 : p = 1 := Fin.ext (by omega)
      subst hp1
      have hq := hSim.qPhase
      cases hs : C.procState 1 with
      | runP s =>
        simp only [bga94UninitProto, bgaDecided, hs] at hdv
        simp only [bgaQPhase, hs] at hq
        rcases hP.validity (bgaSwappedInp inp) C_P 1 v hSim.reachP (hq.2.2.2 ▸ hdv) with h0 | h1
        · exact Or.inr (by simpa [bgaSwappedInp] using h0)
        · exact Or.inl (by simpa [bgaSwappedInp] using h1)
      | decided _ =>
        simp only [bga94UninitProto, bgaDecided, hs] at hdv
        simp only [bgaQPhase, hs] at hq
        injection hdv with hveq
        exact Or.inr (hq.1 ▸ hveq.symm)
      | _ => simp [bga94UninitProto, bgaDecided, hs] at hdv
  · intro inp run Cseq h0 hstep pid hinf
    by_contra hNoDecOpt
    have hNoDec : ∀ t, (bga94UninitProto S₀ P).decided ((Cseq t).procState pid) = none := by
      intro t
      cases h : (bga94UninitProto S₀ P).decided ((Cseq t).procState pid) with
      | none => rfl
      | some v => exact False.elim (hNoDecOpt ⟨t, by simp [h]⟩)
    obtain ⟨t₀, ht₀⟩ := bga_preamble_eventually_runP hS₀ h0 hstep hinf hNoDec
    classical
    let isRunStep (k : ℕ) : Prop := ∃ s, (Cseq k).procState (run k).1 = .runP s
    have hInfRun : ∀ k, ∃ t ≥ k, isRunStep t := by
      intro k
      obtain ⟨t, htge, hpid⟩ := hinf (max k t₀)
      obtain ⟨s, hs⟩ := ht₀ t (le_trans (le_max_right k t₀) htge)
      exact ⟨t, le_trans (le_max_left k t₀) htge, s, hpid ▸ hs⟩
    let τ : ℕ → ℕ := Nat.rec (Nat.find (hInfRun 0)) (fun _ prev => Nat.find (hInfRun (prev + 1)))
    have hτStep : ∀ m, isRunStep (τ m) := fun m => by
      cases m with
      | zero => exact (Nat.find_spec (hInfRun 0)).2
      | succ m => exact (Nat.find_spec (hInfRun (τ m + 1))).2
    have hτLt : ∀ m, τ m < τ (m + 1) := fun m =>
      Nat.lt_of_succ_le (Nat.find_spec (hInfRun (τ m + 1))).1
    have hτGe : ∀ m, m ≤ τ m := fun m => by
      induction m with
      | zero => omega
      | succ m ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hτLt m))
    have hτMin0 : ∀ k < τ 0, ¬ isRunStep k := fun k hk hrun =>
      Nat.find_min (hInfRun 0) hk ⟨by omega, hrun⟩
    have hτMinSucc : ∀ m k, τ m < k → k < τ (m + 1) → ¬ isRunStep k :=
      fun m k h1 h2 hrun => Nat.find_min (hInfRun (τ m + 1)) h2 ⟨by omega, hrun⟩
    let C_P_seq : ℕ → TwoProcObjConfig P := Nat.rec (P.initConfig (bgaSwappedInp inp))
      (fun k acc =>
        match (Cseq k).procState (run k).1 with
        | .runP _ => P.step acc (run k)
        | _ => acc)
    have hConstAdd : ∀ a d, (∀ k, a ≤ k → k < a + d → ¬ isRunStep k) →
        C_P_seq (a + d) = C_P_seq a := by
      intro a d hno
      induction d with
      | zero => rfl
      | succ d ih =>
        have h1 : C_P_seq (a + d + 1) = C_P_seq (a + d) := by
          change (match (Cseq (a + d)).procState (run (a + d)).1 with
            | .runP _ => P.step (C_P_seq (a + d)) (run (a + d))
            | _ => C_P_seq (a + d)) = C_P_seq (a + d)
          have hnoRun := hno (a + d) (by omega) (by omega)
          cases hs' : (Cseq (a + d)).procState (run (a + d)).1 with
          | runP s => exact False.elim (hnoRun ⟨s, hs'⟩)
          | _ => rfl
        exact h1.trans (ih (fun k hk1 hk2 => hno k hk1 (by omega)))
    let Csub : ℕ → TwoProcObjConfig P := fun m => C_P_seq (τ m)
    have hCsub0 : Csub 0 = P.initConfig (bgaSwappedInp inp) := by
      dsimp only [Csub]
      rw [← Nat.zero_add (τ 0)]
      exact hConstAdd 0 (τ 0) (fun k _ hk => hτMin0 k (by simpa using hk))
    have hCsubStep : ∀ m, P.StepEnabled O S₀ (Csub m) (run (τ m)) ∧
        Csub (m + 1) = P.step (Csub m) (run (τ m)) := by
      intro m
      rcases hτStep m with ⟨s, hs⟩
      have hSimM := bga_seq_runP_sim hS₀ h0 hstep (τ m)
      have henM := (bgaSim_runP_step hS₀ hSimM (run (τ m)).1 s hs (run (τ m)).2
        (hstep (τ m)).1).1
      refine ⟨henM, ?_⟩
      change C_P_seq (τ (m + 1)) = P.step (C_P_seq (τ m)) (run (τ m))
      have hle : τ m + 1 ≤ τ (m + 1) := hτLt m
      have hstep1 : C_P_seq (τ m + 1) = P.step (C_P_seq (τ m)) (run (τ m)) := by
        change (match (Cseq (τ m)).procState (run (τ m)).1 with
          | .runP _ => P.step (C_P_seq (τ m)) (run (τ m))
          | _ => C_P_seq (τ m)) = P.step (C_P_seq (τ m)) (run (τ m))
        rw [hs]
      rw [← hstep1]
      have heq : (τ m + 1) + (τ (m + 1) - (τ m + 1)) = τ (m + 1) := by omega
      rw [← heq]
      exact hConstAdd (τ m + 1) (τ (m + 1) - (τ m + 1))
        (fun k hk1 hk2 => hτMinSucc m k (by omega) (by omega))
    have hSubInf : ∀ k, ∃ m ≥ k, (run (τ m)).1 = pid := by
      intro k
      obtain ⟨t, htge, hpid⟩ := hinf (max t₀ (τ k))
      obtain ⟨s, hs⟩ := ht₀ t (le_trans (le_max_left t₀ (τ k)) htge)
      have hrunT : isRunStep t := ⟨s, hpid ▸ hs⟩
      have hτ0le : τ 0 ≤ t := Classical.byContradiction fun hlt =>
        hτMin0 t (by omega) hrunT
      let Mset : Finset ℕ := @Finset.filter ℕ (fun m => τ m ≤ t)
        (Classical.decPred _) (Finset.range (t + 1))
      have hMne : Mset.Nonempty := ⟨0, by simp [Mset, hτ0le]⟩
      let m := Mset.max' hMne
      have hmMem : m ∈ Mset := Mset.max'_mem hMne
      have hmLe : τ m ≤ t := by simp only [Mset, Finset.mem_filter] at hmMem; exact hmMem.2
      have hNextGt : t < τ (m + 1) := Classical.byContradiction fun hle => by
        have hlt : m + 1 < t + 1 := by have := hτGe (m + 1); omega
        have hmem : m + 1 ∈ Mset := by simp [Mset, hlt, show τ (m + 1) ≤ t by omega]
        exact Nat.not_lt_of_ge (Finset.le_max' Mset (m + 1) hmem) (Nat.lt_succ_self m)
      have hEqT : τ m = t := Classical.byContradiction fun hne =>
        hτMinSucc m t (by omega) hNextGt hrunT
      have hmk : k ≤ m := Classical.byContradiction fun hlt => by
        have : τ m < τ k := by
          have hMono : ∀ a b, a < b → τ a < τ b := by
            intro a b hab
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
            induction d with
            | zero => exact hτLt a
            | succ d ih =>
              rw [← Nat.add_assoc]
              exact lt_trans (ih (by omega)) (hτLt (a + 1 + d))
          exact hMono m k (by omega)
        have : τ k ≤ t := le_trans (le_max_right t₀ (τ k)) htge
        omega
      exact ⟨m, hmk, hEqT ▸ hpid⟩
    obtain ⟨m, hmDec⟩ := hP.waitFree (bgaSwappedInp inp) (fun m => run (τ m)) Csub
      hCsub0 hCsubStep pid hSubInf
    have hmDec' : ∃ v, P.decided ((Csub m).procState pid) = some v := by
      cases h : P.decided ((Csub m).procState pid) with
      | none => simp [h] at hmDec
      | some v => exact ⟨v, rfl⟩
    rcases hmDec' with ⟨v, hv⟩
    let m' := max m t₀
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left m t₀)
    have hm'Mono : ∀ k, P.decided ((Csub (m + k)).procState pid) = some v := by
      intro k
      induction k with
      | zero => exact hv
      | succ k ihk =>
        rw [← Nat.add_assoc, (hCsubStep (m + k)).2]
        exact P.step_decided_mono (Csub (m + k)) (run (τ (m + k))) ihk
    have hDecM' : P.decided ((Csub m').procState pid) = some v := by
      dsimp only [m']; rw [hd]; exact hm'Mono d
    have hτm'Ge : t₀ ≤ τ m' := le_trans (le_max_right m t₀) (hτGe m')
    obtain ⟨s, hs⟩ := ht₀ (τ m') hτm'Ge
    have hSimM' := bga_seq_runP_sim hS₀ h0 hstep (τ m')
    have hsEq : (Csub m').procState pid = s := by
      by_cases hp : pid = 0
      · subst hp
        have hPm := hSimM'.pPhase
        simp only [bgaPPhase, hs] at hPm
        exact hPm.2.2
      · have hp1 : pid = 1 := Fin.ext (by omega)
        subst hp1
        have hQm := hSimM'.qPhase
        simp only [bgaQPhase, hs] at hQm
        exact hQm.2.2.2
    have hBad := hNoDec (τ m')
    rw [hs] at hBad
    simp only [bga94UninitProto, bgaDecided] at hBad
    rw [← hsEq, hDecM'] at hBad
    cases hBad

/-- Variant of `bgaStepFn` omitting the input swap in `pReadRq`/`qReadRp`. -/
def bgaStepFnNoSwap {n : ℕ} {V RegIdx RegVal : Type}
    (S₀ : SeqExec n V) (P : TwoProcObjProto n V RegIdx RegVal) (pid : Fin 2)
    (st : BgaState P.State n V) (res : Option (Sum (BgaVal V RegVal) V)) :
    BgaState P.State n V :=
  match st with
  | .pReadRq vp =>
    match res with
    | some (.inl (.optV (some _))) => .runP (P.initState pid vp)
    | _ => .decided vp
  | .qReadRp vq =>
    match res with
    | some (.inl (.optV (some _))) => .runP (P.initState pid vq)
    | _ => .decided vq
  | _ => bgaStepFn S₀ P pid st res

/-- Uninitialized-object splitter reduction omitting the BGA94 input swap. -/
def bga94NoSwapProto {n : ℕ} {V RegIdx RegVal : Type}
    (S₀ : SeqExec n V) (P : TwoProcObjProto n V RegIdx RegVal) :
    TwoProcObjProto n V (BgaReg RegIdx) (BgaVal V RegVal) where
  State := BgaState P.State n V
  initReg := bgaInitReg P.initReg
  initState pid v := if pid = 0 then .pWriteRp v else .qWriteRq v
  decided := bgaDecided P.decided
  nextAct := bgaNextAct P
  stepFn := bgaStepFnNoSwap S₀ P
  stepFn_decided_mono pid st res v hd := by
    cases st with
    | runP s =>
      simp only [bgaDecided] at hd
      simp only [bgaStepFnNoSwap, bgaStepFn, bgaDecided]
      exact P.stepFn_decided_mono pid s _ v hd
    | decided w => exact hd
    | pWriteRp _ | pInitInv _ _ | pInitWait _ _ | pReadB _ | pReadRq _
    | qWriteRq _ | qWriteB _ | qReadA _ | qReadRp _ =>
      simp [bgaDecided] at hd

/-- Sequential 2-port consensus specification over `Bool` used for the BGA94 no-swap
counterexample. -/
def bgaNoSwapConsensusObj : PortedSpec 2 Bool where
  Dom := Option Bool
  init := none
  spec s op :=
    match s with
    | none => (some op.2, op.2)
    | some w => (some w, w)

private theorem bgaNoSwapConsensusObj_validSeqFrom (s : Option Bool) (S : SeqExec 2 Bool)
    (h : validSeqFrom bgaNoSwapConsensusObj s S) :
    (∀ w, s = some w → ∀ e ∈ S, e.2.2 = w) ∧
    (s = none → match S with
      | [] => True
      | e :: rest => e.2.2 = e.2.1 ∧ ∀ f ∈ rest, f.2.2 = e.2.1) := by
  induction S generalizing s with
  | nil =>
    exact ⟨fun _ _ _ hm => by simp at hm, fun _ => trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨pt, v, u⟩
    simp only [validSeqFrom, bgaNoSwapConsensusObj] at h
    rcases h with ⟨hspec, htl⟩
    constructor
    · intro w hs e hm
      subst hs
      simp only at hspec
      rcases List.mem_cons.1 hm with rfl | hmem
      · exact hspec.symm
      · exact (ih (some w) htl).1 w rfl e hmem
    · intro hs
      subst hs
      simp only at hspec ⊢
      exact ⟨hspec.symm, fun f hf => (ih (some v) htl).1 v rfl f hf⟩

/-- Local process state for `bgaNoSwapInnerProto`. -/
inductive BgaNoSwapInnerState where
  | init (pt : Fin 2) (v : Bool)
  | wait (pt : Fin 2) (v : Bool)
  | done (v : Bool)

/-- Concrete 2-consensus inner protocol over `bgaNoSwapConsensusObj`: each process invokes
the consensus object on its port and decides the returned value. -/
def bgaNoSwapInnerProto : TwoProcObjProto 2 Bool Unit Unit where
  State := BgaNoSwapInnerState
  initReg _ := ()
  initState pid v := .init pid v
  decided
    | .done v => some v
    | _ => none
  nextAct _
    | .init pt v => .invObj pt v
    | .wait _ _ => .waitResp
    | .done _ => .halted
  stepFn _ st res :=
    match st with
    | .init pt v => .wait pt v
    | .wait _ v =>
      match res with
      | some (.inr u) => .done u
      | _ => .done v
    | .done u => .done u
  stepFn_decided_mono _ st _ _ hd := by
    cases st with
    | init _ _ | wait _ _ => simp at hd
    | done u => exact hd

private def bgaNoSwapInnerRank : Fin 2 → BgaNoSwapInnerState → ℕ
  | _, .init _ _ => 2
  | _, .wait _ _ => 1
  | _, .done _ => 0

private theorem bgaNoSwapInnerProto_solves :
    bgaNoSwapInnerProto.Solves2Consensus bgaNoSwapConsensusObj [] := by
  have hInv : ∀ inp (C : TwoProcObjConfig bgaNoSwapInnerProto),
      bgaNoSwapInnerProto.ReachableAdm bgaNoSwapConsensusObj [] inp C →
      (∀ id pt v, .inv id pt v ∈ C.hist → ∃ q, v = inp q) ∧
      (∀ pid, match C.procState pid with
        | .init _ v => v = inp pid ∧ C.pending pid = none
        | .wait pt v => v = inp pid ∧
            ∃ id, C.pending pid = some (id, pt, v) ∧ .inv id pt v ∈ C.hist
        | .done u => ∃ id pt, .resp id pt u ∈ C.hist) ∧
      (∃ u₀, ∀ id pt u, .resp id pt u ∈ C.hist → u = u₀) ∧
      (∀ id pt u, .resp id pt u ∈ C.hist → ∃ q, u = inp q) := by
    intro inp C hC
    induction hC with
    | init =>
      refine ⟨fun _ _ _ h => by simp [TwoProcObjProto.initConfig] at h, fun pid => ?_,
        ⟨false, fun _ _ _ h => by simp [TwoProcObjProto.initConfig] at h⟩,
        fun _ _ _ h => by simp [TwoProcObjProto.initConfig] at h⟩
      simp [TwoProcObjProto.initConfig, bgaNoSwapInnerProto]
    | @step C e hC hen ih =>
      rcases e with ⟨pid, respOpt⟩
      rcases ih with ⟨hInvHist, hInvProc, ⟨u₀, hRespUniq⟩, hRespVal⟩
      cases hs : C.procState pid with
      | done u =>
        have hStepEq : bgaNoSwapInnerProto.step C (pid, respOpt) = C := by
          simp only [TwoProcObjProto.step, bgaNoSwapInnerProto, hs]; first | done | exact rfl
        rw [hStepEq]; exact ⟨hInvHist, hInvProc, ⟨u₀, hRespUniq⟩, hRespVal⟩
      | init pt v =>
        simp only [TwoProcObjProto.StepEnabled, bgaNoSwapInnerProto, hs] at hen
        rcases hen with ⟨rfl, _, _⟩
        let C' := bgaNoSwapInnerProto.step C (pid, none)
        have hVeq : v = inp pid := by
          have hp := hInvProc pid
          rw [hs] at hp
          exact hp.1
        have hFields : C'.procState pid = .wait pt v ∧
            (∀ q, q ≠ pid → C'.procState q = C.procState q) ∧
            C'.pending pid = some (C.nextId, pt, v) ∧
            (∀ q, q ≠ pid → C'.pending q = C.pending q) ∧
            C'.hist = C.hist ++ [.inv C.nextId pt v] := by
          simp only [C', TwoProcObjProto.step, bgaNoSwapInnerProto, hs]
          exact ⟨Function.update_self _ _ _, fun q hq => Function.update_of_ne hq _ _,
            Function.update_self _ _ _, fun q hq => Function.update_of_ne hq _ _, trivial⟩
        rcases hFields with ⟨hSt, hStNe, hPend, hPendNe, hHist⟩
        change (∀ id pt' v', .inv id pt' v' ∈ C'.hist → ∃ q, v' = inp q) ∧
          (∀ q, match C'.procState q with
            | .init _ v' => v' = inp q ∧ C'.pending q = none
            | .wait pt' v' => v' = inp q ∧
                ∃ id, C'.pending q = some (id, pt', v') ∧ .inv id pt' v' ∈ C'.hist
            | .done u => ∃ id pt', .resp id pt' u ∈ C'.hist) ∧
          (∃ w₀, ∀ id pt' u, .resp id pt' u ∈ C'.hist → u = w₀) ∧
          (∀ id pt' u, .resp id pt' u ∈ C'.hist → ∃ q, u = inp q)
        refine ⟨fun id pt' v' hm => ?_, fun q => ?_, ⟨u₀, fun id pt' u hm => ?_⟩,
          fun id pt' u hm => ?_⟩
        · rw [hHist] at hm
          rcases List.mem_append.1 hm with hm | hm
          · exact hInvHist id pt' v' hm
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
            rcases hm with ⟨_, rfl, rfl⟩; exact ⟨pid, hVeq⟩
        · by_cases hqp : q = pid
          · subst hqp; rw [hSt]; refine ⟨hVeq, C.nextId, hPend, ?_⟩
            rw [hHist]; exact List.mem_append_right _ List.mem_cons_self
          · rw [hStNe q hqp]
            have hq := hInvProc q
            cases hcq : C.procState q with
            | init pt' v' =>
              simp only [hcq] at hq ⊢; exact ⟨hq.1, (hPendNe q hqp).trans hq.2⟩
            | wait pt' v' =>
              simp only [hcq] at hq ⊢
              obtain ⟨hvq, id', hp', hm'⟩ := hq
              exact ⟨hvq, id', (hPendNe q hqp).trans hp',
                by rw [hHist]; exact List.mem_append_left _ hm'⟩
            | done u =>
              simp only [hcq] at hq ⊢
              obtain ⟨id', pt', hm'⟩ := hq
              exact ⟨id', pt', by rw [hHist]; exact List.mem_append_left _ hm'⟩
        · rw [hHist] at hm
          rcases List.mem_append.1 hm with hm | hm
          · exact hRespUniq id pt' u hm
          · simp at hm
        · rw [hHist] at hm
          rcases List.mem_append.1 hm with hm | hm
          · exact hRespVal id pt' u hm
          · simp at hm
      | wait pt v =>
        simp only [TwoProcObjProto.StepEnabled, bgaNoSwapInnerProto, hs] at hen
        rcases hen with ⟨⟨id, pt', v', u, hPendEq, rfl⟩, hW⟩
        rcases hW with ⟨W⟩
        have hPendC : C.pending pid = some (id, pt', v') := hPendEq
        let C' := bgaNoSwapInnerProto.step C (pid, some u)
        have hFields : C'.procState pid = .done u ∧
            (∀ q, q ≠ pid → C'.procState q = C.procState q) ∧
            C'.pending pid = none ∧
            (∀ q, q ≠ pid → C'.pending q = C.pending q) ∧
            C'.hist = C.hist ++ [.resp id pt' u] := by
          simp only [C', TwoProcObjProto.step, bgaNoSwapInnerProto, hs, hPendC]
          exact ⟨Function.update_self _ _ _, fun q hq => Function.update_of_ne hq _ _,
            Function.update_self _ _ _, fun q hq => Function.update_of_ne hq _ _, trivial⟩
        rcases hFields with ⟨hSt, hStNe, hPend, hPendNe, hHist⟩
        have hSeqV : validSeqFrom bgaNoSwapConsensusObj none (W.linSteps.map Prod.snd) := by
          simpa [validSeq, afterSeq, bgaNoSwapConsensusObj] using W.seq_valid
        have hRespMem : ∀ id₂ pt₂ u₂, .resp id₂ pt₂ u₂ ∈ C'.hist →
            ∃ v₂, (id₂, pt₂, v₂, u₂) ∈ W.linSteps :=
          fun id₂ pt₂ u₂ hm => W.resp_mem id₂ pt₂ u₂ hm
        obtain ⟨v_u, hv_u⟩ := hRespMem id pt' u
          (by rw [hHist]; exact List.mem_append_right _ List.mem_cons_self)
        cases hls : W.linSteps with
        | nil => rw [hls] at hv_u; cases hv_u
        | cons hd tl =>
          have hHeadMem : .inv hd.1 hd.2.1 hd.2.2.1 ∈ C'.hist :=
            W.inv_mem hd (hls ▸ List.mem_cons_self)
          rw [hHist] at hHeadMem
          have hHeadHist : .inv hd.1 hd.2.1 hd.2.2.1 ∈ C.hist := by
            rcases List.mem_append.1 hHeadMem with h | h
            · exact h
            · simp at h
          have hHeadVal : ∃ q, hd.2.2.1 = inp q := hInvHist hd.1 hd.2.1 hd.2.2.1 hHeadHist
          have hAllEq : ∀ f ∈ W.linSteps.map Prod.snd, f.2.2 = hd.2.2.1 := by
            have hSeqV' : validSeqFrom bgaNoSwapConsensusObj none ((hd :: tl).map Prod.snd) := by
              rw [← hls]; exact hSeqV
            have h2 := (bgaNoSwapConsensusObj_validSeqFrom none _ hSeqV').2 rfl
            intro f hf
            rw [hls, List.map_cons] at hf
            rcases List.mem_cons.1 hf with rfl | hmem
            · exact h2.1
            · exact h2.2 f hmem
          have hRespEqHead : ∀ id₂ pt₂ u₂, .resp id₂ pt₂ u₂ ∈ C'.hist → u₂ = hd.2.2.1 := by
            intro id₂ pt₂ u₂ hm
            obtain ⟨v₂, hv₂⟩ := hRespMem id₂ pt₂ u₂ hm
            exact hAllEq (pt₂, v₂, u₂) (List.mem_map.2 ⟨_, hv₂, rfl⟩)
          change (∀ id pt'' v'', .inv id pt'' v'' ∈ C'.hist → ∃ q, v'' = inp q) ∧
            (∀ q, match C'.procState q with
              | .init _ v'' => v'' = inp q ∧ C'.pending q = none
              | .wait pt'' v'' => v'' = inp q ∧
                  ∃ id', C'.pending q = some (id', pt'', v'') ∧ .inv id' pt'' v'' ∈ C'.hist
              | .done u' => ∃ id' pt'', .resp id' pt'' u' ∈ C'.hist) ∧
            (∃ w₀, ∀ id pt'' u', .resp id pt'' u' ∈ C'.hist → u' = w₀) ∧
            (∀ id pt'' u', .resp id pt'' u' ∈ C'.hist → ∃ q, u' = inp q)
          refine ⟨fun id₂ pt₂ v₂ hm => ?_, fun q => ?_, ⟨hd.2.2.1, hRespEqHead⟩,
            fun id₂ pt₂ u₂ hm => ?_⟩
          · rw [hHist] at hm
            rcases List.mem_append.1 hm with hm | hm
            · exact hInvHist id₂ pt₂ v₂ hm
            · simp at hm
          · by_cases hqp : q = pid
            · subst hqp; rw [hSt]
              exact ⟨id, pt', by rw [hHist]; exact List.mem_append_right _ List.mem_cons_self⟩
            · rw [hStNe q hqp]
              have hq := hInvProc q
              cases hcq : C.procState q with
              | init pt'' v'' =>
                simp only [hcq] at hq ⊢; exact ⟨hq.1, (hPendNe q hqp).trans hq.2⟩
              | wait pt'' v'' =>
                simp only [hcq] at hq ⊢
                obtain ⟨hvq, id', hp', hm'⟩ := hq
                exact ⟨hvq, id', (hPendNe q hqp).trans hp',
                  by rw [hHist]; exact List.mem_append_left _ hm'⟩
              | done w =>
                simp only [hcq] at hq ⊢
                obtain ⟨id', pt'', hm'⟩ := hq
                exact ⟨id', pt'', by rw [hHist]; exact List.mem_append_left _ hm'⟩
          · rw [hRespEqHead id₂ pt₂ u₂ hm]; exact hHeadVal
  refine ⟨?_, ?_, ?_⟩
  · intro inp C p q u v hC hdp hdq
    obtain ⟨_, hProc, ⟨u₀, hUniq⟩, _⟩ := hInv inp C hC
    have hp := hProc p
    have hq := hProc q
    cases hsp : C.procState p with
    | init _ _ | wait _ _ =>
      rw [hsp] at hdp; simp [bgaNoSwapInnerProto] at hdp
    | done wp =>
      rw [hsp] at hdp hp
      simp only [bgaNoSwapInnerProto, Option.some.injEq] at hdp
      subst hdp
      obtain ⟨idp, ptp, hmp⟩ := hp
      cases hsq : C.procState q with
      | init _ _ | wait _ _ =>
        rw [hsq] at hdq; simp [bgaNoSwapInnerProto] at hdq
      | done wq =>
        rw [hsq] at hdq hq
        simp only [bgaNoSwapInnerProto, Option.some.injEq] at hdq
        subst hdq
        obtain ⟨idq, ptq, hmq⟩ := hq
        exact (hUniq idp ptp wp hmp).trans (hUniq idq ptq wq hmq).symm
  · intro inp C p v hC hdp
    obtain ⟨_, hProc, _, hRespVal⟩ := hInv inp C hC
    have hp := hProc p
    cases hsp : C.procState p with
    | init _ _ | wait _ _ =>
      rw [hsp] at hdp; simp [bgaNoSwapInnerProto] at hdp
    | done w =>
      rw [hsp] at hdp hp
      simp only [bgaNoSwapInnerProto, Option.some.injEq] at hdp
      subst hdp
      obtain ⟨id, pt, hm⟩ := hp
      obtain ⟨q, hq⟩ := hRespVal id pt w hm
      subst hq
      cases q using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => exact Or.inr rfl
        | succ k => exact Fin.elim0 k
  · refine stepRank_implies_waitFree bgaNoSwapInnerProto bgaNoSwapConsensusObj []
      bgaNoSwapInnerRank (fun inp C p respOpt _ hnd hen => ?_)
    cases hs : C.procState p with
    | done _ =>
      rw [hs] at hnd; simp [bgaNoSwapInnerProto] at hnd
    | init pt v =>
      simp only [TwoProcObjProto.StepEnabled, bgaNoSwapInnerProto, hs] at hen
      rcases hen with ⟨rfl, _, _⟩
      simp [TwoProcObjProto.step, bgaNoSwapInnerProto, hs, bgaNoSwapInnerRank]
    | wait pt v =>
      simp only [TwoProcObjProto.StepEnabled, bgaNoSwapInnerProto, hs] at hen
      rcases hen with ⟨⟨id, pt', v', u, hPend, rfl⟩, _⟩
      simp [TwoProcObjProto.step, bgaNoSwapInnerProto, hs, hPend, bgaNoSwapInnerRank]

/-- **BGA94 Input-Swap Necessity Counterexample (`Section 6`):**
Omitting the BGA94 input swap (`bga94NoSwapProto`) breaks agreement even on `S₀ = []` over the
linearizable 2-port consensus object `bgaNoSwapConsensusObj`: process `0` (`p`) can exit via the
fast path deciding `inp 0 = false`, after which process `1` (`q`) initializes `bgaNoSwapInnerProto`
with its own proposal `inp 1 = true` and decides `true`. -/
theorem bga94_noSwap_counterexample :
    bgaNoSwapInnerProto.Solves2Consensus bgaNoSwapConsensusObj [] ∧
    ¬ (bga94NoSwapProto [] bgaNoSwapInnerProto).Solves2Consensus bgaNoSwapConsensusObj [] := by
  refine ⟨bgaNoSwapInnerProto_solves, fun hSolves => ?_⟩
  let P := bga94NoSwapProto ([] : SeqExec 2 Bool) bgaNoSwapInnerProto
  let inp : Fin 2 → Bool := fun i => if i = 0 then false else true
  have hC0_ex : ∃ C0 : TwoProcObjConfig P,
      P.ReachableAdm bgaNoSwapConsensusObj [] inp C0 ∧
      C0.procState 0 = .pWriteRp false ∧ C0.procState 1 = .qWriteRq true ∧
      C0.regs .regA = .flag false ∧ C0.regs .regB = .flag false ∧
      C0.regs .rp = .optV none ∧ C0.regs .rq = .optV none ∧
      C0.pending 0 = none ∧ C0.pending 1 = none ∧ C0.nextId = 0 ∧ C0.hist = [] :=
    ⟨P.initConfig inp, .init, by
      simp [P, bga94NoSwapProto, TwoProcObjProto.initConfig, bgaInitReg, inp]⟩
  rcases hC0_ex with ⟨C0, hR0, hC0⟩
  have hC1_ex : ∃ C1 : TwoProcObjConfig P,
      P.ReachableAdm bgaNoSwapConsensusObj [] inp C1 ∧
      C1.procState 0 = .pInitInv false [] ∧ C1.procState 1 = .qWriteRq true ∧
      C1.regs .regA = .flag false ∧ C1.regs .regB = .flag false ∧
      C1.regs .rp = .optV (some false) ∧ C1.regs .rq = .optV none ∧
      C1.pending 0 = none ∧ C1.pending 1 = none ∧ C1.nextId = 0 ∧ C1.hist = [] := by
    refine ⟨P.step C0 (0, none), .step (0, none) hR0 ?_, ?_⟩
    · simp [TwoProcObjProto.StepEnabled, P, bga94NoSwapProto, bgaDecided, bgaNextAct, hC0.1]
    · simp [TwoProcObjProto.step, P, bga94NoSwapProto, bgaDecided, bgaNextAct,
        bgaStepFnNoSwap, bgaStepFn, hC0.1, hC0.2.1, hC0.2.2.1, hC0.2.2.2.1,
        hC0.2.2.2.2.2.1, hC0.2.2.2.2.2.2.1, hC0.2.2.2.2.2.2.2.1, hC0.2.2.2.2.2.2.2.2.1,
        hC0.2.2.2.2.2.2.2.2.2]
  rcases hC1_ex with ⟨C1, hR1, hC1⟩
  have hC2_ex : ∃ C2 : TwoProcObjConfig P,
      P.ReachableAdm bgaNoSwapConsensusObj [] inp C2 ∧
      C2.procState 0 = .pReadB false ∧ C2.procState 1 = .qWriteRq true ∧
      C2.regs .regA = .flag true ∧ C2.regs .regB = .flag false ∧
      C2.regs .rp = .optV (some false) ∧ C2.regs .rq = .optV none ∧
      C2.pending 0 = none ∧ C2.pending 1 = none ∧ C2.nextId = 0 ∧ C2.hist = [] := by
    refine ⟨P.step C1 (0, none), .step (0, none) hR1 ?_, ?_⟩
    · simp [TwoProcObjProto.StepEnabled, P, bga94NoSwapProto, bgaDecided, bgaNextAct, hC1.1]
    · simp [TwoProcObjProto.step, P, bga94NoSwapProto, bgaDecided, bgaNextAct,
        bgaStepFnNoSwap, bgaStepFn, hC1.1, hC1.2.1, hC1.2.2.2.1, hC1.2.2.2.2.1,
        hC1.2.2.2.2.2.1, hC1.2.2.2.2.2.2.1, hC1.2.2.2.2.2.2.2.1, hC1.2.2.2.2.2.2.2.2.1,
        hC1.2.2.2.2.2.2.2.2.2]
  rcases hC2_ex with ⟨C2, hR2, hC2⟩
  have hC3_ex : ∃ C3 : TwoProcObjConfig P,
      P.ReachableAdm bgaNoSwapConsensusObj [] inp C3 ∧
      C3.procState 0 = .decided false ∧ C3.procState 1 = .qWriteRq true ∧
      C3.regs .regA = .flag true ∧ C3.regs .regB = .flag false ∧
      C3.regs .rp = .optV (some false) ∧ C3.regs .rq = .optV none ∧
      C3.pending 0 = none ∧ C3.pending 1 = none ∧ C3.nextId = 0 ∧ C3.hist = [] := by
    refine ⟨P.step C2 (0, none), .step (0, none) hR2 ?_, ?_⟩
    · simp [TwoProcObjProto.StepEnabled, P, bga94NoSwapProto, bgaDecided, bgaNextAct, hC2.1]
    · simp [TwoProcObjProto.step, P, bga94NoSwapProto, bgaDecided, bgaNextAct,
        bgaStepFnNoSwap, bgaStepFn, hC2.1, hC2.2.1, hC2.2.2.1, hC2.2.2.2.1,
        hC2.2.2.2.2.1, hC2.2.2.2.2.2.1, hC2.2.2.2.2.2.2.1, hC2.2.2.2.2.2.2.2.1,
        hC2.2.2.2.2.2.2.2.2.1, hC2.2.2.2.2.2.2.2.2.2]
  rcases hC3_ex with ⟨C3, hR3, hC3⟩
  have hC4_ex : ∃ C4 : TwoProcObjConfig P,
      P.ReachableAdm bgaNoSwapConsensusObj [] inp C4 ∧
      C4.procState 0 = .decided false ∧ C4.procState 1 = .qWriteB true ∧
      C4.regs .regA = .flag true ∧ C4.regs .regB = .flag false ∧
      C4.regs .rp = .optV (some false) ∧ C4.regs .rq = .optV (some true) ∧
      C4.pending 0 = none ∧ C4.pending 1 = none ∧ C4.nextId = 0 ∧ C4.hist = [] := by
    refine ⟨P.step C3 (1, none), .step (1, none) hR3 ?_, ?_⟩
    · simp [TwoProcObjProto.StepEnabled, P, bga94NoSwapProto, bgaDecided, bgaNextAct, hC3.2.1]
    · simp [TwoProcObjProto.step, P, bga94NoSwapProto, bgaDecided, bgaNextAct,
        bgaStepFnNoSwap, bgaStepFn, hC3.1, hC3.2.1, hC3.2.2.1, hC3.2.2.2.1,
        hC3.2.2.2.2.1, hC3.2.2.2.2.2.2.1, hC3.2.2.2.2.2.2.2.1, hC3.2.2.2.2.2.2.2.2.1,
        hC3.2.2.2.2.2.2.2.2.2]
  rcases hC4_ex with ⟨C4, hR4, hC4⟩
  have hC5_ex : ∃ C5 : TwoProcObjConfig P,
      P.ReachableAdm bgaNoSwapConsensusObj [] inp C5 ∧
      C5.procState 0 = .decided false ∧ C5.procState 1 = .qReadA true ∧
      C5.regs .regA = .flag true ∧ C5.regs .regB = .flag true ∧
      C5.regs .rp = .optV (some false) ∧ C5.regs .rq = .optV (some true) ∧
      C5.pending 0 = none ∧ C5.pending 1 = none ∧ C5.nextId = 0 ∧ C5.hist = [] := by
    refine ⟨P.step C4 (1, none), .step (1, none) hR4 ?_, ?_⟩
    · simp [TwoProcObjProto.StepEnabled, P, bga94NoSwapProto, bgaDecided, bgaNextAct, hC4.2.1]
    · simp [TwoProcObjProto.step, P, bga94NoSwapProto, bgaDecided, bgaNextAct,
        bgaStepFnNoSwap, bgaStepFn, hC4.1, hC4.2.1, hC4.2.2.1, hC4.2.2.2.2.1,
        hC4.2.2.2.2.2.1, hC4.2.2.2.2.2.2.1, hC4.2.2.2.2.2.2.2.1, hC4.2.2.2.2.2.2.2.2.1,
        hC4.2.2.2.2.2.2.2.2.2]
  rcases hC5_ex with ⟨C5, hR5, hC5⟩
  have hC6_ex : ∃ C6 : TwoProcObjConfig P,
      P.ReachableAdm bgaNoSwapConsensusObj [] inp C6 ∧
      C6.procState 0 = .decided false ∧ C6.procState 1 = .qReadRp true ∧
      C6.regs .regA = .flag true ∧ C6.regs .regB = .flag true ∧
      C6.regs .rp = .optV (some false) ∧ C6.regs .rq = .optV (some true) ∧
      C6.pending 0 = none ∧ C6.pending 1 = none ∧ C6.nextId = 0 ∧ C6.hist = [] := by
    refine ⟨P.step C5 (1, none), .step (1, none) hR5 ?_, ?_⟩
    · simp [TwoProcObjProto.StepEnabled, P, bga94NoSwapProto, bgaDecided, bgaNextAct, hC5.2.1]
    · simp [TwoProcObjProto.step, P, bga94NoSwapProto, bgaDecided, bgaNextAct,
        bgaStepFnNoSwap, bgaStepFn, hC5.1, hC5.2.1, hC5.2.2.1, hC5.2.2.2.1,
        hC5.2.2.2.2.1, hC5.2.2.2.2.2.1, hC5.2.2.2.2.2.2.1, hC5.2.2.2.2.2.2.2.1,
        hC5.2.2.2.2.2.2.2.2.1, hC5.2.2.2.2.2.2.2.2.2]
  rcases hC6_ex with ⟨C6, hR6, hC6⟩
  have hC7_ex : ∃ C7 : TwoProcObjConfig P,
      P.ReachableAdm bgaNoSwapConsensusObj [] inp C7 ∧
      C7.procState 0 = .decided false ∧ C7.procState 1 = .runP (.init 1 true) ∧
      C7.pending 0 = none ∧ C7.pending 1 = none ∧ C7.nextId = 0 ∧ C7.hist = [] := by
    refine ⟨P.step C6 (1, none), .step (1, none) hR6 ?_, ?_⟩
    · simp [TwoProcObjProto.StepEnabled, P, bga94NoSwapProto, bgaDecided, bgaNextAct, hC6.2.1]
    · simp [TwoProcObjProto.step, P, bga94NoSwapProto, bgaDecided, bgaNextAct,
        bgaStepFnNoSwap, bgaNoSwapInnerProto, hC6.1, hC6.2.1, hC6.2.2.2.2.1,
        hC6.2.2.2.2.2.2.1, hC6.2.2.2.2.2.2.2.1, hC6.2.2.2.2.2.2.2.2.1,
        hC6.2.2.2.2.2.2.2.2.2]
  rcases hC7_ex with ⟨C7, hR7, hC7⟩
  have hC8_ex : ∃ C8 : TwoProcObjConfig P,
      P.ReachableAdm bgaNoSwapConsensusObj [] inp C8 ∧
      C8.procState 0 = .decided false ∧ C8.procState 1 = .runP (.wait 1 true) ∧
      C8.pending 1 = some (0, 1, true) ∧ C8.hist = [.inv 0 1 true] := by
    refine ⟨P.step C7 (1, none), .step (1, none) hR7 ?_, ?_⟩
    · have hnd : P.decided (C7.procState 1) = none := by
        simp [P, bga94NoSwapProto, bgaDecided, hC7.2.1, bgaNoSwapInnerProto]
      have hact : P.nextAct 1 (C7.procState 1) = .invObj 1 true := by
        simp [P, bga94NoSwapProto, bgaNextAct, hC7.2.1, bgaNoSwapInnerProto]
      rw [TwoProcObjProto.StepEnabled]
      simp only [hnd, hact]
      refine ⟨trivial, hC7.2.2.2.1, fun q op hq => ?_⟩
      cases q using Fin.cases with
      | zero => rw [hC7.2.2.1] at hq; cases hq
      | succ j =>
        cases j using Fin.cases with
        | zero => change C7.pending 1 = some op at hq; rw [hC7.2.2.2.1] at hq; cases hq
        | succ k => exact Fin.elim0 k
    · simp [TwoProcObjProto.step, P, bga94NoSwapProto, bgaDecided, bgaNextAct,
        bgaStepFnNoSwap, bgaStepFn, bgaNoSwapInnerProto, hC7.1, hC7.2.1,
        hC7.2.2.2.2.1, hC7.2.2.2.2.2]
  rcases hC8_ex with ⟨C8, hR8, hC8⟩
  have hC9_ex : ∃ C9 : TwoProcObjConfig P,
      P.ReachableAdm bgaNoSwapConsensusObj [] inp C9 ∧
      P.decided (C9.procState 0) = some false ∧
      P.decided (C9.procState 1) = some true := by
    refine ⟨P.step C8 (1, some true), .step (1, some true) hR8 ?_, ?_, ?_⟩
    · have hnd : P.decided (C8.procState 1) = none := by
        simp [P, bga94NoSwapProto, bgaDecided, hC8.2.1, bgaNoSwapInnerProto]
      have hact : P.nextAct 1 (C8.procState 1) = .waitResp := by
        simp [P, bga94NoSwapProto, bgaNextAct, hC8.2.1, bgaNoSwapInnerProto]
      have hHist9 : (P.step C8 (1, some true)).hist = [.inv 0 1 true, .resp 0 1 true] := by
        simp [TwoProcObjProto.step, P, bga94NoSwapProto, bgaDecided, bgaNextAct,
          hC8.2.1, hC8.2.2.1, hC8.2.2.2, bgaNoSwapInnerProto]
      rw [TwoProcObjProto.StepEnabled]
      simp only [hnd, hact, hHist9]
      refine ⟨⟨0, 1, true, true, hC8.2.2.1, rfl⟩, ⟨{
        linSteps := [(0, 1, true, true)]
        nodup_ids := by simp
        inv_mem := fun e he => by simp at he; subst he; simp
        resp_mem := fun id pt u hm => by
          simp at hm
          rcases hm with ⟨rfl, rfl, rfl⟩
          exact ⟨true, List.mem_cons_self⟩
        seq_valid := by simp [validSeq, validSeqFrom, bgaNoSwapConsensusObj]
        real_time := fun e₁ he₁ e₂ he₂ hprec => by
          simp at he₁ he₂; subst he₁; subst he₂
          simp [Precedes] at hprec
      }⟩⟩
    · simp [P, bga94NoSwapProto, bgaDecided, TwoProcObjProto.step, bgaNextAct,
        bgaStepFnNoSwap, bgaStepFn, bgaNoSwapInnerProto, hC8.1, hC8.2.1, hC8.2.2.1]
    · simp [P, bga94NoSwapProto, bgaDecided, TwoProcObjProto.step, bgaNextAct,
        bgaStepFnNoSwap, bgaStepFn, bgaNoSwapInnerProto, hC8.2.1, hC8.2.2.1]
  rcases hC9_ex with ⟨C9, hR9, hd0, hd1⟩
  have heq := hSolves.agreement inp C9 0 1 false true hR9 hd0 hd1
  cases heq

end BGA94Reduction

end PNP.PiovezanHT19InitAndTaskImpossCore
