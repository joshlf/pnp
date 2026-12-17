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

/-!
# Shared Consensus Gadget, RW Register Bivalence, and `(n, 2)`-SA Task Impossibility

Self-contained `0`-black-box consensus gadget and Borowsky–Gafni (1993) impossibility machinery
for Piovezan–Hadzilacos–Toueg (OPODIS 2019, `doi:10.4230/LIPIcs.OPODIS.2019.16`):

1. **Shared Two-Operation Consensus Gadget (`twoOpConsensusProto`):**
   - Uniformly models the 2-operation `Lemma 14` (oblivious) and `Lemma 27` (ported) notice-order
     2-consensus protocols over `Option V` registers (`rp`, `rq`) with full Footnote-2
     complete/discard linearizability.
2. **Inline 2-Process Read/Write Register Bivalence (`twoProc_rw_consensus_impossible`):**
   - Proves directly from atomic register semantics (`TwoProcRWProto`) that no 2-process
     wait-free protocol over shared read/write registers solves 2-consensus when `|V| ≥ 2`.
3. **One-Shot `(n, 2)`-SA Task Impossibility vs. Multi-Shot `A*_{n,2}` Separation:**
   - Defines `ValidSATaskSpec`, the explicit `(n, 2)`-SA witness `aStarPortedSpec` (`A*_{n,2}`),
     and single-port-per-process task execution (`TwoProcSATaskProto`).
   - Proves `saTask_2consensus_impossible` (compiling `TwoProcSATaskProto` on `aStarPortedSpec` into
     `TwoProcRWProto`) alongside the positive multi-shot control `aStar_multishot_solves_2consensus`.
-/

set_option autoImplicit false

namespace PNP.PiovezanHT19TaskImpossibilityCore

open PNP.PiovezanHT19DLSAModelCore
open PNP.PiovezanHT19InitAndTaskImpossCore

/-! ## Section 1: Shared Two-Operation Notice-Order Consensus Gadget -/

section TwoOpConsensusGadget

/-- Register indices for `twoOpConsensusProto`: two `Option V` proposal registers (`none` = empty
sentinel). -/
inductive TwoOpReg where
  | rp
  | rq
  deriving DecidableEq

/-- Local process state for `twoOpConsensusProto`. -/
inductive TwoOpState (V : Type) where
  | pWrite (vp : V)
  | pInv (vp : V)
  | pWait (vp : V)
  | pReadOwn (vp : V)
  | pReadOther (vp : V)
  | qWrite (vq : V)
  | qInv (vq : V)
  | qWait (vq : V)
  | qReadOwn (vq : V)
  | qReadOther (vq : V)
  | decided (v : V)

private def twoOpDecided {V : Type} : TwoOpState V → Option V
  | .decided v => some v
  | _ => none

private def twoOpNextAct {n : ℕ} {V : Type} (pi pj : Fin n) (a b : V) :
    Fin 2 → TwoOpState V → TwoProcObjAct n V TwoOpReg (Option V)
  | 0, .pWrite vp => .writeReg .rp (some vp)
  | 0, .pInv _ => .invObj pi a
  | 0, .pWait _ => .waitResp
  | 0, .pReadOwn _ => .readReg .rp
  | 0, .pReadOther _ => .readReg .rq
  | 1, .qWrite vq => .writeReg .rq (some vq)
  | 1, .qInv _ => .invObj pj b
  | 1, .qWait _ => .waitResp
  | 1, .qReadOwn _ => .readReg .rq
  | 1, .qReadOther _ => .readReg .rp
  | _, _ => .halted

private def twoOpStepFn {V : Type} [DecidableEq V] (a0 b0 : V) :
    Fin 2 → TwoOpState V → Option (Sum (Option V) V) → TwoOpState V
  | _, .pWrite vp, _ => .pInv vp
  | _, .pInv vp, _ => .pWait vp
  | _, .pWait vp, some (.inr u) => if u = a0 then .pReadOwn vp else .pReadOther vp
  | _, .pWait vp, _ => .pReadOwn vp
  | _, .pReadOwn _vp, some (.inl (some w)) => .decided w
  | _, .pReadOwn vp, _ => .decided vp
  | _, .pReadOther _vp, some (.inl (some w)) => .decided w
  | _, .pReadOther vp, _ => .decided vp
  | _, .qWrite vq, _ => .qInv vq
  | _, .qInv vq, _ => .qWait vq
  | _, .qWait vq, some (.inr u) => if u = b0 then .qReadOwn vq else .qReadOther vq
  | _, .qWait vq, _ => .qReadOwn vq
  | _, .qReadOwn _vq, some (.inl (some w)) => .decided w
  | _, .qReadOwn vq, _ => .decided vq
  | _, .qReadOther _vq, some (.inl (some w)) => .decided w
  | _, .qReadOther vq, _ => .decided vq
  | _, .decided v, _ => .decided v

/-- Shared 2-operation notice-order 2-consensus protocol (`Lemma 14` and `Lemma 27`) over `Option V`
registers `rp`, `rq` and distinct object ports `pi ≠ pj`. -/
def twoOpConsensusProto {n : ℕ} {V : Type} [DecidableEq V] (pi pj : Fin n) (a a0 b b0 : V) :
    TwoProcObjProto n V TwoOpReg (Option V) where
  State := TwoOpState V
  initReg _ := none
  initState pid v := if pid = 0 then .pWrite v else .qWrite v
  decided := twoOpDecided
  nextAct := twoOpNextAct pi pj a b
  stepFn := twoOpStepFn a0 b0
  stepFn_decided_mono pid st res v hd := by
    cases st with
    | decided w => exact hd
    | pWrite _ | pInv _ | pWait _ | pReadOwn _ | pReadOther _
    | qWrite _ | qInv _ | qWait _ | qReadOwn _ | qReadOther _ => simp [twoOpDecided] at hd

private def twoOpRank {V : Type} : Fin 2 → TwoOpState V → ℕ
  | 0, .pWrite _ => 4
  | 0, .pInv _ => 3
  | 0, .pWait _ => 2
  | 0, .pReadOwn _ => 1
  | 0, .pReadOther _ => 1
  | 1, .qWrite _ => 4
  | 1, .qInv _ => 3
  | 1, .qWait _ => 2
  | 1, .qReadOwn _ => 1
  | 1, .qReadOther _ => 1
  | _, _ => 0

private structure TwoOpInv {n : ℕ} {V : Type} [DecidableEq V] (pi pj : Fin n)
    (a a0 b b0 : V) (inp : Fin 2 → V)
    (C : TwoProcObjConfig (twoOpConsensusProto pi pj a a0 b b0)) : Prop where
  pPhase : match C.procState 0 with
    | .pWrite vp =>
      vp = inp 0 ∧ C.regs .rp = none ∧ C.pending 0 = none ∧
      (∀ id v, .inv id pi v ∉ C.hist) ∧ (∀ id u, .resp id pi u ∉ C.hist)
    | .pInv vp =>
      vp = inp 0 ∧ C.regs .rp = some (inp 0) ∧ C.pending 0 = none ∧
      (∀ id v, .inv id pi v ∉ C.hist) ∧ (∀ id u, .resp id pi u ∉ C.hist)
    | .pWait vp =>
      vp = inp 0 ∧ C.regs .rp = some (inp 0) ∧
      (∃ id, C.pending 0 = some (id, pi, a) ∧ .inv id pi a ∈ C.hist) ∧
      (∀ id u, .resp id pi u ∉ C.hist)
    | .pReadOwn vp =>
      vp = inp 0 ∧ C.regs .rp = some (inp 0) ∧ C.pending 0 = none ∧
      (∃ id, .resp id pi a0 ∈ C.hist)
    | .pReadOther vp =>
      vp = inp 0 ∧ C.regs .rp = some (inp 0) ∧ C.pending 0 = none ∧
      (∃ id u, .resp id pi u ∈ C.hist ∧ u ≠ a0)
    | .decided w =>
      C.regs .rp = some (inp 0) ∧ C.pending 0 = none ∧
      ((w = inp 0 ∧ ∃ id, .resp id pi a0 ∈ C.hist) ∨
        (w = inp 1 ∧ ∃ id u, .resp id pi u ∈ C.hist ∧ u ≠ a0))
    | _ => False
  qPhase : match C.procState 1 with
    | .qWrite vq =>
      vq = inp 1 ∧ C.regs .rq = none ∧ C.pending 1 = none ∧
      (∀ id v, .inv id pj v ∉ C.hist) ∧ (∀ id u, .resp id pj u ∉ C.hist)
    | .qInv vq =>
      vq = inp 1 ∧ C.regs .rq = some (inp 1) ∧ C.pending 1 = none ∧
      (∀ id v, .inv id pj v ∉ C.hist) ∧ (∀ id u, .resp id pj u ∉ C.hist)
    | .qWait vq =>
      vq = inp 1 ∧ C.regs .rq = some (inp 1) ∧
      (∃ id, C.pending 1 = some (id, pj, b) ∧ .inv id pj b ∈ C.hist) ∧
      (∀ id u, .resp id pj u ∉ C.hist)
    | .qReadOwn vq =>
      vq = inp 1 ∧ C.regs .rq = some (inp 1) ∧ C.pending 1 = none ∧
      (∃ id, .resp id pj b0 ∈ C.hist)
    | .qReadOther vq =>
      vq = inp 1 ∧ C.regs .rq = some (inp 1) ∧ C.pending 1 = none ∧
      (∃ id u, .resp id pj u ∈ C.hist ∧ u ≠ b0)
    | .decided w =>
      C.regs .rq = some (inp 1) ∧ C.pending 1 = none ∧
      ((w = inp 1 ∧ ∃ id, .resp id pj b0 ∈ C.hist) ∨
        (w = inp 0 ∧ ∃ id u, .resp id pj u ∈ C.hist ∧ u ≠ b0))
    | _ => False
  invIn : ∀ id pt v, .inv id pt v ∈ C.hist →
    (pt = pi ∧ v = a ∧ C.regs .rp = some (inp 0)) ∨
    (pt = pj ∧ v = b ∧ C.regs .rq = some (inp 1))
  uniqPi : ∀ id₁ id₂ v₁ v₂, .inv id₁ pi v₁ ∈ C.hist → .inv id₂ pi v₂ ∈ C.hist → id₁ = id₂
  uniqPj : ∀ id₁ id₂ v₁ v₂, .inv id₁ pj v₁ ∈ C.hist → .inv id₂ pj v₂ ∈ C.hist → id₁ = id₂

private theorem twoOp_lin_classify {n : ℕ} {V : Type} [DecidableEq V]
    {O : PortedSpec n V} {S : SeqExec n V} {pi pj : Fin n} (hne : pi ≠ pj)
    {a a0 a00 b b0 b00 : V} (_ha : a0 ≠ a00) (_hb : b0 ≠ b00)
    (h1 : validSeq O (S ++ [(pi, a, a0), (pj, b, b00)]))
    (h2 : validSeq O (S ++ [(pj, b, b0), (pi, a, a00)]))
    {inp : Fin 2 → V} {C : TwoProcObjConfig (twoOpConsensusProto pi pj a a0 b b0)}
    (hInv : TwoOpInv pi pj a a0 b b0 inp C)
    (W : Footnote2LinWitness O S C.hist) :
    (∀ id u, .resp id pi u ∈ C.hist →
      u = a0 ∨ (u = a00 ∧ C.regs .rq = some (inp 1))) ∧
    (∀ id w, .resp id pj w ∈ C.hist →
      w = b0 ∨ (w = b00 ∧ C.regs .rp = some (inp 0))) ∧
    (∀ idp u idq w, .resp idp pi u ∈ C.hist → .resp idq pj w ∈ C.hist →
      (u = a0 ∧ w = b00) ∨ (u = a00 ∧ w = b0)) := by
  have hStepProp : ∀ e ∈ W.linSteps,
      (e.2.1 = pi ∧ e.2.2.1 = a ∧ C.regs .rp = some (inp 0)) ∨
      (e.2.1 = pj ∧ e.2.2.1 = b ∧ C.regs .rq = some (inp 1)) :=
    fun e he => hInv.invIn e.1 e.2.1 e.2.2.1 (W.inv_mem e he)
  have hLen : ∀ (xs : List (ℕ × Fin n × V × V)),
      (xs.map Prod.fst).Nodup →
      (∀ e ∈ xs, (e.2.1 = pi ∧ e.2.2.1 = a ∧ C.regs .rp = some (inp 0)) ∨
        (e.2.1 = pj ∧ e.2.2.1 = b ∧ C.regs .rq = some (inp 1))) →
      (∀ e₁ ∈ xs, ∀ e₂ ∈ xs, e₁.2.1 = pi → e₂.2.1 = pi → e₁.1 = e₂.1) →
      (∀ e₁ ∈ xs, ∀ e₂ ∈ xs, e₁.2.1 = pj → e₂.2.1 = pj → e₁.1 = e₂.1) →
      xs = [] ∨ (∃ e₁, xs = [e₁]) ∨ (∃ e₁ e₂, xs = [e₁, e₂] ∧ e₁.2.1 ≠ e₂.2.1) := by
    intro xs hnd hmem hupi hupj
    cases xs with
    | nil => exact Or.inl rfl
    | cons e₁ rest =>
      cases rest with
      | nil => exact Or.inr (Or.inl ⟨e₁, rfl⟩)
      | cons e₂ rest' =>
        have hne12 : e₁.1 ≠ e₂.1 := by
          rw [List.map_cons, List.nodup_cons] at hnd
          intro heq; exact hnd.1 (heq ▸ List.mem_cons_self)
        have hpt12 : e₁.2.1 ≠ e₂.2.1 := by
          rcases hmem e₁ List.mem_cons_self with ⟨hp1, _⟩ | ⟨hp1, _⟩ <;>
            rcases hmem e₂ (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨hp2, _⟩ | ⟨hp2, _⟩
          · exact False.elim (hne12 (hupi e₁ List.mem_cons_self e₂
              (List.mem_cons_of_mem _ List.mem_cons_self) hp1 hp2))
          · exact hp1 ▸ hp2 ▸ hne
          · exact hp1 ▸ hp2 ▸ hne.symm
          · exact False.elim (hne12 (hupj e₁ List.mem_cons_self e₂
              (List.mem_cons_of_mem _ List.mem_cons_self) hp1 hp2))
        cases rest' with
        | nil => exact Or.inr (Or.inr ⟨e₁, e₂, rfl, hpt12⟩)
        | cons e₃ rest'' =>
          exfalso
          have hm1 : e₁ ∈ e₁ :: e₂ :: e₃ :: rest'' := List.mem_cons_self
          have hm2 : e₂ ∈ e₁ :: e₂ :: e₃ :: rest'' := List.mem_cons_of_mem _ List.mem_cons_self
          have hm3 : e₃ ∈ e₁ :: e₂ :: e₃ :: rest'' :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hnd' := hnd
          rw [List.map_cons, List.nodup_cons] at hnd'
          have hnd'' := hnd'.2
          rw [List.map_cons, List.nodup_cons] at hnd''
          have h13 : e₁.1 ≠ e₃.1 := fun heq =>
            hnd'.1 (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have h23 : e₂.1 ≠ e₃.1 := fun heq => hnd''.1 (heq ▸ List.mem_cons_self)
          rcases hmem e₁ hm1 with ⟨hp1, _⟩ | ⟨hp1, _⟩ <;>
            rcases hmem e₂ hm2 with ⟨hp2, _⟩ | ⟨hp2, _⟩ <;>
            rcases hmem e₃ hm3 with ⟨hp3, _⟩ | ⟨hp3, _⟩
          · exact h13 (hupi e₁ hm1 e₃ hm3 hp1 hp3)
          · exact hne12 (hupi e₁ hm1 e₂ hm2 hp1 hp2)
          · exact h13 (hupi e₁ hm1 e₃ hm3 hp1 hp3)
          · exact h23 (hupj e₂ hm2 e₃ hm3 hp2 hp3)
          · exact h23 (hupi e₂ hm2 e₃ hm3 hp2 hp3)
          · exact h13 (hupj e₁ hm1 e₃ hm3 hp1 hp3)
          · exact hne12 (hupj e₁ hm1 e₂ hm2 hp1 hp2)
          · exact h13 (hupj e₁ hm1 e₃ hm3 hp1 hp3)
  have hupi : ∀ e₁ ∈ W.linSteps, ∀ e₂ ∈ W.linSteps, e₁.2.1 = pi → e₂.2.1 = pi → e₁.1 = e₂.1 :=
    fun e₁ he₁ e₂ he₂ hp1 hp2 => hInv.uniqPi e₁.1 e₂.1 e₁.2.2.1 e₂.2.2.1
      (hp1 ▸ W.inv_mem e₁ he₁) (hp2 ▸ W.inv_mem e₂ he₂)
  have hupj : ∀ e₁ ∈ W.linSteps, ∀ e₂ ∈ W.linSteps, e₁.2.1 = pj → e₂.2.1 = pj → e₁.1 = e₂.1 :=
    fun e₁ he₁ e₂ he₂ hp1 hp2 => hInv.uniqPj e₁.1 e₂.1 e₁.2.2.1 e₂.2.2.1
      (hp1 ▸ W.inv_mem e₁ he₁) (hp2 ▸ W.inv_mem e₂ he₂)
  have hCases := hLen W.linSteps W.nodup_ids hStepProp hupi hupj
  have h1a : validSeq O (S ++ [(pi, a, a0)]) :=
    validSeq_prefix O (by simpa [List.append_assoc] using h1)
  have h2b : validSeq O (S ++ [(pj, b, b0)]) :=
    validSeq_prefix O (by simpa [List.append_assoc] using h2)
  have hPiFirst : ∀ e rest, W.linSteps = e :: rest → e.2.1 = pi → e.2.2.2 = a0 := by
    intro e rest hls hp
    have hpr := hStepProp e (hls ▸ List.mem_cons_self)
    rcases hpr with ⟨_, hae, _⟩ | ⟨hpj, _⟩
    · have hseq := W.seq_valid
      rw [hls, List.map_cons] at hseq
      have he2 : e.2 = (pi, a, e.2.2.2) := Prod.ext hp (Prod.ext hae rfl)
      rw [he2] at hseq
      have hseq' : validSeq O (S ++ [(pi, a, e.2.2.2)]) :=
        validSeq_prefix O (by simpa [List.append_assoc] using hseq)
      exact seq_deterministic O hseq' h1a
    · exact False.elim (hne (hp.symm.trans hpj))
  have hPjFirst : ∀ e rest, W.linSteps = e :: rest → e.2.1 = pj → e.2.2.2 = b0 := by
    intro e rest hls hp
    have hpr := hStepProp e (hls ▸ List.mem_cons_self)
    rcases hpr with ⟨hpi, _⟩ | ⟨_, hbe, _⟩
    · exact False.elim (hne (hpi.symm.trans hp))
    · have hseq := W.seq_valid
      rw [hls, List.map_cons] at hseq
      have he2 : e.2 = (pj, b, e.2.2.2) := Prod.ext hp (Prod.ext hbe rfl)
      rw [he2] at hseq
      have hseq' : validSeq O (S ++ [(pj, b, e.2.2.2)]) :=
        validSeq_prefix O (by simpa [List.append_assoc] using hseq)
      exact seq_deterministic O hseq' h2b
  have hPair12 : ∀ e₁ e₂, W.linSteps = [e₁, e₂] → e₁.2.1 = pi → e₂.2.1 = pj →
      e₁.2.2.2 = a0 ∧ e₂.2.2.2 = b00 := by
    intro e₁ e₂ hls hp1 hp2
    have h1r := hPiFirst e₁ [e₂] hls hp1
    have hpr1 := hStepProp e₁ (hls ▸ List.mem_cons_self)
    have hpr2 := hStepProp e₂ (hls ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have ha1 : e₁.2.2.1 = a := by
      rcases hpr1 with ⟨_, hae, _⟩ | ⟨hpj, _⟩
      · exact hae
      · exact False.elim (hne (hp1.symm.trans hpj))
    have hb2 : e₂.2.2.1 = b := by
      rcases hpr2 with ⟨hpi, _⟩ | ⟨_, hbe, _⟩
      · exact False.elim (hne (hpi.symm.trans hp2))
      · exact hbe
    have hseq := W.seq_valid
    rw [hls] at hseq
    let r₂ := e₂.2.2.2
    have he1 : e₁.2 = (pi, a, a0) := Prod.ext hp1 (Prod.ext ha1 h1r)
    have he2 : e₂.2 = (pj, b, r₂) := Prod.ext hp2 (Prod.ext hb2 rfl)
    rw [List.map_cons, List.map_cons, List.map_nil, he1, he2] at hseq
    have hseq' : validSeq O ((S ++ [(pi, a, a0)]) ++ [(pj, b, r₂)]) := by
      simpa [List.append_assoc] using hseq
    have h1' : validSeq O ((S ++ [(pi, a, a0)]) ++ [(pj, b, b00)]) := by
      simpa [List.append_assoc] using h1
    exact ⟨h1r, seq_deterministic O hseq' h1'⟩
  have hPair21 : ∀ e₁ e₂, W.linSteps = [e₁, e₂] → e₁.2.1 = pj → e₂.2.1 = pi →
      e₁.2.2.2 = b0 ∧ e₂.2.2.2 = a00 := by
    intro e₁ e₂ hls hp1 hp2
    have h1r := hPjFirst e₁ [e₂] hls hp1
    have hpr1 := hStepProp e₁ (hls ▸ List.mem_cons_self)
    have hpr2 := hStepProp e₂ (hls ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hb1 : e₁.2.2.1 = b := by
      rcases hpr1 with ⟨hpi, _⟩ | ⟨_, hbe, _⟩
      · exact False.elim (hne (hpi.symm.trans hp1))
      · exact hbe
    have ha2 : e₂.2.2.1 = a := by
      rcases hpr2 with ⟨_, hae, _⟩ | ⟨hpj, _⟩
      · exact hae
      · exact False.elim (hne (hp2.symm.trans hpj))
    have hseq := W.seq_valid
    rw [hls] at hseq
    let r₂ := e₂.2.2.2
    have he1 : e₁.2 = (pj, b, b0) := Prod.ext hp1 (Prod.ext hb1 h1r)
    have he2 : e₂.2 = (pi, a, r₂) := Prod.ext hp2 (Prod.ext ha2 rfl)
    rw [List.map_cons, List.map_cons, List.map_nil, he1, he2] at hseq
    have hseq' : validSeq O ((S ++ [(pj, b, b0)]) ++ [(pi, a, r₂)]) := by
      simpa [List.append_assoc] using hseq
    have h2' : validSeq O ((S ++ [(pj, b, b0)]) ++ [(pi, a, a00)]) := by
      simpa [List.append_assoc] using h2
    exact ⟨h1r, seq_deterministic O hseq' h2'⟩
  refine ⟨?_, ?_, ?_⟩
  · intro id u hu
    obtain ⟨v, hv⟩ := W.resp_mem id pi u hu
    rcases hCases with hNil | ⟨e₁, hOne⟩ | ⟨e₁, e₂, hTwo, hne12⟩
    · rw [hNil] at hv; simp at hv
    · rw [hOne] at hv
      have heq := List.mem_singleton.1 hv
      have hu1 := hPiFirst e₁ [] hOne (by rw [← heq])
      exact Or.inl (by rw [← heq] at hu1; exact hu1)
    · rw [hTwo] at hv
      rcases List.mem_cons.1 hv with heq | hv2
      · have hu1 := hPiFirst e₁ [e₂] hTwo (by rw [← heq])
        exact Or.inl (by rw [← heq] at hu1; exact hu1)
      · have heq := List.mem_singleton.1 hv2
        have hp2 : e₂.2.1 = pi := by rw [← heq]
        have hp1 : e₁.2.1 = pj := by
          rcases hStepProp e₁ (hTwo ▸ List.mem_cons_self) with ⟨hpi, _⟩ | ⟨hpj, _⟩
          · exact False.elim (hne12 (hpi.trans hp2.symm))
          · exact hpj
        have hpr1 := hStepProp e₁ (hTwo ▸ List.mem_cons_self)
        have hRq : C.regs .rq = some (inp 1) := by
          rcases hpr1 with ⟨hpi, _⟩ | ⟨_, _, hr⟩
          · exact False.elim (hne (hpi.symm.trans hp1))
          · exact hr
        have hp := hPair21 e₁ e₂ hTwo hp1 hp2
        exact Or.inr ⟨by rw [← heq] at hp; exact hp.2, hRq⟩
  · intro id w hw
    obtain ⟨v, hv⟩ := W.resp_mem id pj w hw
    rcases hCases with hNil | ⟨e₁, hOne⟩ | ⟨e₁, e₂, hTwo, hne12⟩
    · rw [hNil] at hv; simp at hv
    · rw [hOne] at hv
      have heq := List.mem_singleton.1 hv
      have hw1 := hPjFirst e₁ [] hOne (by rw [← heq])
      exact Or.inl (by rw [← heq] at hw1; exact hw1)
    · rw [hTwo] at hv
      rcases List.mem_cons.1 hv with heq | hv2
      · have hw1 := hPjFirst e₁ [e₂] hTwo (by rw [← heq])
        exact Or.inl (by rw [← heq] at hw1; exact hw1)
      · have heq := List.mem_singleton.1 hv2
        have hp2 : e₂.2.1 = pj := by rw [← heq]
        have hp1 : e₁.2.1 = pi := by
          rcases hStepProp e₁ (hTwo ▸ List.mem_cons_self) with ⟨hpi, _⟩ | ⟨hpj, _⟩
          · exact hpi
          · exact False.elim (hne12 (hpj.trans hp2.symm))
        have hpr1 := hStepProp e₁ (hTwo ▸ List.mem_cons_self)
        have hRp : C.regs .rp = some (inp 0) := by
          rcases hpr1 with ⟨_, _, hr⟩ | ⟨hpj, _⟩
          · exact hr
          · exact False.elim (hne (hp1.symm.trans hpj))
        have hp := hPair12 e₁ e₂ hTwo hp1 hp2
        exact Or.inr ⟨by rw [← heq] at hp; exact hp.2, hRp⟩
  · intro idp u idq w hup hwq
    obtain ⟨vp, hvp⟩ := W.resp_mem idp pi u hup
    obtain ⟨vq, hvq⟩ := W.resp_mem idq pj w hwq
    rcases hCases with hNil | ⟨e₁, hOne⟩ | ⟨e₁, e₂, hTwo, hne12⟩
    · rw [hNil] at hvp; simp at hvp
    · rw [hOne] at hvp hvq
      have h1' := List.mem_singleton.1 hvp
      have h2' := List.mem_singleton.1 hvq
      exact False.elim (hne (by rw [← h1'] at h2'; exact (congrArg (·.2.1) h2').symm))
    · rw [hTwo] at hvp hvq
      rcases List.mem_cons.1 hvp with hp1 | hp2 <;>
        rcases List.mem_cons.1 hvq with hq1 | hq2
      · exact False.elim (hne (by rw [← hp1] at hq1; exact (congrArg (·.2.1) hq1).symm))
      · have hq2' := List.mem_singleton.1 hq2
        have hpair := hPair12 e₁ e₂ hTwo (by rw [← hp1]) (by rw [← hq2'])
        exact Or.inl ⟨by rw [← hp1] at hpair; exact hpair.1,
          by rw [← hq2'] at hpair; exact hpair.2⟩
      · have hp2' := List.mem_singleton.1 hp2
        have hpair := hPair21 e₁ e₂ hTwo (by rw [← hq1]) (by rw [← hp2'])
        exact Or.inr ⟨by rw [← hp2'] at hpair; exact hpair.2,
          by rw [← hq1] at hpair; exact hpair.1⟩
      · have hp2' := List.mem_singleton.1 hp2
        have hq2' := List.mem_singleton.1 hq2
        exact False.elim (hne (by rw [← hp2'] at hq2'; exact (congrArg (·.2.1) hq2').symm))

private theorem twoOpInv_of_reachable {n : ℕ} {V : Type} [DecidableEq V]
    {O : PortedSpec n V} {S : SeqExec n V} (hS : validSeq O S)
    {pi pj : Fin n} (hne : pi ≠ pj) {a a0 a00 b b0 b00 : V} (ha : a0 ≠ a00) (hb : b0 ≠ b00)
    (h1 : validSeq O (S ++ [(pi, a, a0), (pj, b, b00)]))
    (h2 : validSeq O (S ++ [(pj, b, b0), (pi, a, a00)]))
    {inp : Fin 2 → V} {C : TwoProcObjConfig (twoOpConsensusProto pi pj a a0 b b0)}
    (hC : (twoOpConsensusProto pi pj a a0 b b0).ReachableAdm O S inp C) :
    TwoOpInv pi pj a a0 b b0 inp C := by
  induction hC with
  | init =>
    refine ⟨?_, ?_, fun _ _ _ h => by simp [TwoProcObjProto.initConfig] at h,
      fun _ _ _ _ h => by simp [TwoProcObjProto.initConfig] at h,
      fun _ _ _ _ h => by simp [TwoProcObjProto.initConfig] at h⟩
    · simp [TwoProcObjProto.initConfig, twoOpConsensusProto]
    · simp [TwoProcObjProto.initConfig, twoOpConsensusProto]
  | @step C e hRC hen ih =>
    have hReachInv := (twoOpConsensusProto pi pj a a0 b b0).reachableAdm_invariants O hS inp hRC
    rcases e with ⟨pid, respOpt⟩
    by_cases hpid : pid = 0
    · subst hpid
      cases hs0 : C.procState 0 with
      | decided w =>
        have hStepEq : (twoOpConsensusProto pi pj a a0 b b0).step C (0, respOpt) = C := by
          simp only [TwoProcObjProto.step, twoOpConsensusProto, twoOpDecided, hs0]; rfl
        rw [hStepEq]; exact ih
      | qWrite _ | qInv _ | qWait _ | qReadOwn _ | qReadOther _ =>
        have hp := ih.pPhase; simp only [hs0] at hp
      | pWrite vp =>
        have hp := ih.pPhase; simp only [hs0] at hp
        rcases hp with ⟨rfl, hRp, hP0, hNoInv, hNoResp⟩
        simp only [TwoProcObjProto.StepEnabled, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs0] at hen
        subst hen
        let C' := (twoOpConsensusProto pi pj a a0 b b0).step C (0, none)
        have hFields : C'.procState 0 = .pInv (inp 0) ∧ C'.procState 1 = C.procState 1 ∧
            C'.regs .rp = some (inp 0) ∧ C'.regs .rq = C.regs .rq ∧
            C'.pending = C.pending ∧ C'.hist = C.hist := by
          simp only [C', TwoProcObjProto.step, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
            twoOpStepFn, hs0]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            Function.update_self _ _ _, Function.update_of_ne (by rintro ⟨⟩) _ _,
            trivial, trivial⟩
        rcases hFields with ⟨hSt0, hSt1, hRp', hRq', hPend, hHist⟩
        change TwoOpInv pi pj a a0 b b0 inp C'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hSt0, hRp', hPend, hHist]; exact ⟨rfl, rfl, hP0, hNoInv, hNoResp⟩
        · have hq := ih.qPhase
          rw [hSt1, hRq', hPend, hHist]
          cases hs1 : C.procState 1 <;> simp only [hs1] at hq ⊢ <;> exact hq
        · intro id pt v hm
          rw [hHist] at hm
          rcases ih.invIn id pt v hm with ⟨rfl, rfl, hRpOld⟩ | ⟨rfl, rfl, hRqOld⟩
          · exact Or.inl ⟨rfl, rfl, hRp'⟩
          · exact Or.inr ⟨rfl, rfl, hRq'.trans hRqOld⟩
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂; rw [hHist] at hm₁ hm₂; exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂; rw [hHist] at hm₁ hm₂; exact ih.uniqPj id₁ id₂ v₁ v₂ hm₁ hm₂
      | pInv vp =>
        have hp := ih.pPhase; simp only [hs0] at hp
        rcases hp with ⟨rfl, hRp, hP0, hNoInv, hNoResp⟩
        simp only [TwoProcObjProto.StepEnabled, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs0] at hen
        rcases hen with ⟨rfl, _, _⟩
        let C' := (twoOpConsensusProto pi pj a a0 b b0).step C (0, none)
        have hFields : C'.procState 0 = .pWait (inp 0) ∧ C'.procState 1 = C.procState 1 ∧
            C'.regs = C.regs ∧ C'.pending 0 = some (C.nextId, pi, a) ∧
            C'.pending 1 = C.pending 1 ∧ C'.hist = C.hist ++ [.inv C.nextId pi a] := by
          simp only [C', TwoProcObjProto.step, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
            twoOpStepFn, hs0]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, Function.update_self _ _ _, Function.update_of_ne (by decide) _ _, trivial⟩
        rcases hFields with ⟨hSt0, hSt1, hRegs, hPend0, hPend1, hHist⟩
        change TwoOpInv pi pj a a0 b b0 inp C'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hSt0, hRegs]
          refine ⟨rfl, hRp, ⟨C.nextId, hPend0, ?_⟩, fun id u hm => ?_⟩
          · rw [hHist]; exact List.mem_append_right _ List.mem_cons_self
          · rw [hHist] at hm
            rcases List.mem_append.1 hm with hm | hm
            · exact hNoResp id u hm
            · simp at hm
        · have hq := ih.qPhase
          rw [hSt1, hRegs, hPend1]
          cases hs1 : C.procState 1 <;> simp only [hs1] at hq ⊢
          case qWrite => exact ⟨hq.1, hq.2.1, hq.2.2.1, fun id v hm => by
            rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
            · exact hq.2.2.2.1 id v hm
            · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm; exact hne hm.2.1.symm,
            fun id u hm => by rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
                              · exact hq.2.2.2.2 id u hm
                              · simp at hm⟩
          case qInv => exact ⟨hq.1, hq.2.1, hq.2.2.1, fun id v hm => by
            rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
            · exact hq.2.2.2.1 id v hm
            · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm; exact hne hm.2.1.symm,
            fun id u hm => by rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
                              · exact hq.2.2.2.2 id u hm
                              · simp at hm⟩
          case qWait => exact ⟨hq.1, hq.2.1, ⟨hq.2.2.1.choose, hq.2.2.1.choose_spec.1,
            by rw [hHist]; exact List.mem_append_left _ hq.2.2.1.choose_spec.2⟩,
            fun id u hm => by rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
                              · exact hq.2.2.2 id u hm
                              · simp at hm⟩
          case qReadOwn => exact ⟨hq.1, hq.2.1, hq.2.2.1,
            ⟨hq.2.2.2.choose, by rw [hHist]; exact List.mem_append_left _ hq.2.2.2.choose_spec⟩⟩
          case qReadOther => exact ⟨hq.1, hq.2.1, hq.2.2.1,
            ⟨hq.2.2.2.choose, hq.2.2.2.choose_spec.choose,
              by rw [hHist]; exact List.mem_append_left _ hq.2.2.2.choose_spec.choose_spec.1,
              hq.2.2.2.choose_spec.choose_spec.2⟩⟩
          case decided =>
            rcases hq.2.2 with ⟨hw, id, hm⟩ | ⟨hw, id, u, hm, hne'⟩
            · exact ⟨hq.1, hq.2.1, Or.inl ⟨hw, id, by rw [hHist]; exact List.mem_append_left _ hm⟩⟩
            · exact ⟨hq.1, hq.2.1, Or.inr ⟨hw, id, u,
                by rw [hHist]; exact List.mem_append_left _ hm, hne'⟩⟩
        · intro id pt v hm
          rw [hHist] at hm
          rcases List.mem_append.1 hm with hm | hm
          · rw [hRegs]; exact ih.invIn id pt v hm
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
            rcases hm with ⟨_, rfl, rfl⟩
            exact Or.inl ⟨rfl, rfl, hRegs ▸ hRp⟩
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂
          rw [hHist] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
          · exact False.elim (hNoInv id₁ v₁ hm₁)
          · exact False.elim (hNoInv id₂ v₂ hm₂)
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁ hm₂
            exact hm₁.1.trans hm₂.1.symm
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂
          rw [hHist] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPj id₁ id₂ v₁ v₂ hm₁ hm₂
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₂
            exact False.elim (hne hm₂.2.1.symm)
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁
            exact False.elim (hne hm₁.2.1.symm)
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁
            exact False.elim (hne hm₁.2.1.symm)
      | pWait vp =>
        have hp := ih.pPhase; simp only [hs0] at hp
        rcases hp with ⟨rfl, hRp, ⟨id0, hPend0C, hInv0C⟩, hNoResp⟩
        simp only [TwoProcObjProto.StepEnabled, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs0] at hen
        rcases hen with ⟨⟨id', pt', v', u, hPendEq, rfl⟩, ⟨W'⟩⟩
        rw [hPend0C] at hPendEq
        injection hPendEq with hEq
        have hid' : id' = id0 := (congrArg Prod.fst hEq).symm
        have hpt' : pt' = pi := (congrArg (fun x => x.2.1) hEq).symm
        subst id'; subst pt'
        let C' := (twoOpConsensusProto pi pj a a0 b b0).step C (0, some u)
        have hFields : C'.procState 0 = (if u = a0 then .pReadOwn (inp 0) else .pReadOther (inp 0)) ∧
            C'.procState 1 = C.procState 1 ∧ C'.regs = C.regs ∧ C'.pending 0 = none ∧
            C'.pending 1 = C.pending 1 ∧ C'.hist = C.hist ++ [.resp id0 pi u] := by
          simp only [C', TwoProcObjProto.step, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
            twoOpStepFn, hs0, hPend0C]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, Function.update_self _ _ _, Function.update_of_ne (by decide) _ _, trivial⟩
        rcases hFields with ⟨hSt0, hSt1, hRegs, hPend0, hPend1, hHist⟩
        change TwoOpInv pi pj a a0 b b0 inp C'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · by_cases hua : u = a0
          · subst hua
            have hSt0' : C'.procState 0 = .pReadOwn (inp 0) := hSt0.trans (ite_eq_left rfl)
            rw [hSt0', hRegs, hPend0]
            refine ⟨rfl, hRp, rfl, id0, ?_⟩
            rw [hHist]; exact List.mem_append_right _ List.mem_cons_self
          · have hSt0' : C'.procState 0 = .pReadOther (inp 0) := hSt0.trans (ite_eq_right hua)
            rw [hSt0', hRegs, hPend0]
            refine ⟨rfl, hRp, rfl, id0, u, ?_, hua⟩
            rw [hHist]; exact List.mem_append_right _ List.mem_cons_self
        · have hq := ih.qPhase
          rw [hSt1, hRegs, hPend1]
          cases hs1 : C.procState 1 <;> simp only [hs1] at hq ⊢
          case qWrite => exact ⟨hq.1, hq.2.1, hq.2.2.1, fun id v hm => by
            rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
            · exact hq.2.2.2.1 id v hm
            · simp at hm,
            fun id w hm => by rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
                              · exact hq.2.2.2.2 id w hm
                              · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
                                exact hne hm.2.1.symm⟩
          case qInv => exact ⟨hq.1, hq.2.1, hq.2.2.1, fun id v hm => by
            rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
            · exact hq.2.2.2.1 id v hm
            · simp at hm,
            fun id w hm => by rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
                              · exact hq.2.2.2.2 id w hm
                              · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
                                exact hne hm.2.1.symm⟩
          case qWait => exact ⟨hq.1, hq.2.1, ⟨hq.2.2.1.choose, hq.2.2.1.choose_spec.1,
            by rw [hHist]; exact List.mem_append_left _ hq.2.2.1.choose_spec.2⟩,
            fun id w hm => by rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
                              · exact hq.2.2.2 id w hm
                              · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
                                exact hne hm.2.1.symm⟩
          case qReadOwn => exact ⟨hq.1, hq.2.1, hq.2.2.1,
            ⟨hq.2.2.2.choose, by rw [hHist]; exact List.mem_append_left _ hq.2.2.2.choose_spec⟩⟩
          case qReadOther => exact ⟨hq.1, hq.2.1, hq.2.2.1,
            ⟨hq.2.2.2.choose, hq.2.2.2.choose_spec.choose,
              by rw [hHist]; exact List.mem_append_left _ hq.2.2.2.choose_spec.choose_spec.1,
              hq.2.2.2.choose_spec.choose_spec.2⟩⟩
          case decided =>
            rcases hq.2.2 with ⟨hw, id, hm⟩ | ⟨hw, id, w, hm, hne'⟩
            · exact ⟨hq.1, hq.2.1, Or.inl ⟨hw, id, by rw [hHist]; exact List.mem_append_left _ hm⟩⟩
            · exact ⟨hq.1, hq.2.1, Or.inr ⟨hw, id, w,
                by rw [hHist]; exact List.mem_append_left _ hm, hne'⟩⟩
        · intro id pt v hm
          rw [hHist] at hm
          rcases List.mem_append.1 hm with hm | hm
          · rw [hRegs]; exact ih.invIn id pt v hm
          · simp at hm
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂
          rw [hHist] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
          · simp at hm₂
          · simp at hm₁
          · simp at hm₁
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂
          rw [hHist] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPj id₁ id₂ v₁ v₂ hm₁ hm₂
          · simp at hm₂
          · simp at hm₁
          · simp at hm₁
      | pReadOwn vp =>
        have hp := ih.pPhase; simp only [hs0] at hp
        rcases hp with ⟨rfl, hRp, hP0, ⟨id, hm⟩⟩
        simp only [TwoProcObjProto.StepEnabled, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs0] at hen
        subst hen
        let C' := (twoOpConsensusProto pi pj a a0 b b0).step C (0, none)
        have hFields : C'.procState 0 = .decided (inp 0) ∧ C'.procState 1 = C.procState 1 ∧
            C'.regs = C.regs ∧ C'.pending = C.pending ∧ C'.hist = C.hist := by
          simp only [C', TwoProcObjProto.step, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
            twoOpStepFn, hs0, hRp]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, trivial, trivial⟩
        rcases hFields with ⟨hSt0, hSt1, hRegs, hPend, hHist⟩
        change TwoOpInv pi pj a a0 b b0 inp C'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hSt0, hRegs, hPend, hHist]
          exact ⟨hRp, hP0, Or.inl ⟨rfl, id, hm⟩⟩
        · have hq := ih.qPhase
          rw [hSt1, hRegs, hPend, hHist]
          cases hs1 : C.procState 1 <;> simp only [hs1] at hq ⊢ <;> exact hq
        · rw [hRegs, hHist]; exact ih.invIn
        · rw [hHist]; exact ih.uniqPi
        · rw [hHist]; exact ih.uniqPj
      | pReadOther vp =>
        have hp := ih.pPhase; simp only [hs0] at hp
        rcases hp with ⟨rfl, hRp, hP0, ⟨id, u, hm, hua⟩⟩
        simp only [TwoProcObjProto.StepEnabled, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs0] at hen
        subst hen
        obtain ⟨W⟩ := hReachInv.1
        have hCl := twoOp_lin_classify hne ha hb h1 h2 ih W
        rcases hCl.1 id u hm with rfl | ⟨rfl, hRq⟩
        · exact False.elim (hua rfl)
        · let C' := (twoOpConsensusProto pi pj a a0 b b0).step C (0, none)
          have hFields : C'.procState 0 = .decided (inp 1) ∧ C'.procState 1 = C.procState 1 ∧
              C'.regs = C.regs ∧ C'.pending = C.pending ∧ C'.hist = C.hist := by
            simp only [C', TwoProcObjProto.step, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
              twoOpStepFn, hs0, hRq]
            exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
              trivial, trivial, trivial⟩
          rcases hFields with ⟨hSt0, hSt1, hRegs, hPend, hHist⟩
          change TwoOpInv pi pj a a0 b b0 inp C'
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hSt0, hRegs, hPend, hHist]
            exact ⟨hRp, hP0, Or.inr ⟨rfl, id, u, hm, hua⟩⟩
          · have hq := ih.qPhase
            rw [hSt1, hRegs, hPend, hHist]
            cases hs1 : C.procState 1 <;> simp only [hs1] at hq ⊢ <;> exact hq
          · rw [hRegs, hHist]; exact ih.invIn
          · rw [hHist]; exact ih.uniqPi
          · rw [hHist]; exact ih.uniqPj
    · have hpid1 : pid = 1 := Fin.ext (by omega)
      subst hpid1
      cases hs1 : C.procState 1 with
      | decided w =>
        have hStepEq : (twoOpConsensusProto pi pj a a0 b b0).step C (1, respOpt) = C := by
          simp only [TwoProcObjProto.step, twoOpConsensusProto, twoOpDecided, hs1]; rfl
        rw [hStepEq]; exact ih
      | pWrite _ | pInv _ | pWait _ | pReadOwn _ | pReadOther _ =>
        have hq := ih.qPhase; simp only [hs1] at hq
      | qWrite vq =>
        have hq := ih.qPhase; simp only [hs1] at hq
        rcases hq with ⟨rfl, hRq, hP1, hNoInv, hNoResp⟩
        simp only [TwoProcObjProto.StepEnabled, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs1] at hen
        subst hen
        let C' := (twoOpConsensusProto pi pj a a0 b b0).step C (1, none)
        have hFields : C'.procState 1 = .qInv (inp 1) ∧ C'.procState 0 = C.procState 0 ∧
            C'.regs .rq = some (inp 1) ∧ C'.regs .rp = C.regs .rp ∧
            C'.pending = C.pending ∧ C'.hist = C.hist := by
          simp only [C', TwoProcObjProto.step, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
            twoOpStepFn, hs1]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            Function.update_self _ _ _, Function.update_of_ne (by rintro ⟨⟩) _ _,
            trivial, trivial⟩
        rcases hFields with ⟨hSt1, hSt0, hRq', hRp', hPend, hHist⟩
        change TwoOpInv pi pj a a0 b b0 inp C'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have hp := ih.pPhase
          rw [hSt0, hRp', hPend, hHist]
          cases hs0 : C.procState 0 <;> simp only [hs0] at hp ⊢ <;> exact hp
        · rw [hSt1, hRq', hPend, hHist]; exact ⟨rfl, rfl, hP1, hNoInv, hNoResp⟩
        · intro id pt v hm
          rw [hHist] at hm
          rcases ih.invIn id pt v hm with ⟨rfl, rfl, hRpOld⟩ | ⟨rfl, rfl, hRqOld⟩
          · exact Or.inl ⟨rfl, rfl, hRp'.trans hRpOld⟩
          · exact Or.inr ⟨rfl, rfl, hRq'⟩
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂; rw [hHist] at hm₁ hm₂; exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂; rw [hHist] at hm₁ hm₂; exact ih.uniqPj id₁ id₂ v₁ v₂ hm₁ hm₂
      | qInv vq =>
        have hq := ih.qPhase; simp only [hs1] at hq
        rcases hq with ⟨rfl, hRq, hP1, hNoInv, hNoResp⟩
        simp only [TwoProcObjProto.StepEnabled, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs1] at hen
        rcases hen with ⟨rfl, _, _⟩
        let C' := (twoOpConsensusProto pi pj a a0 b b0).step C (1, none)
        have hFields : C'.procState 1 = .qWait (inp 1) ∧ C'.procState 0 = C.procState 0 ∧
            C'.regs = C.regs ∧ C'.pending 1 = some (C.nextId, pj, b) ∧
            C'.pending 0 = C.pending 0 ∧ C'.hist = C.hist ++ [.inv C.nextId pj b] := by
          simp only [C', TwoProcObjProto.step, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
            twoOpStepFn, hs1]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, Function.update_self _ _ _, Function.update_of_ne (by decide) _ _, trivial⟩
        rcases hFields with ⟨hSt1, hSt0, hRegs, hPend1, hPend0, hHist⟩
        change TwoOpInv pi pj a a0 b b0 inp C'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have hp := ih.pPhase
          rw [hSt0, hRegs, hPend0]
          cases hs0 : C.procState 0 <;> simp only [hs0] at hp ⊢
          case pWrite => exact ⟨hp.1, hp.2.1, hp.2.2.1, fun id v hm => by
            rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
            · exact hp.2.2.2.1 id v hm
            · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm; exact hne hm.2.1,
            fun id u hm => by rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
                              · exact hp.2.2.2.2 id u hm
                              · simp at hm⟩
          case pInv => exact ⟨hp.1, hp.2.1, hp.2.2.1, fun id v hm => by
            rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
            · exact hp.2.2.2.1 id v hm
            · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm; exact hne hm.2.1,
            fun id u hm => by rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
                              · exact hp.2.2.2.2 id u hm
                              · simp at hm⟩
          case pWait => exact ⟨hp.1, hp.2.1, ⟨hp.2.2.1.choose, hp.2.2.1.choose_spec.1,
            by rw [hHist]; exact List.mem_append_left _ hp.2.2.1.choose_spec.2⟩,
            fun id u hm => by rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
                              · exact hp.2.2.2 id u hm
                              · simp at hm⟩
          case pReadOwn => exact ⟨hp.1, hp.2.1, hp.2.2.1,
            ⟨hp.2.2.2.choose, by rw [hHist]; exact List.mem_append_left _ hp.2.2.2.choose_spec⟩⟩
          case pReadOther => exact ⟨hp.1, hp.2.1, hp.2.2.1,
            ⟨hp.2.2.2.choose, hp.2.2.2.choose_spec.choose,
              by rw [hHist]; exact List.mem_append_left _ hp.2.2.2.choose_spec.choose_spec.1,
              hp.2.2.2.choose_spec.choose_spec.2⟩⟩
          case decided =>
            rcases hp.2.2 with ⟨hw, id, hm⟩ | ⟨hw, id, u, hm, hne'⟩
            · exact ⟨hp.1, hp.2.1, Or.inl ⟨hw, id, by rw [hHist]; exact List.mem_append_left _ hm⟩⟩
            · exact ⟨hp.1, hp.2.1, Or.inr ⟨hw, id, u,
                by rw [hHist]; exact List.mem_append_left _ hm, hne'⟩⟩
        · rw [hSt1, hRegs]
          refine ⟨rfl, hRq, ⟨C.nextId, hPend1, ?_⟩, fun id u hm => ?_⟩
          · rw [hHist]; exact List.mem_append_right _ List.mem_cons_self
          · rw [hHist] at hm
            rcases List.mem_append.1 hm with hm | hm
            · exact hNoResp id u hm
            · simp at hm
        · intro id pt v hm
          rw [hHist] at hm
          rcases List.mem_append.1 hm with hm | hm
          · rw [hRegs]; exact ih.invIn id pt v hm
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
            rcases hm with ⟨_, rfl, rfl⟩
            exact Or.inr ⟨rfl, rfl, hRegs ▸ hRq⟩
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂
          rw [hHist] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₂
            exact False.elim (hne hm₂.2.1)
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁
            exact False.elim (hne hm₁.2.1)
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁
            exact False.elim (hne hm₁.2.1)
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂
          rw [hHist] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPj id₁ id₂ v₁ v₂ hm₁ hm₂
          · exact False.elim (hNoInv id₁ v₁ hm₁)
          · exact False.elim (hNoInv id₂ v₂ hm₂)
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁ hm₂
            exact hm₁.1.trans hm₂.1.symm
      | qWait vq =>
        have hq := ih.qPhase; simp only [hs1] at hq
        rcases hq with ⟨rfl, hRq, ⟨id1, hPend1C, hInv1C⟩, hNoResp⟩
        simp only [TwoProcObjProto.StepEnabled, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs1] at hen
        rcases hen with ⟨⟨id', pt', v', w, hPendEq, rfl⟩, ⟨W'⟩⟩
        rw [hPend1C] at hPendEq
        injection hPendEq with hEq
        have hid' : id' = id1 := (congrArg Prod.fst hEq).symm
        have hpt' : pt' = pj := (congrArg (fun x => x.2.1) hEq).symm
        subst id'; subst pt'
        let C' := (twoOpConsensusProto pi pj a a0 b b0).step C (1, some w)
        have hFields : C'.procState 1 = (if w = b0 then .qReadOwn (inp 1) else .qReadOther (inp 1)) ∧
            C'.procState 0 = C.procState 0 ∧ C'.regs = C.regs ∧ C'.pending 1 = none ∧
            C'.pending 0 = C.pending 0 ∧ C'.hist = C.hist ++ [.resp id1 pj w] := by
          simp only [C', TwoProcObjProto.step, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
            twoOpStepFn, hs1, hPend1C]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, Function.update_self _ _ _, Function.update_of_ne (by decide) _ _, trivial⟩
        rcases hFields with ⟨hSt1, hSt0, hRegs, hPend1, hPend0, hHist⟩
        change TwoOpInv pi pj a a0 b b0 inp C'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have hp := ih.pPhase
          rw [hSt0, hRegs, hPend0]
          cases hs0 : C.procState 0 <;> simp only [hs0] at hp ⊢
          case pWrite => exact ⟨hp.1, hp.2.1, hp.2.2.1, fun id v hm => by
            rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
            · exact hp.2.2.2.1 id v hm
            · simp at hm,
            fun id u hm => by rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
                              · exact hp.2.2.2.2 id u hm
                              · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
                                exact hne hm.2.1⟩
          case pInv => exact ⟨hp.1, hp.2.1, hp.2.2.1, fun id v hm => by
            rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
            · exact hp.2.2.2.1 id v hm
            · simp at hm,
            fun id u hm => by rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
                              · exact hp.2.2.2.2 id u hm
                              · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
                                exact hne hm.2.1⟩
          case pWait => exact ⟨hp.1, hp.2.1, ⟨hp.2.2.1.choose, hp.2.2.1.choose_spec.1,
            by rw [hHist]; exact List.mem_append_left _ hp.2.2.1.choose_spec.2⟩,
            fun id u hm => by rw [hHist] at hm; rcases List.mem_append.1 hm with hm | hm
                              · exact hp.2.2.2 id u hm
                              · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
                                exact hne hm.2.1⟩
          case pReadOwn => exact ⟨hp.1, hp.2.1, hp.2.2.1,
            ⟨hp.2.2.2.choose, by rw [hHist]; exact List.mem_append_left _ hp.2.2.2.choose_spec⟩⟩
          case pReadOther => exact ⟨hp.1, hp.2.1, hp.2.2.1,
            ⟨hp.2.2.2.choose, hp.2.2.2.choose_spec.choose,
              by rw [hHist]; exact List.mem_append_left _ hp.2.2.2.choose_spec.choose_spec.1,
              hp.2.2.2.choose_spec.choose_spec.2⟩⟩
          case decided =>
            rcases hp.2.2 with ⟨hw, id, hm⟩ | ⟨hw, id, u, hm, hne'⟩
            · exact ⟨hp.1, hp.2.1, Or.inl ⟨hw, id, by rw [hHist]; exact List.mem_append_left _ hm⟩⟩
            · exact ⟨hp.1, hp.2.1, Or.inr ⟨hw, id, u,
                by rw [hHist]; exact List.mem_append_left _ hm, hne'⟩⟩
        · by_cases hwb : w = b0
          · subst hwb
            have hSt1' : C'.procState 1 = .qReadOwn (inp 1) := hSt1.trans (ite_eq_left rfl)
            rw [hSt1', hRegs, hPend1]
            refine ⟨rfl, hRq, rfl, id1, ?_⟩
            rw [hHist]; exact List.mem_append_right _ List.mem_cons_self
          · have hSt1' : C'.procState 1 = .qReadOther (inp 1) := hSt1.trans (ite_eq_right hwb)
            rw [hSt1', hRegs, hPend1]
            refine ⟨rfl, hRq, rfl, id1, w, ?_, hwb⟩
            rw [hHist]; exact List.mem_append_right _ List.mem_cons_self
        · intro id pt v hm
          rw [hHist] at hm
          rcases List.mem_append.1 hm with hm | hm
          · rw [hRegs]; exact ih.invIn id pt v hm
          · simp at hm
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂
          rw [hHist] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPi id₁ id₂ v₁ v₂ hm₁ hm₂
          · simp at hm₂
          · simp at hm₁
          · simp at hm₁
        · intro id₁ id₂ v₁ v₂ hm₁ hm₂
          rw [hHist] at hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
            rcases List.mem_append.1 hm₂ with hm₂ | hm₂
          · exact ih.uniqPj id₁ id₂ v₁ v₂ hm₁ hm₂
          · simp at hm₂
          · simp at hm₁
          · simp at hm₁
      | qReadOwn vq =>
        have hq := ih.qPhase; simp only [hs1] at hq
        rcases hq with ⟨rfl, hRq, hP1, ⟨id, hm⟩⟩
        simp only [TwoProcObjProto.StepEnabled, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs1] at hen
        subst hen
        let C' := (twoOpConsensusProto pi pj a a0 b b0).step C (1, none)
        have hFields : C'.procState 1 = .decided (inp 1) ∧ C'.procState 0 = C.procState 0 ∧
            C'.regs = C.regs ∧ C'.pending = C.pending ∧ C'.hist = C.hist := by
          simp only [C', TwoProcObjProto.step, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
            twoOpStepFn, hs1, hRq]
          exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
            trivial, trivial, trivial⟩
        rcases hFields with ⟨hSt1, hSt0, hRegs, hPend, hHist⟩
        change TwoOpInv pi pj a a0 b b0 inp C'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have hp := ih.pPhase
          rw [hSt0, hRegs, hPend, hHist]
          cases hs0 : C.procState 0 <;> simp only [hs0] at hp ⊢ <;> exact hp
        · rw [hSt1, hRegs, hPend, hHist]
          exact ⟨hRq, hP1, Or.inl ⟨rfl, id, hm⟩⟩
        · rw [hRegs, hHist]; exact ih.invIn
        · rw [hHist]; exact ih.uniqPi
        · rw [hHist]; exact ih.uniqPj
      | qReadOther vq =>
        have hq := ih.qPhase; simp only [hs1] at hq
        rcases hq with ⟨rfl, hRq, hP1, ⟨id, w, hm, hwb⟩⟩
        simp only [TwoProcObjProto.StepEnabled, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs1] at hen
        subst hen
        obtain ⟨W⟩ := hReachInv.1
        have hCl := twoOp_lin_classify hne ha hb h1 h2 ih W
        rcases hCl.2.1 id w hm with rfl | ⟨rfl, hRp⟩
        · exact False.elim (hwb rfl)
        · let C' := (twoOpConsensusProto pi pj a a0 b b0).step C (1, none)
          have hFields : C'.procState 1 = .decided (inp 0) ∧ C'.procState 0 = C.procState 0 ∧
              C'.regs = C.regs ∧ C'.pending = C.pending ∧ C'.hist = C.hist := by
            simp only [C', TwoProcObjProto.step, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
              twoOpStepFn, hs1, hRp]
            exact ⟨Function.update_self _ _ _, Function.update_of_ne (by decide) _ _,
              trivial, trivial, trivial⟩
          rcases hFields with ⟨hSt1, hSt0, hRegs, hPend, hHist⟩
          change TwoOpInv pi pj a a0 b b0 inp C'
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · have hp := ih.pPhase
            rw [hSt0, hRegs, hPend, hHist]
            cases hs0 : C.procState 0 <;> simp only [hs0] at hp ⊢ <;> exact hp
          · rw [hSt1, hRegs, hPend, hHist]
            exact ⟨hRq, hP1, Or.inr ⟨rfl, id, w, hm, hwb⟩⟩
          · rw [hRegs, hHist]; exact ih.invIn
          · rw [hHist]; exact ih.uniqPi
          · rw [hHist]; exact ih.uniqPj

/-- **Shared Two-Operation Consensus Theorem (`Lemma 14` & `Lemma 27`):**
Given a valid sequential prefix `S` of `O`, distinct ports `pi ≠ pj`, and notice-order witnessing
extensions `S (pi, a, a0) (pj, b, b00) ∈ O` and `S (pj, b, b0) (pi, a, a00) ∈ O` with `a0 ≠ a00`
and `b0 ≠ b00`, `twoOpConsensusProto` solves 2-consensus using `(O, S)`. -/
theorem twoOpConsensusProto_solves_2consensus {n : ℕ} {V : Type} [DecidableEq V]
    (O : PortedSpec n V) {S : SeqExec n V} (hS : validSeq O S)
    {pi pj : Fin n} (hne : pi ≠ pj) {a a0 a00 b b0 b00 : V} (ha : a0 ≠ a00) (hb : b0 ≠ b00)
    (h1 : validSeq O (S ++ [(pi, a, a0), (pj, b, b00)]))
    (h2 : validSeq O (S ++ [(pj, b, b0), (pi, a, a00)])) :
    (twoOpConsensusProto pi pj a a0 b b0).Solves2Consensus O S := by
  let P := twoOpConsensusProto pi pj a a0 b b0
  refine ⟨?_, ?_, ?_⟩
  · intro inp C p q u v hC hdu hdv
    have hInv := twoOpInv_of_reachable hS hne ha hb h1 h2 hC
    obtain ⟨W⟩ := (P.reachableAdm_invariants O hS inp hC).1
    have hCl := twoOp_lin_classify hne ha hb h1 h2 hInv W
    have hDecP : ∀ w, P.decided (C.procState 0) = some w →
        (w = inp 0 ∧ ∃ id, .resp id pi a0 ∈ C.hist) ∨
        (w = inp 1 ∧ ∃ id u, .resp id pi u ∈ C.hist ∧ u ≠ a0) := by
      intro w hw
      have hp := hInv.pPhase
      cases hs : C.procState 0 <;> rw [hs] at hw <;>
        try (change (none : Option V) = some w at hw; cases hw)
      injection hw with hw'; subst hw'
      simp only [hs] at hp
      exact hp.2.2
    have hDecQ : ∀ w, P.decided (C.procState 1) = some w →
        (w = inp 1 ∧ ∃ id, .resp id pj b0 ∈ C.hist) ∨
        (w = inp 0 ∧ ∃ id u, .resp id pj u ∈ C.hist ∧ u ≠ b0) := by
      intro w hw
      have hq := hInv.qPhase
      cases hs : C.procState 1 <;> rw [hs] at hw <;>
        try (change (none : Option V) = some w at hw; cases hw)
      injection hw with hw'; subst hw'
      simp only [hs] at hq
      exact hq.2.2
    by_cases hp0 : p = 0 <;> by_cases hq0 : q = 0
    · subst hp0; subst hq0; rw [hdu] at hdv; injection hdv
    · subst hp0
      have hq1 : q = 1 := Fin.ext (by omega)
      subst hq1
      rcases hDecP u hdu with ⟨rfl, idp, hmp⟩ | ⟨rfl, idp, up, hmp, hup⟩ <;>
        rcases hDecQ v hdv with ⟨rfl, idq, hmq⟩ | ⟨rfl, idq, wq, hmq, hwq⟩
      · rcases hCl.2.2 idp a0 idq b0 hmp hmq with ⟨_, hbad⟩ | ⟨hbad, _⟩
        · exact False.elim (hb hbad)
        · exact False.elim (ha hbad)
      · rfl
      · rfl
      · rcases hCl.2.2 idp up idq wq hmp hmq with ⟨hbad, _⟩ | ⟨_, hbad⟩
        · exact False.elim (hup hbad)
        · exact False.elim (hwq hbad)
    · have hp1 : p = 1 := Fin.ext (by omega)
      subst hp1; subst hq0
      rcases hDecP v hdv with ⟨rfl, idp, hmp⟩ | ⟨rfl, idp, up, hmp, hup⟩ <;>
        rcases hDecQ u hdu with ⟨rfl, idq, hmq⟩ | ⟨rfl, idq, wq, hmq, hwq⟩
      · rcases hCl.2.2 idp a0 idq b0 hmp hmq with ⟨_, hbad⟩ | ⟨hbad, _⟩
        · exact False.elim (hb hbad)
        · exact False.elim (ha hbad)
      · rfl
      · rfl
      · rcases hCl.2.2 idp up idq wq hmp hmq with ⟨hbad, _⟩ | ⟨_, hbad⟩
        · exact False.elim (hup hbad)
        · exact False.elim (hwq hbad)
    · have hp1 : p = 1 := Fin.ext (by omega)
      have hq1 : q = 1 := Fin.ext (by omega)
      subst hp1; subst hq1; rw [hdu] at hdv; injection hdv
  · intro inp C p v hC hdv
    have hInv := twoOpInv_of_reachable hS hne ha hb h1 h2 hC
    by_cases hp0 : p = 0
    · subst hp0
      have hp := hInv.pPhase
      cases hs : C.procState 0 <;> rw [hs] at hdv <;>
        try (change (none : Option V) = some v at hdv; cases hdv)
      injection hdv with hv'; subst hv'
      simp only [hs] at hp
      rcases hp.2.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
    · have hp1 : p = 1 := Fin.ext (by omega)
      subst hp1
      have hq := hInv.qPhase
      cases hs : C.procState 1 <;> rw [hs] at hdv <;>
        try (change (none : Option V) = some v at hdv; cases hdv)
      injection hdv with hv'; subst hv'
      simp only [hs] at hq
      rcases hq.2.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]
  · refine stepRank_implies_waitFree P O S twoOpRank (fun inp C p respOpt hRC hnd hen => ?_)
    have hInv := twoOpInv_of_reachable hS hne ha hb h1 h2 hRC
    by_cases hp0 : p = 0
    · subst hp0
      have hp := hInv.pPhase
      cases hs : C.procState 0 <;> simp only [hs] at hp
      case decided => simp [P, twoOpConsensusProto, twoOpDecided, hs] at hnd
      case pWrite =>
        simp only [TwoProcObjProto.StepEnabled, P, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs] at hen
        subst hen
        simp [P, twoOpConsensusProto, TwoProcObjProto.step, twoOpDecided, twoOpNextAct,
          twoOpStepFn, hs, twoOpRank]
      case pInv =>
        simp only [TwoProcObjProto.StepEnabled, P, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs] at hen
        rcases hen with ⟨rfl, _, _⟩
        simp [P, twoOpConsensusProto, TwoProcObjProto.step, twoOpDecided, twoOpNextAct,
          twoOpStepFn, hs, twoOpRank]
      case pWait =>
        simp only [TwoProcObjProto.StepEnabled, P, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs] at hen
        rcases hen with ⟨⟨id0, pt0, v0, u, hPend, rfl⟩, _⟩
        simp only [TwoProcObjProto.step, P, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
          twoOpStepFn, hs, hPend, Function.update_self]
        by_cases hu : u = a0 <;> simp [hu, twoOpRank]
      case pReadOwn =>
        simp only [TwoProcObjProto.StepEnabled, P, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs] at hen
        subst hen
        simp [P, twoOpConsensusProto, TwoProcObjProto.step, twoOpDecided, twoOpNextAct,
          twoOpStepFn, hs, hp.2.1, twoOpRank]
      case pReadOther =>
        simp only [TwoProcObjProto.StepEnabled, P, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs] at hen
        subst hen
        simp only [TwoProcObjProto.step, P, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
          twoOpStepFn, hs, Function.update_self]
        cases C.regs .rq <;> simp [twoOpRank]
    · have hp1 : p = 1 := Fin.ext (by omega)
      subst hp1
      have hq := hInv.qPhase
      cases hs : C.procState 1 <;> simp only [hs] at hq
      case decided => simp [P, twoOpConsensusProto, twoOpDecided, hs] at hnd
      case qWrite =>
        simp only [TwoProcObjProto.StepEnabled, P, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs] at hen
        subst hen
        simp [P, twoOpConsensusProto, TwoProcObjProto.step, twoOpDecided, twoOpNextAct,
          twoOpStepFn, hs, twoOpRank]
      case qInv =>
        simp only [TwoProcObjProto.StepEnabled, P, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs] at hen
        rcases hen with ⟨rfl, _, _⟩
        simp [P, twoOpConsensusProto, TwoProcObjProto.step, twoOpDecided, twoOpNextAct,
          twoOpStepFn, hs, twoOpRank]
      case qWait =>
        simp only [TwoProcObjProto.StepEnabled, P, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs] at hen
        rcases hen with ⟨⟨id1, pt1, v1, w, hPend, rfl⟩, _⟩
        simp only [TwoProcObjProto.step, P, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
          twoOpStepFn, hs, hPend, Function.update_self]
        by_cases hw : w = b0 <;> simp [hw, twoOpRank]
      case qReadOwn =>
        simp only [TwoProcObjProto.StepEnabled, P, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs] at hen
        subst hen
        simp [P, twoOpConsensusProto, TwoProcObjProto.step, twoOpDecided, twoOpNextAct,
          twoOpStepFn, hs, hq.2.1, twoOpRank]
      case qReadOther =>
        simp only [TwoProcObjProto.StepEnabled, P, twoOpConsensusProto, twoOpDecided,
          twoOpNextAct, hs] at hen
        subst hen
        simp only [TwoProcObjProto.step, P, twoOpConsensusProto, twoOpDecided, twoOpNextAct,
          twoOpStepFn, hs, Function.update_self]
        cases C.regs .rp <;> simp [twoOpRank]

end TwoOpConsensusGadget

/-! ## Section 2: Inline Two-Process Read/Write Register Bivalence Impossibility -/

section RWRegisterBivalence

/-- Atomic actions available in a 2-process read/write register protocol (`TwoProcRWProto`). -/
inductive TwoProcRWAct (V RegIdx RegVal : Type) where
  | writeReg (r : RegIdx) (val : RegVal)
  | readReg (r : RegIdx)
  | decide (val : V)
  | halted

/-- Two-process asynchronous protocol using only shared atomic read/write registers. -/
structure TwoProcRWProto (V RegIdx RegVal : Type) where
  -- Per-process local state type.
  State : Type
  -- Initial register map.
  initReg : RegIdx → RegVal
  -- Initial local state given process ID and input value.
  initState : Fin 2 → V → State
  -- Write-once local decision value (`none` if undecided).
  decided : State → Option V
  -- Next action poised by process `pid`.
  nextAct : Fin 2 → State → TwoProcRWAct V RegIdx RegVal
  -- Local state transition (`none` for non-reads, `some rv` for `readReg`).
  stepFn : Fin 2 → State → Option RegVal → State
  -- Decision monotonicity across `stepFn`.
  stepFn_decided_mono : ∀ pid s res v, decided s = some v → decided (stepFn pid s res) = some v

/-- Global configuration of a `TwoProcRWProto`. -/
@[ext]
structure TwoProcRWConfig {V RegIdx RegVal : Type} (P : TwoProcRWProto V RegIdx RegVal) where
  -- Shared atomic registers.
  regs : RegIdx → RegVal
  -- Per-process local state.
  procState : Fin 2 → P.State

/-- Initial configuration of `P` on input vector `inp : Fin 2 → V`. -/
def TwoProcRWProto.initConfig {V RegIdx RegVal : Type} (P : TwoProcRWProto V RegIdx RegVal)
    (inp : Fin 2 → V) : TwoProcRWConfig P where
  regs := P.initReg
  procState := fun pid => P.initState pid (inp pid)

/-- Single atomic step of process `pid` in `TwoProcRWProto`. -/
def TwoProcRWProto.step {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) (C : TwoProcRWConfig P) (pid : Fin 2) :
    TwoProcRWConfig P :=
  let s := C.procState pid
  match P.decided s with
  | some _ => C
  | none =>
    match P.nextAct pid s with
    | .writeReg r val =>
      { regs := Function.update C.regs r val
        procState := Function.update C.procState pid (P.stepFn pid s none) }
    | .readReg r =>
      { regs := C.regs
        procState := Function.update C.procState pid (P.stepFn pid s (some (C.regs r))) }
    | .decide _ =>
      { regs := C.regs
        procState := Function.update C.procState pid (P.stepFn pid s none) }
    | .halted => C

/-- Multi-step execution of a schedule `sched : List (Fin 2)` from `C`. -/
def TwoProcRWProto.exec {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) (C : TwoProcRWConfig P) (sched : List (Fin 2)) :
    TwoProcRWConfig P :=
  sched.foldl P.step C

/-- Reachability from configuration `C₁` to `C₂`. -/
def TwoProcRWProto.ReachableFrom {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) (C₁ C₂ : TwoProcRWConfig P) : Prop :=
  ∃ sched : List (Fin 2), C₂ = P.exec C₁ sched

/-- Reachability from `initConfig P inp`. -/
def TwoProcRWProto.Reachable {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) (inp : Fin 2 → V) (C : TwoProcRWConfig P) : Prop :=
  P.ReachableFrom (P.initConfig inp) C

/-- Wait-freedom for `TwoProcRWProto`: every infinitely active process decides. -/
def TwoProcRWProto.WaitFree {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) : Prop :=
  ∀ (inp : Fin 2 → V) (run : ℕ → Fin 2) (Cseq : ℕ → TwoProcRWConfig P),
    Cseq 0 = P.initConfig inp →
    (∀ t, Cseq (t + 1) = P.step (Cseq t) (run t)) →
    ∀ p : Fin 2, (∀ k, ∃ t ≥ k, run t = p) →
      ∃ t, (P.decided ((Cseq t).procState p)).isSome

/-- Full 2-consensus correctness predicate for `TwoProcRWProto`. -/
structure TwoProcRWProto.Solves2Consensus {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) : Prop where
  -- Agreement: no two processes decide distinct values.
  agreement : ∀ inp C p q u v, P.Reachable inp C →
    P.decided (C.procState p) = some u → P.decided (C.procState q) = some v → u = v
  -- Validity: every decided value equals an input value.
  validity : ∀ inp C p v, P.Reachable inp C →
    P.decided (C.procState p) = some v → v = inp 0 ∨ v = inp 1
  -- Wait-freedom: every infinitely active process eventually decides.
  waitFree : P.WaitFree

private theorem rw_exec_append {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) (C : TwoProcRWConfig P) (s₁ s₂ : List (Fin 2)) :
    P.exec C (s₁ ++ s₂) = P.exec (P.exec C s₁) s₂ :=
  List.foldl_append

private theorem rw_reachableFrom_trans {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {P : TwoProcRWProto V RegIdx RegVal} {C₁ C₂ C₃ : TwoProcRWConfig P}
    (h12 : P.ReachableFrom C₁ C₂) (h23 : P.ReachableFrom C₂ C₃) :
    P.ReachableFrom C₁ C₃ := by
  rcases h12 with ⟨s₁, rfl⟩
  rcases h23 with ⟨s₂, rfl⟩
  exact ⟨s₁ ++ s₂, (rw_exec_append P C₁ s₁ s₂).symm⟩

private theorem rw_step_procState_ne {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) (C : TwoProcRWConfig P) {p q : Fin 2} (hne : q ≠ p) :
    (P.step C p).procState q = C.procState q := by
  simp only [TwoProcRWProto.step]
  cases P.decided (C.procState p) with
  | some _ => rfl
  | none =>
    cases P.nextAct p (C.procState p) <;> simp [Function.update_of_ne hne]

private theorem rw_step_decided_mono {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) (C : TwoProcRWConfig P) (p : Fin 2)
    {q : Fin 2} {v : V} (hd : P.decided (C.procState q) = some v) :
    P.decided ((P.step C p).procState q) = some v := by
  by_cases hqp : q = p
  · subst hqp; simp [TwoProcRWProto.step, hd]
  · rw [rw_step_procState_ne P C hqp]; exact hd

private theorem rw_exec_decided_mono {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) {C C' : TwoProcRWConfig P}
    (h : P.ReachableFrom C C') {q : Fin 2} {v : V} (hd : P.decided (C.procState q) = some v) :
    P.decided (C'.procState q) = some v := by
  rcases h with ⟨sched, rfl⟩
  induction sched generalizing C with
  | nil => exact hd
  | cons p rest ih => exact ih (rw_step_decided_mono P C p hd)

private theorem rw_solo_indistinguishable {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) {C₁ C₂ : TwoProcRWConfig P} {p : Fin 2}
    (hregs : C₁.regs = C₂.regs) (hst : C₁.procState p = C₂.procState p) (m : ℕ) :
    (P.exec C₁ (List.replicate m p)).regs = (P.exec C₂ (List.replicate m p)).regs ∧
    (P.exec C₁ (List.replicate m p)).procState p = (P.exec C₂ (List.replicate m p)).procState p := by
  induction m generalizing C₁ C₂ with
  | zero => exact ⟨hregs, hst⟩
  | succ m ih =>
    simp only [List.replicate_succ, TwoProcRWProto.exec, List.foldl_cons]
    refine ih ?_ ?_
    · dsimp only [TwoProcRWProto.step]
      rw [hst, hregs]
      cases P.decided (C₂.procState p) with
      | some _ => exact hregs
      | none => cases P.nextAct p (C₂.procState p) <;> simp [hregs]
    · dsimp only [TwoProcRWProto.step]
      rw [hst, hregs]
      cases P.decided (C₂.procState p) with
      | some _ => exact hst
      | none => cases P.nextAct p (C₂.procState p) <;> simp [hst]

private theorem rw_solo_reaches_decision {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {P : TwoProcRWProto V RegIdx RegVal} (hWF : P.WaitFree) {inp : Fin 2 → V}
    {sched : List (Fin 2)} (p : Fin 2) :
    ∃ m : ℕ, ∃ v : V,
      P.decided ((P.exec (P.initConfig inp) (sched ++ List.replicate m p)).procState p) = some v := by
  let run : ℕ → Fin 2 := fun t => if h : t < sched.length then sched[t] else p
  let Cseq : ℕ → TwoProcRWConfig P := Nat.rec (P.initConfig inp) (fun t acc => P.step acc (run t))
  have hCseq : ∀ t, Cseq t = P.exec (P.initConfig inp) (List.ofFn (fun i : Fin t => run i)) := by
    intro t
    induction t with
    | zero => simp [Cseq, TwoProcRWProto.exec]
    | succ t ih =>
      simp only [Cseq, ih, List.ofFn_succ', List.concat_eq_append, TwoProcRWProto.exec,
        List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.val_castSucc, Fin.val_last]
  have hPref : ∀ k ≤ sched.length, List.ofFn (fun i : Fin k => run i) = sched.take k := by
    intro k hk
    apply List.ext_getElem
    · simp [List.length_take, hk]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_take, run]
      have hlt : i < sched.length := by
        simp only [List.length_ofFn] at hi1; omega
      simp [hlt]
  have hTail : ∀ m, List.ofFn (fun i : Fin (sched.length + m) => run i) =
      sched ++ List.replicate m p := by
    intro m
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, run]
      by_cases hlt : i < sched.length
      · simp [hlt, List.getElem_append_left hlt]
      · have hge : sched.length ≤ i := Nat.le_of_not_lt hlt
        simp only [hlt, ↓reduceDIte]
        rw [List.getElem_append_right hge, List.getElem_replicate]
  have hInf : ∀ k, ∃ t ≥ k, run t = p := fun k => by
    refine ⟨max k sched.length, le_max_left k sched.length, ?_⟩
    have hge : ¬ (max k sched.length < sched.length) := by omega
    simp [run, hge]
  obtain ⟨t, ht⟩ := hWF inp run Cseq rfl (fun _ => rfl) p hInf
  cases hdv : P.decided ((Cseq t).procState p) with
  | none => simp [hdv] at ht
  | some v =>
    by_cases hle : t ≤ sched.length
    · refine ⟨0, v, ?_⟩
      rw [List.replicate_zero, List.append_nil]
      have hReach : P.ReachableFrom (Cseq t) (P.exec (P.initConfig inp) sched) := by
        refine ⟨sched.drop t, ?_⟩
        rw [hCseq t, hPref t hle, ← rw_exec_append, List.take_append_drop]
      exact rw_exec_decided_mono P hReach hdv
    · refine ⟨t - sched.length, v, ?_⟩
      have heq : sched.length + (t - sched.length) = t := by omega
      rw [← hTail (t - sched.length), heq, ← hCseq t]
      exact hdv

private def RWHasVal {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) (C : TwoProcRWConfig P) (v : V) : Prop :=
  ∃ C', P.ReachableFrom C C' ∧ ∃ q, P.decided (C'.procState q) = some v

private def RWBivalent {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) (a b : V) (C : TwoProcRWConfig P) : Prop :=
  RWHasVal P C a ∧ RWHasVal P C b

private def RWUnivalent {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) (C : TwoProcRWConfig P) (v : V) : Prop :=
  RWHasVal P C v ∧ ∀ w, RWHasVal P C w → w = v

private theorem rw_bivalent_step {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    {P : TwoProcRWProto V RegIdx RegVal} (hSol : P.Solves2Consensus)
    {a b : V} (hab : a ≠ b) (C : TwoProcRWConfig P)
    (hReach : P.Reachable (fun i => if i = 0 then a else b) C)
    (hBiv : RWBivalent P a b C) (pid : Fin 2) :
    ∃ xs : List (Fin 2), xs ≠ [] ∧ pid ∈ xs ∧ RWBivalent P a b (P.exec C xs) := by
  classical
  let inp : Fin 2 → V := fun i => if i = 0 then a else b
  by_contra hNo
  simp only [not_exists, not_and] at hNo
  have hReachFrom : ∀ {C' C''}, P.Reachable inp C' → P.ReachableFrom C' C'' →
      P.Reachable inp C'' := fun h1 h2 => rw_reachableFrom_trans h1 h2
  have hHasAB : ∀ {C'}, P.Reachable inp C' → RWHasVal P C' a ∨ RWHasVal P C' b := by
    intro C' ⟨sched', hsched'⟩
    subst hsched'
    obtain ⟨m, v, hv⟩ := rw_solo_reaches_decision hSol.waitFree (inp := inp) (sched := sched') 0
    have hR : P.Reachable inp (P.exec (P.initConfig inp) (sched' ++ List.replicate m 0)) :=
      ⟨sched' ++ List.replicate m 0, rfl⟩
    rcases hSol.validity inp _ 0 v hR hv with rfl | rfl
    · exact Or.inl ⟨P.exec (P.exec (P.initConfig inp) sched') (List.replicate m 0),
        ⟨List.replicate m 0, rfl⟩, 0, by simpa [← rw_exec_append] using hv⟩
    · exact Or.inr ⟨P.exec (P.exec (P.initConfig inp) sched') (List.replicate m 0),
        ⟨List.replicate m 0, rfl⟩, 0, by simpa [← rw_exec_append] using hv⟩
  have hUnivOfNotBiv : ∀ {C'}, P.Reachable inp C' → ¬ RWBivalent P a b C' →
      RWUnivalent P C' a ∨ RWUnivalent P C' b := by
    intro C' hR hnb
    rcases hHasAB hR with haV | hbV
    · left; refine ⟨haV, fun w hw => ?_⟩
      obtain ⟨C'', hRC'', q, hdec⟩ := hw
      rcases hSol.validity inp C'' q w (hReachFrom hR hRC'') hdec with rfl | rfl
      · rfl
      · exact False.elim (hnb ⟨haV, C'', hRC'', q, hdec⟩)
    · right; refine ⟨hbV, fun w hw => ?_⟩
      obtain ⟨C'', hRC'', q, hdec⟩ := hw
      rcases hSol.validity inp C'' q w (hReachFrom hR hRC'') hdec with rfl | rfl
      · exact False.elim (hnb ⟨⟨C'', hRC'', q, hdec⟩, hbV⟩)
      · rfl
  have hSoloUniv : ∀ {E : TwoProcRWConfig P} {v : V} (r : Fin 2),
      P.Reachable inp E → RWUnivalent P E v →
      ∃ m : ℕ, P.decided ((P.exec E (List.replicate m r)).procState r) = some v := by
    intro E v r ⟨schedE, hE⟩ hU
    obtain ⟨m, w, hw⟩ := rw_solo_reaches_decision hSol.waitFree (inp := inp) (sched := schedE) r
    have hw' : P.decided ((P.exec E (List.replicate m r)).procState r) = some w := by
      simpa [hE, rw_exec_append] using hw
    have hwEq : w = v := hU.2 w ⟨P.exec E (List.replicate m r), ⟨List.replicate m r, rfl⟩, r, hw'⟩
    exact ⟨m, hwEq ▸ hw'⟩
  have hD0Nb : ¬ RWBivalent P a b (P.exec C [pid]) :=
    hNo [pid] (by simp) List.mem_cons_self
  have hD0R : P.Reachable inp (P.exec C [pid]) := hReachFrom hReach ⟨[pid], rfl⟩
  have hD0U : ∃ v₀, (v₀ = a ∨ v₀ = b) ∧ RWUnivalent P (P.exec C [pid]) v₀ := by
    rcases hUnivOfNotBiv hD0R hD0Nb with haU | hbU
    · exact ⟨a, Or.inl rfl, haU⟩
    · exact ⟨b, Or.inr rfl, hbU⟩
  rcases hD0U with ⟨v₀, hv₀AB, hD0Univ⟩
  let v₁ : V := if v₀ = a then b else a
  have hv₀₁ : v₀ ≠ v₁ := by
    rcases hv₀AB with rfl | rfl <;> simp [v₁, hab, hab.symm]
  have hv₁AB : v₁ = a ∨ v₁ = b := by
    rcases hv₀AB with rfl | rfl <;> simp [v₁]
  have hHasV₁ : RWHasVal P C v₁ := by
    rcases hv₁AB with hv1 | hv1 <;> [exact hv1 ▸ hBiv.1; exact hv1 ▸ hBiv.2]
  rcases hHasV₁ with ⟨Cy, ⟨ys, rfl⟩, q₀, hdecY⟩
  let D : ℕ → TwoProcRWConfig P := fun k => P.step (P.exec C (ys.take k)) pid
  have hD_notBiv : ∀ k, ¬ RWBivalent P a b (D k) := fun k => by
    have hEq : D k = P.exec C (ys.take k ++ [pid]) := by
      dsimp only [D]; rw [rw_exec_append]; rfl
    rw [hEq]
    exact hNo (ys.take k ++ [pid]) (by simp) (by simp)
  have hD_reach : ∀ k, P.Reachable inp (D k) := fun k =>
    hReachFrom hReach ⟨ys.take k ++ [pid], by dsimp only [D]; rw [rw_exec_append]; rfl⟩
  have hD_end : RWHasVal P (D ys.length) v₁ := by
    refine ⟨D ys.length, ⟨[], rfl⟩, q₀, ?_⟩
    simp only [D, List.take_length]
    exact rw_step_decided_mono P (P.exec C ys) pid hdecY
  have hExNotV0 : ∃ k, k ≤ ys.length ∧ ¬ RWHasVal P (D k) v₀ := by
    refine ⟨ys.length, le_rfl, fun hv0 => ?_⟩
    rcases hUnivOfNotBiv (hD_reach ys.length) (hD_notBiv ys.length) with haU | hbU
    · exact hv₀₁ ((haU.2 v₀ hv0).trans (haU.2 v₁ hD_end).symm)
    · exact hv₀₁ ((hbU.2 v₀ hv0).trans (hbU.2 v₁ hD_end).symm)
  let k₁ := Nat.find hExNotV0
  have hk₁Spec : k₁ ≤ ys.length ∧ ¬ RWHasVal P (D k₁) v₀ := Nat.find_spec hExNotV0
  have hD0_has : RWHasVal P (D 0) v₀ := by
    simpa [D, TwoProcRWProto.exec] using hD0Univ.1
  have hk₁Pos : 0 < k₁ := by
    by_contra h0
    have hk0 : k₁ = 0 := by omega
    rw [hk0] at hk₁Spec
    exact hk₁Spec.2 hD0_has
  let k := k₁ - 1
  have hkLt : k < ys.length := by omega
  have hDk_has : RWHasVal P (D k) v₀ := by
    by_contra hno
    exact Nat.find_min hExNotV0 (by omega) ⟨by omega, hno⟩
  have hDk_univ : RWUnivalent P (D k) v₀ := by
    rcases hUnivOfNotBiv (hD_reach k) (hD_notBiv k) with haU | hbU
    · have : a = v₀ := (haU.2 v₀ hDk_has).symm; subst this; exact haU
    · have : b = v₀ := (hbU.2 v₀ hDk_has).symm; subst this; exact hbU
  have hDk1_univ : RWUnivalent P (D (k + 1)) v₁ := by
    have hk1Eq : k + 1 = k₁ := by omega
    rw [hk1Eq]
    rcases hUnivOfNotBiv (hD_reach k₁) (hD_notBiv k₁) with haU | hbU
    · have haNe : a ≠ v₀ := fun heq => hk₁Spec.2 (heq ▸ haU.1)
      have hav1 : a = v₁ := by simp [v₁, haNe.symm]
      rw [← hav1]; exact haU
    · have hbNe : b ≠ v₀ := fun heq => hk₁Spec.2 (heq ▸ hbU.1)
      have hbv1 : b = v₁ := by
        rcases hv₀AB with heq | heq
        · simp [v₁, heq]
        · exact False.elim (hbNe heq.symm)
      rw [← hbv1]; exact hbU
  let Ck := P.exec C (ys.take k)
  let q := ys[k]
  have hDk_eq : D k = P.step Ck pid := rfl
  have hDk1_eq : D (k + 1) = P.step (P.step Ck q) pid := by
    dsimp only [D]; rw [List.take_succ_eq_append_getElem hkLt, rw_exec_append]; rfl
  have hqNe : q ≠ pid := by
    intro hqp
    have hR1 : P.ReachableFrom (D k) (D (k + 1)) := by
      refine ⟨[pid], ?_⟩
      rw [hDk1_eq, hqp, hDk_eq, TwoProcRWProto.exec, List.foldl_cons, List.foldl_nil]
    have : RWHasVal P (D k) v₁ := by
      obtain ⟨C', hC', r, hr⟩ := hDk1_univ.1
      exact ⟨C', rw_reachableFrom_trans hR1 hC', r, hr⟩
    exact hv₀₁ (hDk_univ.2 v₁ this).symm
  have hStq : (P.step Ck pid).procState q = Ck.procState q := rw_step_procState_ne P Ck hqNe
  have hStp : (P.step Ck q).procState pid = Ck.procState pid :=
    rw_step_procState_ne P Ck hqNe.symm
  have hStepPidNoWrite : (P.step Ck pid).regs = Ck.regs →
      (P.step (P.step Ck q) pid).regs = (P.step Ck q).regs → False := by
    intro hRegEq hRegPid
    have hEq1 : (P.step (D k) q).regs = (D (k + 1)).regs := by
      rw [hDk_eq, hDk1_eq, hRegPid]
      conv_lhs => rw [TwoProcRWProto.step, hStq]
      conv_rhs => rw [TwoProcRWProto.step]
      cases P.decided (Ck.procState q) with
      | some _ => exact hRegEq
      | none => cases P.nextAct q (Ck.procState q) <;> simp [hRegEq]
    have hEq2 : (P.step (D k) q).procState q = (D (k + 1)).procState q := by
      rw [hDk_eq, hDk1_eq, rw_step_procState_ne P (P.step Ck q) hqNe]
      conv_lhs => rw [TwoProcRWProto.step, hStq]
      conv_rhs => rw [TwoProcRWProto.step]
      cases P.decided (Ck.procState q) with
      | some _ => exact hStq
      | none => cases P.nextAct q (Ck.procState q) <;> simp [hStq, hRegEq]
    obtain ⟨m, hm⟩ := hSoloUniv q (hD_reach (k + 1)) hDk1_univ
    have hSim := rw_solo_indistinguishable P hEq1 hEq2 m
    rw [← hSim.2] at hm
    exact hv₀₁ (hDk_univ.2 v₁ ⟨P.exec (P.step (D k) q) (List.replicate m q),
      ⟨q :: List.replicate m q, rfl⟩, q, hm⟩).symm
  have hStepQNoWrite : (P.step Ck q).regs = Ck.regs → False := by
    intro hRegEq
    have hEq1 : (D k).regs = (D (k + 1)).regs := by
      rw [hDk_eq, hDk1_eq]
      conv_lhs => rw [TwoProcRWProto.step]
      conv_rhs => rw [TwoProcRWProto.step, hStp]
      cases P.decided (Ck.procState pid) with
      | some _ => exact hRegEq.symm
      | none => cases P.nextAct pid (Ck.procState pid) <;> simp [hRegEq]
    have hEq2 : (D k).procState pid = (D (k + 1)).procState pid := by
      rw [hDk_eq, hDk1_eq]
      conv_lhs => rw [TwoProcRWProto.step]
      conv_rhs => rw [TwoProcRWProto.step, hStp]
      cases P.decided (Ck.procState pid) with
      | some _ => exact hStp.symm
      | none => cases P.nextAct pid (Ck.procState pid) <;> simp [hStp, hRegEq]
    obtain ⟨m, hm⟩ := hSoloUniv pid (hD_reach k) hDk_univ
    have hSim := rw_solo_indistinguishable P hEq1 hEq2 m
    rw [hSim.2] at hm
    exact hv₀₁ (hDk1_univ.2 v₀ ⟨P.exec (D (k + 1)) (List.replicate m pid),
      ⟨List.replicate m pid, rfl⟩, pid, hm⟩)
  cases hdp : P.decided (Ck.procState pid) with
  | some _ =>
    exact hStepPidNoWrite (by simp [TwoProcRWProto.step, hdp])
      (by conv_lhs => rw [TwoProcRWProto.step, hStp]; simp [hdp])
  | none =>
    cases hap : P.nextAct pid (Ck.procState pid) with
    | readReg _ | decide _ | halted =>
      exact hStepPidNoWrite (by simp [TwoProcRWProto.step, hdp, hap])
        (by conv_lhs => rw [TwoProcRWProto.step, hStp]; simp [hdp, hap])
    | writeReg rp valp =>
      cases hdq : P.decided (Ck.procState q) with
      | some _ => exact hStepQNoWrite (by simp [TwoProcRWProto.step, hdq])
      | none =>
        cases haq : P.nextAct q (Ck.procState q) with
        | readReg _ | decide _ | halted =>
          exact hStepQNoWrite (by simp [TwoProcRWProto.step, hdq, haq])
        | writeReg rq valq =>
          by_cases hreq : rp = rq
          · subst hreq
            have hStp : (P.step Ck q).procState pid = Ck.procState pid :=
              rw_step_procState_ne P Ck hqNe.symm
            have hEq1 : (D k).regs = (D (k + 1)).regs := by
              rw [hDk_eq, hDk1_eq]
              conv_lhs => rw [TwoProcRWProto.step, hdp, hap]
              conv_rhs => rw [TwoProcRWProto.step, hStp, hdp, hap]
              dsimp only
              conv_rhs => rw [TwoProcRWProto.step, hdq, haq]
              funext r; by_cases hr : r = rp <;> simp [Function.update, hr]
            have hEq2 : (D k).procState pid = (D (k + 1)).procState pid := by
              rw [hDk_eq, hDk1_eq]
              conv_lhs => rw [TwoProcRWProto.step, hdp, hap]
              conv_rhs => rw [TwoProcRWProto.step, hStp, hdp, hap]
              dsimp only
              conv_rhs => rw [TwoProcRWProto.step, hdq, haq]
              simp [Function.update_self]
            obtain ⟨m, hm⟩ := hSoloUniv pid (hD_reach k) hDk_univ
            have hSim := rw_solo_indistinguishable P hEq1 hEq2 m
            rw [hSim.2] at hm
            exact hv₀₁ (hDk1_univ.2 v₀ ⟨P.exec (D (k + 1)) (List.replicate m pid),
              ⟨List.replicate m pid, rfl⟩, pid, hm⟩)
          · have hreq' : rq ≠ rp := fun h => hreq h.symm
            have hComm : P.step (D k) q = D (k + 1) := by
              rw [hDk_eq, hDk1_eq]
              apply TwoProcRWConfig.ext
              · funext r
                conv_lhs => rw [TwoProcRWProto.step, hStq, hdq, haq]; dsimp only
                conv_lhs => rw [TwoProcRWProto.step, hdp, hap]
                conv_rhs => rw [TwoProcRWProto.step, hStp, hdp, hap]; dsimp only
                conv_rhs => rw [TwoProcRWProto.step, hdq, haq]
                by_cases h1 : r = rp <;> by_cases h2 : r = rq <;>
                  simp [Function.update, h1, h2, hreq, hreq']
              · funext r
                conv_lhs => rw [TwoProcRWProto.step, hStq, hdq, haq]; dsimp only
                conv_lhs => rw [TwoProcRWProto.step, hdp, hap]
                conv_rhs => rw [TwoProcRWProto.step, hStp, hdp, hap]; dsimp only
                conv_rhs => rw [TwoProcRWProto.step, hdq, haq]
                by_cases h1 : r = pid <;> by_cases h2 : r = q <;>
                  simp [Function.update, h1, h2, hqNe, hqNe.symm]
            have hR1 : P.ReachableFrom (D k) (D (k + 1)) :=
              ⟨[q], by simpa [TwoProcRWProto.exec] using hComm.symm⟩
            obtain ⟨C', hC', r, hr⟩ := hDk1_univ.1
            exact hv₀₁ (hDk_univ.2 v₁ ⟨C', rw_reachableFrom_trans hR1 hC', r, hr⟩).symm

/-- **Two-Process RW Register Consensus Impossibility:**
No deterministic 2-process wait-free protocol using only atomic read/write registers can solve
2-consensus when `V` contains two distinct values `a ≠ b`. -/
theorem twoProc_rw_consensus_impossible {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcRWProto V RegIdx RegVal) {a b : V} (hab : a ≠ b) :
    ¬ P.Solves2Consensus := by
  intro hSol
  let inp : Fin 2 → V := fun i => if i = 0 then a else b
  let C₀ := P.initConfig inp
  have hSoloVal : ∀ (p : Fin 2) {C : TwoProcRWConfig P} {m : ℕ} {v : V},
      P.decided ((P.exec C₀ (List.replicate m p)).procState p) = some v → v = inp p := by
    intro p C m v hv
    have hSim := rw_solo_indistinguishable P (C₁ := C₀) (C₂ := P.initConfig (fun _ => inp p))
      (p := p) rfl (by simp [C₀, TwoProcRWProto.initConfig]) m
    have hR : P.Reachable (fun _ => inp p) (P.exec (P.initConfig (fun _ => inp p)) (List.replicate m p)) :=
      ⟨List.replicate m p, rfl⟩
    rcases hSol.validity (fun _ => inp p) _ p v hR (by rw [← hSim.2]; exact hv) with rfl | rfl <;> rfl
  have hBiv0 : RWBivalent P a b C₀ := by
    obtain ⟨m0, v0, hv0⟩ := rw_solo_reaches_decision hSol.waitFree (inp := inp) (sched := []) 0
    have h0eq : v0 = a := by simpa [C₀, inp] using hSoloVal (C := C₀) 0 hv0
    obtain ⟨m1, v1, hv1⟩ := rw_solo_reaches_decision hSol.waitFree (inp := inp) (sched := []) 1
    have h1eq : v1 = b := by simpa [C₀, inp] using hSoloVal (C := C₀) 1 hv1
    exact ⟨⟨P.exec C₀ (List.replicate m0 0), ⟨List.replicate m0 0, rfl⟩, 0, h0eq ▸ hv0⟩,
           ⟨P.exec C₀ (List.replicate m1 1), ⟨List.replicate m1 1, rfl⟩, 1, h1eq ▸ hv1⟩⟩
  have hExtend : ∀ (C : TwoProcRWConfig P) (turn : Fin 2),
      P.Reachable inp C → RWBivalent P a b C →
      { xs : List (Fin 2) // xs ≠ [] ∧ turn ∈ xs ∧ RWBivalent P a b (P.exec C xs) } := by
    intro C turn hR hBiv
    classical
    exact ⟨Classical.choose (rw_bivalent_step hSol hab C hR hBiv turn),
      Classical.choose_spec (rw_bivalent_step hSol hab C hR hBiv turn)⟩
  let BivState := Σ' (C : TwoProcRWConfig P) (turn : Fin 2) (seen : Bool) (rem : List (Fin 2)),
    P.Reachable inp C ∧ rem ≠ [] ∧ (seen = false → turn ∈ rem) ∧ RWBivalent P a b (P.exec C rem)
  let initExt := hExtend C₀ 0 ⟨[], rfl⟩ hBiv0
  let st₀ : BivState :=
    ⟨C₀, 0, false, initExt.1, ⟨[], rfl⟩, initExt.2.1, fun _ => initExt.2.2.1, initExt.2.2.2⟩
  let stepBiv : BivState → Fin 2 × BivState := fun ⟨C, turn, seen, rem, hR, hne, hmem, hBiv⟩ =>
    match hrem : rem with
    | [] => False.elim (hne rfl)
    | p :: rest =>
      let C' := P.step C p
      have hR' : P.Reachable inp C' := rw_reachableFrom_trans hR ⟨[p], rfl⟩
      match hrest : rest with
      | [] =>
        have hEq : C' = P.exec C (p :: []) := by simp [C', TwoProcRWProto.exec]
        have hBiv' : RWBivalent P a b C' := hEq ▸ hBiv
        let turn' : Fin 2 := if turn = 0 then 1 else 0
        let ext := hExtend C' turn' hR' hBiv'
        (p, ⟨C', turn', false, ext.1, hR', ext.2.1, fun _ => ext.2.2.1, ext.2.2.2⟩)
      | q :: rest' =>
        have hBiv' : RWBivalent P a b (P.exec C' (q :: rest')) := by
          simpa [C', TwoProcRWProto.exec] using hBiv
        let seen' := seen || decide (p = turn)
        have hmem' : seen' = false → turn ∈ q :: rest' := by
          intro hsf
          have hs0 : seen = false := by cases seen <;> simp_all [seen']
          have hpne : p ≠ turn := by
            intro hpeq
            simp [seen', hs0, hpeq] at hsf
          rcases List.mem_cons.1 (hmem hs0) with hpt | hmr
          · exact False.elim (hpne hpt.symm)
          · exact hmr
        (p, ⟨C', turn, seen', q :: rest', hR', by simp, hmem', hBiv'⟩)
  let seq : ℕ → BivState := Nat.rec st₀ (fun _ st => (stepBiv st).2)
  let run : ℕ → Fin 2 := fun t => (stepBiv (seq t)).1
  let Cseq : ℕ → TwoProcRWConfig P := fun t => (seq t).1
  have hC0 : Cseq 0 = P.initConfig inp := rfl
  have hCstep : ∀ t, Cseq (t + 1) = P.step (Cseq t) (run t) := fun t => by
    change ((stepBiv (seq t)).2).1 = P.step ((seq t).1) (stepBiv (seq t)).1
    rcases seq t with ⟨C, turn, seen, rem, hR, hne, hmem, hBiv⟩
    cases rem with
    | nil => exact False.elim (hne rfl)
    | cons p rest => cases rest <;> rfl
  have hReachReset : ∀ t, ∃ t' ≥ t, (seq t').2.2.1 = false := fun t => by
    rcases hst : seq t with ⟨C, turn, seen, rem, hR, hne, hmem, hBiv⟩
    suffices hgen : ∀ (n : ℕ) (t : ℕ) (st : BivState), seq t = st → st.2.2.2.1.length ≤ n →
        ∃ t' ≥ t, (seq t').2.2.1 = false from
      hgen rem.length t ⟨C, turn, seen, rem, hR, hne, hmem, hBiv⟩ hst le_rfl
    intro n
    induction n with
    | zero =>
      intro t ⟨_, _, _, rem₁, _, hne₁, _, _⟩ _ hlen
      cases rem₁ with
      | nil => exact False.elim (hne₁ rfl)
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro t ⟨C₁, turn₁, seen₁, rem₁, hR₁, hne₁, hmem₁, hBiv₁⟩ hst hlen
      revert hst; revert hlen; revert hBiv₁; revert hmem₁; revert hne₁
      cases rem₁ with
      | nil => intro hne₁; exact False.elim (hne₁ rfl)
      | cons p rest =>
        intro hne₁ hmem₁ hBiv₁ hlen hst
        revert hst; revert hlen; revert hBiv₁; revert hmem₁; revert hne₁
        cases rest with
        | nil =>
          intro _ _ _ _ hst
          refine ⟨t + 1, Nat.le_succ t, ?_⟩
          change ((stepBiv (seq t)).2).2.2.1 = false
          rw [hst]
        | cons q rest' =>
          intro hne₁ hmem₁ hBiv₁ hlen hst
          have hnext : seq (t + 1) = (stepBiv (seq t)).2 := rfl
          rw [hst] at hnext
          dsimp only [stepBiv] at hnext
          have hlen' : (q :: rest').length ≤ n := by
            simp only [List.length_cons] at hlen ⊢; omega
          obtain ⟨t', ht'ge, ht'f⟩ := ih (t + 1) _ hnext hlen'
          exact ⟨t', by omega, ht'f⟩
  have hFireTurn : ∀ t, (seq t).2.2.1 = false →
      ∃ t₁ ≥ t, run t₁ = (seq t).2.1 ∧ ∃ t₂ > t₁, (seq t₂).2.2.1 = false ∧
        (seq t₂).2.1 = (if (seq t).2.1 = 0 then 1 else 0) := by
    intro t hsf
    rcases hst : seq t with ⟨C, turn, seen, rem, hR, hne, hmem, hBiv⟩
    rw [hst] at hsf
    dsimp only at hsf
    subst hsf
    suffices hgen : ∀ (n : ℕ) (t : ℕ) (st : BivState), seq t = st →
        st.2.2.1 = false → st.2.2.2.1.length ≤ n →
        ∃ t₁ ≥ t, run t₁ = st.2.1 ∧ ∃ t₂ > t₁, (seq t₂).2.2.1 = false ∧
          (seq t₂).2.1 = (if st.2.1 = 0 then 1 else 0) from
      hgen rem.length t ⟨C, turn, false, rem, hR, hne, hmem, hBiv⟩ hst rfl le_rfl
    intro n
    induction n with
    | zero =>
      intro t ⟨_, _, _, rem₁, _, hne₁, _, _⟩ _ _ hlen
      cases rem₁ with
      | nil => exact False.elim (hne₁ rfl)
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro t ⟨C₁, turn₁, seen₁, rem₁, hR₁, hne₁, hmem₁, hBiv₁⟩ hst hsf₁ hlen
      dsimp only at hsf₁; subst hsf₁
      revert hst; revert hlen; revert hBiv₁; revert hmem₁; revert hne₁
      cases rem₁ with
      | nil => intro hne₁; exact False.elim (hne₁ rfl)
      | cons p rest =>
        intro hne₁ hmem₁ hBiv₁ hlen hst
        have hmem_turn₁ : turn₁ ∈ p :: rest := hmem₁ rfl
        revert hst; revert hlen; revert hmem_turn₁; revert hBiv₁; revert hmem₁; revert hne₁
        cases rest with
        | nil =>
          intro _ _ _ hmem_turn₁ _ hst
          have hpt : p = turn₁ := by
            rcases List.mem_cons.1 hmem_turn₁ with rfl | hm
            · rfl
            · simp at hm
          refine ⟨t, le_rfl, ?_, t + 1, Nat.lt_succ_self t, ?_⟩
          · change (stepBiv (seq t)).1 = turn₁
            rw [hst]; exact hpt
          · change ((stepBiv (seq t)).2).2.2.1 = false ∧
              ((stepBiv (seq t)).2).2.1 = (if turn₁ = 0 then 1 else 0)
            rw [hst]; exact ⟨rfl, rfl⟩
        | cons q rest' =>
          intro hne₁ hmem₁ hBiv₁ _ hlen hst
          by_cases hpt : p = turn₁
          · have hrunT : run t = turn₁ := by
              change (stepBiv (seq t)).1 = turn₁
              rw [hst]; exact hpt
            have hremRest : ∀ (m : ℕ) (t' : ℕ) (st' : BivState),
                seq t' = st' → st'.2.1 = turn₁ → st'.2.2.2.1.length ≤ m →
                ∃ t₂ ≥ t', (seq t₂).2.2.1 = false ∧
                  (seq t₂).2.1 = (if turn₁ = 0 then 1 else 0) := by
              intro m
              induction m with
              | zero =>
                intro t' ⟨_, _, _, rm', _, hn', _, _⟩ _ _ hl'
                cases rm' with
                | nil => exact False.elim (hn' rfl)
                | cons _ _ => simp at hl'
              | succ m ihm =>
                intro t' ⟨C', trn', sn', rm', hR', hn', hm', hB'⟩ hst' htrn' hl'
                dsimp only at htrn'; subst trn'
                revert hst'; revert hl'; revert hB'; revert hm'; revert hn'
                cases rm' with
                | nil => intro hn'; exact False.elim (hn' rfl)
                | cons p' rst' =>
                  intro hn' hm' hB' hl' hst'
                  revert hst'; revert hl'; revert hB'; revert hm'; revert hn'
                  cases rst' with
                  | nil =>
                    intro _ _ _ _ hst'
                    refine ⟨t' + 1, Nat.le_succ t', ?_⟩
                    change ((stepBiv (seq t')).2).2.2.1 = false ∧
                      ((stepBiv (seq t')).2).2.1 = (if turn₁ = 0 then 1 else 0)
                    rw [hst']; exact ⟨rfl, rfl⟩
                  | cons q' r'' =>
                    intro hn' hm' hB' hl' hst'
                    have hnx' : seq (t' + 1) = (stepBiv (seq t')).2 := rfl
                    rw [hst'] at hnx'
                    dsimp only [stepBiv] at hnx'
                    have hl'' : (q' :: r'').length ≤ m := by
                      simp only [List.length_cons] at hl' ⊢; omega
                    obtain ⟨t₂, ht₂ge, ht₂⟩ := ihm (t' + 1) _ hnx' rfl hl''
                    exact ⟨t₂, by omega, ht₂⟩
            have hnx : seq (t + 1) = (stepBiv (seq t)).2 := rfl
            rw [hst] at hnx
            dsimp only [stepBiv] at hnx
            obtain ⟨t₂, ht₂ge, ht₂⟩ := hremRest (q :: rest').length (t + 1) _ hnx rfl le_rfl
            exact ⟨t, le_rfl, hrunT, t₂, by omega, ht₂⟩
          · have hnx : seq (t + 1) = (stepBiv (seq t)).2 := rfl
            rw [hst] at hnx
            dsimp only [stepBiv] at hnx
            have hsf' : (false || decide (p = turn₁)) = false := by simp [hpt]
            have hlen' : (q :: rest').length ≤ n := by
              simp only [List.length_cons] at hlen ⊢; omega
            obtain ⟨t₁, ht₁ge, ht₁run, t₂, ht₂gt, ht₂⟩ := ih (t + 1) _ hnx hsf' hlen'
            exact ⟨t₁, by omega, ht₁run, t₂, ht₂gt, ht₂⟩
  have hFair : ∀ (p : Fin 2) (k : ℕ), ∃ t ≥ k, run t = p := by
    intro p k
    obtain ⟨t₀, ht₀ge, ht₀f⟩ := hReachReset k
    obtain ⟨t₁, ht₁ge, ht₁run, t₂, ht₂gt, ht₂f, ht₂turn⟩ := hFireTurn t₀ ht₀f
    by_cases hp : p = (seq t₀).2.1
    · exact ⟨t₁, by omega, hp ▸ ht₁run⟩
    · have hp' : p = (seq t₂).2.1 := by
        rw [ht₂turn]
        have h01 : (seq t₀).2.1 = 0 ∨ (seq t₀).2.1 = 1 := by omega
        have hp01 : p = 0 ∨ p = 1 := by omega
        rcases h01 with h0 | h1 <;> rcases hp01 with rfl | rfl <;> simp_all
      obtain ⟨t₃, ht₃ge, ht₃run, _⟩ := hFireTurn t₂ ht₂f
      exact ⟨t₃, by omega, hp' ▸ ht₃run⟩
  obtain ⟨t, htDec⟩ := hSol.waitFree inp run Cseq hC0 hCstep 0 (hFair 0)
  cases hdv : P.decided ((Cseq t).procState 0) with
  | none => simp [hdv] at htDec
  | some v =>
    rcases hst : seq t with ⟨C, turn, seen, rem, hR, hne, hmem, hBiv⟩
    have hCEq : Cseq t = C := by simp [Cseq, hst]
    rw [hCEq] at hdv
    have hNoAB : ∀ w, RWHasVal P (P.exec C rem) w → w = v := by
      intro w ⟨C', hC', q, hq⟩
      have hRC' : P.Reachable inp C' :=
        rw_reachableFrom_trans hR (rw_reachableFrom_trans ⟨rem, rfl⟩ hC')
      have hdv' : P.decided (C'.procState 0) = some v :=
        rw_exec_decided_mono P (rw_reachableFrom_trans ⟨rem, rfl⟩ hC') hdv
      exact hSol.agreement inp C' q 0 w v hRC' hq hdv'
    exact hab ((hNoAB a hBiv.1).trans (hNoAB b hBiv.2).symm)

end RWRegisterBivalence

/-! ## Section 3: One-Shot `(n, 2)`-SA Task Impossibility vs. Multi-Shot `A*_{n,2}` -/

section SATaskSeparation

/-- One-shot sequential execution predicate: each port in `Fin n` is invoked at most once. -/
def OneShotSeq {n : ℕ} {V : Type} (S : SeqExec n V) : Prop :=
  (S.map Prod.fst).Nodup

/-- Validity and `k`-agreement specification for a one-shot `(n, k)`-set agreement task
`T : PortedSpec n V` (`OneShotSeq` executions only). -/
structure ValidSATaskSpec (n k : ℕ) (V : Type) [DecidableEq V] (T : PortedSpec n V) : Prop where
  -- At least one port exists.
  hn : 1 ≤ n
  -- Set-agreement bound is at least one.
  hk : 1 ≤ k
  -- Every valid one-shot sequential execution satisfies validity.
  oneshot_validity : ∀ S, validSeq T S → OneShotSeq S → SeqValidity S
  -- Every valid one-shot sequential execution satisfies `k`-agreement.
  oneshot_agreement : ∀ S, validSeq T S → OneShotSeq S → SeqKAgreement k S

/-- Every `(n, k)`-DLSA object specification induces a valid one-shot `(n, k)`-SA task
specification. -/
theorem dlsa_to_validSATaskSpec {n k : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n k V) :
    ValidSATaskSpec n k V O.toPortedSpec where
  hn := O.hn
  hk := O.hk
  oneshot_validity S hS _ := O.seq_validity S hS
  oneshot_agreement S hS _ := O.seq_agreement S hS

/-- Explicit `(n, 2)`-set agreement witness `A*_{n,2}` (`aStarPortedSpec`): the first and second
callers receive their own proposals, and every subsequent caller receives the first caller's
proposal. -/
def aStarPortedSpec (n : ℕ) (V : Type) : PortedSpec n V where
  Dom := Option V × ℕ
  init := (none, 0)
  spec s pv :=
    match s.1, s.2 with
    | none, _ => ((some pv.2, 1), pv.2)
    | some v0, 0 => ((some v0, 1), v0)
    | some v0, 1 => ((some v0, 2), pv.2)
    | some v0, c + 2 => ((some v0, c + 3), v0)

/-- `aStarPortedSpec` is oblivious: its transition never inspects the invocation port. -/
theorem aStar_isOblivious (n : ℕ) (V : Type) : IsOblivious (aStarPortedSpec n V) := by
  intro S₁ S₂ hstrip
  suffices h : ∀ s S₁ S₂, stripPorts S₁ = stripPorts S₂ →
      (validSeqFrom (aStarPortedSpec n V) s S₁ ↔ validSeqFrom (aStarPortedSpec n V) s S₂) from
    h (aStarPortedSpec n V).init S₁ S₂ hstrip
  intro s S₁
  induction S₁ generalizing s with
  | nil =>
    intro S₂ hst
    cases S₂ with
    | nil => exact Iff.rfl
    | cons _ _ => simp [stripPorts] at hst
  | cons t₁ rest₁ ih =>
    intro S₂ hst
    cases S₂ with
    | nil => simp [stripPorts] at hst
    | cons t₂ rest₂ =>
      rcases t₁ with ⟨p₁, v₁, u₁⟩
      rcases t₂ with ⟨p₂, v₂, u₂⟩
      simp only [stripPorts, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hst
      rcases hst with ⟨⟨rfl, rfl⟩, hrest⟩
      have hSpec : ∀ q₁ q₂ v, (aStarPortedSpec n V).spec s (q₁, v) =
          (aStarPortedSpec n V).spec s (q₂, v) := by
        intro q₁ q₂ v
        rcases s with ⟨ov, c⟩
        cases ov with
        | none => rfl
        | some v0 => cases c with | zero => rfl | succ c' => cases c' <;> rfl
      simp only [validSeqFrom]
      rw [hSpec p₁ p₂ v₁]
      exact and_congr Iff.rfl (ih _ rest₂ hrest)

private theorem aStar_validSeqFrom_props {n : ℕ} {V : Type} :
    ∀ (s : Option V × ℕ) (S : SeqExec n V) (seen : List V),
      (∀ v0, s.1 = some v0 → v0 ∈ seen) →
      (∀ v0, s = (some v0, 0) → validSeqFrom (aStarPortedSpec n V) s S → False) →
      validSeqFrom (aStarPortedSpec n V) s S →
      SeqValidityFrom seen S ∧
      match s with
      | (none, _) =>
        match S with
        | [] => True
        | a :: [] => a.2.2 = a.2.1
        | a :: b :: rest => a.2.2 = a.2.1 ∧ b.2.2 = b.2.1 ∧ ∀ t ∈ rest, t.2.2 = a.2.1
      | (some _, 0) => True
      | (some v0, 1) =>
        match S with
        | [] => True
        | b :: rest => b.2.2 = b.2.1 ∧ ∀ t ∈ rest, t.2.2 = v0
      | (some v0, _c + 2) => ∀ t ∈ S, t.2.2 = v0
  | s, [], seen, _, _, _ => by
    refine ⟨trivial, ?_⟩
    rcases s with ⟨ov, c⟩
    cases ov with
    | none => simp
    | some v0 =>
      cases c with
      | zero => simp
      | succ c' => cases c' <;> simp
  | (none, c), (p, v, u) :: rest, seen, _, _, hval => by
    simp only [validSeqFrom, aStarPortedSpec] at hval
    rcases hval with ⟨rfl, hrest⟩
    have ih := aStar_validSeqFrom_props (some v, 1) rest (v :: seen)
      (fun w hw => by injection hw with hwu; subst hwu; exact List.mem_cons_self)
      (fun w hw => by cases hw) hrest
    refine ⟨⟨Or.inl rfl, ih.1⟩, ?_⟩
    cases rest with
    | nil => rfl
    | cons b rest' =>
      rcases b with ⟨pb, vb, ub⟩
      exact ⟨rfl, ih.2⟩
  | (some v0, 0), _ :: _, _, _, hno0, hval => False.elim (hno0 v0 rfl hval)
  | (some v0, 1), (p, v, u) :: rest, seen, hseen, _, hval => by
    simp only [validSeqFrom, aStarPortedSpec] at hval
    rcases hval with ⟨rfl, hrest⟩
    have hv0 := hseen v0 rfl
    have ih := aStar_validSeqFrom_props (some v0, 2) rest (v :: seen)
      (fun w hw => by injection hw with hweq; subst hweq; exact List.mem_cons_of_mem v hv0)
      (fun w hw => by cases hw) hrest
    exact ⟨⟨Or.inl rfl, ih.1⟩, rfl, ih.2⟩
  | (some v0, c + 2), (p, v, u) :: rest, seen, hseen, _, hval => by
    simp only [validSeqFrom, aStarPortedSpec] at hval
    rcases hval with ⟨rfl, hrest⟩
    have hv0 := hseen v0 rfl
    have ih := aStar_validSeqFrom_props (some v0, c + 3) rest (v :: seen)
      (fun w hw => by injection hw with hweq; subst hweq; exact List.mem_cons_of_mem v hv0)
      (fun w hw => by cases hw) hrest
    refine ⟨⟨Or.inr hv0, ih.1⟩, fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht'
    · rfl
    · exact ih.2 t ht'

/-- `aStarPortedSpec n V` forms a valid oblivious `(n, k)`-DLSA object for all `n ≥ 1`, `k ≥ 2`. -/
def aStarDLSASpec (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) (V : Type) [DecidableEq V] :
    DLSASpec n k V where
  toPortedSpec := aStarPortedSpec n V
  hn := hn
  hk := by omega
  seq_validity S hS :=
    (aStar_validSeqFrom_props (none, 0) S [] (fun _ h => by cases h) (fun _ h => by cases h) hS).1
  seq_agreement S hS := by
    have hp := (aStar_validSeqFrom_props (none, 0) S []
      (fun _ h => by cases h) (fun _ h => by cases h) hS).2
    cases S with
    | nil => simp [SeqKAgreement]
    | cons a rest =>
      cases rest with
      | nil => exact le_trans (by simp) hk
      | cons b rest' =>
        simp only at hp
        have hsub : (((a :: b :: rest').map (·.2.2)).toFinset : Finset V) ⊆ {a.2.2, b.2.2} := by
          intro x hx
          simp only [List.mem_toFinset, List.mem_map] at hx
          rcases hx with ⟨t, ht, rfl⟩
          rcases List.mem_cons.1 ht with rfl | ht
          · simp
          · rcases List.mem_cons.1 ht with rfl | ht
            · simp
            · rw [hp.2.2 t ht, hp.1]; simp
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_le_two hk)

/-- `aStarPortedSpec` satisfies `ValidSATaskSpec n k V` for every `n ≥ 1`, `k ≥ 2`. -/
theorem aStar_validSATaskSpec (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) (V : Type) [DecidableEq V] :
    ValidSATaskSpec n k V (aStarPortedSpec n V) :=
  dlsa_to_validSATaskSpec (aStarDLSASpec n k hn hk V)

/-- Actions available to a process using shared registers and copies of a one-shot `(n, k)`-SA
task (`TaskCopy`). -/
inductive TwoProcTaskAct (TaskCopy V RegIdx RegVal : Type) where
  | writeReg (r : RegIdx) (val : RegVal)
  | readReg (r : RegIdx)
  | invTask (copy : TaskCopy) (val : V)
  | waitTask (copy : TaskCopy)
  | decide (val : V)
  | halted

/-- Two-process protocol accessing shared registers and copies of a one-shot `(n, k)`-SA task
via dedicated distinct process ports `portOf 0 ≠ portOf 1`. -/
structure TwoProcSATaskProto (n : ℕ) (TaskCopy V RegIdx RegVal : Type) where
  -- Per-process local state.
  State : Type
  -- Fixed distinct port assigned to each process for task invocations.
  portOf : Fin 2 → Fin n
  -- The two process ports are distinct.
  portOf_inj : portOf 0 ≠ portOf 1
  -- Initial register map.
  initReg : RegIdx → RegVal
  -- Initial local state given process ID and input proposal.
  initState : Fin 2 → V → State
  -- Write-once local decision value.
  decided : State → Option V
  -- Next action poised by process `pid`.
  nextAct : Fin 2 → State → TwoProcTaskAct TaskCopy V RegIdx RegVal
  -- Local state update (`none` for simple actions, `some (inl rv)` for `readReg`,
  -- `some (inr u)` for `waitTask`).
  stepFn : Fin 2 → State → Option (Sum RegVal V) → State
  -- Decision monotonicity across `stepFn`.
  stepFn_decided_mono : ∀ pid s res v, decided s = some v → decided (stepFn pid s res) = some v

/-- Global configuration of a `TwoProcSATaskProto` accessing task copies `TaskCopy`. -/
structure TwoProcSATaskConfig {n : ℕ} {TaskCopy V RegIdx RegVal : Type}
    (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal) where
  -- Shared atomic registers.
  regs : RegIdx → RegVal
  -- Per-process local state.
  procState : Fin 2 → P.State
  -- Active pending task call per process, if any.
  pending : Fin 2 → Option (ℕ × TaskCopy × V)
  -- Per-process per-copy invocation guard ensuring each process calls each task copy at most once.
  called : Fin 2 → TaskCopy → Bool
  -- Fresh global event ID counter.
  nextId : ℕ
  -- Chronological event log per task copy.
  hist : TaskCopy → List (ObjEvent n V)

/-- Initial configuration of `TwoProcSATaskProto` on input vector `inp`. -/
def TwoProcSATaskProto.initConfig {n : ℕ} {TaskCopy V RegIdx RegVal : Type}
    (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal) (inp : Fin 2 → V) :
    TwoProcSATaskConfig P where
  regs := P.initReg
  procState := fun pid => P.initState pid (inp pid)
  pending := fun _ => none
  called := fun _ _ => false
  nextId := 0
  hist _ := []

/-- Execute one atomic step of `TwoProcSATaskProto`. -/
def TwoProcSATaskProto.step {n : ℕ} {TaskCopy V RegIdx RegVal : Type}
    [DecidableEq TaskCopy] [DecidableEq RegIdx]
    (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal)
    (C : TwoProcSATaskConfig P) (e : Fin 2 × Option V) : TwoProcSATaskConfig P :=
  let pid := e.1
  let s := C.procState pid
  match P.decided s with
  | some _ => C
  | none =>
    match P.nextAct pid s with
    | .writeReg r val =>
      { C with
        regs := Function.update C.regs r val
        procState := Function.update C.procState pid (P.stepFn pid s none) }
    | .readReg r =>
      { C with
        procState := Function.update C.procState pid (P.stepFn pid s (some (.inl (C.regs r)))) }
    | .invTask copy val =>
      { C with
        procState := Function.update C.procState pid (P.stepFn pid s none)
        pending := Function.update C.pending pid (some (C.nextId, copy, val))
        called := Function.update C.called pid (Function.update (C.called pid) copy true)
        nextId := C.nextId + 1
        hist := Function.update C.hist copy (C.hist copy ++ [.inv C.nextId (P.portOf pid) val]) }
    | .waitTask copy =>
      match C.pending pid, e.2 with
      | some (id, c, _), some u =>
        if c = copy then
          { C with
            procState := Function.update C.procState pid (P.stepFn pid s (some (.inr u)))
            pending := Function.update C.pending pid none
            hist := Function.update C.hist copy (C.hist copy ++ [.resp id (P.portOf pid) u]) }
        else C
      | _, _ => C
    | .decide _ =>
      { C with procState := Function.update C.procState pid (P.stepFn pid s none) }
    | .halted => C

/-- Admissibility condition for `TwoProcSATaskProto` over task specification `T`: each copy
enforces one-shot invocation per process and Footnote-2 linearizability against `T`. -/
def TwoProcSATaskProto.StepEnabled {n : ℕ} {TaskCopy V RegIdx RegVal : Type}
    [DecidableEq TaskCopy] [DecidableEq RegIdx]
    (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal) (T : PortedSpec n V)
    (C : TwoProcSATaskConfig P) (e : Fin 2 × Option V) : Prop :=
  let pid := e.1
  let s := C.procState pid
  match P.decided s with
  | some _ => e.2 = none
  | none =>
    match P.nextAct pid s with
    | .invTask copy _ =>
      e.2 = none ∧ C.pending pid = none ∧ C.called pid copy = false
    | .waitTask copy =>
      (∃ id v u, C.pending pid = some (id, copy, v) ∧ e.2 = some u) ∧
      Nonempty (Footnote2LinWitness T [] ((P.step C e).hist copy))
    | _ => e.2 = none

/-- Admissible reachable configuration of `TwoProcSATaskProto`. -/
inductive TwoProcSATaskProto.ReachableAdm {n : ℕ} {TaskCopy V RegIdx RegVal : Type}
    [DecidableEq TaskCopy] [DecidableEq RegIdx]
    (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal) (T : PortedSpec n V)
    (inp : Fin 2 → V) : TwoProcSATaskConfig P → Prop where
  | init : ReachableAdm P T inp (P.initConfig inp)
  | step {C : TwoProcSATaskConfig P} (e : Fin 2 × Option V) :
      ReachableAdm P T inp C → P.StepEnabled T C e →
      ReachableAdm P T inp (P.step C e)

/-- Wait-freedom for `TwoProcSATaskProto` over task `T`. -/
def TwoProcSATaskProto.WaitFree {n : ℕ} {TaskCopy V RegIdx RegVal : Type}
    [DecidableEq TaskCopy] [DecidableEq RegIdx]
    (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal) (T : PortedSpec n V) : Prop :=
  ∀ (inp : Fin 2 → V) (run : ℕ → Fin 2 × Option V) (Cseq : ℕ → TwoProcSATaskConfig P),
    Cseq 0 = P.initConfig inp →
    (∀ t, P.StepEnabled T (Cseq t) (run t) ∧ Cseq (t + 1) = P.step (Cseq t) (run t)) →
    ∀ p : Fin 2, (∀ k, ∃ t ≥ k, (run t).1 = p) →
      ∃ t, (P.decided ((Cseq t).procState p)).isSome

/-- Full 2-consensus specification for a `TwoProcSATaskProto` over task `T`. -/
structure TwoProcSATaskProto.Solves2Consensus {n : ℕ} {TaskCopy V RegIdx RegVal : Type}
    [DecidableEq TaskCopy] [DecidableEq RegIdx]
    (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal) (T : PortedSpec n V) : Prop where
  -- Agreement: no two processes decide distinct values.
  agreement : ∀ inp C p q u v, P.ReachableAdm T inp C →
    P.decided (C.procState p) = some u → P.decided (C.procState q) = some v → u = v
  -- Validity: every decided value equals an input value.
  validity : ∀ inp C p v, P.ReachableAdm T inp C →
    P.decided (C.procState p) = some v → v = inp 0 ∨ v = inp 1
  -- Wait-freedom: every infinitely active process decides.
  waitFree : P.WaitFree T

/-- One-shot task protocol discipline: in any admissible execution over `T`, `P` never attempts a
second invocation of the same `TaskCopy` by the same process, and never waits on a `TaskCopy`
unless it currently has a pending invocation on that `TaskCopy`. -/
def TwoProcSATaskProto.OneShotDisciplined {n : ℕ} {TaskCopy V RegIdx RegVal : Type}
    [DecidableEq TaskCopy] [DecidableEq RegIdx]
    (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal) (T : PortedSpec n V) : Prop :=
  ∀ inp C pid, P.ReachableAdm T inp C → P.decided (C.procState pid) = none →
    (∀ copy val, P.nextAct pid (C.procState pid) = .invTask copy val →
      C.pending pid = none ∧ C.called pid copy = false) ∧
    (∀ copy, P.nextAct pid (C.procState pid) = .waitTask copy →
      ∃ id v, C.pending pid = some (id, copy, v))

private abbrev rwOfSATask {n : ℕ} {TaskCopy V RegIdx RegVal : Type} [DecidableEq TaskCopy]
    (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal) :
    TwoProcRWProto V RegIdx RegVal where
  State := P.State × V × (TaskCopy → Option V)
  initReg := P.initReg
  initState pid v := (P.initState pid v, v, fun _ => none)
  decided st := P.decided st.1
  nextAct pid st :=
    match P.nextAct pid st.1 with
    | .writeReg r val => .writeReg r val
    | .readReg r => .readReg r
    | .invTask _ _ => .decide st.2.1
    | .waitTask _ => .decide st.2.1
    | .decide val => .decide val
    | .halted => .halted
  stepFn pid st res :=
    match P.nextAct pid st.1 with
    | .writeReg _ _ => (P.stepFn pid st.1 none, st.2)
    | .readReg _ => (P.stepFn pid st.1 (res.map Sum.inl), st.2)
    | .invTask copy val =>
      (P.stepFn pid st.1 none, st.2.1, Function.update st.2.2 copy (some val))
    | .waitTask copy =>
      (P.stepFn pid st.1 ((st.2.2 copy).map Sum.inr), st.2)
    | .decide _ => (P.stepFn pid st.1 none, st.2)
    | .halted => st
  stepFn_decided_mono pid st res v hd := by
    cases P.nextAct pid st.1 <;> dsimp only <;>
      try exact P.stepFn_decided_mono pid st.1 _ v hd
    exact hd

private def histInvSteps {n : ℕ} {V : Type} : List (ObjEvent n V) → List (ℕ × Fin n × V × V)
  | [] => []
  | .inv id pt v :: rest => (id, pt, v, v) :: histInvSteps rest
  | .resp _ _ _ :: rest => histInvSteps rest

private theorem histInvSteps_append {n : ℕ} {V : Type} (H₁ H₂ : List (ObjEvent n V)) :
    histInvSteps (H₁ ++ H₂) = histInvSteps H₁ ++ histInvSteps H₂ := by
  induction H₁ with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [histInvSteps, ih]

private theorem aStar_validSeq_le2_id {n : ℕ} {V : Type} (l : List (ℕ × Fin n × V × V))
    (hlen : l.length ≤ 2) (hid : ∀ e ∈ l, e.2.2.2 = e.2.2.1) :
    validSeq (aStarPortedSpec n V) (l.map Prod.snd) := by
  cases l with
  | nil => simp [validSeq, validSeqFrom]
  | cons e₁ rest =>
    cases rest with
    | nil =>
      have h1 := hid e₁ List.mem_cons_self
      simp [validSeq, validSeqFrom, aStarPortedSpec, h1]
    | cons e₂ rest' =>
      cases rest' with
      | nil =>
        have h1 := hid e₁ List.mem_cons_self
        have h2 := hid e₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp [validSeq, validSeqFrom, aStarPortedSpec, h1, h2]
      | cons _ _ => simp at hlen

private structure SATaskSim {n : ℕ} {TaskCopy V RegIdx RegVal : Type}
    [DecidableEq TaskCopy] [DecidableEq RegIdx]
    (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal) (inp : Fin 2 → V)
    (C_rw : TwoProcRWConfig (rwOfSATask P)) (C_t : TwoProcSATaskConfig P) : Prop where
  reach : P.ReachableAdm (aStarPortedSpec n V) inp C_t
  regsEq : C_t.regs = C_rw.regs
  stateEq : ∀ pid : Fin 2, C_t.procState pid = (C_rw.procState pid).1
  calledEq : ∀ pid copy, C_t.called pid copy = ((C_rw.procState pid).2.2 copy).isSome
  pendEq : ∀ pid id copy v, C_t.pending pid = some (id, copy, v) →
    (C_rw.procState pid).2.2 copy = some v ∧
    .inv id (P.portOf pid) v ∈ C_t.hist copy ∧
    (∀ pt' u', .resp id pt' u' ∉ C_t.hist copy)
  histInv : ∀ copy,
    (∀ id pt v, .inv id pt v ∈ C_t.hist copy →
      id < C_t.nextId ∧ (pt = P.portOf 0 ∨ pt = P.portOf 1)) ∧
    (∀ q id v, .inv id (P.portOf q) v ∈ C_t.hist copy → C_t.called q copy = true) ∧
    (∀ id₁ id₂ pt v₁ v₂, .inv id₁ pt v₁ ∈ C_t.hist copy → .inv id₂ pt v₂ ∈ C_t.hist copy →
      id₁ = id₂) ∧
    (∀ id pt u, .resp id pt u ∈ C_t.hist copy → .inv id pt u ∈ C_t.hist copy) ∧
    ((histInvSteps (C_t.hist copy)).map Prod.fst).Nodup ∧
    (∀ a b, Precedes (C_t.hist copy) a b →
      ListBefore ((histInvSteps (C_t.hist copy)).map Prod.fst) a b)

private theorem aStar_histInv_linWitness {n : ℕ} {TaskCopy V RegIdx RegVal : Type}
    [DecidableEq TaskCopy] [DecidableEq RegIdx]
    (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal)
    {H : List (ObjEvent n V)}
    (h1 : ∀ id pt v, .inv id pt v ∈ H → pt = P.portOf 0 ∨ pt = P.portOf 1)
    (h2 : ∀ id₁ id₂ pt v₁ v₂, .inv id₁ pt v₁ ∈ H → .inv id₂ pt v₂ ∈ H → id₁ = id₂)
    (h3 : ∀ id pt u, .resp id pt u ∈ H → .inv id pt u ∈ H)
    (hNodup : ((histInvSteps H).map Prod.fst).Nodup)
    (h4 : ∀ a b, Precedes H a b → ListBefore ((histInvSteps H).map Prod.fst) a b) :
    Nonempty (Footnote2LinWitness (aStarPortedSpec n V) [] H) := by
  have hInvMem : ∀ e ∈ histInvSteps H, .inv e.1 e.2.1 e.2.2.1 ∈ H ∧ e.2.2.2 = e.2.2.1 := by
    intro e he
    clear h1 h2 h3 hNodup h4
    induction H with
    | nil => simp [histInvSteps] at he
    | cons ev rest ih =>
      cases ev with
      | resp _ _ _ =>
        simp only [histInvSteps] at he
        obtain ⟨hm, heq⟩ := ih he
        exact ⟨List.mem_cons_of_mem _ hm, heq⟩
      | inv id pt v =>
        simp only [histInvSteps] at he
        rcases List.mem_cons.1 he with rfl | he'
        · exact ⟨List.mem_cons_self, rfl⟩
        · obtain ⟨hm, heq⟩ := ih he'
          exact ⟨List.mem_cons_of_mem _ hm, heq⟩
  have hLen : (histInvSteps H).length ≤ 2 := by
    cases hls : histInvSteps H with
    | nil => simp
    | cons e₁ r₁ =>
      cases r₁ with
      | nil => simp
      | cons e₂ r₂ =>
        cases r₂ with
        | nil => simp
        | cons e₃ r₃ =>
          exfalso
          have hm1 : e₁ ∈ histInvSteps H := hls ▸ List.mem_cons_self
          have hm2 : e₂ ∈ histInvSteps H := hls ▸ List.mem_cons_of_mem _ List.mem_cons_self
          have hm3 : e₃ ∈ histInvSteps H :=
            hls ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hnd1 : e₁.1 ≠ e₂.1 := by
            have := hNodup; rw [hls, List.map_cons, List.nodup_cons] at this
            intro heq; exact this.1 (heq ▸ List.mem_cons_self)
          have hnd13 : e₁.1 ≠ e₃.1 := by
            have := hNodup; rw [hls, List.map_cons, List.nodup_cons] at this
            intro heq; exact this.1 (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have hnd23 : e₂.1 ≠ e₃.1 := by
            have := hNodup; rw [hls, List.map_cons, List.nodup_cons, List.map_cons,
              List.nodup_cons] at this
            intro heq; exact this.2.1 (heq ▸ List.mem_cons_self)
          rcases h1 e₁.1 e₁.2.1 e₁.2.2.1 (hInvMem e₁ hm1).1 with hp1 | hp1 <;>
            rcases h1 e₂.1 e₂.2.1 e₂.2.2.1 (hInvMem e₂ hm2).1 with hp2 | hp2 <;>
            rcases h1 e₃.1 e₃.2.1 e₃.2.2.1 (hInvMem e₃ hm3).1 with hp3 | hp3
          · exact hnd1 (h2 e₁.1 e₂.1 (P.portOf 0) e₁.2.2.1 e₂.2.2.1
              (hp1 ▸ (hInvMem e₁ hm1).1) (hp2 ▸ (hInvMem e₂ hm2).1))
          · exact hnd1 (h2 e₁.1 e₂.1 (P.portOf 0) e₁.2.2.1 e₂.2.2.1
              (hp1 ▸ (hInvMem e₁ hm1).1) (hp2 ▸ (hInvMem e₂ hm2).1))
          · exact hnd13 (h2 e₁.1 e₃.1 (P.portOf 0) e₁.2.2.1 e₃.2.2.1
              (hp1 ▸ (hInvMem e₁ hm1).1) (hp3 ▸ (hInvMem e₃ hm3).1))
          · exact hnd23 (h2 e₂.1 e₃.1 (P.portOf 1) e₂.2.2.1 e₃.2.2.1
              (hp2 ▸ (hInvMem e₂ hm2).1) (hp3 ▸ (hInvMem e₃ hm3).1))
          · exact hnd23 (h2 e₂.1 e₃.1 (P.portOf 0) e₂.2.2.1 e₃.2.2.1
              (hp2 ▸ (hInvMem e₂ hm2).1) (hp3 ▸ (hInvMem e₃ hm3).1))
          · exact hnd13 (h2 e₁.1 e₃.1 (P.portOf 1) e₁.2.2.1 e₃.2.2.1
              (hp1 ▸ (hInvMem e₁ hm1).1) (hp3 ▸ (hInvMem e₃ hm3).1))
          · exact hnd1 (h2 e₁.1 e₂.1 (P.portOf 1) e₁.2.2.1 e₂.2.2.1
              (hp1 ▸ (hInvMem e₁ hm1).1) (hp2 ▸ (hInvMem e₂ hm2).1))
          · exact hnd1 (h2 e₁.1 e₂.1 (P.portOf 1) e₁.2.2.1 e₂.2.2.1
              (hp1 ▸ (hInvMem e₁ hm1).1) (hp2 ▸ (hInvMem e₂ hm2).1))
  refine ⟨{
    linSteps := histInvSteps H
    nodup_ids := hNodup
    inv_mem := fun e he => (hInvMem e he).1
    resp_mem := fun id pt u hu => by
      have hi := h3 id pt u hu
      refine ⟨u, ?_⟩
      clear h1 h2 h3 h4 hNodup hInvMem hLen hu
      induction H with
      | nil => simp at hi
      | cons ev rest ih =>
        rcases List.mem_cons.1 hi with rfl | hi'
        · exact List.mem_cons_self
        · cases ev <;> [exact List.mem_cons_of_mem _ (ih hi'); exact ih hi']
    seq_valid := by
      simpa using aStar_validSeq_le2_id (histInvSteps H) hLen (fun e he => (hInvMem e he).2)
    real_time := fun e₁ _ e₂ _ hp => h4 e₁.1 e₂.1 hp
  }⟩

private theorem exists_inv_of_mem_histInvSteps_fst {n : ℕ} {V : Type}
    {H : List (ObjEvent n V)} {id : ℕ} (ha : id ∈ (histInvSteps H).map Prod.fst) :
    ∃ pt v, .inv id pt v ∈ H := by
  induction H with
  | nil => simp [histInvSteps] at ha
  | cons ev rest ih =>
    cases ev with
    | resp _ _ _ =>
      obtain ⟨pt, v, hm⟩ := ih ha
      exact ⟨pt, v, List.mem_cons_of_mem _ hm⟩
    | inv i pt v =>
      simp only [histInvSteps, List.map_cons, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact ⟨pt, v, List.mem_cons_self⟩
      · obtain ⟨pt', v', hm⟩ := ih ha'
        exact ⟨pt', v', List.mem_cons_of_mem _ hm⟩

private theorem mem_histInvSteps_fst_of_mem_inv {n : ℕ} {V : Type}
    {H : List (ObjEvent n V)} {id : ℕ} {pt : Fin n} {v : V}
    (hinv : .inv id pt v ∈ H) : id ∈ (histInvSteps H).map Prod.fst := by
  induction H with
  | nil => simp at hinv
  | cons ev rest ih =>
    rcases List.mem_cons.1 hinv with rfl | hinv'
    · exact List.mem_cons_self
    · cases ev <;> [exact List.mem_cons_of_mem _ (ih hinv'); exact ih hinv']

private theorem inv_mem_histInvSteps {n : ℕ} {V : Type}
    {H : List (ObjEvent n V)} {id : ℕ} {pt : Fin n} {v : V}
    (hm : .inv id pt v ∈ H) : (id, pt, v, v) ∈ histInvSteps H := by
  induction H with
  | nil => simp at hm
  | cons ev rest ih =>
    rcases List.mem_cons.1 hm with rfl | hm'
    · exact List.mem_cons_self
    · cases ev <;> [exact List.mem_cons_of_mem _ (ih hm'); exact ih hm']

private theorem eq_of_nodup_map_fst {α β : Type} {xs : List (α × β)}
    (hnd : (xs.map Prod.fst).Nodup) {x y : α × β}
    (hx : x ∈ xs) (hy : y ∈ xs) (hfst : x.1 = y.1) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons z rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.1 hx with rfl | hx' <;>
      rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact False.elim (hnd.1 ⟨y, hy', hfst.symm⟩)
    · exact False.elim (hnd.1 ⟨x, hx', hfst⟩)
    · exact ih hnd.2 hx' hy'

private theorem saTask_sim_step {n : ℕ} {TaskCopy V RegIdx RegVal : Type}
    [DecidableEq TaskCopy] [DecidableEq RegIdx]
    {P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal}
    (hDisc : P.OneShotDisciplined (aStarPortedSpec n V)) {inp : Fin 2 → V}
    {C_rw : TwoProcRWConfig (rwOfSATask P)} {C_t : TwoProcSATaskConfig P}
    (hSim : SATaskSim P inp C_rw C_t) (pid : Fin 2) :
    ∃ respOpt : Option V,
      P.StepEnabled (aStarPortedSpec n V) C_t (pid, respOpt) ∧
      SATaskSim P inp ((rwOfSATask P).step C_rw pid) (P.step C_t (pid, respOpt)) := by
  have hPid01 : P.portOf pid = P.portOf 0 ∨ P.portOf pid = P.portOf 1 := by
    have h01 : pid = 0 ∨ pid = 1 := by omega
    rcases h01 with rfl | rfl <;> simp
  cases hdec : P.decided (C_t.procState pid) with
  | some w =>
    refine ⟨none, ?_, ?_⟩
    · simp [TwoProcSATaskProto.StepEnabled, hdec]
    · have hdecRW : P.decided (C_rw.procState pid).1 = some w := by
        rw [← hSim.stateEq pid]; exact hdec
      have hStepRW : (rwOfSATask P).step C_rw pid = C_rw := by
        dsimp only [TwoProcRWProto.step]
        rw [hdecRW]
      have hStepT : P.step C_t (pid, none) = C_t := by
        simp [TwoProcSATaskProto.step, hdec]
      rw [hStepRW, hStepT]; exact hSim
  | none =>
    have hdecRW : (rwOfSATask P).decided (C_rw.procState pid) = none := by
      simpa [rwOfSATask, ← hSim.stateEq pid] using hdec
    have hDis := hDisc inp C_t pid hSim.reach hdec
    cases hact : P.nextAct pid (C_t.procState pid) with
    | writeReg r val =>
      have hStepRW : (rwOfSATask P).step C_rw pid =
          { regs := Function.update C_rw.regs r val
            procState := Function.update C_rw.procState pid
              (P.stepFn pid (C_t.procState pid) none, (C_rw.procState pid).2) } := by
        rw [TwoProcRWProto.step, hdecRW]
        simp only [rwOfSATask, ← hSim.stateEq pid, hact]
      have hStepT : P.step C_t (pid, none) =
          { regs := Function.update C_t.regs r val
            procState := Function.update C_t.procState pid (P.stepFn pid (C_t.procState pid) none)
            called := C_t.called, pending := C_t.pending, hist := C_t.hist
            nextId := C_t.nextId } := by
        simp only [TwoProcSATaskProto.step, hdec, hact]
      refine ⟨none, ?_, ?_⟩
      · simp [TwoProcSATaskProto.StepEnabled, hdec, hact]
      · refine ⟨.step (pid, none) hSim.reach (by simp [TwoProcSATaskProto.StepEnabled, hdec, hact]),
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [hStepRW, hStepT, hSim.regsEq]
        · intro q; rw [hStepRW, hStepT]
          by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self]
          · simp [Function.update_of_ne hqp, hSim.stateEq q]
        · intro q copy; rw [hStepRW, hStepT]
          by_cases hqp : q = pid
          · subst hqp; simp only [Function.update_self]; exact hSim.calledEq q copy
          · simp only [Function.update_of_ne hqp]; exact hSim.calledEq q copy
        · intro q id copy v hq
          rw [hStepT] at hq
          obtain ⟨hv1, hv2, hv3⟩ := hSim.pendEq q id copy v hq
          refine ⟨?_, ?_, ?_⟩
          · rw [hStepRW]
            by_cases hqp : q = pid
            · subst hqp; simpa [Function.update_self] using hv1
            · simpa [Function.update_of_ne hqp] using hv1
          · rw [hStepT]; exact hv2
          · intro pt' u' hm; rw [hStepT] at hm; exact hv3 pt' u' hm
        · intro copy; rw [hStepT]; exact hSim.histInv copy
    | readReg r =>
      have hStepRW : (rwOfSATask P).step C_rw pid =
          { regs := C_rw.regs
            procState := Function.update C_rw.procState pid
              (P.stepFn pid (C_t.procState pid) (some (Sum.inl (C_rw.regs r))),
               (C_rw.procState pid).2) } := by
        rw [TwoProcRWProto.step, hdecRW]
        simp only [rwOfSATask, ← hSim.stateEq pid, hact, Option.map_some]
      have hStepT : P.step C_t (pid, none) =
          { regs := C_t.regs
            procState := Function.update C_t.procState pid
              (P.stepFn pid (C_t.procState pid) (some (Sum.inl (C_t.regs r))))
            called := C_t.called, pending := C_t.pending, hist := C_t.hist
            nextId := C_t.nextId } := by
        simp only [TwoProcSATaskProto.step, hdec, hact]
      refine ⟨none, ?_, ?_⟩
      · simp [TwoProcSATaskProto.StepEnabled, hdec, hact]
      · refine ⟨.step (pid, none) hSim.reach (by simp [TwoProcSATaskProto.StepEnabled, hdec, hact]),
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [hStepRW, hStepT, hSim.regsEq]
        · intro q; rw [hStepRW, hStepT]
          by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self, hSim.regsEq]
          · simp [Function.update_of_ne hqp, hSim.stateEq q]
        · intro q copy; rw [hStepRW, hStepT]
          by_cases hqp : q = pid
          · subst hqp; simp only [Function.update_self]; exact hSim.calledEq q copy
          · simp only [Function.update_of_ne hqp]; exact hSim.calledEq q copy
        · intro q id copy v hq
          rw [hStepT] at hq
          obtain ⟨hv1, hv2, hv3⟩ := hSim.pendEq q id copy v hq
          refine ⟨?_, ?_, ?_⟩
          · rw [hStepRW]
            by_cases hqp : q = pid
            · subst hqp; simpa [Function.update_self] using hv1
            · simpa [Function.update_of_ne hqp] using hv1
          · rw [hStepT]; exact hv2
          · intro pt' u' hm; rw [hStepT] at hm; exact hv3 pt' u' hm
        · intro copy; rw [hStepT]; exact hSim.histInv copy
    | decide val =>
      have hStepRW : (rwOfSATask P).step C_rw pid =
          { regs := C_rw.regs
            procState := Function.update C_rw.procState pid
              (P.stepFn pid (C_t.procState pid) none, (C_rw.procState pid).2) } := by
        rw [TwoProcRWProto.step, hdecRW]
        simp only [rwOfSATask, ← hSim.stateEq pid, hact]
      have hStepT : P.step C_t (pid, none) =
          { regs := C_t.regs
            procState := Function.update C_t.procState pid (P.stepFn pid (C_t.procState pid) none)
            called := C_t.called, pending := C_t.pending, hist := C_t.hist
            nextId := C_t.nextId } := by
        simp only [TwoProcSATaskProto.step, hdec, hact]
      refine ⟨none, ?_, ?_⟩
      · simp [TwoProcSATaskProto.StepEnabled, hdec, hact]
      · refine ⟨.step (pid, none) hSim.reach (by simp [TwoProcSATaskProto.StepEnabled, hdec, hact]),
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [hStepRW, hStepT, hSim.regsEq]
        · intro q; rw [hStepRW, hStepT]
          by_cases hqp : q = pid
          · subst hqp; simp [Function.update_self]
          · simp [Function.update_of_ne hqp, hSim.stateEq q]
        · intro q copy; rw [hStepRW, hStepT]
          by_cases hqp : q = pid
          · subst hqp; simp only [Function.update_self]; exact hSim.calledEq q copy
          · simp only [Function.update_of_ne hqp]; exact hSim.calledEq q copy
        · intro q id copy v hq
          rw [hStepT] at hq
          obtain ⟨hv1, hv2, hv3⟩ := hSim.pendEq q id copy v hq
          refine ⟨?_, ?_, ?_⟩
          · rw [hStepRW]
            by_cases hqp : q = pid
            · subst hqp; simpa [Function.update_self] using hv1
            · simpa [Function.update_of_ne hqp] using hv1
          · rw [hStepT]; exact hv2
          · intro pt' u' hm; rw [hStepT] at hm; exact hv3 pt' u' hm
        · intro copy; rw [hStepT]; exact hSim.histInv copy
    | halted =>
      have hStepRW : (rwOfSATask P).step C_rw pid = C_rw := by
        rw [TwoProcRWProto.step, hdecRW]
        simp only [rwOfSATask, ← hSim.stateEq pid, hact]
      have hStepT : P.step C_t (pid, none) = C_t := by
        simp only [TwoProcSATaskProto.step, hdec, hact]
      refine ⟨none, ?_, ?_⟩
      · simp [TwoProcSATaskProto.StepEnabled, hdec, hact]
      · refine ⟨.step (pid, none) hSim.reach (by simp [TwoProcSATaskProto.StepEnabled, hdec, hact]),
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [hStepRW, hStepT, hSim.regsEq]
        · intro q; rw [hStepRW, hStepT]; exact hSim.stateEq q
        · intro q copy; rw [hStepRW, hStepT]; exact hSim.calledEq q copy
        · intro q id copy v hq
          rw [hStepT] at hq
          obtain ⟨hv1, hv2, hv3⟩ := hSim.pendEq q id copy v hq
          exact ⟨by rw [hStepRW]; exact hv1, by rw [hStepT]; exact hv2,
            fun pt' u' hm => by rw [hStepT] at hm; exact hv3 pt' u' hm⟩
        · intro copy; rw [hStepT]; exact hSim.histInv copy
    | invTask copy val =>
      obtain ⟨hPendNone, hCalledFalse⟩ := hDis.1 copy val hact
      have henT : P.StepEnabled (aStarPortedSpec n V) C_t (pid, none) := by
        simp [TwoProcSATaskProto.StepEnabled, hdec, hact, hPendNone, hCalledFalse]
      have hStepRW : (rwOfSATask P).step C_rw pid =
          { regs := C_rw.regs
            procState := Function.update C_rw.procState pid
              (P.stepFn pid (C_t.procState pid) none, (C_rw.procState pid).2.1,
               Function.update (C_rw.procState pid).2.2 copy (some val)) } := by
        rw [TwoProcRWProto.step, hdecRW]
        simp only [rwOfSATask, ← hSim.stateEq pid, hact]
      have hStepT : P.step C_t (pid, none) =
          { regs := C_t.regs
            procState := Function.update C_t.procState pid (P.stepFn pid (C_t.procState pid) none)
            called := Function.update C_t.called pid
              (Function.update (C_t.called pid) copy true)
            pending := Function.update C_t.pending pid (some (C_t.nextId, copy, val))
            hist := Function.update C_t.hist copy
              (C_t.hist copy ++ [.inv C_t.nextId (P.portOf pid) val])
            nextId := C_t.nextId + 1 } := by
        simp only [TwoProcSATaskProto.step, hdec, hact]
      refine ⟨none, henT, ?_⟩
      refine ⟨.step (pid, none) hSim.reach henT, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hStepRW, hStepT, hSim.regsEq]
      · intro q; rw [hStepRW, hStepT]
        by_cases hqp : q = pid
        · subst hqp; simp [Function.update_self]
        · simp [Function.update_of_ne hqp, hSim.stateEq q]
      · intro q c; rw [hStepRW, hStepT]
        by_cases hqp : q = pid
        · subst hqp
          by_cases hcc : c = copy
          · subst hcc; simp [Function.update_self]
          · simpa [Function.update_self, Function.update_of_ne hcc] using hSim.calledEq q c
        · simpa [Function.update_of_ne hqp] using hSim.calledEq q c
      · intro q id c v hq
        rw [hStepT] at hq
        by_cases hqp : q = pid
        · subst hqp
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, rfl, rfl⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [hStepRW]; simp
          · rw [hStepT]; simp [Function.update_self]
          · intro pt' u' hm
            rw [hStepT] at hm
            simp only [Function.update_self, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | hm
            · have hres := (hSim.histInv copy).2.2.2.1 C_t.nextId pt' u' hm
              have hlt := ((hSim.histInv copy).1 C_t.nextId pt' u' hres).1
              omega
            · cases hm
        · simp only [Function.update_of_ne hqp] at hq
          obtain ⟨hv1, hv2, hv3⟩ := hSim.pendEq q id c v hq
          refine ⟨?_, ?_, ?_⟩
          · rw [hStepRW]; simpa [Function.update_of_ne hqp] using hv1
          · rw [hStepT]
            by_cases hcc : c = copy
            · subst hcc; simp [Function.update_self, List.mem_append_left _ hv2]
            · simp [Function.update_of_ne hcc, hv2]
          · intro pt' u' hm
            rw [hStepT] at hm
            by_cases hcc : c = copy
            · subst hcc
              simp only [Function.update_self, List.mem_append, List.mem_singleton] at hm
              rcases hm with hm | hm
              · exact hv3 pt' u' hm
              · cases hm
            · simp only [Function.update_of_ne hcc] at hm
              exact hv3 pt' u' hm
      · intro c
        obtain ⟨hi1, hiCal, hi2, hi3, hiNd, hiPr⟩ := hSim.histInv c
        rw [hStepT]
        by_cases hcc : c = copy
        · subst hcc
          simp only [Function.update_self]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro id pt v hm
            rcases List.mem_append.1 hm with hm | hm
            · obtain ⟨hlt, hpt⟩ := hi1 id pt v hm
              exact ⟨Nat.lt_succ_of_lt hlt, hpt⟩
            · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
              rcases hm with ⟨rfl, rfl, rfl⟩
              exact ⟨Nat.lt_succ_self _, hPid01⟩
          · intro q id v hm
            rcases List.mem_append.1 hm with hm | hm
            · have hqold := hiCal q id v hm
              by_cases hqp : q = pid
              · subst hqp; simp [Function.update_self]
              · simp [Function.update_of_ne hqp, hqold]
            · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
              rcases hm with ⟨_, hpt, _⟩
              have hqp : q = pid := by
                by_contra hne
                have h01 : q = 0 ∨ q = 1 := by omega
                have hp01 : pid = 0 ∨ pid = 1 := by omega
                rcases h01 with rfl | rfl <;> rcases hp01 with rfl | rfl
                · exact hne rfl
                · exact P.portOf_inj hpt
                · exact P.portOf_inj hpt.symm
                · exact hne rfl
              subst hqp; simp [Function.update_self]
          · intro id₁ id₂ pt v₁ v₂ hm₁ hm₂
            have hNoSame : ∀ id' v', .inv id' (P.portOf pid) v' ∈ C_t.hist c → False := by
              intro id' v' hm'
              have hCal := hiCal pid id' v' hm'
              rw [hCalledFalse] at hCal
              cases hCal
            rcases List.mem_append.1 hm₁ with hm₁a | hm₁b <;>
              rcases List.mem_append.1 hm₂ with hm₂a | hm₂b
            · exact hi2 id₁ id₂ pt v₁ v₂ hm₁a hm₂a
            · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₂b
              rcases hm₂b with ⟨rfl, rfl, rfl⟩
              exact False.elim (hNoSame id₁ v₁ hm₁a)
            · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁b
              rcases hm₁b with ⟨rfl, rfl, rfl⟩
              exact False.elim (hNoSame id₂ v₂ hm₂a)
            · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁b hm₂b
              exact hm₁b.1.trans hm₂b.1.symm
          · intro id pt u hm
            rcases List.mem_append.1 hm with hm | hm
            · exact List.mem_append_left _ (hi3 id pt u hm)
            · simp at hm
          · rw [histInvSteps_append, histInvSteps, List.map_append, List.nodup_append]
            refine ⟨hiNd, List.nodup_singleton C_t.nextId, fun a ha b hb heq => ?_⟩
            simp only [histInvSteps, List.map_cons, List.map_nil, List.mem_singleton] at hb
            subst hb; subst heq
            rcases exists_inv_of_mem_histInvSteps_fst ha with ⟨pt', v', hm'⟩
            have := (hi1 C_t.nextId pt' v' hm').1
            omega
          · intro a b hp
            rw [histInvSteps_append, histInvSteps, List.map_append]
            have hp' : Precedes (C_t.hist c) a b ∨
                (∃ pt u, .resp a pt u ∈ C_t.hist c ∧ b = C_t.nextId) := by
              clear hi1 hiCal hi2 hi3 hiNd hiPr hSim henT hDisc
              generalize C_t.hist c = H at hp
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
            · exact listBefore_append_last (mem_histInvSteps_fst_of_mem_inv (hi3 a pt u hresp))
        · simp only [Function.update_of_ne hcc]
          refine ⟨fun id pt v hm => ?_, fun q id v hm => ?_, hi2, hi3, hiNd, hiPr⟩
          · obtain ⟨hlt, hpt⟩ := hi1 id pt v hm
            exact ⟨Nat.lt_succ_of_lt hlt, hpt⟩
          · have hqold := hiCal q id v hm
            by_cases hqp : q = pid
            · subst hqp; simp [Function.update_self, Function.update_of_ne hcc, hqold]
            · simp [Function.update_of_ne hqp, hqold]
    | waitTask copy =>
      obtain ⟨id, v, hPend⟩ := hDis.2 copy hact
      obtain ⟨hCache, hInvMem, _⟩ := hSim.pendEq pid id copy v hPend
      have hStepRW : (rwOfSATask P).step C_rw pid =
          { regs := C_rw.regs
            procState := Function.update C_rw.procState pid
              (P.stepFn pid (C_t.procState pid) (some (Sum.inr v)), (C_rw.procState pid).2) } := by
        rw [TwoProcRWProto.step, hdecRW]
        simp only [rwOfSATask, ← hSim.stateEq pid, hact, hCache, Option.map_some]
      have hStepT : P.step C_t (pid, some v) =
          { regs := C_t.regs
            procState := Function.update C_t.procState pid
              (P.stepFn pid (C_t.procState pid) (some (Sum.inr v)))
            called := C_t.called
            pending := Function.update C_t.pending pid none
            hist := Function.update C_t.hist copy (C_t.hist copy ++ [.resp id (P.portOf pid) v])
            nextId := C_t.nextId } := by
        simp only [TwoProcSATaskProto.step, hdec, hact, hPend, ↓reduceIte]
      have hStepH : (P.step C_t (pid, some v)).hist copy =
          C_t.hist copy ++ [.resp id (P.portOf pid) v] := by
        rw [hStepT]; simp [Function.update_self]
      obtain ⟨hi1, hiCal, hi2, hi3, hiNd, hiPr⟩ := hSim.histInv copy
      have hWit : Nonempty (Footnote2LinWitness (aStarPortedSpec n V) []
          ((P.step C_t (pid, some v)).hist copy)) := by
        rw [hStepH]
        apply aStar_histInv_linWitness P
        · intro id' pt' v' hm
          rcases List.mem_append.1 hm with hm | hm
          · exact (hi1 id' pt' v' hm).2
          · simp at hm
        · intro id₁ id₂ pt' v₁ v₂ hm₁ hm₂
          rcases List.mem_append.1 hm₁ with hm₁a | hm₁b <;>
            rcases List.mem_append.1 hm₂ with hm₂a | hm₂b
          · exact hi2 id₁ id₂ pt' v₁ v₂ hm₁a hm₂a
          · simp at hm₂b
          · simp at hm₁b
          · simp at hm₁b
        · intro id' pt' u' hm
          rcases List.mem_append.1 hm with hm | hm
          · exact List.mem_append_left _ (hi3 id' pt' u' hm)
          · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
            rcases hm with ⟨rfl, rfl, rfl⟩
            exact List.mem_append_left _ hInvMem
        · simpa [histInvSteps_append, histInvSteps] using hiNd
        · intro a b hp
          rw [precedes_append_resp_iff] at hp
          simpa [histInvSteps_append, histInvSteps] using hiPr a b hp
      have henT : P.StepEnabled (aStarPortedSpec n V) C_t (pid, some v) := by
        simp only [TwoProcSATaskProto.StepEnabled, hdec, hact]
        exact ⟨⟨id, v, v, hPend, rfl⟩, hWit⟩
      refine ⟨some v, henT, ?_⟩
      refine ⟨.step (pid, some v) hSim.reach henT, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hStepRW, hStepT, hSim.regsEq]
      · intro q; rw [hStepRW, hStepT]
        by_cases hqp : q = pid
        · subst hqp; simp [Function.update_self]
        · simp [Function.update_of_ne hqp, hSim.stateEq q]
      · intro q c; rw [hStepRW, hStepT]
        by_cases hqp : q = pid
        · subst hqp; simp only [Function.update_self]; exact hSim.calledEq q c
        · simp only [Function.update_of_ne hqp]; exact hSim.calledEq q c
      · intro q id' c' v' hq
        rw [hStepT] at hq
        by_cases hqp : q = pid
        · subst hqp; simp at hq
        · simp only [Function.update_of_ne hqp] at hq
          obtain ⟨hv1, hv2, hv3⟩ := hSim.pendEq q id' c' v' hq
          refine ⟨?_, ?_, ?_⟩
          · rw [hStepRW]; simpa [Function.update_of_ne hqp] using hv1
          · rw [hStepT]
            by_cases hcc : c' = copy
            · subst hcc; simp [Function.update_self, List.mem_append_left _ hv2]
            · simp [Function.update_of_ne hcc, hv2]
          · intro pt' u' hm
            rw [hStepT] at hm
            by_cases hcc : c' = copy
            · subst hcc
              simp only [Function.update_self, List.mem_append, List.mem_singleton] at hm
              rcases hm with hm | hm
              · exact hv3 pt' u' hm
              · simp only [ObjEvent.resp.injEq] at hm
                have hpair := eq_of_nodup_map_fst (hSim.histInv c').2.2.2.2.1
                  (inv_mem_histInvSteps hv2) (inv_mem_histInvSteps hInvMem) hm.1
                have hptEq : P.portOf q = P.portOf pid := congrArg (fun x => x.2.1) hpair
                have h01 : q = 0 ∨ q = 1 := by omega
                have hp01 : pid = 0 ∨ pid = 1 := by omega
                rcases h01 with rfl | rfl <;> rcases hp01 with rfl | rfl
                · exact hqp rfl
                · exact P.portOf_inj hptEq
                · exact P.portOf_inj hptEq.symm
                · exact hqp rfl
            · simp only [Function.update_of_ne hcc] at hm
              exact hv3 pt' u' hm
      · intro c
        obtain ⟨hc1, hcCal, hc2, hc3, hcNd, hcPr⟩ := hSim.histInv c
        rw [hStepT]
        by_cases hcc : c = copy
        · subst hcc
          simp only [Function.update_self]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro id' pt' v' hm
            rcases List.mem_append.1 hm with hm | hm
            · exact hc1 id' pt' v' hm
            · simp at hm
          · intro q id' v' hm
            rcases List.mem_append.1 hm with hm | hm
            · exact hcCal q id' v' hm
            · simp at hm
          · intro id₁ id₂ pt' v₁ v₂ hm₁ hm₂
            rcases List.mem_append.1 hm₁ with hm₁a | hm₁b <;>
              rcases List.mem_append.1 hm₂ with hm₂a | hm₂b
            · exact hc2 id₁ id₂ pt' v₁ v₂ hm₁a hm₂a
            · simp at hm₂b
            · simp at hm₁b
            · simp at hm₁b
          · intro id' pt' u' hm
            rcases List.mem_append.1 hm with hm | hm
            · exact List.mem_append_left _ (hc3 id' pt' u' hm)
            · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
              rcases hm with ⟨rfl, rfl, rfl⟩
              exact List.mem_append_left _ hInvMem
          · simpa [histInvSteps_append, histInvSteps] using hcNd
          · intro a b hp
            rw [precedes_append_resp_iff] at hp
            simpa [histInvSteps_append, histInvSteps] using hcPr a b hp
        · simp only [Function.update_of_ne hcc]
          exact ⟨hc1, hcCal, hc2, hc3, hcNd, hcPr⟩

/-- **Borowsky–Gafni (1993) `(n, 2)`-SA Task Impossibility:**
No one-shot-disciplined 2-process protocol `P` using shared registers and arbitrary copies of a
valid `(n, k)`-set agreement task (`n ≥ 1`, `k ≥ 2`) can solve 2-consensus when `V` has two
distinct values `a ≠ b`: specifically, `P` fails on the valid `(n, k)`-SA witness `aStarPortedSpec`. -/
theorem saTask_2consensus_impossible {n k : ℕ} {TaskCopy V RegIdx RegVal : Type}
    [DecidableEq TaskCopy] [DecidableEq RegIdx] [DecidableEq V]
    (hn : 1 ≤ n) (hk : 2 ≤ k) {a b : V} (hab : a ≠ b)
    (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal)
    (hDisc : P.OneShotDisciplined (aStarPortedSpec n V)) :
    ValidSATaskSpec n k V (aStarPortedSpec n V) ∧
    ¬ P.Solves2Consensus (aStarPortedSpec n V) := by
  refine ⟨aStar_validSATaskSpec n k hn hk V, fun hSol => ?_⟩
  have hSimInit : ∀ inp, SATaskSim P inp ((rwOfSATask P).initConfig inp) (P.initConfig inp) := by
    intro inp
    refine ⟨.init, rfl, fun _ => rfl, fun _ _ => rfl,
      fun _ _ _ _ h => by simp [TwoProcSATaskProto.initConfig] at h,
      fun _ => ⟨fun _ _ _ h => by simp [TwoProcSATaskProto.initConfig] at h,
        fun _ _ _ h => by simp [TwoProcSATaskProto.initConfig] at h,
        fun _ _ _ _ _ h => by simp [TwoProcSATaskProto.initConfig] at h,
        fun _ _ _ h => by simp [TwoProcSATaskProto.initConfig] at h,
        by simp [TwoProcSATaskProto.initConfig, histInvSteps],
        fun _ _ h => by simp [TwoProcSATaskProto.initConfig, Precedes] at h⟩⟩
  have hReachSim : ∀ inp (sched : List (Fin 2)),
      ∃ C_t, SATaskSim P inp ((rwOfSATask P).exec ((rwOfSATask P).initConfig inp) sched) C_t := by
    intro inp sched
    suffices h : ∀ (C_rw : TwoProcRWConfig (rwOfSATask P)) (C_t : TwoProcSATaskConfig P),
        SATaskSim P inp C_rw C_t →
        ∃ C_t', SATaskSim P inp ((rwOfSATask P).exec C_rw sched) C_t' from
      h ((rwOfSATask P).initConfig inp) (P.initConfig inp) (hSimInit inp)
    induction sched with
    | nil => intro C_rw C_t hSim; exact ⟨C_t, hSim⟩
    | cons pid rest ih =>
      intro C_rw C_t hSim
      obtain ⟨_, _, hSim'⟩ := saTask_sim_step hDisc hSim pid
      exact ih ((rwOfSATask P).step C_rw pid) _ hSim'
  have hRW : (rwOfSATask P).Solves2Consensus := by
    refine ⟨?_, ?_, ?_⟩
    · intro inp C_rw p q u v ⟨sched, hsched⟩ hdp hdq
      subst hsched
      obtain ⟨C_t, hSim⟩ := hReachSim inp sched
      have hp : P.decided (C_t.procState p) = some u := by
        rw [hSim.stateEq p]; exact hdp
      have hq : P.decided (C_t.procState q) = some v := by
        rw [hSim.stateEq q]; exact hdq
      exact hSol.agreement inp C_t p q u v hSim.reach hp hq
    · intro inp C_rw p v ⟨sched, hsched⟩ hdp
      subst hsched
      obtain ⟨C_t, hSim⟩ := hReachSim inp sched
      have hp : P.decided (C_t.procState p) = some v := by
        rw [hSim.stateEq p]; exact hdp
      exact hSol.validity inp C_t p v hSim.reach hp
    · intro inp runRW CseqRW h0RW hstepRW p hinf
      classical
      let simSeq : (t : ℕ) → { C_t : TwoProcSATaskConfig P // SATaskSim P inp (CseqRW t) C_t } :=
        Nat.rec ⟨P.initConfig inp, h0RW ▸ hSimInit inp⟩ (fun t acc =>
          let hex := saTask_sim_step hDisc acc.2 (runRW t)
          ⟨P.step acc.1 (runRW t, Classical.choose hex),
            (hstepRW t).symm ▸ (Classical.choose_spec hex).2⟩)
      let runT : ℕ → Fin 2 × Option V := fun t =>
        (runRW t, Classical.choose (saTask_sim_step hDisc (simSeq t).2 (runRW t)))
      let CseqT : ℕ → TwoProcSATaskConfig P := fun t => (simSeq t).1
      have hStepT : ∀ t, P.StepEnabled (aStarPortedSpec n V) (CseqT t) (runT t) ∧
          CseqT (t + 1) = P.step (CseqT t) (runT t) := fun t => by
        have hspec := Classical.choose_spec (saTask_sim_step hDisc (simSeq t).2 (runRW t))
        exact ⟨hspec.1, rfl⟩
      obtain ⟨t, ht⟩ := hSol.waitFree inp runT CseqT rfl hStepT p hinf
      refine ⟨t, ?_⟩
      dsimp only [rwOfSATask]
      rw [← (simSeq t).2.stateEq p]; exact ht
  exact twoProc_rw_consensus_impossible (rwOfSATask P) hab hRW

/-- **Multi-Shot `A*_{n,2}` Positive Control:**
For every `n ≥ 3` and `a ≠ b : V`, `aStarPortedSpec n V` accessed as a multi-shot `n`-ported
object solves 2-consensus from an uninitialized state (`S₀ = []`), contrasting directly with
`saTask_2consensus_impossible`. -/
theorem aStar_multishot_solves_2consensus (n : ℕ) (hn : 3 ≤ n) {V : Type} [DecidableEq V]
    {a b : V} (hab : a ≠ b) :
    ∃ (RegIdx RegVal : Type) (_ : DecidableEq RegIdx)
      (P : TwoProcObjProto n V RegIdx RegVal),
      P.Solves2Consensus (aStarPortedSpec n V) [] := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  let p2 : Fin n := ⟨2, by omega⟩
  have hp12 : p1 ≠ p2 := by simp [p1, p2, Fin.ext_iff]
  let S₀ : SeqExec n V := [(p0, a, a)]
  have hS₀ : validSeq (aStarPortedSpec n V) S₀ := by
    simp [S₀, validSeq, validSeqFrom, aStarPortedSpec]
  have h1 : validSeq (aStarPortedSpec n V) (S₀ ++ [(p1, b, b), (p2, b, a)]) := by
    simp [S₀, validSeq, validSeqFrom, aStarPortedSpec]
  have h2 : validSeq (aStarPortedSpec n V) (S₀ ++ [(p2, b, b), (p1, b, a)]) := by
    simp [S₀, validSeq, validSeqFrom, aStarPortedSpec]
  let P_init := twoOpConsensusProto p1 p2 b b b b
  have hInit := twoOpConsensusProto_solves_2consensus (aStarPortedSpec n V) hS₀ hp12
    hab.symm hab.symm h1 h2
  exact ⟨BgaReg TwoOpReg, BgaVal V (Option V), inferInstance, bga94UninitProto S₀ P_init,
    bga94_solves_2consensus (aStarPortedSpec n V) hS₀ P_init hInit⟩

end SATaskSeparation

end PNP.PiovezanHT19TaskImpossibilityCore
