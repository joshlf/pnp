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
import PNP.PiovezanHT19ObliviousSepTheorem

/-!
# Deterministic Non-Linearizable `(n, k)`-SA Object `O_D` (OPODIS 2019, Section 5)

Mechanization of Section 5 (`Figure 1` deterministic set-agreement object `O_D` and `Theorem 32`) of:
- Felipe de Azevedo Piovezan, Vassos Hadzilacos, and Sam Toueg,
  *"On Deterministic Linearizable Set Agreement Objects"*,
  *23rd International Conference on Principles of Distributed Systems (OPODIS 2019)*,
  LIPIcs Vol. 153, Article No. 16, pp. 16:1–16:15,
  `doi:10.4230/LIPIcs.OPODIS.2019.16`.

## Contents

1. **`O_D` Construction (`Figure 1`):**
   - Sequential specification `odSequentialSpec` and concurrent asynchronous execution model
     (`OdPortPC`, `OdConfig`, `OdMove`, `OdEnabled`, `OdReachable`) implementing `O_D` from one-shot
     calls to an `(n, k)`-SA task `A` plus a shared `Option V` register `R`.
2. **Dynamic One-Shot Discipline and Correctness (`Theorem 32`):**
   - `odInv_of_reachable` and `od_one_shot_task_discipline` (`invTask` implies `C.called p = false`
     dynamically without an artificial precondition), `od_concurrent_validity_and_k_agreement`,
     `od_waitFree`, `od_sequential_deterministic`, and `od_not_linearizable_of_k_ge_2`.
3. **Boundary and Negative Controls:**
   - `odImpl_consensus_linearizable` (`1`-consensus linearizable positive control).
   - `odRawSentinel_broken_negative_control` (unboxed raw sentinel `⊥ = 0` breaks `OneShotSeq`).
-/

set_option autoImplicit false

namespace PNP.PiovezanHT19DetObjTheorem

open PNP.PiovezanHT19DLSAModelCore
open PNP.PiovezanHT19InitAndTaskImpossCore
open PNP.PiovezanHT19TaskImpossibilityCore
open PNP.PiovezanHT19ObliviousThreeTwoTheorem
open PNP.PiovezanHT19ObliviousSepTheorem

/-! ## Section 4: Deterministic Non-Linearizable `(n, k)`-SA Object `O_D` (`Theorem 32`) -/

section DeterministicSetAgreementObj

/-- Deterministic sequential specification of `O_D` (OPODIS 2019, Section 5): every `ProposeSA`
operation after the first returns the proposal value of the first `ProposeSA` operation. -/
def odSequentialSpec (n : ℕ) (V : Type) : PortedSpec n V where
  Dom := Option V
  init := none
  spec s pv :=
    match s with
    | none => (some pv.2, pv.2)
    | some v0 => (some v0, v0)

/-- `odSequentialSpec n V` is oblivious (`stripPorts` invariant). -/
theorem odSequentialSpec_isOblivious (n : ℕ) (V : Type) : IsOblivious (odSequentialSpec n V) := by
  intro S₁ S₂ hstrip
  suffices h : ∀ s S₁ S₂, stripPorts S₁ = stripPorts S₂ →
      (validSeqFrom (odSequentialSpec n V) s S₁ ↔
       validSeqFrom (odSequentialSpec n V) s S₂) from
    h (odSequentialSpec n V).init S₁ S₂ hstrip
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
      have hSpec : ∀ q₁ q₂ v, (odSequentialSpec n V).spec s (q₁, v) =
          (odSequentialSpec n V).spec s (q₂, v) := by
        intro q₁ q₂ v
        cases s <;> rfl
      simp only [validSeqFrom]
      rw [hSpec p₁ p₂ v₁]
      exact and_congr Iff.rfl (ih _ rest₂ hrest)

private theorem odSequential_validSeqFrom_props {n : ℕ} {V : Type} :
    ∀ (s : Option V) (S : SeqExec n V) (seen : List V),
      (∀ v0, s = some v0 → v0 ∈ seen) →
      validSeqFrom (odSequentialSpec n V) s S →
      SeqValidityFrom seen S ∧
      match s with
      | none =>
        match S with
        | [] => True
        | t :: rest => t.2.2 = t.2.1 ∧ ∀ t' ∈ rest, t'.2.2 = t.2.1
      | some v0 => ∀ t' ∈ S, t'.2.2 = v0
  | s, [], _, _, _ => by
    refine ⟨trivial, ?_⟩
    cases s <;> simp
  | none, (p, v, u) :: rest, seen, _, hval => by
    simp only [validSeqFrom, odSequentialSpec] at hval
    rcases hval with ⟨rfl, hrest⟩
    have ih := odSequential_validSeqFrom_props (some v) rest (v :: seen)
      (fun w hw => by injection hw with hw'; subst hw'; exact List.mem_cons_self) hrest
    exact ⟨⟨Or.inl rfl, ih.1⟩, rfl, ih.2⟩
  | some v0, (p, v, u) :: rest, seen, hseen, hval => by
    simp only [validSeqFrom, odSequentialSpec] at hval
    rcases hval with ⟨rfl, hrest⟩
    have hv0 := hseen v0 rfl
    have ih := odSequential_validSeqFrom_props (some v0) rest (v :: seen)
      (fun w hw => by
        injection hw with hw'; subst hw'; exact List.mem_cons_of_mem v hv0) hrest
    refine ⟨⟨Or.inr hv0, ih.1⟩, fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht'
    · rfl
    · exact ih.2 t ht'

/-- `odSequentialSpec n V` forms a valid `(n, k)`-DLSA (in fact, `(n, 1)`-consensus) sequential
specification for all `1 ≤ n` and `1 ≤ k`. -/
def odSequentialDLSASpec (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (V : Type) [DecidableEq V] :
    DLSASpec n k V where
  toPortedSpec := odSequentialSpec n V
  hn := hn
  hk := hk
  seq_validity S hS :=
    (odSequential_validSeqFrom_props none S [] (fun _ h => by cases h) hS).1
  seq_agreement S hS := by
    have hp := (odSequential_validSeqFrom_props none S [] (fun _ h => by cases h) hS).2
    cases S with
    | nil => simp [SeqKAgreement]
    | cons t₁ rest =>
      simp only at hp
      have hsub : ((t₁ :: rest).map (·.2.2)).toFinset ⊆ {t₁.2.2} := by
        intro x hx
        simp only [List.mem_toFinset, List.mem_map] at hx
        rcases hx with ⟨t, ht, rfl⟩
        rcases List.mem_cons.1 ht with rfl | ht'
        · exact Finset.mem_singleton_self _
        · rw [hp.2 t ht', hp.1]
          exact Finset.mem_singleton_self _
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_singleton t₁.2.2).le hk)

/-- `odSequentialSpec n V` is also a valid one-shot `(n, k)`-SA task specification (`1`-consensus
positive control). -/
theorem odSequentialValidSATaskSpec (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (V : Type) [DecidableEq V] :
    ValidSATaskSpec n k V (odSequentialSpec n V) :=
  dlsa_to_validSATaskSpec (odSequentialDLSASpec n k hn hk V)

/-- Local program counter of port `p : Fin n` executing the Figure 1 algorithm for `O_D`. -/
inductive OdPortPC (V : Type) where
  | idle
  | readR (v : V)
  | invTask (v : V)
  | waitTask
  | writeR (u : V)
  | ready (u : V)
  deriving DecidableEq

/-- Global configuration of `n` ports executing Figure 1 (`O_D`) using one atomic `Option V`
register `regR` (`none` = empty sentinel `⊥`) and one copy of a one-shot `(n, k)`-SA task `A`. -/
structure OdConfig (n : ℕ) (V : Type) where
  -- Atomic shared register `R` initialized to `none` (`⊥`).
  regR : Option V
  -- Per-port local program counter.
  pc : Fin n → OdPortPC V
  -- Ghost flag tracking whether port `p` has ever invoked the underlying task (never read by
  -- the algorithm).
  called : Fin n → Bool
  -- Active `O_D` call `(opId, prop)` on port `p`, if any.
  activeCall : Fin n → Option (ℕ × V)
  -- Fresh `O_D` invocation ID counter.
  objNextId : ℕ
  -- Chronological object history on `O_D`.
  objHist : List (ObjEvent n V)
  -- Active pending invocation `(taskOpId, prop)` on the underlying task `A` per port.
  taskPending : Fin n → Option (ℕ × V)
  -- Fresh task invocation ID counter.
  taskNextId : ℕ
  -- Chronological concurrent history on the underlying task `A`.
  taskHist : List (ObjEvent n V)

/-- Initial global configuration of Figure 1 (`O_D`) with `regR = none` (`⊥`). -/
def OdConfig.init (n : ℕ) (V : Type) : OdConfig n V where
  regR := none
  pc _ := .idle
  called _ := false
  activeCall _ := none
  objNextId := 0
  objHist := []
  taskPending _ := none
  taskNextId := 0
  taskHist := []

/-- Atomic moves of the Figure 1 (`O_D`) concurrent system over `n` ports. -/
inductive OdMove (n : ℕ) (V : Type) where
  | invoke (p : Fin n) (v : V)
  | internal (p : Fin n) (taskResp : Option V)
  | finish (p : Fin n)

/-- Apply one move `m` to an `OdConfig n V`. -/
def OdConfig.apply {n : ℕ} {V : Type} (C : OdConfig n V) (m : OdMove n V) : OdConfig n V :=
  match m with
  | .invoke p v =>
    { C with
      pc := Function.update C.pc p (.readR v)
      activeCall := Function.update C.activeCall p (some (C.objNextId, v))
      objNextId := C.objNextId + 1
      objHist := C.objHist ++ [.inv C.objNextId p v] }
  | .internal p taskResp =>
    match C.pc p with
    | .readR v =>
      match C.regR with
      | none => { C with pc := Function.update C.pc p (.invTask v) }
      | some r => { C with pc := Function.update C.pc p (.ready r) }
    | .invTask v =>
      { C with
        pc := Function.update C.pc p .waitTask
        called := Function.update C.called p true
        taskPending := Function.update C.taskPending p (some (C.taskNextId, v))
        taskNextId := C.taskNextId + 1
        taskHist := C.taskHist ++ [.inv C.taskNextId p v] }
    | .waitTask =>
      match C.taskPending p, taskResp with
      | some (id, _), some u =>
        { C with
          pc := Function.update C.pc p (.writeR u)
          taskPending := Function.update C.taskPending p none
          taskHist := C.taskHist ++ [.resp id p u] }
      | _, _ => C
    | .writeR u =>
      { C with
        regR := some u
        pc := Function.update C.pc p (.ready u) }
    | .idle | .ready _ => C
  | .finish p =>
    match C.activeCall p, C.pc p with
    | some (id, _), .ready u =>
      { C with
        pc := Function.update C.pc p .idle
        activeCall := Function.update C.activeCall p none
        objHist := C.objHist ++ [.resp id p u] }
    | _, _ => C

/-- Admissibility condition for a Figure 1 (`O_D`) move `m` over underlying task specification `A`:
no hidden one-shot guard is imposed on `.invTask` (`called = false` follows from the algorithm). -/
def OdEnabled {n : ℕ} {V : Type} (A : PortedSpec n V) (C : OdConfig n V)
    (m : OdMove n V) : Prop :=
  match m with
  | .invoke p _ => C.pc p = .idle
  | .internal p taskResp =>
    match C.pc p with
    | .idle | .ready _ => False
    | .waitTask =>
      ∃ id v u, C.taskPending p = some (id, v) ∧ taskResp = some u ∧
        Nonempty (Footnote2LinWitness A [] (C.taskHist ++ [.resp id p u]))
    | _ => taskResp = none
  | .finish p =>
    ∃ id v u, C.activeCall p = some (id, v) ∧ C.pc p = .ready u

/-- Reachable configuration of the `n`-port Figure 1 system (`O_D`) over underlying task `A`. -/
inductive OdReachable {n : ℕ} {V : Type} (A : PortedSpec n V) : OdConfig n V → Prop where
  | init : OdReachable A (OdConfig.init n V)
  | step {C : OdConfig n V} (m : OdMove n V) :
      OdReachable A C → OdEnabled A C m → OdReachable A (C.apply m)

/-- Sequential execution predicate on Figure 1 (`O_D`): invocations happen only when all ports
are idle (`∀ q, C.pc q = .idle`). -/
inductive OdSeqReachable {n : ℕ} {V : Type} (A : PortedSpec n V) : OdConfig n V → Prop where
  | init : OdSeqReachable A (OdConfig.init n V)
  | step {C : OdConfig n V} (m : OdMove n V) :
      OdSeqReachable A C → OdEnabled A C m →
      (∀ p v, m = .invoke p v → ∀ q, C.pc q = .idle) →
      OdSeqReachable A (C.apply m)

/-- Every sequentially reachable configuration of `O_D` is reachable. -/
theorem odSeqReachable_to_reachable {n : ℕ} {V : Type} {A : PortedSpec n V}
    {C : OdConfig n V} (h : OdSeqReachable A C) : OdReachable A C := by
  induction h with
  | init => exact .init
  | step m _ hen _ ih => exact .step m ih hen

/-- Collect all response values appearing in an object event history `H`. -/
def histResps {n : ℕ} {V : Type} : List (ObjEvent n V) → List V
  | [] => []
  | .inv _ _ _ :: rest => histResps rest
  | .resp _ _ u :: rest => u :: histResps rest

/-- Collect all proposal values appearing in invocation events of `H`. -/
def histProps {n : ℕ} {V : Type} : List (ObjEvent n V) → List V
  | [] => []
  | .inv _ _ v :: rest => v :: histProps rest
  | .resp _ _ _ :: rest => histProps rest

/-- Collect `(opId, port, prop)` triples for all invocations in `H`. -/
def histInvs {n : ℕ} {V : Type} : List (ObjEvent n V) → List (ℕ × Fin n × V)
  | [] => []
  | .inv id p v :: rest => (id, p, v) :: histInvs rest
  | .resp _ _ _ :: rest => histInvs rest

private theorem mem_histResps_iff {n : ℕ} {V : Type} {H : List (ObjEvent n V)} {u : V} :
    u ∈ histResps H ↔ ∃ id p, .resp id p u ∈ H := by
  induction H with
  | nil => simp [histResps]
  | cons e rest ih =>
    cases e with
    | inv _ _ _ =>
      simp only [histResps, List.mem_cons, ih]
      constructor
      · rintro ⟨id, p, h⟩; exact ⟨id, p, Or.inr h⟩
      · rintro ⟨id, p, h | h⟩
        · cases h
        · exact ⟨id, p, h⟩
    | resp id₀ p₀ u₀ =>
      simp only [histResps, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨id, p, h⟩)
        · exact ⟨id₀, p₀, Or.inl rfl⟩
        · exact ⟨id, p, Or.inr h⟩
      · rintro ⟨id, p, h | h⟩
        · injection h with _ _ hu; exact Or.inl hu
        · exact Or.inr ⟨id, p, h⟩

private theorem mem_histProps_iff {n : ℕ} {V : Type} {H : List (ObjEvent n V)} {v : V} :
    v ∈ histProps H ↔ ∃ id p, .inv id p v ∈ H := by
  induction H with
  | nil => simp [histProps]
  | cons e rest ih =>
    cases e with
    | resp _ _ _ =>
      simp only [histProps, List.mem_cons, ih]
      constructor
      · rintro ⟨id, p, h⟩; exact ⟨id, p, Or.inr h⟩
      · rintro ⟨id, p, h | h⟩
        · cases h
        · exact ⟨id, p, h⟩
    | inv id₀ p₀ v₀ =>
      simp only [histProps, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨id, p, h⟩)
        · exact ⟨id₀, p₀, Or.inl rfl⟩
        · exact ⟨id, p, Or.inr h⟩
      · rintro ⟨id, p, h | h⟩
        · injection h with _ _ hv; exact Or.inl hv
        · exact Or.inr ⟨id, p, h⟩

private theorem mem_histInvs_iff {n : ℕ} {V : Type} {H : List (ObjEvent n V)}
    {id : ℕ} {p : Fin n} {v : V} :
    (id, p, v) ∈ histInvs H ↔ .inv id p v ∈ H := by
  induction H with
  | nil => simp [histInvs]
  | cons e rest ih =>
    cases e with
    | resp _ _ _ =>
      simp only [histInvs, List.mem_cons, ih]
      constructor
      · exact Or.inr
      · rintro (h | h); cases h; exact h
    | inv id₀ p₀ v₀ =>
      simp only [histInvs, List.mem_cons, Prod.mk.injEq, ObjEvent.inv.injEq, ih]

private theorem precedes_append_inv_ne {n : ℕ} {V : Type} {H : List (ObjEvent n V)}
    {nid : ℕ} {p : Fin n} {v : V} {a b : ℕ} (hne : b ≠ nid)
    (h : Precedes (H ++ [.inv nid p v]) a b) : Precedes H a b := by
  induction H with
  | nil => simp [Precedes] at h
  | cons e rest ih =>
    cases e with
    | inv _ _ _ => exact ih h
    | resp id q u =>
      simp only [List.cons_append, Precedes] at h ⊢
      rcases h with ⟨rfl, pt, w, hm⟩ | h'
      · rcases List.mem_append.1 hm with hm | hm
        · exact Or.inl ⟨rfl, pt, w, hm⟩
        · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
          exact False.elim (hne hm.1)
      · exact Or.inr (ih h')

private theorem precedes_mem_resp_inv {n : ℕ} {V : Type} {H : List (ObjEvent n V)} {a b : ℕ}
    (h : Precedes H a b) : (∃ p u, .resp a p u ∈ H) ∧ (∃ q v, .inv b q v ∈ H) := by
  induction H with
  | nil => exact False.elim h
  | cons e rest ih =>
    cases e with
    | inv _ _ _ =>
      obtain ⟨⟨p, u, hr⟩, ⟨q, v, hi⟩⟩ := ih h
      exact ⟨⟨p, u, List.mem_cons_of_mem _ hr⟩, ⟨q, v, List.mem_cons_of_mem _ hi⟩⟩
    | resp id p u =>
      rcases h with ⟨rfl, q, v, hm⟩ | h'
      · exact ⟨⟨p, u, List.mem_cons_self⟩, ⟨q, v, List.mem_cons_of_mem _ hm⟩⟩
      · obtain ⟨⟨p', u', hr⟩, ⟨q', v', hi⟩⟩ := ih h'
        exact ⟨⟨p', u', List.mem_cons_of_mem _ hr⟩, ⟨q', v', List.mem_cons_of_mem _ hi⟩⟩

private def respEvents {n : ℕ} {V : Type} : List (ObjEvent n V) → List (ℕ × Fin n × V)
  | [] => []
  | .inv _ _ _ :: rest => respEvents rest
  | .resp id p u :: rest => (id, p, u) :: respEvents rest

private theorem respEvents_append {n : ℕ} {V : Type} (H₁ H₂ : List (ObjEvent n V)) :
    respEvents (H₁ ++ H₂) = respEvents H₁ ++ respEvents H₂ := by
  induction H₁ with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [respEvents, ih]

private theorem mem_respEvents_iff {n : ℕ} {V : Type} {H : List (ObjEvent n V)}
    {id : ℕ} {p : Fin n} {u : V} :
    (id, p, u) ∈ respEvents H ↔ .resp id p u ∈ H := by
  induction H with
  | nil => simp [respEvents]
  | cons e rest ih =>
    cases e with
    | inv _ _ _ =>
      simp only [respEvents, List.mem_cons, ih]
      constructor
      · exact Or.inr
      · rintro (h | h); cases h; exact h
    | resp _ _ _ =>
      simp only [respEvents, List.mem_cons, Prod.mk.injEq, ObjEvent.resp.injEq, ih]

private theorem mem_respEvents_fst_iff {n : ℕ} {V : Type} {H : List (ObjEvent n V)} {id : ℕ} :
    id ∈ (respEvents H).map Prod.fst ↔ ∃ p u, .resp id p u ∈ H := by
  constructor
  · intro hm
    rcases List.mem_map.1 hm with ⟨⟨id', p, u⟩, hmem, heq⟩
    dsimp only at heq; subst heq
    exact ⟨p, u, mem_respEvents_iff.1 hmem⟩
  · rintro ⟨p, u, hmem⟩
    exact List.mem_map.2 ⟨(id, p, u), mem_respEvents_iff.2 hmem, rfl⟩

private theorem wellFormedEnd_respEvents_props {n : ℕ} {V : Type} {H : List (ObjEvent n V)}
    {nextId : ℕ} {active : Fin n → Option ℕ} (hwf : WellFormedEnd H nextId active) :
    ((respEvents H).map Prod.fst).Nodup ∧
    (∀ id p u, .resp id p u ∈ H → ∃ v, .inv id p v ∈ H) ∧
    (∀ a b, Precedes H a b → a ∈ (respEvents H).map Prod.fst →
      b ∈ (respEvents H).map Prod.fst → ListBefore ((respEvents H).map Prod.fst) a b) := by
  induction hwf with
  | nil =>
    refine ⟨List.nodup_nil, fun _ _ _ h => by simp at h, fun _ _ h => False.elim h⟩
  | @inv H nid active p v hprev hnone ih =>
    have hwfP := wellFormedEnd_props hprev
    rcases ih with ⟨hnd, hir, hprec⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [respEvents_append, respEvents] using hnd
    · intro id q u hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨w, hw⟩ := hir id q u hm
        exact ⟨w, List.mem_append_left _ hw⟩
      · simp at hm
    · intro a b hp ha hb
      simp only [respEvents_append, respEvents, List.append_nil] at ha hb ⊢
      obtain ⟨p', u', hrb⟩ := mem_respEvents_fst_iff.1 hb
      have hlt := hwfP.2.1 b p' u' hrb
      exact hprec a b (precedes_append_inv_ne (by omega) hp) ha hb
  | @resp H nid active id p u hprev hsome ih =>
    have hwfP := wellFormedEnd_props hprev
    obtain ⟨hidLt, ⟨v₀, hinv₀⟩, hnoResp⟩ := hwfP.2.2.1 p id hsome
    rcases ih with ⟨hnd, hir, hprec⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [respEvents_append, respEvents, List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton id, fun a ha b hb heq => ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb; subst heq
      obtain ⟨p', u', hmem⟩ := mem_respEvents_fst_iff.1 ha
      exact hnoResp p' u' hmem
    · intro id' q u' hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨w, hw⟩ := hir id' q u' hm
        exact ⟨w, List.mem_append_left _ hw⟩
      · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        exact ⟨v₀, List.mem_append_left _ hinv₀⟩
    · intro a b hp ha hb
      rw [precedes_append_resp_iff] at hp
      simp only [respEvents_append, respEvents, List.map_append, List.map_cons,
        List.map_nil] at ha hb ⊢
      obtain ⟨⟨pa, ua, hra⟩, _⟩ := precedes_mem_resp_inv hp
      have haH : a ∈ (respEvents H).map Prod.fst := mem_respEvents_fst_iff.2 ⟨pa, ua, hra⟩
      by_cases hbid : b = id
      · subst hbid
        exact listBefore_append_last haH
      · have hbH : b ∈ (respEvents H).map Prod.fst := by
          rcases List.mem_append.1 hb with hb' | hb'
          · exact hb'
          · simp only [List.mem_singleton] at hb'; exact False.elim (hbid hb')
        exact listBefore_append_right (hprec a b hp haH hbH)

private structure OdInv {n : ℕ} {V : Type} (A : PortedSpec n V) (C : OdConfig n V) : Prop where
  taskLin : Nonempty (Footnote2LinWitness A [] C.taskHist)
  taskWF : ∃ active : Fin n → Option ℕ, WellFormedEnd C.taskHist C.taskNextId active ∧
    ∀ p id, active p = some id ↔ ∃ v, C.taskPending p = some (id, v)
  taskPendProps : ∀ p id v, C.taskPending p = some (id, v) →
    id < C.taskNextId ∧ .inv id p v ∈ C.taskHist ∧
    (∀ p' u', .resp id p' u' ∉ C.taskHist) ∧ C.pc p = .waitTask
  objWF : ∃ active : Fin n → Option ℕ, WellFormedEnd C.objHist C.objNextId active ∧
    ∀ p id, active p = some id ↔ ∃ v, C.activeCall p = some (id, v)
  objPendProps : ∀ p id v, C.activeCall p = some (id, v) →
    id < C.objNextId ∧ .inv id p v ∈ C.objHist ∧
    (∀ p' u', .resp id p' u' ∉ C.objHist) ∧ C.pc p ≠ .idle
  pcProps : ∀ p, match C.pc p with
    | .idle => C.activeCall p = none ∧ C.taskPending p = none ∧
        (C.called p = true → C.regR.isSome = true)
    | .readR v => (∃ id, C.activeCall p = some (id, v)) ∧ C.taskPending p = none ∧
        (C.called p = true → C.regR.isSome = true)
    | .invTask v => (∃ id, C.activeCall p = some (id, v)) ∧ C.taskPending p = none ∧
        C.called p = false
    | .waitTask => (∃ id v, C.activeCall p = some (id, v) ∧
        ∃ tid, C.taskPending p = some (tid, v)) ∧ C.called p = true
    | .writeR u => (∃ id v, C.activeCall p = some (id, v)) ∧ C.taskPending p = none ∧
        C.called p = true ∧ ∃ tid q, .resp tid q u ∈ C.taskHist
    | .ready u => (∃ id v, C.activeCall p = some (id, v)) ∧ C.taskPending p = none ∧
        (C.called p = true → C.regR.isSome = true) ∧ ∃ tid q, .resp tid q u ∈ C.taskHist
  calledNotInv : ∀ p, C.called p = false → ∀ id v, .inv id p v ∉ C.taskHist
  taskPortUniq : ∀ id₁ id₂ p v₁ v₂,
    .inv id₁ p v₁ ∈ C.taskHist → .inv id₂ p v₂ ∈ C.taskHist → id₁ = id₂
  regRResp : ∀ r, C.regR = some r → ∃ id q, .resp id q r ∈ C.taskHist
  taskInvToObj : ∀ tid p v, .inv tid p v ∈ C.taskHist → ∃ opId q, .inv opId q v ∈ C.objHist
  objRespToTask : ∀ opId p u, .resp opId p u ∈ C.objHist → ∃ tid q, .resp tid q u ∈ C.taskHist
  taskMap : ∃ taskToObj : ℕ → ℕ,
    (∀ p tid v, C.taskPending p = some (tid, v) →
      C.activeCall p = some (taskToObj tid, v)) ∧
    (∀ tid p v, .inv tid p v ∈ C.taskHist → .inv (taskToObj tid) p v ∈ C.objHist) ∧
    (∀ op₁ tid₂ p₂ v₂, .inv tid₂ p₂ v₂ ∈ C.taskHist →
      Precedes C.objHist op₁ (taskToObj tid₂) → ∃ tid₁, Precedes C.taskHist tid₁ tid₂)

private theorem odInv_init {n : ℕ} {V : Type} (A : PortedSpec n V) :
    OdInv A (OdConfig.init n V) := by
  refine ⟨⟨Footnote2LinWitness.empty A trivial⟩, ⟨fun _ => none, .nil, ?_⟩, ?_,
    ⟨fun _ => none, .nil, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p id; simp [OdConfig.init]
  · intro p id v h; simp [OdConfig.init] at h
  · intro p id; simp [OdConfig.init]
  · intro p id v h; simp [OdConfig.init] at h
  · intro p; simp [OdConfig.init]
  · intro p _ id v h; simp [OdConfig.init] at h
  · intro id₁ id₂ p v₁ v₂ h; simp [OdConfig.init] at h
  · intro r h; simp [OdConfig.init] at h
  · intro tid p v h; simp [OdConfig.init] at h
  · intro opId p u h; simp [OdConfig.init] at h
  · refine ⟨fun _ => 0, fun p tid v h => by simp [OdConfig.init] at h,
      fun tid p v h => by simp [OdConfig.init] at h,
      fun op₁ tid₂ p₂ v₂ h => by simp [OdConfig.init] at h⟩

private theorem odInv_step_invoke {n : ℕ} {V : Type} {A : PortedSpec n V}
    {C : OdConfig n V} (hInv : OdInv A C) (p : Fin n) (v : V)
    (hen : OdEnabled A C (.invoke p v)) : OdInv A (C.apply (.invoke p v)) := by
  simp only [OdEnabled] at hen
  have hPc := hInv.pcProps p
  rw [hen] at hPc
  rcases hPc with ⟨hActNone, hTPNone, hCallR⟩
  rcases hInv with ⟨hLin, ⟨tAct, hTWF, hTAct⟩, hTPend, ⟨oAct, hOWF, hOAct⟩, hOPend,
    hPcAll, hCallInv, hPortUniq, hRegR, hT2O, hO2T, ⟨t2o, hMapPend, hMapInv, hMapPrec⟩⟩
  have hOWFp := wellFormedEnd_props hOWF
  have hONone : oAct p = none := by
    cases ho : oAct p with
    | none => rfl
    | some id =>
      obtain ⟨w, hw⟩ := (hOAct p id).1 ho
      rw [hActNone] at hw; cases hw
  have hApply : C.apply (.invoke p v) =
      { C with
        pc := Function.update C.pc p (.readR v)
        activeCall := Function.update C.activeCall p (some (C.objNextId, v))
        objNextId := C.objNextId + 1
        objHist := C.objHist ++ [.inv C.objNextId p v] } := rfl
  rw [hApply]
  refine ⟨hLin, ⟨tAct, hTWF, hTAct⟩, ?_,
    ⟨Function.update oAct p (some C.objNextId), .inv hOWF hONone, ?_⟩, ?_, ?_,
    hCallInv, hPortUniq, hRegR, ?_, ?_, ?_⟩
  · intro q id w hq
    obtain ⟨hlt, hinv, hno, hpcq⟩ := hTPend q id w hq
    refine ⟨hlt, hinv, hno, ?_⟩
    by_cases hqp : q = p
    · subst hqp; rw [hTPNone] at hq; cases hq
    · simp only [Function.update_of_ne hqp]; exact hpcq
  · intro pt id
    by_cases hpt : pt = p
    · subst hpt; simp only [Function.update_self, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨v, rfl⟩
      · rintro ⟨w, hw⟩; exact congrArg Prod.fst hw
    · simp only [Function.update_of_ne hpt, hOAct pt id]
  · intro q id w hq
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩
      refine ⟨Nat.lt_succ_self _, List.mem_append_right _ (List.mem_singleton_self _),
        fun p' u' hm => ?_, ?_⟩
      · rcases List.mem_append.1 hm with hm | hm
        · have := hOWFp.2.1 C.objNextId p' u' hm; omega
        · simp at hm
      · simp [Function.update_self]
    · simp only [Function.update_of_ne hqp] at hq
      obtain ⟨hlt, hinv, hno, hneIdle⟩ := hOPend q id w hq
      refine ⟨Nat.lt_succ_of_lt hlt, List.mem_append_left _ hinv, fun p' u' hm => ?_, ?_⟩
      · rcases List.mem_append.1 hm with hm | hm
        · exact hno p' u' hm
        · simp at hm
      · simp only [Function.update_of_ne hqp]; exact hneIdle
  · intro q
    by_cases hqp : q = p
    · subst hqp
      simp only [Function.update_self]
      exact ⟨⟨C.objNextId, rfl⟩, hTPNone, hCallR⟩
    · simp only [Function.update_of_ne hqp]
      exact hPcAll q
  · intro tid q w hm
    obtain ⟨opId, r, hmr⟩ := hT2O tid q w hm
    exact ⟨opId, r, List.mem_append_left _ hmr⟩
  · intro opId q w hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hO2T opId q w hm
    · simp at hm
  · refine ⟨t2o, ?_, ?_, ?_⟩
    · intro q tid w hq
      by_cases hqp : q = p
      · subst hqp; rw [hTPNone] at hq; cases hq
      · simp only [Function.update_of_ne hqp]; exact hMapPend q tid w hq
    · intro tid q w hm
      exact List.mem_append_left _ (hMapInv tid q w hm)
    · intro op₁ tid₂ p₂ v₂ hm hp
      have hinv₂ := hMapInv tid₂ p₂ v₂ hm
      have hlt₂ := hOWFp.1 (t2o tid₂) p₂ v₂ hinv₂
      exact hMapPrec op₁ tid₂ p₂ v₂ hm (precedes_append_inv_ne (by omega) hp)

private theorem odInv_step_internal {n : ℕ} {V : Type} {A : PortedSpec n V}
    {C : OdConfig n V} (hInv : OdInv A C) (p : Fin n) (taskResp : Option V)
    (hen : OdEnabled A C (.internal p taskResp)) : OdInv A (C.apply (.internal p taskResp)) := by
  have hPc := hInv.pcProps p
  cases hpc : C.pc p with
  | idle =>
    have hApply : C.apply (.internal p taskResp) = C := by
      simp [OdConfig.apply, hpc]
    rw [hApply]; exact hInv
  | ready u =>
    have hApply : C.apply (.internal p taskResp) = C := by
      simp [OdConfig.apply, hpc]
    rw [hApply]; exact hInv
  | readR v =>
    rw [hpc] at hPc
    rcases hPc with ⟨hAct, hTPNone, hCallR⟩
    cases hreg : C.regR with
    | none =>
      have hCallF : C.called p = false := by
        cases hcb : C.called p with
        | false => rfl
        | true => have hs := hCallR hcb; rw [hreg] at hs; cases hs
      have hApply : C.apply (.internal p taskResp) =
          { C with pc := Function.update C.pc p (.invTask v) } := by
        simp [OdConfig.apply, hpc, hreg]
      rw [hApply]
      refine ⟨hInv.taskLin, hInv.taskWF, ?_, hInv.objWF, ?_, ?_, hInv.calledNotInv,
        hInv.taskPortUniq, hInv.regRResp, hInv.taskInvToObj, hInv.objRespToTask, hInv.taskMap⟩
      · intro q id w hq
        obtain ⟨hlt, hinv, hno, hpcq⟩ := hInv.taskPendProps q id w hq
        refine ⟨hlt, hinv, hno, ?_⟩
        by_cases hqp : q = p
        · subst hqp; rw [hTPNone] at hq; cases hq
        · simp only [Function.update_of_ne hqp]; exact hpcq
      · intro q id w hq
        obtain ⟨hlt, hinv, hno, _⟩ := hInv.objPendProps q id w hq
        refine ⟨hlt, hinv, hno, ?_⟩
        by_cases hqp : q = p
        · subst hqp; simp [Function.update_self]
        · simp only [Function.update_of_ne hqp]; exact (hInv.objPendProps q id w hq).2.2.2
      · intro q
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]
          exact ⟨hAct, hTPNone, hCallF⟩
        · simp only [Function.update_of_ne hqp]
          exact hInv.pcProps q
    | some r =>
      have hR := hInv.regRResp r hreg
      have hApply : C.apply (.internal p taskResp) =
          { C with pc := Function.update C.pc p (.ready r) } := by
        simp [OdConfig.apply, hpc, hreg]
      rw [hApply]
      refine ⟨hInv.taskLin, hInv.taskWF, ?_, hInv.objWF, ?_, ?_, hInv.calledNotInv,
        hInv.taskPortUniq, hInv.regRResp, hInv.taskInvToObj, hInv.objRespToTask, hInv.taskMap⟩
      · intro q id w hq
        obtain ⟨hlt, hinv, hno, hpcq⟩ := hInv.taskPendProps q id w hq
        refine ⟨hlt, hinv, hno, ?_⟩
        by_cases hqp : q = p
        · subst hqp; rw [hTPNone] at hq; cases hq
        · simp only [Function.update_of_ne hqp]; exact hpcq
      · intro q id w hq
        obtain ⟨hlt, hinv, hno, _⟩ := hInv.objPendProps q id w hq
        refine ⟨hlt, hinv, hno, ?_⟩
        by_cases hqp : q = p
        · subst hqp; simp [Function.update_self]
        · simp only [Function.update_of_ne hqp]; exact (hInv.objPendProps q id w hq).2.2.2
      · intro q
        by_cases hqp : q = p
        · rcases hqp with rfl; simp only [Function.update_self]
          obtain ⟨opId, hop⟩ := hAct
          exact ⟨⟨opId, v, hop⟩, hTPNone, fun _ => by simp [hreg], hR⟩
        · simp only [Function.update_of_ne hqp]
          exact hInv.pcProps q
  | invTask v =>
    rw [hpc] at hPc
    rcases hPc with ⟨⟨opId, hAct⟩, hTPNone, hCallF⟩
    rcases hInv with ⟨⟨W⟩, ⟨tAct, hTWF, hTAct⟩, hTPend, ⟨oAct, hOWF, hOAct⟩, hOPend,
      hPcAll, hCallInv, hPortUniq, hRegR, hT2O, hO2T, ⟨t2o, hMapPend, hMapInv, hMapPrec⟩⟩
    have hTWFp := wellFormedEnd_props hTWF
    have hTNone : tAct p = none := by
      cases ht : tAct p with
      | none => rfl
      | some id =>
        obtain ⟨w, hw⟩ := (hTAct p id).1 ht
        rw [hTPNone] at hw; cases hw
    have hnotin : C.taskNextId ∉ W.linSteps.map Prod.fst := by
      intro hm; rcases List.mem_map.1 hm with ⟨e, he, hid⟩
      have := hTWFp.1 e.1 e.2.1 e.2.2.1 (W.inv_mem e he); omega
    have hApply : C.apply (.internal p taskResp) =
        { C with
          pc := Function.update C.pc p .waitTask
          called := Function.update C.called p true
          taskPending := Function.update C.taskPending p (some (C.taskNextId, v))
          taskNextId := C.taskNextId + 1
          taskHist := C.taskHist ++ [.inv C.taskNextId p v] } := by
      simp [OdConfig.apply, hpc]
    rw [hApply]
    refine ⟨⟨W.appendInv C.taskNextId p v hnotin⟩,
      ⟨Function.update tAct p (some C.taskNextId), .inv hTWF hTNone, ?_⟩, ?_,
      ⟨oAct, hOWF, hOAct⟩, ?_, ?_, ?_, ?_,
      fun r hr => let ⟨id', q', hm⟩ := hRegR r hr; ⟨id', q', List.mem_append_left _ hm⟩,
      ?_, fun opId q w hm => let ⟨tid, qt, hr⟩ := hO2T opId q w hm
        ⟨tid, qt, List.mem_append_left _ hr⟩, ?_⟩
    · intro pt id
      by_cases hpt : pt = p
      · rcases hpt with rfl; simp only [Function.update_self, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨v, rfl⟩
        · rintro ⟨w, hw⟩; exact congrArg Prod.fst hw
      · simp only [Function.update_of_ne hpt, hTAct pt id]
    · intro q id w hq
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, rfl⟩
        refine ⟨Nat.lt_succ_self _, List.mem_append_right _ (List.mem_singleton_self _),
          fun p' u' hm => ?_, ?_⟩
        · rcases List.mem_append.1 hm with hm | hm
          · have := hTWFp.2.1 C.taskNextId p' u' hm; omega
          · simp at hm
        · simp [Function.update_self]
      · simp only [Function.update_of_ne hqp] at hq
        obtain ⟨hlt, hinv, hno, hpcq⟩ := hTPend q id w hq
        refine ⟨Nat.lt_succ_of_lt hlt, List.mem_append_left _ hinv, fun p' u' hm => ?_, ?_⟩
        · rcases List.mem_append.1 hm with hm | hm
          · exact hno p' u' hm
          · simp at hm
        · simp only [Function.update_of_ne hqp]; exact hpcq
    · intro q id w hq
      obtain ⟨hlt, hinv, hno, hneIdle⟩ := hOPend q id w hq
      refine ⟨hlt, hinv, hno, ?_⟩
      by_cases hqp : q = p
      · subst hqp; simp [Function.update_self]
      · simp only [Function.update_of_ne hqp]; exact hneIdle
    · intro q
      by_cases hqp : q = p
      · rcases hqp with rfl
        simp only [Function.update_self]
        exact ⟨⟨opId, v, hAct, C.taskNextId, rfl⟩, trivial⟩
      · have hqPc := hPcAll q
        simp only [Function.update_of_ne hqp]
        cases hcq : C.pc q with
        | idle =>
          rw [hcq] at hqPc
          exact ⟨hqPc.1, hqPc.2.1, hqPc.2.2⟩
        | readR w =>
          rw [hcq] at hqPc
          exact ⟨hqPc.1, hqPc.2.1, hqPc.2.2⟩
        | invTask w =>
          rw [hcq] at hqPc
          exact ⟨hqPc.1, hqPc.2.1, hqPc.2.2⟩
        | waitTask =>
          rw [hcq] at hqPc
          exact hqPc
        | writeR u =>
          rw [hcq] at hqPc
          rcases hqPc with ⟨ha, htp, hcd, tid, pt, hr⟩
          exact ⟨ha, htp, hcd, tid, pt, List.mem_append_left _ hr⟩
        | ready u =>
          rw [hcq] at hqPc
          rcases hqPc with ⟨ha, htp, hcd, tid, pt, hr⟩
          exact ⟨ha, htp, hcd, tid, pt, List.mem_append_left _ hr⟩
    · intro q hcq id w hm
      have hqp : q ≠ p := by
        intro heq; subst q; simp [Function.update_self] at hcq
      simp only [Function.update_of_ne hqp] at hcq
      rcases List.mem_append.1 hm with hm | hm
      · exact hCallInv q hcq id w hm
      · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
        exact hqp hm.2.1
    · intro id₁ id₂ q v₁ v₂ hm₁ hm₂
      rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
        rcases List.mem_append.1 hm₂ with hm₂ | hm₂
      · exact hPortUniq id₁ id₂ q v₁ v₂ hm₁ hm₂
      · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₂
        rcases hm₂ with ⟨_, hp, _⟩
        exact False.elim (hCallInv p hCallF id₁ v₁ (hp ▸ hm₁))
      · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁
        rcases hm₁ with ⟨_, hp, _⟩
        exact False.elim (hCallInv p hCallF id₂ v₂ (hp ▸ hm₂))
      · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁ hm₂
        exact hm₁.1.trans hm₂.1.symm
    · intro tid q w hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hT2O tid q w hm
      · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
        rcases hm with ⟨_, hp, hv⟩
        exact ⟨opId, p, hv ▸ (hOPend p opId v hAct).2.1⟩
    · refine ⟨Function.update t2o C.taskNextId opId, ?_, ?_, ?_⟩
      · intro q tid w hq
        by_cases hqp : q = p
        · subst q
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, rfl⟩
          simp only [Function.update_self]
          exact hAct
        · simp only [Function.update_of_ne hqp] at hq
          obtain ⟨hlt, _, _, _⟩ := hTPend q tid w hq
          rw [Function.update_of_ne (by omega)]
          exact hMapPend q tid w hq
      · intro tid q w hm
        rcases List.mem_append.1 hm with hm | hm
        · have hlt := hTWFp.1 tid q w hm
          rw [Function.update_of_ne (by omega)]
          exact hMapInv tid q w hm
        · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
          rcases hm with ⟨hid, hp, hv⟩
          rw [hid, hp, hv]
          simp only [Function.update_self]
          exact (hOPend p opId v hAct).2.1
      · intro op₁ tid₂ p₂ v₂ hm hp
        rcases List.mem_append.1 hm with hm | hm
        · have hlt := hTWFp.1 tid₂ p₂ v₂ hm
          rw [Function.update_of_ne (by omega)] at hp
          obtain ⟨tid₁, hpr⟩ := hMapPrec op₁ tid₂ p₂ v₂ hm hp
          exact ⟨tid₁, precedes_append_right hpr⟩
        · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩
          simp only [Function.update_self] at hp
          obtain ⟨p₁, u₁, hrespObj⟩ := (precedes_mem_resp_inv hp).1
          obtain ⟨tid₁, q₁, hrespTask⟩ := hO2T op₁ p₁ u₁ hrespObj
          exact ⟨tid₁, precedes_append_inv_of_resp hrespTask⟩
  | waitTask =>
    simp only [OdEnabled, hpc] at hen
    rcases hen with ⟨id, v, u, hPend, rfl, hWit⟩
    rw [hpc] at hPc
    rcases hPc with ⟨⟨opId, v', hAct, tid', hPend'⟩, hCallT⟩
    rw [hPend] at hPend'
    injection hPend' with htv; injection htv with _ hvv; subst hvv
    rcases hInv with ⟨_, ⟨tAct, hTWF, hTAct⟩, hTPend, ⟨oAct, hOWF, hOAct⟩, hOPend,
      hPcAll, hCallInv, hPortUniq, hRegR, hT2O, hO2T, ⟨t2o, hMapPend, hMapInv, hMapPrec⟩⟩
    have hTWFp := wellFormedEnd_props hTWF
    obtain ⟨hidLt, hInvMem, hNoResp, _⟩ := hTPend p id v hPend
    have hTSome : tAct p = some id := (hTAct p id).2 ⟨v, hPend⟩
    have hApply : C.apply (.internal p (some u)) =
        { C with
          pc := Function.update C.pc p (.writeR u)
          taskPending := Function.update C.taskPending p none
          taskHist := C.taskHist ++ [.resp id p u] } := by
      simp [OdConfig.apply, hpc, hPend]
    rw [hApply]
    refine ⟨hWit, ⟨Function.update tAct p none, .resp hTWF hTSome, ?_⟩, ?_,
      ⟨oAct, hOWF, hOAct⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro pt id'
      by_cases hpt : pt = p
      · subst hpt; simp only [Function.update_self]
        constructor
        · intro h; cases h
        · rintro ⟨w, hw⟩; cases hw
      · simp only [Function.update_of_ne hpt, hTAct pt id']
    · intro q id' w hq
      by_cases hqp : q = p
      · subst hqp; simp at hq
      · simp only [Function.update_of_ne hqp] at hq
        obtain ⟨hlt, hinv, hno, hpcq⟩ := hTPend q id' w hq
        refine ⟨hlt, List.mem_append_left _ hinv, fun p' u' hm => ?_, ?_⟩
        · rcases List.mem_append.1 hm with hm | hm
          · exact hno p' u' hm
          · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
            rcases hm with ⟨hidEq, _, _⟩
            subst hidEq
            have hinvU := hTWFp.2.2.2 id' q p w v hinv hInvMem
            exact hqp hinvU.1
        · simp only [Function.update_of_ne hqp]; exact hpcq
    · intro q id' w hq
      obtain ⟨hlt, hinv, hno, hneIdle⟩ := hOPend q id' w hq
      refine ⟨hlt, hinv, hno, ?_⟩
      by_cases hqp : q = p
      · subst hqp; simp [Function.update_self]
      · simp only [Function.update_of_ne hqp]; exact hneIdle
    · intro q
      by_cases hqp : q = p
      · subst q
        simp only [Function.update_self]
        exact ⟨⟨opId, v, hAct⟩, trivial, hCallT,
          id, p, List.mem_append_right _ (List.mem_singleton_self _)⟩
      · have hqPc := hPcAll q
        simp only [Function.update_of_ne hqp]
        cases hcq : C.pc q with
        | idle =>
          rw [hcq] at hqPc
          exact ⟨hqPc.1, hqPc.2.1, hqPc.2.2⟩
        | readR w =>
          rw [hcq] at hqPc
          exact ⟨hqPc.1, hqPc.2.1, hqPc.2.2⟩
        | invTask w =>
          rw [hcq] at hqPc
          exact ⟨hqPc.1, hqPc.2.1, hqPc.2.2⟩
        | waitTask =>
          rw [hcq] at hqPc
          exact hqPc
        | writeR u' =>
          rw [hcq] at hqPc
          rcases hqPc with ⟨ha, htp, hcd, tid, pt, hr⟩
          exact ⟨ha, htp, hcd, tid, pt, List.mem_append_left _ hr⟩
        | ready u' =>
          rw [hcq] at hqPc
          rcases hqPc with ⟨ha, htp, hcd, tid, pt, hr⟩
          exact ⟨ha, htp, hcd, tid, pt, List.mem_append_left _ hr⟩
    · intro q hcq id' w hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hCallInv q hcq id' w hm
      · simp at hm
    · intro id₁ id₂ q v₁ v₂ hm₁ hm₂
      rcases List.mem_append.1 hm₁ with hm₁ | hm₁
      · rcases List.mem_append.1 hm₂ with hm₂ | hm₂
        · exact hPortUniq id₁ id₂ q v₁ v₂ hm₁ hm₂
        · simp at hm₂
      · simp at hm₁
    · intro r hr
      obtain ⟨id', q', hm⟩ := hRegR r hr
      exact ⟨id', q', List.mem_append_left _ hm⟩
    · intro tid q w hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hT2O tid q w hm
      · simp at hm
    · intro opId' q u' hm
      obtain ⟨tid, qt, hm'⟩ := hO2T opId' q u' hm
      exact ⟨tid, qt, List.mem_append_left _ hm'⟩
    · refine ⟨t2o, ?_, ?_, ?_⟩
      · intro q tid w hq
        by_cases hqp : q = p
        · subst hqp; simp at hq
        · simp only [Function.update_of_ne hqp] at hq
          exact hMapPend q tid w hq
      · intro tid q w hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hMapInv tid q w hm
        · simp at hm
      · intro op₁ tid₂ p₂ v₂ hm hp
        rcases List.mem_append.1 hm with hm | hm
        · obtain ⟨tid₁, hpr⟩ := hMapPrec op₁ tid₂ p₂ v₂ hm hp
          exact ⟨tid₁, precedes_append_right hpr⟩
        · simp at hm
  | writeR u =>
    rw [hpc] at hPc
    rcases hPc with ⟨hAct, hTPNone, _, hR⟩
    have hApply : C.apply (.internal p taskResp) =
        { C with
          regR := some u
          pc := Function.update C.pc p (.ready u) } := by
      simp [OdConfig.apply, hpc]
    rw [hApply]
    refine ⟨hInv.taskLin, hInv.taskWF, ?_, hInv.objWF, ?_, ?_, hInv.calledNotInv,
      hInv.taskPortUniq, ?_, hInv.taskInvToObj, hInv.objRespToTask, hInv.taskMap⟩
    · intro q id w hq
      obtain ⟨hlt, hinv, hno, hpcq⟩ := hInv.taskPendProps q id w hq
      refine ⟨hlt, hinv, hno, ?_⟩
      by_cases hqp : q = p
      · subst hqp; rw [hTPNone] at hq; cases hq
      · simp only [Function.update_of_ne hqp]; exact hpcq
    · intro q id w hq
      obtain ⟨hlt, hinv, hno, _⟩ := hInv.objPendProps q id w hq
      refine ⟨hlt, hinv, hno, ?_⟩
      by_cases hqp : q = p
      · subst hqp; simp [Function.update_self]
      · simp only [Function.update_of_ne hqp]
        exact (hInv.objPendProps q id w hq).2.2.2
    · intro q
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self]
        exact ⟨hAct, hTPNone, fun _ => rfl, hR⟩
      · have hqPc := hInv.pcProps q
        simp only [Function.update_of_ne hqp]
        cases hcq : C.pc q with
        | idle =>
          rw [hcq] at hqPc
          exact ⟨hqPc.1, hqPc.2.1, fun _ => rfl⟩
        | readR w =>
          rw [hcq] at hqPc
          exact ⟨hqPc.1, hqPc.2.1, fun _ => rfl⟩
        | invTask w =>
          rw [hcq] at hqPc
          exact hqPc
        | waitTask =>
          rw [hcq] at hqPc
          exact hqPc
        | writeR u' =>
          rw [hcq] at hqPc
          exact hqPc
        | ready u' =>
          rw [hcq] at hqPc
          exact ⟨hqPc.1, hqPc.2.1, fun _ => rfl, hqPc.2.2.2⟩
    · intro r hr
      injection hr with hr'; subst hr'
      exact hR

private theorem odInv_step_finish {n : ℕ} {V : Type} {A : PortedSpec n V}
    {C : OdConfig n V} (hInv : OdInv A C) (p : Fin n)
    (hen : OdEnabled A C (.finish p)) : OdInv A (C.apply (.finish p)) := by
  simp only [OdEnabled] at hen
  rcases hen with ⟨id, v, u, hAct, hPcP⟩
  have hPc := hInv.pcProps p
  rw [hPcP] at hPc
  rcases hPc with ⟨⟨id', v', hid'⟩, hTPNone, hCallR, hR⟩
  rw [hAct] at hid'
  injection hid' with hidv; injection hidv with hid _; subst id'
  rcases hInv with ⟨hLin, ⟨tAct, hTWF, hTAct⟩, hTPend, ⟨oAct, hOWF, hOAct⟩, hOPend,
    hPcAll, hCallInv, hPortUniq, hRegR, hT2O, hO2T, ⟨t2o, hMapPend, hMapInv, hMapPrec⟩⟩
  have hOWFp := wellFormedEnd_props hOWF
  obtain ⟨hidLt, hInvMem, hNoResp, _⟩ := hOPend p id v hAct
  have hOSome : oAct p = some id := (hOAct p id).2 ⟨v, hAct⟩
  have hApply : C.apply (.finish p) =
      { C with
        pc := Function.update C.pc p .idle
        activeCall := Function.update C.activeCall p none
        objHist := C.objHist ++ [.resp id p u] } := by
    simp [OdConfig.apply, hAct, hPcP]
  rw [hApply]
  refine ⟨hLin, ⟨tAct, hTWF, hTAct⟩, ?_,
    ⟨Function.update oAct p none, .resp hOWF hOSome, ?_⟩, ?_, ?_,
    hCallInv, hPortUniq, hRegR, ?_, ?_, ?_⟩
  · intro q tid w hq
    obtain ⟨hlt, hinv, hno, hpcq⟩ := hTPend q tid w hq
    refine ⟨hlt, hinv, hno, ?_⟩
    by_cases hqp : q = p
    · subst hqp; rw [hTPNone] at hq; cases hq
    · simp only [Function.update_of_ne hqp]; exact hpcq
  · intro pt id'
    by_cases hpt : pt = p
    · subst hpt; simp only [Function.update_self]
      constructor
      · intro h; cases h
      · rintro ⟨w, hw⟩; cases hw
    · simp only [Function.update_of_ne hpt, hOAct pt id']
  · intro q id' w hq
    by_cases hqp : q = p
    · subst hqp; simp at hq
    · simp only [Function.update_of_ne hqp] at hq
      obtain ⟨hlt, hinv, hno, hneIdle⟩ := hOPend q id' w hq
      refine ⟨hlt, List.mem_append_left _ hinv, fun p' u' hm => ?_, ?_⟩
      · rcases List.mem_append.1 hm with hm | hm
        · exact hno p' u' hm
        · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
          rcases hm with ⟨hidEq, _, _⟩
          subst hidEq
          have hinvU := hOWFp.2.2.2 id' q p w v hinv hInvMem
          exact hqp hinvU.1
      · simp only [Function.update_of_ne hqp]; exact hneIdle
  · intro q
    by_cases hqp : q = p
    · subst hqp
      simp only [Function.update_self]
      exact ⟨trivial, hTPNone, hCallR⟩
    · have hqPc := hPcAll q
      simp only [Function.update_of_ne hqp]
      exact hqPc
  · intro tid q w hm
    obtain ⟨opId, r, hmr⟩ := hT2O tid q w hm
    exact ⟨opId, r, List.mem_append_left _ hmr⟩
  · intro opId q w hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hO2T opId q w hm
    · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩
      exact hR
  · refine ⟨t2o, ?_, ?_, ?_⟩
    · intro q tid w hq
      by_cases hqp : q = p
      · subst hqp; rw [hTPNone] at hq; cases hq
      · simp only [Function.update_of_ne hqp]; exact hMapPend q tid w hq
    · intro tid q w hm
      exact List.mem_append_left _ (hMapInv tid q w hm)
    · intro op₁ tid₂ p₂ v₂ hm hp
      rw [precedes_append_resp_iff] at hp
      exact hMapPrec op₁ tid₂ p₂ v₂ hm hp

private theorem odInv_of_reachable {n : ℕ} {V : Type} {A : PortedSpec n V}
    {C : OdConfig n V} (h : OdReachable A C) : OdInv A C := by
  induction h with
  | init => exact odInv_init A
  | step m _ hen ih =>
    cases m with
    | invoke p v => exact odInv_step_invoke ih p v hen
    | internal p tr => exact odInv_step_internal ih p tr hen
    | finish p => exact odInv_step_finish ih p hen

/-- **One-Shot Task Usage of Figure 1 (`[4]` CHT'17 elimination):**
In every reachable configuration `C` of Figure 1 (`O_D`), every port `p : Fin n` invokes the
underlying `(n, k)`-SA task `A` at most once: specifically, any Footnote-2 linearization `W` of
`C.taskHist` satisfies `OneShotSeq (W.linSteps.map Prod.snd)`. -/
theorem od_one_shot_task_discipline {n : ℕ} {V : Type} {A : PortedSpec n V}
    {C : OdConfig n V} (h : OdReachable A C) :
    Nonempty (Footnote2LinWitness A [] C.taskHist) ∧
    ∀ W : Footnote2LinWitness A [] C.taskHist, OneShotSeq (W.linSteps.map Prod.snd) := by
  have hInv := odInv_of_reachable h
  refine ⟨hInv.taskLin, fun W => ?_⟩
  rw [OneShotSeq, List.map_map]
  have hPortUniq := hInv.taskPortUniq
  have hnd := W.nodup_ids
  have hinv := W.inv_mem
  generalize W.linSteps = ls at hnd hinv ⊢
  induction ls with
  | nil => exact List.nodup_nil
  | cons e rest ih =>
    simp only [List.map_cons, Function.comp_apply, List.nodup_cons] at hnd ⊢
    refine ⟨?_, ih hnd.2 (fun x hx => hinv x (List.mem_cons_of_mem _ hx))⟩
    intro hm
    rcases List.mem_map.1 hm with ⟨e', he', hpEq⟩
    dsimp only [Function.comp_apply] at hpEq
    have h1 := hinv e List.mem_cons_self
    have h2 := hinv e' (List.mem_cons_of_mem _ he')
    rw [hpEq] at h2
    have hidEq : e.1 = e'.1 :=
      hPortUniq e.1 e'.1 e.2.1 e.2.2.1 e'.2.2.1 h1 h2
    exact hnd.1 (hidEq ▸ List.mem_map_of_mem he')

private theorem seqValidityFrom_mem {n : ℕ} {V : Type} :
    ∀ (seen : List V) (S : SeqExec n V), SeqValidityFrom seen S →
      ∀ t ∈ S, t.2.2 ∈ S.map (fun x => x.2.1) ∨ t.2.2 ∈ seen
  | _, [], _, _, hm => False.elim (List.not_mem_nil hm)
  | seen, (p, v, u) :: rest, ⟨hu, hrest⟩, t, hm => by
    rcases List.mem_cons.1 hm with rfl | ht
    · rcases hu with rfl | hseen
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hseen
    · rcases seqValidityFrom_mem (v :: seen) rest hrest t ht with hmap | hseen
      · exact Or.inl (List.mem_cons_of_mem _ hmap)
      · rcases List.mem_cons.1 hseen with heq | hseen'
        · exact Or.inl (heq ▸ List.mem_cons_self)
        · exact Or.inr hseen'

/-- **Concurrent Validity and `k`-Agreement of Figure 1 (`O_D`):**
In every reachable configuration `C` of Figure 1 (`O_D`) over any valid `(n, k)`-SA task `A`,
every response returned by `O_D` (and every value stored in `regR`) was previously proposed to
`O_D`, and the set of all responses returned by `O_D` has cardinality at most `k`. -/
theorem od_concurrent_validity_and_k_agreement {n k : ℕ} {V : Type} [DecidableEq V]
    {A : PortedSpec n V} (hA : ValidSATaskSpec n k V A)
    {C : OdConfig n V} (h : OdReachable A C) :
    (∀ u ∈ histResps C.objHist, u ∈ histProps C.objHist) ∧
    (∀ r, C.regR = some r → r ∈ histProps C.objHist) ∧
    (histResps C.objHist).toFinset.card ≤ k := by
  have hInv := odInv_of_reachable h
  obtain ⟨⟨W⟩, hOS⟩ := od_one_shot_task_discipline h
  have hOSW := hOS W
  have hVal : SeqValidity (W.linSteps.map Prod.snd) := hA.oneshot_validity _ W.seq_valid hOSW
  have hAgr : SeqKAgreement k (W.linSteps.map Prod.snd) := hA.oneshot_agreement _ W.seq_valid hOSW
  have hTaskRespMem : ∀ tid q u, .resp tid q u ∈ C.taskHist →
      u ∈ (W.linSteps.map Prod.snd).map (fun x => x.2.2) := by
    intro tid q u hr
    obtain ⟨v, hv⟩ := W.resp_mem tid q u hr
    exact List.mem_map.2 ⟨(q, v, u), List.mem_map.2 ⟨(tid, q, v, u), hv, rfl⟩, rfl⟩
  have hTaskRespProp : ∀ tid q u, .resp tid q u ∈ C.taskHist → u ∈ histProps C.objHist := by
    intro tid q u hr
    obtain ⟨v, hv⟩ := W.resp_mem tid q u hr
    have hmem := seqValidityFrom_mem [] (W.linSteps.map Prod.snd) hVal (q, v, u)
      (List.mem_map.2 ⟨(tid, q, v, u), hv, rfl⟩)
    rcases hmem with hmap | hnil
    · rcases List.mem_map.1 hmap with ⟨⟨q', v', u'⟩, hmq, heq⟩
      dsimp only at heq; subst heq
      rcases List.mem_map.1 hmq with ⟨e, he, heq'⟩
      have hInvE := W.inv_mem e he
      have hEqV : v' = e.2.2.1 := (congrArg (fun x => x.2.1) heq').symm
      rw [hEqV]
      obtain ⟨opId, q₀, hObj⟩ := hInv.taskInvToObj e.1 e.2.1 e.2.2.1 hInvE
      exact mem_histProps_iff.2 ⟨opId, q₀, hObj⟩
    · simp at hnil
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨opId, p, hr⟩ := mem_histResps_iff.1 hu
    obtain ⟨tid, q, htr⟩ := hInv.objRespToTask opId p u hr
    exact hTaskRespProp tid q u htr
  · intro r hr
    obtain ⟨tid, q, htr⟩ := hInv.regRResp r hr
    exact hTaskRespProp tid q r htr
  · refine le_trans (Finset.card_le_card ?_) hAgr
    intro u hu
    simp only [List.mem_toFinset] at hu ⊢
    obtain ⟨opId, p, hr⟩ := mem_histResps_iff.1 hu
    obtain ⟨tid, q, htr⟩ := hInv.objRespToTask opId p u hr
    exact hTaskRespMem tid q u htr

/-- Progress rank for one active call on port `p` in Figure 1 (`O_D`). -/
def odPortRank {V : Type} : OdPortPC V → ℕ
  | .idle => 0
  | .ready _ => 1
  | .writeR _ => 2
  | .waitTask => 3
  | .invTask _ => 4
  | .readR _ => 5

/-- Single-step progress for any active port `p` in Figure 1 (`O_D`): `p` always admits an enabled
move (`.finish p` at `.ready`, or `.internal p _` otherwise) that strictly decreases
`odPortRank`. -/
theorem od_active_port_progress {n : ℕ} {V : Type} {A : PortedSpec n V}
    {C : OdConfig n V} (h : OdReachable A C) {p : Fin n} (hne : C.pc p ≠ .idle) :
    ∃ m : OdMove n V, OdEnabled A C m ∧
      ((m = .finish p ∧ (C.apply m).pc p = .idle) ∨
       ((∃ ro, m = .internal p ro) ∧ odPortRank ((C.apply m).pc p) < odPortRank (C.pc p))) := by
  have hInv := odInv_of_reachable h
  have hPc := hInv.pcProps p
  cases hpc : C.pc p with
  | idle => exact False.elim (hne hpc)
  | readR v =>
    refine ⟨.internal p none, by simp [OdEnabled, hpc], Or.inr ⟨⟨none, rfl⟩, ?_⟩⟩
    cases hreg : C.regR with
    | none => simp [OdConfig.apply, hpc, hreg, Function.update_self, odPortRank]
    | some r => simp [OdConfig.apply, hpc, hreg, Function.update_self, odPortRank]
  | invTask v =>
    refine ⟨.internal p none, by simp [OdEnabled, hpc], Or.inr ⟨⟨none, rfl⟩, ?_⟩⟩
    simp [OdConfig.apply, hpc, Function.update_self, odPortRank]
  | waitTask =>
    rw [hpc] at hPc
    rcases hPc with ⟨⟨opId, v, _, tid, hPend⟩, _⟩
    obtain ⟨_, hInvMem, hNoResp, _⟩ := hInv.taskPendProps p tid v hPend
    obtain ⟨W⟩ := hInv.taskLin
    obtain ⟨tAct, hTWF, hTAct⟩ := hInv.taskWF
    have hTWFp := wellFormedEnd_props hTWF
    have hUniq : ∀ p' v', .inv tid p' v' ∈ C.taskHist → p' = p ∧ v' = v := by
      intro p' v' hm
      exact hTWFp.2.2.2 tid p' p v' v hm hInvMem
    obtain ⟨u, hu⟩ := exists_footnote2_completion W hInvMem hNoResp hUniq
    refine ⟨.internal p (some u), ?_, Or.inr ⟨⟨some u, rfl⟩, ?_⟩⟩
    · simp only [OdEnabled, hpc]
      exact ⟨tid, v, u, hPend, rfl, hu⟩
    · simp [OdConfig.apply, hpc, hPend, Function.update_self, odPortRank]
  | writeR u =>
    refine ⟨.internal p none, by simp [OdEnabled, hpc], Or.inr ⟨⟨none, rfl⟩, ?_⟩⟩
    simp [OdConfig.apply, hpc, Function.update_self, odPortRank]
  | ready u =>
    rw [hpc] at hPc
    rcases hPc with ⟨⟨opId, v, hAct⟩, _⟩
    refine ⟨.finish p, ⟨opId, v, u, hAct, hpc⟩, Or.inl ⟨rfl, ?_⟩⟩
    simp [OdConfig.apply, hAct, hpc, Function.update_self]

/-- **Wait-Freedom of Figure 1 (`O_D`):**
1. From any reachable configuration `C`, any active port `p` finishes its `ProposeSA` call in at
   most `5` enabled steps of port `p`.
2. In any infinite admissible execution `Cseq` of `O_D` where port `p` takes infinitely many steps
   (`.internal p _` or `.finish p`), every active call on port `p` eventually returns to
   `.idle`. -/
theorem od_waitFree {n : ℕ} {V : Type} (A : PortedSpec n V) :
    (∀ (C : OdConfig n V), OdReachable A C → ∀ p : Fin n, C.pc p ≠ .idle →
      ∃ C', OdReachable A C' ∧ C'.pc p = .idle) ∧
    (∀ (Cseq : ℕ → OdConfig n V) (moves : ℕ → OdMove n V) (p : Fin n) (t₀ : ℕ),
      Cseq 0 = OdConfig.init n V →
      (∀ t, OdEnabled A (Cseq t) (moves t) ∧ Cseq (t + 1) = (Cseq t).apply (moves t)) →
      (∀ k, ∃ t ≥ k, (∃ ro, moves t = .internal p ro) ∨ moves t = .finish p) →
      ∃ t ≥ t₀, (Cseq t).pc p = .idle) := by
  have hReachStep : ∀ (r : ℕ) (C : OdConfig n V), OdReachable A C → ∀ p : Fin n,
      odPortRank (C.pc p) ≤ r → C.pc p ≠ .idle →
      ∃ C', OdReachable A C' ∧ C'.pc p = .idle := by
    intro r
    induction r with
    | zero =>
      intro C _ p hr hne
      cases hpc : C.pc p <;> simp [hpc, odPortRank] at hr hne
    | succ r ih =>
      intro C hC p hr hne
      obtain ⟨m, hmEn, hmRes⟩ := od_active_port_progress hC hne
      have hC' : OdReachable A (C.apply m) := .step m hC hmEn
      rcases hmRes with ⟨_, hIdle⟩ | ⟨_, hRank⟩
      · exact ⟨C.apply m, hC', hIdle⟩
      · by_cases hne' : (C.apply m).pc p = .idle
        · exact ⟨C.apply m, hC', hne'⟩
        · exact ih (C.apply m) hC' p (by omega) hne'
  refine ⟨fun C hC p hne => hReachStep 5 C hC p (by cases C.pc p <;> simp [odPortRank]) hne, ?_⟩
  intro Cseq moves p t₀ h0 hStep hFair
  have hRankMono : ∀ t, (Cseq t).pc p ≠ .idle →
      (Cseq (t + 1)).pc p = .idle ∨
      ((∃ ro, moves t = .internal p ro) ∧
        odPortRank ((Cseq (t + 1)).pc p) < odPortRank ((Cseq t).pc p)) ∨
      (Cseq (t + 1)).pc p = (Cseq t).pc p := by
    intro t hne
    rw [(hStep t).2]
    cases hm : moves t with
    | invoke q v =>
      have hEn := (hStep t).1
      rw [hm] at hEn
      have hqp : p ≠ q := fun heq => hne (heq ▸ hEn)
      exact Or.inr (Or.inr (by simp [OdConfig.apply, Function.update_of_ne hqp]))
    | finish q =>
      by_cases hqp : q = p
      · subst q
        have hEn := (hStep t).1
        rw [hm] at hEn
        rcases hEn with ⟨id, v, u, hAct, hPcQ⟩
        exact Or.inl (by simp [OdConfig.apply, hAct, hPcQ, Function.update_self])
      · have hEn := (hStep t).1
        rw [hm] at hEn
        rcases hEn with ⟨id, v, u, hAct, hPcQ⟩
        exact Or.inr (Or.inr (by simp [OdConfig.apply, hAct, hPcQ, Function.update_of_ne (Ne.symm hqp)]))
    | internal q ro =>
      by_cases hqp : q = p
      · subst q
        have hEn := (hStep t).1
        rw [hm] at hEn
        cases hpc : (Cseq t).pc p with
        | idle => exact False.elim (hne hpc)
        | ready u => simp [OdEnabled, hpc] at hEn
        | readR v =>
          cases hreg : (Cseq t).regR with
          | none =>
            exact Or.inr (Or.inl ⟨⟨ro, rfl⟩,
              by simp [OdConfig.apply, hpc, hreg, Function.update_self, odPortRank]⟩)
          | some r =>
            exact Or.inr (Or.inl ⟨⟨ro, rfl⟩,
              by simp [OdConfig.apply, hpc, hreg, Function.update_self, odPortRank]⟩)
        | invTask v =>
          exact Or.inr (Or.inl ⟨⟨ro, rfl⟩,
            by simp [OdConfig.apply, hpc, Function.update_self, odPortRank]⟩)
        | waitTask =>
          simp only [OdEnabled, hpc] at hEn
          rcases hEn with ⟨id, v, u, hPend, rfl, _⟩
          exact Or.inr (Or.inl ⟨⟨some u, rfl⟩,
            by simp [OdConfig.apply, hpc, hPend, Function.update_self, odPortRank]⟩)
        | writeR u =>
          exact Or.inr (Or.inl ⟨⟨ro, rfl⟩,
            by simp [OdConfig.apply, hpc, Function.update_self, odPortRank]⟩)
      · cases hpc : (Cseq t).pc q with
        | idle | ready _ => exact Or.inr (Or.inr (by simp [OdConfig.apply, hpc]))
        | readR v =>
          cases hreg : (Cseq t).regR with
          | none =>
            exact Or.inr (Or.inr (by
              simp [OdConfig.apply, hpc, hreg, Function.update_of_ne (Ne.symm hqp)]))
          | some r =>
            exact Or.inr (Or.inr (by
              simp [OdConfig.apply, hpc, hreg, Function.update_of_ne (Ne.symm hqp)]))
        | invTask v =>
          exact Or.inr (Or.inr (by
            simp [OdConfig.apply, hpc, Function.update_of_ne (Ne.symm hqp)]))
        | waitTask =>
          cases htp : (Cseq t).taskPending q with
          | none => exact Or.inr (Or.inr (by simp [OdConfig.apply, hpc, htp]))
          | some _ =>
            cases ro with
            | none => exact Or.inr (Or.inr (by simp [OdConfig.apply, hpc, htp]))
            | some u =>
              exact Or.inr (Or.inr (by
                simp [OdConfig.apply, hpc, htp, Function.update_of_ne (Ne.symm hqp)]))
        | writeR u =>
          exact Or.inr (Or.inr (by
            simp [OdConfig.apply, hpc, Function.update_of_ne (Ne.symm hqp)]))
  suffices hByRank : ∀ (r : ℕ) (t : ℕ), odPortRank ((Cseq t).pc p) ≤ r →
      ∃ t' ≥ t, (Cseq t').pc p = .idle from
    hByRank 5 t₀ (by cases (Cseq t₀).pc p <;> simp [odPortRank])
  intro r
  induction r with
  | zero =>
    intro t hr
    cases hpc : (Cseq t).pc p with
    | idle => exact ⟨t, le_rfl, hpc⟩
    | _ => simp [hpc, odPortRank] at hr
  | succ r ih =>
    intro t hr
    by_cases hIdle : (Cseq t).pc p = .idle
    · exact ⟨t, le_rfl, hIdle⟩
    · have hStepRank : ∃ t' ≥ t, (Cseq t').pc p = .idle ∨
          odPortRank ((Cseq t').pc p) < odPortRank ((Cseq t).pc p) := by
        by_contra hNo
        have hAll : ∀ s ≥ t, (Cseq s).pc p ≠ .idle ∧
            odPortRank ((Cseq s).pc p) ≥ odPortRank ((Cseq t).pc p) := fun s hts =>
          ⟨fun hi => hNo ⟨s, hts, Or.inl hi⟩,
            Nat.not_lt.1 (fun hlt => hNo ⟨s, hts, Or.inr hlt⟩)⟩
        have hStay : ∀ s ≥ t, (Cseq s).pc p = (Cseq t).pc p := by
          intro s hts
          obtain ⟨m, rfl⟩ : ∃ m, s = t + m := ⟨s - t, by omega⟩
          induction m with
          | zero => rfl
          | succ m ihm =>
            have hEqM := ihm (by omega)
            have hneM := (hAll (t + m) (by omega)).1
            rcases hRankMono (t + m) hneM with hi | ⟨_, hlt⟩ | hsame
            · exact False.elim ((hAll (t + m + 1) (by omega)).1 hi)
            · rw [hEqM] at hlt
              exact False.elim (Nat.not_lt.2 (hAll (t + m + 1) (by omega)).2 hlt)
            · rw [← Nat.add_assoc, hsame, hEqM]
        obtain ⟨t', ht'ge, hm'⟩ := hFair t
        have hEqT' := hStay t' ht'ge
        rcases hm' with ⟨ro, hmInt⟩ | hmFin
        · rcases hRankMono t' (hAll t' ht'ge).1 with hi | ⟨_, hlt⟩ | hsame
          · exact (hAll (t' + 1) (by omega)).1 hi
          · rw [hEqT'] at hlt
            exact Nat.not_lt.2 (hAll (t' + 1) (by omega)).2 hlt
          · have hEn := (hStep t').1
            rw [hmInt] at hEn
            rw [(hStep t').2, hmInt] at hsame
            cases hpc : (Cseq t').pc p with
            | idle => exact (hAll t' ht'ge).1 hpc
            | ready u => simp [OdEnabled, hpc] at hEn
            | readR v =>
              cases hreg : (Cseq t').regR with
              | none => simp [OdConfig.apply, hpc, hreg, Function.update_self] at hsame
              | some r' => simp [OdConfig.apply, hpc, hreg, Function.update_self] at hsame
            | invTask v => simp [OdConfig.apply, hpc, Function.update_self] at hsame
            | waitTask =>
              simp only [OdEnabled, hpc] at hEn
              rcases hEn with ⟨id, v, u, hPend, rfl, _⟩
              simp [OdConfig.apply, hpc, hPend, Function.update_self] at hsame
            | writeR u => simp [OdConfig.apply, hpc, Function.update_self] at hsame
        · have hEn := (hStep t').1
          rw [hmFin] at hEn
          rcases hEn with ⟨id, v, u, hAct, hPc'⟩
          have hi : (Cseq (t' + 1)).pc p = .idle := by
            rw [(hStep t').2, hmFin]
            simp [OdConfig.apply, hAct, hPc', Function.update_self]
          exact (hAll (t' + 1) (by omega)).1 hi
      rcases hStepRank with ⟨t', ht'ge, hIdle' | hLt⟩
      · exact ⟨t', ht'ge, hIdle'⟩
      · obtain ⟨t'', ht''ge, hIdle''⟩ := ih t' (by omega)
        exact ⟨t'', by omega, hIdle''⟩

private theorem wellFormedEnd_nil_id {n : ℕ} {V : Type} {H : List (ObjEvent n V)}
    {nid : ℕ} {act : Fin n → Option ℕ} (hw : WellFormedEnd H nid act) (he : H = []) :
    nid = 0 := by
  cases hw with
  | nil => rfl
  | inv _ _ => simp at he
  | resp _ _ => simp at he

private structure OdSeqInv {n : ℕ} {V : Type} (C : OdConfig n V) : Prop where
  oneActive : ∀ p q, C.pc p ≠ .idle → C.pc q ≠ .idle → p = q
  regSomeNoTask : C.regR.isSome = true →
    ∀ q, (∀ w, C.pc q ≠ .invTask w) ∧ C.pc q ≠ .waitTask ∧ ∀ u, C.pc q ≠ .writeR u
  regNoneEmpty : C.regR = none →
    (∀ id q u, .resp id q u ∉ C.objHist) ∧
    ((∀ q, C.pc q = .idle) → C.objHist = [] ∧ C.taskHist = []) ∧
    (∀ p v, C.pc p = .readR v → C.objHist = [.inv 0 p v] ∧ C.taskHist = [] ∧
      C.taskNextId = 0) ∧
    (∀ p v, C.pc p = .invTask v → C.objHist = [.inv 0 p v] ∧ C.taskHist = [] ∧
      C.taskNextId = 0)
  objState :
    (C.objHist = [] ∧ C.regR = none ∧ ∀ p, C.pc p = .idle) ∨
    (∃ p₀ v₀,
      (∃ rest, C.objHist = .inv 0 p₀ v₀ :: rest) ∧
      (∀ id q u, .resp id q u ∈ C.objHist → u = v₀) ∧
      (∀ r, C.regR = some r → r = v₀) ∧
      (∀ q u, C.pc q = .writeR u → u = v₀) ∧
      (∀ q u, C.pc q = .ready u → u = v₀ ∧ C.regR = some v₀) ∧
      (∀ q, C.pc q = .waitTask →
        C.taskHist = [.inv 0 q v₀] ∧ C.taskPending q = some (0, v₀)))

private theorem odSeqInv_of_reachable {n k : ℕ} {V : Type} [DecidableEq V]
    {A : PortedSpec n V} (hA : ValidSATaskSpec n k V A)
    {C : OdConfig n V} (h : OdSeqReachable A C) : OdSeqInv C := by
  induction h with
  | init =>
    refine ⟨fun _ _ h => False.elim (h rfl), fun h => by simp [OdConfig.init] at h,
      ?_, Or.inl ⟨rfl, rfl, fun _ => rfl⟩⟩
    intro _
    refine ⟨fun _ _ _ h => by simp [OdConfig.init] at h,
      fun _ => ⟨rfl, rfl⟩,
      fun _ _ h => by simp [OdConfig.init] at h,
      fun _ _ h => by simp [OdConfig.init] at h⟩
  | @step C m hSeq hen hAllIdle ih =>
    have hInv := odInv_of_reachable (odSeqReachable_to_reachable hSeq)
    cases m with
    | invoke p v =>
      have hIdle := hAllIdle p v rfl
      have hApply : C.apply (.invoke p v) =
          { C with
            pc := Function.update C.pc p (.readR v)
            activeCall := Function.update C.activeCall p (some (C.objNextId, v))
            objNextId := C.objNextId + 1
            objHist := C.objHist ++ [.inv C.objNextId p v] } := rfl
      rw [hApply]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q₁ q₂ hq₁ hq₂
        by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
        · exact h1.trans h2.symm
        · simp [Function.update_of_ne h2, hIdle q₂] at hq₂
        · simp [Function.update_of_ne h1, hIdle q₁] at hq₁
        · simp [Function.update_of_ne h1, hIdle q₁] at hq₁
      · intro hreg q
        have hS := ih.regSomeNoTask hreg q
        by_cases hqp : q = p
        · subst q; simp [Function.update_self]
        · simp only [Function.update_of_ne hqp]; exact hS
      · intro hr
        obtain ⟨hNoResp, hAllI, _, _⟩ := ih.regNoneEmpty hr
        obtain ⟨hO0, hT0⟩ := hAllI hIdle
        have hNext0 : C.objNextId = 0 := by
          obtain ⟨_, hOWF, _⟩ := hInv.objWF
          exact wellFormedEnd_nil_id hOWF hO0
        refine ⟨fun id q u hm => ?_, ?_, ?_, ?_⟩
        · rcases List.mem_append.1 hm with hm | hm
          · exact hNoResp id q u hm
          · simp at hm
        · intro hAll'
          have := hAll' p
          simp [Function.update_self] at this
        · intro q w hq
          by_cases hqp : q = p
          · subst q
            simp only [Function.update_self, OdPortPC.readR.injEq] at hq
            subst w
            have hTN0 : C.taskNextId = 0 := by
              obtain ⟨_, hTWF, _⟩ := hInv.taskWF
              exact wellFormedEnd_nil_id hTWF hT0
            simp [hO0, hT0, hNext0, hTN0]
          · simp [Function.update_of_ne hqp, hIdle q] at hq
        · intro q w hq
          by_cases hqp : q = p
          · subst q; simp [Function.update_self] at hq
          · simp [Function.update_of_ne hqp, hIdle q] at hq
      · rcases ih.objState with ⟨hO0, hR0, _⟩ | ⟨p₀, v₀, ⟨rest, hHead⟩, hResp, hReg, _, _, _⟩
        · have hNext0 : C.objNextId = 0 := by
            obtain ⟨_, hOWF, _⟩ := hInv.objWF
            exact wellFormedEnd_nil_id hOWF hO0
          refine Or.inr ⟨p, v, ⟨[], by simp [hO0, hNext0]⟩, ?_, ?_, ?_, ?_, ?_⟩
          · intro id q u hm; simp [hO0] at hm
          · intro r hr; rw [hR0] at hr; cases hr
          · intro q u hq; by_cases hqp : q = p <;> simp [hqp, hIdle q] at hq
          · intro q u hq; by_cases hqp : q = p <;> simp [hqp, hIdle q] at hq
          · intro q hq; by_cases hqp : q = p <;> simp [hqp, hIdle q] at hq
        · refine Or.inr ⟨p₀, v₀, ⟨rest ++ [.inv C.objNextId p v], by simp [hHead]⟩, ?_,
            hReg, ?_, ?_, ?_⟩
          · intro id q u hm
            rcases List.mem_append.1 hm with hm | hm
            · exact hResp id q u hm
            · simp at hm
          · intro q u hq; by_cases hqp : q = p <;> simp [hqp, hIdle q] at hq
          · intro q u hq; by_cases hqp : q = p <;> simp [hqp, hIdle q] at hq
          · intro q hq; by_cases hqp : q = p <;> simp [hqp, hIdle q] at hq
    | internal p tr =>
      cases hpc : C.pc p with
      | idle => simp [OdEnabled, hpc] at hen
      | ready u => simp [OdEnabled, hpc] at hen
      | readR v =>
        cases hreg : C.regR with
        | none =>
          have hApply : C.apply (.internal p tr) =
              { C with pc := Function.update C.pc p (.invTask v) } := by
            simp [OdConfig.apply, hpc, hreg]
          rw [hApply]
          obtain ⟨hNoResp, _, hRead, _⟩ := ih.regNoneEmpty hreg
          obtain ⟨hO1, hT0, hTN0⟩ := hRead p v hpc
          refine ⟨?_, fun hrg => by simp [hreg] at hrg, ?_, ?_⟩
          · intro q₁ q₂ hq₁ hq₂
            by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
            · exact h1.trans h2.symm
            · simp only [Function.update_of_ne h2] at hq₂
              exact False.elim (h2 (ih.oneActive p q₂ (by simp [hpc]) hq₂).symm)
            · simp only [Function.update_of_ne h1] at hq₁
              exact False.elim (h1 (ih.oneActive q₁ p hq₁ (by simp [hpc])))
            · simp only [Function.update_of_ne h1] at hq₁
              simp only [Function.update_of_ne h2] at hq₂
              exact ih.oneActive q₁ q₂ hq₁ hq₂
          · intro _
            refine ⟨hNoResp,
              fun hAllI => False.elim (by have := hAllI p; simp [Function.update_self] at this),
              fun q w hq => ?_, fun q w hq => ?_⟩
            · by_cases hqp : q = p
              · subst q; simp [Function.update_self] at hq
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
            · by_cases hqp : q = p
              · subst q; simp only [Function.update_self, OdPortPC.invTask.injEq] at hq
                subst w; exact ⟨hO1, hT0, hTN0⟩
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
          · rcases ih.objState with ⟨hO0, _, _⟩ | ⟨p₀, v₀, ⟨rest, hHead⟩, hResp, hReg, _, _, _⟩
            · rw [hO0] at hO1; cases hO1
            · refine Or.inr ⟨p₀, v₀, ⟨rest, hHead⟩, hResp, hReg, ?_, ?_, ?_⟩
              · intro q u hq; by_cases hqp : q = p
                · subst q; simp [Function.update_self] at hq
                · simp only [Function.update_of_ne hqp] at hq
                  exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
              · intro q u hq; by_cases hqp : q = p
                · subst q; simp [Function.update_self] at hq
                · simp only [Function.update_of_ne hqp] at hq
                  exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
              · intro q hq; by_cases hqp : q = p
                · subst q; simp [Function.update_self] at hq
                · simp only [Function.update_of_ne hqp] at hq
                  exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
        | some r =>
          have hApply : C.apply (.internal p tr) =
              { C with pc := Function.update C.pc p (.ready r) } := by
            simp [OdConfig.apply, hpc, hreg]
          rw [hApply]
          rcases ih.objState with ⟨_, hR0, _⟩ | ⟨p₀, v₀, ⟨rest, hHead⟩, hResp, hReg, _, _, _⟩
          · rw [hR0] at hreg; cases hreg
          · have hrv₀ : r = v₀ := hReg r hreg
            subst r
            have hS := ih.regSomeNoTask (by simp [hreg])
            refine ⟨?_, ?_, (fun hr => by rw [hreg] at hr; cases hr), ?_⟩
            · intro q₁ q₂ hq₁ hq₂
              by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
              · exact h1.trans h2.symm
              · simp only [Function.update_of_ne h2] at hq₂
                exact False.elim (h2 (ih.oneActive p q₂ (by simp [hpc]) hq₂).symm)
              · simp only [Function.update_of_ne h1] at hq₁
                exact False.elim (h1 (ih.oneActive q₁ p hq₁ (by simp [hpc])))
              · simp only [Function.update_of_ne h1] at hq₁
                simp only [Function.update_of_ne h2] at hq₂
                exact ih.oneActive q₁ q₂ hq₁ hq₂
            · intro _ q
              by_cases hqp : q = p
              · subst q; simp [Function.update_self]
              · simp only [Function.update_of_ne hqp]; exact hS q
            · refine Or.inr ⟨p₀, v₀, ⟨rest, hHead⟩, hResp, hReg, ?_, ?_, ?_⟩
              · intro q u hq; by_cases hqp : q = p
                · subst q; simp [Function.update_self] at hq
                · simp only [Function.update_of_ne hqp] at hq
                  exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
              · intro q u hq; by_cases hqp : q = p
                · subst q; simp only [Function.update_self, OdPortPC.ready.injEq] at hq
                  exact ⟨hq.symm, hreg⟩
                · simp only [Function.update_of_ne hqp] at hq
                  exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
              · intro q hq; by_cases hqp : q = p
                · subst q; simp [Function.update_self] at hq
                · simp only [Function.update_of_ne hqp] at hq
                  exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
      | invTask v =>
        have hreg : C.regR = none := by
          cases hrg : C.regR with
          | none => rfl
          | some _ => exact False.elim ((ih.regSomeNoTask (by simp [hrg]) p).1 v hpc)
        obtain ⟨hNoResp, _, _, hInvSt⟩ := ih.regNoneEmpty hreg
        obtain ⟨hO1, hT0, hTN0⟩ := hInvSt p v hpc
        have hApply : C.apply (.internal p tr) =
            { C with
              pc := Function.update C.pc p .waitTask
              called := Function.update C.called p true
              taskPending := Function.update C.taskPending p (some (0, v))
              taskNextId := 1
              taskHist := [.inv 0 p v] } := by
          simp [OdConfig.apply, hpc, hT0, hTN0]
        rw [hApply]
        refine ⟨?_, fun hrg => by simp [hreg] at hrg, ?_, ?_⟩
        · intro q₁ q₂ hq₁ hq₂
          by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
          · exact h1.trans h2.symm
          · simp only [Function.update_of_ne h2] at hq₂
            exact False.elim (h2 (ih.oneActive p q₂ (by simp [hpc]) hq₂).symm)
          · simp only [Function.update_of_ne h1] at hq₁
            exact False.elim (h1 (ih.oneActive q₁ p hq₁ (by simp [hpc])))
          · simp only [Function.update_of_ne h1] at hq₁
            simp only [Function.update_of_ne h2] at hq₂
            exact ih.oneActive q₁ q₂ hq₁ hq₂
        · intro _
          refine ⟨hNoResp,
            fun hAllI => False.elim (by have := hAllI p; simp [Function.update_self] at this),
            fun q w hq => ?_, fun q w hq => ?_⟩
          · by_cases hqp : q = p
            · subst q; simp [Function.update_self] at hq
            · simp only [Function.update_of_ne hqp] at hq
              exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
          · by_cases hqp : q = p
            · subst q; simp [Function.update_self] at hq
            · simp only [Function.update_of_ne hqp] at hq
              exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
        · rcases ih.objState with ⟨hO0, _, _⟩ | ⟨p₀, v₀, ⟨rest, hHead⟩, hResp, hReg, _, _, _⟩
          · rw [hO0] at hO1; cases hO1
          · have hvEq : v = v₀ := by
              rw [hO1] at hHead
              have h0 : ObjEvent.inv 0 p v = ObjEvent.inv 0 p₀ v₀ := (List.cons.inj hHead).1
              exact (ObjEvent.inv.inj h0).2.2
            subst v
            refine Or.inr ⟨p₀, v₀, ⟨rest, hHead⟩, hResp, hReg, ?_, ?_, ?_⟩
            · intro q u hq; by_cases hqp : q = p
              · subst q; simp [Function.update_self] at hq
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
            · intro q u hq; by_cases hqp : q = p
              · subst q; simp [Function.update_self] at hq
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
            · intro q hq; by_cases hqp : q = p
              · subst q; exact ⟨rfl, Function.update_self _ _ _⟩
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
      | waitTask =>
        have hreg : C.regR = none := by
          cases hrg : C.regR with
          | none => rfl
          | some _ => exact False.elim ((ih.regSomeNoTask (by simp [hrg]) p).2.1 hpc)
        obtain ⟨hNoResp, _, _, _⟩ := ih.regNoneEmpty hreg
        rcases ih.objState with ⟨_, _, hIdleAll⟩ | ⟨p₀, v₀, ⟨rest, hHead⟩, hResp, hReg, _, _, hWt⟩
        · simp [hIdleAll p] at hpc
        · obtain ⟨hTH, hTP⟩ := hWt p hpc
          simp only [OdEnabled, hpc] at hen
          rcases hen with ⟨tid, v, u, hPend, rfl, ⟨W⟩⟩
          rw [hTP] at hPend
          injection hPend with htv; injection htv with htid hvEq; subst tid; subst v
          have hTH' : C.taskHist ++ [.resp 0 p u] = [.inv 0 p v₀, .resp 0 p u] := by
            rw [hTH]; rfl
          rw [hTH'] at W
          have huEq : u = v₀ := by
            have hnd := W.nodup_ids
            have hinv := W.inv_mem
            obtain ⟨v', hv'⟩ := W.resp_mem 0 p u (by simp)
            have hSing : W.linSteps = [(0, p, v', u)] := by
              cases hls : W.linSteps with
              | nil => rw [hls] at hv'; cases hv'
              | cons e₁ restL =>
                cases restL with
                | nil =>
                  rw [hls, List.mem_singleton] at hv'
                  rw [hv']
                | cons e₂ restL' =>
                  have hm1 := hinv e₁ (by rw [hls]; exact List.mem_cons_self)
                  have hm2 := hinv e₂ (by rw [hls]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                  have he1 : e₁.1 = 0 := by
                    rcases List.mem_cons.1 hm1 with h | h
                    · exact (ObjEvent.inv.inj h).1
                    · rw [List.mem_singleton] at h; cases h
                  have he2 : e₂.1 = 0 := by
                    rcases List.mem_cons.1 hm2 with h | h
                    · exact (ObjEvent.inv.inj h).1
                    · rw [List.mem_singleton] at h; cases h
                  rw [hls, List.map_cons, List.map_cons, he1, he2] at hnd
                  simp at hnd
            have hv'Eq : v' = v₀ := by
              have hm := hinv (0, p, v', u) (by rw [hSing]; exact List.mem_cons_self)
              rcases List.mem_cons.1 hm with h | h
              · exact (ObjEvent.inv.inj h).2.2
              · rw [List.mem_singleton] at h; cases h
            subst v'
            have hSeqV := W.seq_valid
            rw [hSing] at hSeqV
            simp only [List.nil_append, List.map_singleton] at hSeqV
            have hOS : OneShotSeq [(p, v₀, u)] := List.nodup_singleton p
            have hVal := hA.oneshot_validity [(p, v₀, u)] hSeqV hOS
            simp only [SeqValidity, SeqValidityFrom, List.not_mem_nil, or_false] at hVal
            exact hVal.1
          subst u
          have hApply : C.apply (.internal p (some v₀)) =
              { C with
                pc := Function.update C.pc p (.writeR v₀)
                taskPending := Function.update C.taskPending p none
                taskHist := C.taskHist ++ [.resp 0 p v₀] } := by
            simp [OdConfig.apply, hpc, hTP]
          rw [hApply]
          refine ⟨?_, fun hrg => by simp [hreg] at hrg, ?_, ?_⟩
          · intro q₁ q₂ hq₁ hq₂
            by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
            · exact h1.trans h2.symm
            · simp only [Function.update_of_ne h2] at hq₂
              exact False.elim (h2 (ih.oneActive p q₂ (by simp [hpc]) hq₂).symm)
            · simp only [Function.update_of_ne h1] at hq₁
              exact False.elim (h1 (ih.oneActive q₁ p hq₁ (by simp [hpc])))
            · simp only [Function.update_of_ne h1] at hq₁
              simp only [Function.update_of_ne h2] at hq₂
              exact ih.oneActive q₁ q₂ hq₁ hq₂
          · intro _
            refine ⟨hNoResp,
              fun hAllI => False.elim (by have := hAllI p; simp [Function.update_self] at this),
              fun q w hq => ?_, fun q w hq => ?_⟩
            · by_cases hqp : q = p
              · subst q; simp [Function.update_self] at hq
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
            · by_cases hqp : q = p
              · subst q; simp [Function.update_self] at hq
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
          · refine Or.inr ⟨p₀, v₀, ⟨rest, hHead⟩, hResp, hReg, ?_, ?_, ?_⟩
            · intro q u hq; by_cases hqp : q = p
              · subst q; simp only [Function.update_self, OdPortPC.writeR.injEq] at hq
                exact hq.symm
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
            · intro q u hq; by_cases hqp : q = p
              · subst q; simp [Function.update_self] at hq
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
            · intro q hq; by_cases hqp : q = p
              · subst q; simp [Function.update_self] at hq
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
      | writeR u =>
        rcases ih.objState with ⟨_, _, hIdleAll⟩ | ⟨p₀, v₀, ⟨rest, hHead⟩, hResp, hReg, hWr, _, _⟩
        · simp [hIdleAll p] at hpc
        · have huv₀ : u = v₀ := hWr p u hpc
          subst u
          have hApply : C.apply (.internal p tr) =
              { C with
                regR := some v₀
                pc := Function.update C.pc p (.ready v₀) } := by
            simp [OdConfig.apply, hpc]
          rw [hApply]
          refine ⟨?_, ?_, (fun hrg => by cases hrg), ?_⟩
          · intro q₁ q₂ hq₁ hq₂
            by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
            · exact h1.trans h2.symm
            · simp only [Function.update_of_ne h2] at hq₂
              exact False.elim (h2 (ih.oneActive p q₂ (by simp [hpc]) hq₂).symm)
            · simp only [Function.update_of_ne h1] at hq₁
              exact False.elim (h1 (ih.oneActive q₁ p hq₁ (by simp [hpc])))
            · simp only [Function.update_of_ne h1] at hq₁
              simp only [Function.update_of_ne h2] at hq₂
              exact ih.oneActive q₁ q₂ hq₁ hq₂
          · intro _ q
            by_cases hqp : q = p
            · subst q; simp [Function.update_self]
            · refine ⟨fun w hq => ?_, fun hq => ?_, fun u' hq => ?_⟩ <;>
                simp only [Function.update_of_ne hqp] at hq
              · exact hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc]))
              · exact hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc]))
              · exact hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc]))
          · refine Or.inr ⟨p₀, v₀, ⟨rest, hHead⟩, hResp, fun r hr => ?_, ?_, ?_, ?_⟩
            · injection hr with hr'; exact hr'.symm
            · intro q u hq; by_cases hqp : q = p
              · subst q; simp [Function.update_self] at hq
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
            · intro q u hq; by_cases hqp : q = p
              · subst q; simp only [Function.update_self, OdPortPC.ready.injEq] at hq
                exact ⟨hq.symm, rfl⟩
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
            · intro q hq; by_cases hqp : q = p
              · subst q; simp [Function.update_self] at hq
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
    | finish p =>
      simp only [OdEnabled] at hen
      rcases hen with ⟨id, v, u, hAct, hpc⟩
      rcases ih.objState with ⟨_, _, hIdleAll⟩ | ⟨p₀, v₀, ⟨rest, hHead⟩, hResp, hReg, _, hRd, _⟩
      · simp [hIdleAll p] at hpc
      · obtain ⟨huv₀, hreg⟩ := hRd p u hpc
        subst u
        have hApply : C.apply (.finish p) =
            { C with
              pc := Function.update C.pc p .idle
              activeCall := Function.update C.activeCall p none
              objHist := C.objHist ++ [.resp id p v₀] } := by
          simp [OdConfig.apply, hAct, hpc]
        rw [hApply]
        have hS := ih.regSomeNoTask (by simp [hreg])
        refine ⟨?_, ?_, (fun hr => by rw [hreg] at hr; cases hr), ?_⟩
        · intro q₁ q₂ hq₁ hq₂
          by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
          · exact h1.trans h2.symm
          · simp only [Function.update_of_ne h2] at hq₂
            exact False.elim (h2 (ih.oneActive p q₂ (by simp [hpc]) hq₂).symm)
          · simp only [Function.update_of_ne h1] at hq₁
            exact False.elim (h1 (ih.oneActive q₁ p hq₁ (by simp [hpc])))
          · simp only [Function.update_of_ne h1] at hq₁
            simp only [Function.update_of_ne h2] at hq₂
            exact ih.oneActive q₁ q₂ hq₁ hq₂
        · intro _ q
          by_cases hqp : q = p
          · subst q; simp [Function.update_self]
          · simp only [Function.update_of_ne hqp]; exact hS q
        · refine Or.inr ⟨p₀, v₀, ⟨rest ++ [.resp id p v₀], by simp [hHead]⟩, ?_, hReg,
            ?_, ?_, ?_⟩
          · intro id' q u' hm
            rcases List.mem_append.1 hm with hm | hm
            · exact hResp id' q u' hm
            · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
              exact hm.2.2
          · intro q u' hq; by_cases hqp : q = p
            · subst q; simp [Function.update_self] at hq
            · simp only [Function.update_of_ne hqp] at hq
              exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
          · intro q u' hq; by_cases hqp : q = p
            · subst q; simp [Function.update_self] at hq
            · simp only [Function.update_of_ne hqp] at hq
              exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))
          · intro q hq; by_cases hqp : q = p
            · subst q; simp [Function.update_self] at hq
            · simp only [Function.update_of_ne hqp] at hq
              exact False.elim (hqp (ih.oneActive q p (by simp [hq]) (by simp [hpc])))

private theorem listBefore_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α} {a b : α}, ListBefore l a b → p a = true → p b = true →
      ListBefore (l.filter p) a b
  | [], _, _, h, _, _ => False.elim h
  | x :: xs, a, b, h, ha, hb => by
    rcases h with ⟨rfl, hbMem⟩ | hrest
    · simp only [List.filter_cons, ha, ↓reduceIte]
      exact Or.inl ⟨rfl, List.mem_filter.2 ⟨hbMem, hb⟩⟩
    · simp only [List.filter_cons]
      by_cases hx : p x = true
      · simp only [hx, ↓reduceIte]
        exact Or.inr (listBefore_filter p hrest ha hb)
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        exact listBefore_filter p hrest ha hb

private theorem listBefore_map_inj_filter {α β : Type} {f : α → β}
    {p : α → Bool} {l : List α} {a b : α}
    (h : ListBefore l a b) (ha : p a = true) (hb : p b = true) :
    ListBefore ((l.filter p).map f) (f a) (f b) :=
  listBefore_map f (listBefore_filter p h ha hb)

private theorem map_fst_filter {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ l : List α, (l.filter (fun x => p (f x))).map f = (l.map f).filter p
  | [] => rfl
  | x :: xs => by by_cases hx : p (f x) <;> simp [hx, map_fst_filter f p xs]

private theorem mem_right_of_listBefore {α : Type} :
    ∀ {l : List α} {a b : α}, ListBefore l a b → b ∈ l
  | [], _, _, h => False.elim h
  | _ :: _, _, _, Or.inl ⟨_, hm⟩ => List.mem_cons_of_mem _ hm
  | _ :: _, _, _, Or.inr h => List.mem_cons_of_mem _ (mem_right_of_listBefore h)

private theorem odConfig_ext {n : ℕ} {V : Type} {C₁ C₂ : OdConfig n V}
    (h1 : C₁.regR = C₂.regR)
    (h2 : ∀ q, C₁.pc q = C₂.pc q)
    (h3 : ∀ q, C₁.called q = C₂.called q)
    (h4 : ∀ q, C₁.activeCall q = C₂.activeCall q)
    (h5 : C₁.objNextId = C₂.objNextId)
    (h6 : C₁.objHist = C₂.objHist)
    (h7 : ∀ q, C₁.taskPending q = C₂.taskPending q)
    (h8 : C₁.taskNextId = C₂.taskNextId)
    (h9 : C₁.taskHist = C₂.taskHist) : C₁ = C₂ := by
  cases C₁; cases C₂; simp only [OdConfig.mk.injEq] at *
  exact ⟨h1, funext h2, funext h3, funext h4, h5, h6, funext h7, h8, h9⟩

private def odTwoPortCfg {n : ℕ} {V : Type} (p0 p1 : Fin n)
    (regR : Option V)
    (pc0 pc1 : OdPortPC V) (cal0 cal1 : Bool) (act0 act1 : Option (ℕ × V))
    (objNextId : ℕ) (objHist : List (ObjEvent n V))
    (tp0 tp1 : Option (ℕ × V))
    (taskNextId : ℕ) (taskHist : List (ObjEvent n V)) : OdConfig n V where
  regR := regR
  pc q := if q = p0 then pc0 else if q = p1 then pc1 else .idle
  called q := if q = p0 then cal0 else if q = p1 then cal1 else false
  activeCall q := if q = p0 then act0 else if q = p1 then act1 else none
  objNextId := objNextId
  objHist := objHist
  taskPending q := if q = p0 then tp0 else if q = p1 then tp1 else none
  taskNextId := taskNextId
  taskHist := taskHist

private theorem odSequential_validSeq_const {n : ℕ} {V : Type} (p₀ : Fin n) (v₀ : V)
    (rest : SeqExec n V) (hconst : ∀ t ∈ rest, t.2.2 = v₀) :
    validSeq (odSequentialSpec n V) ((p₀, v₀, v₀) :: rest) := by
  simp only [validSeq, validSeqFrom, odSequentialSpec]
  refine ⟨trivial, ?_⟩
  induction rest with
  | nil => trivial
  | cons t tl ih =>
    rcases t with ⟨q, w, r⟩
    have hr : r = v₀ := hconst (q, w, r) List.mem_cons_self
    subst hr
    exact ⟨rfl, ih (fun x hx => hconst x (List.mem_cons_of_mem _ hx))⟩

/-- **Sequential Determinism of Figure 1 (`O_D`, Section 5):**
In every sequential execution of Figure 1 (`OdSeqReachable`) over any valid `(n, k)`-SA task `A`,
`O_D` behaves deterministically as a 1-consensus object (`odSequentialSpec`): either `objHist` is
empty, or its first operation proposes `v₀` and every response in `objHist` equals `v₀`, with
a Footnote-2 linearization witness against `odSequentialSpec n V`. -/
theorem od_sequential_deterministic {n k : ℕ} {V : Type} [DecidableEq V]
    {A : PortedSpec n V} (hA : ValidSATaskSpec n k V A)
    {C : OdConfig n V} (h : OdSeqReachable A C) :
    (C.objHist = [] ∨
      ∃ p₀ v₀ rest, C.objHist = .inv 0 p₀ v₀ :: rest ∧
        ∀ id q u, .resp id q u ∈ C.objHist → u = v₀) ∧
    Nonempty (Footnote2LinWitness (odSequentialSpec n V) [] C.objHist) := by
  have hSeq := odSeqInv_of_reachable hA h
  have hInv := odInv_of_reachable (odSeqReachable_to_reachable h)
  rcases hSeq.objState with ⟨hO0, _, _⟩ | ⟨p₀, v₀, ⟨rest, hHead⟩, hResp, _, _, _, _⟩
  · refine ⟨Or.inl hO0, ⟨?_⟩⟩
    rw [hO0]
    exact Footnote2LinWitness.empty (odSequentialSpec n V) trivial
  · refine ⟨Or.inr ⟨p₀, v₀, rest, hHead, hResp⟩, ?_⟩
    classical
    obtain ⟨oAct, hOWF, _⟩ := hInv.objWF
    have hOWFp := wellFormedEnd_props hOWF
    obtain ⟨hNoDup, hInvOfResp, hPrecResp⟩ := wellFormedEnd_respEvents_props hOWF
    let valOf : ℕ → V := fun id =>
      if hex : ∃ p v, .inv id p v ∈ C.objHist then
        Classical.choose (Classical.choose_spec hex)
      else v₀
    have hValSpec : ∀ id p v, .inv id p v ∈ C.objHist → valOf id = v := by
      intro id p v hm
      have hex : ∃ p' v', .inv id p' v' ∈ C.objHist := ⟨p, v, hm⟩
      dsimp only [valOf]
      split_ifs
      let p' := Classical.choose hex
      have hp' := Classical.choose_spec (Classical.choose_spec hex)
      exact (hOWFp.2.2.2 id p' p (Classical.choose (Classical.choose_spec hex)) v hp' hm).2
    have hHeadNotInRest : ∀ q v, .inv 0 q v ∉ rest := by
      have hGen : ∀ {H : List (ObjEvent n V)} {nid : ℕ} {act : Fin n → Option ℕ},
          WellFormedEnd H nid act → ∀ r, H = .inv 0 p₀ v₀ :: r → ∀ q v, .inv 0 q v ∉ r := by
        intro H nid act hwf
        induction hwf with
        | nil => intro r hr; cases hr
        | @inv H' nid' act' p' v' hprev' _ ih' =>
          intro r hr q v hm
          cases H' with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hr
            rw [← hr.2] at hm
            cases hm
          | cons e es =>
            simp only [List.cons_append, List.cons.injEq] at hr
            rcases hr with ⟨rfl, rfl⟩
            have h0lt : 0 < nid' := (wellFormedEnd_props hprev').1 0 p₀ v₀ List.mem_cons_self
            rcases List.mem_append.1 hm with hm | hm
            · exact ih' es rfl q v hm
            · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
              omega
        | @resp H' nid' act' id' p' u' hprev' _ ih' =>
          intro r hr q v hm
          cases H' with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hr
            cases hr.1
          | cons e es =>
            simp only [List.cons_append, List.cons.injEq] at hr
            rcases hr with ⟨rfl, rfl⟩
            rcases List.mem_append.1 hm with hm | hm
            · exact ih' es rfl q v hm
            · simp at hm
      exact hGen hOWF rest hHead
    let otherEvs : List (ℕ × Fin n × V) :=
      (respEvents C.objHist).filter (fun r => decide (r.1 ≠ 0))
    let otherSteps : List (ℕ × Fin n × V × V) :=
      otherEvs.map (fun r => (r.1, r.2.1, valOf r.1, r.2.2))
    let objLin : List (ℕ × Fin n × V × V) := (0, p₀, v₀, v₀) :: otherSteps
    have hOtherFst : otherSteps.map Prod.fst = otherEvs.map Prod.fst := by
      simp [otherSteps, List.map_map]
    have hOtherFst2 : otherEvs.map Prod.fst =
        ((respEvents C.objHist).map Prod.fst).filter (fun id => decide (id ≠ 0)) := by
      simpa only [otherEvs] using
        map_fst_filter (Prod.fst : ℕ × Fin n × V → ℕ) (fun id => decide (id ≠ 0))
          (respEvents C.objHist)
    have hNot0 : 0 ∉ otherSteps.map Prod.fst := by
      rw [hOtherFst, hOtherFst2, List.mem_filter]
      intro ⟨_, hne⟩; simp at hne
    have hNodupOther : (otherSteps.map Prod.fst).Nodup := by
      rw [hOtherFst, hOtherFst2]
      exact hNoDup.filter _
    have hInv0 : .inv 0 p₀ v₀ ∈ C.objHist := by rw [hHead]; exact List.mem_cons_self
    refine ⟨{
      linSteps := objLin
      nodup_ids := List.nodup_cons.2 ⟨hNot0, hNodupOther⟩
      inv_mem := fun e he => by
        rcases List.mem_cons.1 he with rfl | he'
        · exact hInv0
        · rcases List.mem_map.1 he' with ⟨r, hr, rfl⟩
          have hrMem : r ∈ respEvents C.objHist := (List.mem_filter.1 hr).1
          have hrObj : .resp r.1 r.2.1 r.2.2 ∈ C.objHist := mem_respEvents_iff.1 hrMem
          obtain ⟨v, hv⟩ := hInvOfResp r.1 r.2.1 r.2.2 hrObj
          rw [hValSpec r.1 r.2.1 v hv]
          exact hv
      resp_mem := fun id q u hr => by
        have hu : u = v₀ := hResp id q u hr
        subst u
        by_cases h0 : id = 0
        · subst h0
          obtain ⟨v, hv⟩ := hInvOfResp 0 q v₀ hr
          have hq : q = p₀ := (hOWFp.2.2.2 0 q p₀ v v₀ hv hInv0).1
          subst hq
          exact ⟨v₀, List.mem_cons_self⟩
        · refine ⟨valOf id, List.mem_cons_of_mem _ ?_⟩
          refine List.mem_map.2 ⟨(id, q, v₀), ?_, rfl⟩
          exact List.mem_filter.2 ⟨mem_respEvents_iff.2 hr, by simp [h0]⟩
      seq_valid := by
        simp only [List.nil_append, objLin, List.map_cons]
        refine odSequential_validSeq_const p₀ v₀ (otherSteps.map Prod.snd) (fun t ht => ?_)
        rcases List.mem_map.1 ht with ⟨e, he, rfl⟩
        rcases List.mem_map.1 he with ⟨r, hr, rfl⟩
        exact hResp r.1 r.2.1 r.2.2 (mem_respEvents_iff.1 (List.mem_filter.1 hr).1)
      real_time := fun e₁ he₁ e₂ he₂ hp => by
        simp only [objLin, List.map_cons]
        by_cases h2 : e₂.1 = 0
        · exfalso
          rw [hHead, h2] at hp
          simp only [Precedes] at hp
          obtain ⟨q, v, hq⟩ := (precedes_mem_resp_inv hp).2
          exact hHeadNotInRest q v hq
        · by_cases h1 : e₁.1 = 0
          · rw [h1]
            refine Or.inl ⟨rfl, ?_⟩
            rcases List.mem_cons.1 he₂ with rfl | he₂'
            · exact False.elim (h2 rfl)
            · exact List.mem_map.2 ⟨e₂, he₂', rfl⟩
          · refine Or.inr ?_
            rw [hOtherFst]
            obtain ⟨⟨p₁, u₁, hr₁⟩, ⟨p₂, u₂, hr₂⟩⟩ := precedes_mem_resp_inv hp
            have hR2 : e₂ ∈ otherSteps := by
              rcases List.mem_cons.1 he₂ with rfl | he₂'
              · exact False.elim (h2 rfl)
              · exact he₂'
            rcases List.mem_map.1 hR2 with ⟨r₂, hr₂Mem, he₂Eq⟩
            have hr₂Ev : (r₂.1, r₂.2.1, r₂.2.2) ∈ respEvents C.objHist :=
              (List.mem_filter.1 hr₂Mem).1
            have haMem : e₁.1 ∈ (respEvents C.objHist).map Prod.fst :=
              mem_respEvents_fst_iff.2 ⟨p₁, u₁, hr₁⟩
            have hbMem : e₂.1 ∈ (respEvents C.objHist).map Prod.fst := by
              have hEq1 : e₂.1 = r₂.1 := congrArg Prod.fst he₂Eq.symm
              rw [hEq1]
              exact mem_respEvents_fst_iff.2 ⟨r₂.2.1, r₂.2.2, mem_respEvents_iff.1 hr₂Ev⟩
            have hLB := hPrecResp e₁.1 e₂.1 hp haMem hbMem
            rw [hOtherFst2]
            exact listBefore_filter (fun id => decide (id ≠ 0)) hLB
              (by simp [h1]) (by simp [h2])
    }⟩

/-- **Non-Linearizability of `O_D` for `k ≥ 2` (OPODIS 2019, Section 5):**
When `2 ≤ n` and `a ≠ b : V`, instantiating Figure 1 with `A := aStarPortedSpec n V` (a valid
`(n, k)`-SA task for every `k ≥ 2`) produces a reachable concurrent history `C.objHist` that
is NOT Footnote-2 linearizable against `odSequentialSpec n V` (nor against any deterministic
sequential specification whose 2-step executions satisfy consensus agreement). -/
theorem od_not_linearizable_of_k_ge_2 {n k : ℕ} {V : Type} [DecidableEq V]
    (hn : 2 ≤ n) (hk : 2 ≤ k) {a b : V} (hab : a ≠ b) :
    ValidSATaskSpec n k V (aStarPortedSpec n V) ∧
    ∃ C : OdConfig n V, OdReachable (aStarPortedSpec n V) C ∧
      ¬ Nonempty (Footnote2LinWitness (odSequentialSpec n V) [] C.objHist) := by
  refine ⟨aStar_validSATaskSpec n k (by omega) hk V, ?_⟩
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  let A := aStarPortedSpec n V
  let C0 := OdConfig.init n V
  let C1 := odTwoPortCfg p0 p1 none (.readR a) .idle false false (some (0, a)) none 1
    [.inv 0 p0 a] none none 0 []
  let C2 := odTwoPortCfg p0 p1 none (.invTask a) .idle false false (some (0, a)) none 1
    [.inv 0 p0 a] none none 0 []
  let C3 := odTwoPortCfg p0 p1 none .waitTask .idle true false (some (0, a)) none 1
    [.inv 0 p0 a] (some (0, a)) none 1 [.inv 0 p0 a]
  let C4 := odTwoPortCfg p0 p1 none .waitTask (.readR b) true false (some (0, a)) (some (1, b)) 2
    [.inv 0 p0 a, .inv 1 p1 b] (some (0, a)) none 1 [.inv 0 p0 a]
  let C5 := odTwoPortCfg p0 p1 none .waitTask (.invTask b) true false (some (0, a)) (some (1, b)) 2
    [.inv 0 p0 a, .inv 1 p1 b] (some (0, a)) none 1 [.inv 0 p0 a]
  let C6 := odTwoPortCfg p0 p1 none .waitTask .waitTask true true (some (0, a)) (some (1, b)) 2
    [.inv 0 p0 a, .inv 1 p1 b] (some (0, a)) (some (1, b)) 2 [.inv 0 p0 a, .inv 1 p1 b]
  let C7 := odTwoPortCfg p0 p1 none (.writeR a) .waitTask true true (some (0, a)) (some (1, b)) 2
    [.inv 0 p0 a, .inv 1 p1 b] none (some (1, b)) 2
    [.inv 0 p0 a, .inv 1 p1 b, .resp 0 p0 a]
  let C8 := odTwoPortCfg p0 p1 none (.writeR a) (.writeR b) true true (some (0, a)) (some (1, b))
    2 [.inv 0 p0 a, .inv 1 p1 b] none none 2
    [.inv 0 p0 a, .inv 1 p1 b, .resp 0 p0 a, .resp 1 p1 b]
  let C9 := odTwoPortCfg p0 p1 (some a) (.ready a) (.writeR b) true true
    (some (0, a)) (some (1, b)) 2 [.inv 0 p0 a, .inv 1 p1 b] none none 2
    [.inv 0 p0 a, .inv 1 p1 b, .resp 0 p0 a, .resp 1 p1 b]
  let C10 := odTwoPortCfg p0 p1 (some a) .idle (.writeR b) true true none (some (1, b)) 2
    [.inv 0 p0 a, .inv 1 p1 b, .resp 0 p0 a] none none 2
    [.inv 0 p0 a, .inv 1 p1 b, .resp 0 p0 a, .resp 1 p1 b]
  let C11 := odTwoPortCfg p0 p1 (some b) .idle (.ready b) true true none (some (1, b)) 2
    [.inv 0 p0 a, .inv 1 p1 b, .resp 0 p0 a] none none 2
    [.inv 0 p0 a, .inv 1 p1 b, .resp 0 p0 a, .resp 1 p1 b]
  let C12 := odTwoPortCfg p0 p1 (some b) .idle .idle true true none none 2
    [.inv 0 p0 a, .inv 1 p1 b, .resp 0 p0 a, .resp 1 p1 b] none none 2
    [.inv 0 p0 a, .inv 1 p1 b, .resp 0 p0 a, .resp 1 p1 b]
  have hS1 : C0.apply (.invoke p0 a) = C1 := by
    refine odConfig_ext rfl ?_ ?_ ?_ rfl rfl ?_ rfl rfl <;> intro q <;>
      by_cases hq0 : q = p0 <;> by_cases hq1 : q = p1 <;>
      simp [C0, C1, OdConfig.apply, OdConfig.init, odTwoPortCfg, hq0, hq1, hp01.symm, Function.update]
  have hS2 : C1.apply (.internal p0 none) = C2 := by
    refine odConfig_ext rfl ?_ ?_ ?_ rfl rfl ?_ rfl rfl <;> intro q <;>
      by_cases hq0 : q = p0 <;> by_cases hq1 : q = p1 <;>
      simp [C1, C2, OdConfig.apply, odTwoPortCfg, hq0, hq1, hp01.symm, Function.update]
  have hS3 : C2.apply (.internal p0 none) = C3 := by
    refine odConfig_ext rfl ?_ ?_ ?_ rfl rfl ?_ rfl rfl <;> intro q <;>
      by_cases hq0 : q = p0 <;> by_cases hq1 : q = p1 <;>
      simp [C2, C3, OdConfig.apply, odTwoPortCfg, hq0, hq1, hp01.symm, Function.update]
  have hS4 : C3.apply (.invoke p1 b) = C4 := by
    refine odConfig_ext rfl ?_ ?_ ?_ rfl rfl ?_ rfl rfl <;> intro q <;>
      by_cases hq0 : q = p0 <;> by_cases hq1 : q = p1 <;>
      simp [C3, C4, OdConfig.apply, odTwoPortCfg, hq0, hq1, hp01, hp01.symm, Function.update]
  have hS5 : C4.apply (.internal p1 none) = C5 := by
    refine odConfig_ext rfl ?_ ?_ ?_ rfl rfl ?_ rfl rfl <;> intro q <;>
      by_cases hq0 : q = p0 <;> by_cases hq1 : q = p1 <;>
      simp [C4, C5, OdConfig.apply, odTwoPortCfg, hq0, hq1, hp01, hp01.symm, Function.update]
  have hS6 : C5.apply (.internal p1 none) = C6 := by
    refine odConfig_ext rfl ?_ ?_ ?_ rfl rfl ?_ rfl rfl <;> intro q <;>
      by_cases hq0 : q = p0 <;> by_cases hq1 : q = p1 <;>
      simp [C5, C6, OdConfig.apply, odTwoPortCfg, hq0, hq1, hp01, hp01.symm, Function.update]
  have hS7 : C6.apply (.internal p0 (some a)) = C7 := by
    refine odConfig_ext rfl ?_ ?_ ?_ rfl rfl ?_ rfl rfl <;> intro q <;>
      by_cases hq0 : q = p0 <;> by_cases hq1 : q = p1 <;>
      simp [C6, C7, OdConfig.apply, odTwoPortCfg, hq0, hq1, hp01, hp01.symm, Function.update]
  have hS8 : C7.apply (.internal p1 (some b)) = C8 := by
    refine odConfig_ext rfl ?_ ?_ ?_ rfl rfl ?_ rfl rfl <;> intro q <;>
      by_cases hq0 : q = p0 <;> by_cases hq1 : q = p1 <;>
      simp [C7, C8, OdConfig.apply, odTwoPortCfg, hq0, hq1, hp01, hp01.symm, Function.update]
  have hS9 : C8.apply (.internal p0 none) = C9 := by
    refine odConfig_ext rfl ?_ ?_ ?_ rfl rfl ?_ rfl rfl <;> intro q <;>
      by_cases hq0 : q = p0 <;> by_cases hq1 : q = p1 <;>
      simp [C8, C9, OdConfig.apply, odTwoPortCfg, hq0, hq1, hp01, hp01.symm, Function.update]
  have hS10 : C9.apply (.finish p0) = C10 := by
    refine odConfig_ext rfl ?_ ?_ ?_ rfl rfl ?_ rfl rfl <;> intro q <;>
      by_cases hq0 : q = p0 <;> by_cases hq1 : q = p1 <;>
      simp [C9, C10, OdConfig.apply, odTwoPortCfg, hq0, hq1, hp01, hp01.symm, Function.update]
  have hS11 : C10.apply (.internal p1 none) = C11 := by
    refine odConfig_ext rfl ?_ ?_ ?_ rfl rfl ?_ rfl rfl <;> intro q <;>
      by_cases hq0 : q = p0 <;> by_cases hq1 : q = p1 <;>
      simp [C10, C11, OdConfig.apply, odTwoPortCfg, hq0, hq1, hp01, hp01.symm, Function.update]
  have hS12 : C11.apply (.finish p1) = C12 := by
    refine odConfig_ext rfl ?_ ?_ ?_ rfl rfl ?_ rfl rfl <;> intro q <;>
      by_cases hq0 : q = p0 <;> by_cases hq1 : q = p1 <;>
      simp [C11, C12, OdConfig.apply, odTwoPortCfg, hq0, hq1, hp01, hp01.symm, Function.update]
  have h1 : OdReachable A C1 :=
    hS1 ▸ .step (.invoke p0 a) .init (by simp [OdEnabled, C0, OdConfig.init])
  have h2 : OdReachable A C2 :=
    hS2 ▸ .step (.internal p0 none) h1 (by simp [OdEnabled, C1, odTwoPortCfg])
  have h3 : OdReachable A C3 :=
    hS3 ▸ .step (.internal p0 none) h2 (by simp [OdEnabled, C2, odTwoPortCfg])
  have h4 : OdReachable A C4 :=
    hS4 ▸ .step (.invoke p1 b) h3 (by simp [OdEnabled, C3, odTwoPortCfg, hp01.symm])
  have h5 : OdReachable A C5 :=
    hS5 ▸ .step (.internal p1 none) h4 (by simp [OdEnabled, C4, odTwoPortCfg, hp01.symm])
  have h6 : OdReachable A C6 :=
    hS6 ▸ .step (.internal p1 none) h5 (by simp [OdEnabled, C5, odTwoPortCfg, hp01.symm])
  have hW7 : Nonempty (Footnote2LinWitness A [] (C6.taskHist ++ [.resp 0 p0 a])) := by
    refine ⟨{
      linSteps := [(0, p0, a, a)]
      nodup_ids := List.nodup_singleton 0
      inv_mem := fun e he => by
        rw [List.mem_singleton] at he; subst he
        simp [C6, odTwoPortCfg]
      resp_mem := fun id q u hr => by
        have hEq : C6.taskHist ++ [.resp 0 p0 a] = [.inv 0 p0 a, .inv 1 p1 b, .resp 0 p0 a] := rfl
        rw [hEq] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h
        · cases h
        · cases h
        · injection h with hid hq hu; subst id; subst q; subst u
          exact ⟨a, List.mem_singleton_self _⟩
      seq_valid := by simp [A, validSeq, validSeqFrom, aStarPortedSpec]
      real_time := fun e₁ he₁ e₂ he₂ hp => by
        rw [List.mem_singleton] at he₁ he₂; subst he₁; subst he₂
        exfalso
        have hEq : C6.taskHist = [.inv 0 p0 a, .inv 1 p1 b] := rfl
        rw [hEq] at hp
        simp [Precedes] at hp
    }⟩
  have h7 : OdReachable A C7 := hS7 ▸ .step (.internal p0 (some a)) h6 (by
    have hPc : C6.pc p0 = .waitTask := by simp [C6, odTwoPortCfg]
    have hPend : C6.taskPending p0 = some (0, a) := by simp [C6, odTwoPortCfg]
    simp only [OdEnabled, hPc]
    exact ⟨0, a, a, hPend, rfl, hW7⟩)
  have hW8 : Nonempty (Footnote2LinWitness A [] (C7.taskHist ++ [.resp 1 p1 b])) := by
    have hEq7 : C7.taskHist = [.inv 0 p0 a, .inv 1 p1 b, .resp 0 p0 a] := rfl
    have hEq7' : C7.taskHist ++ [.resp 1 p1 b] =
        [.inv 0 p0 a, .inv 1 p1 b, .resp 0 p0 a, .resp 1 p1 b] := rfl
    refine ⟨{
      linSteps := [(0, p0, a, a), (1, p1, b, b)]
      nodup_ids := by simp [List.nodup_cons]
      inv_mem := fun e he => by
        rw [hEq7]
        rcases List.mem_cons.1 he with rfl | he'
        · simp
        · rw [List.mem_singleton] at he'; subst he'; simp
      resp_mem := fun id q u hr => by
        rw [hEq7'] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h
        · cases h
        · cases h
        · injection h with hid hq hu; subst id; subst q; subst u
          exact ⟨a, List.mem_cons_self⟩
        · injection h with hid hq hu; subst id; subst q; subst u
          exact ⟨b, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
      seq_valid := by simp [A, validSeq, validSeqFrom, aStarPortedSpec]
      real_time := fun e₁ he₁ e₂ he₂ hp => by
        rw [hEq7] at hp
        rcases List.mem_cons.1 he₁ with rfl | he₁' <;>
          rcases List.mem_cons.1 he₂ with rfl | he₂'
        · simp [Precedes] at hp
        · rw [List.mem_singleton] at he₂'; subst he₂'
          exact Or.inl ⟨rfl, List.mem_singleton_self _⟩
        · rw [List.mem_singleton] at he₁'; subst he₁'
          simp [Precedes] at hp
        · rw [List.mem_singleton] at he₁' he₂'; subst he₁'; subst he₂'
          simp [Precedes] at hp
    }⟩
  have h8 : OdReachable A C8 := hS8 ▸ .step (.internal p1 (some b)) h7 (by
    have hPc : C7.pc p1 = .waitTask := by simp [C7, odTwoPortCfg, hp01.symm]
    have hPend : C7.taskPending p1 = some (1, b) := by simp [C7, odTwoPortCfg, hp01.symm]
    simp only [OdEnabled, hPc]
    exact ⟨1, b, b, hPend, rfl, hW8⟩)
  have h9 : OdReachable A C9 :=
    hS9 ▸ .step (.internal p0 none) h8 (by simp [OdEnabled, C8, odTwoPortCfg])
  have h10 : OdReachable A C10 := hS10 ▸ .step (.finish p0) h9 (by
    have hAct : C9.activeCall p0 = some (0, a) := by simp [C9, odTwoPortCfg]
    have hPc : C9.pc p0 = .ready a := by simp [C9, odTwoPortCfg]
    exact ⟨0, a, a, hAct, hPc⟩)
  have h11 : OdReachable A C11 :=
    hS11 ▸ .step (.internal p1 none) h10 (by simp [OdEnabled, C10, odTwoPortCfg, hp01.symm])
  have h12 : OdReachable A C12 := hS12 ▸ .step (.finish p1) h11 (by
    have hAct : C11.activeCall p1 = some (1, b) := by simp [C11, odTwoPortCfg, hp01.symm]
    have hPc : C11.pc p1 = .ready b := by simp [C11, odTwoPortCfg, hp01.symm]
    exact ⟨1, b, b, hAct, hPc⟩)
  refine ⟨C12, h12, ?_⟩
  rintro ⟨W⟩
  have hObj12 : C12.objHist = [.inv 0 p0 a, .inv 1 p1 b, .resp 0 p0 a, .resp 1 p1 b] := rfl
  obtain ⟨va, hva⟩ := W.resp_mem 0 p0 a (by rw [hObj12]; simp)
  obtain ⟨vb, hvb⟩ := W.resp_mem 1 p1 b (by rw [hObj12]; simp)
  have hSeqV := W.seq_valid
  simp only [List.nil_append] at hSeqV
  have hProps := (odSequential_validSeqFrom_props none (W.linSteps.map Prod.snd) []
    (fun _ h => by cases h) hSeqV).2
  cases hls : W.linSteps with
  | nil => rw [hls] at hva; cases hva
  | cons e₀ restL =>
    rw [hls, List.map_cons] at hProps
    have haMem : (p0, va, a) ∈ (e₀ :: restL).map Prod.snd :=
      List.mem_map.2 ⟨(0, p0, va, a), hls ▸ hva, rfl⟩
    have hbMem : (p1, vb, b) ∈ (e₀ :: restL).map Prod.snd :=
      List.mem_map.2 ⟨(1, p1, vb, b), hls ▸ hvb, rfl⟩
    have haEq : a = e₀.2.2.1 := by
      rcases List.mem_cons.1 haMem with h0 | hR
      · exact (congrArg (fun x => x.2.2) h0).trans hProps.1
      · exact hProps.2 (p0, va, a) hR
    have hbEq : b = e₀.2.2.1 := by
      rcases List.mem_cons.1 hbMem with h0 | hR
      · exact (congrArg (fun x => x.2.2) h0).trans hProps.1
      · exact hProps.2 (p1, vb, b) hR
    exact hab (haEq.trans hbEq.symm)

/-- **`Theorem 32` (OPODIS 2019, Section 5):**
For all `n ≥ k ≥ 1`:
1. Given any valid one-shot `(n, k)`-SA task `A`, the Figure 1 implementation `O_D` uses `A`
   at most once per port (`OneShotSeq`), behaves deterministically as `odSequentialSpec` when
   accessed sequentially, satisfies concurrent validity and `k`-agreement in all executions, and
   is wait-free (each call terminates in `≤ 5` steps of its port); in particular, one-shot use of
   `O_D` solves the `(n, k)`-SA task.
2. Conversely, when `k ≥ 2`, `n ≥ 2`, and `a ≠ b : V`, `O_D` instantiated with `aStarPortedSpec`
   is NOT Footnote-2 linearizable against `odSequentialSpec n V`. -/
theorem theorem32_od_equiv_nk_task_and_non_linearizable (n k : ℕ) (_hn : 1 ≤ n) (_hk : 1 ≤ k)
    {V : Type} [DecidableEq V] :
    (∀ (A : PortedSpec n V), ValidSATaskSpec n k V A →
      (∀ C, OdReachable A C →
        (Nonempty (Footnote2LinWitness A [] C.taskHist) ∧
          ∀ W : Footnote2LinWitness A [] C.taskHist, OneShotSeq (W.linSteps.map Prod.snd)) ∧
        ((∀ u ∈ histResps C.objHist, u ∈ histProps C.objHist) ∧
          (∀ r, C.regR = some r → r ∈ histProps C.objHist) ∧
          (histResps C.objHist).toFinset.card ≤ k)) ∧
      (∀ C, OdSeqReachable A C →
        Nonempty (Footnote2LinWitness (odSequentialSpec n V) [] C.objHist)) ∧
      (∀ C, OdReachable A C → ∀ p : Fin n, C.pc p ≠ .idle →
        ∃ C', OdReachable A C' ∧ C'.pc p = .idle)) ∧
    (2 ≤ n → 2 ≤ k → ∀ {a b : V}, a ≠ b →
      ValidSATaskSpec n k V (aStarPortedSpec n V) ∧
      ∃ C : OdConfig n V, OdReachable (aStarPortedSpec n V) C ∧
        ¬ Nonempty (Footnote2LinWitness (odSequentialSpec n V) [] C.objHist)) := by
  refine ⟨fun A hA => ⟨fun C hC =>
    ⟨od_one_shot_task_discipline hC, od_concurrent_validity_and_k_agreement hA hC⟩,
    fun C hC => (od_sequential_deterministic hA hC).2,
    fun C hC p hne => (od_waitFree A).1 C hC p hne⟩,
    fun hn2 hk2 _ _ hab => od_not_linearizable_of_k_ge_2 hn2 hk2 hab⟩

/-- **1-Consensus Positive Control:**
If the underlying task in Figure 1 is instantiated with a deterministic 1-consensus object
(`odSequentialSpec n V`), then every reachable concurrent history `C.objHist` of Figure 1 IS
Footnote-2 linearizable against `odSequentialSpec n V`. -/
theorem odImpl_consensus_linearizable {n : ℕ} {V : Type} {C : OdConfig n V}
    (h : OdReachable (odSequentialSpec n V) C) :
    Nonempty (Footnote2LinWitness (odSequentialSpec n V) [] C.objHist) := by
  have hInv := odInv_of_reachable h
  obtain ⟨W⟩ := hInv.taskLin
  cases hW : W.linSteps with
  | nil =>
    refine ⟨{
      linSteps := []
      nodup_ids := List.nodup_nil
      inv_mem := fun _ hm => by cases hm
      resp_mem := fun id p u hr => by
        obtain ⟨tid, q, htr⟩ := hInv.objRespToTask id p u hr
        obtain ⟨v, hv⟩ := W.resp_mem tid q u htr
        rw [hW] at hv; cases hv
      seq_valid := by simp [validSeq, validSeqFrom]
      real_time := fun _ hm => by cases hm
    }⟩
  | cons t₀ restT =>
    rcases t₀ with ⟨tid0, pt0, v0, u0⟩
    have hSeqV := W.seq_valid
    rw [hW] at hSeqV
    simp only [List.nil_append, List.map_cons] at hSeqV
    have hProps := (odSequential_validSeqFrom_props none
      ((pt0, v0, u0) :: restT.map Prod.snd) [] (fun _ hm => by cases hm) hSeqV).2
    have hu0 : u0 = v0 := hProps.1
    subst u0
    have hAllTaskResp : ∀ tid q u, .resp tid q u ∈ C.taskHist → u = v0 := by
      intro tid q u hr
      obtain ⟨v, hv⟩ := W.resp_mem tid q u hr
      rw [hW] at hv
      rcases List.mem_cons.1 hv with hEq | hRest
      · exact (congrArg (fun x => x.2.2.2) hEq)
      · exact hProps.2 (q, v, u) (List.mem_map.2 ⟨(tid, q, v, u), hRest, rfl⟩)
    have hAllObjResp : ∀ opId q u, .resp opId q u ∈ C.objHist → u = v0 := by
      intro opId q u hr
      obtain ⟨tid, qt, htr⟩ := hInv.objRespToTask opId q u hr
      exact hAllTaskResp tid qt u htr
    obtain ⟨t2o, _, hMapInv, hMapPrec⟩ := hInv.taskMap
    let op0 := t2o tid0
    have hInvTask0 : .inv tid0 pt0 v0 ∈ C.taskHist :=
      W.inv_mem (tid0, pt0, v0, v0) (by rw [hW]; exact List.mem_cons_self)
    have hInvObj0 : .inv op0 pt0 v0 ∈ C.objHist := hMapInv tid0 pt0 v0 hInvTask0
    obtain ⟨oAct, hOWF, _⟩ := hInv.objWF
    have hOWFp := wellFormedEnd_props hOWF
    obtain ⟨hNoDup, hInvOfResp, hPrecResp⟩ := wellFormedEnd_respEvents_props hOWF
    classical
    let valOf : ℕ → V := fun id =>
      if hex : ∃ p v, .inv id p v ∈ C.objHist then
        Classical.choose (Classical.choose_spec hex)
      else v0
    have hValSpec : ∀ id p v, .inv id p v ∈ C.objHist → valOf id = v := by
      intro id p v hm
      have hex : ∃ p' v', .inv id p' v' ∈ C.objHist := ⟨p, v, hm⟩
      dsimp only [valOf]
      split_ifs
      let p' := Classical.choose hex
      have hp' := Classical.choose_spec (Classical.choose_spec hex)
      exact (hOWFp.2.2.2 id p' p (Classical.choose (Classical.choose_spec hex)) v hp' hm).2
    let otherEvs : List (ℕ × Fin n × V) :=
      (respEvents C.objHist).filter (fun r => decide (r.1 ≠ op0))
    let otherSteps : List (ℕ × Fin n × V × V) :=
      otherEvs.map (fun r => (r.1, r.2.1, valOf r.1, r.2.2))
    let objLin : List (ℕ × Fin n × V × V) := (op0, pt0, v0, v0) :: otherSteps
    have hOtherFst : otherSteps.map Prod.fst = otherEvs.map Prod.fst := by
      simp [otherSteps, List.map_map]
    have hOtherFst2 : otherEvs.map Prod.fst =
        ((respEvents C.objHist).map Prod.fst).filter (fun id => decide (id ≠ op0)) := by
      simpa only [otherEvs] using
        map_fst_filter (Prod.fst : ℕ × Fin n × V → ℕ) (fun id => decide (id ≠ op0))
          (respEvents C.objHist)
    have hNotOp0 : op0 ∉ otherSteps.map Prod.fst := by
      rw [hOtherFst, hOtherFst2, List.mem_filter]
      intro ⟨_, hne⟩; simp at hne
    have hNodupOther : (otherSteps.map Prod.fst).Nodup := by
      rw [hOtherFst, hOtherFst2]
      exact hNoDup.filter _
    refine ⟨{
      linSteps := objLin
      nodup_ids := List.nodup_cons.2 ⟨hNotOp0, hNodupOther⟩
      inv_mem := fun e he => by
        rcases List.mem_cons.1 he with rfl | he'
        · exact hInvObj0
        · rcases List.mem_map.1 he' with ⟨r, hr, rfl⟩
          have hrObj : .resp r.1 r.2.1 r.2.2 ∈ C.objHist :=
            mem_respEvents_iff.1 (List.mem_filter.1 hr).1
          obtain ⟨v, hv⟩ := hInvOfResp r.1 r.2.1 r.2.2 hrObj
          rw [hValSpec r.1 r.2.1 v hv]
          exact hv
      resp_mem := fun id q u hr => by
        have hu : u = v0 := hAllObjResp id q u hr
        subst u
        by_cases h0 : id = op0
        · subst h0
          obtain ⟨v, hv⟩ := hInvOfResp op0 q v0 hr
          have hq : q = pt0 := (hOWFp.2.2.2 op0 q pt0 v v0 hv hInvObj0).1
          subst hq
          exact ⟨v0, List.mem_cons_self⟩
        · refine ⟨valOf id, List.mem_cons_of_mem _ ?_⟩
          refine List.mem_map.2 ⟨(id, q, v0), ?_, rfl⟩
          exact List.mem_filter.2 ⟨mem_respEvents_iff.2 hr, by simp [h0]⟩
      seq_valid := by
        simp only [List.nil_append, objLin, List.map_cons]
        refine odSequential_validSeq_const pt0 v0 (otherSteps.map Prod.snd) (fun t ht => ?_)
        rcases List.mem_map.1 ht with ⟨e, he, rfl⟩
        rcases List.mem_map.1 he with ⟨r, hr, rfl⟩
        exact hAllObjResp r.1 r.2.1 r.2.2 (mem_respEvents_iff.1 (List.mem_filter.1 hr).1)
      real_time := fun e₁ he₁ e₂ he₂ hp => by
        simp only [objLin, List.map_cons]
        by_cases h2 : e₂.1 = op0
        · exfalso
          have hPrec0 : Precedes C.objHist e₁.1 op0 := h2 ▸ hp
          obtain ⟨tid₁, hPrecT⟩ := hMapPrec e₁.1 tid0 pt0 v0 hInvTask0 hPrec0
          obtain ⟨⟨qt, ut, hrT⟩, _⟩ := precedes_mem_resp_inv hPrecT
          obtain ⟨vt, hvt⟩ := W.resp_mem tid₁ qt ut hrT
          have hHeadT : (tid0, pt0, v0, v0) ∈ W.linSteps := by
            rw [hW]; exact List.mem_cons_self
          have hLB := W.real_time (tid₁, qt, vt, ut) hvt (tid0, pt0, v0, v0) hHeadT hPrecT
          have hndT := W.nodup_ids
          rw [hW] at hndT
          rw [hW, List.map_cons, ListBefore] at hLB
          rcases hLB with ⟨htidEq, hMem0⟩ | hRest
          · simp only [List.map_cons, List.nodup_cons] at hndT
            have hInRest : tid0 ∈ (restT.map Prod.fst) := hMem0
            exact hndT.1 hInRest
          · simp only [List.map_cons, List.nodup_cons] at hndT
            exact hndT.1 (mem_right_of_listBefore hRest)
        · by_cases h1 : e₁.1 = op0
          · rw [h1]
            refine Or.inl ⟨rfl, ?_⟩
            rcases List.mem_cons.1 he₂ with rfl | he₂'
            · exact False.elim (h2 rfl)
            · exact List.mem_map.2 ⟨e₂, he₂', rfl⟩
          · refine Or.inr ?_
            rw [hOtherFst]
            obtain ⟨⟨p₁, u₁, hr₁⟩, ⟨p₂, u₂, hr₂⟩⟩ := precedes_mem_resp_inv hp
            have hR2 : e₂ ∈ otherSteps := by
              rcases List.mem_cons.1 he₂ with rfl | he₂'
              · exact False.elim (h2 rfl)
              · exact he₂'
            rcases List.mem_map.1 hR2 with ⟨r₂, hr₂Mem, he₂Eq⟩
            have hr₂Ev : (r₂.1, r₂.2.1, r₂.2.2) ∈ respEvents C.objHist :=
              (List.mem_filter.1 hr₂Mem).1
            have haMem : e₁.1 ∈ (respEvents C.objHist).map Prod.fst :=
              mem_respEvents_fst_iff.2 ⟨p₁, u₁, hr₁⟩
            have hbMem : e₂.1 ∈ (respEvents C.objHist).map Prod.fst := by
              have hEq1 : e₂.1 = r₂.1 := congrArg Prod.fst he₂Eq.symm
              rw [hEq1]
              exact mem_respEvents_fst_iff.2 ⟨r₂.2.1, r₂.2.2, mem_respEvents_iff.1 hr₂Ev⟩
            have hLB := hPrecResp e₁.1 e₂.1 hp haMem hbMem
            rw [hOtherFst2]
            exact listBefore_filter (fun id => decide (id ≠ op0)) hLB
              (by simp [h1]) (by simp [h2])
    }⟩

/-- Configuration for the raw-sentinel negative control (`⊥ = 0 : Fin 2` instead of `Option V`).
When `regR : Fin 2` is initialized to `0`, a first `ProposeSA(0)` call leaves `regR = 0`, causing
a second sequential `ProposeSA(1)` call on port `0` to re-invoke the underlying task `A`. -/
structure OdRawSentinelConfig (n : ℕ) where
  -- Raw `Fin 2` register using `0` as the empty sentinel `⊥`.
  regR : Fin 2
  -- Per-port local program counter over `Fin 2`.
  pc : Fin n → OdPortPC (Fin 2)
  -- Active `O_D` call `(opId, prop)` per port.
  activeCall : Fin n → Option (ℕ × Fin 2)
  -- Fresh `O_D` invocation ID counter.
  objNextId : ℕ
  -- Chronological `O_D` history.
  objHist : List (ObjEvent n (Fin 2))
  -- Pending task call `(taskId, prop)` per port.
  taskPending : Fin n → Option (ℕ × Fin 2)
  -- Fresh task invocation ID counter.
  taskNextId : ℕ
  -- Chronological task history.
  taskHist : List (ObjEvent n (Fin 2))

/-- Initial configuration of `OdRawSentinelConfig` with `regR := 0` (`⊥ = 0`). -/
def OdRawSentinelConfig.init (n : ℕ) : OdRawSentinelConfig n where
  regR := 0
  pc _ := .idle
  activeCall _ := none
  objNextId := 0
  objHist := []
  taskPending _ := none
  taskNextId := 0
  taskHist := []

/-- Transition step for the raw-sentinel variant (`if temp = 0` instead of `if temp = none`). -/
def OdRawSentinelConfig.apply {n : ℕ} (C : OdRawSentinelConfig n)
    (m : OdMove n (Fin 2)) : OdRawSentinelConfig n :=
  match m with
  | .invoke p v =>
    { C with
      pc := Function.update C.pc p (.readR v)
      activeCall := Function.update C.activeCall p (some (C.objNextId, v))
      objNextId := C.objNextId + 1
      objHist := C.objHist ++ [.inv C.objNextId p v] }
  | .internal p taskResp =>
    match C.pc p with
    | .readR v =>
      if C.regR = 0 then { C with pc := Function.update C.pc p (.invTask v) }
      else { C with pc := Function.update C.pc p (.ready C.regR) }
    | .invTask v =>
      { C with
        pc := Function.update C.pc p .waitTask
        taskPending := Function.update C.taskPending p (some (C.taskNextId, v))
        taskNextId := C.taskNextId + 1
        taskHist := C.taskHist ++ [.inv C.taskNextId p v] }
    | .waitTask =>
      match C.taskPending p, taskResp with
      | some (id, _), some u =>
        { C with
          pc := Function.update C.pc p (.writeR u)
          taskPending := Function.update C.taskPending p none
          taskHist := C.taskHist ++ [.resp id p u] }
      | _, _ => C
    | .writeR u =>
      { C with
        regR := u
        pc := Function.update C.pc p (.ready u) }
    | .idle | .ready _ => C
  | .finish p =>
    match C.activeCall p, C.pc p with
    | some (id, _), .ready u =>
      { C with
        pc := Function.update C.pc p .idle
        activeCall := Function.update C.activeCall p none
        objHist := C.objHist ++ [.resp id p u] }
    | _, _ => C

/-- **Raw Sentinel `⊥ = 0` Negative Control (`Option V` necessity):**
Replacing `Option V` (`none`) in Figure 1 with a raw sentinel `⊥ = 0 : Fin 2` allows port `0`
to invoke the underlying one-shot task twice (`taskHist = [.inv 0 0 0, .resp 0 0 0, .inv 1 0 1]`,
violating `OneShotSeq` on port `0`) across two sequential `ProposeSA` calls. -/
theorem odRawSentinel_broken_negative_control :
    let S0 := OdRawSentinelConfig.init 2
    let S1 := S0.apply (.invoke 0 0)
    let S2 := S1.apply (.internal 0 none)
    let S3 := S2.apply (.internal 0 none)
    let S4 := S3.apply (.internal 0 (some 0))
    let S5 := S4.apply (.internal 0 none)
    let S6 := S5.apply (.finish 0)
    let S7 := S6.apply (.invoke 0 1)
    let S8 := S7.apply (.internal 0 none)
    let S9 := S8.apply (.internal 0 none)
    S9.taskHist = [.inv 0 0 0, .resp 0 0 0, .inv 1 0 1] ∧
    ¬ OneShotSeq ((histInvs S9.taskHist).map (fun x => (x.2.1, x.2.2, x.2.2))) := by
  dsimp only [OneShotSeq]
  refine ⟨?_, ?_⟩
  · simp [OdRawSentinelConfig.apply, OdRawSentinelConfig.init, Function.update_self]
  · simp [OdRawSentinelConfig.apply, OdRawSentinelConfig.init, histInvs, Function.update_self]

end DeterministicSetAgreementObj

end PNP.PiovezanHT19DetObjTheorem
