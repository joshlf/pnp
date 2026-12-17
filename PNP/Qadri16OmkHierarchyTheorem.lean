/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import PNP.Qadri16QrImplementationTheorem
import PNP.Qadri16OmkLinearization

/-!
# Theorem 20: `O_{m,k}` from `(m + 1)`-Consensus Objects and Registers (Qadri 2016)

Composes Algorithm 3 with the wait-free `Q_1` and capped-counter implementations of Section 3 to
obtain a bounded wait-free linearizable implementation of the Afek–Ellen–Gafni object `O_{m,k}`
from `(m + 1)`-consensus objects and registers only:
- Ammar Qadri, *"m-Consensus Objects Are Pretty Powerful"*, OPODIS 2016, LIPIcs Vol. 70,
  Art. 27, Theorem 20 (`https://doi.org/10.4230/LIPIcs.OPODIS.2016.27`);
- Journal version in *Theoretical Computer Science* 826–827 (2020), pp. 2–11
  (`https://doi.org/10.1016/j.tcs.2018.02.004`).

## Contents

1. **Composition (`Section 1`):** `omkSubNum`, `omkSubBase`, `omkSub` replace each `position[j]` by
   `qrImpl 1 (m + 1) n`, the counter by `cappedFAIImplFull (k - 1) (m + 1) n`, and keep the
   consensus objects and registers; `omkImpl` is the composed implementation.
2. **Theorem 20 (`Section 2`):** `omk_waitfree_impl_from_m_succ_consensus`.
3. **Consensus power (`Section 3`):** `O_{m,k}` solves bounded wait-free consensus for `m`
   processes (`omkConsensusAlgo_solves`), and `O_{m,k}` objects with registers cannot solve
   wait-free consensus for `m + 2` or more processes (`not_waitFreeConsensus_omk`).

The lower bound of Afek, Ellen, and Gafni (that `O_{m,k}` has no wait-free implementation from
`m`-consensus objects and registers for some number of processes) is a separate result and is not
formalized here.
-/

set_option autoImplicit false

namespace PNP.Qadri16OmkHierarchyTheorem

open PNP.Ovens23SwapModelCore
open PNP.Qadri16AsyncObjectModelCore
open PNP.Qadri16TraceExtractionCore
open PNP.Qadri16ConsensusReductionCore
open PNP.Qadri16QrTournamentTheorem
open PNP.Qadri16QrImplementationTheorem
open PNP.Qadri16OmkImplCore
open PNP.Qadri16OmkLinearization

/-! ## Section 1: Composition -/

section Composition

/-- Re-indexes an implementation along equalities of base-object counts, base objects, and target
specification. -/
def omkTransportImpl {n num₁ num₂ : ℕ}
    {b₁ : Fin num₁ → ObjSpec} {b₂ : Fin num₂ → ObjSpec} {T₁ T₂ : ObjSpec}
    (I : ObjImpl n num₁ b₁ T₁)
    (hn : num₁ = num₂) (hb : ∀ j : Fin num₂, b₂ j = b₁ ⟨j.val, hn ▸ j.isLt⟩) (ht : T₁ = T₂) :
    ObjImpl n num₂ b₂ T₂ := by
  subst hn; subst ht
  have hbeq : b₁ = b₂ := funext fun j => (hb j).symm
  subst hbeq; exact I

/-- Re-indexing preserves bounded wait-free linearizability (with the caller precondition carried
along the target equality). -/
theorem omkTransportImpl_boundedWaitFreeLinImpl {n num₁ num₂ : ℕ}
    {b₁ : Fin num₁ → ObjSpec} {b₂ : Fin num₂ → ObjSpec} {T₁ T₂ : ObjSpec}
    (I : ObjImpl n num₁ b₁ T₁) (validOp : Fin n → T₁.Op → Prop)
    (hn : num₁ = num₂) (hb : ∀ j : Fin num₂, b₂ j = b₁ ⟨j.val, hn ▸ j.isLt⟩) (ht : T₁ = T₂)
    (hbwf : BoundedWaitFreeLinImpl I validOp) :
    BoundedWaitFreeLinImpl (omkTransportImpl I hn hb ht)
      (fun p op => validOp p (cast (congrArg ObjSpec.Op ht.symm) op)) := by
  subst hn; subst ht
  have hbeq : b₁ = b₂ := funext fun j => (hb j).symm
  subst hbeq
  simpa [omkTransportImpl] using hbwf

/-- Strengthening the caller precondition preserves bounded wait-free linearizability. -/
theorem boundedWaitFreeLinImpl_mono {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} {I : ObjImpl n numBase baseObj Target} {v₁ v₂ : Fin n → Target.Op → Prop}
    (h : ∀ p op, v₁ p op → v₂ p op) (hb : BoundedWaitFreeLinImpl I v₂) :
    BoundedWaitFreeLinImpl I v₁ := by
  obtain ⟨hlin, B, hB⟩ := hb
  exact ⟨fun sched hs => hlin sched (validScheduleFrom_mono I h hs),
    B, fun sched hs p hp => hB sched (validScheduleFrom_mono I h hs) p hp⟩

/-- Number of base objects replacing base object `b` of Algorithm 3: one for a consensus object
or register, `qrImpl 1 (m + 1) n`'s count for `position[j]`, and
`cappedFAIImplFull (k - 1) (m + 1) n`'s count for `count`. -/
def omkSubNum (m k n : ℕ) (b : Fin (omkNumBase m k n)) : ℕ :=
  if b.val < k + k * m * n then 1
  else if b.val < k + k * m * n + k * m then flatSum (qrFullSubNum 1 n)
  else flatSum (fun _ : Fin (k - 1) => flatSum (qrZeroSubNum n))

/-- Base objects replacing base object `b` of Algorithm 3. -/
def omkSubBase (m k n : ℕ) (V : Type) (b : Fin (omkNumBase m k n)) :
    Fin (omkSubNum m k n b) → ObjSpec :=
  if h1 : b.val < k + k * m * n then fun _ => omkBaseObj m k n V b
  else if h2 : b.val < k + k * m * n + k * m then
    fun j => flatBaseObj (qrFullSubNum 1 n) (qrFullSubBase 1 (m + 1) n)
      ⟨j.val, by have := j.isLt; simp only [omkSubNum, h1, h2, ↓reduceIte] at this; exact this⟩
  else
    fun j => flatBaseObj (fun _ : Fin (k - 1) => flatSum (qrZeroSubNum n))
      (fun _ => flatBaseObj (qrZeroSubNum n) (qrZeroSubBase (m + 1) n))
      ⟨j.val, by have := j.isLt; simp only [omkSubNum, h1, h2, ↓reduceIte] at this; exact this⟩

/-- Sub-implementation of base object `b` of Algorithm 3: the identity for consensus objects and
registers, `qrImpl 1 (m + 1) n` for `position[j]`, and `cappedFAIImplFull (k - 1) (m + 1) n` for
`count`. -/
def omkSub (m k n : ℕ) (V : Type) (b : Fin (omkNumBase m k n)) :
    ObjImpl n (omkSubNum m k n b) (omkSubBase m k n V b) (omkBaseObj m k n V b) :=
  if h1 : b.val < k + k * m * n then
    omkTransportImpl (idObjImpl n (omkBaseObj m k n V b)) (by simp [omkSubNum, h1])
      (fun j => by simp [omkSubBase, h1]) rfl
  else if h2 : b.val < k + k * m * n + k * m then
    omkTransportImpl (qrImpl 1 (m + 1) n) (by simp [omkSubNum, h1, h2])
      (fun j => by simp [omkSubBase, h1, h2]) (omkBase_eq_pos_of b ⟨by omega, h2⟩).symm
  else
    omkTransportImpl (cappedFAIImplFull (k - 1) (m + 1) n) (by simp [omkSubNum, h1, h2])
      (fun j => by simp [omkSubBase, h1, h2]) (omkBase_eq_cnt_of b (by omega)).symm

/-- **Full implementation of `O_{m,k}`** from `(m + 1)`-consensus objects and registers:
Algorithm 3 composed with `omkSub`. -/
def omkImpl (m k n : ℕ) (V : Type) :
    ObjImpl n (flatSum (omkSubNum m k n)) (flatBaseObj (omkSubNum m k n) (omkSubBase m k n V))
      (omkObjSpec m k V) :=
  composeImpl (omkImplCore m k n V) (omkSubNum m k n) (omkSubBase m k n V) (omkSub m k n V)

/-- Caller precondition on base object `b`: `compete` calls on `position[j]` carry the caller's
own identifier. -/
def omkValidSubOp (m k n : ℕ) (V : Type) (b : Fin (omkNumBase m k n)) (p : Fin n)
    (mop : (omkBaseObj m k n V b).Op) : Prop :=
  if h : k + k * m * n ≤ b.val ∧ b.val < k + k * m * n + k * m then
    validQrOp p (cast (congrArg ObjSpec.Op (omkBase_eq_pos_of b h)) mop)
  else True

variable {m k n : ℕ} {V : Type}

/-- Casting a `Q_1` operation along an equality and back preserves `validQrOp`. -/
theorem omk_validQrOp_cast {β : Type} {p : Fin n} (h₁ : QrOp n = β) (h₂ : β = QrOp n) (x : QrOp n)
    (hx : validQrOp p x) : validQrOp p (cast h₂ (cast h₁ x)) := by
  subst h₁; exact hx

/-- Algorithm 3 respects `omkValidSubOp`: its only `position` operations are `compete` with the
caller's identifier and `query`. -/
theorem omk_nextAct_validSubOp (p : Fin n) (s : OmkCoreState n V) (b : Fin (omkNumBase m k n))
    (mop : (omkBaseObj m k n V b).Op)
    (hna : (omkImplCore m k n V).nextAct p s = some ⟨b, mop⟩) : omkValidSubOp m k n V b p mop := by
  unfold omkValidSubOp
  split
  · rename_i hb
    cases s with
    | scan j v =>
      simp only [omkImplCore] at hna
      split at hna
      · rename_i hj
        cases hna
        have := omk_reg_bound hj p.isLt
        simp only [omkRegIdx] at hb; omega
      · cases hna
    | write j v =>
      simp only [omkImplCore] at hna
      split at hna
      · rename_i hj
        cases hna
        have := omk_reg_bound hj p.isLt
        simp only [omkRegIdx] at hb; omega
      · cases hna
    | comp j v =>
      simp only [omkImplCore] at hna
      split at hna
      · cases hna
        exact omk_validQrOp_cast _ _ _ rfl
      · cases hna
    | prop j v =>
      simp only [omkImplCore] at hna
      split at hna
      · rename_i hg
        cases hna
        simp only [omkConsIdx] at hb; omega
      · cases hna
    | fai v =>
      simp only [omkImplCore, Option.some.injEq] at hna
      cases hna
      simp only [omkCntIdx] at hb; omega
    | qry g =>
      simp only [omkImplCore] at hna
      split at hna
      · cases hna
        exact omk_validQrOp_cast _ _ _ trivial
      · cases hna
    | rd g i =>
      simp only [omkImplCore] at hna
      split at hna
      · rename_i hj
        cases hna
        have := omk_reg_bound hj i.isLt
        simp only [omkRegIdx] at hb; omega
      · cases hna
    | sprop g w =>
      simp only [omkImplCore] at hna
      split at hna
      · rename_i hg
        cases hna
        simp only [omkConsIdx] at hb; omega
      · cases hna
    | done r => simp [omkImplCore] at hna
  · trivial

/-- Every sub-implementation of `omkImpl` is bounded wait-free linearizable (for `m ≥ 2`). -/
theorem omkSub_boundedWaitFreeLinImpl (hm : 2 ≤ m) (b : Fin (omkNumBase m k n)) :
    BoundedWaitFreeLinImpl (omkSub m k n V b) (omkValidSubOp m k n V b) := by
  unfold omkSub
  by_cases h1 : b.val < k + k * m * n
  · simp only [h1, ↓reduceDIte]
    exact boundedWaitFreeLinImpl_mono (fun _ _ _ => trivial)
      (omkTransportImpl_boundedWaitFreeLinImpl _ (fun _ _ => True) _ _ _
        (idObjImpl_boundedWaitFreeLinImpl n _ _))
  · by_cases h2 : b.val < k + k * m * n + k * m
    · simp only [h1, h2, ↓reduceDIte]
      refine boundedWaitFreeLinImpl_mono (fun p op hv => ?_)
        (omkTransportImpl_boundedWaitFreeLinImpl (qrImpl 1 (m + 1) n) validQrOp _ _ _
          (qrImpl_boundedWaitFreeLinImpl (by omega)))
      have hb : k + k * m * n ≤ b.val ∧ b.val < k + k * m * n + k * m := ⟨by omega, h2⟩
      unfold omkValidSubOp at hv
      simp only [hb, and_self, ↓reduceDIte] at hv
      exact hv
    · simp only [h1, h2, ↓reduceDIte]
      exact boundedWaitFreeLinImpl_mono (fun _ _ _ => trivial)
        (omkTransportImpl_boundedWaitFreeLinImpl _ (fun _ _ => True) _ _ _
          (cappedFAIImplFull_boundedWaitFreeLinImpl (k - 1) (m + 1) n (by omega)))

/-- Every base object of `omkImpl m k n V` is an `(m + 1)`-consensus object or a register. -/
theorem omkImpl_isConsOrReg (idx : Fin (flatSum (omkSubNum m k n))) :
    IsConsOrReg (m + 1) (flatBaseObj (omkSubNum m k n) (omkSubBase m k n V) idx) := by
  refine composeImpl_isConsOrReg (fun b j => ?_) idx
  unfold omkSubBase
  by_cases h1 : b.val < k + k * m * n
  · simp only [h1, ↓reduceDIte]
    by_cases hb : b.val < k
    · exact Or.inr ⟨V, omkBase_eq_cons_of b hb⟩
    · exact Or.inl ⟨V, omkBase_eq_reg_of b ⟨by omega, h1⟩⟩
  · by_cases h2 : b.val < k + k * m * n + k * m
    · simp only [h1, h2, ↓reduceDIte]
      exact qrImpl_isConsOrReg 1 (m + 1) n _
    · simp only [h1, h2, ↓reduceDIte]
      exact cappedFAIImplFull_isConsOrReg (k - 1) (m + 1) n _

/-- `omkImpl m k n V` is a bounded wait-free linearizable implementation of `O_{m,k}` for `m ≥ 2`
and `k ≥ 1`. -/
theorem omkImpl_boundedWaitFreeLinImpl (hm : 2 ≤ m) (hk : 1 ≤ k) :
    BoundedWaitFreeLinImpl (omkImpl m k n V) (fun _ _ => True) :=
  composeImpl_boundedWaitFreeLinImpl (omkImplCore m k n V) (omkSubNum m k n) (omkSubBase m k n V)
    (omkSub m k n V) (fun _ _ => True) (omkValidSubOp m k n V) (fun _ _ => True)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun p s b mop _ hna => omk_nextAct_validSubOp p s b mop hna)
    (omkImplCore_boundedWaitFreeLinImpl (by omega) (by omega)) (omkSub_boundedWaitFreeLinImpl hm)

end Composition

/-! ## Section 2: Theorem 20 -/

section Theorem20

variable {m k n : ℕ} {V : Type}

/-- **Theorem 20 (Qadri 2016):** for every `m ≥ 2`, `k ≥ 1`, value type `V`, and number of
processes `n`, `omkImpl m k n V` implements `O_{m,k}` bounded wait-free and linearizably, and so
wait-free and linearizably, using only `(m + 1)`-consensus objects and registers. (The paper
states `k ≥ 2`; the construction also covers `k = 1`.) -/
theorem omk_waitfree_impl_from_m_succ_consensus (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (∀ idx, IsConsOrReg (m + 1) (flatBaseObj (omkSubNum m k n) (omkSubBase m k n V) idx)) ∧
    BoundedWaitFreeLinImpl (omkImpl m k n V) (fun _ _ => True) ∧
    WaitFreeLinImpl (omkImpl m k n V) (fun _ _ => True) :=
  ⟨omkImpl_isConsOrReg, omkImpl_boundedWaitFreeLinImpl hm hk,
    boundedWaitFreeLinImpl_implies_waitFreeLinImpl (omkImpl_boundedWaitFreeLinImpl hm hk)⟩

end Theorem20

/-! ## Section 3: Consensus Power -/

section ConsensusPower

/-- Local state of a process in the one-shot consensus protocol over a single `O_{m,k}` object:
pending with its input, or decided. -/
inductive OmkConsState (V : Type) where
  | pending (v : V)
  | decided (d : V)

/-- Decision recorded in a local state. -/
def omkConsDecided {V : Type} : OmkConsState V → Option V
  | .pending _ => none
  | .decided d => some d

/-- **Consensus from one `O_{m,k}` object for `m` processes:** each process calls `suggest(input)`
once and decides the response (falling back to its own input on `⊥`, which the first `m` calls
never return). -/
@[reducible] def omkConsensusAlgo (m k : ℕ) (V : Type) : DetAlgo m 1 (fun _ => omkObjSpec m k V) V V where
  State := OmkConsState V
  initState := fun _ v => .pending v
  decided := omkConsDecided
  nextAct := fun _ s => match s with
    | .pending v => some ⟨0, v⟩
    | .decided _ => none
  stepLocal := fun _ s => s
  stepObj := fun _ s _ r => match s with
    | .pending v => .decided (Option.getD r v)
    | .decided d => .decided d
  stepLocal_decided_mono := fun _ _ _ h => h
  stepObj_decided_mono := by
    intro p s o r v h
    cases s with
    | pending w => simp [omkConsDecided] at h
    | decided d => exact h

variable {m k : ℕ} {V : Type}

/-- State of the shared `O_{m,k}` object. -/
def omkConsObj (C : DetConfig (omkConsensusAlgo m k V)) : OmkState k V := C.objVal 0

/-- Processes that have decided. -/
def omkConsDecidedSet (C : DetConfig (omkConsensusAlgo m k V)) : Finset (Fin m) :=
  Finset.univ.filter (fun p => (omkConsDecided (C.procState p)).isSome)

/-- A decided process does not move. -/
theorem omkCons_step_decided (C : DetConfig (omkConsensusAlgo m k V)) {p : Fin m} {d : V}
    (h : C.procState p = .decided d) : (omkConsensusAlgo m k V).step C p = C := by
  simp [DetAlgo.step, omkConsensusAlgo, h, omkConsDecided]
  try rfl

/-- A pending process applies `suggest(v)` to the shared object and decides the response. -/
theorem omkCons_step_pending (C : DetConfig (omkConsensusAlgo m k V)) {p : Fin m} {v : V}
    (h : C.procState p = .pending v) :
    omkConsObj ((omkConsensusAlgo m k V).step C p) = ((omkObjSpec m k V).spec (omkConsObj C) v).1 ∧
    ((omkConsensusAlgo m k V).step C p).procState = Function.update C.procState p
      (.decided (Option.getD ((omkObjSpec m k V).spec (omkConsObj C) v).2 v)) := by
  simp [DetAlgo.step, omkConsensusAlgo, h, omkConsDecided, omkConsObj]
  try rfl

/-- Invariant of the consensus protocol on input `inp`: pending processes hold their input, the
object counts the decided processes, every decided value is the value `a_1` of group `0`, and
decided values are inputs. -/
structure OmkConsInv (inp : Fin m → V) (C : DetConfig (omkConsensusAlgo m k V)) : Prop where
  -- Pending processes hold their own input.
  pending_inp : ∀ p v, C.procState p = .pending v → v = inp p
  -- The object has served one `suggest` per decided process.
  count_eq : (omkConsObj C).count = (omkConsDecidedSet C).card
  -- Every decided value is the recorded value of group `0`.
  dec_val : ∀ (g : Fin k), g.val = 0 → ∀ p d, C.procState p = .decided d →
    (omkConsObj C).groupVal g = some d
  -- Every decided value is some process's input.
  dec_inp : ∀ p d, C.procState p = .decided d → ∃ q, inp q = d

/-- The initial configuration satisfies the invariant. -/
theorem omkConsInv_init (inp : Fin m → V) :
    OmkConsInv inp ((omkConsensusAlgo m k V).initConfig inp) := by
  have hset : omkConsDecidedSet ((omkConsensusAlgo m k V).initConfig inp) = ∅ := by
    ext p
    simp [omkConsDecidedSet, DetAlgo.initConfig, omkConsensusAlgo, omkConsDecided]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p v h
    simp only [DetAlgo.initConfig, omkConsensusAlgo, OmkConsState.pending.injEq] at h
    exact h.symm
  · rw [hset]; rfl
  · intro g _ p d h
    simp [DetAlgo.initConfig, omkConsensusAlgo] at h
  · intro p d h
    simp [DetAlgo.initConfig, omkConsensusAlgo] at h

/-- Every step preserves the invariant (for `k ≥ 1`). -/
theorem omkConsInv_step (hk : 0 < k) {inp : Fin m → V} {C : DetConfig (omkConsensusAlgo m k V)}
    (hinv : OmkConsInv inp C) (p : Fin m) :
    OmkConsInv inp ((omkConsensusAlgo m k V).step C p) := by
  cases hp : C.procState p with
  | decided d => rw [omkCons_step_decided C hp]; exact hinv
  | pending v =>
    obtain ⟨hobj, hproc⟩ := omkCons_step_pending C hp
    have hm : 0 < m := Fin.pos p
    have hpself : ((omkConsensusAlgo m k V).step C p).procState p =
        .decided (Option.getD ((omkObjSpec m k V).spec (omkConsObj C) v).2 v) := by
      rw [hproc, Function.update_self]
    have hpend : ∀ q, q ≠ p → ((omkConsensusAlgo m k V).step C p).procState q = C.procState q := by
      intro q hq; rw [hproc, Function.update_of_ne hq]
    have hpD : p ∉ omkConsDecidedSet C := by
      intro h
      simp only [omkConsDecidedSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [hp] at h
      cases h
    have hsub : omkConsDecidedSet C ⊆ Finset.univ.erase p := by
      intro q hq
      exact Finset.mem_erase.2 ⟨fun h => hpD (h ▸ hq), Finset.mem_univ q⟩
    have hcard : (omkConsDecidedSet C).card ≤ m - 1 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin] at this
      exact this
    have hc : (omkConsObj C).count < m := by rw [hinv.count_eq]; omega
    have hkm : m ≤ k * m := Nat.le_mul_of_pos_left m hk
    have hckm : (omkConsObj C).count < k * m := by omega
    have hdiv : (omkConsObj C).count / m = 0 := Nat.div_eq_of_lt hc
    have hset' : omkConsDecidedSet ((omkConsensusAlgo m k V).step C p) =
        insert p (omkConsDecidedSet C) := by
      ext q
      simp only [omkConsDecidedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hq : q = p
      · subst hq; rw [hpself]; simp [omkConsDecided]
      · rw [hpend q hq]; simp [hq]
    have hcnt : ∀ st : OmkState k V, omkConsObj ((omkConsensusAlgo m k V).step C p) = st →
        st.count = (omkConsObj C).count + 1 →
        (omkConsObj ((omkConsensusAlgo m k V).step C p)).count =
          (omkConsDecidedSet ((omkConsensusAlgo m k V).step C p)).card := by
      intro st hst hstc
      rw [hst, hset', Finset.card_insert_of_notMem hpD, ← hinv.count_eq, hstc]
    by_cases hmod : (omkConsObj C).count % m = 0
    · -- First `suggest`: it records `v` for group `0` and returns `v`.
      have hc0 : (omkConsObj C).count = 0 := by
        rw [Nat.mod_eq_of_lt hc] at hmod; exact hmod
      have hD0 : omkConsDecidedSet C = ∅ := by
        rw [← Finset.card_eq_zero, ← hinv.count_eq, hc0]
      have hres1 : ((omkObjSpec m k V).spec (omkConsObj C) v).1 =
          (⟨(omkConsObj C).count + 1, Function.update (omkConsObj C).groupVal ⟨0, hk⟩ (some v)⟩ :
            OmkState k V) := by
        simp only [omkObjSpec, hm, hk, and_self, ↓reduceDIte, hckm, hmod, ↓reduceIte, hdiv]
      have hres2 : ((omkObjSpec m k V).spec (omkConsObj C) v).2 = some v := by
        simp only [omkObjSpec, hm, hk, and_self, ↓reduceDIte, hckm, hmod, ↓reduceIte]
      have hobj' := hobj.trans hres1
      have hpdec : ((omkConsensusAlgo m k V).step C p).procState p = .decided v :=
        hpself.trans (congrArg (fun r => OmkConsState.decided (Option.getD r v)) hres2)
      refine ⟨?_, hcnt _ hobj' rfl, ?_, ?_⟩
      · intro q w hw
        by_cases hq : q = p
        · subst hq; rw [hpdec] at hw; cases hw
        · rw [hpend q hq] at hw; exact hinv.pending_inp q w hw
      · intro g hg q d hd
        by_cases hq : q = p
        · subst hq
          rw [hpdec] at hd
          cases hd
          rw [hobj']
          have hge : g = ⟨0, hk⟩ := Fin.ext hg
          simp [hge]
        · rw [hpend q hq] at hd
          have hqD : q ∈ omkConsDecidedSet C := by
            simp only [omkConsDecidedSet, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hd]; rfl
          rw [hD0] at hqD; simp at hqD
      · intro q d hd
        by_cases hq : q = p
        · subst hq
          rw [hpdec] at hd
          cases hd
          exact ⟨q, (hinv.pending_inp q v hp).symm⟩
        · rw [hpend q hq] at hd; exact hinv.dec_inp q d hd
    · -- Later `suggest`: it returns the recorded value of group `0`.
      have hpos : 0 < (omkConsDecidedSet C).card := by
        rw [← hinv.count_eq]
        rcases Nat.eq_zero_or_pos (omkConsObj C).count with h0 | h0
        · rw [h0] at hmod; exact absurd (Nat.zero_mod m) hmod
        · exact h0
      obtain ⟨q0, hq0⟩ := Finset.card_pos.1 hpos
      obtain ⟨d0, hd0⟩ : ∃ d0, C.procState q0 = .decided d0 := by
        simp only [omkConsDecidedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq0
        cases hs : C.procState q0 with
        | pending w => rw [hs] at hq0; cases hq0
        | decided d => exact ⟨d, rfl⟩
      have hg0 : (omkConsObj C).groupVal ⟨0, hk⟩ = some d0 := hinv.dec_val _ rfl q0 d0 hd0
      have hres1 : ((omkObjSpec m k V).spec (omkConsObj C) v).1 =
          (⟨(omkConsObj C).count + 1, (omkConsObj C).groupVal⟩ : OmkState k V) := by
        simp only [omkObjSpec, hm, hk, and_self, ↓reduceDIte, hckm, hmod, ↓reduceIte]
      have hres2 : ((omkObjSpec m k V).spec (omkConsObj C) v).2 = some d0 := by
        simp only [omkObjSpec, hm, hk, and_self, ↓reduceDIte, hckm, hmod, ↓reduceIte, hdiv, hg0]
      have hobj' := hobj.trans hres1
      have hpdec : ((omkConsensusAlgo m k V).step C p).procState p = .decided d0 :=
        hpself.trans (congrArg (fun r => OmkConsState.decided (Option.getD r v)) hres2)
      refine ⟨?_, hcnt _ hobj' rfl, ?_, ?_⟩
      · intro q w hw
        by_cases hq : q = p
        · subst hq; rw [hpdec] at hw; cases hw
        · rw [hpend q hq] at hw; exact hinv.pending_inp q w hw
      · intro g hg q d hd
        rw [hobj']
        by_cases hq : q = p
        · subst hq
          rw [hpdec] at hd
          cases hd
          exact hinv.dec_val g hg q0 d0 hd0
        · rw [hpend q hq] at hd; exact hinv.dec_val g hg q d hd
      · intro q d hd
        by_cases hq : q = p
        · subst hq
          rw [hpdec] at hd
          cases hd
          exact hinv.dec_inp q0 d0 hd0
        · rw [hpend q hq] at hd; exact hinv.dec_inp q d hd

/-- Every execution from an initial configuration satisfies the invariant. -/
theorem omkConsInv_exec (hk : 0 < k) (inp : Fin m → V) (α : List (Fin m)) :
    OmkConsInv inp ((omkConsensusAlgo m k V).exec ((omkConsensusAlgo m k V).initConfig inp) α) := by
  suffices h : ∀ (β : List (Fin m)) (C : DetConfig (omkConsensusAlgo m k V)),
      OmkConsInv inp C → OmkConsInv inp ((omkConsensusAlgo m k V).exec C β) from
    h α _ (omkConsInv_init inp)
  intro β
  induction β with
  | nil => intro C h; exact h
  | cons q β ih => intro C h; exact ih _ (omkConsInv_step hk h q)

/-- A decided process stays decided. -/
theorem omkCons_decided_exec (C : DetConfig (omkConsensusAlgo m k V)) (p : Fin m) {d : V}
    (h : C.procState p = .decided d) (α : List (Fin m)) :
    ((omkConsensusAlgo m k V).exec C α).procState p = .decided d := by
  induction α generalizing C with
  | nil => exact h
  | cons q α ih =>
    apply ih
    cases hq : C.procState q with
    | decided d' => rw [omkCons_step_decided C hq]; exact h
    | pending w =>
      have hqp : p ≠ q := by intro he; subst he; rw [h] at hq; cases hq
      rw [(omkCons_step_pending C hq).2, Function.update_of_ne hqp]; exact h

/-- A process decides at its first step. -/
theorem omkCons_decides (C : DetConfig (omkConsensusAlgo m k V)) (p : Fin m) (α : List (Fin m))
    (hα : 1 ≤ α.count p) :
    (omkConsDecided (((omkConsensusAlgo m k V).exec C α).procState p)).isSome := by
  induction α generalizing C with
  | nil => simp at hα
  | cons q α ih =>
    by_cases hq : q = p
    · subst hq
      have hdec : ∃ d, ((omkConsensusAlgo m k V).step C q).procState q = .decided d := by
        cases hs : C.procState q with
        | decided d => exact ⟨d, by rw [omkCons_step_decided C hs]; exact hs⟩
        | pending w =>
          exact ⟨_, by rw [(omkCons_step_pending C hs).2, Function.update_self]⟩
      obtain ⟨d, hd⟩ := hdec
      show (omkConsDecided (((omkConsensusAlgo m k V).exec
        ((omkConsensusAlgo m k V).step C q) α).procState q)).isSome
      rw [omkCons_decided_exec _ q hd α]; rfl
    · exact ih _ (by simpa [List.count_cons, hq] using hα)

/-- **`O_{m,k}` solves bounded wait-free consensus for `m` processes** (for `k ≥ 1`): every process
decides at its first step, all decisions equal the first suggested value, and that value is an
input. -/
theorem omkConsensusAlgo_solves (hk : 0 < k) :
    SolvesBoundedWaitFreeConsensus (omkConsensusAlgo m k V) where
  agreement := by
    rintro C ⟨inp, α, rfl⟩ p q u v hu hv
    have hinv := omkConsInv_exec hk inp α
    have hdec : ∀ r w, omkConsDecided (((omkConsensusAlgo m k V).exec
        ((omkConsensusAlgo m k V).initConfig inp) α).procState r) = some w →
        ((omkConsensusAlgo m k V).exec ((omkConsensusAlgo m k V).initConfig inp) α).procState r =
          .decided w := by
      intro r w h
      revert h
      cases ((omkConsensusAlgo m k V).exec ((omkConsensusAlgo m k V).initConfig inp) α).procState r with
      | pending _ => intro h; cases h
      | decided d => intro h; cases h; rfl
    have h1 := hinv.dec_val ⟨0, hk⟩ rfl p u (hdec p u hu)
    have h2 := hinv.dec_val ⟨0, hk⟩ rfl q v (hdec q v hv)
    exact Option.some.inj (h1.symm.trans h2)
  validity := by
    intro inp α p v h
    have hinv := omkConsInv_exec hk inp α
    revert h
    show omkConsDecided _ = some v → _
    cases hs : ((omkConsensusAlgo m k V).exec ((omkConsensusAlgo m k V).initConfig inp) α).procState p with
    | pending _ => intro h; cases h
    | decided d =>
      intro h
      have hdv : d = v := Option.some.inj h
      subst hdv
      exact hinv.dec_inp p d hs
  boundedWaitFree := fun _ p => ⟨1, fun α hα => omkCons_decides _ p α hα⟩

/-- Object specification predicate: `S` is a register (over some type) or an `O_{m,k}` object over
`V`. -/
def IsOmkOrReg (m k : ℕ) (V : Type) (S : ObjSpec) : Prop :=
  (∃ W : Type, S = registerObjSpec W) ∨ S = omkObjSpec m k V

/-- **Upper bound on the consensus power of `O_{m,k}` (from Theorem 20):** `O_{m,k}` objects and
registers cannot solve wait-free binary consensus for `n ≥ m + 2` processes (`m ≥ 2`, `k ≥ 1`). -/
theorem not_waitFreeConsensus_omk (hm : 2 ≤ m) (hk : 1 ≤ k) (n numObj : ℕ) (hn : m + 2 ≤ n)
    (obj : Fin numObj → ObjSpec) (hobj : ∀ o, IsOmkOrReg m k V (obj o))
    (A : DetAlgo n numObj obj Bool Bool) : ¬ SolvesWaitFreeConsensus A := by
  classical
  let subNum : Fin numObj → ℕ := fun o =>
    if obj o = omkObjSpec m k V then flatSum (omkSubNum m k n) else 1
  let subBase : (o : Fin numObj) → Fin (subNum o) → ObjSpec := fun o =>
    if h : obj o = omkObjSpec m k V then
      fun j => flatBaseObj (omkSubNum m k n) (omkSubBase m k n V)
        ⟨j.val, by have := j.isLt; simp [subNum, h] at this; exact this⟩
    else fun _ => obj o
  let Sub : ∀ o : Fin numObj, ObjImpl n (subNum o) (subBase o) (obj o) := fun o =>
    if h : obj o = omkObjSpec m k V then
      omkTransportImpl (omkImpl m k n V) (by symm; simp [subNum, h]) (fun j => by simp [subBase, h])
        h.symm
    else
      omkTransportImpl (idObjImpl n (obj o)) (by symm; simp [subNum, h]) (fun j => by simp [subBase, h])
        rfl
  have hsub_base : ∀ o j, IsConsOrReg (m - 1 + 2) (subBase o j) := by
    intro o j
    rw [show m - 1 + 2 = m + 1 by omega]
    dsimp only [subBase]
    by_cases h : obj o = omkObjSpec m k V
    · simp only [h, ↓reduceDIte]
      exact omkImpl_isConsOrReg _
    · simp only [h, ↓reduceDIte]
      rcases hobj o with hreg | homk
      · exact Or.inl hreg
      · exact absurd homk h
  have hsub_bwf : ∀ o, BoundedWaitFreeLinImpl (Sub o) (fun _ _ => True) := by
    intro o
    dsimp only [Sub]
    by_cases h : obj o = omkObjSpec m k V
    · simp only [h, ↓reduceDIte]
      exact boundedWaitFreeLinImpl_mono (fun _ _ _ => trivial)
        (omkTransportImpl_boundedWaitFreeLinImpl _ (fun _ _ => True) _ _ _
          (omkImpl_boundedWaitFreeLinImpl hm hk))
    · simp only [h, ↓reduceDIte]
      exact boundedWaitFreeLinImpl_mono (fun _ _ _ => trivial)
        (omkTransportImpl_boundedWaitFreeLinImpl _ (fun _ _ => True) _ _ _
          (idObjImpl_boundedWaitFreeLinImpl n _ _))
  exact not_waitFreeConsensus_via_impl (m - 1) n numObj (by omega) obj subNum subBase Sub
    (fun _ _ _ => True) hsub_base (fun o => (hsub_bwf o).linearizable)
    (fun o => (hsub_bwf o).boundedWaitFree) A (fun _ _ => True) (fun _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)

/-- **Consensus power of `O_{m,k}` (Qadri 2016, with Theorem 20):** for `m ≥ 2` and `k ≥ 1`,
`O_{m,k}` solves bounded wait-free consensus for `m` processes, and `O_{m,k}` objects with
registers cannot solve wait-free binary consensus for `m + 2` or more processes. Whether
`O_{m,k}` solves consensus for `m + 1` processes is settled by Afek, Ellen, and Gafni (it does
not), which is not formalized here. -/
theorem omk_consensus_power (hm : 2 ≤ m) (hk : 1 ≤ k) :
    SolvesBoundedWaitFreeConsensus (omkConsensusAlgo m k V) ∧
    ∀ (n numObj : ℕ), m + 2 ≤ n → ∀ (obj : Fin numObj → ObjSpec), (∀ o, IsOmkOrReg m k V (obj o)) →
      ∀ A : DetAlgo n numObj obj Bool Bool, ¬ SolvesWaitFreeConsensus A :=
  ⟨omkConsensusAlgo_solves (by omega),
    fun n numObj hn obj hobj A => not_waitFreeConsensus_omk hm hk n numObj hn obj hobj A⟩

end ConsensusPower

end PNP.Qadri16OmkHierarchyTheorem
