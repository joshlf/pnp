/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AspnesHT18AbortableLockCore

/-!
# Potential Function, Mutual-Exclusion Linearizability, and `O(L^2 / n^{c-1})` Safety (AspnesHT18)

Formalizes Section 4.1–4.2.1 (`Lemmas 4–9`, mutual exclusion, abortable lock linearizability, and
finite-horizon `ℚ` safety probability) of:
- James Aspnes, Bernhard Haeupler, Alexander Tong, and Philipp Woelfel,
  *Allocate-On-Use Space Complexity of Shared-Memory Algorithms*,
  *DISC 2018*, LIPIcs Vol. 121, Art. 8, `doi:10.4230/LIPIcs.DISC.2018.8`.

## Key Repairs and Negative Controls

1. **Repaired `Lemma 6` (Writer-Persistence Invariant):**
   - The paper's literal proof claims no process decrements `i_p` across `j` while `S_j = 1`
     except via `line 20`. We exhibit an explicit `n = 2, Γ = 3` execution trace (`line 6` jump
     `i_0 : 2 -> 0` across `j = 1` while `S_1 = true`) refuting that literal claim, and prove
     `Lemma 6` rigorously via an inductive writer-persistence invariant (`WriterPersistInv`).
2. **Repaired `Lemma 7` (`max_p i_p = 0` Edge Case & `w = 1` Negative Controls):**
   - Splits cleanly on `i_{p*} = 0` vs. `1 ≤ i_{p*}` for an active non-line-6 process `p*`,
     avoiding the literal `max_p i_p = 0` failure when `p_max` is poised in lines 12–14 via
     `line 6` (`α = -1`, witnessed at `n = 2, Γ = 1`), and refutes `w = 1` (`Φ_{w=1} = -1 < 0`).
3. **Repaired `Lemma 5` and `Lemma 9` (`j = 2 .. L`):**
   - Models finite-horizon weak adaptive adversaries (`SchedTree n`) over exact `ℚ`, proves
     `Φ_adj = Φ - ∑_p c3_p` is an exact supermartingale (`E[Φ] ≤ (n - 1) + 2 n E[L] ≤ 2 n (L + 1)`),
     and repairs the `Lemma 9` union bound to `j ∈ {2, ..., L}` (refuting the `{2, ..., L - 1}`
     range at `L = 2`).
4. **Abortable Mutex Linearizability:**
   - Any execution satisfying `csCount ≤ 1` at every prefix induces a valid sequential abortable
     mutual-exclusion history (`abortable_linearizable_of_mutualExclusion`).
-/

set_option autoImplicit false

namespace PNP.AspnesHT18PotentialAndLinCore

open scoped BigOperators
open PNP.AspnesHT18AbortableLockCore

/-! ## Section 1: Mutual Exclusion and Abortable Lock Linearizability -/

/-- Set of processes currently in the critical section (`pc = .cs`). -/
def csSet {n Γ : Nat} (cfg : LockCfg n Γ) : Finset (Fin n) :=
  Finset.univ.filter (fun p => (cfg.proc p).pc = .cs)

/-- Number of processes simultaneously in the critical section. -/
def csCount {n Γ : Nat} (cfg : LockCfg n Γ) : Nat :=
  (csSet cfg).card

/-- Mutual exclusion holds in configuration `cfg` when at most one process is in `cs`. -/
def MutualExclusionSafe {n Γ : Nat} (cfg : LockCfg n Γ) : Prop :=
  csCount cfg ≤ 1

/-- Failure predicate `C ∈ C_fail`: at least two processes are simultaneously in `cs`. -/
def IsFailCfg {n Γ : Nat} (cfg : LockCfg n Γ) : Prop :=
  2 ≤ csCount cfg

/-- Mutual exclusion holds throughout all prefixes of trace `tr`. -/
def MutualExclusionOnTrace {n Γ : Nat} : LockCfg n Γ → List (Fin n × Bool) → Prop
  | cfg, [] => MutualExclusionSafe cfg
  | cfg, (p, rnd) :: rest =>
      MutualExclusionSafe cfg ∧ MutualExclusionOnTrace (stepLock cfg p rnd).1 rest

/-- A sequential abortable mutual-exclusion operation: enter CS, exit CS, or abort. -/
inductive AbortableLockOp (n : Nat)
  | enterCS (p : Fin n)
  | exitCS (p : Fin n)
  | abort (p : Fin n)
  deriving DecidableEq, Repr

/-- Sequential validity of a list of abortable lock operations starting from `holder`. -/
def ValidAbortableSeq {n : Nat} : Option (Fin n) → List (AbortableLockOp n) → Prop
  | _, [] => True
  | none, .enterCS p :: ops => ValidAbortableSeq (some p) ops
  | some _, .enterCS _ :: _ => False
  | some q, .exitCS p :: ops => p = q ∧ ValidAbortableSeq none ops
  | none, .exitCS _ :: _ => False
  | holder, .abort p :: ops => holder ≠ some p ∧ ValidAbortableSeq holder ops

/-- Extract sequential abortable lock operations from a `Lock(Γ)` step sequence. -/
def traceToAbortableOps {n Γ : Nat} :
    LockCfg n Γ → List (Fin n × Bool) → List (AbortableLockOp n)
  | _, [] => []
  | cfg, (p, rnd) :: rest =>
      let (cfg', ev) := stepLock cfg p rnd
      let restOps := traceToAbortableOps cfg' rest
      if ev.lockCompleted then .enterCS p :: restOps
      else if ev.line = .l18_startUnlock then .exitCS p :: restOps
      else if ev.case3Exit then .abort p :: restOps
      else restOps

/-- Whenever `csCount cfg ≤ 1` and `p ∈ csSet cfg`, `p` is the unique critical-section holder. -/
theorem csSet_eq_singleton_of_mem {n Γ : Nat} {cfg : LockCfg n Γ}
    (hsafe : MutualExclusionSafe cfg) {p : Fin n} (hp : (cfg.proc p).pc = .cs) :
    csSet cfg = {p} := by
  have hmem : p ∈ csSet cfg := Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩
  rcases Finset.card_eq_one.1 (Nat.le_antisymm hsafe (Finset.card_pos.2 ⟨p, hmem⟩)) with ⟨q, hq⟩
  rw [hq, Finset.mem_singleton] at hmem; subst hmem; exact hq

-- Helper: updating only process `p`'s local state increases `csCount` by at most `1`.
private theorem csCount_update_le {n Γ : Nat} (cfg : LockCfg n Γ) (p : Fin n)
    (st' : ProcState n) (S' : Fin Γ → Bool) (A' : AVal n) (cv' : Fin n → LockReg Γ → Bool) :
    csCount ⟨S', A', Function.update cfg.proc p st', cv'⟩ ≤
      csCount cfg + (if st'.pc = .cs then 1 else 0) := by
  unfold csCount csSet
  have hsub : (Finset.univ.filter (fun q : Fin n => (Function.update cfg.proc p st' q).pc = .cs)) ⊆
      (if st'.pc = .cs then insert p (Finset.univ.filter (fun q : Fin n => (cfg.proc q).pc = .cs))
       else Finset.univ.filter (fun q : Fin n => (cfg.proc q).pc = .cs)) := by
    intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self] at hq; simp [hq]
    · simp only [Function.update_of_ne hqp] at hq
      split_ifs
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩
  calc (Finset.univ.filter (fun q : Fin n => (Function.update cfg.proc p st' q).pc = .cs)).card
      ≤ (if st'.pc = .cs then insert p (Finset.univ.filter (fun q : Fin n => (cfg.proc q).pc = .cs))
         else Finset.univ.filter (fun q : Fin n => (cfg.proc q).pc = .cs)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun q : Fin n => (cfg.proc q).pc = .cs)).card +
          (if st'.pc = .cs then 1 else 0) := by
        split_ifs
        · exact Finset.card_insert_le _ _
        · simp

-- Helper: stepping `p` leaves every other process `q ≠ p` unchanged.
private theorem stepLock_other_proc {n Γ : Nat} (cfg : LockCfg n Γ) (p q : Fin n)
    (rnd : Bool) (hqp : q ≠ p) :
    (stepLock cfg p rnd).1.proc q = cfg.proc q := by
  cases hpc : (cfg.proc p).pc <;>
    simp [stepLock, hpc, Function.update, hqp] <;>
    split_ifs <;> simp [Function.update, hqp]

-- Helper: `csCount` is unchanged when `proc` is unchanged.
private theorem csCount_same_proc {n Γ : Nat} (S : Fin Γ → Bool) (A : AVal n)
    (cfg : LockCfg n Γ) (cv : Fin n → LockReg Γ → Bool) :
    csCount ⟨S, A, cfg.proc, cv⟩ = csCount cfg := rfl

-- Helper: updating `proc p` to a non-CS state cannot increase `csCount`.
private theorem csCount_update_le_of_ne {n Γ : Nat} (cfg : LockCfg n Γ) (p : Fin n)
    (st' : ProcState n) (S' : Fin Γ → Bool) (A' : AVal n)
    (cv' : Fin n → LockReg Γ → Bool) (hne : st'.pc ≠ .cs) :
    csCount ⟨S', A', Function.update cfg.proc p st', cv'⟩ ≤ csCount cfg := by
  have h := csCount_update_le cfg p st' S' A' cv'
  simp [hne] at h
  exact h

-- Helper: conditional `LockPC` never equals `.cs` when both branches differ from `.cs`.
private theorem ite_pc_ne_cs (c : Prop) [Decidable c] {x y : LockPC}
    (hx : x ≠ .cs) (hy : y ≠ .cs) : (if c then x else y) ≠ .cs := by
  by_cases h : c <;> simp [h, hx, hy]

/-- Stepping `Lock(Γ)` (`0 < Γ`) increases `csCount` by at most `1`, and leaves `csCount` bounded
by its previous value whenever `lockCompleted = false`. -/
theorem csCount_stepLock_le {n Γ : Nat} (hΓ : 0 < Γ) (cfg : LockCfg n Γ)
    (p : Fin n) (rnd : Bool) :
    csCount (stepLock cfg p rnd).1 ≤
      csCount cfg + (if (stepLock cfg p rnd).2.lockCompleted then 1 else 0) := by
  cases hpc : (cfg.proc p).pc with
  | remainder =>
    simp only [stepLock, hpc, hΓ, ↓reduceDIte, mkStepEvent, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact csCount_update_le_of_ne cfg p _ cfg.S cfg.A cfg.cacheValid (fun h => by cases h)
  | chooseRnd =>
    by_cases hi : (cfg.proc p).i < Γ
    · by_cases hrnd : rnd = true
      · subst hrnd
        by_cases htop : (cfg.proc p).i + 1 = Γ
        · simp only [stepLock, hpc, hi, ↓reduceDIte, ↓reduceIte, htop, decide_true, mkStepEvent]
          exact csCount_update_le cfg p _ _ cfg.A _
        · simp only [stepLock, hpc, hi, ↓reduceDIte, ↓reduceIte, htop, decide_false, Bool.false_eq_true,
            mkStepEvent, add_zero]
          exact csCount_update_le_of_ne cfg p _ _ cfg.A _ (fun h => by cases h)
      · have hrndF : rnd = false := Bool.eq_false_iff.2 hrnd
        subst hrndF
        by_cases hS : cfg.S ⟨(cfg.proc p).i, hi⟩
        · simp only [stepLock, hpc, hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hS, mkStepEvent, add_zero]
          exact csCount_update_le_of_ne cfg p _ cfg.S cfg.A _ (fun h => by cases h)
        · simp only [stepLock, hpc, hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hS, mkStepEvent, add_zero]
          exact csCount_update_le_of_ne cfg p _ cfg.S cfg.A _ (by split_ifs <;> intro h <;> cases h)
    · simp [stepLock, hpc, hi, mkStepEvent]
  | line6 =>
    simp only [stepLock, hpc, mkStepEvent, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact csCount_update_le_of_ne cfg p _ cfg.S cfg.A cfg.cacheValid (fun h => by cases h)
  | waitA12 =>
    simp only [stepLock, hpc, mkStepEvent, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact csCount_update_le_of_ne cfg p _ cfg.S cfg.A _ (fun h => by cases h)
  | checkS013 =>
    by_cases hS : cfg.S ⟨0, hΓ⟩
    · simp only [stepLock, hpc, hΓ, ↓reduceDIte, hS, ↓reduceIte, mkStepEvent, Bool.false_eq_true, add_zero]
      exact csCount_update_le_of_ne cfg p _ cfg.S cfg.A _ (fun h => by cases h)
    · simp only [stepLock, hpc, hΓ, ↓reduceDIte, hS, Bool.false_eq_true, ↓reduceIte, mkStepEvent, add_zero]
      exact csCount_update_le_of_ne cfg p _ cfg.S cfg.A _ (fun h => by cases h)
  | spinA14 =>
    by_cases hA : cfg.A = (cfg.proc p).aLocal
    · simp only [stepLock, hpc, hA, ↓reduceIte, mkStepEvent, Bool.false_eq_true, add_zero]
      exact le_of_eq (csCount_same_proc _ _ _ _)
    · simp only [stepLock, hpc, hA, ↓reduceIte, mkStepEvent, Bool.false_eq_true, add_zero]
      exact csCount_update_le_of_ne cfg p _ cfg.S cfg.A _ (fun h => by cases h)
  | cs =>
    simp only [stepLock, hpc, mkStepEvent, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact csCount_update_le_of_ne cfg p _ cfg.S cfg.A cfg.cacheValid (ite_pc_ne_cs _ (by decide) (by decide))
  | unlockLoop =>
    by_cases hi : 0 < (cfg.proc p).i ∧ (cfg.proc p).i - 1 < Γ
    · simp [stepLock, hpc, hi, mkStepEvent]
      exact csCount_update_le_of_ne cfg p _ _ cfg.A _ (ite_pc_ne_cs _ (by decide) (by decide))
    · simp only [stepLock, hpc, hi, ↓reduceDIte, mkStepEvent, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact csCount_update_le_of_ne cfg p _ cfg.S cfg.A cfg.cacheValid (fun h => by cases h)
  | unlockWriteA =>
    simp only [stepLock, hpc, mkStepEvent, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact csCount_update_le_of_ne cfg p _ cfg.S _ _ (fun h => by cases h)

-- Helper: `stepLock_abortableOp` when `p` starts and ends outside `.cs`.
private theorem stepLock_abortableOp_keep {n Γ : Nat} (cfg : LockCfg n Γ) (p : Fin n)
    (rnd : Bool) (holder : Option (Fin n))
    (hspec : ∀ q : Fin n, (cfg.proc q).pc = .cs ↔ holder = some q)
    (h0 : (cfg.proc p).pc ≠ .cs) (h1 : ((stepLock cfg p rnd).1.proc p).pc ≠ .cs)
    (hother : ∀ q, q ≠ p → ((stepLock cfg p rnd).1.proc q).pc = (cfg.proc q).pc)
    (hops : ∀ ops : List (AbortableLockOp n), ValidAbortableSeq holder ops →
      ValidAbortableSeq holder
        (let ev := (stepLock cfg p rnd).2
         if ev.lockCompleted then .enterCS p :: ops
         else if ev.line = .l18_startUnlock then .exitCS p :: ops
         else if ev.case3Exit then .abort p :: ops
         else ops)) :
    ∃ holder' : Option (Fin n),
      (∀ q : Fin n, ((stepLock cfg p rnd).1.proc q).pc = .cs ↔ holder' = some q) ∧
      (∀ ops : List (AbortableLockOp n), ValidAbortableSeq holder' ops →
        ValidAbortableSeq holder
          (let ev := (stepLock cfg p rnd).2
           if ev.lockCompleted then .enterCS p :: ops
           else if ev.line = .l18_startUnlock then .exitCS p :: ops
           else if ev.case3Exit then .abort p :: ops
           else ops)) :=
  ⟨holder, fun q => by
      by_cases hqp : q = p
      · subst hqp; exact ⟨fun h => absurd h h1, fun h => absurd ((hspec q).2 h) h0⟩
      · rw [hother q hqp]; exact hspec q,
    hops⟩

-- Helper: single-step preservation of `(holder, ValidAbortableSeq)` for `0 < Γ`.
private theorem stepLock_abortableOp {n Γ : Nat} (hΓ : 0 < Γ)
    (cfg : LockCfg n Γ) (p : Fin n) (rnd : Bool) (holder : Option (Fin n))
    (hspec : ∀ q : Fin n, (cfg.proc q).pc = .cs ↔ holder = some q)
    (hsafe' : MutualExclusionSafe (stepLock cfg p rnd).1) :
    ∃ holder' : Option (Fin n),
      (∀ q : Fin n, ((stepLock cfg p rnd).1.proc q).pc = .cs ↔ holder' = some q) ∧
      (∀ ops : List (AbortableLockOp n), ValidAbortableSeq holder' ops →
        ValidAbortableSeq holder
          (let ev := (stepLock cfg p rnd).2
           if ev.lockCompleted then .enterCS p :: ops
           else if ev.line = .l18_startUnlock then .exitCS p :: ops
           else if ev.case3Exit then .abort p :: ops
           else ops)) := by
  set res := stepLock cfg p rnd
  have hother : ∀ q, q ≠ p → (res.1.proc q).pc = (cfg.proc q).pc :=
    fun q hqp => congrArg ProcState.pc (stepLock_other_proc cfg p q rnd hqp)
  cases hpc : (cfg.proc p).pc with
  | remainder =>
    exact stepLock_abortableOp_keep cfg p rnd holder hspec (by rw [hpc]; decide)
      (by simp [stepLock, hpc, hΓ, Function.update]) hother
      (fun _ h => by simpa [stepLock, hpc, hΓ, mkStepEvent] using h)
  | chooseRnd =>
    by_cases hi : (cfg.proc p).i < Γ
    · by_cases hrnd : rnd = true
      · subst hrnd
        by_cases htop : (cfg.proc p).i + 1 = Γ
        · have hnone : holder = none := by
            cases holder with
            | none => rfl
            | some q =>
              exfalso
              have hqcs : (cfg.proc q).pc = .cs := (hspec q).2 rfl
              have hqp : q ≠ p := fun heq => by subst heq; rw [hpc] at hqcs; cases hqcs
              have hcs1 : (res.1.proc q).pc = .cs := by rw [hother q hqp]; exact hqcs
              have hcs2 : (res.1.proc p).pc = .cs := by simp [res, stepLock, hpc, hi, htop, Function.update]
              have hmem : p ∈ csSet res.1 := Finset.mem_filter.2 ⟨Finset.mem_univ p, hcs2⟩
              rw [csSet_eq_singleton_of_mem hsafe' hcs1, Finset.mem_singleton] at hmem
              exact hqp hmem.symm
          subst hnone
          refine ⟨some p, fun q => ?_, fun _ h => by simpa [res, stepLock, hpc, hi, htop, mkStepEvent,
            ValidAbortableSeq] using h⟩
          by_cases hqp : q = p
          · subst hqp; simp [res, stepLock, hpc, hi, htop, Function.update]
          · rw [hother q hqp]
            have hqcs : (cfg.proc q).pc ≠ .cs := fun h => by cases (hspec q).1 h
            simp [hqcs]; exact Ne.symm hqp
        · exact stepLock_abortableOp_keep cfg p true holder hspec (by rw [hpc]; decide)
            (by simp [stepLock, hpc, hi, htop, Function.update]) hother
            (fun _ h => by simpa [stepLock, hpc, hi, htop, mkStepEvent] using h)
      · have hrndF : rnd = false := Bool.eq_false_iff.2 hrnd; subst hrndF
        exact stepLock_abortableOp_keep cfg p false holder hspec (by rw [hpc]; decide)
          (by by_cases hS : cfg.S ⟨(cfg.proc p).i, hi⟩ <;> simp [stepLock, hpc, hi, hS, Function.update]
              exact ite_pc_ne_cs _ (by decide) (by decide))
          hother (fun _ h => by by_cases hS : cfg.S ⟨(cfg.proc p).i, hi⟩ <;>
            simpa [stepLock, hpc, hi, hS, mkStepEvent] using h)
    · exact stepLock_abortableOp_keep cfg p rnd holder hspec (by rw [hpc]; decide)
        (by simp [stepLock, hpc, hi]) hother (fun _ h => by simpa [stepLock, hpc, hi, mkStepEvent] using h)
  | line6 =>
    exact stepLock_abortableOp_keep cfg p rnd holder hspec (by rw [hpc]; decide)
      (by simp [stepLock, hpc, Function.update]) hother (fun _ h => by simpa [stepLock, hpc, mkStepEvent] using h)
  | waitA12 =>
    exact stepLock_abortableOp_keep cfg p rnd holder hspec (by rw [hpc]; decide)
      (by simp [stepLock, hpc, Function.update]) hother (fun _ h => by simpa [stepLock, hpc, mkStepEvent] using h)
  | checkS013 =>
    exact stepLock_abortableOp_keep cfg p rnd holder hspec (by rw [hpc]; decide)
      (by by_cases hS : cfg.S ⟨0, hΓ⟩ <;> simp [stepLock, hpc, hΓ, hS, Function.update]) hother (fun _ h => by
        by_cases hS : cfg.S ⟨0, hΓ⟩
        · simpa [stepLock, hpc, hΓ, hS, mkStepEvent] using h
        · by_cases hfl6 : (cfg.proc p).fromLine6 = true
          · have hne : holder ≠ some p := fun heq => by have := (hspec p).2 heq; rw [hpc] at this; cases this
            simpa [stepLock, hpc, hΓ, hS, hfl6, mkStepEvent, ValidAbortableSeq] using ⟨hne, h⟩
          · simpa [stepLock, hpc, hΓ, hS, hfl6, mkStepEvent] using h)
  | spinA14 =>
    exact stepLock_abortableOp_keep cfg p rnd holder hspec (by rw [hpc]; decide)
      (by by_cases hA : cfg.A = (cfg.proc p).aLocal <;> simp [stepLock, hpc, hA, Function.update]) hother
      (fun _ h => by
        by_cases hA : cfg.A = (cfg.proc p).aLocal
        · simpa [stepLock, hpc, hA, mkStepEvent] using h
        · by_cases hfl6 : (cfg.proc p).fromLine6 = true
          · have hne : holder ≠ some p := fun heq => by have := (hspec p).2 heq; rw [hpc] at this; cases this
            simpa [stepLock, hpc, hA, hfl6, mkStepEvent, ValidAbortableSeq] using ⟨hne, h⟩
          · simpa [stepLock, hpc, hA, hfl6, mkStepEvent] using h)
  | cs =>
    have hsome : holder = some p := (hspec p).1 hpc; subst hsome
    refine ⟨none, fun q => ?_, fun _ h => by simpa [res, stepLock, hpc, hΓ, mkStepEvent, ValidAbortableSeq] using h⟩
    by_cases hqp : q = p
    · subst hqp; have h1 : (res.1.proc q).pc ≠ .cs := by simp [res, stepLock, hpc, hΓ, Function.update]
      simp [h1]
    · rw [hother q hqp]
      have hqcs : (cfg.proc q).pc ≠ .cs := fun h => hqp (Option.some.inj ((hspec q).1 h).symm)
      simp [hqcs]
  | unlockLoop =>
    exact stepLock_abortableOp_keep cfg p rnd holder hspec (by rw [hpc]; decide)
      (by by_cases hi : 0 < (cfg.proc p).i ∧ (cfg.proc p).i - 1 < Γ
          · simp [stepLock, hpc, hi, Function.update]; exact ite_pc_ne_cs _ (by decide) (by decide)
          · simp [stepLock, hpc, hi, Function.update])
      hother (fun _ h => by by_cases hi : 0 < (cfg.proc p).i ∧ (cfg.proc p).i - 1 < Γ <;>
        simpa [stepLock, hpc, hi, mkStepEvent] using h)
  | unlockWriteA =>
    exact stepLock_abortableOp_keep cfg p rnd holder hspec (by rw [hpc]; decide)
      (by simp [stepLock, hpc, Function.update]) hother (fun _ h => by simpa [stepLock, hpc, mkStepEvent] using h)

/-- **Abortable Lock Linearizability:** Whenever mutual exclusion (`csCount ≤ 1`) holds at every
prefix of an execution of `Lock(Γ)` (`0 < Γ`) starting from `initLockCfg n Γ`, the extracted
abortable-lock operation sequence is sequentially valid starting from `none`. -/
theorem abortable_linearizable_of_mutualExclusion {n Γ : Nat} (hΓ : 0 < Γ)
    (tr : List (Fin n × Bool)) (hsafe : MutualExclusionOnTrace (initLockCfg n Γ) tr) :
    ValidAbortableSeq none (traceToAbortableOps (initLockCfg n Γ) tr) := by
  have hgen : ∀ (tr : List (Fin n × Bool)) (cfg : LockCfg n Γ) (holder : Option (Fin n)),
      (∀ q : Fin n, (cfg.proc q).pc = .cs ↔ holder = some q) →
      MutualExclusionOnTrace cfg tr → ValidAbortableSeq holder (traceToAbortableOps cfg tr) := by
    intro tr; induction tr with
    | nil => intro _ _ _ _; trivial
    | cons hd rest ih =>
      intro cfg holder hspec htr; rcases hd with ⟨p, rnd⟩; rcases htr with ⟨_, hrest⟩
      have hsafe' : MutualExclusionSafe (stepLock cfg p rnd).1 := by
        cases rest with | nil => exact hrest | cons _ _ => exact hrest.1
      obtain ⟨holder', hspec', hstep⟩ := stepLock_abortableOp hΓ cfg p rnd holder hspec hsafe'
      exact hstep _ (ih (stepLock cfg p rnd).1 holder' hspec' hrest)
  exact hgen tr (initLockCfg n Γ) none (fun q => by simp [initLockCfg, initProcState]) hsafe

/-! ## Section 2: Potential Function `Φ(C)` (`w = 2`) and `Φ_w(C)` (Equations 4.1–4.3) -/

/-- True iff `st` is poised at split `line 6` or poised in lines 12–14 having entered via `line 6`
(the exact condition giving `α(p) = -1`). -/
def isLine6Wait {n : Nat} (st : ProcState n) : Bool :=
  st.pc == .line6 ||
    (st.fromLine6 && (st.pc == .waitA12 || st.pc == .checkS013 || st.pc == .spinA14))

/-- Generalized process potential `α_w(p)` (Equation 4.1 with base `w`; `w = 2` in the paper). -/
def alphaProcW (w : Int) {n : Nat} (st : ProcState n) : Int :=
  if isLine6Wait st then -1 else w ^ st.i - 1

/-- Standard process potential `α(p)` (`w = 2`, Equation 4.1). -/
def alphaProc {n : Nat} (st : ProcState n) : Int :=
  alphaProcW 2 st

/-- Register potential `β_w(j) = -S_j · w^j` (Equation 4.2 with base `w`). -/
def betaReg (w : Int) {Γ : Nat} (S : Fin Γ → Bool) (j : Fin Γ) : Int :=
  if S j then -(w ^ j.1) else 0

/-- Generalized system potential `Φ_{w_α, w_β}(C)` (Equation 4.3). -/
def phiW (w_alpha w_beta : Int) {n Γ : Nat} (cfg : LockCfg n Γ) : Int :=
  (∑ p : Fin n, alphaProcW w_alpha (cfg.proc p)) +
    (∑ j : Fin Γ, betaReg w_beta cfg.S j) + ((n : Int) - 1)

/-- System potential `Φ(C)` (`w = 2`, Equation 4.3). -/
def phi {n Γ : Nat} (cfg : LockCfg n Γ) : Int :=
  phiW 2 2 cfg

/-- Every process potential `α(p)` is at least `-1`. -/
theorem alphaProc_ge_neg_one {n : Nat} (st : ProcState n) : (-1 : Int) ≤ alphaProc st := by
  unfold alphaProc alphaProcW
  split_ifs
  · exact le_refl _
  · have hp : (1 : Int) ≤ (2 : Int) ^ st.i := one_le_pow₀ (by norm_num)
    linarith

/-- For an active non-line-6 process, `α(p) = 2^{i_p} - 1 ≥ 0`. -/
theorem alphaProc_of_not_line6Wait {n : Nat} {st : ProcState n}
    (h : isLine6Wait st = false) :
    alphaProc st = (2 : Int) ^ st.i - 1 ∧ 0 ≤ alphaProc st := by
  have heq : alphaProc st = (2 : Int) ^ st.i - 1 := by
    simp [alphaProc, alphaProcW, h]
  have hp : (1 : Int) ≤ (2 : Int) ^ st.i := one_le_pow₀ (by norm_num)
  exact ⟨heq, by linarith⟩

/-- In the critical section (`pc = .cs`, `i = Γ`), `α(p) = 2^Γ - 1`. -/
theorem alphaProc_cs {n Γ : Nat} {st : ProcState n} (hpc : st.pc = .cs) (hi : st.i = Γ) :
    alphaProc st = (2 : Int) ^ Γ - 1 := by
  unfold alphaProc alphaProcW isLine6Wait
  simp [hpc, hi]

/-- At the initial configuration `C_0`, `Φ(C_0) = n - 1`. -/
theorem phi_init (n Γ : Nat) : phi (initLockCfg n Γ) = (n : Int) - 1 := by
  unfold phi phiW alphaProcW betaReg initLockCfg initProcState isLine6Wait
  simp

/-! ## Section 3: Tracked State, Inductive Invariants, and Repaired `Lemmas 4, 6, 7, 8` -/

/-- Extended `Lock(Γ)` configuration carrying exact ghost counters for `Lemmas 4–5` and
`Lemmas 11–15` without altering the underlying `LockCfg` operational transitions. -/
structure TrackedState (n Γ : Nat) where
  -- Underlying `Lock(Γ)` machine configuration.
  cfg : LockCfg n Γ
  -- Per-process invoked `lock()` calls.
  pInvoked : Fin n → Nat
  -- Per-process completed `lock()` calls (entries to `cs`).
  pCompleted : Fin n → Nat
  -- Per-process completed `unlock()` calls (`line 22`).
  pUnlocks : Fin n → Nat
  -- Per-process clears of `S_j := 0` in `line 20`.
  pSClears : Fin n → Fin Γ → Nat
  -- Total `line 9` transitions changing `S_j` from `0` to `1`.
  sRises : Fin Γ → Nat
  -- Per-process Case (3a) exits (`line 13` reading `S_0 = 0` from `line 6`).
  case3_13 : Fin n → Nat
  -- Per-process Case (3b) exits (`line 14` reading `A ≠ a` from `line 6`).
  case3_14 : Fin n → Nat
  -- Ghost token tracking whether `S_0` was cleared since `p` entered `i > 0` or `line 6`.
  canExitL13 : Fin n → Bool
  -- Ghost token tracking whether `A` changed since `p` read `A` in `line 12`.
  aFresh : Fin n → Bool
  -- Per-process RMR counts reading `0` from `S_j`.
  readZeroRMR : Fin n → Fin Γ → Nat
  -- Ghost token: `true` iff `p` already read `0` from `S_j` since last `line 20` clear of `S_j`.
  needZeroWrite : Fin n → Fin Γ → Bool
  -- Ghost token: `true` iff `p` already read `A` since last `line 22` write to `A`.
  needAWrite : Fin n → Bool
  -- Ghost flag: `true` iff `p` has executed `line 12` at least once.
  enteredWaitA12 : Fin n → Bool
  -- Per-process count of `line 13` reads of `S_0 = 1`.
  readOne13 : Fin n → Nat
  -- Per-process count of `line 5` reads of `S_{i_p} = 1` (`Y_p`).
  readOne5 : Fin n → Nat
  -- Per-process count of `line 9` writes when `S_{i_p} = 1` (`Z_{1,p}`).
  writeOne9 : Fin n → Nat
  -- Per-process count of `line 5` RMRs reading `0` at `i_p > 0` (`X_{p,5}^{(c)}`).
  readZero5PosRMR : Fin n → Nat
  -- Per-process RMR count for line 5.
  rmr5 : Fin n → Nat
  -- Per-process RMR count for line 9.
  rmr9 : Fin n → Nat
  -- Per-process RMR count for line 12.
  rmr12 : Fin n → Nat
  -- Per-process RMR count for line 13.
  rmr13 : Fin n → Nat
  -- Per-process RMR count for line 14.
  rmr14 : Fin n → Nat
  -- Per-process RMR count for line 20.
  rmr20 : Fin n → Nat
  -- Per-process RMR count for line 22.
  rmr22 : Fin n → Nat

/-- Initial tracked state for `n` processes and `Γ` ladder registers. -/
def initTrackedState (n Γ : Nat) : TrackedState n Γ where
  cfg := initLockCfg n Γ
  pInvoked := fun _ => 0
  pCompleted := fun _ => 0
  pUnlocks := fun _ => 0
  pSClears := fun _ _ => 0
  sRises := fun _ => 0
  case3_13 := fun _ => 0
  case3_14 := fun _ => 0
  canExitL13 := fun _ => false
  aFresh := fun _ => false
  readZeroRMR := fun _ _ => 0
  needZeroWrite := fun _ _ => false
  needAWrite := fun _ => false
  enteredWaitA12 := fun _ => false
  readOne13 := fun _ => 0
  readOne5 := fun _ => 0
  writeOne9 := fun _ => 0
  readZero5PosRMR := fun _ => 0
  rmr5 := fun _ => 0
  rmr9 := fun _ => 0
  rmr12 := fun _ => 0
  rmr13 := fun _ => 0
  rmr14 := fun _ => 0
  rmr20 := fun _ => 0
  rmr22 := fun _ => 0

/-- Total invoked `lock()` calls across all processes. -/
def TrackedState.invokedLocks {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ p : Fin n, st.pInvoked p

/-- Total completed `lock()` calls across all processes. -/
def TrackedState.completedLocks {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ p : Fin n, st.pCompleted p

/-- Total completed `unlock()` calls across all processes. -/
def TrackedState.completedUnlocks {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ p : Fin n, st.pUnlocks p

/-- Total clears of register `S_j` in `line 20`. -/
def TrackedState.sClears {n Γ : Nat} (st : TrackedState n Γ) (j : Fin Γ) : Nat := ∑ p : Fin n, st.pSClears p j

/-- Total Case (3) exits of process `p`. -/
def TrackedState.case3Count {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) : Nat := st.case3_13 p + st.case3_14 p

/-- Total Case (3) exits across all processes. -/
def TrackedState.case3Total {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ p : Fin n, st.case3Count p

/-- Total `Z_0` writes (overwriting `0` with `1` in `line 9`). -/
def TrackedState.writeZero9 {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ j : Fin Γ, st.sRises j

/-- Total `Z_1` writes (overwriting `1` with `1` in `line 9`). -/
def TrackedState.writeOne9Total {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ p : Fin n, st.writeOne9 p

/-- Total RMRs across all processes and all shared-memory lines. -/
def TrackedState.totalRMR {n Γ : Nat} (st : TrackedState n Γ) : Nat :=
  ∑ p : Fin n, (st.rmr5 p + st.rmr9 p + st.rmr12 p + st.rmr13 p +
    st.rmr14 p + st.rmr20 p + st.rmr22 p)

-- Helper to increment a single entry of a `Fin n → Nat` table.
private def incFin {n : Nat} (f : Fin n → Nat) (p : Fin n) (d : Nat := 1) : Fin n → Nat :=
  fun q => if q = p then f q + d else f q

/-- Execute one atomic step of `p` with coin `rnd` on `TrackedState n Γ`, preserving the exact
underlying `stepLock` state transition. -/
def stepTracked {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) (rnd : Bool) :
    TrackedState n Γ :=
  let res := stepLock st.cfg p rnd
  let cfg' := res.1
  let ev := res.2
  let sp := st.cfg.proc p
  let rmrN := if ev.rmr then 1 else 0
  let pInv' := if ev.lockInvoked then incFin st.pInvoked p else st.pInvoked
  let pComp' := if ev.lockCompleted then incFin st.pCompleted p else st.pCompleted
  let pUnl' := if ev.unlockCompleted then incFin st.pUnlocks p else st.pUnlocks
  let pSClears' := match sp.pc with
    | .unlockLoop =>
      if hi : 0 < sp.i ∧ sp.i - 1 < Γ then
        let j : Fin Γ := ⟨sp.i - 1, hi.2⟩
        fun q k => if q = p ∧ k = j then st.pSClears q k + 1 else st.pSClears q k
      else st.pSClears
    | _ => st.pSClears
  let sRises' := if ev.writeOnZero9 then
      match sp.pc with
      | .chooseRnd =>
        if hi : sp.i < Γ then incFin st.sRises ⟨sp.i, hi⟩ else st.sRises
      | _ => st.sRises
    else st.sRises
  let c313' := if ev.line == .l13_readS0 && ev.case3Exit then incFin st.case3_13 p else st.case3_13
  let c314' := if ev.line == .l14_spinA && ev.case3Exit then incFin st.case3_14 p else st.case3_14
  let canL13' :=
    if ev.s0Cleared then fun _ => true
    else if (sp.pc == .chooseRnd && sp.i == 0 && (rnd || ev.readOneS5)) ||
        (ev.line == .l13_readS0 && ev.case3Exit) then
      fun q => if q = p then false else st.canExitL13 q
    else st.canExitL13
  let aFresh' :=
    if ev.aWritten then fun _ => true
    else if ev.line == .l12_readA || (ev.line == .l14_spinA && ev.case3Exit) then
      fun q => if q = p then false else st.aFresh q
    else st.aFresh
  let rzRMR' := match ev.readZeroS_RMR with
    | some j => fun q k => if q = p ∧ k = j then st.readZeroRMR q k + 1 else st.readZeroRMR q k
    | none => st.readZeroRMR
  let needZW' := match sp.pc with
    | .unlockLoop =>
      if hi : 0 < sp.i ∧ sp.i - 1 < Γ then
        let j : Fin Γ := ⟨sp.i - 1, hi.2⟩
        fun q k => if k = j then false else st.needZeroWrite q k
      else st.needZeroWrite
    | .chooseRnd =>
      if hi : sp.i < Γ then
        if !rnd && !st.cfg.S ⟨sp.i, hi⟩ then
          let j : Fin Γ := ⟨sp.i, hi⟩
          fun q k => if q = p ∧ k = j then true else st.needZeroWrite q k
        else st.needZeroWrite
      else st.needZeroWrite
    | .checkS013 =>
      if hΓ : 0 < Γ then
        if !st.cfg.S ⟨0, hΓ⟩ then
          let j0 : Fin Γ := ⟨0, hΓ⟩
          fun q k => if q = p ∧ k = j0 then true else st.needZeroWrite q k
        else st.needZeroWrite
      else st.needZeroWrite
    | _ => st.needZeroWrite
  let needAW' :=
    if ev.aWritten then fun _ => false
    else if ev.line == .l12_readA || ev.line == .l14_spinA then
      fun q => if q = p then true else st.needAWrite q
    else st.needAWrite
  let ent12' := if ev.line == .l12_readA then fun q => if q = p then true else st.enteredWaitA12 q
    else st.enteredWaitA12
  let r1_13' := match sp.pc with
    | .checkS013 =>
      if hΓ : 0 < Γ then
        if st.cfg.S ⟨0, hΓ⟩ then incFin st.readOne13 p else st.readOne13
      else st.readOne13
    | _ => st.readOne13
  let r1_5' := if ev.readOneS5 then incFin st.readOne5 p else st.readOne5
  let w1_9' := if ev.writeOnOne9 then incFin st.writeOne9 p else st.writeOne9
  let rz5pos' := if ev.readZeroS5Pos_RMR then incFin st.readZero5PosRMR p else st.readZero5PosRMR
  let rmr5' := if ev.line == .l3_readS0HitOrMiss || ev.line == .l5_readS1 then
      incFin st.rmr5 p rmrN else st.rmr5
  let rmr9' := if ev.line == .l9_writeS1 then incFin st.rmr9 p rmrN else st.rmr9
  let rmr12' := if ev.line == .l12_readA then incFin st.rmr12 p rmrN else st.rmr12
  let rmr13' := if ev.line == .l13_readS0 then incFin st.rmr13 p rmrN else st.rmr13
  let rmr14' := if ev.line == .l14_spinA then incFin st.rmr14 p rmrN else st.rmr14
  let rmr20' := if ev.line == .l20_clearS then incFin st.rmr20 p rmrN else st.rmr20
  let rmr22' := if ev.line == .l22_writeA then incFin st.rmr22 p rmrN else st.rmr22
  { cfg := cfg'
    pInvoked := pInv'
    pCompleted := pComp'
    pUnlocks := pUnl'
    pSClears := pSClears'
    sRises := sRises'
    case3_13 := c313'
    case3_14 := c314'
    canExitL13 := canL13'
    aFresh := aFresh'
    readZeroRMR := rzRMR'
    needZeroWrite := needZW'
    needAWrite := needAW'
    enteredWaitA12 := ent12'
    readOne13 := r1_13'
    readOne5 := r1_5'
    writeOne9 := w1_9'
    readZero5PosRMR := rz5pos'
    rmr5 := rmr5'
    rmr9 := rmr9'
    rmr12 := rmr12'
    rmr13 := rmr13'
    rmr14 := rmr14'
    rmr20 := rmr20'
    rmr22 := rmr22' }

/-- Run a finite list of `(p, rnd)` steps on `TrackedState n Γ`. -/
def runTrackedList {n Γ : Nat} :
    TrackedState n Γ → List (Fin n × Bool) → TrackedState n Γ
  | st, [] => st
  | st, (p, rnd) :: rest => runTrackedList (stepTracked st p rnd) rest

/-- `(runTrackedList (initTrackedState n Γ) tr).cfg` equals `execLockCfg tr` identically. -/
theorem runTrackedList_cfg_eq {n Γ : Nat} (st : TrackedState n Γ) (tr : List (Fin n × Bool)) :
    (runTrackedList st tr).cfg = (runLockList st.cfg tr).1 := by
  induction tr generalizing st with
  | nil => rfl
  | cons hd rest ih => exact ih (stepTracked st hd.1 hd.2)

/-- Per-process local-variable and program-counter invariant. -/
def ProcInv {n Γ : Nat} (st : TrackedState n Γ) : Prop :=
  ∀ p : Fin n,
    let sp := st.cfg.proc p
    (sp.pc = .remainder → sp.i = 0 ∧ sp.fromLine6 = false) ∧
    (sp.pc = .chooseRnd → sp.i < Γ ∧ sp.fromLine6 = false) ∧
    (sp.pc = .line6 → sp.i < Γ ∧ sp.fromLine6 = true) ∧
    (sp.pc = .waitA12 → 0 < Γ ∧ sp.i = 0) ∧
    (sp.pc = .checkS013 → 0 < Γ ∧ sp.i = 0 ∧ st.enteredWaitA12 p = true ∧
      (st.aFresh p = false → sp.aLocal = st.cfg.A) ∧
      (st.needAWrite p = true → sp.aLocal = st.cfg.A)) ∧
    (sp.pc = .spinA14 → 0 < Γ ∧ sp.i = 0 ∧ st.enteredWaitA12 p = true ∧
      (st.aFresh p = false → sp.aLocal = st.cfg.A) ∧
      (st.needAWrite p = true → sp.aLocal = st.cfg.A)) ∧
    (sp.pc = .cs → sp.i = Γ ∧ sp.fromLine6 = false) ∧
    (sp.pc = .unlockLoop → 0 < sp.i ∧ sp.i ≤ Γ ∧ sp.fromLine6 = false) ∧
    (sp.pc = .unlockWriteA → sp.i = 0 ∧ sp.fromLine6 = false)

/-- Monotone sequence-number invariant preventing ABA on `A`. -/
def AValInv {n Γ : Nat} (st : TrackedState n Γ) : Prop :=
  ((st.cfg.A.owner = none ∧ st.cfg.A.seq = 0) ∨
    ∃ q : Fin n, st.cfg.A.owner = some q ∧ 1 ≤ st.cfg.A.seq ∧
      st.cfg.A.seq ≤ (st.cfg.proc q).seq) ∧
  (∀ p : Fin n,
    ((st.cfg.proc p).aLocal.owner = none ∧ (st.cfg.proc p).aLocal.seq = 0) ∨
    ∃ q : Fin n, (st.cfg.proc p).aLocal.owner = some q ∧ 1 ≤ (st.cfg.proc p).aLocal.seq ∧
      (st.cfg.proc p).aLocal.seq ≤ (st.cfg.proc q).seq)

/-- Writer-persistence invariant (`repaired Lemma 6`) and active-process existence. -/
def WriterPersistInv {n Γ : Nat} (st : TrackedState n Γ) : Prop :=
  (∀ j : Fin Γ, st.cfg.S j = true →
    ∃ q : Fin n, isLine6Wait (st.cfg.proc q) = false ∧ j.1 + 1 ≤ (st.cfg.proc q).i) ∧
  (1 ≤ n → ∃ q : Fin n, isLine6Wait (st.cfg.proc q) = false)

/-- Ghost-token invariants for Case (3) exit bounds (`Lemma 4` & `Lemma 5`). -/
def Case3BoundInv {n Γ : Nat} (st : TrackedState n Γ) : Prop :=
  (∀ p : Fin n,
    let sp := st.cfg.proc p
    ((sp.pc = .chooseRnd ∧ 0 < sp.i) ∨ sp.pc = .line6 ∨
      (sp.pc = .waitA12 ∧ sp.fromLine6 = true) ∨
      (sp.pc = .checkS013 ∧ sp.fromLine6 = true)) →
    st.canExitL13 p = false →
    ∃ hΓ : 0 < Γ, st.cfg.S ⟨0, hΓ⟩ = true) ∧
  (∀ p : Fin n,
    st.case3_13 p + (if st.canExitL13 p then 1 else 0) ≤
      (if hΓ : 0 < Γ then st.sClears ⟨0, hΓ⟩ else 0)) ∧
  (∀ p : Fin n,
    st.case3_14 p + (if st.aFresh p then 1 else 0) ≤ st.completedUnlocks)

/-- Exact per-process lock/unlock phase accounting invariant. -/
def LockAccountingInv {n Γ : Nat} (st : TrackedState n Γ) : Prop :=
  ∀ p : Fin n,
    let sp := st.cfg.proc p
    (st.pCompleted p + (if sp.pc = .chooseRnd ∨ sp.pc = .line6 ∨ sp.pc = .waitA12 ∨
      sp.pc = .checkS013 ∨ sp.pc = .spinA14 then 1 else 0) = st.pInvoked p) ∧
    (st.pUnlocks p + (if sp.pc = .cs ∨ sp.pc = .unlockLoop ∨ sp.pc = .unlockWriteA
      then 1 else 0) = st.pCompleted p) ∧
    (∀ j : Fin Γ, st.pSClears p j +
      (if sp.pc = .cs ∨ (sp.pc = .unlockLoop ∧ j.1 < sp.i) then 1 else 0) = st.pCompleted p)

/-- Zero-read cache invariant (`Lemma 12`). -/
def ZeroReadInv {n Γ : Nat} (st : TrackedState n Γ) : Prop :=
  ∀ (p : Fin n) (j : Fin Γ),
    (st.needZeroWrite p j = true → st.cfg.cacheValid p (.sReg j) = true ∨ st.cfg.S j = true) ∧
    st.readZeroRMR p j ≤ (if st.needZeroWrite p j then 1 else 0) + st.sClears j

/-- Auxiliary register `A` cache & line-13 invariant (`Lemma 13`). -/
def ARmrInv {n Γ : Nat} (st : TrackedState n Γ) : Prop :=
  ∀ p : Fin n,
    st.needAWrite p = st.cfg.cacheValid p .aReg ∧
    (st.enteredWaitA12 p = false → st.cfg.cacheValid p .aReg = false) ∧
    (st.enteredWaitA12 p = true → 1 ≤ st.rmr12 p) ∧
    (st.rmr12 p + st.rmr14 p ≤ (if st.needAWrite p then 1 else 0) + st.completedUnlocks) ∧
    (st.readOne13 p ≤ (if (st.cfg.proc p).pc = .spinA14 then 1 else 0) + st.rmr14 p) ∧
    (st.rmr13 p ≤ (if hΓ : 0 < Γ then st.readZeroRMR p ⟨0, hΓ⟩ else 0) + st.readOne13 p)

/-- Line-5 `read 1` (`Y_p`), `S_j` rise (`Z_0`), and line-20/22 RMR accounting (`Lemmas 11, 14, 15`). -/
def RmrAccountingInv {n Γ : Nat} (st : TrackedState n Γ) : Prop :=
  (∀ p : Fin n,
    st.readOne5 p = st.case3Count p + (if isLine6Wait (st.cfg.proc p) then 1 else 0)) ∧
  (∀ j : Fin Γ, st.sRises j ≤ (if st.cfg.S j then 1 else 0) + st.sClears j) ∧
  (∀ p : Fin n, st.rmr20 p = ∑ j : Fin Γ, st.pSClears p j) ∧
  (∀ p : Fin n, st.rmr22 p = st.pUnlocks p) ∧
  (st.invokedLocks = 0 → st.totalRMR = 0 ∧ st.writeZero9 = 0 ∧ st.writeOne9Total = 0)

/-- Complete structural and quantitative invariant of `TrackedState n Γ`. -/
structure TrackedInv {n Γ : Nat} (st : TrackedState n Γ) : Prop where
  -- Per-process local-variable and PC well-formedness.
  proc_inv : ProcInv st
  -- Sequence-number monotonicity invariant preventing ABA on `A`.
  aVal_inv : AValInv st
  -- Writer persistence and active-process existence.
  writer_inv : WriterPersistInv st
  -- Ghost-token bounds for Case (3) exits.
  case3_inv : Case3BoundInv st
  -- Exact per-process lock/unlock phase accounting.
  lock_inv : LockAccountingInv st
  -- Zero-read cache invariant (`Lemma 12`).
  zero_read_inv : ZeroReadInv st
  -- Auxiliary register `A` cache & line-13 invariant (`Lemma 13`).
  a_rmr_inv : ARmrInv st
  -- Line-5 `read 1`, `S_j` rise, and line-20/22 RMR accounting.
  rmr_inv : RmrAccountingInv st

/-- The initial tracked state satisfies `TrackedInv`. -/
theorem initTrackedState_inv (n Γ : Nat) : TrackedInv (initTrackedState n Γ) := by
  refine
    { proc_inv := fun p => by simp [initTrackedState, initLockCfg, initProcState]
      aVal_inv := ⟨Or.inl ⟨rfl, rfl⟩, fun p => Or.inl ⟨rfl, rfl⟩⟩
      writer_inv := ⟨fun j hj => by simp [initTrackedState, initLockCfg] at hj,
        fun hn => ⟨⟨0, hn⟩, by simp [initTrackedState, initLockCfg, initProcState, isLine6Wait]⟩⟩
      case3_inv := ⟨fun p hp _ => by simp [initTrackedState, initLockCfg, initProcState] at hp,
        fun p => by simp [initTrackedState],
        fun p => by simp [initTrackedState]⟩
      lock_inv := fun p => by simp [initTrackedState, initLockCfg, initProcState]
      zero_read_inv := fun p j => by simp [initTrackedState, initLockCfg]
      a_rmr_inv := fun p => by simp [initTrackedState, initLockCfg]
      rmr_inv := ⟨fun p => by
          simp [initTrackedState, initLockCfg, initProcState, isLine6Wait,
            TrackedState.case3Count],
        fun j => by simp [initTrackedState, initLockCfg],
        fun p => by simp [initTrackedState],
        fun p => by simp [initTrackedState],
        fun _ => by
          simp [initTrackedState, TrackedState.totalRMR, TrackedState.writeZero9,
            TrackedState.writeOne9Total]⟩ }

-- Helper: `incFin` sum over `Fin n`.
private theorem sum_incFin {n : Nat} (f : Fin n → Nat) (p : Fin n) (d : Nat) :
    ∑ q : Fin n, incFin f p d q = (∑ q : Fin n, f q) + d := by
  unfold incFin
  have hsplit : (∑ q : Fin n, if q = p then f q + d else f q) =
      (∑ q : Fin n, f q) + ∑ q : Fin n, if q = p then d else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> omega
  rw [hsplit]
  simp

-- Helper: summing `pSClears` after `unlockLoop` clear on `j₀`.
private theorem sClears_step_unlockLoop {n Γ : Nat} (st : TrackedState n Γ)
    (p : Fin n) (hhi : 0 < (st.cfg.proc p).i ∧ (st.cfg.proc p).i - 1 < Γ) (k : Fin Γ) :
    (∑ q : Fin n, if q = p ∧ k = ⟨(st.cfg.proc p).i - 1, hhi.2⟩ then
      st.pSClears q k + 1 else st.pSClears q k) =
      st.sClears k + (if k = ⟨(st.cfg.proc p).i - 1, hhi.2⟩ then 1 else 0) := by
  unfold TrackedState.sClears
  by_cases hk : k = ⟨(st.cfg.proc p).i - 1, hhi.2⟩
  · subst hk
    simp only [and_true, ↓reduceIte]
    simpa [incFin] using sum_incFin (fun q => st.pSClears q _) p 1
  · simp [hk]

-- Helper: `BEq` on `LockLine` reduces to `decide`.
private theorem beq_lockLine (a b : LockLine) : (a == b) = decide (a = b) := rfl

-- Helper: `BEq` on `LockPC` reduces to `decide`.
private theorem beq_lockPC (a b : LockPC) : (a == b) = decide (a = b) := rfl

/-- Exact `stepTracked` transition when `pc = .remainder` and `0 < Γ`. -/
theorem stepTracked_remainder_pos {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .remainder) (hΓ : 0 < Γ) :
    stepTracked st p rnd =
      { st with
        cfg := { st.cfg with
          proc := Function.update st.cfg.proc p
            ⟨.chooseRnd, 0, false, (st.cfg.proc p).aLocal, (st.cfg.proc p).seq⟩ }
        pInvoked := incFin st.pInvoked p } := by
  simp [stepTracked, stepLock, hpc, hΓ, mkStepEvent, beq_lockLine, beq_lockPC]

/-- Exact `stepTracked` transition when `pc = .remainder` and `Γ = 0`. -/
theorem stepTracked_remainder_zero {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .remainder) (hΓ : ¬ (0 < Γ)) :
    stepTracked st p rnd =
      { st with
        cfg := { st.cfg with
          proc := Function.update st.cfg.proc p
            ⟨.cs, 0, false, (st.cfg.proc p).aLocal, (st.cfg.proc p).seq⟩ }
        pInvoked := incFin st.pInvoked p
        pCompleted := incFin st.pCompleted p } := by
  simp [stepTracked, stepLock, hpc, hΓ, mkStepEvent, beq_lockLine, beq_lockPC]

/-- Exact `stepTracked` transition when `pc = .chooseRnd`, `i < Γ`, and `rnd = true`. -/
theorem stepTracked_chooseRnd_true {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n)
    (hpc : (st.cfg.proc p).pc = .chooseRnd) (hi : (st.cfg.proc p).i < Γ) :
    let sp := st.cfg.proc p
    let j : Fin Γ := ⟨sp.i, hi⟩
    let nextPC : LockPC := if sp.i + 1 = Γ then .cs else .chooseRnd
    stepTracked st p true =
      { st with
        cfg :=
          { st.cfg with
            S := Function.update st.cfg.S j true
            proc := Function.update st.cfg.proc p ⟨nextPC, sp.i + 1, false, sp.aLocal, sp.seq⟩
            cacheValid := ccWrite st.cfg.cacheValid (.sReg j) }
        pCompleted := if sp.i + 1 = Γ then incFin st.pCompleted p else st.pCompleted
        sRises := if !(st.cfg.S j) then incFin st.sRises j else st.sRises
        canExitL13 :=
          if sp.i = 0 then (fun q => if q = p then false else st.canExitL13 q) else st.canExitL13
        writeOne9 := if st.cfg.S j then incFin st.writeOne9 p else st.writeOne9
        rmr9 := incFin st.rmr9 p } := by
  simp only [stepTracked, stepLock, hpc, hi, ↓reduceDIte, ↓reduceIte, mkStepEvent, beq_lockLine,
    beq_lockPC, decide_eq_true_eq, Bool.false_eq_true]
  by_cases htop : (st.cfg.proc p).i + 1 = Γ <;> by_cases hS : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩ <;>
    by_cases hi0 : (st.cfg.proc p).i = 0 <;> simp [htop, hS, hi0]

/-- Exact `stepTracked` transition when `pc = .chooseRnd`, `i < Γ`, `rnd = false`, and `S_i = true`. -/
theorem stepTracked_chooseRnd_false_one {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n)
    (hpc : (st.cfg.proc p).pc = .chooseRnd) (hi : (st.cfg.proc p).i < Γ)
    (hS : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩ = true) :
    let sp := st.cfg.proc p
    let j : Fin Γ := ⟨sp.i, hi⟩
    let rpair := ccRead st.cfg.cacheValid p (.sReg j)
    let rmrN := if rpair.2 then 1 else 0
    stepTracked st p false =
      { st with
        cfg :=
          { st.cfg with
            proc := Function.update st.cfg.proc p ⟨.line6, sp.i, true, sp.aLocal, sp.seq⟩
            cacheValid := rpair.1 }
        canExitL13 :=
          if sp.i = 0 then (fun q => if q = p then false else st.canExitL13 q) else st.canExitL13
        readOne5 := incFin st.readOne5 p
        rmr5 := incFin st.rmr5 p rmrN } := by
  simp only [stepTracked, stepLock, hpc, hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hS,
    mkStepEvent, beq_lockLine, beq_lockPC]
  by_cases hcv : st.cfg.cacheValid p (.sReg ⟨(st.cfg.proc p).i, hi⟩)
  · simp only [ccRead, hcv, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    by_cases hi0 : (st.cfg.proc p).i = 0 <;> simp [hi0]
  · simp only [ccRead, hcv, Bool.not_false, ↓reduceIte]
    by_cases hi0 : (st.cfg.proc p).i = 0 <;> simp [hi0]

/-- Exact `stepTracked` transition when `pc = .chooseRnd`, `i < Γ`, `rnd = false`, and `S_i = false`. -/
theorem stepTracked_chooseRnd_false_zero {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n)
    (hpc : (st.cfg.proc p).pc = .chooseRnd) (hi : (st.cfg.proc p).i < Γ)
    (hS : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩ = false) :
    let sp := st.cfg.proc p
    let j : Fin Γ := ⟨sp.i, hi⟩
    let rpair := ccRead st.cfg.cacheValid p (.sReg j)
    let rmrN := if rpair.2 then 1 else 0
    let nextPC : LockPC := if sp.i = 0 then .waitA12 else .chooseRnd
    stepTracked st p false =
      { st with
        cfg :=
          { st.cfg with
            proc := Function.update st.cfg.proc p ⟨nextPC, sp.i, false, sp.aLocal, sp.seq⟩
            cacheValid := rpair.1 }
        readZeroRMR :=
          if rpair.2 then fun q k => if q = p ∧ k = j then st.readZeroRMR q k + 1 else st.readZeroRMR q k
          else st.readZeroRMR
        needZeroWrite := fun q k => if q = p ∧ k = j then true else st.needZeroWrite q k
        readZero5PosRMR :=
          if rpair.2 && decide (0 < sp.i) then incFin st.readZero5PosRMR p else st.readZero5PosRMR
        rmr5 := incFin st.rmr5 p rmrN } := by
  simp only [stepTracked, stepLock, hpc, hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hS,
    mkStepEvent, beq_lockLine, beq_lockPC]
  by_cases hcv : st.cfg.cacheValid p (.sReg ⟨(st.cfg.proc p).i, hi⟩)
  · simp only [ccRead, hcv, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    by_cases hi0 : (st.cfg.proc p).i = 0 <;> simp [hi0]
  · simp only [ccRead, hcv, Bool.not_false, ↓reduceIte]
    by_cases hi0 : (st.cfg.proc p).i = 0 <;> simp [hi0]

/-- Exact `stepTracked` transition when `pc = .line6`. -/
theorem stepTracked_line6 {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .line6) :
    let sp := st.cfg.proc p
    stepTracked st p rnd =
      { st with
        cfg :=
          { st.cfg with
            proc := Function.update st.cfg.proc p ⟨.waitA12, 0, true, sp.aLocal, sp.seq⟩ } } := by
  simp [stepTracked, stepLock, hpc, mkStepEvent, beq_lockLine, beq_lockPC]

/-- Exact `stepTracked` transition when `pc = .waitA12`. -/
theorem stepTracked_waitA12 {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .waitA12) :
    let sp := st.cfg.proc p
    let rpair := ccRead st.cfg.cacheValid p .aReg
    let rmrN := if rpair.2 then 1 else 0
    stepTracked st p rnd =
      { st with
        cfg :=
          { st.cfg with
            proc := Function.update st.cfg.proc p ⟨.checkS013, 0, sp.fromLine6, st.cfg.A, sp.seq⟩
            cacheValid := rpair.1 }
        aFresh := fun q => if q = p then false else st.aFresh q
        needAWrite := fun q => if q = p then true else st.needAWrite q
        enteredWaitA12 := fun q => if q = p then true else st.enteredWaitA12 q
        rmr12 := incFin st.rmr12 p rmrN } := by
  simp only [stepTracked, stepLock, hpc, mkStepEvent, beq_lockLine, beq_lockPC]
  by_cases hcv : st.cfg.cacheValid p .aReg <;> simp [ccRead, hcv]

/-- Exact `stepTracked` transition when `pc = .checkS013`, `0 < Γ`, and `S_0 = true`. -/
theorem stepTracked_checkS013_true {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .checkS013) (hΓ : 0 < Γ) (hS : st.cfg.S ⟨0, hΓ⟩ = true) :
    let sp := st.cfg.proc p
    let reg : LockReg Γ := .sReg ⟨0, hΓ⟩
    let rpair := ccRead st.cfg.cacheValid p reg
    let rmrN := if rpair.2 then 1 else 0
    stepTracked st p rnd =
      { st with
        cfg :=
          { st.cfg with
            proc := Function.update st.cfg.proc p ⟨.spinA14, 0, sp.fromLine6, sp.aLocal, sp.seq⟩
            cacheValid := rpair.1 }
        readOne13 := incFin st.readOne13 p
        rmr13 := incFin st.rmr13 p rmrN } := by
  simp only [stepTracked, stepLock, hpc, hΓ, ↓reduceDIte, hS, ↓reduceIte, mkStepEvent,
    beq_lockLine, beq_lockPC]
  by_cases hcv : st.cfg.cacheValid p (.sReg ⟨0, hΓ⟩) <;> simp [ccRead, hcv]

/-- Exact `stepTracked` transition when `pc = .checkS013`, `0 < Γ`, and `S_0 = false`. -/
theorem stepTracked_checkS013_false {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .checkS013) (hΓ : 0 < Γ) (hS : st.cfg.S ⟨0, hΓ⟩ = false) :
    let sp := st.cfg.proc p
    let j0 : Fin Γ := ⟨0, hΓ⟩
    let rpair := ccRead st.cfg.cacheValid p (.sReg j0)
    let rmrN := if rpair.2 then 1 else 0
    stepTracked st p rnd =
      { st with
        cfg :=
          { st.cfg with
            proc := Function.update st.cfg.proc p ⟨.chooseRnd, 0, false, sp.aLocal, sp.seq⟩
            cacheValid := rpair.1 }
        case3_13 := if sp.fromLine6 then incFin st.case3_13 p else st.case3_13
        canExitL13 :=
          if sp.fromLine6 then (fun q => if q = p then false else st.canExitL13 q)
          else st.canExitL13
        readZeroRMR :=
          if rpair.2 then fun q k => if q = p ∧ k = j0 then st.readZeroRMR q k + 1 else st.readZeroRMR q k
          else st.readZeroRMR
        needZeroWrite := fun q k => if q = p ∧ k = j0 then true else st.needZeroWrite q k
        rmr13 := incFin st.rmr13 p rmrN } := by
  simp only [stepTracked, stepLock, hpc, hΓ, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hS,
    mkStepEvent, beq_lockLine, beq_lockPC]
  by_cases hfl : (st.cfg.proc p).fromLine6 <;>
    by_cases hcv : st.cfg.cacheValid p (.sReg ⟨0, hΓ⟩) <;>
    simp [ccRead, hfl, hcv]

/-- Exact `stepTracked` transition when `pc = .spinA14` and `A = aLocal`. -/
theorem stepTracked_spinA14_eq {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .spinA14) (hA : st.cfg.A = (st.cfg.proc p).aLocal) :
    let rpair := ccRead st.cfg.cacheValid p .aReg
    let rmrN := if rpair.2 then 1 else 0
    stepTracked st p rnd =
      { st with
        cfg := { st.cfg with cacheValid := rpair.1 }
        needAWrite := fun q => if q = p then true else st.needAWrite q
        rmr14 := incFin st.rmr14 p rmrN } := by
  simp only [stepTracked, stepLock, hpc, hA, ↓reduceIte, mkStepEvent, beq_lockLine, beq_lockPC]
  by_cases hcv : st.cfg.cacheValid p .aReg <;> simp [ccRead, hcv]

/-- Exact `stepTracked` transition when `pc = .spinA14` and `A ≠ aLocal`. -/
theorem stepTracked_spinA14_ne {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .spinA14) (hA : st.cfg.A ≠ (st.cfg.proc p).aLocal) :
    let sp := st.cfg.proc p
    let rpair := ccRead st.cfg.cacheValid p .aReg
    let rmrN := if rpair.2 then 1 else 0
    stepTracked st p rnd =
      { st with
        cfg :=
          { st.cfg with
            proc := Function.update st.cfg.proc p ⟨.chooseRnd, 0, false, sp.aLocal, sp.seq⟩
            cacheValid := rpair.1 }
        case3_14 := if sp.fromLine6 then incFin st.case3_14 p else st.case3_14
        aFresh :=
          if sp.fromLine6 then (fun q => if q = p then false else st.aFresh q) else st.aFresh
        needAWrite := fun q => if q = p then true else st.needAWrite q
        rmr14 := incFin st.rmr14 p rmrN } := by
  simp only [stepTracked, stepLock, hpc, hA, ↓reduceIte, mkStepEvent, beq_lockLine, beq_lockPC]
  by_cases hfl : (st.cfg.proc p).fromLine6 <;>
    by_cases hcv : st.cfg.cacheValid p .aReg <;>
    simp [ccRead, hfl, hcv]

/-- Exact `stepTracked` transition when `pc = .cs`. -/
theorem stepTracked_cs {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .cs) :
    let sp := st.cfg.proc p
    let nextPC : LockPC := if 0 < Γ then .unlockLoop else .unlockWriteA
    stepTracked st p rnd =
      { st with
        cfg :=
          { st.cfg with
            proc := Function.update st.cfg.proc p ⟨nextPC, Γ, false, sp.aLocal, sp.seq⟩ } } := by
  simp [stepTracked, stepLock, hpc, mkStepEvent, beq_lockLine, beq_lockPC]

/-- Exact `stepTracked` transition when `pc = .unlockLoop` with `0 < i` and `i - 1 < Γ`. -/
theorem stepTracked_unlockLoop {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .unlockLoop)
    (hhi : 0 < (st.cfg.proc p).i ∧ (st.cfg.proc p).i - 1 < Γ) :
    let sp := st.cfg.proc p
    let j : Fin Γ := ⟨sp.i - 1, hhi.2⟩
    let nextPC : LockPC := if sp.i - 1 = 0 then .unlockWriteA else .unlockLoop
    stepTracked st p rnd =
      { st with
        cfg :=
          { st.cfg with
            S := Function.update st.cfg.S j false
            proc := Function.update st.cfg.proc p ⟨nextPC, sp.i - 1, false, sp.aLocal, sp.seq⟩
            cacheValid := ccWrite st.cfg.cacheValid (.sReg j) }
        pSClears := fun q k => if q = p ∧ k = j then st.pSClears q k + 1 else st.pSClears q k
        canExitL13 := if sp.i - 1 = 0 then (fun _ => true) else st.canExitL13
        needZeroWrite := fun q k => if k = j then false else st.needZeroWrite q k
        rmr20 := incFin st.rmr20 p } := by
  simp only [stepTracked, stepLock, hpc, hhi, mkStepEvent, beq_lockLine, beq_lockPC]
  by_cases hi1 : (st.cfg.proc p).i - 1 = 0 <;> simp [hi1]

/-- Exact `stepTracked` transition when `pc = .unlockWriteA`. -/
theorem stepTracked_unlockWriteA {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .unlockWriteA) :
    let sp := st.cfg.proc p
    let newA : AVal n := ⟨some p, sp.seq + 1⟩
    stepTracked st p rnd =
      { st with
        cfg :=
          { st.cfg with
            A := newA
            proc := Function.update st.cfg.proc p ⟨.remainder, 0, false, sp.aLocal, sp.seq + 1⟩
            cacheValid := ccWrite st.cfg.cacheValid .aReg }
        pUnlocks := incFin st.pUnlocks p
        aFresh := fun _ => true
        needAWrite := fun _ => false
        rmr22 := incFin st.rmr22 p } := by
  simp [stepTracked, stepLock, hpc, mkStepEvent, beq_lockLine, beq_lockPC]

-- Helper: `AValInv` preserved when `A`, `aLocal`, and `seq` are unchanged.
private theorem aValInv_of_same_A_local {n Γ : Nat} {st st' : TrackedState n Γ}
    (hinv : TrackedInv st) (hA : st'.cfg.A = st.cfg.A)
    (hloc : ∀ q : Fin n, (st'.cfg.proc q).aLocal = (st.cfg.proc q).aLocal)
    (hseq : ∀ q : Fin n, (st'.cfg.proc q).seq = (st.cfg.proc q).seq) :
    AValInv st' := by
  refine ⟨?_, fun q => ?_⟩
  · rw [hA]
    rcases hinv.aVal_inv.1 with h0 | ⟨r, hr, h1, hle⟩
    · exact Or.inl h0
    · exact Or.inr ⟨r, hr, h1, by rw [hseq r]; exact hle⟩
  · rw [hloc q]
    rcases hinv.aVal_inv.2 q with h0 | ⟨r, hr, h1, hle⟩
    · exact Or.inl h0
    · exact Or.inr ⟨r, hr, h1, by rw [hseq r]; exact hle⟩

-- Helper: stepping any `TrackedInv` state produces `1 ≤ invokedLocks`.
private theorem stepTracked_invokedLocks_pos {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (rnd : Bool) :
    1 ≤ (stepTracked st p rnd).invokedLocks := by
  cases hpc : (st.cfg.proc p).pc with
  | remainder =>
    have hinv_eq : (stepTracked st p rnd).invokedLocks = st.invokedLocks + 1 := by
      by_cases hΓ : 0 < Γ
      · rw [stepTracked_remainder_pos st p rnd hpc hΓ]
        simp [TrackedState.invokedLocks, sum_incFin]
      · rw [stepTracked_remainder_zero st p rnd hpc hΓ]
        simp [TrackedState.invokedLocks, sum_incFin]
    omega
  | chooseRnd | line6 | waitA12 | checkS013 | spinA14 | cs | unlockLoop | unlockWriteA =>
    have hacc := hinv.lock_inv p
    have hp_pos : 1 ≤ st.pInvoked p := by
      simp [hpc] at hacc; omega
    have hle : st.pInvoked p ≤ st.invokedLocks :=
      Finset.single_le_sum (f := st.pInvoked) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    have hev : (stepLock st.cfg p rnd).2.lockInvoked = false := by
      simp [stepLock, hpc, mkStepEvent] <;> split_ifs <;> rfl
    have heq : (stepTracked st p rnd).invokedLocks = st.invokedLocks := by
      dsimp [stepTracked, TrackedState.invokedLocks]; rw [hev]; rfl
    omega

-- Helper: `1 ≤ invokedLocks` makes the `invokedLocks = 0` guard in `RmrAccountingInv` vacuous.
private theorem rmr_inv_of_invoked_pos {n Γ : Nat} {st' : TrackedState n Γ}
    (hpos : 1 ≤ st'.invokedLocks) (h0 : st'.invokedLocks = 0) :
    st'.totalRMR = 0 ∧ st'.writeZero9 = 0 ∧ st'.writeOne9Total = 0 := by omega

-- Helper: `ProcInv` preserved when `A` and other processes `q ≠ p` are unchanged.
private theorem procInv_of_same_A {n Γ : Nat} {st st' : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (hA : st'.cfg.A = st.cfg.A)
    (hother : ∀ q : Fin n, q ≠ p →
      st'.cfg.proc q = st.cfg.proc q ∧ st'.enteredWaitA12 q = st.enteredWaitA12 q ∧
      st'.aFresh q = st.aFresh q ∧ st'.needAWrite q = st.needAWrite q)
    (hp' : let sp := st'.cfg.proc p
      (sp.pc = .remainder → sp.i = 0 ∧ sp.fromLine6 = false) ∧
      (sp.pc = .chooseRnd → sp.i < Γ ∧ sp.fromLine6 = false) ∧
      (sp.pc = .line6 → sp.i < Γ ∧ sp.fromLine6 = true) ∧
      (sp.pc = .waitA12 → 0 < Γ ∧ sp.i = 0) ∧
      (sp.pc = .checkS013 → 0 < Γ ∧ sp.i = 0 ∧ st'.enteredWaitA12 p = true ∧
        (st'.aFresh p = false → sp.aLocal = st'.cfg.A) ∧
        (st'.needAWrite p = true → sp.aLocal = st'.cfg.A)) ∧
      (sp.pc = .spinA14 → 0 < Γ ∧ sp.i = 0 ∧ st'.enteredWaitA12 p = true ∧
        (st'.aFresh p = false → sp.aLocal = st'.cfg.A) ∧
        (st'.needAWrite p = true → sp.aLocal = st'.cfg.A)) ∧
      (sp.pc = .cs → sp.i = Γ ∧ sp.fromLine6 = false) ∧
      (sp.pc = .unlockLoop → 0 < sp.i ∧ sp.i ≤ Γ ∧ sp.fromLine6 = false) ∧
      (sp.pc = .unlockWriteA → sp.i = 0 ∧ sp.fromLine6 = false)) :
    ProcInv st' := by
  intro q
  by_cases hqp : q = p
  · subst hqp; exact hp'
  · obtain ⟨h1, h2, h3, h4⟩ := hother q hqp
    have hq := hinv.proc_inv q
    dsimp only at hq ⊢; rw [h1, h2, h3, h4, hA]; exact hq

-- Helper: `LockAccountingInv` preserved via `q = p` proof and `q ≠ p` congruence.
private theorem lockInv_of_upd {n Γ : Nat} {st st' : TrackedState n Γ} (hinv : TrackedInv st)
    (p : Fin n)
    (hother : ∀ q, q ≠ p → st'.cfg.proc q = st.cfg.proc q ∧ st'.pInvoked q = st.pInvoked q ∧
      st'.pCompleted q = st.pCompleted q ∧ st'.pUnlocks q = st.pUnlocks q ∧
      ∀ j, st'.pSClears q j = st.pSClears q j)
    (hp' : let sp := st'.cfg.proc p
      (st'.pCompleted p + (if sp.pc = .chooseRnd ∨ sp.pc = .line6 ∨ sp.pc = .waitA12 ∨
        sp.pc = .checkS013 ∨ sp.pc = .spinA14 then 1 else 0) = st'.pInvoked p) ∧
      (st'.pUnlocks p + (if sp.pc = .cs ∨ sp.pc = .unlockLoop ∨ sp.pc = .unlockWriteA
        then 1 else 0) = st'.pCompleted p) ∧
      (∀ j : Fin Γ, st'.pSClears p j +
        (if sp.pc = .cs ∨ (sp.pc = .unlockLoop ∧ j.1 < sp.i) then 1 else 0) =
          st'.pCompleted p)) :
    LockAccountingInv st' := by
  intro q
  by_cases hqp : q = p
  · subst hqp; exact hp'
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hother q hqp
    have hq := hinv.lock_inv q
    exact ⟨by rw [h1, h3, h2]; exact hq.1, by rw [h1, h4, h3]; exact hq.2.1,
      fun j => by rw [h1, h5 j, h3]; exact hq.2.2 j⟩

-- Helper: `ZeroReadInv` preserved when `S` caching only grows and read/clear counts stay fixed.
private theorem zeroReadInv_of_mono {n Γ : Nat} {st st' : TrackedState n Γ} (hinv : TrackedInv st)
    (hneed : st'.needZeroWrite = st.needZeroWrite) (hrz : st'.readZeroRMR = st.readZeroRMR)
    (hsc : ∀ j, st'.sClears j = st.sClears j) (hS : st'.cfg.S = st.cfg.S)
    (hcv : ∀ q j, st.cfg.cacheValid q (.sReg j) = true → st'.cfg.cacheValid q (.sReg j) = true) :
    ZeroReadInv st' := by
  intro q j
  have hq := hinv.zero_read_inv q j
  rw [hneed, hrz, hsc j, hS]
  exact ⟨fun hn => (hq.1 hn).imp (hcv q j) id, hq.2⟩

-- Helper: `ZeroReadInv` preserved when process `p` reads `S_{j₀} = false`.
private theorem zeroReadInv_of_read_zero {n Γ : Nat} {st st' : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (j₀ : Fin Γ)
    (hSF : st.cfg.S j₀ = false) (hS : st'.cfg.S = st.cfg.S)
    (hsc : ∀ j, st'.sClears j = st.sClears j)
    (hcv : st'.cfg.cacheValid = (ccRead st.cfg.cacheValid p (.sReg j₀)).1)
    (hneed : st'.needZeroWrite = fun q k => if q = p ∧ k = j₀ then true else st.needZeroWrite q k)
    (hrz : st'.readZeroRMR =
      if (ccRead st.cfg.cacheValid p (.sReg j₀)).2 then
        fun q k => if q = p ∧ k = j₀ then st.readZeroRMR q k + 1 else st.readZeroRMR q k
      else st.readZeroRMR) :
    ZeroReadInv st' := by
  intro q j
  have hq := hinv.zero_read_inv q j
  rw [hS, hsc j, hcv, hneed, hrz]
  by_cases hmatch : q = p ∧ j = j₀
  · rcases hmatch with ⟨rfl, rfl⟩
    refine ⟨fun _ => Or.inl (by simp [ccRead]), ?_⟩
    by_cases hcvp : st.cfg.cacheValid q (.sReg j)
    · simp [ccRead, hcvp]; have := hq.2; split_ifs at this <;> omega
    · have hcvF : st.cfg.cacheValid q (.sReg j) = false := Bool.eq_false_iff.2 hcvp
      have hneed0 : st.needZeroWrite q j = false := by
        by_contra hnT
        rcases hq.1 (Bool.eq_true_of_not_eq_false hnT) with h1 | h2
        · rw [hcvF] at h1; cases h1
        · rw [hSF] at h2; cases h2
      simp [ccRead, hcvF]; simp [hneed0] at hq; omega
  · refine ⟨fun hn => ?_, ?_⟩
    · simp [hmatch] at hn
      rcases hq.1 hn with h1 | h2
      · exact Or.inl (by simp [ccRead, h1])
      · exact Or.inr h2
    · by_cases hcvp : st.cfg.cacheValid p (.sReg j₀) <;>
        simp [ccRead, hcvp, hmatch] <;> exact hq.2

-- Helper: reading `S_j` preserves every process's cache validity for `A`.
private theorem ccRead_sReg_aReg {n Γ : Nat} (cv : Fin n → LockReg Γ → Bool)
    (p q : Fin n) (j : Fin Γ) :
    (ccRead cv p (.sReg j)).1 q .aReg = cv q .aReg := by
  simp [ccRead]

-- Helper: writing `S_j` preserves every process's cache validity for `A`.
private theorem ccWrite_sReg_aReg {n Γ : Nat} (cv : Fin n → LockReg Γ → Bool)
    (q : Fin n) (j : Fin Γ) :
    ccWrite cv (.sReg j) q .aReg = cv q .aReg := by
  simp [ccWrite]

-- Helper: `ARmrInv` component for `q` when `q`'s `A`-state is fixed and counters are monotone.
private theorem aRmrInv_of_same_q {n Γ : Nat} {st st' : TrackedState n Γ} (hinv : TrackedInv st)
    (q : Fin n)
    (hneed : st'.needAWrite q = st.needAWrite q) (he12 : st'.enteredWaitA12 q = st.enteredWaitA12 q)
    (hcv : st'.cfg.cacheValid q .aReg = st.cfg.cacheValid q .aReg)
    (hpc : ((st'.cfg.proc q).pc = .spinA14) ↔ ((st.cfg.proc q).pc = .spinA14))
    (h12 : st'.rmr12 q = st.rmr12 q) (h13 : st'.rmr13 q = st.rmr13 q)
    (h14 : st'.rmr14 q = st.rmr14 q) (hr1 : st'.readOne13 q = st.readOne13 q)
    (hrz : ∀ hΓ : 0 < Γ, st.readZeroRMR q ⟨0, hΓ⟩ ≤ st'.readZeroRMR q ⟨0, hΓ⟩)
    (hunl : st.completedUnlocks ≤ st'.completedUnlocks) :
    st'.needAWrite q = st'.cfg.cacheValid q .aReg ∧
    (st'.enteredWaitA12 q = false → st'.cfg.cacheValid q .aReg = false) ∧
    (st'.enteredWaitA12 q = true → 1 ≤ st'.rmr12 q) ∧
    (st'.rmr12 q + st'.rmr14 q ≤ (if st'.needAWrite q then 1 else 0) + st'.completedUnlocks) ∧
    (st'.readOne13 q ≤ (if (st'.cfg.proc q).pc = .spinA14 then 1 else 0) + st'.rmr14 q) ∧
    (st'.rmr13 q ≤ (if hΓ : 0 < Γ then st'.readZeroRMR q ⟨0, hΓ⟩ else 0) + st'.readOne13 q) := by
  have hq := hinv.a_rmr_inv q
  rw [hneed, he12, hcv, h12, h13, h14, hr1]
  refine ⟨hq.1, hq.2.1, hq.2.2.1, le_trans hq.2.2.2.1 (Nat.add_le_add_left hunl _),
    ?_, le_trans hq.2.2.2.2.2 (Nat.add_le_add_right ?_ _)⟩
  · simp only [hpc]; exact hq.2.2.2.2.1
  · by_cases hΓ : 0 < Γ
    · simp [hΓ, hrz hΓ]
    · simp [hΓ]

-- Helper: `readOne5 q` equation preserved when counters and `isLine6Wait` agree.
private theorem readOne5_eq_of_same {n Γ : Nat} {st st' : TrackedState n Γ} (hinv : TrackedInv st)
    (q : Fin n) (hr15 : st'.readOne5 q = st.readOne5 q)
    (hc13 : st'.case3_13 q = st.case3_13 q) (hc14 : st'.case3_14 q = st.case3_14 q)
    (hl6 : isLine6Wait (st'.cfg.proc q) = isLine6Wait (st.cfg.proc q)) :
    st'.readOne5 q = st'.case3Count q + (if isLine6Wait (st'.cfg.proc q) then 1 else 0) := by
  have hq := hinv.rmr_inv.1 q
  unfold TrackedState.case3Count at hq ⊢
  rw [hr15, hc13, hc14, hl6]; exact hq

-- Helper: `AValInv` preserved when `A`, `p`'s `aLocal`/`seq`, and all `q ≠ p` stay fixed.
private theorem aValInv_of_proc_upd {n Γ : Nat} {st st' : TrackedState n Γ} (hinv : TrackedInv st)
    (p : Fin n) (hA : st'.cfg.A = st.cfg.A)
    (hother : ∀ q : Fin n, q ≠ p → st'.cfg.proc q = st.cfg.proc q)
    (hloc : (st'.cfg.proc p).aLocal = (st.cfg.proc p).aLocal)
    (hseq : (st'.cfg.proc p).seq = (st.cfg.proc p).seq) :
    AValInv st' :=
  aValInv_of_same_A_local hinv hA
    (fun q => by
      by_cases hqp : q = p
      · subst hqp; exact hloc
      · rw [hother q hqp])
    (fun q => by
      by_cases hqp : q = p
      · subst hqp; exact hseq
      · rw [hother q hqp])

-- Helper: `WriterPersistInv` preserved when `S`, `q ≠ p` stay fixed, and `p`'s active bit & `i` grow.
private theorem writerInv_of_same_S_step {n Γ : Nat} {st st' : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (hS : st'.cfg.S = st.cfg.S)
    (hother : ∀ q : Fin n, q ≠ p → st'.cfg.proc q = st.cfg.proc q)
    (hp_act : isLine6Wait (st.cfg.proc p) = false → isLine6Wait (st'.cfg.proc p) = false)
    (hp_i : isLine6Wait (st.cfg.proc p) = false → (st.cfg.proc p).i ≤ (st'.cfg.proc p).i) :
    WriterPersistInv st' := by
  refine ⟨fun j hj => ?_, fun hn => ?_⟩
  · rw [hS] at hj
    obtain ⟨q, hqact, hqi⟩ := hinv.writer_inv.1 j hj
    by_cases hqp : q = p
    · subst hqp; exact ⟨q, hp_act hqact, le_trans hqi (hp_i hqact)⟩
    · exact ⟨q, by rw [hother q hqp]; exact hqact, by rw [hother q hqp]; exact hqi⟩
  · obtain ⟨q, hqact⟩ := hinv.writer_inv.2 hn
    by_cases hqp : q = p
    · subst hqp; exact ⟨q, hp_act hqact⟩
    · exact ⟨q, by rw [hother q hqp]; exact hqact⟩

-- Helper: `LockAccountingInv` preserved when `p` stays inside active waiting and counters stay fixed.
private theorem lockInv_of_in_wait {n Γ : Nat} {st st' : TrackedState n Γ} (hinv : TrackedInv st)
    (p : Fin n)
    (hother : ∀ q, q ≠ p → st'.cfg.proc q = st.cfg.proc q)
    (hinvk : st'.pInvoked = st.pInvoked) (hcomp : st'.pCompleted = st.pCompleted)
    (hunl : st'.pUnlocks = st.pUnlocks) (hclr : st'.pSClears = st.pSClears)
    (hp_wait : (st.cfg.proc p).pc = .chooseRnd ∨ (st.cfg.proc p).pc = .line6 ∨
      (st.cfg.proc p).pc = .waitA12 ∨ (st.cfg.proc p).pc = .checkS013 ∨
      (st.cfg.proc p).pc = .spinA14)
    (hp'_wait : (st'.cfg.proc p).pc = .chooseRnd ∨ (st'.cfg.proc p).pc = .line6 ∨
      (st'.cfg.proc p).pc = .waitA12 ∨ (st'.cfg.proc p).pc = .checkS013 ∨
      (st'.cfg.proc p).pc = .spinA14) :
    LockAccountingInv st' :=
  lockInv_of_upd hinv p
    (fun q hqp => ⟨hother q hqp, by rw [hinvk], by rw [hcomp], by rw [hunl], fun _ => by rw [hclr]⟩)
    (by have hq := hinv.lock_inv p
        have h2 : ¬ ((st.cfg.proc p).pc = .cs ∨ (st.cfg.proc p).pc = .unlockLoop ∨
          (st.cfg.proc p).pc = .unlockWriteA) := by rcases hp_wait with h | h | h | h | h <;> simp [h]
        have h3 : ¬ ((st'.cfg.proc p).pc = .cs ∨ (st'.cfg.proc p).pc = .unlockLoop ∨
          (st'.cfg.proc p).pc = .unlockWriteA) := by rcases hp'_wait with h | h | h | h | h <;> simp [h]
        have h4 : ∀ j : Fin Γ, ¬ ((st.cfg.proc p).pc = .cs ∨
          ((st.cfg.proc p).pc = .unlockLoop ∧ j.1 < (st.cfg.proc p).i)) := fun _ => by
          rcases hp_wait with h | h | h | h | h <;> simp [h]
        have h5 : ∀ j : Fin Γ, ¬ ((st'.cfg.proc p).pc = .cs ∨
          ((st'.cfg.proc p).pc = .unlockLoop ∧ j.1 < (st'.cfg.proc p).i)) := fun _ => by
          rcases hp'_wait with h | h | h | h | h <;> simp [h]
        simp only [hp_wait, h2, h4, ↓reduceIte] at hq
        rw [hinvk, hcomp, hunl, hclr]
        refine ⟨by simp only [hp'_wait, ↓reduceIte]; exact hq.1,
          by simp only [h3, ↓reduceIte]; exact hq.2.1,
          fun j => by simp only [h5 j, ↓reduceIte]; exact hq.2.2 j⟩)

-- Helper: `ARmrInv` preserved when `A`-accounting is unchanged and `p` does not enter/leave `spinA14`.
private theorem aRmrInv_of_nonSpin_step {n Γ : Nat} {st st' : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n)
    (hother : ∀ q, q ≠ p → st'.cfg.proc q = st.cfg.proc q)
    (hp : ((st'.cfg.proc p).pc = .spinA14) ↔ ((st.cfg.proc p).pc = .spinA14))
    (hneed : st'.needAWrite = st.needAWrite) (he12 : st'.enteredWaitA12 = st.enteredWaitA12)
    (hcv : ∀ q, st'.cfg.cacheValid q .aReg = st.cfg.cacheValid q .aReg)
    (h12 : st'.rmr12 = st.rmr12) (h13 : st'.rmr13 = st.rmr13)
    (h14 : st'.rmr14 = st.rmr14) (hr1 : st'.readOne13 = st.readOne13)
    (hrz : st'.readZeroRMR = st.readZeroRMR) (hpu : st'.pUnlocks = st.pUnlocks) :
    ARmrInv st' := fun q =>
  aRmrInv_of_same_q hinv q (by rw [hneed]) (by rw [he12]) (hcv q)
    (by
      by_cases hqp : q = p
      · subst hqp; exact hp
      · rw [hother q hqp])
    (by rw [h12]) (by rw [h13]) (by rw [h14]) (by rw [hr1])
    (fun _ => by rw [hrz]) (by dsimp [TrackedState.completedUnlocks]; rw [hpu])

-- Helper: `RmrAccountingInv` preserved when `S`, `sRises`, `sClears`, `rmr20/22`, `pUnlocks`, and
-- `case3` stay fixed, `1 ≤ invokedLocks`, `q ≠ p` proc is fixed, and `isLine6Wait p` stays fixed.
private theorem rmrInv_of_same {n Γ : Nat} {st st' : TrackedState n Γ} (hinv : TrackedInv st)
    (p : Fin n) (hpos : 1 ≤ st'.invokedLocks)
    (hr15 : st'.readOne5 = st.readOne5) (hc13 : st'.case3_13 = st.case3_13)
    (hc14 : st'.case3_14 = st.case3_14)
    (hother : ∀ q, q ≠ p → st'.cfg.proc q = st.cfg.proc q)
    (hl6p : isLine6Wait (st'.cfg.proc p) = isLine6Wait (st.cfg.proc p))
    (hsr : st'.sRises = st.sRises) (hS : st'.cfg.S = st.cfg.S) (hpsc : st'.pSClears = st.pSClears)
    (hr20 : st'.rmr20 = st.rmr20) (hr22 : st'.rmr22 = st.rmr22) (hpu : st'.pUnlocks = st.pUnlocks) :
    RmrAccountingInv st' :=
  ⟨fun q => readOne5_eq_of_same hinv q (by rw [hr15]) (by rw [hc13]) (by rw [hc14]) (by
      by_cases hqp : q = p
      · subst hqp; exact hl6p
      · rw [hother q hqp]),
    fun j => by dsimp [TrackedState.sClears]; rw [hsr, hS, hpsc]; exact hinv.rmr_inv.2.1 j,
    fun q => by rw [hr20, hpsc]; exact hinv.rmr_inv.2.2.1 q,
    fun q => by rw [hr22, hpu]; exact hinv.rmr_inv.2.2.2.1 q,
    fun h0 => rmr_inv_of_invoked_pos hpos h0⟩

-- Helper: `RmrAccountingInv` step when `case3_13/14` increments by `1` on `fromLine6 = true`.
private theorem rmrInv_of_case3_step {n Γ : Nat} {st st' : TrackedState n Γ} (hinv : TrackedInv st)
    (p : Fin n) (hpos : 1 ≤ st'.invokedLocks) (hfl : (st.cfg.proc p).fromLine6 = true)
    (hr15 : st'.readOne5 = st.readOne5)
    (hcntp : st'.case3Count p = st.case3Count p + 1)
    (hcnto : ∀ q, q ≠ p → st'.case3Count q = st.case3Count q)
    (hl6o : ∀ q, q ≠ p → isLine6Wait (st'.cfg.proc q) = isLine6Wait (st.cfg.proc q))
    (hl6p_old : isLine6Wait (st.cfg.proc p) = true)
    (hl6p_new : isLine6Wait (st'.cfg.proc p) = false)
    (hsr : st'.sRises = st.sRises) (hS : st'.cfg.S = st.cfg.S) (hpsc : st'.pSClears = st.pSClears)
    (hr20 : st'.rmr20 = st.rmr20) (hr22 : st'.rmr22 = st.rmr22) (hpu : st'.pUnlocks = st.pUnlocks) :
    RmrAccountingInv st' :=
  ⟨fun q => by
      have hq := hinv.rmr_inv.1 q
      by_cases hqp : q = p
      · subst hqp; rw [hl6p_old] at hq; rw [hr15, hcntp, hl6p_new]; simp at hq ⊢; omega
      · rw [hr15, hcnto q hqp, hl6o q hqp]; exact hq,
    fun j => by dsimp [TrackedState.sClears]; rw [hsr, hS, hpsc]; exact hinv.rmr_inv.2.1 j,
    fun q => by rw [hr20, hpsc]; exact hinv.rmr_inv.2.2.1 q,
    fun q => by rw [hr22, hpu]; exact hinv.rmr_inv.2.2.2.1 q,
    fun h0 => rmr_inv_of_invoked_pos hpos h0⟩

-- Helper: `Case3BoundInv` preserved when `S`, `canExitL13`, `aFresh`, `case3_*`, `sClears`,
-- `completedUnlocks` are fixed, `q ≠ p` proc is fixed, and `p`'s new PC exits Case (3) wait.
private theorem case3Inv_of_nonWait_proc_upd {n Γ : Nat} {st st' : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n)
    (hother : ∀ q, q ≠ p → st'.cfg.proc q = st.cfg.proc q)
    (hp_nonWait : ¬ (((st'.cfg.proc p).pc = .chooseRnd ∧ 0 < (st'.cfg.proc p).i) ∨
      (st'.cfg.proc p).pc = .line6 ∨
      ((st'.cfg.proc p).pc = .waitA12 ∧ (st'.cfg.proc p).fromLine6 = true) ∨
      ((st'.cfg.proc p).pc = .checkS013 ∧ (st'.cfg.proc p).fromLine6 = true)))
    (hS : st'.cfg.S = st.cfg.S) (hcan : st'.canExitL13 = st.canExitL13)
    (haf : st'.aFresh = st.aFresh) (hc13 : st'.case3_13 = st.case3_13)
    (hc14 : st'.case3_14 = st.case3_14) (hpsc : st'.pSClears = st.pSClears)
    (hpu : st'.pUnlocks = st.pUnlocks) :
    Case3BoundInv st' :=
  ⟨fun q hq hcanq => by
      by_cases hqp : q = p
      · subst hqp; exact absurd hq hp_nonWait
      · rw [hS]; rw [hother q hqp] at hq; rw [hcan] at hcanq; exact hinv.case3_inv.1 q hq hcanq,
    fun q => by
      dsimp only [TrackedState.sClears]; rw [hc13, hcan, hpsc]; exact hinv.case3_inv.2.1 q,
    fun q => by
      dsimp only [TrackedState.completedUnlocks]; rw [hc14, haf, hpu]; exact hinv.case3_inv.2.2 q⟩

-- Helper: `remainder` branch preserves `TrackedInv`.
private theorem stepTracked_inv_remainder {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .remainder) :
    TrackedInv (stepTracked st p rnd) := by
  have hp := hinv.proc_inv p
  have hpos := stepTracked_invokedLocks_pos hinv p rnd
  by_cases hΓ : 0 < Γ
  · rw [stepTracked_remainder_pos st p rnd hpc hΓ] at hpos ⊢
    exact
      { proc_inv := procInv_of_same_A hinv p rfl
          (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, rfl⟩) (by simp [Function.update, hΓ])
        aVal_inv := aValInv_of_proc_upd hinv p rfl (fun _ h => Function.update_of_ne h _ _) (by simp) (by simp)
        writer_inv := writerInv_of_same_S_step hinv p rfl (fun _ h => Function.update_of_ne h _ _)
          (fun _ => by simp [Function.update, isLine6Wait, beq_lockPC])
          (fun _ => by simp [Function.update, (hp.1 hpc).1])
        case3_inv := case3Inv_of_nonWait_proc_upd hinv p (fun _ h => Function.update_of_ne h _ _)
          (by simp [Function.update]) rfl rfl rfl rfl rfl rfl rfl
        lock_inv := lockInv_of_upd hinv p
          (fun q hqp => ⟨by simp [Function.update, hqp], by simp [incFin, hqp], rfl, rfl, fun _ => rfl⟩)
          (by have hq := hinv.lock_inv p; simp [hpc] at hq
              simp [Function.update, incFin]; exact ⟨by omega, hq.2.1, hq.2.2⟩)
        zero_read_inv := zeroReadInv_of_mono hinv rfl rfl (fun _ => rfl) rfl (fun _ _ h => h)
        a_rmr_inv := aRmrInv_of_nonSpin_step hinv p (fun _ h => Function.update_of_ne h _ _)
          (by simp [Function.update, hpc]) rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl
        rmr_inv := rmrInv_of_same hinv p hpos rfl rfl rfl (fun _ h => Function.update_of_ne h _ _)
          (by simp [Function.update, isLine6Wait, beq_lockPC, hpc]) rfl rfl rfl rfl rfl rfl }
  · rw [stepTracked_remainder_zero st p rnd hpc hΓ] at hpos ⊢
    have hΓ0 : Γ = 0 := by omega
    exact
      { proc_inv := procInv_of_same_A hinv p rfl
          (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, rfl⟩) (by simp [Function.update, hΓ0])
        aVal_inv := aValInv_of_proc_upd hinv p rfl (fun _ h => Function.update_of_ne h _ _) (by simp) (by simp)
        writer_inv := ⟨fun j => absurd j.isLt (by omega),
          fun _ => ⟨p, by simp [Function.update, isLine6Wait, beq_lockPC]⟩⟩
        case3_inv := case3Inv_of_nonWait_proc_upd hinv p (fun _ h => Function.update_of_ne h _ _)
          (by simp [Function.update]) rfl rfl rfl rfl rfl rfl rfl
        lock_inv := lockInv_of_upd hinv p
          (fun q hqp => ⟨by simp [Function.update, hqp], by simp [incFin, hqp],
            by simp [incFin, hqp], rfl, fun _ => rfl⟩)
          (by have hq := hinv.lock_inv p; simp [hpc] at hq
              refine ⟨by simp [Function.update, incFin]; omega,
                by simp [Function.update, incFin]; omega, fun j => absurd j.isLt (by omega)⟩)
        zero_read_inv := zeroReadInv_of_mono hinv rfl rfl (fun _ => rfl) rfl (fun _ _ h => h)
        a_rmr_inv := aRmrInv_of_nonSpin_step hinv p (fun _ h => Function.update_of_ne h _ _)
          (by simp [Function.update, hpc]) rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl
        rmr_inv := rmrInv_of_same hinv p hpos rfl rfl rfl (fun _ h => Function.update_of_ne h _ _)
          (by simp [Function.update, isLine6Wait, beq_lockPC, hpc]) rfl rfl rfl rfl rfl rfl }

-- Helper: `line6` branch preserves `TrackedInv`.
private theorem stepTracked_inv_line6 {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .line6) :
    TrackedInv (stepTracked st p rnd) := by
  have hp := (hinv.proc_inv p).2.2.1 hpc
  have hΓ : 0 < Γ := by omega
  have hpos := stepTracked_invokedLocks_pos hinv p rnd
  rw [stepTracked_line6 st p rnd hpc] at hpos ⊢
  exact
    { proc_inv := procInv_of_same_A hinv p rfl
        (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, rfl⟩) (by simp [Function.update, hΓ])
      aVal_inv := aValInv_of_proc_upd hinv p rfl (fun _ h => Function.update_of_ne h _ _) (by simp) (by simp)
      writer_inv := writerInv_of_same_S_step hinv p rfl (fun _ h => Function.update_of_ne h _ _)
        (fun hqact => by simp [isLine6Wait, beq_lockPC, hpc] at hqact)
        (fun hqact => by simp [isLine6Wait, beq_lockPC, hpc] at hqact)
      case3_inv := ⟨fun q hq hcan => by
          by_cases hqp : q = p
          · subst hqp; exact hinv.case3_inv.1 q (Or.inr (Or.inl hpc)) hcan
          · exact hinv.case3_inv.1 q (by simpa [Function.update, hqp] using hq) hcan,
        hinv.case3_inv.2.1, hinv.case3_inv.2.2⟩
      lock_inv := lockInv_of_in_wait hinv p (fun _ h => Function.update_of_ne h _ _) rfl rfl rfl rfl
        (Or.inr (Or.inl hpc)) (by simp [Function.update])
      zero_read_inv := zeroReadInv_of_mono hinv rfl rfl (fun _ => rfl) rfl (fun _ _ h => h)
      a_rmr_inv := aRmrInv_of_nonSpin_step hinv p (fun _ h => Function.update_of_ne h _ _)
        (by simp [Function.update, hpc]) rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl
      rmr_inv := rmrInv_of_same hinv p hpos rfl rfl rfl (fun _ h => Function.update_of_ne h _ _)
        (by simp [Function.update, isLine6Wait, beq_lockPC, hpc]) rfl rfl rfl rfl rfl rfl }

-- Helper: `waitA12` branch preserves `TrackedInv`.
private theorem stepTracked_inv_waitA12 {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .waitA12) :
    TrackedInv (stepTracked st p rnd) := by
  have hp := (hinv.proc_inv p).2.2.2.1 hpc
  have hpos := stepTracked_invokedLocks_pos hinv p rnd
  rw [stepTracked_waitA12 st p rnd hpc] at hpos ⊢
  exact
    { proc_inv := procInv_of_same_A hinv p rfl
        (fun q hqp => ⟨by simp [Function.update, hqp], by simp [hqp], by simp [hqp], by simp [hqp]⟩)
        (by simp [Function.update, hp.1])
      aVal_inv := ⟨by
          rcases hinv.aVal_inv.1 with h0 | ⟨r, hr, h1, hle⟩
          · exact Or.inl h0
          · exact Or.inr ⟨r, hr, h1, by by_cases hrp : r = p <;> simpa [Function.update, hrp] using hle⟩,
        fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self]
            rcases hinv.aVal_inv.1 with h0 | ⟨r, hr, h1, hle⟩
            · exact Or.inl h0
            · exact Or.inr ⟨r, hr, h1, by by_cases hrq : r = q <;> simpa [Function.update, hrq] using hle⟩
          · simp only [Function.update_of_ne hqp]
            rcases hinv.aVal_inv.2 q with h0 | ⟨r, hr, h1, hle⟩
            · exact Or.inl h0
            · exact Or.inr ⟨r, hr, h1, by by_cases hrp : r = p <;> simpa [Function.update, hrp] using hle⟩⟩
      writer_inv := writerInv_of_same_S_step hinv p rfl (fun _ h => Function.update_of_ne h _ _)
        (fun hqact => by simp [isLine6Wait, beq_lockPC, hpc] at hqact
                         simp [Function.update, isLine6Wait, beq_lockPC, hqact])
        (fun _ => by simp [Function.update, hp.2])
      case3_inv := ⟨fun q hq hcan => by
          by_cases hqp : q = p
          · subst hqp; simp [Function.update] at hq
            exact hinv.case3_inv.1 q (Or.inr (Or.inr (Or.inl ⟨hpc, hq⟩))) hcan
          · exact hinv.case3_inv.1 q (by simpa [Function.update, hqp] using hq) hcan,
        hinv.case3_inv.2.1,
        fun q => by
          have hq := hinv.case3_inv.2.2 q
          by_cases hqp : q = p
          · subst hqp; simp only [↓reduceIte]; change st.case3_14 q + 0 ≤ st.completedUnlocks
            split_ifs at hq <;> omega
          · simp only [hqp, ↓reduceIte]; exact hq⟩
      lock_inv := lockInv_of_in_wait hinv p (fun _ h => Function.update_of_ne h _ _) rfl rfl rfl rfl
        (Or.inr (Or.inr (Or.inl hpc))) (by simp [Function.update])
      zero_read_inv := zeroReadInv_of_mono hinv rfl rfl (fun _ => rfl) rfl (fun q j h => by simp [ccRead, h])
      a_rmr_inv := fun q => by
        by_cases hqp : q = p
        · subst hqp; have hq := hinv.a_rmr_inv q
          have h1 := hq.1; have h2 := hq.2.1; have h3 := hq.2.2.1
          have h4 := hq.2.2.2.1; have h5 := hq.2.2.2.2.1; have h6 := hq.2.2.2.2.2
          refine ⟨(by simp [ccRead]), (fun h => by simp at h), fun _ => ?_, ?_, ?_, h6⟩
          · by_cases hcv : st.cfg.cacheValid q .aReg
            · have he12 : st.enteredWaitA12 q = true := by
                by_contra hF; rw [h2 (Bool.eq_false_iff.2 hF)] at hcv; cases hcv
              simp [ccRead, hcv, incFin]; exact h3 he12
            · simp [ccRead, hcv, incFin]
          · by_cases hcv : st.cfg.cacheValid q .aReg
            · have hneed : st.needAWrite q = true := by rw [h1, hcv]
              simp [hneed] at h4; simp [ccRead, hcv, incFin]; exact h4
            · have hneed : st.needAWrite q = false := by rw [h1]; exact Bool.eq_false_iff.2 hcv
              dsimp only [TrackedState.completedUnlocks] at h4 ⊢
              rw [hneed] at h4; simp at h4; simp [ccRead, hcv, incFin]; omega
          · simp [Function.update, hpc] at h5 ⊢; exact h5
        · exact aRmrInv_of_same_q hinv q (by simp [hqp]) (by simp [hqp]) (by simp [ccRead, hqp])
            (by simp [Function.update, hqp]) (by simp [incFin, hqp]) rfl rfl rfl (fun _ => le_rfl) le_rfl
      rmr_inv := rmrInv_of_same hinv p hpos rfl rfl rfl (fun _ h => Function.update_of_ne h _ _)
        (by simp [Function.update, isLine6Wait, beq_lockPC, hpc]) rfl rfl rfl rfl rfl rfl }

-- Helper: `checkS013` branch preserves `TrackedInv`.
private theorem stepTracked_inv_checkS013 {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .checkS013) :
    TrackedInv (stepTracked st p rnd) := by
  have h5 := (hinv.proc_inv p).2.2.2.2.1 hpc
  have hΓ : 0 < Γ := h5.1
  have hpos := stepTracked_invokedLocks_pos hinv p rnd
  by_cases hS : st.cfg.S ⟨0, hΓ⟩
  · rw [stepTracked_checkS013_true st p rnd hpc hΓ hS] at hpos ⊢
    exact
      { proc_inv := procInv_of_same_A hinv p rfl
          (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, rfl⟩)
          (by dsimp only; rw [Function.update_self]
              exact ⟨by simp, by simp, by simp, by simp, by simp,
                fun _ => ⟨hΓ, rfl, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩, by simp, by simp, by simp⟩)
        aVal_inv := aValInv_of_proc_upd hinv p rfl (fun _ h => Function.update_of_ne h _ _) (by simp) (by simp)
        writer_inv := writerInv_of_same_S_step hinv p rfl (fun _ h => Function.update_of_ne h _ _)
          (fun hqact => by simp [isLine6Wait, beq_lockPC, hpc] at hqact
                           simp [Function.update, isLine6Wait, beq_lockPC, hqact])
          (fun _ => by simp [Function.update, h5.2.1])
        case3_inv := ⟨fun q hq hcan => by
            by_cases hqp : q = p
            · subst hqp; exact ⟨hΓ, hS⟩
            · exact hinv.case3_inv.1 q (by simpa [Function.update, hqp] using hq) hcan,
          hinv.case3_inv.2.1, hinv.case3_inv.2.2⟩
        lock_inv := lockInv_of_in_wait hinv p (fun _ h => Function.update_of_ne h _ _) rfl rfl rfl rfl
          (Or.inr (Or.inr (Or.inr (Or.inl hpc)))) (by simp [Function.update])
        zero_read_inv := zeroReadInv_of_mono hinv rfl rfl (fun _ => rfl) rfl
          (fun q j h => by by_cases hm : q = p ∧ j = ⟨0, hΓ⟩ <;> simp [ccRead, hm, h])
        a_rmr_inv := fun q => by
          by_cases hqp : q = p
          · subst hqp; have hq := hinv.a_rmr_inv q
            have h5a : st.readOne13 q ≤ st.rmr14 q := by simpa [hpc] using hq.2.2.2.2.1
            have h6 := hq.2.2.2.2.2
            refine ⟨(by simp [ccRead, hq.1]), (fun h => by simp [ccRead, hq.2.1 h]),
              hq.2.2.1, hq.2.2.2.1, (by simp [Function.update, incFin]; omega), ?_⟩
            simp only [hΓ, ↓reduceDIte] at h6 ⊢
            by_cases hcv : st.cfg.cacheValid q (.sReg ⟨0, hΓ⟩) <;> simp [ccRead, hcv, incFin] <;> omega
          · exact aRmrInv_of_same_q hinv q rfl rfl (ccRead_sReg_aReg _ p q _)
              (by simp [Function.update, hqp]) rfl (by simp [incFin, hqp]) rfl
              (by simp [incFin, hqp]) (fun _ => le_rfl) le_rfl
        rmr_inv := rmrInv_of_same hinv p hpos rfl rfl rfl (fun _ h => Function.update_of_ne h _ _)
          (by simp [Function.update, isLine6Wait, beq_lockPC, hpc]) rfl rfl rfl rfl rfl rfl }
  · have hSF : st.cfg.S ⟨0, hΓ⟩ = false := Bool.eq_false_iff.2 hS
    rw [stepTracked_checkS013_false st p rnd hpc hΓ hSF] at hpos ⊢
    have hcan_of_fl : (st.cfg.proc p).fromLine6 = true → st.canExitL13 p = true := by
      intro hfl; by_contra hcanF
      obtain ⟨_, hS'⟩ := hinv.case3_inv.1 p (Or.inr (Or.inr (Or.inr ⟨hpc, hfl⟩))) (Bool.eq_false_iff.2 hcanF)
      rw [hSF] at hS'; cases hS'
    exact
      { proc_inv := procInv_of_same_A hinv p rfl
          (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, rfl⟩) (by simp [Function.update, hΓ])
        aVal_inv := aValInv_of_proc_upd hinv p rfl (fun _ h => Function.update_of_ne h _ _) (by simp) (by simp)
        writer_inv := writerInv_of_same_S_step hinv p rfl (fun _ h => Function.update_of_ne h _ _)
          (fun _ => by simp [Function.update, isLine6Wait, beq_lockPC])
          (fun _ => by simp [Function.update, h5.2.1])
        case3_inv := ⟨fun q hq hcan => by
            by_cases hqp : q = p
            · subst hqp; simp [Function.update] at hq
            · have hcan0 : st.canExitL13 q = false := by
                by_cases hfl : (st.cfg.proc p).fromLine6 <;> simpa [hfl, hqp] using hcan
              exact hinv.case3_inv.1 q (by simpa [Function.update, hqp] using hq) hcan0,
          fun q => by
            have hq := hinv.case3_inv.2.1 q; dsimp only [TrackedState.sClears] at hq ⊢
            by_cases hqp : q = p
            · subst hqp; by_cases hfl : (st.cfg.proc q).fromLine6
              · simp [hΓ, hfl, hcan_of_fl hfl, incFin] at hq ⊢; exact hq
              · simp [hΓ, hfl] at hq ⊢; exact hq
            · by_cases hfl : (st.cfg.proc p).fromLine6 <;> simpa [hfl, incFin, hqp] using hq,
          hinv.case3_inv.2.2⟩
        lock_inv := lockInv_of_in_wait hinv p (fun _ h => Function.update_of_ne h _ _) rfl rfl rfl rfl
          (Or.inr (Or.inr (Or.inr (Or.inl hpc)))) (by simp [Function.update])
        zero_read_inv := zeroReadInv_of_read_zero hinv p ⟨0, hΓ⟩ hSF rfl (fun _ => rfl) rfl rfl rfl
        a_rmr_inv := fun q => by
          by_cases hqp : q = p
          · subst hqp; have hq := hinv.a_rmr_inv q
            have h5a : st.readOne13 q ≤ st.rmr14 q := by simpa [hpc] using hq.2.2.2.2.1
            have h6 := hq.2.2.2.2.2
            refine ⟨(by simp [ccRead, hq.1]), (fun h => by simp [ccRead, hq.2.1 h]),
              hq.2.2.1, hq.2.2.2.1, (by simp [Function.update]; exact h5a), ?_⟩
            simp only [hΓ, ↓reduceDIte] at h6 ⊢
            by_cases hcv : st.cfg.cacheValid q (.sReg ⟨0, hΓ⟩) <;> simp [ccRead, hcv, incFin] <;> omega
          · exact aRmrInv_of_same_q hinv q rfl rfl (ccRead_sReg_aReg _ p q _)
              (by simp [Function.update, hqp]) rfl (by simp [incFin, hqp]) rfl rfl
              (fun _ => by by_cases hcv : st.cfg.cacheValid p (.sReg ⟨0, hΓ⟩) <;> simp [ccRead, hcv, hqp]) le_rfl
        rmr_inv := by
          by_cases hfl : (st.cfg.proc p).fromLine6
          · exact rmrInv_of_case3_step hinv p hpos hfl rfl
              (by simp [TrackedState.case3Count, hfl, incFin]; omega)
              (fun q hqp => by simp [TrackedState.case3Count, hfl, incFin, hqp])
              (fun q hqp => by simp [Function.update, hqp])
              (by simp [isLine6Wait, beq_lockPC, hpc, hfl])
              (by simp [Function.update, isLine6Wait, beq_lockPC]) rfl rfl rfl rfl rfl rfl
          · exact rmrInv_of_same hinv p hpos rfl (by simp [hfl]) rfl
              (fun _ h => Function.update_of_ne h _ _)
              (by simp [Function.update, isLine6Wait, beq_lockPC, hpc, hfl]) rfl rfl rfl rfl rfl rfl }

-- Helper: `spinA14` branch preserves `TrackedInv`.
private theorem stepTracked_inv_spinA14 {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .spinA14) :
    TrackedInv (stepTracked st p rnd) := by
  have h6 := (hinv.proc_inv p).2.2.2.2.2.1 hpc
  have hpos := stepTracked_invokedLocks_pos hinv p rnd
  by_cases hA : st.cfg.A = (st.cfg.proc p).aLocal
  · rw [stepTracked_spinA14_eq st p rnd hpc hA] at hpos ⊢
    exact
      { proc_inv := procInv_of_same_A hinv p rfl (fun _ hqp => ⟨rfl, rfl, rfl, by simp [hqp]⟩)
          (by have hp0 := hinv.proc_inv p; dsimp only at hp0 ⊢
              exact ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, (fun h => by rw [hpc] at h; cases h),
                (fun _ => ⟨h6.1, h6.2.1, h6.2.2.1, fun _ => hA.symm, fun _ => hA.symm⟩),
                hp0.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2⟩)
        aVal_inv := hinv.aVal_inv
        writer_inv := hinv.writer_inv
        case3_inv := hinv.case3_inv
        lock_inv := hinv.lock_inv
        zero_read_inv := zeroReadInv_of_mono hinv rfl rfl (fun _ => rfl) rfl (fun _ _ h => by simp [ccRead, h])
        a_rmr_inv := fun q => by
          by_cases hqp : q = p
          · subst hqp; have hq := hinv.a_rmr_inv q
            have h1 := hq.1; have h2 := hq.2.1; have h3 := hq.2.2.1
            have h4 := hq.2.2.2.1; have h5a := hq.2.2.2.2.1; have h6a := hq.2.2.2.2.2
            refine ⟨by simp [ccRead], (fun h => by rw [h6.2.2.1] at h; cases h),
              fun _ => h3 h6.2.2.1, ?_, ?_, h6a⟩
            · by_cases hcv : st.cfg.cacheValid q .aReg
              · have hneed : st.needAWrite q = true := by rw [h1, hcv]
                simp [hneed] at h4; simp [ccRead, hcv, incFin]; exact h4
              · have hneed : st.needAWrite q = false := by rw [h1]; exact Bool.eq_false_iff.2 hcv
                dsimp only [TrackedState.completedUnlocks] at h4 ⊢
                rw [hneed] at h4; simp at h4; simp [ccRead, hcv, incFin]; omega
            · simp only [hpc, ↓reduceIte] at h5a ⊢
              by_cases hcv : st.cfg.cacheValid q .aReg <;> simp [ccRead, hcv, incFin] <;> omega
          · exact aRmrInv_of_same_q hinv q (by simp [hqp]) rfl (by simp [ccRead, hqp])
              Iff.rfl rfl rfl (by simp [incFin, hqp]) rfl (fun _ => le_rfl) le_rfl
        rmr_inv := ⟨hinv.rmr_inv.1, hinv.rmr_inv.2.1, hinv.rmr_inv.2.2.1, hinv.rmr_inv.2.2.2.1,
          fun h0 => rmr_inv_of_invoked_pos hpos h0⟩ }
  · have haf_T : st.aFresh p = true := by
      by_contra hafF; exact hA (h6.2.2.2.1 (Bool.eq_false_iff.2 hafF)).symm
    have hneed_F : st.needAWrite p = false := by
      by_contra hneedT; exact hA (h6.2.2.2.2 (Bool.eq_true_of_not_eq_false hneedT)).symm
    have hcv_F : st.cfg.cacheValid p .aReg = false := by rw [← (hinv.a_rmr_inv p).1, hneed_F]
    rw [stepTracked_spinA14_ne st p rnd hpc hA] at hpos ⊢
    exact
      { proc_inv := procInv_of_same_A hinv p rfl
          (fun q hqp => ⟨by simp [Function.update, hqp], rfl,
            by by_cases hfl : (st.cfg.proc p).fromLine6 <;> simp [hfl, hqp], by simp [hqp]⟩)
          (by simp [Function.update, h6.1])
        aVal_inv := aValInv_of_proc_upd hinv p rfl (fun _ h => Function.update_of_ne h _ _) (by simp) (by simp)
        writer_inv := writerInv_of_same_S_step hinv p rfl (fun _ h => Function.update_of_ne h _ _)
          (fun _ => by simp [Function.update, isLine6Wait, beq_lockPC])
          (fun _ => by simp [Function.update, h6.2.1])
        case3_inv := ⟨fun q hq hcan => by
            by_cases hqp : q = p
            · subst hqp; simp [Function.update] at hq
            · exact hinv.case3_inv.1 q (by simpa [Function.update, hqp] using hq) hcan,
          hinv.case3_inv.2.1,
          fun q => by
            have hq := hinv.case3_inv.2.2 q
            by_cases hqp : q = p
            · subst hqp; by_cases hfl : (st.cfg.proc q).fromLine6 <;>
                simp [hfl, haf_T, incFin] at hq ⊢ <;> exact hq
            · by_cases hfl : (st.cfg.proc p).fromLine6
              · simp [hfl, incFin, hqp]; exact hq
              · simp [hfl]; exact hq⟩
        lock_inv := lockInv_of_in_wait hinv p (fun _ h => Function.update_of_ne h _ _) rfl rfl rfl rfl
          (Or.inr (Or.inr (Or.inr (Or.inr hpc)))) (by simp [Function.update])
        zero_read_inv := zeroReadInv_of_mono hinv rfl rfl (fun _ => rfl) rfl (fun _ _ h => by simp [ccRead, h])
        a_rmr_inv := fun q => by
          by_cases hqp : q = p
          · subst hqp; have hq := hinv.a_rmr_inv q
            have h3 := hq.2.2.1; have h4 := hq.2.2.2.1
            have h5a := hq.2.2.2.2.1; have h6a := hq.2.2.2.2.2
            refine ⟨by simp [ccRead], (fun h => by rw [h6.2.2.1] at h; cases h), fun _ => h3 h6.2.2.1, ?_, ?_, h6a⟩
            · dsimp only [TrackedState.completedUnlocks] at h4 ⊢
              rw [hneed_F] at h4; simp at h4; simp [ccRead, hcv_F, incFin]; omega
            · simp [hpc] at h5a; simp [Function.update, hcv_F, ccRead, incFin]; omega
          · exact aRmrInv_of_same_q hinv q (by simp [hqp]) rfl (by simp [ccRead, hqp])
              (by simp [Function.update, hqp]) rfl rfl (by simp [incFin, hqp]) rfl (fun _ => le_rfl) le_rfl
        rmr_inv := by
          by_cases hfl : (st.cfg.proc p).fromLine6
          · exact rmrInv_of_case3_step hinv p hpos hfl rfl
              (by simp [TrackedState.case3Count, hfl, incFin]; omega)
              (fun q hqp => by simp [TrackedState.case3Count, hfl, incFin, hqp])
              (fun q hqp => by simp [Function.update, hqp])
              (by simp [isLine6Wait, beq_lockPC, hpc, hfl])
              (by simp [Function.update, isLine6Wait, beq_lockPC]) rfl rfl rfl rfl rfl rfl
          · exact rmrInv_of_same hinv p hpos rfl rfl (by simp [hfl])
              (fun _ h => Function.update_of_ne h _ _)
              (by simp [Function.update, isLine6Wait, beq_lockPC, hpc, hfl]) rfl rfl rfl rfl rfl rfl }

-- Helper: `chooseRnd` branch with `rnd = true` preserves `TrackedInv`.
private theorem stepTracked_inv_chooseRnd_true {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (hpc : (st.cfg.proc p).pc = .chooseRnd) :
    TrackedInv (stepTracked st p true) := by
  have hp := (hinv.proc_inv p).2.1 hpc
  have hi : (st.cfg.proc p).i < Γ := hp.1
  have hpos := stepTracked_invokedLocks_pos hinv p true
  rw [stepTracked_chooseRnd_true st p hpc hi] at hpos ⊢
  exact
    { proc_inv := procInv_of_same_A hinv p rfl
        (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, rfl⟩)
        (by by_cases htop : (st.cfg.proc p).i + 1 = Γ <;> simp [Function.update, htop]; omega)
      aVal_inv := aValInv_of_proc_upd hinv p rfl (fun _ h => Function.update_of_ne h _ _) (by simp) (by simp)
      writer_inv := ⟨fun j hj => by
          by_cases hjj : j = ⟨(st.cfg.proc p).i, hi⟩
          · subst hjj; refine ⟨p, ?_, by simp [Function.update]⟩
            by_cases htop : (st.cfg.proc p).i + 1 = Γ <;>
              simp [Function.update, isLine6Wait, beq_lockPC, htop]
          · dsimp only at hj; rw [Function.update_of_ne hjj] at hj
            obtain ⟨q, hqact, hqi⟩ := hinv.writer_inv.1 j hj
            by_cases hqp : q = p
            · subst hqp; refine ⟨q, ?_, by simp [Function.update]; omega⟩
              by_cases htop : (st.cfg.proc q).i + 1 = Γ <;>
                simp [Function.update, isLine6Wait, beq_lockPC, htop]
            · exact ⟨q, by simpa [Function.update, hqp] using hqact, by simp [Function.update, hqp]; exact hqi⟩,
        fun _ => ⟨p, by
          by_cases htop : (st.cfg.proc p).i + 1 = Γ <;>
            simp [Function.update, isLine6Wait, beq_lockPC, htop]⟩⟩
      case3_inv := ⟨fun q hq hcan => by
          by_cases hqp : q = p
          · subst hqp
            by_cases hi0 : (st.cfg.proc q).i = 0
            · have hΓ : 0 < Γ := by omega
              have h0 : (⟨0, hΓ⟩ : Fin Γ) = ⟨(st.cfg.proc q).i, hi⟩ := Fin.ext hi0.symm
              exact ⟨hΓ, by dsimp only; rw [h0, Function.update_self]⟩
            · have hcan0 : st.canExitL13 q = false := by simpa [hi0] using hcan
              obtain ⟨hΓ', hS0⟩ := hinv.case3_inv.1 q (Or.inl ⟨hpc, by omega⟩) hcan0
              have hne0 : (⟨0, hΓ'⟩ : Fin Γ) ≠ ⟨(st.cfg.proc q).i, hi⟩ := fun h => hi0 (congrArg Fin.val h).symm
              exact ⟨hΓ', by dsimp only; rw [Function.update_of_ne hne0]; exact hS0⟩
          · have hcan0 : st.canExitL13 q = false := by
              by_cases hi0 : (st.cfg.proc p).i = 0 <;> simpa [hi0, hqp] using hcan
            have hq0 : ((st.cfg.proc q).pc = .chooseRnd ∧ 0 < (st.cfg.proc q).i) ∨
                (st.cfg.proc q).pc = .line6 ∨
                ((st.cfg.proc q).pc = .waitA12 ∧ (st.cfg.proc q).fromLine6 = true) ∨
                ((st.cfg.proc q).pc = .checkS013 ∧ (st.cfg.proc q).fromLine6 = true) := by
              simpa [Function.update, hqp] using hq
            obtain ⟨hΓ', hS0⟩ := hinv.case3_inv.1 q hq0 hcan0
            refine ⟨hΓ', ?_⟩; dsimp only
            by_cases h0 : (⟨0, hΓ'⟩ : Fin Γ) = ⟨(st.cfg.proc p).i, hi⟩
            · rw [h0, Function.update_self]
            · rw [Function.update_of_ne h0]; exact hS0,
        fun q => by
          have hΓ : 0 < Γ := by omega
          have hq := hinv.case3_inv.2.1 q
          simp only [hΓ, ↓reduceDIte] at hq ⊢
          by_cases hi0 : (st.cfg.proc p).i = 0
          · by_cases hqp : q = p
            · subst hqp; simp only [hi0, ↓reduceIte, Bool.false_eq_true, add_zero]
              change st.case3_13 q ≤ st.sClears ⟨0, hΓ⟩; split_ifs at hq <;> omega
            · simp only [hi0, ↓reduceIte, hqp]; exact hq
          · simp only [hi0, ↓reduceIte]; exact hq,
        hinv.case3_inv.2.2⟩
      lock_inv := lockInv_of_upd hinv p
        (fun q hqp => ⟨by simp [Function.update, hqp], rfl,
          by by_cases htop : (st.cfg.proc p).i + 1 = Γ <;> simp [htop, incFin, hqp], rfl, fun _ => rfl⟩)
        (by have hq := hinv.lock_inv p; simp [hpc] at hq
            by_cases htop : (st.cfg.proc p).i + 1 = Γ <;> simp [htop, incFin, Function.update] at hq ⊢
            · exact ⟨by omega, by omega, fun j => by have hj := hq.2.2 j; omega⟩
            · exact hq)
      zero_read_inv := fun q j => by
        have hq := hinv.zero_read_inv q j; dsimp only [TrackedState.sClears] at hq ⊢
        by_cases hjj : j = ⟨(st.cfg.proc p).i, hi⟩
        · subst hjj; exact ⟨fun _ => Or.inr (by simp [Function.update]), hq.2⟩
        · exact ⟨fun hn => (hq.1 hn).imp (fun hcv => by simp [ccWrite, hjj, hcv])
            (fun hSv => by rw [Function.update_of_ne hjj]; exact hSv), hq.2⟩
      a_rmr_inv := aRmrInv_of_nonSpin_step hinv p (fun _ h => Function.update_of_ne h _ _)
        (by by_cases htop : (st.cfg.proc p).i + 1 = Γ <;> simp [Function.update, htop, hpc])
        rfl rfl (fun q => by simp [ccWrite]) rfl rfl rfl rfl rfl rfl
      rmr_inv := ⟨fun q => readOne5_eq_of_same hinv q rfl rfl rfl (by
          by_cases hqp : q = p
          · subst hqp; by_cases htop : (st.cfg.proc q).i + 1 = Γ <;>
              simp [Function.update, isLine6Wait, beq_lockPC, htop, hpc, hp.2]
          · simp [Function.update, hqp]),
        fun j => by
          have hj := hinv.rmr_inv.2.1 j; dsimp only [TrackedState.sClears] at hj ⊢
          by_cases hjj : j = ⟨(st.cfg.proc p).i, hi⟩
          · rw [hjj] at hj ⊢; by_cases hS : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩
            · simp [hS, Function.update_self] at hj ⊢; exact hj
            · simp [hS, incFin, Function.update_self] at hj ⊢; omega
          · by_cases hS : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩
            · simpa [hS, Function.update_of_ne hjj] using hj
            · simpa [hS, incFin, hjj, Function.update_of_ne hjj] using hj,
        hinv.rmr_inv.2.2.1, hinv.rmr_inv.2.2.2.1, fun h0 => rmr_inv_of_invoked_pos hpos h0⟩ }

-- Helper: `chooseRnd` branch with `rnd = false` preserves `TrackedInv`.
private theorem stepTracked_inv_chooseRnd_false {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (hpc : (st.cfg.proc p).pc = .chooseRnd) :
    TrackedInv (stepTracked st p false) := by
  have hp := (hinv.proc_inv p).2.1 hpc
  have hi : (st.cfg.proc p).i < Γ := hp.1
  have hpos := stepTracked_invokedLocks_pos hinv p false
  by_cases hS : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩
  · rw [stepTracked_chooseRnd_false_one st p hpc hi hS] at hpos ⊢
    exact
      { proc_inv := procInv_of_same_A hinv p rfl
          (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, rfl⟩) (by simp [Function.update, hi])
        aVal_inv := aValInv_of_same_A_local hinv rfl
          (fun q => by by_cases hqp : q = p <;> simp [Function.update, hqp])
          (fun q => by by_cases hqp : q = p <;> simp [Function.update, hqp])
        writer_inv := ⟨fun j hj => by
            obtain ⟨q₀, hq₀act, hq₀i⟩ := hinv.writer_inv.1 ⟨(st.cfg.proc p).i, hi⟩ hS
            have hq₀_ne : q₀ ≠ p := fun heq => by subst heq; dsimp at hq₀i; omega
            obtain ⟨q, hqact, hqi⟩ := hinv.writer_inv.1 j hj
            by_cases hqp : q = p
            · subst hqp; exact ⟨q₀, by simpa [Function.update, hq₀_ne] using hq₀act,
                by simp [Function.update, hq₀_ne]; dsimp at hq₀i; omega⟩
            · exact ⟨q, by simpa [Function.update, hqp] using hqact, by simp [Function.update, hqp]; exact hqi⟩,
          fun _ => by
            obtain ⟨q₀, hq₀act, hq₀i⟩ := hinv.writer_inv.1 ⟨(st.cfg.proc p).i, hi⟩ hS
            have hq₀_ne : q₀ ≠ p := fun heq => by subst heq; dsimp at hq₀i; omega
            exact ⟨q₀, by simpa [Function.update, hq₀_ne] using hq₀act⟩⟩
        case3_inv := ⟨fun q hq hcan => by
            by_cases hqp : q = p
            · subst hqp; by_cases hi0 : (st.cfg.proc q).i = 0
              · exact ⟨by omega, by simpa [hi0] using hS⟩
              · exact hinv.case3_inv.1 q (Or.inl ⟨hpc, by omega⟩) (by simpa [hi0] using hcan)
            · have hcan0 : st.canExitL13 q = false := by
                by_cases hi0 : (st.cfg.proc p).i = 0 <;> simpa [hi0, hqp] using hcan
              exact hinv.case3_inv.1 q (by simpa [Function.update, hqp] using hq) hcan0,
          fun q => by
            have hΓ : 0 < Γ := by omega
            have hq := hinv.case3_inv.2.1 q
            simp only [hΓ, ↓reduceDIte] at hq ⊢
            by_cases hi0 : (st.cfg.proc p).i = 0
            · by_cases hqp : q = p
              · subst hqp; simp only [hi0, ↓reduceIte, Bool.false_eq_true, add_zero]
                change st.case3_13 q ≤ st.sClears ⟨0, hΓ⟩; split_ifs at hq <;> omega
              · simp only [hi0, ↓reduceIte, hqp]; exact hq
            · simp only [hi0, ↓reduceIte]; exact hq,
          hinv.case3_inv.2.2⟩
        lock_inv := lockInv_of_in_wait hinv p (fun _ h => Function.update_of_ne h _ _) rfl rfl rfl rfl
          (Or.inl hpc) (by simp [Function.update])
        zero_read_inv := zeroReadInv_of_mono hinv rfl rfl (fun _ => rfl) rfl
          (fun q j h => by by_cases hm : q = p ∧ j = ⟨(st.cfg.proc p).i, hi⟩ <;> simp [ccRead, hm, h])
        a_rmr_inv := aRmrInv_of_nonSpin_step hinv p (fun _ h => Function.update_of_ne h _ _)
          (by simp [Function.update, hpc]) rfl rfl (fun q => ccRead_sReg_aReg _ p q _) rfl rfl rfl rfl rfl rfl
        rmr_inv := ⟨fun q => by
            have hq := hinv.rmr_inv.1 q; unfold TrackedState.case3Count at hq ⊢
            by_cases hqp : q = p
            · subst hqp; simp [isLine6Wait, beq_lockPC, hpc, hp.2] at hq
              simp [Function.update, isLine6Wait, beq_lockPC, incFin]; omega
            · simp [Function.update, hqp, incFin]; exact hq,
          hinv.rmr_inv.2.1, hinv.rmr_inv.2.2.1, hinv.rmr_inv.2.2.2.1,
          fun h0 => rmr_inv_of_invoked_pos hpos h0⟩ }
  · have hSF : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩ = false := Bool.eq_false_iff.2 hS
    rw [stepTracked_chooseRnd_false_zero st p hpc hi hSF] at hpos ⊢
    exact
      { proc_inv := procInv_of_same_A hinv p rfl
          (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, rfl⟩)
          (by have hΓ : 0 < Γ := by omega
              by_cases hi0 : (st.cfg.proc p).i = 0 <;> simp [Function.update, hi0, hi, hΓ])
        aVal_inv := aValInv_of_proc_upd hinv p rfl (fun _ h => Function.update_of_ne h _ _) (by simp) (by simp)
        writer_inv := writerInv_of_same_S_step hinv p rfl (fun _ h => Function.update_of_ne h _ _)
          (fun _ => by by_cases hi0 : (st.cfg.proc p).i = 0 <;> simp [Function.update, isLine6Wait, beq_lockPC, hi0])
          (fun _ => by by_cases hi0 : (st.cfg.proc p).i = 0 <;> simp [Function.update, hi0])
        case3_inv := ⟨fun q hq hcan => by
            by_cases hqp : q = p
            · subst hqp; by_cases hi0 : (st.cfg.proc q).i = 0
              · simp [Function.update, hi0] at hq
              · exact hinv.case3_inv.1 q (Or.inl ⟨hpc, by omega⟩) hcan
            · exact hinv.case3_inv.1 q (by simpa [Function.update, hqp] using hq) hcan,
          hinv.case3_inv.2.1, hinv.case3_inv.2.2⟩
        lock_inv := lockInv_of_upd hinv p
          (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, rfl, fun _ => rfl⟩)
          (by have hq := hinv.lock_inv p; simp [hpc] at hq
              by_cases hi0 : (st.cfg.proc p).i = 0 <;> simp [Function.update, hi0] <;> exact hq)
        zero_read_inv := zeroReadInv_of_read_zero hinv p ⟨(st.cfg.proc p).i, hi⟩ hSF rfl (fun _ => rfl) rfl rfl rfl
        a_rmr_inv := fun q => aRmrInv_of_same_q hinv q rfl rfl (ccRead_sReg_aReg _ p q _)
          (by by_cases hqp : q = p
              · subst hqp; by_cases hi0 : (st.cfg.proc q).i = 0 <;> simp [Function.update, hi0, hpc]
              · simp [Function.update, hqp])
          rfl rfl rfl rfl
          (fun _ => by
            by_cases hcv : st.cfg.cacheValid p (.sReg ⟨(st.cfg.proc p).i, hi⟩)
            · simp [ccRead, hcv]
            · simp only [ccRead, hcv, Bool.not_false, ↓reduceIte]; split_ifs <;> omega) le_rfl
        rmr_inv := rmrInv_of_same hinv p hpos rfl rfl rfl (fun _ h => Function.update_of_ne h _ _)
          (by by_cases hi0 : (st.cfg.proc p).i = 0 <;>
              simp [Function.update, isLine6Wait, beq_lockPC, hi0, hpc, hp.2])
          rfl rfl rfl rfl rfl rfl }

-- Helper: `cs` branch preserves `TrackedInv`.
private theorem stepTracked_inv_cs {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .cs) :
    TrackedInv (stepTracked st p rnd) := by
  have hcs := (hinv.proc_inv p).2.2.2.2.2.2.1 hpc
  have hpos := stepTracked_invokedLocks_pos hinv p rnd
  rw [stepTracked_cs st p rnd hpc] at hpos ⊢
  exact
    { proc_inv := procInv_of_same_A hinv p rfl
        (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, rfl⟩)
        (by by_cases hΓ : 0 < Γ <;> simp [Function.update, hΓ]; omega)
      aVal_inv := aValInv_of_proc_upd hinv p rfl (fun _ h => Function.update_of_ne h _ _) (by simp) (by simp)
      writer_inv := writerInv_of_same_S_step hinv p rfl (fun _ h => Function.update_of_ne h _ _)
        (fun _ => by by_cases hΓ : 0 < Γ <;> simp [Function.update, isLine6Wait, beq_lockPC, hΓ])
        (fun _ => by by_cases hΓ : 0 < Γ <;> simp [Function.update, hcs.1, hΓ])
      case3_inv := case3Inv_of_nonWait_proc_upd hinv p (fun _ h => Function.update_of_ne h _ _)
        (by by_cases hΓ : 0 < Γ <;> simp [Function.update, hΓ]) rfl rfl rfl rfl rfl rfl rfl
      lock_inv := lockInv_of_upd hinv p
        (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, rfl, fun _ => rfl⟩)
        (by have hq := hinv.lock_inv p; simp [hpc] at hq
            by_cases hΓ : 0 < Γ <;> simp [Function.update, hΓ]
            · exact ⟨hq.1, hq.2.1, hq.2.2⟩
            · exact ⟨hq.1, hq.2.1, fun j => absurd j.isLt (by omega)⟩)
      zero_read_inv := zeroReadInv_of_mono hinv rfl rfl (fun _ => rfl) rfl (fun _ _ h => h)
      a_rmr_inv := aRmrInv_of_nonSpin_step hinv p (fun _ h => Function.update_of_ne h _ _)
        (by by_cases hΓ : 0 < Γ <;> simp [Function.update, hΓ, hpc])
        rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl
      rmr_inv := rmrInv_of_same hinv p hpos rfl rfl rfl (fun _ h => Function.update_of_ne h _ _)
        (by by_cases hΓ : 0 < Γ <;> simp [Function.update, isLine6Wait, beq_lockPC, hpc, hΓ])
        rfl rfl rfl rfl rfl rfl }

-- Helper: `unlockLoop` branch preserves `TrackedInv`.
private theorem stepTracked_inv_unlockLoop {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .unlockLoop) :
    TrackedInv (stepTracked st p rnd) := by
  have hul := (hinv.proc_inv p).2.2.2.2.2.2.2.1 hpc
  have hhi : 0 < (st.cfg.proc p).i ∧ (st.cfg.proc p).i - 1 < Γ := by omega
  have hpos := stepTracked_invokedLocks_pos hinv p rnd
  rw [stepTracked_unlockLoop st p rnd hpc hhi] at hpos ⊢
  exact
    { proc_inv := procInv_of_same_A hinv p rfl
        (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, rfl⟩)
        (by by_cases hi1 : (st.cfg.proc p).i - 1 = 0 <;> simp [Function.update, hi1]; omega)
      aVal_inv := aValInv_of_proc_upd hinv p rfl (fun _ h => Function.update_of_ne h _ _) (by simp) (by simp)
      writer_inv := ⟨fun j hj => by
          have hne : j ≠ ⟨(st.cfg.proc p).i - 1, hhi.2⟩ := fun heq => by
            subst heq; dsimp only at hj; simp [Function.update] at hj
          dsimp only at hj; rw [Function.update_of_ne hne] at hj
          obtain ⟨q, hqact, hqi⟩ := hinv.writer_inv.1 j hj
          by_cases hqp : q = p
          · subst hqp; have hnev : j.1 ≠ (st.cfg.proc q).i - 1 := fun h => hne (Fin.ext h)
            exact ⟨q, by by_cases hi1 : (st.cfg.proc q).i - 1 = 0 <;>
                simp [Function.update, isLine6Wait, beq_lockPC, hi1], by simp [Function.update]; omega⟩
          · exact ⟨q, by simpa [Function.update, hqp] using hqact, by simp [Function.update, hqp]; exact hqi⟩,
        fun _ => ⟨p, by by_cases hi1 : (st.cfg.proc p).i - 1 = 0 <;>
          simp [Function.update, isLine6Wait, beq_lockPC, hi1]⟩⟩
      case3_inv := ⟨fun q hq hcan => by
          by_cases hi1 : (st.cfg.proc p).i - 1 = 0
          · simp [hi1] at hcan
          · simp only [hi1, ↓reduceIte] at hcan
            have hq' : ((st.cfg.proc q).pc = .chooseRnd ∧ 0 < (st.cfg.proc q).i) ∨
                (st.cfg.proc q).pc = .line6 ∨
                ((st.cfg.proc q).pc = .waitA12 ∧ (st.cfg.proc q).fromLine6 = true) ∨
                ((st.cfg.proc q).pc = .checkS013 ∧ (st.cfg.proc q).fromLine6 = true) := by
              by_cases hqp : q = p
              · subst hqp; simp [Function.update, hi1] at hq
              · simpa [Function.update, hqp] using hq
            obtain ⟨hΓ', hS0⟩ := hinv.case3_inv.1 q hq' hcan
            have hne0 : (⟨0, hΓ'⟩ : Fin Γ) ≠ ⟨(st.cfg.proc p).i - 1, hhi.2⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            exact ⟨hΓ', by dsimp only; rw [Function.update_of_ne hne0]; exact hS0⟩,
        fun q => by
          have hq := hinv.case3_inv.2.1 q; have hsc := sClears_step_unlockLoop st p hhi
          dsimp only [TrackedState.sClears]
          by_cases hi1 : (st.cfg.proc p).i - 1 = 0
          · have hΓ0 : 0 < Γ := by omega
            have h0j : (⟨0, hΓ0⟩ : Fin Γ) = ⟨(st.cfg.proc p).i - 1, hhi.2⟩ := Fin.ext hi1.symm
            simp only [hΓ0, ↓reduceDIte] at hq ⊢
            rw [hsc ⟨0, hΓ0⟩, h0j]; simp only [hi1, ↓reduceIte]; split_ifs at hq <;> omega
          · simp only [hi1, ↓reduceIte]
            by_cases hΓ0 : 0 < Γ
            · have h0j : (⟨0, hΓ0⟩ : Fin Γ) ≠ ⟨(st.cfg.proc p).i - 1, hhi.2⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simp only [hΓ0, ↓reduceDIte] at hq ⊢; rw [hsc ⟨0, hΓ0⟩]; simp only [h0j, ↓reduceIte, add_zero]; exact hq
            · simp [hΓ0] at hq ⊢; exact hq,
        hinv.case3_inv.2.2⟩
      lock_inv := lockInv_of_upd hinv p
        (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, rfl, fun k => by simp [hqp]⟩)
        (by have hq := hinv.lock_inv p; simp [hpc] at hq
            refine ⟨by by_cases hi1 : (st.cfg.proc p).i - 1 = 0 <;> simp [Function.update, hi1, hq.1],
              by by_cases hi1 : (st.cfg.proc p).i - 1 = 0 <;> simp [Function.update, hi1, hq.2.1], fun j => ?_⟩
            have hj := hq.2.2 j
            by_cases hjj : j = ⟨(st.cfg.proc p).i - 1, hhi.2⟩
            · have hj1 : st.pSClears p j + 1 = st.pCompleted p := by
                have hlt : j.1 < (st.cfg.proc p).i := by rw [hjj]; exact Nat.sub_lt hhi.1 (by decide)
                simp [hlt] at hj; exact hj
              subst hjj; by_cases hi1 : (st.cfg.proc p).i - 1 = 0
              · simp [Function.update, hi1]; simpa [hi1] using hj1
              · simp [Function.update, hi1]; exact hj1
            · have hne : j.1 ≠ (st.cfg.proc p).i - 1 := fun h => hjj (Fin.ext h)
              by_cases hi1 : (st.cfg.proc p).i - 1 = 0
              · have hne0 : j ≠ ⟨0, by omega⟩ := fun h => hjj (h.trans (Fin.ext hi1.symm))
                have hnot : ¬ j.1 < (st.cfg.proc p).i := by omega
                simp [Function.update, hi1, hne0]; simp [hnot] at hj; exact hj
              · have hiff : j.1 < (st.cfg.proc p).i - 1 ↔ j.1 < (st.cfg.proc p).i := by omega
                simp [Function.update, hi1, hjj, hiff] at hj ⊢; exact hj)
      zero_read_inv := fun q k => by
        have hq := hinv.zero_read_inv q k; dsimp only [TrackedState.sClears]; rw [sClears_step_unlockLoop st p hhi k]
        by_cases hk : k = ⟨(st.cfg.proc p).i - 1, hhi.2⟩
        · subst hk; refine ⟨fun h => by simp at h, ?_⟩
          simp only [↓reduceIte, Bool.false_eq_true]; have := hq.2; split_ifs at this <;> omega
        · simp only [hk, ↓reduceIte, add_zero]
          exact ⟨fun hn => (hq.1 hn).imp (fun hcv => by simp [ccWrite, hk, hcv])
            (fun hSv => by rw [Function.update_of_ne hk]; exact hSv), hq.2⟩
      a_rmr_inv := aRmrInv_of_nonSpin_step hinv p (fun _ h => Function.update_of_ne h _ _)
        (by by_cases hi1 : (st.cfg.proc p).i - 1 = 0 <;> simp [Function.update, hi1, hpc])
        rfl rfl (fun q => by simp [ccWrite]) rfl rfl rfl rfl rfl rfl
      rmr_inv := ⟨fun q => readOne5_eq_of_same hinv q rfl rfl rfl (by
          by_cases hqp : q = p
          · subst hqp; by_cases hi1 : (st.cfg.proc q).i - 1 = 0 <;>
              simp [Function.update, isLine6Wait, beq_lockPC, hpc, hi1]
          · simp [Function.update, hqp]),
        fun k => by
          have hk := hinv.rmr_inv.2.1 k; dsimp only [TrackedState.sClears]; rw [sClears_step_unlockLoop st p hhi k]
          by_cases heq : k = ⟨(st.cfg.proc p).i - 1, hhi.2⟩
          · subst heq; simp only [↓reduceIte, Function.update_self, Bool.false_eq_true]; split_ifs at hk <;> omega
          · simp only [heq, ↓reduceIte, add_zero, Function.update_of_ne heq]; exact hk,
        fun q => by
          have hq := hinv.rmr_inv.2.2.1 q
          by_cases hqp : q = p
          · subst hqp; have hsum := sum_incFin (st.pSClears q) ⟨(st.cfg.proc q).i - 1, hhi.2⟩ 1
            simp only [incFin, ↓reduceIte, true_and] at hsum ⊢; rw [hq, hsum]
          · simp only [incFin, hqp, ↓reduceIte, false_and]; exact hq,
        hinv.rmr_inv.2.2.2.1, fun h0 => rmr_inv_of_invoked_pos hpos h0⟩ }

-- Helper: `unlockWriteA` branch preserves `TrackedInv`.
private theorem stepTracked_inv_unlockWriteA {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (rnd : Bool)
    (hpc : (st.cfg.proc p).pc = .unlockWriteA) :
    TrackedInv (stepTracked st p rnd) := by
  have hua := (hinv.proc_inv p).2.2.2.2.2.2.2.2 hpc
  have hpos := stepTracked_invokedLocks_pos hinv p rnd
  rw [stepTracked_unlockWriteA st p rnd hpc] at hpos ⊢
  exact
    { proc_inv := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [Function.update]
        · have hq := hinv.proc_inv q; dsimp only at hq ⊢; rw [Function.update_of_ne hqp]
          refine ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1,
            (fun h13 => let h5 := hq.2.2.2.2.1 h13
              ⟨h5.1, h5.2.1, h5.2.2.1, Bool.noConfusion, Bool.noConfusion⟩),
            (fun h14 => let h6 := hq.2.2.2.2.2.1 h14
              ⟨h6.1, h6.2.1, h6.2.2.1, Bool.noConfusion, Bool.noConfusion⟩),
            hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2⟩
      aVal_inv := ⟨Or.inr ⟨p, rfl, Nat.succ_pos _, by simp [Function.update]⟩, fun q => by
        have hloc : (Function.update st.cfg.proc p
            ⟨.remainder, 0, false, (st.cfg.proc p).aLocal, (st.cfg.proc p).seq + 1⟩ q).aLocal =
            (st.cfg.proc q).aLocal := by by_cases hqp : q = p <;> simp [Function.update, hqp]
        rw [hloc]; rcases hinv.aVal_inv.2 q with hnone | ⟨r, hr, h1, hle⟩
        · exact Or.inl hnone
        · refine Or.inr ⟨r, hr, h1, ?_⟩
          by_cases hrp : r = p
          · subst hrp; simp [Function.update]; omega
          · simpa [Function.update, hrp] using hle⟩
      writer_inv := writerInv_of_same_S_step hinv p rfl (fun _ h => Function.update_of_ne h _ _)
        (fun _ => by simp [Function.update, isLine6Wait, beq_lockPC])
        (fun _ => by simp [Function.update, hua.1])
      case3_inv := ⟨fun q hq hcan => by
          by_cases hqp : q = p
          · subst hqp; simp [Function.update] at hq
          · exact hinv.case3_inv.1 q (by simpa [Function.update, hqp] using hq) hcan,
        hinv.case3_inv.2.1, fun q => by
          have hq := hinv.case3_inv.2.2 q
          have hunl : (∑ r : Fin n, incFin st.pUnlocks p 1 r) = st.completedUnlocks + 1 := by
            simpa [TrackedState.completedUnlocks] using sum_incFin st.pUnlocks p 1
          dsimp only [TrackedState.completedUnlocks]; rw [hunl]; simp only [↓reduceIte]
          split_ifs at hq <;> omega⟩
      lock_inv := lockInv_of_upd hinv p
        (fun q hqp => ⟨by simp [Function.update, hqp], rfl, rfl, by simp [incFin, hqp], fun _ => rfl⟩)
        (by have hq := hinv.lock_inv p; simp [hpc] at hq
            simp [Function.update, incFin]; exact ⟨hq.1, by omega, hq.2.2⟩)
      zero_read_inv := zeroReadInv_of_mono hinv rfl rfl (fun _ => rfl) rfl (fun _ _ h => by simp [ccWrite, h])
      a_rmr_inv := fun q => by
        have hq := hinv.a_rmr_inv q
        have hunl : (∑ r : Fin n, incFin st.pUnlocks p 1 r) = st.completedUnlocks + 1 := by
          simpa [TrackedState.completedUnlocks] using sum_incFin st.pUnlocks p 1
        have hpc_eq : ((Function.update st.cfg.proc p
            ⟨.remainder, 0, false, (st.cfg.proc p).aLocal, (st.cfg.proc p).seq + 1⟩ q).pc =
            .spinA14) ↔ ((st.cfg.proc q).pc = .spinA14) := by
          by_cases hqp : q = p <;> simp [Function.update, hqp, hpc]
        dsimp only [TrackedState.completedUnlocks]; rw [hunl]
        refine ⟨(by simp [ccWrite]), (fun _ => by simp [ccWrite]), hq.2.2.1, ?_, ?_, hq.2.2.2.2.2⟩
        · have h12 := hq.2.2.2.1; split_ifs at h12 <;> omega
        · simp only [hpc_eq]; exact hq.2.2.2.2.1
      rmr_inv := ⟨fun q => readOne5_eq_of_same hinv q rfl rfl rfl (by
          by_cases hqp : q = p
          · subst hqp; simp [Function.update, isLine6Wait, beq_lockPC, hpc]
          · simp [Function.update, hqp]),
        hinv.rmr_inv.2.1, hinv.rmr_inv.2.2.1, fun q => by
          have hq := hinv.rmr_inv.2.2.2.1 q
          by_cases hqp : q = p
          · subst hqp; simp [incFin, hq]
          · simp [incFin, hqp, hq],
        fun h0 => rmr_inv_of_invoked_pos hpos h0⟩ }

/-- Stepping any `TrackedInv` state preserves `TrackedInv`. -/
theorem stepTracked_inv {n Γ : Nat} {st : TrackedState n Γ} (hinv : TrackedInv st)
    (p : Fin n) (rnd : Bool) : TrackedInv (stepTracked st p rnd) := by
  cases hpc : (st.cfg.proc p).pc with
  | remainder => exact stepTracked_inv_remainder hinv p rnd hpc
  | chooseRnd =>
    cases rnd
    · exact stepTracked_inv_chooseRnd_false hinv p hpc
    · exact stepTracked_inv_chooseRnd_true hinv p hpc
  | line6 => exact stepTracked_inv_line6 hinv p rnd hpc
  | waitA12 => exact stepTracked_inv_waitA12 hinv p rnd hpc
  | checkS013 => exact stepTracked_inv_checkS013 hinv p rnd hpc
  | spinA14 => exact stepTracked_inv_spinA14 hinv p rnd hpc
  | cs => exact stepTracked_inv_cs hinv p rnd hpc
  | unlockLoop => exact stepTracked_inv_unlockLoop hinv p rnd hpc
  | unlockWriteA => exact stepTracked_inv_unlockWriteA hinv p rnd hpc


/-- Every finite execution from `initTrackedState n Γ` preserves `TrackedInv`. -/
theorem runTrackedList_inv (n Γ : Nat) (tr : List (Fin n × Bool)) :
    TrackedInv (runTrackedList (initTrackedState n Γ) tr) := by
  have hgen : ∀ st : TrackedState n Γ, TrackedInv st → TrackedInv (runTrackedList st tr) := by
    induction tr with
    | nil => intro st h; exact h
    | cons hd rest ih => intro st h; exact ih (stepTracked st hd.1 hd.2) (stepTracked_inv h hd.1 hd.2)
  exact hgen (initTrackedState n Γ) (initTrackedState_inv n Γ)

/-- Every reachable configuration `cfg` of `Lock(Γ)` is the underlying `cfg` of a `TrackedInv`
state. -/
theorem LockReachable.tracked {n Γ : Nat} {cfg : LockCfg n Γ} (h : LockReachable cfg) :
    ∃ st : TrackedState n Γ, TrackedInv st ∧ st.cfg = cfg := by
  obtain ⟨tr, rfl⟩ := h
  exact ⟨runTrackedList (initTrackedState n Γ) tr, runTrackedList_inv n Γ tr,
    runTrackedList_cfg_eq (initTrackedState n Γ) tr⟩

/-! ## Section 4: Repaired `Lemmas 4, 6, 7, 8` and Explicit Negative Controls -/

/-- **Repaired `Lemma 6` (Active Non-Line-6 Witness):** For `1 ≤ n`, in every reachable
configuration `cfg`, there exists an active non-line-6 process `pact` maximizing `i_p` among active
processes such that `S_j = 0` for all `j ≥ i_{pact}`. -/
theorem lemma6_active {n Γ : Nat} (hn : 1 ≤ n) {cfg : LockCfg n Γ} (hreach : LockReachable cfg) :
    ∃ pact : Fin n,
      isLine6Wait (cfg.proc pact) = false ∧
      (∀ q : Fin n, isLine6Wait (cfg.proc q) = false → (cfg.proc q).i ≤ (cfg.proc pact).i) ∧
      (∀ j : Fin Γ, (cfg.proc pact).i ≤ j.1 → cfg.S j = false) := by
  obtain ⟨st, hinv, rfl⟩ := LockReachable.tracked hreach
  let Sact : Finset (Fin n) := Finset.univ.filter (fun p => isLine6Wait (st.cfg.proc p) = false)
  have hne : Sact.Nonempty := by
    obtain ⟨q, hq⟩ := hinv.writer_inv.2 hn
    exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩⟩
  obtain ⟨pact, hpact_mem, hpact_max⟩ :=
    Finset.exists_max_image Sact (fun p => (st.cfg.proc p).i) hne
  have hpact_act : isLine6Wait (st.cfg.proc pact) = false := (Finset.mem_filter.1 hpact_mem).2
  refine ⟨pact, hpact_act, fun q hq => hpact_max q (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩),
    fun j hj => ?_⟩
  by_contra htrue
  have hS : st.cfg.S j = true := Bool.eq_true_of_not_eq_false htrue
  obtain ⟨q, hqact, hqi⟩ := hinv.writer_inv.1 j hS
  have hle := hpact_max q (Finset.mem_filter.2 ⟨Finset.mem_univ q, hqact⟩)
  omega

/-- **Repaired `Lemma 6` (`p_max` Form):** For `1 ≤ n`, in every reachable configuration `cfg`,
any process `p_max` maximizing `i_p` globally satisfies `S_j = 0` for all `j ≥ i_{p_max}`. -/
theorem lemma6_repaired {n Γ : Nat} (hn : 1 ≤ n) {cfg : LockCfg n Γ} (hreach : LockReachable cfg) :
    ∃ pmax : Fin n,
      (∀ q : Fin n, (cfg.proc q).i ≤ (cfg.proc pmax).i) ∧
      (∀ j : Fin Γ, (cfg.proc pmax).i ≤ j.1 → cfg.S j = false) := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨pmax, _, hpmax_max⟩ :=
    Finset.exists_max_image Finset.univ (fun p => (cfg.proc p).i) huniv
  obtain ⟨pact, _, _, hpact_zero⟩ := lemma6_active hn hreach
  have hle : (cfg.proc pact).i ≤ (cfg.proc pmax).i := hpmax_max pact (Finset.mem_univ pact)
  exact ⟨pmax, fun q => hpmax_max q (Finset.mem_univ q), fun j hj => hpact_zero j (le_trans hle hj)⟩

-- Helper: partial geometric sum `∑_{j < k} 2^j = 2^k - 1` in `Int`.
private theorem sum_range_two_pow_int (k : Nat) :
    ∑ j ∈ Finset.range k, (2 : Int) ^ j = (2 : Int) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

-- Helper: lower bound on `∑ p ∈ T, alphaProc (f p)` via `-1 ≤ alphaProc`.
private theorem sum_alphaProc_ge {n : Nat} (T : Finset (Fin n)) (f : Fin n → ProcState n) :
    -(T.card : Int) ≤ ∑ p ∈ T, alphaProc (f p) := by
  have hsum : ∑ _p ∈ T, (-1 : Int) ≤ ∑ p ∈ T, alphaProc (f p) :=
    Finset.sum_le_sum fun p _ => alphaProc_ge_neg_one (f p)
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum; linarith

-- Helper: `-∑ j, betaReg 2 S j ≤ 2^k - 1` whenever `S j = false` for all `j ≥ k`.
private theorem neg_sum_betaReg_le {Γ : Nat} (S : Fin Γ → Bool) (k : Nat)
    (hzero : ∀ j : Fin Γ, k ≤ j.1 → S j = false) :
    -∑ j : Fin Γ, betaReg 2 S j ≤ (2 : Int) ^ k - 1 := by
  have hneg_sum : -∑ j : Fin Γ, betaReg 2 S j ≤
      ∑ j : Fin Γ, if j.1 < k then (2 : Int) ^ j.1 else 0 := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j.1 < k
    · simp only [hj, ↓reduceIte, betaReg]
      split_ifs
      · simp
      · exact pow_nonneg (by norm_num) j.1
    · simp only [hj, ↓reduceIte, betaReg, hzero j (by omega), Bool.false_eq_true, neg_zero, le_refl]
  have hinj : (∑ j : Fin Γ, if j.1 < k then (2 : Int) ^ j.1 else 0) ≤
      ∑ m ∈ Finset.range k, (2 : Int) ^ m := by
    rw [← Finset.sum_filter]
    have himg : (∑ j ∈ Finset.univ.filter (fun j : Fin Γ => j.1 < k), (2 : Int) ^ j.1) =
        ∑ m ∈ (Finset.univ.filter (fun j : Fin Γ => j.1 < k)).image Fin.val, (2 : Int) ^ m :=
      (Finset.sum_image (f := fun m => (2 : Int) ^ m) (fun a _ b _ hab => Fin.ext hab)).symm
    rw [himg]; refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
      (fun _ _ _ => pow_nonneg (by norm_num) _)
    rcases Finset.mem_image.1 hm with ⟨j, hj, rfl⟩
    exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  linarith [sum_range_two_pow_int k]

/-- **Repaired `Lemma 7` (`max_p i_p = 0` vs. `1 ≤ max_p i_p` Split):** In every reachable
configuration `cfg` (`1 ≤ n`), `Φ(cfg) ≥ 0`. -/
theorem lemma7_nonneg {n Γ : Nat} (hn : 1 ≤ n) {cfg : LockCfg n Γ} (hreach : LockReachable cfg) :
    0 ≤ phi cfg := by
  obtain ⟨pact, hpact_act, _, hpact_zero⟩ := lemma6_active hn hreach
  have hα_pact := (alphaProc_of_not_line6Wait hpact_act).1
  have hother := sum_alphaProc_ge (Finset.univ.erase pact) cfg.proc
  have hcard : (Finset.univ.erase pact : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ pact), Finset.card_univ, Fintype.card_fin]
  have hnat : ((Finset.univ.erase pact : Finset (Fin n)).card : Int) = (n : Int) - 1 := by
    rw [hcard]; omega
  have hsplit := Finset.add_sum_erase Finset.univ (fun p => alphaProc (cfg.proc p))
    (Finset.mem_univ pact)
  have hbeta := neg_sum_betaReg_le cfg.S (cfg.proc pact).i hpact_zero
  have hphi : phi cfg = alphaProc (cfg.proc pact) +
      (∑ p ∈ Finset.univ.erase pact, alphaProc (cfg.proc p)) +
      (∑ j : Fin Γ, betaReg 2 cfg.S j) + ((n : Int) - 1) := by
    change (∑ p : Fin n, alphaProc (cfg.proc p)) + _ + _ = _; rw [← hsplit]
  linarith

/-- **`Lemma 8`:** In any reachable configuration `cfg` containing at least `2` processes in the
critical section (`2 ≤ csCount cfg`), `2^Γ ≤ Φ(cfg)`. -/
theorem lemma8_cs_two_phi_ge {n Γ : Nat} {cfg : LockCfg n Γ} (hreach : LockReachable cfg)
    (hcs : 2 ≤ csCount cfg) :
    (2 : Int) ^ Γ ≤ phi cfg := by
  obtain ⟨st, hinv, rfl⟩ := LockReachable.tracked hreach
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (show 1 < (csSet st.cfg).card from hcs)
  have hpcs : (st.cfg.proc p).pc = .cs := (Finset.mem_filter.1 hp).2
  have hqcs : (st.cfg.proc q).pc = .cs := (Finset.mem_filter.1 hq).2
  have hαp : alphaProc (st.cfg.proc p) = (2 : Int) ^ Γ - 1 :=
    alphaProc_cs hpcs ((hinv.proc_inv p).2.2.2.2.2.2.1 hpcs).1
  have hαq : alphaProc (st.cfg.proc q) = (2 : Int) ^ Γ - 1 :=
    alphaProc_cs hqcs ((hinv.proc_inv q).2.2.2.2.2.2.1 hqcs).1
  have hp_erase : q ∈ Finset.univ.erase p := Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ q⟩
  have hsum_alpha : ∑ r : Fin n, alphaProc (st.cfg.proc r) = alphaProc (st.cfg.proc p) +
      alphaProc (st.cfg.proc q) +
      ∑ r ∈ (Finset.univ.erase p).erase q, alphaProc (st.cfg.proc r) := by
    rw [← Finset.add_sum_erase Finset.univ (fun r => alphaProc (st.cfg.proc r)) (Finset.mem_univ p),
      ← Finset.add_sum_erase (Finset.univ.erase p) (fun r => alphaProc (st.cfg.proc r)) hp_erase]
    ring
  have hrest := sum_alphaProc_ge ((Finset.univ.erase p).erase q) st.cfg.proc
  have hcard : ((Finset.univ.erase p).erase q : Finset (Fin n)).card = n - 2 := by
    rw [Finset.card_erase_of_mem hp_erase, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ, Fintype.card_fin]; omega
  have hn2 : 2 ≤ n := by
    have hlt := q.isLt; have hne : p.1 ≠ q.1 := fun h => hpq (Fin.ext h); omega
  have hnat : (((Finset.univ.erase p).erase q : Finset (Fin n)).card : Int) = (n : Int) - 2 := by
    rw [hcard]; omega
  have hbeta := neg_sum_betaReg_le st.cfg.S Γ (fun j hj => absurd j.isLt (Nat.not_lt.2 hj))
  have hphi : phi st.cfg = (∑ r : Fin n, alphaProc (st.cfg.proc r)) +
      (∑ j : Fin Γ, betaReg 2 st.cfg.S j) + ((n : Int) - 1) := rfl
  rw [hphi, hsum_alpha, hαp, hαq]; linarith

/-- Total clears of any register `S_j` never exceeds `completedLocks`. -/
theorem sClears_le_completedLocks {n Γ : Nat} {st : TrackedState n Γ} (hinv : TrackedInv st)
    (j : Fin Γ) : st.sClears j ≤ st.completedLocks := by
  refine Finset.sum_le_sum fun p _ => ?_
  have h := (hinv.lock_inv p).2.2 j; omega

/-- Total completed `unlock()` calls never exceeds `completedLocks`. -/
theorem completedUnlocks_le_completedLocks {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) : st.completedUnlocks ≤ st.completedLocks := by
  refine Finset.sum_le_sum fun p _ => ?_
  have h := (hinv.lock_inv p).2.1; omega

/-- The critical-section count `csCount` never exceeds `completedLocks`. -/
theorem csCount_le_completedLocks {n Γ : Nat} {st : TrackedState n Γ} (hinv : TrackedInv st) :
    csCount st.cfg ≤ st.completedLocks := by
  unfold csCount csSet TrackedState.completedLocks; rw [Finset.card_filter]
  refine Finset.sum_le_sum fun p _ => ?_; have h := (hinv.lock_inv p).2.1
  by_cases hcs : (st.cfg.proc p).pc = .cs
  · simp only [hcs, true_or, ↓reduceIte] at h ⊢; omega
  · simp only [hcs, ↓reduceIte]; exact Nat.zero_le _

/-- Each process executes at most `2 * completedLocks` Case (3) exits (`Lemma 4` counting). -/
theorem case3Count_le_two_mul_completedLocks {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) : st.case3Count p ≤ 2 * st.completedLocks := by
  unfold TrackedState.case3Count
  have hc13 := hinv.case3_inv.2.1 p; have hc14 := hinv.case3_inv.2.2 p
  have h1 : st.case3_13 p ≤ st.completedLocks := by
    by_cases hΓ : 0 < Γ
    · simp only [hΓ, ↓reduceDIte] at hc13
      exact le_trans (by omega) (sClears_le_completedLocks hinv ⟨0, hΓ⟩)
    · simp only [hΓ, ↓reduceDIte] at hc13; omega
  have h2 : st.case3_14 p ≤ st.completedLocks := le_trans (by omega) (completedUnlocks_le_completedLocks hinv)
  omega

/-- Total Case (3) exits across all processes are at most `2 * n * completedLocks`. -/
theorem case3Total_le_two_mul_n_mul_completedLocks {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) : st.case3Total ≤ 2 * n * st.completedLocks := by
  calc ∑ p : Fin n, st.case3Count p ≤ ∑ _p : Fin n, (2 * st.completedLocks) :=
        Finset.sum_le_sum fun p _ => case3Count_le_two_mul_completedLocks hinv p
    _ = 2 * n * st.completedLocks := by simp [Finset.sum_const, smul_eq_mul]; ring

/-- Process `p` is inside the active wait loop (`i > 0` or entered lines 12–14 via `line 6`)
while its Case (3) exit tokens `canExitL13 p` and `aFresh p` are both still `false`. -/
def StrictLemma4Phase {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) : Prop :=
  st.canExitL13 p = false ∧
  ((((st.cfg.proc p).pc = .chooseRnd ∧ 0 < (st.cfg.proc p).i) ∨
      (st.cfg.proc p).pc = .line6 ∨
      ((st.cfg.proc p).pc = .waitA12 ∧ (st.cfg.proc p).fromLine6 = true)) ∨
    (((st.cfg.proc p).pc = .checkS013 ∨ (st.cfg.proc p).pc = .spinA14) ∧
      (st.cfg.proc p).fromLine6 = true ∧ st.aFresh p = false))

/-- A step `(q, rnd)` either clears `S_0` to `0` (`line 20` with `i = 1`) or writes a fresh
timestamp to `A` (`line 22`). -/
def HasS0RiseOrAWrite {n Γ : Nat} (st : TrackedState n Γ) (q : Fin n) (rnd : Bool) : Prop :=
  let ev := (stepLock st.cfg q rnd).2
  ev.s0Cleared = true ∨ ev.aWritten = true

/-- **Single-Step `Lemma 4` Gate:** Every Case (3) exit by `p` requires `canExitL13 p = true`
(at `line 13`) or `aFresh p = true` (at `line 14`). -/
theorem lemma4_case3_exit_requires_token {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (rnd : Bool)
    (hinc : st.case3Count p < (stepTracked st p rnd).case3Count p) :
    ((st.cfg.proc p).pc = .checkS013 ∧ st.canExitL13 p = true) ∨
    ((st.cfg.proc p).pc = .spinA14 ∧ st.aFresh p = true) := by
  have hp := hinv.proc_inv p
  cases hpc : (st.cfg.proc p).pc with
  | checkS013 =>
    have hΓ : 0 < Γ := (hp.2.2.2.2.1 hpc).1
    left
    refine ⟨rfl, ?_⟩
    by_contra hcanF
    have hcan : st.canExitL13 p = false := Bool.eq_false_iff.2 hcanF
    by_cases hS : st.cfg.S ⟨0, hΓ⟩
    · simp [stepTracked, stepLock, TrackedState.case3Count, hpc, hΓ, hS, mkStepEvent,
        beq_lockLine, beq_lockPC] at hinc
    · have hc3 : ¬ ((st.cfg.proc p).pc = .checkS013 ∧ (st.cfg.proc p).fromLine6 = true) := by
        intro hc
        obtain ⟨hΓ', hS'⟩ := hinv.case3_inv.1 p (Or.inr (Or.inr (Or.inr hc))) hcan
        exact absurd hS' (by simp [hS])
      have hfl : (st.cfg.proc p).fromLine6 = false := by
        by_contra hnt; exact hc3 ⟨hpc, Bool.eq_true_of_not_eq_false hnt⟩
      simp [stepTracked, stepLock, TrackedState.case3Count, hpc, hΓ, hS, hfl, mkStepEvent,
        beq_lockLine, beq_lockPC] at hinc
  | spinA14 =>
    have h6 := hp.2.2.2.2.2.1 hpc
    right
    refine ⟨rfl, ?_⟩
    by_contra hafF
    have haf : st.aFresh p = false := Bool.eq_false_iff.2 hafF
    have hA : st.cfg.A = (st.cfg.proc p).aLocal := (h6.2.2.2.1 haf).symm
    simp [stepTracked, stepLock, TrackedState.case3Count, hpc, hA, mkStepEvent,
      beq_lockLine, beq_lockPC] at hinc
  | remainder | chooseRnd | line6 | waitA12 | cs | unlockLoop | unlockWriteA =>
    have hce : (stepLock st.cfg p rnd).2.case3Exit = false := by
      simp only [stepLock, hpc]
      try split_ifs
      all_goals rfl
    simp only [stepTracked, TrackedState.case3Count, hce, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte] at hinc
    omega

-- Helper: `stepTracked` leaves another process `p ≠ q` unchanged.
private theorem stepTracked_other_proc {n Γ : Nat} (st : TrackedState n Γ)
    {p q : Fin n} (rnd : Bool) (hqp : q ≠ p) :
    (stepTracked st q rnd).cfg.proc p = st.cfg.proc p := by
  dsimp [stepTracked]; exact stepLock_other_proc st.cfg q p rnd hqp.symm

-- Helper: `stepTracked` leaves another process `p ≠ q`'s `case3Count` unchanged.
private theorem stepTracked_other_case3Count {n Γ : Nat} (st : TrackedState n Γ)
    {p q : Fin n} (rnd : Bool) (hqp : q ≠ p) :
    (stepTracked st q rnd).case3Count p = st.case3Count p := by
  dsimp [stepTracked, TrackedState.case3Count]
  split_ifs
  all_goals first | rfl | simp [incFin, hqp.symm]

-- Helper: single-step preservation of `StrictLemma4Phase` when `HasS0RiseOrAWrite` is false.
private theorem strictLemma4Phase_step {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) {p q : Fin n} {rnd : Bool}
    (hphase : StrictLemma4Phase st p) (hno : ¬ HasS0RiseOrAWrite st q rnd) :
    (stepTracked st q rnd).case3Count p = st.case3Count p ∧
      (((stepTracked st q rnd).cfg.proc p).pc = .cs ∨
        StrictLemma4Phase (stepTracked st q rnd) p) := by
  have hnoS0 : (stepLock st.cfg q rnd).2.s0Cleared = false := Bool.eq_false_iff.2 fun h => hno (Or.inl h)
  have hnoA : (stepLock st.cfg q rnd).2.aWritten = false := Bool.eq_false_iff.2 fun h => hno (Or.inr h)
  by_cases hqp : q = p
  · subst hqp; have hq := hinv.proc_inv q; rcases hphase with ⟨hcan, hkind⟩
    rcases hkind with (⟨hpc, hi0⟩ | hpc | ⟨hpc, hfl⟩) | ⟨hpc1314, hfl, haf⟩
    · have hi : (st.cfg.proc q).i < Γ := (hq.2.1 hpc).1; have hne0 : (st.cfg.proc q).i ≠ 0 := by omega
      cases rnd
      · by_cases hS : st.cfg.S ⟨(st.cfg.proc q).i, hi⟩
        · rw [stepTracked_chooseRnd_false_one st q hpc hi hS]
          exact ⟨rfl, Or.inr ⟨by simp [hne0, hcan], Or.inl (Or.inr (Or.inl (by simp [Function.update])))⟩⟩
        · rw [stepTracked_chooseRnd_false_zero st q hpc hi (Bool.eq_false_iff.2 hS)]
          exact ⟨rfl, Or.inr ⟨hcan, Or.inl (Or.inl ⟨by simp [Function.update, hne0], by simp [Function.update, hi0]⟩)⟩⟩
      · rw [stepTracked_chooseRnd_true st q hpc hi]
        by_cases htop : (st.cfg.proc q).i + 1 = Γ
        · exact ⟨rfl, Or.inl (by simp [Function.update, htop])⟩
        · exact ⟨rfl, Or.inr ⟨by simp [hne0, hcan], Or.inl (Or.inl ⟨by simp [Function.update, htop],
            by simp [Function.update]⟩)⟩⟩
    · rw [stepTracked_line6 st q rnd hpc]
      exact ⟨rfl, Or.inr ⟨hcan, Or.inl (Or.inr (Or.inr ⟨by simp [Function.update], by simp [Function.update]⟩))⟩⟩
    · rw [stepTracked_waitA12 st q rnd hpc]
      exact ⟨rfl, Or.inr ⟨hcan, Or.inr ⟨Or.inl (by simp [Function.update]), by simp [Function.update, hfl], by simp⟩⟩⟩
    · rcases hpc1314 with hpc | hpc
      · have hΓ : 0 < Γ := (hq.2.2.2.2.1 hpc).1
        obtain ⟨_, hS⟩ := hinv.case3_inv.1 q (Or.inr (Or.inr (Or.inr ⟨hpc, hfl⟩))) hcan
        rw [stepTracked_checkS013_true st q rnd hpc hΓ hS]
        exact ⟨rfl, Or.inr ⟨hcan, Or.inr ⟨Or.inr (by simp [Function.update]), by simp [Function.update, hfl], haf⟩⟩⟩
      · have hA : st.cfg.A = (st.cfg.proc q).aLocal := ((hq.2.2.2.2.2.1 hpc).2.2.2.1 haf).symm
        rw [stepTracked_spinA14_eq st q rnd hpc hA]
        exact ⟨rfl, Or.inr ⟨hcan, Or.inr ⟨Or.inr hpc, hfl, haf⟩⟩⟩
  · have hproc := stepTracked_other_proc st rnd hqp; have hc3 := stepTracked_other_case3Count st rnd hqp
    have hcan : (stepTracked st q rnd).canExitL13 p = false := by
      dsimp [stepTracked]; simp only [hnoS0, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp [Ne.symm hqp, hphase.1]
    have haf_eq : (stepTracked st q rnd).aFresh p = st.aFresh p := by
      dsimp [stepTracked]; simp only [hnoA, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp [Ne.symm hqp]
    refine ⟨hc3, Or.inr ⟨hcan, ?_⟩⟩
    rcases hphase.2 with (h | h | h) | ⟨h1, h2, h3⟩
    · exact Or.inl (Or.inl (by rwa [hproc]))
    · exact Or.inl (Or.inr (Or.inl (by rwa [hproc])))
    · exact Or.inl (Or.inr (Or.inr (by rwa [hproc])))
    · exact Or.inr ⟨by rwa [hproc], by rwa [hproc], by rwa [haf_eq]⟩

/-- **`Lemma 4` (Full Interval Statement):** Starting from `StrictLemma4Phase st p` under
`TrackedInv st`, along any trace `tr`, either some step executes `S_0 := 0` (`line 20`) or
`A := (p, seq)` (`line 22`), or `case3Count p` never increases and `p` either remains in
`StrictLemma4Phase` or has entered its critical-section / unlock exit (`cs`, `unlockLoop`, or
`unlockWriteA`). -/
theorem lemma4_s0_rise_or_a_change {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (hphase : StrictLemma4Phase st p)
    (tr : List (Fin n × Bool)) :
    (∃ (pref : List (Fin n × Bool)) (q : Fin n) (rnd : Bool) (suff : List (Fin n × Bool)),
      tr = pref ++ (q, rnd) :: suff ∧ HasS0RiseOrAWrite (runTrackedList st pref) q rnd) ∨
    ((runTrackedList st tr).case3Count p = st.case3Count p ∧
      (((runTrackedList st tr).cfg.proc p).pc = .cs ∨
        ((runTrackedList st tr).cfg.proc p).pc = .unlockLoop ∨
        ((runTrackedList st tr).cfg.proc p).pc = .unlockWriteA ∨
        StrictLemma4Phase (runTrackedList st tr) p)) := by
  have hcs_stay : ∀ (s : TrackedState n Γ) (r : List (Fin n × Bool)),
      ((s.cfg.proc p).pc = .cs ∨ (s.cfg.proc p).pc = .unlockLoop ∨
        (s.cfg.proc p).pc = .unlockWriteA) →
      (∃ (pref : List (Fin n × Bool)) (q' : Fin n) (rnd' : Bool) (suff : List (Fin n × Bool)),
        r = pref ++ (q', rnd') :: suff ∧ HasS0RiseOrAWrite (runTrackedList s pref) q' rnd') ∨
      ((runTrackedList s r).case3Count p = s.case3Count p ∧
        (((runTrackedList s r).cfg.proc p).pc = .cs ∨
          ((runTrackedList s r).cfg.proc p).pc = .unlockLoop ∨
          ((runTrackedList s r).cfg.proc p).pc = .unlockWriteA)) := by
    intro s r hs; induction r generalizing s with
    | nil => exact Or.inr ⟨rfl, hs⟩
    | cons hd rest ih =>
      rcases hd with ⟨q', rnd'⟩
      by_cases hfire : HasS0RiseOrAWrite s q' rnd'
      · exact Or.inl ⟨[], q', rnd', rest, rfl, hfire⟩
      · have hstep : (stepTracked s q' rnd').case3Count p = s.case3Count p ∧
            (((stepTracked s q' rnd').cfg.proc p).pc = .cs ∨
              ((stepTracked s q' rnd').cfg.proc p).pc = .unlockLoop ∨
              ((stepTracked s q' rnd').cfg.proc p).pc = .unlockWriteA) := by
          by_cases hqp : q' = p
          · subst hqp; rcases hs with hpc | hpc | hpc
            · rw [stepTracked_cs s q' rnd' hpc]; refine ⟨rfl, ?_⟩
              by_cases hΓ : 0 < Γ
              · exact Or.inr (Or.inl (by simp [Function.update, hΓ]))
              · exact Or.inr (Or.inr (by simp [Function.update, hΓ]))
            · by_cases hi : 0 < (s.cfg.proc q').i ∧ (s.cfg.proc q').i - 1 < Γ
              · rw [stepTracked_unlockLoop s q' rnd' hpc hi]; refine ⟨rfl, ?_⟩
                by_cases hi1 : (s.cfg.proc q').i - 1 = 0
                · exact Or.inr (Or.inr (by simp [Function.update, hi1]))
                · exact Or.inr (Or.inl (by simp [Function.update, hi1]))
              · have hce : (stepLock s.cfg q' rnd').2.case3Exit = false := by
                  simp only [stepLock, hpc, hi, ↓reduceDIte]; rfl
                exact ⟨by simp only [stepTracked, TrackedState.case3Count, hce, Bool.and_false,
                    Bool.false_eq_true, ↓reduceIte],
                  Or.inr (Or.inr (by simp [stepTracked, stepLock, hpc, hi]))⟩
            · simp [HasS0RiseOrAWrite, stepLock, hpc, mkStepEvent] at hfire
          · refine ⟨stepTracked_other_case3Count s rnd' hqp, ?_⟩
            rw [stepTracked_other_proc s rnd' hqp]; exact hs
        rcases ih (stepTracked s q' rnd') hstep.2 with ⟨pref, q'', rnd'', suff, rfl, hf⟩ | ⟨hc3', hfin⟩
        · exact Or.inl ⟨(q', rnd') :: pref, q'', rnd'', suff, rfl, hf⟩
        · exact Or.inr ⟨by dsimp [runTrackedList]; rw [hc3', hstep.1], hfin⟩
  induction tr generalizing st with
  | nil => exact Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hphase))⟩
  | cons hd rest ih =>
    rcases hd with ⟨q, rnd⟩
    by_cases hfire : HasS0RiseOrAWrite st q rnd
    · exact Or.inl ⟨[], q, rnd, rest, rfl, hfire⟩
    · obtain ⟨hc3, hnext⟩ := strictLemma4Phase_step hinv hphase hfire
      rcases hnext with hcs | hphase'
      · rcases hcs_stay (stepTracked st q rnd) rest (Or.inl hcs) with
          ⟨pref, q', rnd', suff, rfl, hf⟩ | ⟨hc3', hfin⟩
        · exact Or.inl ⟨(q, rnd) :: pref, q', rnd', suff, rfl, hf⟩
        · refine Or.inr ⟨by dsimp [runTrackedList]; rw [hc3', hc3], ?_⟩
          rcases hfin with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
      · rcases ih (stepTracked_inv hinv q rnd) hphase' with
          ⟨pref, q', rnd', suff, rfl, hf⟩ | ⟨hc3', hfin⟩
        · exact Or.inl ⟨(q, rnd) :: pref, q', rnd', suff, rfl, hf⟩
        · exact Or.inr ⟨by dsimp [runTrackedList]; rw [hc3', hc3], hfin⟩

/-- **Explicit Refutation of Literal `Lemma 6` Proof Claim:** At `n = 2, Γ = 3`, a reachable
`chooseRnd -> line6` step decrements `i_0` from `2` to `0` across `j = 1` (while `S_1 = true`)
without executing `line 20`. -/
theorem lemma6_literal_jump_witness :
    let pref : List (Fin 2 × Bool) :=
      [(0, false), (0, true), (0, true), (1, false), (1, true), (1, true), (1, true)]
    let cfg : LockCfg 2 3 := execLockCfg pref
    let res := stepLock cfg 0 false
    LockReachable cfg ∧
      (cfg.proc 0).pc = .chooseRnd ∧
      (cfg.proc 0).i = 2 ∧
      cfg.S ⟨1, by decide⟩ = true ∧
      (res.1.proc 0).pc = .line6 ∧
      (stepLock res.1 0 false).1.proc 0 =
        ⟨.waitA12, 0, true, (cfg.proc 0).aLocal, (cfg.proc 0).seq⟩ := by
  refine ⟨⟨_, rfl⟩, by decide⟩

/-- **Explicit Witness for `Lemma 7` `max_p i_p = 0` Gap:** At `n = 2, Γ = 1`, there exists
a reachable configuration with `max_p i_p = 0` where `p_max = 0` is in `line6` (`α(0) = -1 < 0`)
while `p = 1` is active at `unlockWriteA` (`α(1) = 0`), verifying repaired `Lemma 7` (`Φ = 0`). -/
theorem lemma7_max_i_zero_line6_witness :
    let tr : List (Fin 2 × Bool) :=
      [(0, false), (1, false), (1, true), (0, false), (1, false), (1, false)]
    let cfg : LockCfg 2 1 := execLockCfg tr
    LockReachable cfg ∧
      (∀ p : Fin 2, (cfg.proc p).i = 0) ∧
      (cfg.proc 0).pc = .line6 ∧
      alphaProc (cfg.proc 0) < (2 : Int) ^ (cfg.proc 0).i - 1 ∧
      isLine6Wait (cfg.proc 1) = false ∧
      phi cfg = 0 := by
  refine ⟨⟨_, rfl⟩, by decide⟩

/-- **Negative Control (`w = 1` and `w_β > w_α`):** Setting `w = 1` violates both `Lemma 7`
(`Φ_{1,1} = -1 < 0` at `n = 2, Γ = 1`) and `Lemma 8` (`Φ_{1,1} = 0 < 2^1` when `csCount = 2`),
and `w_α = 2, w_β = 4` also violates `Lemma 7` (`Φ_{2,4} = -3 < 0` at `n = 1, Γ = 1`). -/
theorem w_eq_one_negative_controls :
    (let cfg : LockCfg 2 1 := execLockCfg [(0, false), (1, false), (0, true), (1, false)];
      LockReachable cfg ∧ phiW 1 1 cfg < 0 ∧ phiW 1 2 cfg < 0 ∧ 0 ≤ phi cfg) ∧
    (let cfg : LockCfg 2 1 := execLockCfg [(0, false), (1, false), (0, true), (1, true)];
      LockReachable cfg ∧ csCount cfg = 2 ∧ phiW 1 1 cfg < (2 : Int) ^ 1 ∧ (2 : Int) ^ 1 ≤ phi cfg) ∧
    (let cfg : LockCfg 1 2 := execLockCfg [(0, false), (0, true), (0, true)];
      LockReachable cfg ∧ phiW 2 4 cfg < 0 ∧ 0 ≤ phi cfg) := by
  exact ⟨⟨⟨_, rfl⟩, by decide⟩, ⟨⟨_, rfl⟩, by decide⟩, ⟨⟨_, rfl⟩, by decide⟩⟩

/-! ## Section 5: Finite-Horizon Adaptive Adversary Trees and Repaired `Lemma 5` -/

/-- Finite-horizon weak adaptive scheduler tree over `n` processes: at each internal node, the
scheduler picks `p : Fin n` (adaptively to past outcomes, independent of the current fair coin
flip `rnd ∈ {true, false}`). -/
inductive SchedTree (n : Nat)
  | stop
  | node (p : Fin n) (head tail : SchedTree n)
  deriving DecidableEq, Repr

/-- Exact finite-horizon expected value over `ℚ` of `f` under scheduler `t` starting from `s`. -/
def expectTree {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (f : S → Rat) : SchedTree n → S → Rat
  | .stop, s => f s
  | .node p head tail, s =>
      (expectTree step f head (step s p true) + expectTree step f tail (step s p false)) / 2

/-- Exact finite-horizon probability over `ℚ` that leaf predicate `pred` holds under `t`. -/
def probTree {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (pred : S → Bool) (t : SchedTree n) (s : S) : Rat :=
  expectTree step (fun s' => if pred s' then 1 else 0) t s

/-- Every leaf reached by scheduler `t` from `s` satisfies predicate `Q`. -/
def allLeavesSat {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (Q : S → Prop) : SchedTree n → S → Prop
  | .stop, s => Q s
  | .node p head tail, s =>
      allLeavesSat step Q head (step s p true) ∧ allLeavesSat step Q tail (step s p false)

/-- Expectation is monotone along any `step`-invariant predicate `P`. -/
theorem expectTree_mono {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (P : S → Prop) (hinv : ∀ s p rnd, P s → P (step s p rnd))
    (f g : S → Rat) (hfg : ∀ s, P s → f s ≤ g s)
    (t : SchedTree n) {s : S} (hs : P s) : expectTree step f t s ≤ expectTree step g t s := by
  induction t generalizing s with
  | stop => exact hfg s hs
  | node p head tail ih1 ih2 =>
    dsimp [expectTree]; linarith [ih1 (hinv s p true hs), ih2 (hinv s p false hs)]

/-- Expectation of a constant `c` equals `c`. -/
theorem expectTree_const {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (c : Rat) (t : SchedTree n) (s : S) : expectTree step (fun _ => c) t s = c := by
  induction t generalizing s with
  | stop => rfl
  | node p head tail ih1 ih2 => dsimp [expectTree]; rw [ih1 (step s p true), ih2 (step s p false)]; ring

/-- Expectation is non-negative when `f` is non-negative on `P`-states. -/
theorem expectTree_nonneg {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (P : S → Prop) (hinv : ∀ s p rnd, P s → P (step s p rnd))
    (f : S → Rat) (hf : ∀ s, P s → 0 ≤ f s)
    (t : SchedTree n) {s : S} (hs : P s) : 0 ≤ expectTree step f t s := by
  linarith [expectTree_const step 0 t s, expectTree_mono step P hinv (fun _ => 0) f hf t hs]

/-- Additivity of `expectTree`. -/
theorem expectTree_add {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (f g : S → Rat) (t : SchedTree n) (s : S) :
    expectTree step (fun s' => f s' + g s') t s = expectTree step f t s + expectTree step g t s := by
  induction t generalizing s with
  | stop => rfl
  | node p head tail ih1 ih2 => dsimp [expectTree]; rw [ih1 (step s p true), ih2 (step s p false)]; ring

/-- Subtractability of `expectTree`. -/
theorem expectTree_sub {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (f g : S → Rat) (t : SchedTree n) (s : S) :
    expectTree step (fun s' => f s' - g s') t s = expectTree step f t s - expectTree step g t s := by
  induction t generalizing s with
  | stop => rfl
  | node p head tail ih1 ih2 => dsimp [expectTree]; rw [ih1 (step s p true), ih2 (step s p false)]; ring

/-- Constant scaling of `expectTree`. -/
theorem expectTree_const_mul {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (c : Rat) (f : S → Rat) (t : SchedTree n) (s : S) :
    expectTree step (fun s' => c * f s') t s = c * expectTree step f t s := by
  induction t generalizing s with
  | stop => rfl
  | node p head tail ih1 ih2 => dsimp [expectTree]; rw [ih1 (step s p true), ih2 (step s p false)]; ring

/-- Every scheduler probability lies in `[0, 1]`. -/
theorem probTree_nonneg {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (pred : S → Bool) (t : SchedTree n) (s : S) : 0 ≤ probTree step pred t s :=
  expectTree_nonneg step (fun _ => True) (fun _ _ _ _ => trivial) _
    (fun s' _ => by split_ifs <;> norm_num) t (s := s) trivial

/-- Every scheduler probability is at most `1`. -/
theorem probTree_le_one {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (pred : S → Bool) (t : SchedTree n) (s : S) : probTree step pred t s ≤ 1 := by
  have hle := expectTree_mono step (fun _ => True) (fun _ _ _ _ => trivial)
    (fun s' => if pred s' then (1 : Rat) else 0) (fun _ => (1 : Rat))
    (fun s' _ => by split_ifs <;> norm_num) t (s := s) trivial
  rwa [expectTree_const] at hle

/-- Finite union bound for `probTree`. -/
theorem probTree_union {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (p q : S → Bool) (t : SchedTree n) (s : S) :
    probTree step (fun s' => p s' || q s') t s ≤ probTree step p t s + probTree step q t s := by
  unfold probTree; rw [← expectTree_add]
  exact expectTree_mono step (fun _ => True) (fun _ _ _ _ => trivial) _ _
    (fun s' _ => by cases hp : p s' <;> cases hq : q s' <;> simp [hp, hq]) t (s := s) trivial

/-- **Exact `ℚ` Markov Inequality:** If `f ≥ 0` on `P`-states and `M ≤ f` wherever `pred = true`,
then `M * probTree step pred t s ≤ expectTree step f t s`. -/
theorem markov_probTree {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (P : S → Prop) (hinv : ∀ s p rnd, P s → P (step s p rnd))
    (f : S → Rat) (pred : S → Bool) (M : Rat) (_hM : 0 ≤ M)
    (hf : ∀ s, P s → 0 ≤ f s) (hpred : ∀ s, P s → pred s = true → M ≤ f s)
    (t : SchedTree n) {s : S} (hs : P s) :
    M * probTree step pred t s ≤ expectTree step f t s := by
  unfold probTree; rw [← expectTree_const_mul]
  refine expectTree_mono step P hinv _ f (fun s' hs' => ?_) t hs
  by_cases hp : pred s' <;> simp [hp, hpred, hf, hs']

/-- **Supermartingale Expectation Bound:** If `g` has non-positive expected one-step drift on
every `P`-state, then `expectTree step g t s ≤ g s`. -/
theorem expectTree_supermartingale {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (P : S → Prop) (hinv : ∀ s p rnd, P s → P (step s p rnd))
    (g : S → Rat) (hg : ∀ s p, P s → (g (step s p true) + g (step s p false)) / 2 ≤ g s)
    (t : SchedTree n) {s : S} (hs : P s) : expectTree step g t s ≤ g s := by
  induction t generalizing s with
  | stop => exact le_refl _
  | node p head tail ih1 ih2 =>
    dsimp [expectTree]; linarith [ih1 (hinv s p true hs), ih2 (hinv s p false hs), hg s p hs]

/-- If every leaf of `t` satisfies `Q`, then `expectTree` of any `ℚ`-valued upper bound `f ≤ B` on
`Q` is bounded by `B`. -/
theorem expectTree_le_of_allLeavesSat {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (P : S → Prop) (hinv : ∀ s p rnd, P s → P (step s p rnd))
    (Q : S → Prop) (f : S → Rat) (B : Rat) (hf : ∀ s, P s → Q s → f s ≤ B)
    (t : SchedTree n) {s : S} (hs : P s) (hq : allLeavesSat step Q t s) :
    expectTree step f t s ≤ B := by
  induction t generalizing s with
  | stop => exact hf s hs hq
  | node p head tail ih1 ih2 =>
    dsimp [expectTree]; linarith [ih1 (hinv s p true hs) hq.1, ih2 (hinv s p false hs) hq.2]

/-- Adjusted potential `Φ_adj(st) = Φ(st.cfg) - st.case3Total`, subtracting Case (3) exits so
that `Φ_adj` is an exact supermartingale at every step of `Lock(Γ)`. -/
def phiAdj {n Γ : Nat} (st : TrackedState n Γ) : Int :=
  phi st.cfg - (st.case3Total : Int)

-- Helper: `∑ q, w q = (∑ q, v q) - v p + w p` when `w` agrees with `v` off `p`.
private theorem sum_update_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : ι → Int) (p : ι) (hc : ∀ q, q ≠ p → w q = v q) :
    ∑ q : ι, w q = (∑ q : ι, v q) - v p + w p := by
  have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ p)
  have h2 := Finset.add_sum_erase Finset.univ v (Finset.mem_univ p)
  have hcongr : ∑ q ∈ Finset.univ.erase p, w q = ∑ q ∈ Finset.univ.erase p, v q :=
    Finset.sum_congr rfl fun q hq => hc q (Finset.ne_of_mem_erase hq)
  rw [hcongr] at h1; linarith

-- Helper: `phiW` expressed via single-process update at `p`.
private theorem sum_update_proc_alpha {n : Nat} (f : Fin n → ProcState n) (p : Fin n)
    (sp' : ProcState n) :
    ∑ q : Fin n, alphaProc (Function.update f p sp' q) =
      (∑ q : Fin n, alphaProc (f q)) - alphaProc (f p) + alphaProc sp' := by
  simpa [Function.update_self] using sum_update_erase (fun q => alphaProc (f q))
    (fun q => alphaProc (Function.update f p sp' q)) p (fun q hq => by rw [Function.update_of_ne hq])

-- Helper: `betaReg 2` sum under single-register update at `j`.
private theorem sum_update_betaReg {Γ : Nat} (S : Fin Γ → Bool) (j : Fin Γ) (v : Bool) :
    ∑ k : Fin Γ, betaReg 2 (Function.update S j v) k =
      (∑ k : Fin Γ, betaReg 2 S k) - betaReg 2 S j + betaReg 2 (Function.update S j v) j :=
  sum_update_erase (betaReg 2 S) (betaReg 2 (Function.update S j v)) j
    (fun k hk => by rw [betaReg, Function.update_of_ne hk]; rfl)

-- Helper: `case3Total` update for `incFin` on `case3_13`.
private theorem sum_case3_step_13 {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) :
    (∑ q : Fin n, (incFin st.case3_13 p 1 q + st.case3_14 q)) = st.case3Total + 1 := by
  unfold TrackedState.case3Total TrackedState.case3Count
  simp only [Finset.sum_add_distrib, sum_incFin]; ring

-- Helper: `case3Total` update for `incFin` on `case3_14`.
private theorem sum_case3_step_14 {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) :
    (∑ q : Fin n, (st.case3_13 q + incFin st.case3_14 p 1 q)) = st.case3Total + 1 := by
  unfold TrackedState.case3Total TrackedState.case3Count
  simp only [Finset.sum_add_distrib, sum_incFin]; ring

-- Helper: `phi` under updating process `p`'s local state.
private theorem phi_upd_proc {n Γ : Nat} (cfg : LockCfg n Γ) (p : Fin n) (sp' : ProcState n)
    (A' : AVal n) (cv' : Fin n → LockReg Γ → Bool) :
    phi ⟨cfg.S, A', Function.update cfg.proc p sp', cv'⟩ =
      phi cfg - alphaProc (cfg.proc p) + alphaProc sp' := by
  change (∑ q : Fin n, alphaProc (Function.update cfg.proc p sp' q)) +
      (∑ k : Fin Γ, betaReg 2 cfg.S k) + ((n : Int) - 1) = _
  rw [sum_update_proc_alpha]
  have hbase : phi cfg = (∑ q : Fin n, alphaProc (cfg.proc q)) +
      (∑ k : Fin Γ, betaReg 2 cfg.S k) + ((n : Int) - 1) := rfl
  linarith

-- Helper: `phi` under updating both `S_j` and process `p`'s local state.
private theorem phi_upd_S_proc {n Γ : Nat} (cfg : LockCfg n Γ) (p : Fin n) (sp' : ProcState n)
    (j : Fin Γ) (v : Bool) (A' : AVal n) (cv' : Fin n → LockReg Γ → Bool) :
    phi ⟨Function.update cfg.S j v, A', Function.update cfg.proc p sp', cv'⟩ =
      phi cfg - alphaProc (cfg.proc p) + alphaProc sp' -
        betaReg 2 cfg.S j + betaReg 2 (Function.update cfg.S j v) j := by
  change (∑ q : Fin n, alphaProc (Function.update cfg.proc p sp' q)) +
      (∑ k : Fin Γ, betaReg 2 (Function.update cfg.S j v) k) + ((n : Int) - 1) = _
  rw [sum_update_proc_alpha, sum_update_betaReg]
  have hbase : phi cfg = (∑ q : Fin n, alphaProc (cfg.proc q)) +
      (∑ k : Fin Γ, betaReg 2 cfg.S k) + ((n : Int) - 1) := rfl
  linarith

-- Helper: `phiAdj` invariance when only `cfg.proc p` changes with equal `alphaProc`.
private theorem phiAdj_eq_of_proc {n Γ : Nat} {st st' : TrackedState n Γ} (p : Fin n)
    (sp' : ProcState n) (hS : st'.cfg.S = st.cfg.S)
    (hproc : st'.cfg.proc = Function.update st.cfg.proc p sp')
    (hc3 : st'.case3Total = st.case3Total)
    (hα : alphaProc sp' = alphaProc (st.cfg.proc p)) :
    phiAdj st' = phiAdj st := by
  have hφ : phi st'.cfg = phi st.cfg := by
    change (∑ q : Fin n, alphaProc (st'.cfg.proc q)) +
        (∑ k : Fin Γ, betaReg 2 st'.cfg.S k) + ((n : Int) - 1) = _
    rw [hproc, hS, sum_update_proc_alpha, hα]
    have hbase : phi st.cfg = (∑ q : Fin n, alphaProc (st.cfg.proc q)) +
        (∑ k : Fin Γ, betaReg 2 st.cfg.S k) + ((n : Int) - 1) := rfl
    linarith
  simp [phiAdj, hφ, hc3]

-- Helper: `phiAdj` change when `pc = .chooseRnd`.
private theorem phiAdj_step_chooseRnd_sum {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (hpc : (st.cfg.proc p).pc = .chooseRnd) :
    phiAdj (stepTracked st p true) + phiAdj (stepTracked st p false) = 2 * phiAdj st := by
  have hp := (hinv.proc_inv p).2.1 hpc; have hi : (st.cfg.proc p).i < Γ := hp.1
  set j : Fin Γ := ⟨(st.cfg.proc p).i, hi⟩
  have hα0 : alphaProc (st.cfg.proc p) = (2 : Int) ^ (st.cfg.proc p).i - 1 := by
    simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC, hpc, hp.2]
  have hT_phi : phi (stepTracked st p true).cfg = phi st.cfg + (2 : Int) ^ (st.cfg.proc p).i +
      (if st.cfg.S j then 0 else -((2 : Int) ^ (st.cfg.proc p).i)) := by
    rw [stepTracked_chooseRnd_true st p hpc hi]; dsimp only; rw [phi_upd_S_proc st.cfg]
    have hα1 : alphaProc ⟨if (st.cfg.proc p).i + 1 = Γ then .cs else .chooseRnd,
        (st.cfg.proc p).i + 1, false, (st.cfg.proc p).aLocal, (st.cfg.proc p).seq⟩ =
        (2 : Int) ^ ((st.cfg.proc p).i + 1) - 1 := by
      by_cases htop : (st.cfg.proc p).i + 1 = Γ <;>
        simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC, htop]
    have hpow : (2 : Int) ^ ((st.cfg.proc p).i + 1) =
        2 * (2 : Int) ^ (st.cfg.proc p).i := pow_succ' 2 _
    have hbeta : betaReg 2 (Function.update st.cfg.S j true) j - betaReg 2 st.cfg.S j =
        if st.cfg.S j then 0 else -((2 : Int) ^ (st.cfg.proc p).i) := by
      by_cases hSv : st.cfg.S j <;> simp [betaReg, Function.update_self, hSv, j]
    rw [hα1, hα0]; linarith
  have hc3T : (stepTracked st p true).case3Total = st.case3Total := by
    rw [stepTracked_chooseRnd_true st p hpc hi]; rfl
  by_cases hSv : st.cfg.S j
  · have hF_phi : phi (stepTracked st p false).cfg = phi st.cfg - (2 : Int) ^ (st.cfg.proc p).i := by
      rw [stepTracked_chooseRnd_false_one st p hpc hi hSv]; dsimp only; rw [phi_upd_proc st.cfg]
      have hα1 : alphaProc ⟨.line6, (st.cfg.proc p).i, true, (st.cfg.proc p).aLocal,
          (st.cfg.proc p).seq⟩ = -1 := by simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC]
      rw [hα0, hα1]; ring
    have hc3F : (stepTracked st p false).case3Total = st.case3Total := by
      rw [stepTracked_chooseRnd_false_one st p hpc hi hSv]; rfl
    simp only [phiAdj, hc3T, hc3F, hT_phi, hF_phi, hSv, ↓reduceIte]; ring
  · have hSF : st.cfg.S j = false := Bool.eq_false_iff.2 hSv
    have hF_phi : phi (stepTracked st p false).cfg = phi st.cfg := by
      rw [stepTracked_chooseRnd_false_zero st p hpc hi hSF]; dsimp only; rw [phi_upd_proc st.cfg]
      have hα1 : alphaProc ⟨if (st.cfg.proc p).i = 0 then .waitA12 else .chooseRnd,
          (st.cfg.proc p).i, false, (st.cfg.proc p).aLocal, (st.cfg.proc p).seq⟩ =
          (2 : Int) ^ (st.cfg.proc p).i - 1 := by
        by_cases hi0 : (st.cfg.proc p).i = 0 <;>
          simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC, hi0]
      rw [hα0, hα1]; ring
    have hc3F : (stepTracked st p false).case3Total = st.case3Total := by
      rw [stepTracked_chooseRnd_false_zero st p hpc hi hSF]; rfl
    simp only [phiAdj, hc3T, hc3F, hT_phi, hF_phi, hSv, Bool.false_eq_true, ↓reduceIte]; ring

/-- **Exact `Φ_adj` Supermartingale Step Lemma:** For every `TrackedInv` state `st` and every
scheduled process `p`, `Φ_adj` has non-positive expected drift in `ℤ` (and hence in `ℚ`). -/
theorem phiAdj_step_sum_le {n Γ : Nat} {st : TrackedState n Γ} (hinv : TrackedInv st)
    (p : Fin n) :
    phiAdj (stepTracked st p true) + phiAdj (stepTracked st p false) ≤ 2 * phiAdj st := by
  have hp := hinv.proc_inv p
  have hconst : ∀ f : Bool → Prop, (∀ rnd, phiAdj (stepTracked st p rnd) = phiAdj st) →
      phiAdj (stepTracked st p true) + phiAdj (stepTracked st p false) ≤ 2 * phiAdj st := by
    intro _ h; rw [h true, h false]; omega
  cases hpc : (st.cfg.proc p).pc with
  | chooseRnd => exact le_of_eq (phiAdj_step_chooseRnd_sum hinv p hpc)
  | remainder =>
    refine hconst (fun _ => True) fun rnd => ?_
    have hα0 : alphaProc (st.cfg.proc p) = 0 := by
      simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC, hpc, (hp.1 hpc).1, (hp.1 hpc).2]
    by_cases hΓ : 0 < Γ
    · rw [stepTracked_remainder_pos st p rnd hpc hΓ]
      exact phiAdj_eq_of_proc p _ rfl rfl rfl (by rw [hα0]; simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC])
    · rw [stepTracked_remainder_zero st p rnd hpc hΓ]
      exact phiAdj_eq_of_proc p _ rfl rfl rfl (by rw [hα0]; simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC])
  | line6 =>
    refine hconst (fun _ => True) fun rnd => ?_; rw [stepTracked_line6 st p rnd hpc]
    exact phiAdj_eq_of_proc p _ rfl rfl rfl (by simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC, hpc])
  | waitA12 =>
    refine hconst (fun _ => True) fun rnd => ?_; have hi0 := (hp.2.2.2.1 hpc).2
    rw [stepTracked_waitA12 st p rnd hpc]
    exact phiAdj_eq_of_proc p _ rfl rfl rfl (by
      by_cases hfl : (st.cfg.proc p).fromLine6 <;>
        simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC, hpc, hi0, hfl])
  | checkS013 =>
    refine hconst (fun _ => True) fun rnd => ?_; have h5 := hp.2.2.2.2.1 hpc
    by_cases hS : st.cfg.S ⟨0, h5.1⟩
    · rw [stepTracked_checkS013_true st p rnd hpc h5.1 hS]
      exact phiAdj_eq_of_proc p _ rfl rfl rfl (by
        by_cases hfl : (st.cfg.proc p).fromLine6 <;>
          simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC, hpc, h5.2.1, hfl])
    · have hSF : st.cfg.S ⟨0, h5.1⟩ = false := Bool.eq_false_iff.2 hS
      have hc3 : (stepTracked st p rnd).case3Total =
          st.case3Total + (if (st.cfg.proc p).fromLine6 then 1 else 0) := by
        rw [stepTracked_checkS013_false st p rnd hpc h5.1 hSF]
        by_cases hfl : (st.cfg.proc p).fromLine6
        · simp only [TrackedState.case3Total, TrackedState.case3Count, hfl, ↓reduceIte]
          exact sum_case3_step_13 st p
        · simp [hfl]; rfl
      have hφ : phi (stepTracked st p rnd).cfg =
          phi st.cfg + (if (st.cfg.proc p).fromLine6 then 1 else 0) := by
        rw [stepTracked_checkS013_false st p rnd hpc h5.1 hSF]; dsimp only; rw [phi_upd_proc st.cfg]
        by_cases hfl : (st.cfg.proc p).fromLine6 <;>
          simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC, hpc, h5.2.1, hfl]
      simp [phiAdj, hφ, hc3]
  | spinA14 =>
    refine hconst (fun _ => True) fun rnd => ?_; have hi0 := (hp.2.2.2.2.2.1 hpc).2.1
    by_cases hA : st.cfg.A = (st.cfg.proc p).aLocal
    · rw [stepTracked_spinA14_eq st p rnd hpc hA]; rfl
    · have hc3 : (stepTracked st p rnd).case3Total =
          st.case3Total + (if (st.cfg.proc p).fromLine6 then 1 else 0) := by
        rw [stepTracked_spinA14_ne st p rnd hpc hA]
        by_cases hfl : (st.cfg.proc p).fromLine6
        · simp only [TrackedState.case3Total, TrackedState.case3Count, hfl, ↓reduceIte]
          exact sum_case3_step_14 st p
        · simp [hfl]; rfl
      have hφ : phi (stepTracked st p rnd).cfg =
          phi st.cfg + (if (st.cfg.proc p).fromLine6 then 1 else 0) := by
        rw [stepTracked_spinA14_ne st p rnd hpc hA]; dsimp only; rw [phi_upd_proc st.cfg]
        by_cases hfl : (st.cfg.proc p).fromLine6 <;>
          simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC, hpc, hi0, hfl]
      simp [phiAdj, hφ, hc3]
  | cs =>
    refine hconst (fun _ => True) fun rnd => ?_; have hcs := hp.2.2.2.2.2.2.1 hpc
    rw [stepTracked_cs st p rnd hpc]
    exact phiAdj_eq_of_proc p _ rfl rfl rfl (by
      by_cases hΓ : 0 < Γ <;>
        simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC, hpc, hcs.1, hcs.2, hΓ])
  | unlockLoop =>
    have h1 : ∀ rnd : Bool, phiAdj (stepTracked st p rnd) ≤ phiAdj st := fun rnd => by
      have hul := hp.2.2.2.2.2.2.2.1 hpc
      have hhi : 0 < (st.cfg.proc p).i ∧ (st.cfg.proc p).i - 1 < Γ := by omega
      set j : Fin Γ := ⟨(st.cfg.proc p).i - 1, hhi.2⟩
      rw [stepTracked_unlockLoop st p rnd hpc hhi]; refine sub_le_sub_right ?_ _; dsimp only
      rw [phi_upd_S_proc st.cfg]
      have hα0 : alphaProc (st.cfg.proc p) = (2 : Int) ^ (st.cfg.proc p).i - 1 := by
        simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC, hpc, hul.2.2]
      have hα1 : alphaProc ⟨if (st.cfg.proc p).i - 1 = 0 then .unlockWriteA else .unlockLoop,
          (st.cfg.proc p).i - 1, false, (st.cfg.proc p).aLocal, (st.cfg.proc p).seq⟩ =
          (2 : Int) ^ ((st.cfg.proc p).i - 1) - 1 := by
        by_cases hi1 : (st.cfg.proc p).i - 1 = 0 <;>
          simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC, hi1]
      have hpow : (2 : Int) ^ (st.cfg.proc p).i = 2 * (2 : Int) ^ ((st.cfg.proc p).i - 1) := by
        have hsuc : (st.cfg.proc p).i = ((st.cfg.proc p).i - 1) + 1 := by omega
        conv_lhs => rw [hsuc, pow_succ']
      have hbeta : betaReg 2 (Function.update st.cfg.S j false) j - betaReg 2 st.cfg.S j ≤
          (2 : Int) ^ ((st.cfg.proc p).i - 1) := by
        by_cases hSv : st.cfg.S j <;> simp [betaReg, Function.update_self, hSv, j]
      rw [hα0, hα1]; linarith
    linarith [h1 true, h1 false]
  | unlockWriteA =>
    refine hconst (fun _ => True) fun rnd => ?_; have hua := hp.2.2.2.2.2.2.2.2 hpc
    rw [stepTracked_unlockWriteA st p rnd hpc]
    exact phiAdj_eq_of_proc p _ rfl rfl rfl
      (by simp [alphaProc, alphaProcW, isLine6Wait, beq_lockPC, hpc, hua.1, hua.2])

/-- Expected `Φ_adj` does not increase under any `SchedTree n` starting from a `TrackedInv`
state. -/
theorem expectTree_phiAdj_le {n Γ : Nat} (t : SchedTree n) {st : TrackedState n Γ}
    (hinv : TrackedInv st) :
    expectTree stepTracked (fun s => (phiAdj s : Rat)) t st ≤ (phiAdj st : Rat) := by
  refine expectTree_supermartingale stepTracked TrackedInv (fun _ p rnd h => stepTracked_inv h p rnd)
    _ (fun s p hs => ?_) t hinv
  have hrat : (phiAdj (stepTracked s p true) : Rat) + (phiAdj (stepTracked s p false) : Rat) ≤
      2 * (phiAdj s : Rat) := by exact_mod_cast phiAdj_step_sum_le hs p
  linarith

/-- **Repaired `Lemma 5` (General Expected-Locks Form):** Starting from `initTrackedState n Γ`,
for any weak adaptive scheduler `t : SchedTree n`,
`E[Φ(C)] ≤ (n - 1) + 2 n E[completedLocks]`. -/
theorem lemma5_expected_phi_le (n Γ : Nat) (t : SchedTree n) :
    expectTree stepTracked (fun s => (phi s.cfg : Rat)) t (initTrackedState n Γ) ≤
      ((n : Rat) - 1) +
        2 * (n : Rat) * expectTree stepTracked (fun s => (s.completedLocks : Rat)) t (initTrackedState n Γ) := by
  have hdiff : expectTree stepTracked (fun s => (phiAdj s : Rat)) t (initTrackedState n Γ) =
      expectTree stepTracked (fun s => (phi s.cfg : Rat)) t (initTrackedState n Γ) -
        expectTree stepTracked (fun s => (s.case3Total : Rat)) t (initTrackedState n Γ) := by
    rw [← expectTree_sub]; exact congrArg (fun fn => expectTree stepTracked fn t _) (funext fun s => by simp [phiAdj])
  have hadj := expectTree_phiAdj_le t (initTrackedState_inv n Γ)
  have hinit : phiAdj (initTrackedState n Γ) = (n : Int) - 1 := by
    simp [phiAdj, phi_init, initTrackedState, TrackedState.case3Total, TrackedState.case3Count]
  have hc3 : expectTree stepTracked (fun s => (s.case3Total : Rat)) t (initTrackedState n Γ) ≤
      2 * (n : Rat) * expectTree stepTracked (fun s => (s.completedLocks : Rat)) t (initTrackedState n Γ) := by
    rw [← expectTree_const_mul]
    refine expectTree_mono stepTracked TrackedInv (fun _ p rnd h => stepTracked_inv h p rnd) _ _
      (fun s hs => by exact_mod_cast case3Total_le_two_mul_n_mul_completedLocks hs) t (initTrackedState_inv n Γ)
  rw [hdiff, hinit] at hadj
  have hinit_rat : (((n : Int) - 1 : Int) : Rat) = (n : Rat) - 1 := by push_cast; ring
  rw [hinit_rat] at hadj; linarith

/-- **Repaired `Lemma 5` (Fixed Horizon `L` Form):** Whenever every leaf completes at most `L`
locks, `E[Φ(C)] ≤ (n - 1) + 2 n L ≤ 2 n (L + 1)`. -/
theorem lemma5_expected_phi_le_of_locks_le {n Γ L : Nat} (t : SchedTree n)
    (hle : allLeavesSat stepTracked (fun s => s.completedLocks ≤ L) t (initTrackedState n Γ)) :
    expectTree stepTracked (fun s => (phi s.cfg : Rat)) t (initTrackedState n Γ) ≤
      2 * (n : Rat) * ((L : Rat) + 1) := by
  have hlocks : expectTree stepTracked (fun s => (s.completedLocks : Rat)) t (initTrackedState n Γ) ≤ (L : Rat) :=
    expectTree_le_of_allLeavesSat stepTracked TrackedInv (fun _ p rnd h => stepTracked_inv h p rnd)
      _ _ (L : Rat) (fun s _ hs => by exact_mod_cast hs) t (initTrackedState_inv n Γ) hle
  have hn0 : (0 : Rat) ≤ (n : Rat) := Nat.cast_nonneg n
  nlinarith [lemma5_expected_phi_le n Γ t]

/-! ## Section 6: Repaired `Lemma 9` (`j = 2 .. L` Union Bound) and `L = 2` Refutation -/

/-- Prune scheduler `t` at the exact nodes where `j ≤ s.completedLocks` is first reached. -/
def pruneAtLock {n Γ : Nat} (j : Nat) : SchedTree n → TrackedState n Γ → SchedTree n
  | .stop, _ => .stop
  | .node p head tail, s =>
      if j ≤ s.completedLocks then .stop
      else .node p (pruneAtLock j head (stepTracked s p true))
        (pruneAtLock j tail (stepTracked s p false))

/-- Exact probability over `ℚ` that mutual exclusion (`2 ≤ csCount`) is violated at ANY node or
leaf visited along `t` starting from `s`. -/
def probEverFails {n Γ : Nat} : SchedTree n → TrackedState n Γ → Rat
  | .stop, s => if 2 ≤ csCount s.cfg then 1 else 0
  | .node p head tail, s =>
      if 2 ≤ csCount s.cfg then 1
      else (probEverFails head (stepTracked s p true) +
        probEverFails tail (stepTracked s p false)) / 2

-- Helper: `completedLocks` increases by `0` or `1` on a single `stepTracked` transition.
private theorem completedLocks_stepTracked {n Γ : Nat} (st : TrackedState n Γ) (p : Fin n) (rnd : Bool) :
    (stepTracked st p rnd).completedLocks =
      st.completedLocks + (if (stepLock st.cfg p rnd).2.lockCompleted then 1 else 0) := by
  unfold TrackedState.completedLocks stepTracked
  by_cases hlc : (stepLock st.cfg p rnd).2.lockCompleted <;> simp [hlc, sum_incFin]

-- Helper: `csCount` can only increase on a `lockCompleted` step under `TrackedInv`.
private theorem csCount_step_of_not_lockCompleted {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (rnd : Bool)
    (hnot : (stepLock st.cfg p rnd).2.lockCompleted = false) :
    csCount (stepLock st.cfg p rnd).1 ≤ csCount st.cfg := by
  by_cases hΓ : 0 < Γ
  · have hle := csCount_stepLock_le hΓ st.cfg p rnd; rw [hnot] at hle; simpa using hle
  · have hp := hinv.proc_inv p
    cases hpc : (st.cfg.proc p).pc with
    | remainder => simp only [stepLock, hpc, hΓ, ↓reduceDIte, mkStepEvent] at hnot; cases hnot
    | chooseRnd => have hi := (hp.2.1 hpc).1; omega
    | line6 => have hi := (hp.2.2.1 hpc).1; omega
    | waitA12 => have h := (hp.2.2.2.1 hpc).1; omega
    | checkS013 => have h := (hp.2.2.2.2.1 hpc).1; omega
    | spinA14 =>
      by_cases hA : st.cfg.A = (st.cfg.proc p).aLocal
      · simp only [stepLock, hpc, hA, ↓reduceIte]; exact le_rfl
      · simp only [stepLock, hpc, hA, ↓reduceIte]
        exact le_trans (csCount_update_le st.cfg p _ st.cfg.S st.cfg.A _) (by simp)
    | cs => simp only [stepLock, hpc]; exact le_trans (csCount_update_le st.cfg p _ st.cfg.S st.cfg.A _) (by simp [hΓ])
    | unlockLoop => have hul := hp.2.2.2.2.2.2.2.1 hpc; omega
    | unlockWriteA => simp only [stepLock, hpc]; exact le_trans (csCount_update_le st.cfg p _ st.cfg.S _ _) (by simp)

-- Helper: `allLeavesSat` monotonic bound `completedLocks ≤ L` holds at root too.
private theorem root_completedLocks_le_of_allLeavesSat {n Γ L : Nat} (t : SchedTree n)
    (s : TrackedState n Γ) (hle : allLeavesSat stepTracked (fun s' => s'.completedLocks ≤ L) t s) :
    s.completedLocks ≤ L := by
  induction t generalizing s with
  | stop => exact hle
  | node p head tail ih1 _ =>
    have h1 := ih1 (stepTracked s p true) hle.1; have hm := completedLocks_stepTracked s p true; omega

-- Helper: `pruneAtLock j t s` terminates with `completedLocks ≤ j` at all leaves if `s.completedLocks ≤ j`.
private theorem allLeavesSat_pruneAtLock {n Γ : Nat} (j : Nat) (t : SchedTree n)
    (s : TrackedState n Γ) (hs : s.completedLocks ≤ j) :
    allLeavesSat stepTracked (fun s' => s'.completedLocks ≤ j) (pruneAtLock j t s) s := by
  induction t generalizing s with
  | stop => exact hs
  | node p head tail ih1 ih2 =>
    dsimp [pruneAtLock]
    split_ifs with hj
    · exact hs
    · have hT := completedLocks_stepTracked s p true; have hF := completedLocks_stepTracked s p false
      have hT1 : (stepTracked s p true).completedLocks ≤ s.completedLocks + 1 := by split_ifs at hT <;> omega
      have hF1 : (stepTracked s p false).completedLocks ≤ s.completedLocks + 1 := by split_ifs at hF <;> omega
      exact ⟨ih1 (stepTracked s p true) (by omega), ih2 (stepTracked s p false) (by omega)⟩

-- Helper: general inductive union bound for `probEverFails` over `j ∈ [max 2 (s.completedLocks + 1), L]`.
private theorem probEverFails_le_sum_pruneAtLock {n Γ L : Nat} (t : SchedTree n)
    {s : TrackedState n Γ} (hinv : TrackedInv s) (hnot : ¬ (2 ≤ csCount s.cfg))
    (hle : allLeavesSat stepTracked (fun s' => s'.completedLocks ≤ L) t s) :
    probEverFails t s ≤ ∑ j ∈ Finset.Icc (max 2 (s.completedLocks + 1)) L,
        probTree stepTracked (fun s' => 2 ≤ csCount s'.cfg) (pruneAtLock j t s) s := by
  induction t generalizing s with
  | stop =>
    dsimp [probEverFails]; simp only [hnot, ↓reduceIte]
    exact Finset.sum_nonneg fun j _ => probTree_nonneg _ _ _ _
  | node p head tail ih1 ih2 =>
    dsimp [probEverFails]; simp only [hnot, ↓reduceIte]
    have hstep : ∀ (rnd : Bool) (child : SchedTree n),
        allLeavesSat stepTracked (fun s' => s'.completedLocks ≤ L) child (stepTracked s p rnd) →
        (¬ (2 ≤ csCount (stepTracked s p rnd).cfg) → probEverFails child (stepTracked s p rnd) ≤
            ∑ j ∈ Finset.Icc (max 2 ((stepTracked s p rnd).completedLocks + 1)) L,
              probTree stepTracked (fun s' => 2 ≤ csCount s'.cfg)
                (pruneAtLock j child (stepTracked s p rnd)) (stepTracked s p rnd)) →
        probEverFails child (stepTracked s p rnd) ≤
          ∑ j ∈ Finset.Icc (max 2 (s.completedLocks + 1)) L,
            probTree stepTracked (fun s' => 2 ≤ csCount s'.cfg)
              (pruneAtLock j child (stepTracked s p rnd)) (stepTracked s p rnd) := by
      intro rnd child hchild ihc_fn
      have hinv' := stepTracked_inv hinv p rnd; have hlock := completedLocks_stepTracked s p rnd
      by_cases hlc : (stepLock s.cfg p rnd).2.lockCompleted
      · have hroot := root_completedLocks_le_of_allLeavesSat child (stepTracked s p rnd) hchild
        have hs' : (stepTracked s p rnd).completedLocks = s.completedLocks + 1 := by simp [hlock, hlc]
        by_cases hfail : 2 ≤ csCount (stepTracked s p rnd).cfg
        · have hprob1 : probEverFails child (stepTracked s p rnd) = 1 := by
            cases child <;> simp [probEverFails, hfail]
          have hcs_le := le_trans hfail (csCount_le_completedLocks hinv')
          have hjmem : (stepTracked s p rnd).completedLocks ∈ Finset.Icc (max 2 (s.completedLocks + 1)) L := by
            rw [Finset.mem_Icc]; omega
          have hterm1 : probTree stepTracked (fun s' => 2 ≤ csCount s'.cfg)
              (pruneAtLock (stepTracked s p rnd).completedLocks child (stepTracked s p rnd))
              (stepTracked s p rnd) = 1 := by cases child <;> simp [pruneAtLock, probTree, expectTree, hfail]
          have hsum := Finset.single_le_sum (f := fun j => probTree stepTracked (fun s' => 2 ≤ csCount s'.cfg)
              (pruneAtLock j child (stepTracked s p rnd)) (stepTracked s p rnd))
            (fun j _ => probTree_nonneg _ _ _ _) hjmem
          linarith
        · have hsub : Finset.Icc (max 2 ((stepTracked s p rnd).completedLocks + 1)) L ⊆
              Finset.Icc (max 2 (s.completedLocks + 1)) L := by
            intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
          exact le_trans (ihc_fn hfail) (Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun j _ _ => probTree_nonneg _ _ _ _)
      · have hlcF : (stepLock s.cfg p rnd).2.lockCompleted = false := Bool.eq_false_iff.2 hlc
        have hle_cs := csCount_step_of_not_lockCompleted hinv p rnd hlcF
        have hnot' : ¬ (2 ≤ csCount (stepTracked s p rnd).cfg) := by
          change csCount (stepTracked s p rnd).cfg ≤ csCount s.cfg at hle_cs; omega
        have hs' : (stepTracked s p rnd).completedLocks = s.completedLocks := by simp [hlock, hlcF]
        simpa [hs'] using ihc_fn hnot'
    have hT := hstep true head hle.1 (fun hnot' => ih1 (stepTracked_inv hinv p true) hnot' hle.1)
    have hF := hstep false tail hle.2 (fun hnot' => ih2 (stepTracked_inv hinv p false) hnot' hle.2)
    have hcongr : ∀ j ∈ Finset.Icc (max 2 (s.completedLocks + 1)) L,
        probTree stepTracked (fun s' => 2 ≤ csCount s'.cfg) (pruneAtLock j (.node p head tail) s) s =
        (probTree stepTracked (fun s' => 2 ≤ csCount s'.cfg)
          (pruneAtLock j head (stepTracked s p true)) (stepTracked s p true) +
         probTree stepTracked (fun s' => 2 ≤ csCount s'.cfg)
          (pruneAtLock j tail (stepTracked s p false)) (stepTracked s p false)) / 2 := by
      intro j hj; rw [Finset.mem_Icc] at hj
      dsimp [pruneAtLock]; split_ifs with hlt
      · exact absurd hlt (by omega)
      · rfl
    have hsum_eq : (∑ j ∈ Finset.Icc (max 2 (s.completedLocks + 1)) L,
        probTree stepTracked (fun s' => 2 ≤ csCount s'.cfg) (pruneAtLock j (.node p head tail) s) s) =
        ((∑ j ∈ Finset.Icc (max 2 (s.completedLocks + 1)) L, probTree stepTracked (fun s' => 2 ≤ csCount s'.cfg)
            (pruneAtLock j head (stepTracked s p true)) (stepTracked s p true)) +
         (∑ j ∈ Finset.Icc (max 2 (s.completedLocks + 1)) L, probTree stepTracked (fun s' => 2 ≤ csCount s'.cfg)
            (pruneAtLock j tail (stepTracked s p false)) (stepTracked s p false))) / 2 := by
      rw [Finset.sum_congr rfl hcongr]; simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    linarith

-- Helper: `∑ j ∈ Icc 2 L, (j + 1) ≤ L^2` in `Nat`.
private theorem sum_Icc_two_succ_le_sq (L : Nat) : ∑ j ∈ Finset.Icc 2 L, (j + 1) ≤ L * L := by
  induction L with
  | zero => simp
  | succ L ih =>
    by_cases hL : 2 ≤ L + 1
    · have hIcc : Finset.Icc 2 (L + 1) = insert (L + 1) (Finset.Icc 2 L) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hmul : (L + 1) * (L + 1) = L * L + 2 * L + 1 := by ring
      by_cases hL1 : L = 1
      · subst hL1; simp
      · have hge2 : 2 ≤ L := by omega
        omega
    · have hemp : Finset.Icc 2 (L + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hemp]

/-- **Repaired `Lemma 9` (Exact `j = 2 .. L` Union Bound):** For any `1 ≤ n` and any weak
adaptive scheduler `t` completing at most `L` lock acquisitions (`allLeavesSat ... ≤ L`), the
probability that mutual exclusion is ever violated satisfies:
`probEverFails t init ≤ ∑_{j = 2}^L 2 n (j + 1) / 2^Γ ≤ 2 n L^2 / 2^Γ`. -/
theorem lemma9_repaired_safety_prob {n Γ L : Nat} (hn : 1 ≤ n) (t : SchedTree n)
    (hle : allLeavesSat stepTracked (fun s => s.completedLocks ≤ L) t (initTrackedState n Γ)) :
    probEverFails t (initTrackedState n Γ) ≤
      (∑ j ∈ Finset.Icc 2 L, (2 * (n : Rat) * ((j : Rat) + 1)) / (2 ^ Γ : Rat)) ∧
    (∑ j ∈ Finset.Icc 2 L, (2 * (n : Rat) * ((j : Rat) + 1)) / (2 ^ Γ : Rat)) ≤
      (2 * (n : Rat) * (L : Rat) ^ 2) / (2 ^ Γ : Rat) := by
  have hnot0 : ¬ (2 ≤ csCount (initTrackedState n Γ).cfg) := by
    have hcs0 : csCount (initTrackedState n Γ).cfg = 0 := by
      unfold csCount csSet; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp; simp [initTrackedState, initLockCfg, initProcState] at hp
    omega
  have hunion := probEverFails_le_sum_pruneAtLock t (initTrackedState_inv n Γ) hnot0 hle
  have hinit0 : (initTrackedState n Γ).completedLocks = 0 := by
    simp [initTrackedState, TrackedState.completedLocks]
  simp only [hinit0, Nat.zero_add, max_eq_left (by decide : 1 ≤ 2)] at hunion
  have hterm : ∀ j ∈ Finset.Icc 2 L,
      probTree stepTracked (fun s' => 2 ≤ csCount s'.cfg)
        (pruneAtLock j t (initTrackedState n Γ)) (initTrackedState n Γ) ≤
      (2 * (n : Rat) * ((j : Rat) + 1)) / (2 ^ Γ : Rat) := by
    intro j _
    have hmarkov := markov_probTree stepTracked (fun st => TrackedInv st ∧ LockReachable st.cfg)
      (fun st q rnd ⟨hst, hr⟩ => ⟨stepTracked_inv hst q rnd, hr.step q rnd⟩)
      (fun st => (phi st.cfg : Rat)) (fun st => 2 ≤ csCount st.cfg) ((2 ^ Γ : Rat)) (by positivity)
      (fun st ⟨_, hr⟩ => by exact_mod_cast lemma7_nonneg hn hr)
      (fun st ⟨_, hr⟩ hcs => by exact_mod_cast lemma8_cs_two_phi_ge hr (by simpa using hcs))
      (pruneAtLock j t (initTrackedState n Γ)) ⟨initTrackedState_inv n Γ, LockReachable.init n Γ⟩
    have hphi := lemma5_expected_phi_le_of_locks_le (pruneAtLock j t (initTrackedState n Γ))
      (allLeavesSat_pruneAtLock j t (initTrackedState n Γ) (by omega))
    rw [le_div_iff₀ (by positivity : (0 : Rat) < (2 ^ Γ : Rat)), mul_comm]; exact le_trans hmarkov hphi
  refine ⟨le_trans hunion (Finset.sum_le_sum hterm), ?_⟩
  simp only [div_eq_mul_inv, ← Finset.sum_mul]; rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (pow_nonneg (by norm_num) _))
  have hcast : ((∑ j ∈ Finset.Icc 2 L, (j + 1) : Nat) : Rat) ≤ ((L * L : Nat) : Rat) := by
    exact_mod_cast sum_Icc_two_succ_le_sq L
  push_cast at hcast
  exact mul_le_mul_of_nonneg_left (by simpa [sq] using hcast) (by positivity)

/-- **Parameterization `Γ ≥ c log_2 n` (`2^Γ ≥ n^c`):** Under `n^c ≤ 2^Γ` (`1 ≤ c`, `2 ≤ n`),
`probEverFails ≤ 2 L^2 / n^{c - 1}`. -/
theorem lemma9_safety_n_pow_bound {n Γ L c : Nat} (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hΓ : (n : Rat) ^ c ≤ (2 ^ Γ : Rat)) (t : SchedTree n)
    (hle : allLeavesSat stepTracked (fun s => s.completedLocks ≤ L) t (initTrackedState n Γ)) :
    probEverFails t (initTrackedState n Γ) ≤ (2 * (L : Rat) ^ 2) / (n : Rat) ^ (c - 1) := by
  have hprob := (lemma9_repaired_safety_prob (by omega : 1 ≤ n) t hle)
  have hnc_eq : (n : Rat) ^ c = (n : Rat) * (n : Rat) ^ (c - 1) := by
    have hsuc : c = (c - 1) + 1 := by omega
    conv_lhs => rw [hsuc, pow_succ']
  have hdiv : (2 * (n : Rat) * (L : Rat) ^ 2) / (2 ^ Γ : Rat) ≤
      (2 * (n : Rat) * (L : Rat) ^ 2) / ((n : Rat) * (n : Rat) ^ (c - 1)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by rwa [← hnc_eq])
  have hne : (n : Rat) ≠ 0 := ne_of_gt (by positivity : (0 : Rat) < (n : Rat))
  have hcancel : (2 * (n : Rat) * (L : Rat) ^ 2) / ((n : Rat) * (n : Rat) ^ (c - 1)) =
      (2 * (L : Rat) ^ 2) / (n : Rat) ^ (c - 1) := by field_simp [hne]
  linarith [le_trans hprob.1 hprob.2]

-- Helper: configuration-only `probEverFails` evaluator for concrete witness proofs.
private def probEverFailsCfg {n Γ : Nat} : SchedTree n → LockCfg n Γ → Rat
  | .stop, c => if 2 ≤ csCount c then 1 else 0
  | .node p head tail, c => if 2 ≤ csCount c then 1
      else (probEverFailsCfg head (stepLock c p true).1 + probEverFailsCfg tail (stepLock c p false).1) / 2

private theorem probEverFails_eq_cfg {n Γ : Nat} (t : SchedTree n) (s : TrackedState n Γ) :
    probEverFails t s = probEverFailsCfg t s.cfg := by
  induction t generalizing s with
  | stop => rfl
  | node p head tail ih1 ih2 =>
    dsimp [probEverFails, probEverFailsCfg]; split_ifs
    · rfl
    · rw [ih1 (stepTracked s p true), ih2 (stepTracked s p false)]; rfl

private theorem pefCfg_node {n Γ : Nat} {p : Fin n} {l r : SchedTree n} {c : LockCfg n Γ} (h : csCount c < 2) :
    probEverFailsCfg (.node p l r) c =
      (probEverFailsCfg l (stepLock c p true).1 + probEverFailsCfg r (stepLock c p false).1) / 2 := by
  simp [probEverFailsCfg, Nat.not_le_of_lt h]

private theorem pefCfg_stop_lt {n Γ : Nat} {c : LockCfg n Γ} (h : csCount c < 2) :
    probEverFailsCfg .stop c = 0 := by simp [probEverFailsCfg, Nat.not_le_of_lt h]

private theorem pefCfg_stop_ge {n Γ : Nat} {c : LockCfg n Γ} (h : 2 ≤ csCount c) :
    probEverFailsCfg .stop c = 1 := by simp [probEverFailsCfg, h]

/-- **Explicit Refutation of Literal `Lemma 9` Range `{2, ..., L - 1}`:** At `L = 2, n = 2, Γ = 2`,
the literal union bound over `Finset.Icc 2 (L - 1) = ∅` evaluates to `0`, whereas an explicit
scheduler `t` completing `≤ 2` locks has `probEverFails t init = 1 / 16 > 0` (`j = 2` term). -/
theorem lemma9_literal_range_refutation :
    let s5 : SchedTree 2 := .node 1 .stop .stop; let s4 : SchedTree 2 := .node 1 s5 .stop
    let s3 : SchedTree 2 := .node 1 s4 s4; let s2 : SchedTree 2 := .node 0 s3 .stop
    let s1 : SchedTree 2 := .node 0 s2 .stop; let t : SchedTree 2 := .node 0 s1 s1
    Finset.Icc 2 (2 - 1) = (∅ : Finset Nat) ∧
      allLeavesSat stepTracked (fun s => s.completedLocks ≤ 2) t (initTrackedState 2 2) ∧
      probEverFails t (initTrackedState 2 2) = (1 : Rat) / 16 ∧
      (0 : Rat) < probEverFails t (initTrackedState 2 2) := by
  let s5 : SchedTree 2 := .node 1 .stop .stop; let s4 : SchedTree 2 := .node 1 s5 .stop
  let s3 : SchedTree 2 := .node 1 s4 s4; let s2 : SchedTree 2 := .node 0 s3 .stop
  let s1 : SchedTree 2 := .node 0 s2 .stop; let t : SchedTree 2 := .node 0 s1 s1
  let c0 := initLockCfg 2 2; let c1 := (stepLock c0 0 true).1; let c2 := (stepLock c1 0 true).1
  let c3 := (stepLock c2 0 true).1; let c4 := (stepLock c3 1 true).1; let c5 := (stepLock c4 1 true).1
  have hc1_eq : (stepLock c0 0 false).1 = c1 := rfl
  have hc4_eq : (stepLock c3 1 false).1 = c4 := rfl
  have hval : probEverFails t (initTrackedState 2 2) = (1 : Rat) / 16 := by
    rw [probEverFails_eq_cfg]
    change probEverFailsCfg (.node 0 s1 s1) c0 = (1 : Rat) / 16
    rw [pefCfg_node (by decide : csCount c0 < 2), hc1_eq,
      pefCfg_node (by decide : csCount c1 < 2), pefCfg_stop_lt (by decide : csCount (stepLock c1 0 false).1 < 2),
      pefCfg_node (by decide : csCount c2 < 2), pefCfg_stop_lt (by decide : csCount (stepLock c2 0 false).1 < 2),
      pefCfg_node (by decide : csCount c3 < 2), hc4_eq,
      pefCfg_node (by decide : csCount c4 < 2), pefCfg_stop_lt (by decide : csCount (stepLock c4 1 false).1 < 2),
      pefCfg_node (by decide : csCount c5 < 2), pefCfg_stop_ge (by decide : 2 ≤ csCount (stepLock c5 1 true).1),
      pefCfg_stop_lt (by decide : csCount (stepLock c5 1 false).1 < 2)]
    norm_num
  refine ⟨by decide, ?_, hval, by rw [hval]; norm_num⟩
  simp [allLeavesSat, stepTracked, stepLock, initTrackedState, initLockCfg,
    initProcState, TrackedState.completedLocks, incFin, Function.update, mkStepEvent]

end PNP.AspnesHT18PotentialAndLinCore
