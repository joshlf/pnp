/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AlistarhEF25FactionGraphCore
import PNP.AlistarhEF25ValueContentionModelCore

/-!
# Almost-Logarithmic Step Lower Bound for Leader Election (`Theorem 7`, `Corollaries 9–11`)

Formalizes Section 4 (`Theorem 7` and `Corollaries 9–11`, plus Section 5's Weak Leader Election
applicability) of:
- Dan Alistarh, Faith Ellen, and Alexander Fedorov,
  *An Almost-Logarithmic Lower Bound for Leader Election with Bounded Value Contention*,
  *DISC 2025*, LIPIcs Vol. 356, pp. 3:1–3:16, `https://doi.org/10.4230/LIPIcs.DISC.2025.3`.

## Repaired Pure-`ℕ` Architecture (`0`-`ℝ`, `0`-`ℚ`, `0`-`MeasureTheory`, `0`-BB)

1. **Prefix-`E_t` Round Construction & Solo Indistinguishability (`Section 1`):**
   - Models round-by-round executions `roundsExec A hW P t` where each round schedules active
     reads (`roundReadProcs`) strictly before non-reads (`roundOtherProcs`), proving exact
     local-state agreement with solo executions (`roundsExec_sim_solo`) under `GoodRoundSet`.
2. **Rules 1–2 Conflict Faction Graph & Terminated-Singleton Swap (`Section 2`):**
   - Groups active processes in `P_t` into equivalence classes via `groupRep` (`write(r, v)`,
     `read(r, lastWrite)`, `localStep`, or `terminated`), constructs `conflictFactionGraph` over
     Rules 1–2 without assuming `[Fintype V]`, and bounds `|E⋆| ≤ |P_t| * (t^2 + (Q - 1))`.
   - Applies pure-`ℕ` `Theorem 5` (`3 * (N + |E⋆|) * α ≥ N^2`) and the terminated-singleton
     swap lemma (if `|P_t| ≥ 2` and a singleton IS picks the unique terminated process in `P_t`,
     swap to a non-terminated process in `P_t`), yielding `|P_t| ≤ 3 * (Q + t^2) * |P_{t+1}|`
     and `GoodRoundSet (t + 1) P_{t+1}`.
3. **Theorem 7, Repaired `Nat.log 2` Bound, and Corollaries 9–11 (`Section 3`):**
   - `theorem7_solo_step_pow_bound`: `N ≤ (3 * (Q + T^2)) ^ T` with `1 ≤ T ≤ soloTermStep p*`
     for all `N ≥ 2`.
   - `theorem7_nat_log_lower_bound` & `theorem7_separated_clog_bound`: uniform pure-`ℕ` base-2
     logarithmic lower bound avoiding the false `L670` ratio inequality `log N / (log Q + log log N) ≥ 1`.
   - `corollary9_const_solo_poly_contention`, `corollary10_polylog_contention_log_loglog_lb`,
     and `corollary11_adaptive_impossibility` (`Corollary 8` excluded as it relies on an external
     randomized simulation black box).
-/

set_option autoImplicit false

namespace PNP.AlistarhEF25StepLowerBoundTheorem

open PNP.IRT22AnonElectionModelCore
open PNP.AlistarhEF25FactionGraphCore
open PNP.AlistarhEF25ValueContentionModelCore
open PNP.AlistarhEF25ValueContentionModelCore.RWAlgo

/-! ## Section 1: Round-by-Round Execution and Solo-Consistency Invariant -/

section RoundConstruction

variable {N R : ℕ} {S V : Type}

/-- Returns `true` iff `act` is a register read operation. -/
def isReadAction (act : RWAction R S V) : Bool :=
  match act with
  | .memOp _ .read _ => true
  | _ => false

/-- Extracts `(r, v)` iff `act` is a write of value `v` to register `r`. -/
def writePair? (act : RWAction R S V) : Option (Fin R × V) :=
  match act with
  | .memOp r (.write v) _ => some (r, v)
  | _ => none

/-- Extracts `r` iff `act` is a read of register `r`. -/
def readReg? (act : RWAction R S V) : Option (Fin R) :=
  match act with
  | .memOp r .read _ => some r
  | _ => none

/-- Whether process `p`'s solo step at index `i` is a shared-memory read. -/
def soloIsRead (A : RWAlgo N R S V) (p : Fin N) (i : ℕ) : Bool :=
  isReadAction (soloAction A p i)

/-- Write `(r, v)` performed by process `p` at solo step `i`, if any. -/
def soloWritePair? (A : RWAlgo N R S V) (p : Fin N) (i : ℕ) : Option (Fin R × V) :=
  writePair? (soloAction A p i)

/-- Register `r` read by process `p` at solo step `i`, if any. -/
def soloReadReg? (A : RWAlgo N R S V) (p : Fin N) (i : ℕ) : Option (Fin R) :=
  readReg? (soloAction A p i)

/-- Ordered list of non-terminated processes in `P` poised to read at solo step `i`. -/
noncomputable def roundReadProcs (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (i : ℕ) : List (Fin N) :=
  (List.finRange N).filter (fun p =>
    decide (p ∈ P) && decide (i < soloTermStep A hW p) && soloIsRead A p i)

/-- Ordered list of non-terminated processes in `P` poised to perform a non-read step
(`.localStep` or `.memOp _ (.write _) _`) at solo step `i`. -/
noncomputable def roundOtherProcs (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (i : ℕ) : List (Fin N) :=
  (List.finRange N).filter (fun p =>
    decide (p ∈ P) && decide (i < soloTermStep A hW p) && !(soloIsRead A p i))

/-- Single round `i` schedule for active set `P`: all reads first, then all non-reads. -/
noncomputable def roundExec (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (i : ℕ) : List (Fin N) :=
  roundReadProcs A hW P i ++ roundOtherProcs A hW P i

/-- Concatenation of rounds `0, 1, ..., t - 1` for active set `P`. -/
noncomputable def roundsExec (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (t : ℕ) : List (Fin N) :=
  (List.range t).flatMap (roundExec A hW P)

/-- Unfolding `roundsExec` at `0`. -/
@[simp]
theorem roundsExec_zero (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) :
    roundsExec A hW P 0 = [] := rfl

/-- Unfolding `roundsExec` at `t + 1`. -/
theorem roundsExec_succ (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (t : ℕ) :
    roundsExec A hW P (t + 1) = roundsExec A hW P t ++ roundExec A hW P t := by
  simp [roundsExec, List.range_succ, List.flatMap_append]

/-- Membership in `roundReadProcs`. -/
theorem mem_roundReadProcs (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (i : ℕ) (p : Fin N) :
    p ∈ roundReadProcs A hW P i ↔
      p ∈ P ∧ i < soloTermStep A hW p ∧ soloIsRead A p i = true := by
  simp [roundReadProcs, List.mem_filter, List.mem_finRange, and_assoc]

/-- Membership in `roundOtherProcs`. -/
theorem mem_roundOtherProcs (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (i : ℕ) (p : Fin N) :
    p ∈ roundOtherProcs A hW P i ↔
      p ∈ P ∧ i < soloTermStep A hW p ∧ soloIsRead A p i = false := by
  simp [roundOtherProcs, List.mem_filter, List.mem_finRange, and_assoc]

/-- Membership in `roundExec`. -/
theorem mem_roundExec (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (i : ℕ) (p : Fin N) :
    p ∈ roundExec A hW P i ↔ p ∈ P ∧ i < soloTermStep A hW p := by
  simp only [roundExec, List.mem_append, mem_roundReadProcs, mem_roundOtherProcs]
  constructor
  · rintro (⟨hp, hi, _⟩ | ⟨hp, hi, _⟩) <;> exact ⟨hp, hi⟩
  · rintro ⟨hp, hi⟩
    cases h : soloIsRead A p i
    · exact Or.inr ⟨hp, hi, rfl⟩
    · exact Or.inl ⟨hp, hi, rfl⟩

/-- `roundReadProcs` contains no duplicate process identifiers. -/
theorem roundReadProcs_nodup (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (i : ℕ) : (roundReadProcs A hW P i).Nodup :=
  (List.nodup_finRange N).filter _

/-- `roundOtherProcs` contains no duplicate process identifiers. -/
theorem roundOtherProcs_nodup (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (i : ℕ) : (roundOtherProcs A hW P i).Nodup :=
  (List.nodup_finRange N).filter _

/-- `roundExec` contains no duplicate process identifiers. -/
theorem roundExec_nodup (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (i : ℕ) : (roundExec A hW P i).Nodup := by
  refine List.nodup_append.mpr ⟨roundReadProcs_nodup A hW P i, roundOtherProcs_nodup A hW P i, ?_⟩
  intro p hp1 q hq2 heq
  subst heq
  rw [mem_roundReadProcs] at hp1
  rw [mem_roundOtherProcs] at hq2
  rw [hp1.2.2] at hq2
  cases hq2.2.2

/-- Exact step count of any `p ∈ P` in `roundsExec A hW P t`: equals `min t (soloTermStep A hW p)`. -/
theorem roundsExec_count (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (t : ℕ) {p : Fin N} (hp : p ∈ P) :
    (roundsExec A hW P t).count p = min t (soloTermStep A hW p) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [roundsExec_succ, List.count_append, ih]
      by_cases ht : t < soloTermStep A hW p
      · have hmem : p ∈ roundExec A hW P t := (mem_roundExec A hW P t p).mpr ⟨hp, ht⟩
        have h1 := List.count_eq_one_of_mem (roundExec_nodup A hW P t) hmem
        rw [h1]
        omega
      · have hnot : p ∉ roundExec A hW P t := by
          rw [mem_roundExec]
          exact fun h => ht h.2
        have h0 := List.count_eq_zero.mpr hnot
        rw [h0]
        omega

/-- Last value written to register `r` by process `p` during its first `i` solo steps
(`none` if `p` never wrote to `r` in steps `< i`). -/
noncomputable def lastSoloWriteBefore (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (p : Fin N) : ℕ → Fin R → Option V
  | 0, _ => none
  | i + 1, r =>
      if i < soloTermStep A hW p then
        match soloWritePair? A p i with
        | some (r', v) => if r' = r then some v else lastSoloWriteBefore A hW p i r
        | none => lastSoloWriteBefore A hW p i r
      else lastSoloWriteBefore A hW p i r

/-- Exact characterization of `soloMem A p i r` via `lastSoloWriteBefore`. -/
theorem soloMem_eq_lastSoloWriteBefore (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (p : Fin N) (i : ℕ) (r : Fin R) :
    soloMem A p i r = (lastSoloWriteBefore A hW p i r).getD (A.initVal r) := by
  induction i with
  | zero => rfl
  | succ i ih =>
      unfold soloMem
      rw [soloCfg_succ]
      unfold lastSoloWriteBefore
      by_cases hi : i < soloTermStep A hW p
      · simp only [hi, ↓reduceIte]
        have hnot_done := solo_not_done_of_lt A hW p hi
        unfold stepCfg
        change (match soloAction A p i with
          | .done _ => soloCfg A p i
          | .localStep next => ⟨soloMem A p i, Function.update (soloCfg A p i).proc p next⟩
          | .memOp reg op cont =>
              let res := applyRW (soloMem A p i reg) op
              ⟨Function.update (soloMem A p i) reg res.1,
                Function.update (soloCfg A p i).proc p (cont res.2)⟩).mem r = _
        cases hact : soloAction A p i with
        | done res =>
            exfalso
            have hdec : decision A (soloCfg A p i) p = some res := by
              unfold decision
              change (soloAction A p i).decision? = some res
              rw [hact]
              rfl
            rw [hnot_done] at hdec
            cases hdec
        | localStep _ =>
            simp only [soloWritePair?, writePair?, hact]
            exact ih
        | memOp reg op cont =>
            cases op with
            | read =>
                simp only [soloWritePair?, writePair?, hact, applyRW, Function.update_eq_self]
                exact ih
            | write v =>
                simp only [soloWritePair?, writePair?, hact, applyRW]
                by_cases hrr : reg = r
                · subst hrr
                  simp [Function.update]
                · simp [Function.update, hrr, Ne.symm hrr, ih]
      · simp only [hi, ↓reduceIte]
        have hge : soloTermStep A hW p ≤ i := by omega
        have hwin := (soloState_of_ge A hW p hge).2
        unfold stepCfg
        unfold decision at hwin
        cases hst : A.step p ((soloCfg A p i).proc p) with
        | done _ => exact ih
        | localStep _ => simp [hst, RWAction.decision?] at hwin
        | memOp _ _ _ => simp [hst, RWAction.decision?] at hwin

/-- Round-`i` read-phase solo-step helper: running a duplicate-free list `L` of readers at
solo index `i` leaves memory unchanged and advances every `p ∈ L` to `soloState A p (i + 1)`. -/
private theorem execList_readProcs_step (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (i : ℕ) (L : List (Fin N)) (hnd : L.Nodup) (cfg : SysCfg N R S V)
    (hread : ∀ p ∈ L, i < soloTermStep A hW p ∧ soloIsRead A p i = true ∧
      cfg.proc p = soloState A p i ∧
      ∀ r, soloReadReg? A p i = some r → cfg.mem r = soloMem A p i r) :
    (execList A cfg L).mem = cfg.mem ∧
    (∀ p ∈ L, (execList A cfg L).proc p = soloState A p (i + 1)) ∧
    (∀ q ∉ L, (execList A cfg L).proc q = cfg.proc q) := by
  induction L generalizing cfg with
  | nil =>
      refine ⟨rfl, fun p hp => (by cases hp), fun q _ => rfl⟩
  | cons p L ih =>
      rw [List.nodup_cons] at hnd
      have hp_mem : p ∈ p :: L := List.mem_cons_self
      obtain ⟨hi_lt, hris, hproc_p, hmem_p⟩ := hread p hp_mem
      have hstep_mem : (stepCfg A cfg p).mem = cfg.mem := by
        unfold stepCfg
        rw [hproc_p]
        change (match soloAction A p i with
          | .done _ => cfg
          | .localStep next => ⟨cfg.mem, Function.update cfg.proc p next⟩
          | .memOp reg op cont =>
              let res := applyRW (cfg.mem reg) op
              ⟨Function.update cfg.mem reg res.1, Function.update cfg.proc p (cont res.2)⟩).mem =
          cfg.mem
        cases hact : soloAction A p i with
        | done _ => rfl
        | localStep _ => rfl
        | memOp reg op cont =>
            cases op with
            | read => simp [applyRW, Function.update_eq_self]
            | write _ => simp [soloIsRead, isReadAction, hact] at hris
      have hstep_proc_p : (stepCfg A cfg p).proc p = soloState A p (i + 1) := by
        rw [soloState, soloCfg_succ]
        unfold stepCfg
        rw [hproc_p]
        change (match soloAction A p i with
          | .done _ => cfg
          | .localStep next => ⟨cfg.mem, Function.update cfg.proc p next⟩
          | .memOp reg op cont =>
              let res := applyRW (cfg.mem reg) op
              ⟨Function.update cfg.mem reg res.1, Function.update cfg.proc p (cont res.2)⟩).proc p =
          (match soloAction A p i with
          | .done _ => soloCfg A p i
          | .localStep next => ⟨soloMem A p i, Function.update (soloCfg A p i).proc p next⟩
          | .memOp reg op cont =>
              let res := applyRW (soloMem A p i reg) op
              ⟨Function.update (soloMem A p i) reg res.1,
                Function.update (soloCfg A p i).proc p (cont res.2)⟩).proc p
        cases hact : soloAction A p i with
        | done _ => simp [soloIsRead, isReadAction, hact] at hris
        | localStep _ => simp [soloIsRead, isReadAction, hact] at hris
        | memOp reg op cont =>
            cases op with
            | read =>
                have hr : cfg.mem reg = soloMem A p i reg :=
                  hmem_p reg (by simp [soloReadReg?, readReg?, hact])
                simp [applyRW, Function.update_self, hr]
            | write _ => simp [soloIsRead, isReadAction, hact] at hris
      have hread_tail : ∀ q ∈ L, i < soloTermStep A hW q ∧ soloIsRead A q i = true ∧
          (stepCfg A cfg p).proc q = soloState A q i ∧
          ∀ r, soloReadReg? A q i = some r → (stepCfg A cfg p).mem r = soloMem A q i r := by
        intro q hq
        have hqp : q ≠ p := fun heq => hnd.1 (heq ▸ hq)
        obtain ⟨h1, h2, h3, h4⟩ := hread q (List.mem_cons_of_mem p hq)
        refine ⟨h1, h2, ?_, ?_⟩
        · rw [stepCfg_proc_ne A cfg hqp, h3]
        · intro r hr
          rw [hstep_mem]
          exact h4 r hr
      obtain ⟨ih_mem, ih_in, ih_out⟩ := ih hnd.2 (stepCfg A cfg p) hread_tail
      refine ⟨ih_mem.trans hstep_mem, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [execList_cons, ih_out x hnd.1, hstep_proc_p]
        · exact ih_in x hx
      · intro q hq
        have hqp : q ≠ p := fun heq => hq (heq ▸ List.mem_cons_self)
        have hqL : q ∉ L := fun h => hq (List.mem_cons_of_mem p h)
        rw [execList_cons, ih_out q hqL, stepCfg_proc_ne A cfg hqp]

/-- Round-`i` non-read phase helper: running a duplicate-free list `L` of non-readers at solo
index `i` where all writers to the same register `r` agree on the written value advances every
`p ∈ L` to `soloState A p (i + 1)` and updates `mem r` consistently. -/
private theorem execList_otherProcs_step (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (i : ℕ) (L : List (Fin N)) (hnd : L.Nodup) (cfg : SysCfg N R S V)
    (hother : ∀ p ∈ L, i < soloTermStep A hW p ∧ soloIsRead A p i = false ∧
      cfg.proc p = soloState A p i)
    (hsame : ∀ p ∈ L, ∀ q ∈ L, ∀ r v₁ v₂,
      soloWritePair? A p i = some (r, v₁) → soloWritePair? A q i = some (r, v₂) → v₁ = v₂) :
    (∀ p ∈ L, (execList A cfg L).proc p = soloState A p (i + 1)) ∧
    (∀ q ∉ L, (execList A cfg L).proc q = cfg.proc q) ∧
    (∀ r : Fin R, (∀ p ∈ L, ∀ v, soloWritePair? A p i ≠ some (r, v)) →
      (execList A cfg L).mem r = cfg.mem r) ∧
    (∀ r : Fin R, ∀ p ∈ L, ∀ v, soloWritePair? A p i = some (r, v) →
      (execList A cfg L).mem r = v) := by
  induction L generalizing cfg with
  | nil =>
      refine ⟨fun _ h => (by cases h), fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ h => (by cases h)⟩
  | cons p L ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hi_lt, hnotr, hproc_p⟩ := hother p List.mem_cons_self
      have hnot_done := solo_not_done_of_lt A hW p hi_lt
      have hstep_proc_p : (stepCfg A cfg p).proc p = soloState A p (i + 1) := by
        rw [soloState, soloCfg_succ]
        unfold stepCfg
        rw [hproc_p]
        change (match soloAction A p i with
          | .done _ => cfg
          | .localStep next => ⟨cfg.mem, Function.update cfg.proc p next⟩
          | .memOp reg op cont =>
              let res := applyRW (cfg.mem reg) op
              ⟨Function.update cfg.mem reg res.1, Function.update cfg.proc p (cont res.2)⟩).proc p =
          (match soloAction A p i with
          | .done _ => soloCfg A p i
          | .localStep next => ⟨soloMem A p i, Function.update (soloCfg A p i).proc p next⟩
          | .memOp reg op cont =>
              let res := applyRW (soloMem A p i reg) op
              ⟨Function.update (soloMem A p i) reg res.1,
                Function.update (soloCfg A p i).proc p (cont res.2)⟩).proc p
        cases hact : soloAction A p i with
        | done res =>
            exfalso
            have hdec : decision A (soloCfg A p i) p = some res := by
              unfold decision
              change (soloAction A p i).decision? = some res
              rw [hact]
              rfl
            rw [hnot_done] at hdec
            cases hdec
        | localStep _ => simp [Function.update_self]
        | memOp reg op cont =>
            cases op with
            | read => simp [soloIsRead, isReadAction, hact] at hnotr
            | write _ => simp [applyRW, Function.update_self]
      have hother_tail : ∀ q ∈ L, i < soloTermStep A hW q ∧ soloIsRead A q i = false ∧
          (stepCfg A cfg p).proc q = soloState A q i := by
        intro q hq
        have hqp : q ≠ p := fun heq => hnd.1 (heq ▸ hq)
        obtain ⟨h1, h2, h3⟩ := hother q (List.mem_cons_of_mem p hq)
        exact ⟨h1, h2, by rw [stepCfg_proc_ne A cfg hqp, h3]⟩
      have hsame_tail : ∀ q₁ ∈ L, ∀ q₂ ∈ L, ∀ r v₁ v₂,
          soloWritePair? A q₁ i = some (r, v₁) → soloWritePair? A q₂ i = some (r, v₂) → v₁ = v₂ :=
        fun q₁ h1 q₂ h2 r v₁ v₂ =>
          hsame q₁ (List.mem_cons_of_mem p h1) q₂ (List.mem_cons_of_mem p h2) r v₁ v₂
      obtain ⟨ih_in, ih_out, ih_nowr, ih_wr⟩ := ih hnd.2 (stepCfg A cfg p) hother_tail hsame_tail
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [execList_cons, ih_out x hnd.1, hstep_proc_p]
        · exact ih_in x hx
      · intro q hq
        have hqp : q ≠ p := fun heq => hq (heq ▸ List.mem_cons_self)
        have hqL : q ∉ L := fun h => hq (List.mem_cons_of_mem p h)
        rw [execList_cons, ih_out q hqL, stepCfg_proc_ne A cfg hqp]
      · intro r hno
        rw [execList_cons, ih_nowr r (fun q hq v => hno q (List.mem_cons_of_mem p hq) v)]
        unfold stepCfg
        rw [hproc_p]
        change (match soloAction A p i with
          | .done _ => cfg
          | .localStep next => ⟨cfg.mem, Function.update cfg.proc p next⟩
          | .memOp reg op cont =>
              let res := applyRW (cfg.mem reg) op
              ⟨Function.update cfg.mem reg res.1, Function.update cfg.proc p (cont res.2)⟩).mem r =
          cfg.mem r
        cases hact : soloAction A p i with
        | done _ => rfl
        | localStep _ => rfl
        | memOp reg op cont =>
            cases op with
            | read => simp [soloIsRead, isReadAction, hact] at hnotr
            | write v =>
                have hne : reg ≠ r := by
                  intro heq
                  subst heq
                  exact hno p List.mem_cons_self v (by simp [soloWritePair?, writePair?, hact])
                simp [Function.update, Ne.symm hne]
      · intro r q hq v hq_wr
        rcases List.mem_cons.mp hq with rfl | hqL
        · by_cases hex : ∃ w ∈ L, ∃ v', soloWritePair? A w i = some (r, v')
          · obtain ⟨w, hwL, v', hw_wr⟩ := hex
            have hvv' : v = v' :=
              hsame q List.mem_cons_self w (List.mem_cons_of_mem q hwL) r v v' hq_wr hw_wr
            rw [execList_cons, ih_wr r w hwL v' hw_wr, hvv']
          · push Not at hex
            rw [execList_cons, ih_nowr r hex]
            unfold stepCfg
            rw [hproc_p]
            change (match soloAction A q i with
              | .done _ => cfg
              | .localStep next => ⟨cfg.mem, Function.update cfg.proc q next⟩
              | .memOp reg op cont =>
                  let res := applyRW (cfg.mem reg) op
                  ⟨Function.update cfg.mem reg res.1, Function.update cfg.proc q (cont res.2)⟩).mem r = v
            cases hact : soloAction A q i with
            | done _ => simp [soloWritePair?, writePair?, hact] at hq_wr
            | localStep _ => simp [soloWritePair?, writePair?, hact] at hq_wr
            | memOp reg op cont =>
                cases op with
                | read => simp [soloWritePair?, writePair?, hact] at hq_wr
                | write w =>
                    simp only [soloWritePair?, writePair?, hact, Option.some.injEq, Prod.mk.injEq] at hq_wr
                    rcases hq_wr with ⟨rfl, rfl⟩
                    simp [applyRW, Function.update_self]
        · exact ih_wr r q hqL v hq_wr

/-- Inductive round-by-round invariant `GoodRoundSet A hW t P` (`Section 4`):
1. In every round `i < t`, all processes in `P` writing to `r` write the same value.
2. Whenever `p ∈ P` reads `r` in round `i < t`, every `q ∈ P` that wrote to `r` in rounds `< i`
   had its last write to `r` prior to `i` equal `soloMem A p i r`. -/
structure GoodRoundSet (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (t : ℕ) (P : Finset (Fin N)) : Prop where
  -- In every round `i < t`, all processes in `P` writing to `r` write the same value.
  same_round_same_write : ∀ i < t, ∀ p ∈ P, ∀ q ∈ P, ∀ r v₁ v₂,
    i < soloTermStep A hW p → i < soloTermStep A hW q →
    soloWritePair? A p i = some (r, v₁) → soloWritePair? A q i = some (r, v₂) → v₁ = v₂
  -- Whenever `p ∈ P` reads `r` in round `i < t`, any `q ∈ P` that wrote to `r` in rounds `< i`
  -- had its last write to `r` prior to `i` equal `soloMem A p i r`.
  prefix_read_consistent : ∀ i < t, ∀ p ∈ P, ∀ q ∈ P, ∀ r,
    i < soloTermStep A hW p → soloReadReg? A p i = some r →
    ∀ v_q, lastSoloWriteBefore A hW q i r = some v_q → v_q = soloMem A p i r

/-- At round `t = 0`, any `P : Finset (Fin N)` satisfies `GoodRoundSet A hW 0 P`. -/
theorem goodRoundSet_zero (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) : GoodRoundSet A hW 0 P where
  same_round_same_write := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  prefix_read_consistent := fun _ hi => False.elim (Nat.not_lt_zero _ hi)

/-- Any subset `S ⊆ P` inherits `GoodRoundSet A hW t S` from `GoodRoundSet A hW t P`. -/
theorem goodRoundSet_subset (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {t : ℕ} {S P : Finset (Fin N)} (hsub : S ⊆ P) (hG : GoodRoundSet A hW t P) :
    GoodRoundSet A hW t S where
  same_round_same_write := fun i hi p hp q hq =>
    hG.same_round_same_write i hi p (hsub hp) q (hsub hq)
  prefix_read_consistent := fun i hi p hp q hq =>
    hG.prefix_read_consistent i hi p (hsub hp) q (hsub hq)

/-- Every singleton `{q}` satisfies `GoodRoundSet A hW t {q}` for arbitrary `t`. -/
theorem goodRoundSet_singleton (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (t : ℕ) (q : Fin N) : GoodRoundSet A hW t {q} where
  same_round_same_write := fun _ _ p hp p' hp' r v₁ v₂ _ _ h1 h2 => by
    rw [Finset.mem_singleton] at hp hp'
    subst hp hp'
    rw [h1] at h2
    exact (Prod.mk.injEq ..).mp (Option.some.inj h2) |>.2
  prefix_read_consistent := fun i _ p hp p' hp' r _ _ v_q hlw => by
    rw [Finset.mem_singleton] at hp hp'
    subst hp hp'
    rw [soloMem_eq_lastSoloWriteBefore A hW _ i r, hlw]
    rfl

/-- **Main Round Simulation Theorem:** If `GoodRoundSet A hW t P` holds, then for every `i ≤ t`,
running `roundsExec A hW P i` places every `p ∈ P` in `soloState A p (min i (soloTermStep A hW p))`
and matches every register to either `A.initVal r` (if no `q ∈ P` wrote before `i`) or the last
solo write before `i` of some `q ∈ P`. -/
theorem roundsExec_sim_solo (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {t : ℕ} {P : Finset (Fin N)} (hG : GoodRoundSet A hW t P) :
    ∀ i ≤ t,
      (∀ p ∈ P,
        (execFromInit A (roundsExec A hW P i)).proc p =
          soloState A p (min i (soloTermStep A hW p))) ∧
      (∀ r : Fin R,
        ((∀ q ∈ P, lastSoloWriteBefore A hW q i r = none) ∧
          (execFromInit A (roundsExec A hW P i)).mem r = A.initVal r) ∨
        (∃ q ∈ P, ∃ v : V, lastSoloWriteBefore A hW q i r = some v ∧
          (execFromInit A (roundsExec A hW P i)).mem r = v)) := by
  intro i
  induction i with
  | zero =>
      intro _
      refine ⟨fun p _ => rfl, fun r => Or.inl ⟨fun _ _ => rfl, rfl⟩⟩
  | succ i ih =>
      intro hi_le
      obtain ⟨ih_proc, ih_mem⟩ := ih (Nat.le_of_succ_le hi_le)
      have hi_lt : i < t := Nat.lt_of_succ_le hi_le
      set cfg := execFromInit A (roundsExec A hW P i)
      have hsplit :
          execFromInit A (roundsExec A hW P (i + 1)) =
            execList A (execList A cfg (roundReadProcs A hW P i)) (roundOtherProcs A hW P i) := by
        simp [execFromInit, roundsExec_succ, roundExec, execList_append, cfg]
      rw [hsplit]
      have hread_hyp :
          ∀ p ∈ roundReadProcs A hW P i,
            i < soloTermStep A hW p ∧ soloIsRead A p i = true ∧
            cfg.proc p = soloState A p i ∧
            ∀ r, soloReadReg? A p i = some r → cfg.mem r = soloMem A p i r := by
        intro p hp
        rw [mem_roundReadProcs] at hp
        refine ⟨hp.2.1, hp.2.2, ?_, fun r hr => ?_⟩
        · have hmin : min i (soloTermStep A hW p) = i := Nat.min_eq_left (Nat.le_of_lt hp.2.1)
          rw [ih_proc p hp.1, hmin]
        · rcases ih_mem r with ⟨hnone, hinit⟩ | ⟨q, hqP, vq, hlw, hmem_q⟩
          · rw [hinit, soloMem_eq_lastSoloWriteBefore A hW p i r, hnone p hp.1]
            rfl
          · rw [hmem_q]
            exact hG.prefix_read_consistent i hi_lt p hp.1 q hqP r hp.2.1 hr vq hlw
      obtain ⟨hread_mem, hread_in, hread_out⟩ :=
        execList_readProcs_step A hW i (roundReadProcs A hW P i)
          (roundReadProcs_nodup A hW P i) cfg hread_hyp
      set cfg1 := execList A cfg (roundReadProcs A hW P i)
      have hother_hyp :
          ∀ p ∈ roundOtherProcs A hW P i,
            i < soloTermStep A hW p ∧ soloIsRead A p i = false ∧
            cfg1.proc p = soloState A p i := by
        intro p hp
        rw [mem_roundOtherProcs] at hp
        have hp_not_r : p ∉ roundReadProcs A hW P i := by
          rw [mem_roundReadProcs]
          intro h
          rw [hp.2.2] at h
          cases h.2.2
        have hmin : min i (soloTermStep A hW p) = i := Nat.min_eq_left (Nat.le_of_lt hp.2.1)
        exact ⟨hp.2.1, hp.2.2, by rw [hread_out p hp_not_r, ih_proc p hp.1, hmin]⟩
      have hother_same :
          ∀ p ∈ roundOtherProcs A hW P i, ∀ q ∈ roundOtherProcs A hW P i, ∀ r v₁ v₂,
            soloWritePair? A p i = some (r, v₁) → soloWritePair? A q i = some (r, v₂) → v₁ = v₂ := by
        intro p hp q hq r v₁ v₂ hw1 hw2
        rw [mem_roundOtherProcs] at hp hq
        exact hG.same_round_same_write i hi_lt p hp.1 q hq.1 r v₁ v₂ hp.2.1 hq.2.1 hw1 hw2
      obtain ⟨hoth_in, hoth_out, hoth_nowr, hoth_wr⟩ :=
        execList_otherProcs_step A hW i (roundOtherProcs A hW P i)
          (roundOtherProcs_nodup A hW P i) cfg1 hother_hyp hother_same
      refine ⟨fun p hpP => ?_, fun r => ?_⟩
      · by_cases hi_lt_p : i < soloTermStep A hW p
        · have hmin : min (i + 1) (soloTermStep A hW p) = i + 1 := Nat.min_eq_left hi_lt_p
          rw [hmin]
          cases hris : soloIsRead A p i
          · have hpO : p ∈ roundOtherProcs A hW P i :=
              (mem_roundOtherProcs A hW P i p).mpr ⟨hpP, hi_lt_p, hris⟩
            exact hoth_in p hpO
          · have hpR : p ∈ roundReadProcs A hW P i :=
              (mem_roundReadProcs A hW P i p).mpr ⟨hpP, hi_lt_p, hris⟩
            have hp_not_O : p ∉ roundOtherProcs A hW P i := by
              rw [mem_roundOtherProcs]
              intro h
              rw [hris] at h
              cases h.2.2
            rw [hoth_out p hp_not_O, hread_in p hpR]
        · have hge : soloTermStep A hW p ≤ i := by omega
          have hmin1 : min i (soloTermStep A hW p) = soloTermStep A hW p := Nat.min_eq_right hge
          have hmin2 : min (i + 1) (soloTermStep A hW p) = soloTermStep A hW p :=
            Nat.min_eq_right (by omega)
          have hp_not_R : p ∉ roundReadProcs A hW P i := by
            rw [mem_roundReadProcs]; intro h; exact hi_lt_p h.2.1
          have hp_not_O : p ∉ roundOtherProcs A hW P i := by
            rw [mem_roundOtherProcs]; intro h; exact hi_lt_p h.2.1
          rw [hoth_out p hp_not_O, hread_out p hp_not_R, ih_proc p hpP, hmin1, hmin2]
      · by_cases hex : ∃ p ∈ roundOtherProcs A hW P i, ∃ v, soloWritePair? A p i = some (r, v)
        · obtain ⟨p, hpO, v, hpw⟩ := hex
          have hmem_v := hoth_wr r p hpO v hpw
          rw [mem_roundOtherProcs] at hpO
          have hlw : lastSoloWriteBefore A hW p (i + 1) r = some v := by
            simp [lastSoloWriteBefore, hpO.2.1, hpw]
          exact Or.inr ⟨p, hpO.1, v, hlw, hmem_v⟩
        · push Not at hex
          have hmem_eq : (execList A cfg1 (roundOtherProcs A hW P i)).mem r = cfg.mem r := by
            rw [hoth_nowr r hex, hread_mem]
          have hsame_lw : ∀ q ∈ P,
              lastSoloWriteBefore A hW q (i + 1) r = lastSoloWriteBefore A hW q i r := by
            intro q hqP
            conv_lhs => unfold lastSoloWriteBefore
            by_cases hq_lt : i < soloTermStep A hW q
            · simp only [hq_lt, ↓reduceIte]
              cases hwr : soloWritePair? A q i with
              | none => rfl
              | some rv =>
                  rcases rv with ⟨r', v⟩
                  by_cases hrr : r' = r
                  · subst hrr
                    exfalso
                    have hnotr : soloIsRead A q i = false := by
                      simp only [soloWritePair?, writePair?] at hwr
                      cases hact : soloAction A q i with
                      | done _ => simp [hact] at hwr
                      | localStep _ => simp [hact] at hwr
                      | memOp reg op cont =>
                          cases op with
                          | read => simp [hact] at hwr
                          | write _ => simp [soloIsRead, isReadAction, hact]
                    exact hex q ((mem_roundOtherProcs A hW P i q).mpr ⟨hqP, hq_lt, hnotr⟩) v hwr
                  · simp [hrr]
            · simp [hq_lt]
          rcases ih_mem r with ⟨hnone, hinit⟩ | ⟨q, hqP, v, hlw, hmem_q⟩
          · refine Or.inl ⟨fun q hqP => ?_, hmem_eq.trans hinit⟩
            rw [hsame_lw q hqP, hnone q hqP]
          · refine Or.inr ⟨q, hqP, v, ?_, hmem_eq.trans hmem_q⟩
            rw [hsame_lw q hqP, hlw]

/-- Every process `p ∈ P` is `SoloIndist` in `roundsExec A hW P t` whenever
`GoodRoundSet A hW t P` holds. -/
theorem roundsExec_soloIndist (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {t : ℕ} {P : Finset (Fin N)} (hG : GoodRoundSet A hW t P) :
    ∀ p ∈ P, SoloIndist A (roundsExec A hW P t) p := by
  intro p hp
  unfold SoloIndist
  rw [roundsExec_count A hW P t hp]
  exact (roundsExec_sim_solo A hW hG t le_rfl).1 p hp

/-- **Weak Leader Election Round Termination Invariant (`Lemma 2`):** Under `GoodRoundSet A hW t P`,
at most one process in `P` can have terminated by round `t` (`soloTermStep A hW p ≤ t`). -/
theorem goodRoundSet_at_most_one_terminated (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {t : ℕ} {P : Finset (Fin N)} (hG : GoodRoundSet A hW t P) :
    (P.filter (fun p => soloTermStep A hW p ≤ t)).card ≤ 1 := by
  have hsub :
      P.filter (fun p => soloTermStep A hW p ≤ t) ⊆
        P.filter (fun p => (decision A (execFromInit A (roundsExec A hW P t)) p).isSome) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have hproc := (roundsExec_sim_solo A hW hG t le_rfl).1 p hp.1
    have hmin : min t (soloTermStep A hW p) = soloTermStep A hW p := Nat.min_eq_right hp.2
    rw [hmin] at hproc
    have hwin := soloTermStep_spec A hW p
    unfold decision
    rw [hproc]
    simpa [decision, soloState] using Option.isSome_iff_exists.mpr ⟨.leader, hwin⟩
  exact le_trans (Finset.card_le_card hsub)
    (weakLE_at_most_one_terminated_of_soloIndist A hW (roundsExec A hW P t) P
      (roundsExec_soloIndist A hW hG))

/-- The set of registers written by process `p` during its first `t` solo steps. -/
noncomputable def soloWriteRegs (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (p : Fin N) (t : ℕ) : Finset (Fin R) :=
  (Finset.range t).biUnion (fun j =>
    if j < soloTermStep A hW p then
      match soloWritePair? A p j with
      | some (r, _) => {r}
      | none => ∅
    else ∅)

/-- `soloWriteRegs` has cardinality at most `t`. -/
theorem soloWriteRegs_card_le (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (p : Fin N) (t : ℕ) : (soloWriteRegs A hW p t).card ≤ t := by
  calc
    (soloWriteRegs A hW p t).card
      ≤ ∑ j ∈ Finset.range t, (if j < soloTermStep A hW p then
          match soloWritePair? A p j with
          | some (r, _) => ({r} : Finset (Fin R)).card
          | none => (∅ : Finset (Fin R)).card
        else (∅ : Finset (Fin R)).card) := by
          refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j _ => ?_)
          split_ifs with h
          · cases soloWritePair? A p j <;> simp
          · simp
    _ ≤ ∑ _j ∈ Finset.range t, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · cases soloWritePair? A p j <;> simp
          · simp
    _ = t := by simp

/-- If `lastSoloWriteBefore A hW p t r = some v`, then `r ∈ soloWriteRegs A hW p t` and there
exists a latest round `j < t` (`j < soloTermStep A hW p`) at which `p` wrote `(r, v)`. -/
theorem exists_last_write_step_of_some (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (p : Fin N) (t : ℕ) (r : Fin R) (v : V)
    (hlw : lastSoloWriteBefore A hW p t r = some v) :
    r ∈ soloWriteRegs A hW p t ∧
      ∃ j < t, j < soloTermStep A hW p ∧ soloWritePair? A p j = some (r, v) := by
  induction t with
  | zero =>
      simp [lastSoloWriteBefore] at hlw
  | succ t ih =>
      unfold lastSoloWriteBefore at hlw
      by_cases ht : t < soloTermStep A hW p
      · simp only [ht, ↓reduceIte] at hlw
        cases hw : soloWritePair? A p t with
        | none =>
            rw [hw] at hlw
            obtain ⟨hreg, j, hj_lt, hj_s, hj_w⟩ := ih hlw
            refine ⟨?_, j, Nat.lt_succ_of_lt hj_lt, hj_s, hj_w⟩
            simp only [soloWriteRegs, Finset.mem_biUnion, Finset.mem_range] at hreg ⊢
            obtain ⟨k, hk, hkr⟩ := hreg
            exact ⟨k, Nat.lt_succ_of_lt hk, hkr⟩
        | some rv =>
            rcases rv with ⟨r', v'⟩
            rw [hw] at hlw
            by_cases hrr : r' = r
            · subst hrr
              simp only [↓reduceIte, Option.some.injEq] at hlw
              subst hlw
              refine ⟨?_, t, Nat.lt_succ_self t, ht, hw⟩
              simp only [soloWriteRegs, Finset.mem_biUnion, Finset.mem_range]
              exact ⟨t, Nat.lt_succ_self t, by simp [ht, hw]⟩
            · simp only [hrr, ↓reduceIte] at hlw
              obtain ⟨hreg, j, hj_lt, hj_s, hj_w⟩ := ih hlw
              refine ⟨?_, j, Nat.lt_succ_of_lt hj_lt, hj_s, hj_w⟩
              simp only [soloWriteRegs, Finset.mem_biUnion, Finset.mem_range] at hreg ⊢
              obtain ⟨k, hk, hkr⟩ := hreg
              exact ⟨k, Nat.lt_succ_of_lt hk, hkr⟩
      · simp only [ht, ↓reduceIte] at hlw
        obtain ⟨hreg, j, hj_lt, hj_s, hj_w⟩ := ih hlw
        refine ⟨?_, j, Nat.lt_succ_of_lt hj_lt, hj_s, hj_w⟩
        simp only [soloWriteRegs, Finset.mem_biUnion, Finset.mem_range] at hreg ⊢
        obtain ⟨k, hk, hkr⟩ := hreg
        exact ⟨k, Nat.lt_succ_of_lt hk, hkr⟩

end RoundConstruction

/-! ## Section 2: Conflict Faction Graph (Rules 1–2) and Terminated-Singleton Swap -/

section ConflictGraph

variable {N R : ℕ} {S V : Type} [DecidableEq V]

/-- Equivalence classifier grouping processes at round `t`: same poised write `(r, v)`, same poised
read `(r, lastWrite)`, same `localStep`, or identical process (for terminated processes). -/
noncomputable def sameGroupBool (A : RWAlgo N R S V) (hW : WeakLeaderElection A) (t : ℕ)
    (p q : Fin N) : Bool :=
  if _hp : t < soloTermStep A hW p then
    if _hq : t < soloTermStep A hW q then
      match soloAction A p t, soloAction A q t with
      | .memOp r1 (.write v1) _, .memOp r2 (.write v2) _ => decide (r1 = r2 ∧ v1 = v2)
      | .memOp r1 .read _, .memOp r2 .read _ =>
          decide (r1 = r2 ∧ lastSoloWriteBefore A hW p t r1 = lastSoloWriteBefore A hW q t r1)
      | .localStep _, .localStep _ => true
      | _, _ => false
    else false
  else
    if _hq : t < soloTermStep A hW q then false else decide (p = q)

/-- Reflexivity of `sameGroupBool`. -/
theorem sameGroupBool_refl (A : RWAlgo N R S V) (hW : WeakLeaderElection A) (t : ℕ)
    (p : Fin N) : sameGroupBool A hW t p p = true := by
  unfold sameGroupBool
  split_ifs with hp
  · cases hact : soloAction A p t with
    | done res =>
        exfalso
        have hdec : decision A (soloCfg A p t) p = some res := by
          unfold decision
          change (soloAction A p t).decision? = some res
          rw [hact]
          rfl
        rw [solo_not_done_of_lt A hW p hp] at hdec
        cases hdec
    | localStep _ => simp
    | memOp r op _ =>
        cases op <;> simp
  · simp

/-- Symmetry of `sameGroupBool`. -/
theorem sameGroupBool_symm (A : RWAlgo N R S V) (hW : WeakLeaderElection A) (t : ℕ)
    {p q : Fin N} (h : sameGroupBool A hW t p q = true) :
    sameGroupBool A hW t q p = true := by
  unfold sameGroupBool at h ⊢
  by_cases hp : t < soloTermStep A hW p <;> by_cases hq : t < soloTermStep A hW q <;>
    simp only [hp, hq, ↓reduceDIte] at h ⊢
  · cases h1 : soloAction A p t with
    | done _ => cases h2 : soloAction A q t <;> simp [h1, h2] at h
    | localStep _ =>
        cases h2 : soloAction A q t <;> simp [h1, h2] at h ⊢
    | memOp r1 op1 _ =>
        cases h2 : soloAction A q t with
        | done _ => simp [h1, h2] at h
        | localStep _ => simp [h1, h2] at h
        | memOp r2 op2 _ =>
            cases op1 <;> cases op2 <;> simp only [h1, h2, decide_eq_true_eq] at h ⊢
            · rcases h with ⟨rfl, hlw⟩
              exact ⟨rfl, hlw.symm⟩
            · exact absurd h Bool.false_ne_true
            · exact absurd h Bool.false_ne_true
            · rcases h with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl⟩
  · exact absurd h Bool.false_ne_true
  · exact absurd h Bool.false_ne_true
  · simp only [decide_eq_true_eq] at h ⊢
    exact h.symm

/-- Transitivity of `sameGroupBool`. -/
theorem sameGroupBool_trans (A : RWAlgo N R S V) (hW : WeakLeaderElection A) (t : ℕ)
    {p q s : Fin N} (h1 : sameGroupBool A hW t p q = true)
    (h2 : sameGroupBool A hW t q s = true) :
    sameGroupBool A hW t p s = true := by
  unfold sameGroupBool at h1 h2 ⊢
  by_cases hp : t < soloTermStep A hW p <;> by_cases hq : t < soloTermStep A hW q <;>
    by_cases hs : t < soloTermStep A hW s <;>
    simp only [hp, hq, hs, ↓reduceDIte] at h1 h2 ⊢
  · cases ha1 : soloAction A p t with
    | done _ => cases ha2 : soloAction A q t <;> simp [ha1, ha2] at h1
    | localStep _ =>
        cases ha2 : soloAction A q t <;> cases ha3 : soloAction A s t <;>
          simp [ha1, ha2, ha3] at h1 h2 ⊢
    | memOp r1 op1 _ =>
        cases ha2 : soloAction A q t with
        | done _ => simp [ha1, ha2] at h1
        | localStep _ => simp [ha1, ha2] at h1
        | memOp r2 op2 _ =>
            cases ha3 : soloAction A s t with
            | done _ => simp [ha2, ha3] at h2
            | localStep _ => simp [ha2, ha3] at h2
            | memOp r3 op3 _ =>
                cases op1 <;> cases op2 <;> cases op3 <;>
                  simp only [ha1, ha2, ha3, decide_eq_true_eq] at h1 h2 ⊢
                · rcases h1 with ⟨rfl, hl12⟩
                  rcases h2 with ⟨rfl, hl23⟩
                  exact ⟨rfl, hl12.trans hl23⟩
                · exact absurd h2 Bool.false_ne_true
                · exact absurd h1 Bool.false_ne_true
                · exact absurd h1 Bool.false_ne_true
                · exact absurd h1 Bool.false_ne_true
                · exact absurd h2 Bool.false_ne_true
                · exact absurd h2 Bool.false_ne_true
                · rcases h1 with ⟨rfl, rfl⟩
                  exact h2
  · exact absurd h2 Bool.false_ne_true
  · exact absurd h1 Bool.false_ne_true
  · exact absurd h1 Bool.false_ne_true
  · exact absurd h1 Bool.false_ne_true
  · exact absurd h2 Bool.false_ne_true
  · exact absurd h2 Bool.false_ne_true
  · simp only [decide_eq_true_eq] at h1 h2 ⊢
    exact h1.trans h2

/-- Canonical group representative inside `{ x : Fin N // x ∈ P }`, chosen as the minimum `Fin N`
element of `P` in the same group. -/
noncomputable def groupRep (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (t : ℕ) (p : ↥P) : ↥P :=
  let G := P.filter (fun q => sameGroupBool A hW t p.1 q)
  have hne : G.Nonempty := ⟨p.1, Finset.mem_filter.mpr ⟨p.2, sameGroupBool_refl A hW t p.1⟩⟩
  ⟨G.min' hne, (Finset.mem_filter.mp (Finset.min'_mem G hne)).1⟩

/-- Every element belongs to the same group as its `groupRep`. -/
theorem sameGroupBool_groupRep (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (t : ℕ) (p : ↥P) :
    sameGroupBool A hW t p.1 (groupRep A hW P t p).1 = true := by
  dsimp only [groupRep]
  set G := P.filter (fun q => sameGroupBool A hW t p.1 q)
  have hne : G.Nonempty := ⟨p.1, Finset.mem_filter.mpr ⟨p.2, sameGroupBool_refl A hW t p.1⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem G hne)).2

/-- Equivalence characterization: `groupRep p = groupRep q ↔ sameGroupBool p.1 q.1 = true`. -/
theorem groupRep_eq_iff (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (t : ℕ) (p q : ↥P) :
    groupRep A hW P t p = groupRep A hW P t q ↔ sameGroupBool A hW t p.1 q.1 = true := by
  constructor
  · intro heq
    have hp := sameGroupBool_groupRep A hW P t p
    have hq := sameGroupBool_groupRep A hW P t q
    rw [heq] at hp
    exact sameGroupBool_trans A hW t hp (sameGroupBool_symm A hW t hq)
  · intro hsame
    apply Subtype.ext
    dsimp only [groupRep]
    have hset :
        P.filter (fun x => sameGroupBool A hW t p.1 x) =
          P.filter (fun x => sameGroupBool A hW t q.1 x) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx, hpx⟩ => ⟨hx, sameGroupBool_trans A hW t (sameGroupBool_symm A hW t hsame) hpx⟩,
        fun ⟨hx, hqx⟩ => ⟨hx, sameGroupBool_trans A hW t hsame hqx⟩⟩
    congr 1

/-- Idempotence of `groupRep`. -/
theorem groupRep_idem (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (t : ℕ) (p : ↥P) :
    groupRep A hW P t (groupRep A hW P t p) = groupRep A hW P t p :=
  (groupRep_eq_iff A hW P t _ _).mpr (sameGroupBool_symm A hW t (sameGroupBool_groupRep A hW P t p))

/-- Rule 1 super-edge test (`p` wrote `v_p` to `r` during `E_t`, and group representative `A_rep`
is active and poised to read `r` with solo expectation `≠ v_p`). -/
noncomputable def isRule1Bool (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (t : ℕ) (p aRep : ↥P) : Bool :=
  decide (groupRep A hW P t aRep = aRep) && decide (t < soloTermStep A hW aRep.1) &&
  match soloReadReg? A aRep.1 t with
  | some r =>
      match lastSoloWriteBefore A hW p.1 t r with
      | some vp => decide (vp ≠ soloMem A aRep.1 t r)
      | none => false
  | none => false

/-- Rule 2 super-edge test (both `p` and group representative `bRep` are active and poised to
write different values to the same register `r` at round `t`). -/
noncomputable def isRule2Bool (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (t : ℕ) (p bRep : ↥P) : Bool :=
  decide (groupRep A hW P t bRep = bRep) && decide (t < soloTermStep A hW p.1) &&
  decide (t < soloTermStep A hW bRep.1) &&
  match soloWritePair? A p.1 t, soloWritePair? A bRep.1 t with
  | some (r1, v1), some (r2, v2) => decide (r1 = r2 ∧ v1 ≠ v2)
  | _, _ => false

/-- Neither Rule 1 nor Rule 2 can ever emit a super-edge from `p` to its own faction
`groupRep p`. -/
theorem conflict_no_self_faction (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (t : ℕ) (e : ↥P × ↥P)
    (he : isRule1Bool A hW P t e.1 e.2 = true ∨ isRule2Bool A hW P t e.1 e.2 = true) :
    e.2 ≠ groupRep A hW P t e.1 := by
  intro heq
  rcases e with ⟨p, a⟩
  dsimp only at he heq
  have hsame : sameGroupBool A hW t p.1 a.1 = true := by
    rw [← groupRep_eq_iff A hW P t p a]
    rcases he with hr1 | hr2
    · simp only [isRule1Bool, Bool.and_eq_true, decide_eq_true_eq] at hr1
      exact (hr1.1.1.trans heq).symm
    · simp only [isRule2Bool, Bool.and_eq_true, decide_eq_true_eq] at hr2
      exact (hr2.1.1.1.trans heq).symm
  rcases he with hr1 | hr2
  · simp only [isRule1Bool, Bool.and_eq_true, decide_eq_true_eq] at hr1
    rcases hr1 with ⟨⟨_, ha_lt⟩, hmatch⟩
    cases hrr : soloReadReg? A a.1 t with
    | none => simp [hrr] at hmatch
    | some r =>
        cases hlw : lastSoloWriteBefore A hW p.1 t r with
        | none => simp [hrr, hlw] at hmatch
        | some vp =>
            simp only [hrr, hlw, decide_eq_true_eq] at hmatch
            unfold sameGroupBool at hsame
            by_cases hp : t < soloTermStep A hW p.1 <;>
              by_cases hq : t < soloTermStep A hW a.1 <;>
              simp only [hp, hq, ↓reduceDIte] at hsame
            · unfold soloReadReg? readReg? at hrr
              cases ha1 : soloAction A p.1 t with
              | done _ => cases ha2 : soloAction A a.1 t <;> simp [ha1, ha2] at hsame
              | localStep _ =>
                  cases ha2 : soloAction A a.1 t <;> simp [ha1, ha2] at hsame
                  simp [ha2] at hrr
              | memOp r1 op1 _ =>
                  cases ha2 : soloAction A a.1 t with
                  | done _ => simp [ha1, ha2] at hsame
                  | localStep _ => simp [ha1, ha2] at hsame
                  | memOp r2 op2 _ =>
                      cases op1 with
                      | write _ =>
                          cases op2 with
                          | read => simp [ha1, ha2] at hsame
                          | write _ => simp [ha2] at hrr
                      | read =>
                          cases op2 with
                          | write _ => simp [ha1, ha2] at hsame
                          | read =>
                              simp only [ha1, ha2, decide_eq_true_eq] at hsame
                              simp only [ha2] at hrr
                              have hr_eq : r2 = r := Option.some.inj hrr
                              subst hr_eq
                              rcases hsame with ⟨rfl, hlw_eq⟩
                              rw [soloMem_eq_lastSoloWriteBefore A hW a.1 t r1, ← hlw_eq, hlw] at hmatch
                              exact hmatch rfl
            · exact absurd hsame Bool.false_ne_true
            · exact absurd hsame Bool.false_ne_true
            · exact absurd ha_lt hq
  · simp only [isRule2Bool, Bool.and_eq_true, decide_eq_true_eq] at hr2
    rcases hr2 with ⟨⟨⟨_, hp_lt⟩, ha_lt⟩, hmatch⟩
    cases hw1 : soloWritePair? A p.1 t with
    | none => simp [hw1] at hmatch
    | some rv1 =>
        cases hw2 : soloWritePair? A a.1 t with
        | none => simp [hw1, hw2] at hmatch
        | some rv2 =>
            rcases rv1 with ⟨r1, v1⟩
            rcases rv2 with ⟨r2, v2⟩
            simp only [hw1, hw2, decide_eq_true_eq] at hmatch
            unfold sameGroupBool at hsame
            simp only [hp_lt, ha_lt, ↓reduceDIte] at hsame
            unfold soloWritePair? writePair? at hw1 hw2
            cases ha1 : soloAction A p.1 t with
            | done _ => simp [ha1] at hw1
            | localStep _ => simp [ha1] at hw1
            | memOp reg1 op1 _ =>
                cases ha2 : soloAction A a.1 t with
                | done _ => simp [ha2] at hw2
                | localStep _ => simp [ha2] at hw2
                | memOp reg2 op2 _ =>
                    cases op1 with
                    | read => simp [ha1] at hw1
                    | write w1 =>
                        cases op2 with
                        | read => simp [ha2] at hw2
                        | write w2 =>
                            simp only [ha1, Option.some.injEq, Prod.mk.injEq] at hw1
                            simp only [ha2, Option.some.injEq, Prod.mk.injEq] at hw2
                            simp only [ha1, ha2, decide_eq_true_eq] at hsame
                            rcases hw1 with ⟨rfl, rfl⟩
                            rcases hw2 with ⟨rfl, rfl⟩
                            exact hmatch.2 hsame.2

/-- Construct the conflict `FactionGraph` at round `t` over active set `P`. -/
noncomputable def conflictFactionGraph (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    (P : Finset (Fin N)) (t : ℕ) : FactionGraph ↥P ↥P where
  factionOf := groupRep A hW P t
  superEdges := Finset.univ.filter (fun e => isRule1Bool A hW P t e.1 e.2 || isRule2Bool A hW P t e.1 e.2)
  no_self_faction := fun e he => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true] at he
    exact conflict_no_self_faction A hW P t e he

/-- Rule 1 out-degree bound: for every `p : ↥P`, the number of `aRep` with `isRule1Bool p aRep`
is at most `t ^ 2`. -/
theorem rule1_outNhd_card_le (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {P : Finset (Fin N)} {t : ℕ} (hG : GoodRoundSet A hW t P) (p : ↥P) :
    ((Finset.univ : Finset ↥P).filter (fun aRep => isRule1Bool A hW P t p aRep)).card ≤ t ^ 2 := by
  classical
  set R1 := (Finset.univ : Finset ↥P).filter (fun aRep => isRule1Bool A hW P t p aRep)
  set target := (soloWriteRegs A hW p.1 t) ×ˢ (Finset.range t)
  have htarget_card : target.card ≤ t ^ 2 := by
    rw [Finset.card_product, Finset.card_range, pow_two]
    exact Nat.mul_le_mul_right t (soloWriteRegs_card_le A hW p.1 t)
  have hwitness : ∀ aRep : ↥P, aRep ∈ R1 →
      ∃ pair ∈ target,
        ∃ r, soloReadReg? A aRep.1 t = some r ∧ pair.1 = r ∧
          (match lastSoloWriteBefore A hW aRep.1 t r with
          | none => ∃ vp, lastSoloWriteBefore A hW p.1 t r = some vp ∧
              pair.2 < soloTermStep A hW p.1 ∧
              soloWritePair? A p.1 pair.2 = some (r, vp)
          | some va =>
              (∃ vp, lastSoloWriteBefore A hW p.1 t r = some vp ∧ va ≠ vp) ∧
              pair.2 < soloTermStep A hW aRep.1 ∧
              soloWritePair? A aRep.1 pair.2 = some (r, va)) := by
    intro aRep ha
    rw [Finset.mem_filter] at ha
    have hr1 := ha.2
    simp only [isRule1Bool, Bool.and_eq_true, decide_eq_true_eq] at hr1
    rcases hr1 with ⟨⟨_, _⟩, hmatch⟩
    cases hrr : soloReadReg? A aRep.1 t with
    | none => simp [hrr] at hmatch
    | some r =>
        cases hlp : lastSoloWriteBefore A hW p.1 t r with
        | none => simp [hrr, hlp] at hmatch
        | some vp =>
            simp only [hrr, hlp, decide_eq_true_eq] at hmatch
            obtain ⟨hr_reg, j_p, hjp_lt, hjp_s, hjp_wr⟩ :=
              exists_last_write_step_of_some A hW p.1 t r vp hlp
            cases hla : lastSoloWriteBefore A hW aRep.1 t r with
            | none =>
                refine ⟨(r, j_p), Finset.mem_product.mpr ⟨hr_reg, Finset.mem_range.mpr hjp_lt⟩,
                  r, rfl, rfl, ?_⟩
                simp only [hla]
                exact ⟨vp, hlp, hjp_s, hjp_wr⟩
            | some va =>
                obtain ⟨_, j_a, hja_lt, hja_s, hja_wr⟩ :=
                  exists_last_write_step_of_some A hW aRep.1 t r va hla
                have hva_ne : va ≠ vp := by
                  intro heq
                  apply hmatch
                  rw [soloMem_eq_lastSoloWriteBefore A hW aRep.1 t r, hla]
                  exact heq.symm
                refine ⟨(r, j_a), Finset.mem_product.mpr ⟨hr_reg, Finset.mem_range.mpr hja_lt⟩,
                  r, rfl, rfl, ?_⟩
                simp only [hla]
                exact ⟨⟨vp, hlp, hva_ne⟩, hja_s, hja_wr⟩
  -- Avoid `Fin R` witness when `R = 0` by noting `R1` is empty when `R = 0`:
  by_cases hR : R = 0
  · subst hR
    have hR1_empty : R1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro aRep ha
      obtain ⟨_, _, r, _⟩ := hwitness aRep ha
      exact Fin.elim0 r
    rw [hR1_empty, Finset.card_empty]
    exact Nat.zero_le _
  have hR_pos : 0 < R := Nat.pos_of_ne_zero hR
  let mapFn' : ↥P → Fin R × ℕ := fun aRep =>
    if h : aRep ∈ R1 then Classical.choose (hwitness aRep h) else (⟨0, hR_pos⟩, 0)
  have hmaps : ∀ aRep ∈ R1, mapFn' aRep ∈ target := by
    intro aRep ha
    have hspec := (Classical.choose_spec (hwitness aRep ha)).1
    dsimp only [mapFn']
    split_ifs
    exact hspec
  have hinj : Set.InjOn mapFn' R1 := by
    intro a₁ ha₁ a₂ ha₂ heq
    have ha₁' : a₁ ∈ R1 := Finset.mem_coe.mp ha₁
    have ha₂' : a₂ ∈ R1 := Finset.mem_coe.mp ha₂
    have hm1 : mapFn' a₁ = Classical.choose (hwitness a₁ ha₁') := by
      dsimp only [mapFn']
      split_ifs
      rfl
    have hm2 : mapFn' a₂ = Classical.choose (hwitness a₂ ha₂') := by
      dsimp only [mapFn']
      split_ifs
      rfl
    rw [hm1, hm2] at heq
    have hs1 := (Classical.choose_spec (hwitness a₁ ha₁)).2
    have hs2 := (Classical.choose_spec (hwitness a₂ ha₂)).2
    obtain ⟨r₁, hr1_read, hr1_eq, hbody1⟩ := hs1
    obtain ⟨r₂, hr2_read, hr2_eq, hbody2⟩ := hs2
    have hr_eq : r₁ = r₂ := by
      rw [← hr1_eq, ← hr2_eq, heq]
    subst hr_eq
    have hj_eq : (Classical.choose (hwitness a₁ ha₁)).2 = (Classical.choose (hwitness a₂ ha₂)).2 :=
      congrArg Prod.snd heq
    have hj_lt : (Classical.choose (hwitness a₁ ha₁)).2 < t :=
      Finset.mem_range.mp (Finset.mem_product.mp
        (Classical.choose_spec (hwitness a₁ ha₁)).1).2
    have ha1_rule : isRule1Bool A hW P t p a₁ = true := (Finset.mem_filter.mp ha₁).2
    have ha2_rule : isRule1Bool A hW P t p a₂ = true := (Finset.mem_filter.mp ha₂).2
    simp only [isRule1Bool, Bool.and_eq_true, decide_eq_true_eq] at ha1_rule ha2_rule
    have hrep1 := ha1_rule.1.1
    have hlt1 := ha1_rule.1.2
    have hrep2 := ha2_rule.1.1
    have hlt2 := ha2_rule.1.2
    have hsame_lw :
        lastSoloWriteBefore A hW a₁.1 t r₁ = lastSoloWriteBefore A hW a₂.1 t r₁ := by
      cases hla1 : lastSoloWriteBefore A hW a₁.1 t r₁ with
      | none =>
          simp only [hla1] at hbody1
          obtain ⟨vp1, hlp1, hjp_s, hwr1⟩ := hbody1
          cases hla2 : lastSoloWriteBefore A hW a₂.1 t r₁ with
          | none => rfl
          | some va2 =>
              simp only [hla2, ← hj_eq] at hbody2
              obtain ⟨⟨vp2, hlp2, hne2⟩, hja_s, hwr2⟩ := hbody2
              rw [hlp1] at hlp2
              have hvp : vp1 = vp2 := Option.some.inj hlp2
              have hsame_val := hG.same_round_same_write
                (Classical.choose (hwitness a₁ ha₁)).2 hj_lt
                p.1 p.2 a₂.1 a₂.2 r₁ vp1 va2 hjp_s hja_s hwr1 hwr2
              exact absurd (hvp ▸ hsame_val).symm hne2
      | some va1 =>
          simp only [hla1] at hbody1
          obtain ⟨⟨vp1, hlp1, hne1⟩, hja1_s, hwr1⟩ := hbody1
          cases hla2 : lastSoloWriteBefore A hW a₂.1 t r₁ with
          | none =>
              simp only [hla2, ← hj_eq] at hbody2
              obtain ⟨vp2, hlp2, hjp_s, hwr2⟩ := hbody2
              rw [hlp1] at hlp2
              have hvp : vp1 = vp2 := Option.some.inj hlp2
              have hsame_val := hG.same_round_same_write
                (Classical.choose (hwitness a₁ ha₁)).2 hj_lt
                a₁.1 a₁.2 p.1 p.2 r₁ va1 vp2 hja1_s hjp_s hwr1 hwr2
              exact absurd (hvp ▸ hsame_val) hne1
          | some va2 =>
              simp only [hla2, ← hj_eq] at hbody2
              obtain ⟨_, hja2_s, hwr2⟩ := hbody2
              have hsame_val := hG.same_round_same_write
                (Classical.choose (hwitness a₁ ha₁)).2 hj_lt
                a₁.1 a₁.2 a₂.1 a₂.2 r₁ va1 va2 hja1_s hja2_s hwr1 hwr2
              rw [hsame_val]
    have hsame : sameGroupBool A hW t a₁.1 a₂.1 = true := by
      unfold sameGroupBool
      simp only [hlt1, hlt2, ↓reduceDIte]
      unfold soloReadReg? readReg? at hr1_read hr2_read
      cases hact1 : soloAction A a₁.1 t with
      | done _ => simp [hact1] at hr1_read
      | localStep _ => simp [hact1] at hr1_read
      | memOp ra opa _ =>
          cases hact2 : soloAction A a₂.1 t with
          | done _ => simp [hact2] at hr2_read
          | localStep _ => simp [hact2] at hr2_read
          | memOp rb opb _ =>
              cases opa with
              | write _ => simp [hact1] at hr1_read
              | read =>
                  cases opb with
                  | write _ => simp [hact2] at hr2_read
                  | read =>
                      simp only [hact1, Option.some.injEq] at hr1_read
                      simp only [hact2, Option.some.injEq] at hr2_read
                      subst hr1_read hr2_read
                      simp [hsame_lw]
    rw [← hrep1, ← hrep2, groupRep_eq_iff]
    exact hsame
  exact le_trans (Finset.card_le_card_of_injOn mapFn' hmaps hinj) htarget_card

/-- Rule 2 out-degree bound: for every `p : ↥P`, the number of `bRep` with `isRule2Bool p bRep`
is at most `Q - 1`, where `Q` is the algorithm's bounded value contention. -/
theorem rule2_outNhd_card_le (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {P : Finset (Fin N)} {t Q : ℕ} (hG : GoodRoundSet A hW t P)
    (hQ : HasBoundedValueContention A Q) (p : ↥P) :
    ((Finset.univ : Finset ↥P).filter (fun bRep => isRule2Bool A hW P t p bRep)).card ≤ Q - 1 := by
  classical
  set R2 := (Finset.univ : Finset ↥P).filter (fun bRep => isRule2Bool A hW P t p bRep)
  by_cases hp_lt : t < soloTermStep A hW p.1
  · cases hw_p : soloWritePair? A p.1 t with
    | none =>
        have hR2_empty : R2 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro b hb
          rw [Finset.mem_filter] at hb
          simp [isRule2Bool, hp_lt, hw_p] at hb
        rw [hR2_empty, Finset.card_empty]
        exact Nat.zero_le _
    | some rv0 =>
        rcases rv0 with ⟨r0, v0⟩
        set cfg := execFromInit A (roundsExec A hW P t)
        set target := (poisedWriteValues A cfg r0).erase v0
        have hp_proc : cfg.proc p.1 = soloState A p.1 t := by
          have hsim := (roundsExec_sim_solo A hW hG t le_rfl).1 p.1 p.2
          rw [Nat.min_eq_left (Nat.le_of_lt hp_lt)] at hsim
          exact hsim
        have hp_poised : poisedWriteVal A cfg p.1 r0 = some v0 := by
          unfold poisedWriteVal
          rw [hp_proc]
          unfold soloWritePair? writePair? at hw_p
          change (match soloAction A p.1 t with
            | .memOp reg (.write v) _ => if reg = r0 then some v else none
            | _ => none) = some v0
          cases hact : soloAction A p.1 t with
          | done _ => simp [hact] at hw_p
          | localStep _ => simp [hact] at hw_p
          | memOp reg op cont =>
              cases op with
              | read => simp [hact] at hw_p
              | write w =>
                  simp only [hact, Option.some.injEq, Prod.mk.injEq] at hw_p
                  rcases hw_p with ⟨rfl, rfl⟩
                  simp
        have hv0_mem : v0 ∈ poisedWriteValues A cfg r0 :=
          (mem_poisedWriteValues A cfg r0 v0).mpr ⟨p.1, hp_poised⟩
        have htarget_card : target.card ≤ Q - 1 := by
          rw [Finset.card_erase_of_mem hv0_mem]
          exact Nat.sub_le_sub_right (hQ (roundsExec A hW P t) r0) 1
        let mapFn : ↥P → V := fun bRep =>
          match soloWritePair? A bRep.1 t with
          | some (_, v) => v
          | none => v0
        have hmaps : ∀ bRep ∈ R2, mapFn bRep ∈ target := by
          intro bRep hb
          rw [Finset.mem_filter] at hb
          have hr2 := hb.2
          simp only [isRule2Bool, Bool.and_eq_true, decide_eq_true_eq, hp_lt, hw_p] at hr2
          rcases hr2 with ⟨⟨_, hb_lt⟩, hmatch⟩
          cases hw_b : soloWritePair? A bRep.1 t with
          | none => simp [hw_b] at hmatch
          | some rvb =>
              rcases rvb with ⟨rb, vb⟩
              simp only [hw_b, decide_eq_true_eq] at hmatch
              rcases hmatch with ⟨hr_eq, hv_ne⟩
              subst hr_eq
              have hb_proc : cfg.proc bRep.1 = soloState A bRep.1 t := by
                have hsim := (roundsExec_sim_solo A hW hG t le_rfl).1 bRep.1 bRep.2
                rw [Nat.min_eq_left (Nat.le_of_lt hb_lt)] at hsim
                exact hsim
              have hb_poised : poisedWriteVal A cfg bRep.1 r0 = some vb := by
                unfold poisedWriteVal
                rw [hb_proc]
                unfold soloWritePair? writePair? at hw_b
                change (match soloAction A bRep.1 t with
                  | .memOp reg (.write v) _ => if reg = r0 then some v else none
                  | _ => none) = some vb
                cases hact : soloAction A bRep.1 t with
                | done _ => simp [hact] at hw_b
                | localStep _ => simp [hact] at hw_b
                | memOp reg op cont =>
                    cases op with
                    | read => simp [hact] at hw_b
                    | write w =>
                        simp only [hact, Option.some.injEq, Prod.mk.injEq] at hw_b
                        rcases hw_b with ⟨rfl, rfl⟩
                        simp
              have hmap_eq : mapFn bRep = vb := by
                simp [mapFn, hw_b]
              rw [hmap_eq, Finset.mem_erase]
              exact ⟨hv_ne.symm, (mem_poisedWriteValues A cfg r0 vb).mpr ⟨bRep.1, hb_poised⟩⟩
        have hinj : Set.InjOn mapFn R2 := by
          intro b₁ hb₁ b₂ hb₂ heq
          have hb1_r : isRule2Bool A hW P t p b₁ = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hb₁)).2
          have hb2_r : isRule2Bool A hW P t p b₂ = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hb₂)).2
          simp only [isRule2Bool, Bool.and_eq_true, decide_eq_true_eq, hp_lt, hw_p,
            and_true] at hb1_r hb2_r
          rcases hb1_r with ⟨⟨hb1_rep, hb1_lt⟩, hmatch1⟩
          rcases hb2_r with ⟨⟨hb2_rep, hb2_lt⟩, hmatch2⟩
          cases hw1 : soloWritePair? A b₁.1 t with
          | none => simp [hw1] at hmatch1
          | some rv1 =>
              rcases rv1 with ⟨r1, v1⟩
              simp only [hw1, decide_eq_true_eq] at hmatch1
              cases hw2 : soloWritePair? A b₂.1 t with
              | none => simp [hw2] at hmatch2
              | some rv2 =>
                  rcases rv2 with ⟨r2, v2⟩
                  simp only [hw2, decide_eq_true_eq] at hmatch2
                  rcases hmatch1 with ⟨hr1_eq, _⟩
                  rcases hmatch2 with ⟨hr2_eq, _⟩
                  have hm1 : mapFn b₁ = v1 := by simp [mapFn, hw1]
                  have hm2 : mapFn b₂ = v2 := by simp [mapFn, hw2]
                  rw [hm1, hm2] at heq
                  subst hr1_eq hr2_eq heq
                  have hsame : sameGroupBool A hW t b₁.1 b₂.1 = true := by
                    unfold sameGroupBool
                    simp only [hb1_lt, hb2_lt, ↓reduceDIte]
                    unfold soloWritePair? writePair? at hw1 hw2
                    cases ha1 : soloAction A b₁.1 t with
                    | done _ => simp [ha1] at hw1
                    | localStep _ => simp [ha1] at hw1
                    | memOp reg1 op1 _ =>
                        cases ha2 : soloAction A b₂.1 t with
                        | done _ => simp [ha2] at hw2
                        | localStep _ => simp [ha2] at hw2
                        | memOp reg2 op2 _ =>
                            cases op1 with
                            | read => simp [ha1] at hw1
                            | write w1 =>
                                cases op2 with
                                | read => simp [ha2] at hw2
                                | write w2 =>
                                    simp only [ha1, Option.some.injEq, Prod.mk.injEq] at hw1
                                    simp only [ha2, Option.some.injEq, Prod.mk.injEq] at hw2
                                    rcases hw1 with ⟨rfl, rfl⟩
                                    rcases hw2 with ⟨rfl, rfl⟩
                                    simp
                  rw [← hb1_rep, ← hb2_rep, groupRep_eq_iff]
                  exact hsame
        exact le_trans (Finset.card_le_card_of_injOn mapFn hmaps hinj) htarget_card
  · have hR2_empty : R2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      rw [Finset.mem_filter] at hb
      simp [isRule2Bool, hp_lt] at hb
    rw [hR2_empty, Finset.card_empty]
    exact Nat.zero_le _

/-- Total super-edge count bound in `conflictFactionGraph`: `|E⋆| ≤ |P| * (t ^ 2 + (Q - 1))`. -/
theorem conflictFactionGraph_superEdges_card_le (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {P : Finset (Fin N)} {t Q : ℕ} (hG : GoodRoundSet A hW t P)
    (hQ : HasBoundedValueContention A Q) :
    (conflictFactionGraph A hW P t).superEdges.card ≤ P.card * (t ^ 2 + (Q - 1)) := by
  let G := conflictFactionGraph A hW P t
  have hout : ∀ p : ↥P, (G.outNhd p).card ≤ t ^ 2 + (Q - 1) := by
    intro p
    have hsub :
        G.outNhd p ⊆
          Finset.univ.filter (fun q => isRule1Bool A hW P t p q) ∪
            Finset.univ.filter (fun q => isRule2Bool A hW P t p q) := by
      intro q hq
      rw [FactionGraph.mem_outNhd] at hq
      simp only [G, conflictFactionGraph, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.or_eq_true] at hq
      rw [Finset.mem_union]
      rcases hq with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h2⟩)
    calc
      (G.outNhd p).card
        ≤ (Finset.univ.filter (fun q => isRule1Bool A hW P t p q) ∪
            Finset.univ.filter (fun q => isRule2Bool A hW P t p q)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun q => isRule1Bool A hW P t p q)).card +
            (Finset.univ.filter (fun q => isRule2Bool A hW P t p q)).card := Finset.card_union_le _ _
      _ ≤ t ^ 2 + (Q - 1) :=
          Nat.add_le_add (rule1_outNhd_card_le A hW hG p) (rule2_outNhd_card_le A hW hG hQ p)
  rw [← G.sum_outNhd_card]
  calc
    ∑ p : ↥P, (G.outNhd p).card
      ≤ ∑ _p : ↥P, (t ^ 2 + (Q - 1)) := Finset.sum_le_sum fun p _ => hout p
    _ = Fintype.card ↥P * (t ^ 2 + (Q - 1)) := by simp
    _ = P.card * (t ^ 2 + (Q - 1)) := by rw [Fintype.card_coe]

/-- Same-group processes share any poised write `(r, v)`. -/
private theorem sameGroupBool_soloWritePair?_eq (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {t : ℕ} {p q : Fin N} {r : Fin R} {v : V}
    (hsame : sameGroupBool A hW t p q = true) (hp : t < soloTermStep A hW p)
    (hwr : soloWritePair? A p t = some (r, v)) :
    t < soloTermStep A hW q ∧ soloWritePair? A q t = some (r, v) := by
  unfold sameGroupBool at hsame
  by_cases hq : t < soloTermStep A hW q
  · simp only [hp, hq, ↓reduceDIte] at hsame
    unfold soloWritePair? writePair? at hwr ⊢
    cases ha1 : soloAction A p t with
    | done _ => simp [ha1] at hwr
    | localStep _ => simp [ha1] at hwr
    | memOp r1 op1 _ =>
        cases op1 with
        | read => simp [ha1] at hwr
        | write w1 =>
            simp only [ha1, Option.some.injEq, Prod.mk.injEq] at hwr
            rcases hwr with ⟨rfl, rfl⟩
            cases ha2 : soloAction A q t with
            | done _ => simp [ha1, ha2] at hsame
            | localStep _ => simp [ha1, ha2] at hsame
            | memOp r2 op2 _ =>
                cases op2 with
                | read => simp [ha1, ha2] at hsame
                | write w2 =>
                    simp only [ha1, ha2, decide_eq_true_eq] at hsame
                    rcases hsame with ⟨rfl, rfl⟩
                    exact ⟨hq, by simp⟩
  · simp only [hp, hq, ↓reduceDIte] at hsame
    exact absurd hsame Bool.false_ne_true

/-- Same-group active readers share register `r` and register contents `soloMem _ t r`. -/
private theorem sameGroupBool_soloRead_mem_eq (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {t : ℕ} {p q : Fin N} {r : Fin R}
    (hsame : sameGroupBool A hW t p q = true) (hp : t < soloTermStep A hW p)
    (hrd : soloReadReg? A p t = some r) :
    t < soloTermStep A hW q ∧ soloReadReg? A q t = some r ∧ soloMem A q t r = soloMem A p t r := by
  unfold sameGroupBool at hsame
  by_cases hq : t < soloTermStep A hW q
  · simp only [hp, hq, ↓reduceDIte] at hsame
    unfold soloReadReg? readReg? at hrd ⊢
    cases ha1 : soloAction A p t with
    | done _ => simp [ha1] at hrd
    | localStep _ => simp [ha1] at hrd
    | memOp r1 op1 _ =>
        cases op1 with
        | write _ => simp [ha1] at hrd
        | read =>
            simp only [ha1, Option.some.injEq] at hrd
            subst hrd
            cases ha2 : soloAction A q t with
            | done _ => simp [ha1, ha2] at hsame
            | localStep _ => simp [ha1, ha2] at hsame
            | memOp r2 op2 _ =>
                cases op2 with
                | write _ => simp [ha1, ha2] at hsame
                | read =>
                    simp only [ha1, ha2, decide_eq_true_eq] at hsame
                    rcases hsame with ⟨rfl, hlw_eq⟩
                    refine ⟨hq, by simp, ?_⟩
                    rw [soloMem_eq_lastSoloWriteBefore A hW q t r1,
                      soloMem_eq_lastSoloWriteBefore A hW p t r1, hlw_eq]
  · simp only [hp, hq, ↓reduceDIte] at hsame
    exact absurd hsame Bool.false_ne_true

/-- Any independent set `I_sub` of `conflictFactionGraph A hW P t` maps to a subset `I ⊆ P`
satisfying `GoodRoundSet A hW (t + 1) I`. -/
theorem goodRoundSet_of_indep (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {P : Finset (Fin N)} {t : ℕ} (hG : GoodRoundSet A hW t P)
    {I_sub : Finset ↥P} (hInd : (conflictFactionGraph A hW P t).IsIndepSet I_sub) :
    let I := I_sub.image Subtype.val
    I ⊆ P ∧ I.card = I_sub.card ∧ GoodRoundSet A hW (t + 1) I := by
  intro I
  have hsub : I ⊆ P := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨x_sub, _, rfl⟩
    exact x_sub.2
  have hcard : I.card = I_sub.card :=
    Finset.card_image_of_injective I_sub Subtype.coe_injective
  have hG_next : GoodRoundSet A hW (t + 1) I := by
    refine ⟨?_, ?_⟩
    · intro i hi p hp q hq r v₁ v₂ hp_lt hq_lt hw1 hw2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
      · exact hG.same_round_same_write i hi_lt p (hsub hp) q (hsub hq) r v₁ v₂
          hp_lt hq_lt hw1 hw2
      · subst i
        rcases Finset.mem_image.mp hp with ⟨p_sub, hp_sub, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨q_sub, hq_sub, rfl⟩
        by_contra hne
        let qRep := groupRep A hW P t q_sub
        have hq_same := sameGroupBool_groupRep A hW P t q_sub
        obtain ⟨hqRep_lt, hqRep_wr⟩ :=
          sameGroupBool_soloWritePair?_eq A hW hq_same hq_lt hw2
        have hrule2 : isRule2Bool A hW P t p_sub qRep = true := by
          unfold isRule2Bool
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨?_, hp_lt⟩, ?_⟩, ?_⟩
          · dsimp only [qRep]; exact groupRep_idem A hW P t q_sub
          · dsimp only [qRep]; exact hqRep_lt
          · dsimp only [qRep]
            rw [hw1, hqRep_wr]
            simp only [decide_eq_true_eq]
            exact ⟨trivial, hne⟩
        have hedge : (p_sub, qRep) ∈ (conflictFactionGraph A hW P t).superEdges := by
          simp [conflictFactionGraph, hrule2]
        exact hInd p_sub hp_sub q_sub hq_sub (Or.inl hedge)
    · intro i hi p hp q hq r hp_lt hrd v_q hlw
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
      · exact hG.prefix_read_consistent i hi_lt p (hsub hp) q (hsub hq) r hp_lt hrd v_q hlw
      · subst i
        rcases Finset.mem_image.mp hp with ⟨p_sub, hp_sub, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨q_sub, hq_sub, rfl⟩
        by_contra hne
        let pRep := groupRep A hW P t p_sub
        have hp_same := sameGroupBool_groupRep A hW P t p_sub
        obtain ⟨hpRep_lt, hpRep_rd, hpRep_mem⟩ :=
          sameGroupBool_soloRead_mem_eq A hW hp_same hp_lt hrd
        have hrule1 : isRule1Bool A hW P t q_sub pRep = true := by
          unfold isRule1Bool
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · dsimp only [pRep]; exact groupRep_idem A hW P t p_sub
          · dsimp only [pRep]; exact hpRep_lt
          · dsimp only [pRep]
            simp only [hpRep_rd, hlw, hpRep_mem, decide_eq_true_eq]
            exact hne
        have hedge : (q_sub, pRep) ∈ (conflictFactionGraph A hW P t).superEdges := by
          simp [conflictFactionGraph, hrule1]
        exact hInd p_sub hp_sub q_sub hq_sub (Or.inr hedge)
  exact ⟨hsub, hcard, hG_next⟩

/-- **Single-Round Step Lemma (`Theorem 5` + Terminated-Singleton Swap `[AlistarhEF25-E2]`):**
Given `2 ≤ P.card` and `GoodRoundSet A hW t P` with `1 ≤ Q`, constructs `P' ⊆ P` with
`1 ≤ P'.card`, `P.card ≤ 3 * (Q + t ^ 2) * P'.card`, `GoodRoundSet A hW (t + 1) P'`, and at least
one surviving process `q ∈ P'` with `t + 1 ≤ soloTermStep A hW q` (replacing any singleton
terminated independent set `{p_term}` with `{q_live}` via Lemma 2). -/
theorem round_step_construct (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {P : Finset (Fin N)} {t Q : ℕ} (hG : GoodRoundSet A hW t P)
    (hQ : HasBoundedValueContention A Q) (hQ_pos : 1 ≤ Q) (hP2 : 2 ≤ P.card) :
    ∃ P' : Finset (Fin N),
      P' ⊆ P ∧ 1 ≤ P'.card ∧ P.card ≤ 3 * (Q + t ^ 2) * P'.card ∧
      GoodRoundSet A hW (t + 1) P' ∧ ∃ q ∈ P', t + 1 ≤ soloTermStep A hW q := by
  have hlive_P : ∃ q ∈ P, t + 1 ≤ soloTermStep A hW q := by
    have hterm_le := goodRoundSet_at_most_one_terminated A hW hG
    let P_nonterm := P.filter (fun q => ¬ soloTermStep A hW q ≤ t)
    have hcard_split :
        (P.filter (fun q => soloTermStep A hW q ≤ t)).card + P_nonterm.card = P.card :=
      Finset.card_filter_add_card_filter_not (fun q => soloTermStep A hW q ≤ t)
    have hpos_nonterm : 0 < P_nonterm.card := by omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos_nonterm
    rw [Finset.mem_filter] at hq
    exact ⟨q, hq.1, not_le.mp hq.2⟩
  let G := conflictFactionGraph A hW P t
  have hV_pos : 1 ≤ Fintype.card ↥P := by
    rw [Fintype.card_coe]
    omega
  obtain ⟨I_sub, hInd, hI_ne, hI_bound⟩ := FactionGraph.turan_faction_graph_nonempty_indep G hV_pos
  have hE_bound := conflictFactionGraph_superEdges_card_le A hW hG hQ
  have hP_pos : 0 < P.card := by omega
  have hQ_eq : 1 + (Q - 1) = Q := by omega
  have hmul_bound :
      P.card * P.card ≤ P.card * (3 * (Q + t ^ 2) * I_sub.card) := by
    rw [← pow_two]
    calc
      P.card ^ 2 = (Fintype.card ↥P) ^ 2 := by rw [Fintype.card_coe]
      _ ≤ 3 * (Fintype.card ↥P + G.superEdges.card) * I_sub.card := hI_bound
      _ = 3 * (P.card + G.superEdges.card) * I_sub.card := by rw [Fintype.card_coe]
      _ ≤ 3 * (P.card + P.card * (t ^ 2 + (Q - 1))) * I_sub.card := by
            gcongr
      _ = P.card * (3 * ((1 + (Q - 1)) + t ^ 2) * I_sub.card) := by ring
      _ = P.card * (3 * (Q + t ^ 2) * I_sub.card) := by rw [hQ_eq]
  have hI_sub_bound : P.card ≤ 3 * (Q + t ^ 2) * I_sub.card :=
    Nat.le_of_mul_le_mul_left hmul_bound hP_pos
  obtain ⟨hsub, hcard, hG_I⟩ := goodRoundSet_of_indep A hW hG hInd
  let I := I_sub.image Subtype.val
  have hI_card_pos : 1 ≤ I.card := by
    rw [hcard]
    exact Finset.card_pos.mpr hI_ne
  have hI_bound_P : P.card ≤ 3 * (Q + t ^ 2) * I.card := by
    rw [hcard]
    exact hI_sub_bound
  by_cases hex : ∃ q ∈ I, t + 1 ≤ soloTermStep A hW q
  · exact ⟨I, hsub, hI_card_pos, hI_bound_P, hG_I, hex⟩
  · push Not at hex
    have hI_card_one : I.card = 1 := by
      have hterm_I := goodRoundSet_at_most_one_terminated A hW hG_I
      have hsub_I : I ⊆ I.filter (fun q => soloTermStep A hW q ≤ t + 1) := by
        intro q hq
        rw [Finset.mem_filter]
        exact ⟨hq, Nat.le_of_lt (hex q hq)⟩
      have hle1 : I.card ≤ 1 := le_trans (Finset.card_le_card hsub_I) hterm_I
      omega
    obtain ⟨q_live, hq_live_P, hq_live_step⟩ := hlive_P
    refine ⟨{q_live}, Finset.singleton_subset_iff.mpr hq_live_P, by simp, ?_,
      goodRoundSet_singleton A hW (t + 1) q_live, q_live, Finset.mem_singleton_self q_live,
      hq_live_step⟩
    simpa [hI_card_one] using hI_bound_P

end ConflictGraph

/-! ## Section 3: Theorem 7, Pure-`ℕ` `Nat.log 2` Repair (`[AlistarhEF25-E1]`), and Corollaries 9–11 -/

section MainLowerBounds

variable {N R : ℕ} {S V : Type} [DecidableEq V]

-- Finite-fuel round-by-round induction shrinking `P_t` while maintaining `GoodRoundSet A hW t P_t`
-- and `N ≤ (3 * (Q + t ^ 2)) ^ t * P_t.card` until a surviving singleton `{p*}` is reached.
private theorem exists_solo_bound_aux (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {Q : ℕ} (hQ : HasBoundedValueContention A Q) (hQ_pos : 1 ≤ Q) :
    ∀ fuel t : ℕ, ∀ P : Finset (Fin N),
      t + fuel = Finset.univ.sup (soloTermStep A hW) + 1 →
      GoodRoundSet A hW t P →
      P.Nonempty →
      (∃ q ∈ P, t ≤ soloTermStep A hW q) →
      N ≤ (3 * (Q + t ^ 2)) ^ t * P.card →
      ∃ p : Fin N, ∃ t' : ℕ, t ≤ t' ∧ t' ≤ soloTermStep A hW p ∧ N ≤ (3 * (Q + t' ^ 2)) ^ t' := by
  intro fuel
  induction fuel with
  | zero =>
      intro t P hfuel _ _ hlive _
      obtain ⟨q, _, hqt⟩ := hlive
      have hsup : soloTermStep A hW q ≤ Finset.univ.sup (soloTermStep A hW) :=
        Finset.le_sup (Finset.mem_univ q)
      omega
  | succ fuel ih =>
      intro t P hfuel hG hP_ne hlive hbound
      have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr hP_ne
      by_cases hP1 : P.card = 1
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hP1
        obtain ⟨q, hq, hqt⟩ := hlive
        rw [Finset.mem_singleton] at hq
        subst hq
        exact ⟨q, t, le_rfl, hqt, by simpa using hbound⟩
      · have hP2 : 2 ≤ P.card := by omega
        obtain ⟨P', _, hP'_pos, hP_step, hG', q', hq'_mem, hq'_step⟩ :=
          round_step_construct A hW hG hQ hQ_pos hP2
        have hq'_sup : soloTermStep A hW q' ≤ Finset.univ.sup (soloTermStep A hW) :=
          Finset.le_sup (Finset.mem_univ q')
        have hfuel' : (t + 1) + fuel = Finset.univ.sup (soloTermStep A hW) + 1 := by omega
        have hbase_le : 3 * (Q + t ^ 2) ≤ 3 * (Q + (t + 1) ^ 2) := by
          have hsq : t ^ 2 ≤ (t + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ t) 2
          omega
        have hbound' : N ≤ (3 * (Q + (t + 1) ^ 2)) ^ (t + 1) * P'.card := by
          calc
            N ≤ (3 * (Q + t ^ 2)) ^ t * P.card := hbound
            _ ≤ (3 * (Q + t ^ 2)) ^ t * (3 * (Q + t ^ 2) * P'.card) :=
                  Nat.mul_le_mul_left _ hP_step
            _ = (3 * (Q + t ^ 2)) ^ (t + 1) * P'.card := by
                  rw [pow_succ']
                  ring
            _ ≤ (3 * (Q + (t + 1) ^ 2)) ^ (t + 1) * P'.card :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase_le (t + 1))
        obtain ⟨p, t', ht1, ht'_p, hN_le⟩ :=
          ih (t + 1) P' hfuel' hG' (Finset.card_pos.mp (by omega)) ⟨q', hq'_mem, hq'_step⟩ hbound'
        exact ⟨p, t', by omega, ht'_p, hN_le⟩

/-- **Theorem 7 (Exponential Upper Bound on `N` in Terms of Solo Step Complexity `T`):**
For any Weak Leader Election algorithm `A` on `N ≥ 2` processes with bounded value contention `Q`,
there exists a process `p` whose solo termination time `T = soloTermStep A hW p` satisfies `1 ≤ T`
and `N ≤ (3 * (Q + T ^ 2)) ^ T` (pure-`ℕ` `3`-factor version via Theorem 5). -/
theorem theorem7_solo_step_pow_bound (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {Q : ℕ} (hN : 2 ≤ N) (hQ : HasBoundedValueContention A Q) :
    ∃ p : Fin N, 1 ≤ soloTermStep A hW p ∧
      N ≤ (3 * (Q + (soloTermStep A hW p) ^ 2)) ^ soloTermStep A hW p := by
  have hQ_pos : 1 ≤ Q := valueContention_pos_of_weakLE A hN hW hQ
  have hP0_2 : 2 ≤ (Finset.univ : Finset (Fin N)).card := by
    simpa using hN
  obtain ⟨P1, _, hP1_pos, hP0_step, hG1, q1, hq1_mem, hq1_step⟩ :=
    round_step_construct A hW (goodRoundSet_zero A hW Finset.univ) hQ hQ_pos hP0_2
  have hsup_pos : 1 ≤ Finset.univ.sup (soloTermStep A hW) :=
    le_trans hq1_step (Finset.le_sup (Finset.mem_univ q1))
  have hfuel1 : 1 + Finset.univ.sup (soloTermStep A hW) = Finset.univ.sup (soloTermStep A hW) + 1 :=
    Nat.add_comm _ _
  have hbound1 : N ≤ (3 * (Q + 1 ^ 2)) ^ 1 * P1.card := by
    calc
      N = (Finset.univ : Finset (Fin N)).card := by simp
      _ ≤ 3 * (Q + 0 ^ 2) * P1.card := hP0_step
      _ ≤ (3 * (Q + 1 ^ 2)) ^ 1 * P1.card := by
            simp only [pow_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
            exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨p, t', h1_le, ht'_p, hN_le⟩ :=
    exists_solo_bound_aux A hW hQ hQ_pos (Finset.univ.sup (soloTermStep A hW)) 1 P1
      hfuel1 hG1 (Finset.card_pos.mp (by omega)) ⟨q1, hq1_mem, hq1_step⟩ hbound1
  have hT_pos : 1 ≤ soloTermStep A hW p := le_trans h1_le ht'_p
  have hbase_le : 3 * (Q + t' ^ 2) ≤ 3 * (Q + (soloTermStep A hW p) ^ 2) := by
    have hsq : t' ^ 2 ≤ (soloTermStep A hW p) ^ 2 := Nat.pow_le_pow_left ht'_p 2
    omega
  have hbase_pos : 1 ≤ 3 * (Q + (soloTermStep A hW p) ^ 2) := by omega
  have hN_pow : N ≤ (3 * (Q + (soloTermStep A hW p) ^ 2)) ^ soloTermStep A hW p := by
    calc
      N ≤ (3 * (Q + t' ^ 2)) ^ t' := hN_le
      _ ≤ (3 * (Q + (soloTermStep A hW p) ^ 2)) ^ t' := Nat.pow_le_pow_left hbase_le t'
      _ ≤ (3 * (Q + (soloTermStep A hW p) ^ 2)) ^ soloTermStep A hW p :=
            Nat.pow_le_pow_right hbase_pos ht'_p
  exact ⟨p, hT_pos, hN_pow⟩

/-- Pure-`ℕ` base-2 discrete logarithmic inversion of `N ≤ (3 * (Q + T ^ 2)) ^ T`
(Theorem 7, coupled `Nat.clog 2` form). -/
theorem nat_log_bound_of_pow {N Q T : ℕ} (hN : 2 ≤ N) (hQ : 1 ≤ Q)
    (hpow : N ≤ (3 * (Q + T ^ 2)) ^ T) :
    Nat.log 2 N ≤ T * Nat.clog 2 (3 * (Q + (Nat.log 2 N) ^ 2)) := by
  set L := Nat.log 2 N
  have hL_pos : 1 ≤ L := by
    refine Nat.le_log_of_pow_le (by omega) ?_
    simpa using hN
  by_cases hLT : L ≤ T
  · have h3_le : 3 ≤ 3 * (Q + L ^ 2) := by omega
    have hclog_pos : 1 ≤ Nat.clog 2 (3 * (Q + L ^ 2)) :=
      Nat.clog_pos (by omega) (by omega)
    calc
      L ≤ T := hLT
      _ = T * 1 := (Nat.mul_one T).symm
      _ ≤ T * Nat.clog 2 (3 * (Q + L ^ 2)) := Nat.mul_le_mul_left T hclog_pos
  · have hTL : T ≤ L := by omega
    have hsq : T ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hTL 2
    have hbase : 3 * (Q + T ^ 2) ≤ 3 * (Q + L ^ 2) := by omega
    have hpowL : N ≤ (3 * (Q + L ^ 2)) ^ T :=
      le_trans hpow (Nat.pow_le_pow_left hbase T)
    have hclog : 3 * (Q + L ^ 2) ≤ 2 ^ Nat.clog 2 (3 * (Q + L ^ 2)) :=
      Nat.le_pow_clog (by omega) (3 * (Q + L ^ 2))
    have hpow2 : N ≤ 2 ^ (T * Nat.clog 2 (3 * (Q + L ^ 2))) := by
      calc
        N ≤ (3 * (Q + L ^ 2)) ^ T := hpowL
        _ ≤ (2 ^ Nat.clog 2 (3 * (Q + L ^ 2))) ^ T := Nat.pow_le_pow_left hclog T
        _ = 2 ^ (Nat.clog 2 (3 * (Q + L ^ 2)) * T) := (pow_mul 2 _ T).symm
        _ = 2 ^ (T * Nat.clog 2 (3 * (Q + L ^ 2))) := by rw [Nat.mul_comm]
    calc
      L = Nat.log 2 N := rfl
      _ ≤ Nat.log 2 (2 ^ (T * Nat.clog 2 (3 * (Q + L ^ 2)))) := Nat.log_mono_right hpow2
      _ = T * Nat.clog 2 (3 * (Q + L ^ 2)) := Nat.log_pow (by omega) _

/-- Pure-`ℕ` separated base-2 logarithmic lower bound from `N ≤ (3 * (Q + T ^ 2)) ^ T`:
`Nat.log 2 N ≤ T * (3 + Nat.clog 2 Q + 2 * Nat.clog 2 (Nat.log 2 N))`, holding uniformly for all
`N ≥ 2`, `Q ≥ 1`, `T ≥ 1` (repairing `[AlistarhEF25-E1]`). -/
theorem separated_clog_bound_of_pow {N Q T : ℕ} (hN : 2 ≤ N) (hQ : 1 ≤ Q)
    (hpow : N ≤ (3 * (Q + T ^ 2)) ^ T) :
    Nat.log 2 N ≤ T * (3 + Nat.clog 2 Q + 2 * Nat.clog 2 (Nat.log 2 N)) := by
  set L := Nat.log 2 N
  have hL_pos : 1 ≤ L := by
    refine Nat.le_log_of_pow_le (by omega) ?_
    simpa using hN
  have hLsq_pos : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL_pos
  have hQ_le : Q ≤ Q * L ^ 2 := Nat.le_mul_of_pos_right Q hLsq_pos
  have hLsq_le : L ^ 2 ≤ Q * L ^ 2 := Nat.le_mul_of_pos_left (L ^ 2) hQ
  have hsum : Q + L ^ 2 ≤ 2 * Q * L ^ 2 := by linarith
  have hclogQ : Q ≤ 2 ^ Nat.clog 2 Q := Nat.le_pow_clog (by omega) Q
  have hclogL : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by omega) L
  have hLsq_pow : L ^ 2 ≤ 2 ^ (2 * Nat.clog 2 L) := by
    calc
      L ^ 2 ≤ (2 ^ Nat.clog 2 L) ^ 2 := Nat.pow_le_pow_left hclogL 2
      _ = 2 ^ (Nat.clog 2 L * 2) := (pow_mul 2 _ 2).symm
      _ = 2 ^ (2 * Nat.clog 2 L) := by rw [Nat.mul_comm]
  have h3_pow : 3 * (Q + L ^ 2) ≤ 2 ^ (3 + Nat.clog 2 Q + 2 * Nat.clog 2 L) := by
    calc
      3 * (Q + L ^ 2) ≤ 3 * (2 * Q * L ^ 2) := Nat.mul_le_mul_left 3 hsum
      _ ≤ 8 * Q * L ^ 2 := by nlinarith
      _ = 2 ^ 3 * Q * L ^ 2 := by norm_num
      _ ≤ 2 ^ 3 * 2 ^ Nat.clog 2 Q * 2 ^ (2 * Nat.clog 2 L) := by gcongr
      _ = 2 ^ (3 + Nat.clog 2 Q + 2 * Nat.clog 2 L) := by
            rw [← pow_add, ← pow_add]
  have hclog_sep : Nat.clog 2 (3 * (Q + L ^ 2)) ≤ 3 + Nat.clog 2 Q + 2 * Nat.clog 2 L :=
    Nat.clog_le_of_le_pow h3_pow
  exact le_trans (nat_log_bound_of_pow hN hQ hpow) (Nat.mul_le_mul_left T hclog_sep)

/-- **Theorem 7 (Pure-`ℕ` Coupled `Nat.log 2` Lower Bound):**
Every Weak Leader Election algorithm on `N ≥ 2` processes with bounded value contention `Q` has a
process `p` with `Nat.log 2 N ≤ soloTermStep A hW p * Nat.clog 2 (3 * (Q + (Nat.log 2 N) ^ 2))`. -/
theorem theorem7_nat_log_lower_bound (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {Q : ℕ} (hN : 2 ≤ N) (hQ : HasBoundedValueContention A Q) :
    ∃ p : Fin N, 1 ≤ soloTermStep A hW p ∧
      Nat.log 2 N ≤ soloTermStep A hW p * Nat.clog 2 (3 * (Q + (Nat.log 2 N) ^ 2)) := by
  have hQ_pos : 1 ≤ Q := valueContention_pos_of_weakLE A hN hW hQ
  obtain ⟨p, hT_pos, hpow⟩ := theorem7_solo_step_pow_bound A hW hN hQ
  exact ⟨p, hT_pos, nat_log_bound_of_pow hN hQ_pos hpow⟩

/-- **Theorem 7 (Repaired Uniform Base-2 Lower Bound, `[AlistarhEF25-E1]`):**
For all `N ≥ 2` and value contention `Q`, there exists `p` whose solo step count satisfies
`Nat.log 2 N ≤ soloTermStep A hW p * (3 + Nat.clog 2 Q + 2 * Nat.clog 2 (Nat.log 2 N))`. -/
theorem theorem7_separated_clog_lower_bound (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {Q : ℕ} (hN : 2 ≤ N) (hQ : HasBoundedValueContention A Q) :
    ∃ p : Fin N, 1 ≤ soloTermStep A hW p ∧
      Nat.log 2 N ≤
        soloTermStep A hW p * (3 + Nat.clog 2 Q + 2 * Nat.clog 2 (Nat.log 2 N)) := by
  have hQ_pos : 1 ≤ Q := valueContention_pos_of_weakLE A hN hW hQ
  obtain ⟨p, hT_pos, hpow⟩ := theorem7_solo_step_pow_bound A hW hN hQ
  exact ⟨p, hT_pos, separated_clog_bound_of_pow hN hQ_pos hpow⟩

/-- **Theorem 7 for Full Leader Election (Exponential Form):** Direct specialization to
`LeaderElection A` via `LeaderElection.toWeakLeaderElection`. -/
theorem theorem7_leader_election_pow_bound (A : RWAlgo N R S V) (hL : LeaderElection A)
    {Q : ℕ} (hN : 2 ≤ N) (hQ : HasBoundedValueContention A Q) :
    ∃ p : Fin N, 1 ≤ soloTermStep A hL.toWeakLeaderElection p ∧
      N ≤ (3 * (Q + (soloTermStep A hL.toWeakLeaderElection p) ^ 2)) ^
        soloTermStep A hL.toWeakLeaderElection p :=
  theorem7_solo_step_pow_bound A hL.toWeakLeaderElection hN hQ

/-- **Theorem 7 for Full Leader Election (Separated `Nat.log 2` Form):** -/
theorem theorem7_leader_election_clog_lower_bound (A : RWAlgo N R S V) (hL : LeaderElection A)
    {Q : ℕ} (hN : 2 ≤ N) (hQ : HasBoundedValueContention A Q) :
    ∃ p : Fin N, 1 ≤ soloTermStep A hL.toWeakLeaderElection p ∧
      Nat.log 2 N ≤
        soloTermStep A hL.toWeakLeaderElection p *
          (3 + Nat.clog 2 Q + 2 * Nat.clog 2 (Nat.log 2 N)) :=
  theorem7_separated_clog_lower_bound A hL.toWeakLeaderElection hN hQ

/-- **Corollary 9 (Constant Solo Step Complexity Forces Polynomial Value Contention):**
If every process has solo termination step count at most `c` under bounded value contention `Q`,
then `N ≤ (3 * (c ^ 2 + 1)) ^ c * Q ^ c` (so `Q = Ω(N ^ (1 / c))`). -/
theorem corollary9_const_solo_poly_contention (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {Q c : ℕ} (hN : 2 ≤ N) (hQ : HasBoundedValueContention A Q)
    (hc : ∀ p : Fin N, soloTermStep A hW p ≤ c) :
    N ≤ (3 * (c ^ 2 + 1)) ^ c * Q ^ c := by
  have hQ_pos : 1 ≤ Q := valueContention_pos_of_weakLE A hN hW hQ
  obtain ⟨p, _, hpow⟩ := theorem7_solo_step_pow_bound A hW hN hQ
  have hTc : soloTermStep A hW p ≤ c := hc p
  have hTsq : (soloTermStep A hW p) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hTc 2
  have hbase_le : 3 * (Q + (soloTermStep A hW p) ^ 2) ≤ 3 * (c ^ 2 + 1) * Q := by
    have hmul : Q + c ^ 2 ≤ Q * (c ^ 2 + 1) := by
      have hc2_le : c ^ 2 ≤ Q * c ^ 2 := Nat.le_mul_of_pos_left (c ^ 2) hQ_pos
      linarith
    nlinarith
  have hc_pos : 1 ≤ 3 * (c ^ 2 + 1) := by omega
  calc
    N ≤ (3 * (Q + (soloTermStep A hW p) ^ 2)) ^ soloTermStep A hW p := hpow
    _ ≤ (3 * (c ^ 2 + 1) * Q) ^ soloTermStep A hW p := Nat.pow_le_pow_left hbase_le _
    _ = (3 * (c ^ 2 + 1)) ^ soloTermStep A hW p * Q ^ soloTermStep A hW p := mul_pow _ Q _
    _ ≤ (3 * (c ^ 2 + 1)) ^ c * Q ^ c :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hc_pos hTc) (Nat.pow_le_pow_right hQ_pos hTc)

/-- **Corollary 9 (Write-Contention Specialization):** Constant solo step complexity `≤ c`
forces polynomial write contention `κ`: `N ≤ (3 * (c ^ 2 + 1)) ^ c * κ ^ c`. -/
theorem corollary9_const_solo_write_contention (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {κ c : ℕ} (hN : 2 ≤ N) (hκ : HasBoundedWriteContention A κ)
    (hc : ∀ p : Fin N, soloTermStep A hW p ≤ c) :
    N ≤ (3 * (c ^ 2 + 1)) ^ c * κ ^ c :=
  corollary9_const_solo_poly_contention A hW hN (writeContention_le_valueContention A hκ) hc

/-- **Corollary 9 (Register-Domain Specialization):** Constant solo step complexity `≤ c`
forces polynomial register capacity `|V|`: `N ≤ (3 * (c ^ 2 + 1)) ^ c * (Fintype.card V) ^ c`. -/
theorem corollary9_const_solo_domain_card (A : RWAlgo N R S V) [Fintype V]
    (hW : WeakLeaderElection A) {c : ℕ} (hN : 2 ≤ N)
    (hc : ∀ p : Fin N, soloTermStep A hW p ≤ c) :
    N ≤ (3 * (c ^ 2 + 1)) ^ c * (Fintype.card V) ^ c :=
  corollary9_const_solo_poly_contention A hW hN
    (valueContention_le_domain_card A le_rfl) hc

/-- **Corollary 10 (Polylogarithmic Value Contention Forces `Ω(log N / log log N)` Solo Steps):**
If `Q ≤ C * (Nat.clog 2 N) ^ d`, then some process takes solo steps satisfying
`Nat.log 2 N ≤ soloTermStep A hW p * (3 + Nat.clog 2 C + (d + 2) * Nat.clog 2 (Nat.clog 2 N))`. -/
theorem corollary10_polylog_contention_log_loglog_lb (A : RWAlgo N R S V)
    (hW : WeakLeaderElection A) {Q C d : ℕ} (hN : 2 ≤ N)
    (hQ : HasBoundedValueContention A Q) (hpoly : Q ≤ C * (Nat.clog 2 N) ^ d) :
    ∃ p : Fin N, 1 ≤ soloTermStep A hW p ∧
      Nat.log 2 N ≤ soloTermStep A hW p *
        (3 + Nat.clog 2 C + (d + 2) * Nat.clog 2 (Nat.clog 2 N)) := by
  obtain ⟨p, hT_pos, hsep⟩ := theorem7_separated_clog_lower_bound A hW hN hQ
  set M := Nat.clog 2 (Nat.clog 2 N)
  have hQ_pow : Q ≤ 2 ^ (Nat.clog 2 C + d * M) := by
    have hC_pow : C ≤ 2 ^ Nat.clog 2 C := Nat.le_pow_clog (by omega) C
    have hL_pow : Nat.clog 2 N ≤ 2 ^ M := Nat.le_pow_clog (by omega) (Nat.clog 2 N)
    calc
      Q ≤ C * (Nat.clog 2 N) ^ d := hpoly
      _ ≤ 2 ^ Nat.clog 2 C * (2 ^ M) ^ d := by gcongr
      _ = 2 ^ Nat.clog 2 C * 2 ^ (M * d) := by rw [pow_mul]
      _ = 2 ^ Nat.clog 2 C * 2 ^ (d * M) := by rw [Nat.mul_comm M d]
      _ = 2 ^ (Nat.clog 2 C + d * M) := (pow_add 2 _ _).symm
  have hclogQ : Nat.clog 2 Q ≤ Nat.clog 2 C + d * M :=
    Nat.clog_le_of_le_pow hQ_pow
  have hlog_le_clog : Nat.clog 2 (Nat.log 2 N) ≤ M :=
    Nat.clog_mono_right 2 (Nat.log_le_clog 2 N)
  have hcoeff :
      3 + Nat.clog 2 Q + 2 * Nat.clog 2 (Nat.log 2 N) ≤
        3 + Nat.clog 2 C + (d + 2) * M := by
    calc
      3 + Nat.clog 2 Q + 2 * Nat.clog 2 (Nat.log 2 N)
        ≤ 3 + (Nat.clog 2 C + d * M) + 2 * M := by gcongr
      _ = 3 + Nat.clog 2 C + (d + 2) * M := by ring
  exact ⟨p, hT_pos, le_trans hsep (Nat.mul_le_mul_left _ hcoeff)⟩

/-- **Corollary 11 (Impossibility of Adaptive `O(f(k))` Solo Steps Under Subpolynomial `Q`):**
Every solo execution has `k = 1` participating process, so an adaptive solo step complexity bound
`f(k)` yields `∀ p, soloTermStep A hW p ≤ f 1`. Whenever `2 ≤ N` and
`(3 * (f 1 ^ 2 + 1)) ^ f 1 * Q ^ f 1 < N`, such an algorithm cannot exist
(`¬ ∀ p, soloTermStep A hW p ≤ f 1`).
(Audit note `[AlistarhEF25-E3]`: Section 4 Corollary 11's phrase `"where c > 0 is constant"` is a
residual prose typo from `Q = N^{o(1)}` phrasing and plays no role here.) -/
theorem corollary11_adaptive_impossibility (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
    {Q : ℕ} (f : ℕ → ℕ) (hN : 2 ≤ N) (hQ : HasBoundedValueContention A Q)
    (hN_gt : (3 * (f 1 ^ 2 + 1)) ^ f 1 * Q ^ f 1 < N) :
    ¬ (∀ p : Fin N, soloTermStep A hW p ≤ f 1) := by
  intro hc
  have hle := corollary9_const_solo_poly_contention A hW hN hQ hc
  omega

end MainLowerBounds

end PNP.AlistarhEF25StepLowerBoundTheorem
