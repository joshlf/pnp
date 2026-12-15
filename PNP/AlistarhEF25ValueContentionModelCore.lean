/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import PNP.IRT22AnonElectionModelCore
import PNP.EGWZ19SignalDetectionCore

/-!
# Asynchronous Shared-Memory Leader Election & Value Contention Core (Alistarh–Ellen–Fedorov 2025)

Formalizes the deterministic read/write shared-memory execution model, process visibility and
erasure lemmas (`Lemmas 1–2`), poised-write value contention `Q` (`Definition 6` and Section 4
Discussion comparisons against write contention `κ` and register capacity `|V|`), and canonical
bridges into `PNP.IRT22AnonElectionModelCore`, `PNP.EGWZ19SignalDetectionCore`, and
`PNP.Moore56SequentialMachineCore`, following:
- Dan Alistarh, Faith Ellen, and Alexander Fedorov,
  *An Almost-Logarithmic Lower Bound for Leader Election with Bounded Value Contention*,
  *DISC 2025*, LIPIcs Vol. 356, pp. 3:1–3:16, `https://doi.org/10.4230/LIPIcs.DISC.2025.3`.
-/

set_option autoImplicit false

namespace PNP.AlistarhEF25ValueContentionModelCore

open PNP.Moore56SequentialMachineCore
open PNP.IRT22AnonElectionModelCore
open PNP.EGWZ19SignalDetectionCore

/-! ## Section 1: Deterministic Read-Write Algorithms and Executions -/

/-- A deterministic asynchronous read-write shared-memory algorithm for `N` processes (`Fin N`)
communicating through `R` shared registers (`Fin R`) of value type `V`. Each process starts
at `initState p` and runs `step p`, while each register starts at `initVal r`. -/
structure RWAlgo (N R : ℕ) (S V : Type) where
  -- Initial local state of each process `p : Fin N`.
  initState : Fin N → S
  -- Initial value stored in each register `r : Fin R`.
  initVal : Fin R → V
  -- Deterministic per-step read-write action of process `p` in local state `s`.
  step : Fin N → S → RWAction R S V

namespace RWAlgo

variable {N R : ℕ} {S V : Type}

/-- Initial global configuration `⟨A.initVal, A.initState⟩` in `IRT22.SysCfg`. -/
def initCfg (A : RWAlgo N R S V) : SysCfg N R S V :=
  ⟨A.initVal, A.initState⟩

/-- Execute one atomic step of process `p` from global configuration `cfg`. Halted processes
(`.done _`) perform a no-op. -/
def stepCfg (A : RWAlgo N R S V) (cfg : SysCfg N R S V) (p : Fin N) : SysCfg N R S V :=
  match A.step p (cfg.proc p) with
  | .done _ => cfg
  | .localStep next => ⟨cfg.mem, Function.update cfg.proc p next⟩
  | .memOp reg op cont =>
      let res := applyRW (cfg.mem reg) op
      ⟨Function.update cfg.mem reg res.1, Function.update cfg.proc p (cont res.2)⟩

/-- Execute a finite list of scheduled process steps starting from configuration `cfg`. -/
def execList (A : RWAlgo N R S V) : SysCfg N R S V → List (Fin N) → SysCfg N R S V
  | cfg, [] => cfg
  | cfg, p :: ps => execList A (stepCfg A cfg p) ps

/-- Execute a finite schedule `E` starting from the initial configuration `A.initCfg`. -/
def execFromInit (A : RWAlgo N R S V) (E : List (Fin N)) : SysCfg N R S V :=
  execList A (initCfg A) E

/-- Decision of process `p` at configuration `cfg` (`some res` iff `A.step p (cfg.proc p)` is
`.done res`). -/
def decision (A : RWAlgo N R S V) (cfg : SysCfg N R S V) (p : Fin N) : Option ElectionDecision :=
  (A.step p (cfg.proc p)).decision?

/-- Executing an empty schedule leaves `cfg` unchanged. -/
@[simp]
theorem execList_nil (A : RWAlgo N R S V) (cfg : SysCfg N R S V) :
    execList A cfg [] = cfg := rfl

/-- Executing `p :: ps` performs `stepCfg` then `execList`. -/
@[simp]
theorem execList_cons (A : RWAlgo N R S V) (cfg : SysCfg N R S V)
    (p : Fin N) (ps : List (Fin N)) :
    execList A cfg (p :: ps) = execList A (stepCfg A cfg p) ps := rfl

/-- Executing a concatenated schedule composes `execList`. -/
theorem execList_append (A : RWAlgo N R S V) (cfg : SysCfg N R S V) (u v : List (Fin N)) :
    execList A cfg (u ++ v) = execList A (execList A cfg u) v := by
  induction u generalizing cfg with
  | nil => rfl
  | cons p u ih => exact ih (stepCfg A cfg p)

/-- Stepping process `p` leaves every other process `q ≠ p`'s local state unchanged. -/
theorem stepCfg_proc_ne (A : RWAlgo N R S V) (cfg : SysCfg N R S V)
    {p q : Fin N} (hne : q ≠ p) :
    (stepCfg A cfg p).proc q = cfg.proc q := by
  unfold stepCfg
  cases A.step p (cfg.proc p) with
  | done _ => rfl
  | localStep _ => simp [Function.update, hne]
  | memOp _ _ _ => simp [Function.update, hne]

/-- If process `q` is not scheduled in `E`, its local state is unchanged by `execList`. -/
theorem execList_proc_of_not_mem (A : RWAlgo N R S V) (cfg : SysCfg N R S V)
    {q : Fin N} {E : List (Fin N)} (hnot : q ∉ E) :
    (execList A cfg E).proc q = cfg.proc q := by
  induction E generalizing cfg with
  | nil => rfl
  | cons p E ih =>
      have hp : q ≠ p := fun h => hnot (by subst h; exact List.mem_cons_self)
      have hE : q ∉ E := fun h => hnot (List.mem_cons_of_mem p h)
      rw [execList_cons, ih (stepCfg A cfg p) hE, stepCfg_proc_ne A cfg hp]

/-- Once process `q` has terminated with decision `res`, no further step alters `q`'s state. -/
theorem stepCfg_proc_of_done (A : RWAlgo N R S V) (cfg : SysCfg N R S V)
    (p q : Fin N) {res : ElectionDecision} (hdone : decision A cfg q = some res) :
    (stepCfg A cfg p).proc q = cfg.proc q := by
  by_cases hqp : q = p
  · subst hqp
    unfold stepCfg
    unfold decision at hdone
    cases hst : A.step q (cfg.proc q) with
    | done _ => rfl
    | localStep _ => simp [hst, RWAction.decision?] at hdone
    | memOp _ _ _ => simp [hst, RWAction.decision?] at hdone
  · exact stepCfg_proc_ne A cfg hqp

/-- Once process `q` has reached decision `res`, its local state and decision remain invariant
across any subsequent schedule `E`. -/
theorem execList_proc_of_done (A : RWAlgo N R S V) (cfg : SysCfg N R S V)
    (E : List (Fin N)) (q : Fin N) {res : ElectionDecision}
    (hdone : decision A cfg q = some res) :
    (execList A cfg E).proc q = cfg.proc q := by
  induction E generalizing cfg with
  | nil => rfl
  | cons p E ih =>
      have hp : (stepCfg A cfg p).proc q = cfg.proc q :=
        stepCfg_proc_of_done A cfg p q hdone
      have hdone' : decision A (stepCfg A cfg p) q = some res := by
        simpa [decision, hp] using hdone
      rw [execList_cons, ih (stepCfg A cfg p) hdone', hp]

/-! ## Section 2: Leader Election, Weak Leader Election, and Solo Executions -/

/-- Fair schedule predicate on participating subset `P : Finset (Fin N)`. -/
def IsFairFor (P : Finset (Fin N)) (sched : ℕ → Fin N) : Prop :=
  (∀ t, sched t ∈ P) ∧ (∀ p ∈ P, ∀ t₀, ∃ t ≥ t₀, sched t = p)

/-- Configuration reached after `t` steps of an infinite schedule `sched` from `cfg`. -/
def execInfinite (A : RWAlgo N R S V) (cfg : SysCfg N R S V) (sched : ℕ → Fin N) :
    ℕ → SysCfg N R S V
  | 0 => cfg
  | t + 1 => stepCfg A (execInfinite A cfg sched t) (sched t)

/-- `execInfinite` agrees at every step `t` with `execList` along `schedPrefix sched t`. -/
theorem execInfinite_eq_execList (A : RWAlgo N R S V) (cfg : SysCfg N R S V)
    (sched : ℕ → Fin N) (t : ℕ) :
    execInfinite A cfg sched t = execList A cfg (schedPrefix sched t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [execInfinite, schedPrefix]
      rw [ih, execList_append]
      rfl

/-- Finite solo execution schedule of process `p` of length `t`. -/
def soloPrefix (p : Fin N) (t : ℕ) : List (Fin N) :=
  List.replicate t p

/-- Global configuration after `t` solo steps of process `p` from `initCfg`. -/
def soloCfg (A : RWAlgo N R S V) (p : Fin N) (t : ℕ) : SysCfg N R S V :=
  execFromInit A (soloPrefix p t)

/-- Local state of process `p` after `t` solo steps. -/
def soloState (A : RWAlgo N R S V) (p : Fin N) (t : ℕ) : S :=
  (soloCfg A p t).proc p

/-- Action taken by process `p` on its `(t + 1)`-st solo step (at solo index `t`). -/
def soloAction (A : RWAlgo N R S V) (p : Fin N) (t : ℕ) : RWAction R S V :=
  A.step p (soloState A p t)

/-- Memory contents after `t` solo steps of process `p`. -/
def soloMem (A : RWAlgo N R S V) (p : Fin N) (t : ℕ) : Fin R → V :=
  (soloCfg A p t).mem

/-- Solo prefix step unfolding: `soloPrefix p (t + 1) = soloPrefix p t ++ [p]`. -/
theorem soloPrefix_succ (p : Fin N) (t : ℕ) :
    soloPrefix p (t + 1) = soloPrefix p t ++ [p] := by
  simp [soloPrefix, List.replicate_succ']

/-- Solo configuration step unfolding. -/
theorem soloCfg_succ (A : RWAlgo N R S V) (p : Fin N) (t : ℕ) :
    soloCfg A p (t + 1) = stepCfg A (soloCfg A p t) p := by
  simp [soloCfg, soloPrefix_succ, execFromInit, execList_append]

/-- Safety requirement for Leader Election and Weak Leader Election: at most one process
ever outputs `.leader` in any finite execution. -/
def AtMostOneWinner (A : RWAlgo N R S V) : Prop :=
  ∀ E : List (Fin N),
    (Finset.univ.filter (fun p => decision A (execFromInit A E) p = some .leader)).card ≤ 1

/-- Obstruction-free solo liveness for Leader Election and Weak Leader Election: every process
running alone from the initial configuration eventually terminates with `.leader`. -/
def SoloTerminatesWin (A : RWAlgo N R S V) : Prop :=
  ∀ p : Fin N, ∃ t : ℕ, decision A (soloCfg A p t) p = some .leader

/-- Obstruction-free Weak Leader Election specification (Section 2 & Section 5): at most one
process wins in any execution, and every solo execution terminates returning `leader`. -/
structure WeakLeaderElection (A : RWAlgo N R S V) : Prop where
  -- At most one process returns `leader` in any finite execution.
  at_most_one_winner : AtMostOneWinner A
  -- Every solo execution from `initCfg` eventually terminates returning `leader`.
  solo_terminates_win : SoloTerminatesWin A

/-- Full obstruction-free Leader Election specification: Weak Leader Election plus fair
termination with a unique leader from any `P`-only prefix `E` when `P` is nonempty. -/
structure LeaderElection (A : RWAlgo N R S V) : Prop extends WeakLeaderElection A where
  -- Any nonempty participating subset `P`, starting after any `P`-only prefix `E` and scheduled
  -- fairly on `P`, eventually terminates with exactly one leader in `P`.
  fair_terminates_one_winner :
    ∀ (P : Finset (Fin N)), P.Nonempty → ∀ (E : List (Fin N)), (∀ q ∈ E, q ∈ P) →
      ∀ (sched : ℕ → Fin N), IsFairFor P sched →
        ∃ t : ℕ,
          (∀ p ∈ P, (decision A (execInfinite A (execFromInit A E) sched t) p).isSome) ∧
          (P.filter (fun p =>
            decision A (execInfinite A (execFromInit A E) sched t) p = some .leader)).card = 1

/-- Constructive solo termination step count `soloTermStep A hW p`: the exact number of
steps taken by process `p` in its solo execution before reaching `.done .leader`. -/
noncomputable def soloTermStep (A : RWAlgo N R S V) (hW : WeakLeaderElection A) (p : Fin N) : ℕ :=
  by
    classical
    exact Nat.find (hW.solo_terminates_win p)

/-- At `soloTermStep A hW p`, process `p` outputs `.leader`. -/
theorem soloTermStep_spec (A : RWAlgo N R S V) (hW : WeakLeaderElection A) (p : Fin N) :
    decision A (soloCfg A p (soloTermStep A hW p)) p = some .leader := by
  classical
  exact Nat.find_spec (hW.solo_terminates_win p)

/-- At every step `i < soloTermStep A hW p`, process `p` has NOT terminated in its solo run
(otherwise its decision would remain frozen and could never reach `.leader`). -/
theorem solo_not_done_of_lt (A : RWAlgo N R S V) (hW : WeakLeaderElection A) (p : Fin N)
    {i : ℕ} (hi : i < soloTermStep A hW p) :
    decision A (soloCfg A p i) p = none := by
  classical
  by_contra hsome
  cases hdec : decision A (soloCfg A p i) p with
  | none => exact hsome hdec
  | some res =>
      cases res with
      | leader =>
          have hmin : soloTermStep A hW p ≤ i := Nat.find_min' (hW.solo_terminates_win p) hdec
          omega
      | notLeader =>
          let k := soloTermStep A hW p - i
          have hadd : i + k = soloTermStep A hW p := by omega
          have hsolo :
              soloCfg A p (soloTermStep A hW p) =
                execList A (soloCfg A p i) (soloPrefix p k) := by
            rw [← hadd]
            unfold soloCfg soloPrefix execFromInit
            rw [List.replicate_add, execList_append]
          have hproc := execList_proc_of_done A (soloCfg A p i) (soloPrefix p k) p hdec
          have hwin := soloTermStep_spec A hW p
          rw [hsolo] at hwin
          simp only [decision, hproc] at hwin
          simp only [decision] at hdec
          rw [hdec] at hwin
          cases hwin

/-- For all `i ≥ soloTermStep A hW p`, process `p`'s solo state and decision stay frozen at
`soloState A p (soloTermStep A hW p)` and `some .leader`. -/
theorem soloState_of_ge (A : RWAlgo N R S V) (hW : WeakLeaderElection A) (p : Fin N)
    {i : ℕ} (hi : soloTermStep A hW p ≤ i) :
    soloState A p i = soloState A p (soloTermStep A hW p) ∧
      decision A (soloCfg A p i) p = some .leader := by
  let k := i - soloTermStep A hW p
  have hadd : soloTermStep A hW p + k = i := by omega
  have hsolo :
      soloCfg A p i =
        execList A (soloCfg A p (soloTermStep A hW p)) (soloPrefix p k) := by
    rw [← hadd]
    unfold soloCfg soloPrefix execFromInit
    rw [List.replicate_add, execList_append]
  have hwin := soloTermStep_spec A hW p
  have hproc :=
    execList_proc_of_done A (soloCfg A p (soloTermStep A hW p)) (soloPrefix p k) p hwin
  rw [← hsolo] at hproc
  refine ⟨hproc, ?_⟩
  simpa [decision, hproc] using hwin

/-! ## Section 3: Process Visibility, Closed Subsets, and Lemmas 1–2 -/

/-- Update last-writer map `lw : Fin R → Option (Fin N)` upon a step of process `p` in `cfg`. -/
def lastWriterStep (A : RWAlgo N R S V) (cfg : SysCfg N R S V)
    (lw : Fin R → Option (Fin N)) (p : Fin N) : Fin R → Option (Fin N) :=
  match A.step p (cfg.proc p) with
  | .memOp reg (.write _) _ => Function.update lw reg (some p)
  | _ => lw

/-- Execute schedule `E` starting from `initCfg` while tracking the last writer of each
register (`fun _ => none` initially). -/
def execWithLW (A : RWAlgo N R S V) : List (Fin N) → SysCfg N R S V × (Fin R → Option (Fin N))
  | [] => (initCfg A, fun _ => none)
  | E => E.foldl (fun st p => (stepCfg A st.1 p, lastWriterStep A st.1 st.2 p))
      (initCfg A, fun _ => none)

/-- Unfold `execWithLW` on `E ++ [p]`. -/
private theorem execWithLW_append_singleton (A : RWAlgo N R S V) (E : List (Fin N)) (p : Fin N) :
    execWithLW A (E ++ [p]) =
      let st := execWithLW A E
      (stepCfg A st.1 p, lastWriterStep A st.1 st.2 p) := by
  cases E with
  | nil => simp [execWithLW]
  | cons x xs =>
      simp only [execWithLW, List.cons_append, List.foldl_append, List.foldl_cons,
        List.foldl_nil]

/-- The first projection of `execWithLW A E` equals `execFromInit A E`. -/
theorem execWithLW_fst (A : RWAlgo N R S V) (E : List (Fin N)) :
    (execWithLW A E).1 = execFromInit A E := by
  induction E using List.reverseRecOn with
  | nil => rfl
  | append_singleton E p ih =>
      rw [execWithLW_append_singleton]
      dsimp only
      rw [ih]
      simp [execFromInit, execList_append]

/-- Direct visibility `p →_E q`: along execution `E`, process `p` performs a read of some
register `r` whose last writer in the prefix before that step was `q ≠ p`. -/
def DirectSeesLW (A : RWAlgo N R S V) (E : List (Fin N)) (p q : Fin N) : Prop :=
  p ≠ q ∧ ∃ E₁ E₂ : List (Fin N), E = E₁ ++ p :: E₂ ∧
    ∃ (r : Fin R) (cont : RWOutcome V → S),
      A.step p ((execFromInit A E₁).proc p) = .memOp r .read cont ∧
      (execWithLW A E₁).2 r = some q

/-- Symmetric visibility edge `p ↔_E q`. -/
def SymSeesLW (A : RWAlgo N R S V) (E : List (Fin N)) (p q : Fin N) : Prop :=
  DirectSeesLW A E p q ∨ DirectSeesLW A E q p

/-- Reflexive–symmetric–transitive closure `~_E` of visibility. -/
inductive EqvClosure {α : Type*} (R : α → α → Prop) : α → α → Prop where
  | base {x y : α} : R x y → EqvClosure R x y
  | refl (x : α) : EqvClosure R x x
  | symm {x y : α} : EqvClosure R x y → EqvClosure R y x
  | trans {x y z : α} : EqvClosure R x y → EqvClosure R y z → EqvClosure R x z

/-- Visibility equivalence relation `p ~_E q`. -/
def RelatesLW (A : RWAlgo N R S V) (E : List (Fin N)) (p q : Fin N) : Prop :=
  EqvClosure (SymSeesLW A E) p q

/-- Closedness of a subset `P' : Finset (Fin N)` under `~_E`. -/
def IsClosedLW (A : RWAlgo N R S V) (E : List (Fin N)) (P' : Finset (Fin N)) : Prop :=
  ∀ p ∈ P', ∀ q : Fin N, RelatesLW A E p q → q ∈ P'

/-- Prefix monotonicity of `DirectSeesLW`: if `E₁` is a prefix of `E`, any direct visibility
along `E₁` also holds along `E`. -/
private theorem directSeesLW_of_prefix (A : RWAlgo N R S V) {E₁ E₂ : List (Fin N)}
    {p q : Fin N} (h : DirectSeesLW A E₁ p q) :
    DirectSeesLW A (E₁ ++ E₂) p q := by
  rcases h with ⟨hpq, u, v, rfl, r, cont, hst, hlw⟩
  exact ⟨hpq, u, v ++ E₂, by simp [List.append_assoc], r, cont, hst, hlw⟩

/-- Prefix invariant for erasing `P \ P'` from an execution `E` when `P'` is closed under
`~_E`. -/
private theorem erase_closed_prefix_inv (A : RWAlgo N R S V) (P' : Finset (Fin N)) :
    ∀ (E₁ E₂ : List (Fin N)), IsClosedLW A (E₁ ++ E₂) P' →
      (∀ p ∈ P', (execFromInit A (E₁.filter (· ∈ P'))).proc p = (execFromInit A E₁).proc p) ∧
      (∀ r : Fin R, (∃ q ∈ P', (execWithLW A E₁).2 r = some q) ∨ (execWithLW A E₁).2 r = none →
        (execFromInit A (E₁.filter (· ∈ P'))).mem r = (execFromInit A E₁).mem r ∧
        (execWithLW A (E₁.filter (· ∈ P'))).2 r = (execWithLW A E₁).2 r) := by
  intro E₁
  induction E₁ using List.reverseRecOn with
  | nil =>
      intro _ _
      exact ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | append_singleton E₁ p ih =>
      intro E₂ hcl
      have hcl1 : IsClosedLW A (E₁ ++ ([p] ++ E₂)) P' := by
        simpa [List.append_assoc] using hcl
      have ⟨ih_proc, ih_mem⟩ := ih ([p] ++ E₂) hcl1
      by_cases hpP : p ∈ P'
      · have hfilt : (E₁ ++ [p]).filter (· ∈ P') = E₁.filter (· ∈ P') ++ [p] := by
          simp [List.filter_append, hpP]
        rw [hfilt]
        have hstep_filt :
            execFromInit A (E₁.filter (· ∈ P') ++ [p]) =
              stepCfg A (execFromInit A (E₁.filter (· ∈ P'))) p := by
          simp [execFromInit, execList_append]
        have hstep_full :
            execFromInit A (E₁ ++ [p]) = stepCfg A (execFromInit A E₁) p := by
          simp [execFromInit, execList_append]
        have hproc_p :
            (execFromInit A (E₁.filter (· ∈ P'))).proc p = (execFromInit A E₁).proc p :=
          ih_proc p hpP
        have hlw1 := execWithLW_append_singleton A (E₁.filter (· ∈ P')) p
        have hlw2 := execWithLW_append_singleton A E₁ p
        have hnot_out :
            ∀ r cont, A.step p ((execFromInit A E₁).proc p) = .memOp r .read cont →
              (∃ q ∈ P', (execWithLW A E₁).2 r = some q) ∨ (execWithLW A E₁).2 r = none := by
          intro r cont hread
          cases hlw_r : (execWithLW A E₁).2 r with
          | none => exact Or.inr rfl
          | some q =>
              refine Or.inl ⟨q, ?_, rfl⟩
              by_cases hpq : p = q
              · subst hpq; exact hpP
              · have hdir : DirectSeesLW A ((E₁ ++ [p]) ++ E₂) p q := by
                  refine ⟨hpq, E₁, E₂, by simp [List.append_assoc], r, cont, hread, hlw_r⟩
                exact hcl p hpP q (EqvClosure.base (Or.inl hdir))
        constructor
        · intro x hx
          rw [hstep_filt, hstep_full]
          by_cases hxp : x = p
          · subst hxp
            unfold stepCfg
            rw [hproc_p]
            cases hst : A.step x ((execFromInit A E₁).proc x) with
            | done _ => exact ih_proc x hx
            | localStep _ => simp
            | memOp r op cont =>
                cases op with
                | read =>
                    have hmem_r := (ih_mem r (hnot_out r cont hst)).1
                    simp [applyRW, hmem_r]
                | write w => simp [applyRW]
          · rw [stepCfg_proc_ne A _ hxp, stepCfg_proc_ne A _ hxp]
            exact ih_proc x hx
        · intro r hr
          rw [hstep_filt, hstep_full]
          have hlw1_r :
              (execWithLW A (E₁.filter (· ∈ P') ++ [p])).2 r =
                lastWriterStep A (execFromInit A (E₁.filter (· ∈ P')))
                  (execWithLW A (E₁.filter (· ∈ P'))).2 p r := by
            rw [hlw1]; dsimp only; rw [execWithLW_fst]
          have hlw2_r :
              (execWithLW A (E₁ ++ [p])).2 r =
                lastWriterStep A (execFromInit A E₁) (execWithLW A E₁).2 p r := by
            rw [hlw2]; dsimp only; rw [execWithLW_fst]
          rw [hlw1_r, hlw2_r]
          unfold stepCfg lastWriterStep
          rw [hproc_p]
          cases hst : A.step p ((execFromInit A E₁).proc p) with
          | done _ =>
              have ihm := ih_mem r (by simpa [hlw2_r, lastWriterStep, hst] using hr)
              exact ⟨ihm.1, ihm.2⟩
          | localStep _ =>
              have ihm := ih_mem r (by simpa [hlw2_r, lastWriterStep, hst] using hr)
              exact ⟨ihm.1, ihm.2⟩
          | memOp reg op cont =>
              cases op with
              | read =>
                  have ihm := ih_mem r (by simpa [hlw2_r, lastWriterStep, hst] using hr)
                  simpa [applyRW] using ihm
              | write w =>
                  by_cases hrr : r = reg
                  · subst hrr
                    simp [applyRW, Function.update]
                  · have hhr' :
                        (∃ q ∈ P', (execWithLW A E₁).2 r = some q) ∨
                          (execWithLW A E₁).2 r = none := by
                      simpa [hlw2_r, lastWriterStep, hst, Function.update, hrr] using hr
                    have ihm := ih_mem r hhr'
                    simp [Function.update, hrr, ihm.1, ihm.2]
      · have hfilt : (E₁ ++ [p]).filter (· ∈ P') = E₁.filter (· ∈ P') := by
          simp [List.filter_append, hpP]
        rw [hfilt]
        have hstep_full :
            execFromInit A (E₁ ++ [p]) = stepCfg A (execFromInit A E₁) p := by
          simp [execFromInit, execList_append]
        have hlw2 := execWithLW_append_singleton A E₁ p
        constructor
        · intro x hx
          rw [hstep_full]
          have hxp : x ≠ p := fun h => hpP (h ▸ hx)
          rw [stepCfg_proc_ne A _ hxp]
          exact ih_proc x hx
        · intro r hr
          rw [hstep_full]
          have hlw2_r :
              (execWithLW A (E₁ ++ [p])).2 r =
                lastWriterStep A (execFromInit A E₁) (execWithLW A E₁).2 p r := by
            rw [hlw2]; dsimp only; rw [execWithLW_fst]
          rw [hlw2_r]
          unfold stepCfg lastWriterStep
          cases hst : A.step p ((execFromInit A E₁).proc p) with
          | done _ =>
              have ihm := ih_mem r (by simpa [hlw2_r, lastWriterStep, hst] using hr)
              exact ⟨ihm.1, ihm.2⟩
          | localStep _ =>
              have ihm := ih_mem r (by simpa [hlw2_r, lastWriterStep, hst] using hr)
              exact ⟨ihm.1, ihm.2⟩
          | memOp reg op cont =>
              cases op with
              | read =>
                  have ihm := ih_mem r (by simpa [hlw2_r, lastWriterStep, hst] using hr)
                  simpa [applyRW] using ihm
              | write w =>
                  by_cases hrr : r = reg
                  · subst hrr
                    exfalso
                    have hlw_eq : (execWithLW A (E₁ ++ [p])).2 r = some p := by
                      simp [hlw2_r, lastWriterStep, hst, Function.update]
                    rcases hr with ⟨q, hqP, hq⟩ | hnone
                    · rw [hlw_eq] at hq
                      injection hq with hpq
                      exact hpP (hpq ▸ hqP)
                    · rw [hlw_eq] at hnone
                      cases hnone
                  · have hhr' :
                        (∃ q ∈ P', (execWithLW A E₁).2 r = some q) ∨
                          (execWithLW A E₁).2 r = none := by
                      simpa [hlw2_r, lastWriterStep, hst, Function.update, hrr] using hr
                    have ihm := ih_mem r hhr'
                    simp [Function.update, hrr, ihm.1, ihm.2]

/-- **Lemma 1 (Erasure of Closed Subsets):** If `P' : Finset (Fin N)` is closed with respect
to `~_E`, erasing all steps outside `P'` leaves every `p ∈ P'` in the exact same local state.
Furthermore, for any Leader Election algorithm, extending the erased execution fairly on `P'`
terminates with exactly one winner in `P'`. -/
theorem lemma1_erase_closed_subset (A : RWAlgo N R S V) (E : List (Fin N))
    (P' : Finset (Fin N)) (hcl : IsClosedLW A E P') :
    (∀ p ∈ P', (execFromInit A (E.filter (· ∈ P'))).proc p = (execFromInit A E).proc p) ∧
    (LeaderElection A → P'.Nonempty → ∀ sched : ℕ → Fin N, IsFairFor P' sched →
      ∃ t : ℕ,
        (∀ p ∈ P',
          (decision A (execInfinite A (execFromInit A (E.filter (· ∈ P'))) sched t) p).isSome) ∧
        (P'.filter (fun p =>
          decision A (execInfinite A (execFromInit A (E.filter (· ∈ P'))) sched t) p =
            some .leader)).card = 1) := by
  have hinv := erase_closed_prefix_inv A P' E [] (by simpa using hcl)
  refine ⟨hinv.1, ?_⟩
  intro hLE hne sched hfair
  refine hLE.fair_terminates_one_winner P' hne (E.filter (· ∈ P')) ?_ sched hfair
  intro q hq
  exact of_decide_eq_true (List.mem_filter.mp hq).2

/-- **Lemma 2 (Partition into Closed Subsets):** For any Leader Election algorithm `A` and any
pairwise-disjoint collection `parts` of nonempty `~_E`-closed subsets of `Fin N`, at most one
subset in `parts` can have all of its processes terminated at the end of `E`. -/
theorem lemma2_partition_at_most_one_terminated (A : RWAlgo N R S V) (hLE : LeaderElection A)
    (E : List (Fin N)) (parts : Finset (Finset (Fin N)))
    (hdisj : ∀ P₁ ∈ parts, ∀ P₂ ∈ parts, P₁ ≠ P₂ → Disjoint P₁ P₂)
    (hclosed : ∀ P' ∈ parts, P'.Nonempty ∧ IsClosedLW A E P') :
    (parts.filter (fun P' => ∀ p ∈ P', (decision A (execFromInit A E) p).isSome)).card ≤ 1 := by
  classical
  set termParts := parts.filter (fun P' => ∀ p ∈ P', (decision A (execFromInit A E) p).isSome)
  by_contra hgt
  have htwo : 1 < termParts.card := by omega
  obtain ⟨P₁, hP₁, P₂, hP₂, hne⟩ := Finset.one_lt_card.mp htwo
  rw [Finset.mem_filter] at hP₁ hP₂
  have hasWin : ∀ P' ∈ parts,
      (∀ p ∈ P', (decision A (execFromInit A E) p).isSome) →
      ∃ w ∈ P', decision A (execFromInit A E) w = some .leader := by
    intro P' hP' hterm
    obtain ⟨hne', hcl'⟩ := hclosed P' hP'
    obtain ⟨p₀, hp₀⟩ := hne'
    let sched : ℕ → Fin N := fun _ => p₀
    -- Construct a round-robin fair schedule over `P'` using a list of `P'`
    let plist : List (Fin N) := P'.toList
    have hplen : 0 < plist.length := by
      have : plist ≠ [] := by
        intro hemp
        have : P' = ∅ := by simpa [plist] using (Finset.toList_eq_nil).mp hemp
        rw [this] at hp₀
        exact Finset.notMem_empty p₀ hp₀
      exact List.length_pos_iff.mpr this
    let rr : ℕ → Fin N := fun k => plist[k % plist.length]'(Nat.mod_lt k hplen)
    have hfair : IsFairFor P' rr := by
      refine ⟨fun k => ?_, fun p hp t₀ => ?_⟩
      · exact Finset.mem_toList.mp (List.getElem_mem _)
      · have hpL : p ∈ plist := Finset.mem_toList.mpr hp
        obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hpL
        let m := (t₀ + plist.length) * plist.length + j
        refine ⟨m, ?_, ?_⟩
        · have : t₀ ≤ (t₀ + plist.length) * plist.length :=
            le_trans (Nat.le_add_right t₀ plist.length)
              (Nat.le_mul_of_pos_right _ hplen)
          omega
        · have hmod : m % plist.length = j := by
            have h1 : m = j + plist.length * (t₀ + plist.length) := by ring
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj_lt]
          simpa [rr, hmod] using hj_eq
    have hL1 := lemma1_erase_closed_subset A E P' hcl'
    obtain ⟨t, _, hcard1⟩ := hL1.2 hLE ⟨p₀, hp₀⟩ rr hfair
    have hdone_erased :
        ∀ p ∈ P', ∃ res, decision A (execFromInit A (E.filter (· ∈ P'))) p = some res := by
      intro p hp
      have hs := hterm p hp
      obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp hs
      refine ⟨res, ?_⟩
      simpa [decision, hL1.1 p hp] using hres
    have hfrozen :
        ∀ p ∈ P',
          (execInfinite A (execFromInit A (E.filter (· ∈ P'))) rr t).proc p =
            (execFromInit A E).proc p := by
      intro p hp
      obtain ⟨res, hres⟩ := hdone_erased p hp
      rw [execInfinite_eq_execList, execList_proc_of_done A _ _ p hres, hL1.1 p hp]
    have hwin_nonempty :
        (P'.filter (fun p =>
          decision A (execInfinite A (execFromInit A (E.filter (· ∈ P'))) rr t) p =
            some .leader)).Nonempty := by
      rw [← Finset.card_pos, hcard1]
      omega
    obtain ⟨w, hw⟩ := hwin_nonempty
    rw [Finset.mem_filter] at hw
    refine ⟨w, hw.1, ?_⟩
    simpa [decision, hfrozen w hw.1] using hw.2
  obtain ⟨w₁, hw₁P, hw₁⟩ := hasWin P₁ hP₁.1 hP₁.2
  obtain ⟨w₂, hw₂P, hw₂⟩ := hasWin P₂ hP₂.1 hP₂.2
  have hw_ne : w₁ ≠ w₂ := fun heq =>
    (Finset.disjoint_left.mp (hdisj P₁ hP₁.1 P₂ hP₂.1 hne)) hw₁P (heq ▸ hw₂P)
  have hsub :
      ({w₁, w₂} : Finset (Fin N)) ⊆
        Finset.univ.filter (fun p => decision A (execFromInit A E) p = some .leader) := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · simp [hw₁]
    · simp [hw₂]
  have hcard2 := Finset.card_le_card hsub
  rw [Finset.card_pair hw_ne] at hcard2
  have h1 := hLE.at_most_one_winner E
  omega

/-- Solo-indistinguishability predicate: at the end of execution `E`, process `p`'s local state
equals its solo state after `E.count p` steps. -/
def SoloIndist (A : RWAlgo N R S V) (E : List (Fin N)) (p : Fin N) : Prop :=
  (execFromInit A E).proc p = soloState A p (E.count p)

/-- **Weak Leader Election Lemma 2 (Singleton Solo-Indistinguishability):**
If `A` satisfies `WeakLeaderElection` and every process in `P` is `SoloIndist` in `E`, then
at most one process in `P` can have terminated at the end of `E`. -/
theorem weakLE_at_most_one_terminated_of_soloIndist (A : RWAlgo N R S V)
    (hW : WeakLeaderElection A) (E : List (Fin N)) (P : Finset (Fin N))
    (hs : ∀ p ∈ P, SoloIndist A E p) :
    (P.filter (fun p => (decision A (execFromInit A E) p).isSome)).card ≤ 1 := by
  have hsub :
      P.filter (fun p => (decision A (execFromInit A E) p).isSome) ⊆
        Finset.univ.filter (fun p => decision A (execFromInit A E) p = some .leader) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ p, ?_⟩
    obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp hp.2
    have hind : (execFromInit A E).proc p = soloState A p (E.count p) := hs p hp.1
    have hsolo_dec : decision A (soloCfg A p (E.count p)) p = some res := by
      simpa [decision, soloState, hind] using hres
    cases hres_cases : res with
    | leader => simpa [hres_cases] using hres
    | notLeader =>
        exfalso
        subst hres_cases
        have hk : soloTermStep A hW p ≤ E.count p := by
          by_contra hlt
          have hnone := solo_not_done_of_lt A hW p (Nat.lt_of_not_ge hlt)
          rw [hnone] at hsolo_dec
          cases hsolo_dec
        have hwin := (soloState_of_ge A hW p hk).2
        rw [hwin] at hsolo_dec
        cases hsolo_dec
  exact le_trans (Finset.card_le_card hsub) (hW.at_most_one_winner E)

/-! ## Section 4: Poised Writes and Bounded Value Contention (`Definition 6`) -/

/-- Value that process `p` is poised to write to register `r` at configuration `cfg`
(`some v` iff `A.step p (cfg.proc p) = .memOp r (.write v) _`). -/
def poisedWriteVal (A : RWAlgo N R S V) (cfg : SysCfg N R S V)
    (p : Fin N) (r : Fin R) : Option V :=
  match A.step p (cfg.proc p) with
  | .memOp reg (.write v) _ => if reg = r then some v else none
  | _ => none

/-- The finite set of distinct values that processes are simultaneously poised to write to
register `r` in configuration `cfg`. -/
def poisedWriteValues (A : RWAlgo N R S V) [DecidableEq V] (cfg : SysCfg N R S V)
    (r : Fin R) : Finset V :=
  (Finset.univ : Finset (Fin N)).biUnion (fun p => (poisedWriteVal A cfg p r).toFinset)

/-- Membership characterization for `poisedWriteValues`. -/
theorem mem_poisedWriteValues (A : RWAlgo N R S V) [DecidableEq V] (cfg : SysCfg N R S V)
    (r : Fin R) (v : V) :
    v ∈ poisedWriteValues A cfg r ↔ ∃ p : Fin N, poisedWriteVal A cfg p r = some v := by
  simp [poisedWriteValues]

/-- **Definition 6 (Bounded Value Contention `Q`):** At every reachable execution `E` and every
register `r`, at most `Q` different values can be simultaneously poised to be written to `r`. -/
def HasBoundedValueContention (A : RWAlgo N R S V) [DecidableEq V] (Q : ℕ) : Prop :=
  ∀ E : List (Fin N), ∀ r : Fin R, (poisedWriteValues A (execFromInit A E) r).card ≤ Q

/-- Bounded write contention `κ`: at most `κ` processes can simultaneously be poised to write
to the same register `r` in any reachable configuration. -/
def HasBoundedWriteContention (A : RWAlgo N R S V) (κ : ℕ) : Prop :=
  ∀ E : List (Fin N), ∀ r : Fin R,
    (Finset.univ.filter (fun p => (poisedWriteVal A (execFromInit A E) p r).isSome)).card ≤ κ

/-- **Section 4 Discussion (1):** Bounded write contention `κ` implies bounded value contention
at most `κ`. -/
theorem writeContention_le_valueContention (A : RWAlgo N R S V) [DecidableEq V] {κ : ℕ}
    (hκ : HasBoundedWriteContention A κ) : HasBoundedValueContention A κ := by
  intro E r
  set cfg := execFromInit A E
  set writers := Finset.univ.filter (fun p => (poisedWriteVal A cfg p r).isSome)
  have hsub :
      poisedWriteValues A cfg r ⊆ writers.biUnion (fun p => (poisedWriteVal A cfg p r).toFinset) := by
    intro v hv
    rw [mem_poisedWriteValues] at hv
    obtain ⟨p, hp⟩ := hv
    rw [Finset.mem_biUnion]
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by simp [hp]⟩, by simp [hp]⟩
  calc
    (poisedWriteValues A cfg r).card
      ≤ (writers.biUnion (fun p => (poisedWriteVal A cfg p r).toFinset)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ p ∈ writers, (poisedWriteVal A cfg p r).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ writers, 1 := by
          refine Finset.sum_le_sum fun p _ => ?_
          cases poisedWriteVal A cfg p r <;> simp
    _ = writers.card := by simp
    _ ≤ κ := hκ E r

/-- **Section 4 Discussion (2):** Bounded register capacity `|V| ≤ C` implies bounded value
contention at most `C`. -/
theorem valueContention_le_domain_card (A : RWAlgo N R S V) [Fintype V] [DecidableEq V] {C : ℕ}
    (hC : Fintype.card V ≤ C) : HasBoundedValueContention A C := by
  intro E r
  exact le_trans (Finset.card_le_univ _) hC

/-- For `N ≥ 2`, any Weak Leader Election algorithm with bounded value contention `Q` must
have `1 ≤ Q` (otherwise no process can ever write, allowing two solo winners simultaneously). -/
theorem valueContention_pos_of_weakLE (A : RWAlgo N R S V) [DecidableEq V] {Q : ℕ}
    (hN : 2 ≤ N) (hW : WeakLeaderElection A) (hQ : HasBoundedValueContention A Q) :
    1 ≤ Q := by
  by_contra h0
  have hQ0 : Q = 0 := by omega
  subst hQ0
  have hnoWrite : ∀ E p r v, poisedWriteVal A (execFromInit A E) p r ≠ some v := by
    intro E p r v hv
    have hmem : v ∈ poisedWriteValues A (execFromInit A E) r :=
      (mem_poisedWriteValues A _ r v).mpr ⟨p, hv⟩
    have hc : 0 < (poisedWriteValues A (execFromInit A E) r).card := Finset.card_pos.mpr ⟨v, hmem⟩
    have hle := hQ E r
    omega
  have hmem_const : ∀ E, (execFromInit A E).mem = A.initVal := by
    intro E
    induction E using List.reverseRecOn with
    | nil => rfl
    | append_singleton E p ih =>
        have hstep :
            execFromInit A (E ++ [p]) = stepCfg A (execFromInit A E) p := by
          simp [execFromInit, execList_append]
        rw [hstep]
        unfold stepCfg
        cases hst : A.step p ((execFromInit A E).proc p) with
        | done _ => exact ih
        | localStep _ => exact ih
        | memOp reg op cont =>
            cases op with
            | read => simp [applyRW, ih]
            | write w =>
                exfalso
                apply hnoWrite E p reg w
                simp [poisedWriteVal, hst]
  have hsolo_shift : ∀ (cfg : SysCfg N R S V) (p : Fin N) (k : ℕ),
      cfg.mem = A.initVal → cfg.proc p = A.initState p →
      (execList A cfg (soloPrefix p k)).proc p = soloState A p k ∧
      (execList A cfg (soloPrefix p k)).mem = A.initVal := by
    intro cfg p k hmem hproc
    induction k generalizing cfg with
    | zero =>
        simp only [soloPrefix, List.replicate_zero, execList_nil, soloState, soloCfg]
        exact ⟨hproc, hmem⟩
    | succ k ih =>
        have ih_res := ih cfg hmem hproc
        rw [soloPrefix_succ, execList_append]
        simp only [execList_cons, execList_nil]
        have hsolo_mem : (soloCfg A p k).mem = A.initVal := hmem_const (soloPrefix p k)
        have hstep_eq :
            (stepCfg A (execList A cfg (soloPrefix p k)) p).proc p = soloState A p (k + 1) ∧
            (stepCfg A (execList A cfg (soloPrefix p k)) p).mem = A.initVal := by
          unfold soloState at ih_res ⊢
          rw [soloCfg_succ]
          unfold stepCfg
          rw [ih_res.1]
          cases hst : A.step p ((soloCfg A p k).proc p) with
          | done _ => exact ⟨ih_res.1, ih_res.2⟩
          | localStep next =>
              simp only [Function.update_self, ih_res.2, and_self]
          | memOp reg op cont =>
              cases op with
              | read =>
                  simp only [applyRW, ih_res.2, hsolo_mem,
                    Function.update_eq_self, Function.update_self, and_self]
              | write w =>
                  exfalso
                  apply hnoWrite (soloPrefix p k) p reg w
                  unfold poisedWriteVal
                  change (match A.step p ((soloCfg A p k).proc p) with
                    | .memOp reg' (.write v) _ => if reg' = reg then some v else none
                    | _ => none) = some w
                  rw [hst]
                  simp
        exact hstep_eq
  let p0 : Fin N := ⟨0, by omega⟩
  let p1 : Fin N := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [p0, p1] at hv
  obtain ⟨t0, ht0⟩ := hW.solo_terminates_win p0
  obtain ⟨t1, ht1⟩ := hW.solo_terminates_win p1
  let Eboth := soloPrefix p0 t0 ++ soloPrefix p1 t1
  have hp1_init : (soloCfg A p0 t0).proc p1 = A.initState p1 := by
    apply execList_proc_of_not_mem
    intro hm
    rw [soloPrefix, List.mem_replicate] at hm
    exact hp01 hm.2.symm
  have hp1_res := hsolo_shift (soloCfg A p0 t0) p1 t1 (hmem_const (soloPrefix p0 t0)) hp1_init
  have hp0_res : (execFromInit A Eboth).proc p0 = soloState A p0 t0 := by
    rw [execFromInit, execList_append]
    apply execList_proc_of_not_mem
    intro hm
    rw [soloPrefix, List.mem_replicate] at hm
    exact hp01 hm.2
  have hwin0 : decision A (execFromInit A Eboth) p0 = some .leader := by
    simpa [decision, soloState, hp0_res] using ht0
  have hwin1 : decision A (execFromInit A Eboth) p1 = some .leader := by
    have h1 : (execFromInit A Eboth).proc p1 = soloState A p1 t1 := by
      simpa [Eboth, execFromInit, execList_append, soloCfg] using hp1_res.1
    simpa [decision, soloState, h1] using ht1
  have hsub :
      ({p0, p1} : Finset (Fin N)) ⊆
        Finset.univ.filter (fun p => decision A (execFromInit A Eboth) p = some .leader) := by
    intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [hwin0, hwin1]
  have hcard2 := Finset.card_le_card hsub
  rw [Finset.card_pair hp01] at hcard2
  have h1 := hW.at_most_one_winner Eboth
  omega

/-! ## Section 5: Bridges to `IRT22`, `EGWZ19`, and `Moore56` -/

/-- Canonical embedding of any fully anonymous `IRT22.AnonRWAlgo R S V` into `RWAlgo N R S V`
under non-anonymous register naming `idMemPerms`. -/
def ofAnonRWAlgo (N : ℕ) (A : AnonRWAlgo R S V) : RWAlgo N R S V where
  initState := fun _ => A.initState
  initVal := fun _ => A.initVal
  step := fun _ s => A.step s

/-- Single-step correspondence between `RWAlgo.stepCfg` on `ofAnonRWAlgo` and `IRT22.stepRWCfg`
under `idMemPerms`. -/
theorem ofAnonRWAlgo_stepCfg_eq (A : AnonRWAlgo R S V) (cfg : SysCfg N R S V) (p : Fin N) :
    stepCfg (ofAnonRWAlgo N A) cfg p = stepRWCfg A (idMemPerms N R) cfg p := by
  unfold stepCfg stepRWCfg ofAnonRWAlgo idMemPerms
  dsimp only
  cases A.step (cfg.proc p) <;> rfl

/-- Infinite execution correspondence between `ofAnonRWAlgo` and `IRT22.execRW`. -/
theorem ofAnonRWAlgo_execInfinite_eq_execRW (A : AnonRWAlgo R S V)
    (sched : ℕ → Fin N) (t : ℕ) :
    execInfinite (ofAnonRWAlgo N A) (initCfg (ofAnonRWAlgo N A)) sched t =
      execRW A (idMemPerms N R) sched t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [execInfinite, execRW]
      rw [ih]
      exact ofAnonRWAlgo_stepCfg_eq A _ (sched t)

/-- Finite list execution correspondence between `ofAnonRWAlgo` and `IRT22.runSymList` via
`toSymRMWAlgo`. -/
theorem ofAnonRWAlgo_execList_eq_runSymList [DecidableEq V] (A : AnonRWAlgo R S V)
    (cfg : SysCfg N R S V) (E : List (Fin N)) :
    execList (ofAnonRWAlgo N A) cfg E =
      runSymList (A.toSymRMWAlgo N) (idMemPerms N R) cfg E := by
  induction E generalizing cfg with
  | nil => rfl
  | cons p E ih =>
      simp only [execList, runSymList]
      have hst :
          stepCfg (ofAnonRWAlgo N A) cfg p =
            stepSymCfg (A.toSymRMWAlgo N) (idMemPerms N R) cfg p := by
        rw [ofAnonRWAlgo_stepCfg_eq, stepRWCfg_eq_stepAnonCfg]
        rfl
      rw [hst]
      exact ih _

/-- Any `IRT22` non-mandatory `1`-election RW algorithm yields a `WeakLeaderElection` instance
on `ofAnonRWAlgo N A`. -/
theorem ofAnonRWAlgo_weakLE_of_nonMandatory {A : AnonRWAlgo R S V}
    (hsol : RWSolvesAnonMemNonMandatoryDElection N 1 A) :
    WeakLeaderElection (ofAnonRWAlgo N A) := by
  have hexecRW_eq : ∀ (sched : ℕ → Fin N) (t : ℕ),
      execRW A (idMemPerms N R) sched t =
        execFromInit (ofAnonRWAlgo N A) (List.ofFn (fun i : Fin t => sched i.val)) := by
    intro sched t
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [List.ofFn_succ', List.concat_eq_append]
        simp only [execRW, execFromInit, execList_append, execList_cons, execList_nil]
        rw [ih, ← ofAnonRWAlgo_stepCfg_eq]
        rfl
  refine ⟨?_, ?_⟩
  · intro E
    by_contra hgt
    have htwo :
        1 < (Finset.univ.filter (fun p =>
          decision (ofAnonRWAlgo N A) (execFromInit (ofAnonRWAlgo N A) E) p =
            some .leader)).card := by
      omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp htwo
    rw [Finset.mem_filter] at hp₁ hp₂
    have hN_pos : 0 < N := Fin.pos p₁
    let sched : ℕ → Fin N := fun k =>
      if hk : k < E.length then E[k]
      else ⟨(k - E.length) % N, Nat.mod_lt _ hN_pos⟩
    have hfair : IsFairSchedule (Finset.univ : Finset (Fin N)) sched := by
      refine ⟨fun _ => Finset.mem_univ _, fun q _ t₀ => ?_⟩
      let m := E.length + t₀ * N + q.val
      refine ⟨m, ?_, ?_⟩
      · have hmul : t₀ ≤ t₀ * N := Nat.le_mul_of_pos_right t₀ hN_pos
        omega
      · have hge : ¬ m < E.length := by omega
        simp only [sched, hge, ↓reduceDIte]
        apply Fin.ext
        change (m - E.length) % N = q.val
        have hsub : m - E.length = q.val + t₀ * N := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
    obtain ⟨t, hterm, _, hle1⟩ :=
      hsol Finset.univ ⟨p₁, Finset.mem_univ _⟩ (idMemPerms N R) sched hfair
    have hpref : ∀ k ≤ E.length,
        List.ofFn (fun i : Fin k => sched i.val) = E.take k := by
      intro k hk
      apply List.ext_getElem
      · simp [hk]
      · intro i hi1 hi2
        have hilt : i < E.length := by
          simp only [List.length_ofFn] at hi1
          omega
        simp [sched, hilt]
    by_cases hte : t ≤ E.length
    · have htake : execRW A (idMemPerms N R) sched t =
          execFromInit (ofAnonRWAlgo N A) (E.take t) := by
        rw [hexecRW_eq, hpref t hte]
      have hsplit : E = E.take t ++ E.drop t := (List.take_append_drop t E).symm
      have hE_eq : execFromInit (ofAnonRWAlgo N A) E =
          execList (ofAnonRWAlgo N A) (execRW A (idMemPerms N R) sched t) (E.drop t) := by
        rw [htake]
        conv_lhs => rw [execFromInit, hsplit, execList_append]
        rfl
      have hsame_dec : ∀ p : Fin N,
          decision (ofAnonRWAlgo N A) (execFromInit (ofAnonRWAlgo N A) E) p =
            A.decision ((execRW A (idMemPerms N R) sched t).proc p) := by
        intro p
        have hp_term := hterm p (Finset.mem_univ p)
        obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp hp_term
        have hdec' :
            decision (ofAnonRWAlgo N A) (execRW A (idMemPerms N R) sched t) p = some res := by
          simpa [decision, ofAnonRWAlgo, AnonRWAlgo.decision] using hres
        have hproc := execList_proc_of_done (ofAnonRWAlgo N A)
          (execRW A (idMemPerms N R) sched t) (E.drop t) p hdec'
        rw [hE_eq]
        unfold decision
        have hproc' :
            ((ofAnonRWAlgo N A).execList (execRW A (idMemPerms N R) sched t) (List.drop t E)).proc p =
              (execRW A (idMemPerms N R) sched t).proc p := hproc
        change (A.step (((ofAnonRWAlgo N A).execList (execRW A (idMemPerms N R) sched t)
            (List.drop t E)).proc p)).decision? =
          A.decision ((execRW A (idMemPerms N R) sched t).proc p)
        rw [hproc']
        rfl
      have hp1_mem : p₁ ∈ electedSet Finset.univ A.decision (execRW A (idMemPerms N R) sched t) := by
        simp only [electedSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hsame_dec p₁]
        exact hp₁.2
      have hp2_mem : p₂ ∈ electedSet Finset.univ A.decision (execRW A (idMemPerms N R) sched t) := by
        simp only [electedSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hsame_dec p₂]
        exact hp₂.2
      have hsub : ({p₁, p₂} : Finset (Fin N)) ⊆
          electedSet Finset.univ A.decision (execRW A (idMemPerms N R) sched t) := by
        intro p hp
        rw [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hcard2
      change electedCount Finset.univ A.decision (execRW A (idMemPerms N R) sched t) ≤ 1 at hle1
      unfold electedCount at hle1
      omega
    · have hle : E.length ≤ t := by omega
      let tail := List.ofFn (fun i : Fin (t - E.length) => sched (E.length + i.val))
      have hfn_split : List.ofFn (fun i : Fin t => sched i.val) = E ++ tail := by
        apply List.ext_getElem
        · simp [tail, hle]
        · intro i hi1 _
          simp only [List.length_ofFn] at hi1
          by_cases hie : i < E.length
          · simp [List.getElem_append_left hie, sched, hie]
          · have hge : E.length ≤ i := by omega
            simp [List.getElem_append_right hge, tail, sched, hie]
      have hrun_eq : execRW A (idMemPerms N R) sched t =
          execList (ofAnonRWAlgo N A) (execFromInit (ofAnonRWAlgo N A) E) tail := by
        rw [hexecRW_eq, hfn_split]
        simp [execFromInit, execList_append]
      have hproc1 := execList_proc_of_done (ofAnonRWAlgo N A)
        (execFromInit (ofAnonRWAlgo N A) E) tail p₁ hp₁.2
      have hproc2 := execList_proc_of_done (ofAnonRWAlgo N A)
        (execFromInit (ofAnonRWAlgo N A) E) tail p₂ hp₂.2
      have hp1_mem : p₁ ∈ electedSet Finset.univ A.decision (execRW A (idMemPerms N R) sched t) := by
        simp only [electedSet, Finset.mem_filter, Finset.mem_univ, true_and, hrun_eq, hproc1]
        simpa [decision, ofAnonRWAlgo, AnonRWAlgo.decision] using hp₁.2
      have hp2_mem : p₂ ∈ electedSet Finset.univ A.decision (execRW A (idMemPerms N R) sched t) := by
        simp only [electedSet, Finset.mem_filter, Finset.mem_univ, true_and, hrun_eq, hproc2]
        simpa [decision, ofAnonRWAlgo, AnonRWAlgo.decision] using hp₂.2
      have hsub : ({p₁, p₂} : Finset (Fin N)) ⊆
          electedSet Finset.univ A.decision (execRW A (idMemPerms N R) sched t) := by
        intro p hp
        rw [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hcard2
      change electedCount Finset.univ A.decision (execRW A (idMemPerms N R) sched t) ≤ 1 at hle1
      unfold electedCount at hle1
      omega
  · intro p
    let sched : ℕ → Fin N := fun _ => p
    have hfair : IsFairSchedule ({p} : Finset (Fin N)) sched := by
      refine ⟨fun _ => Finset.mem_singleton_self p, fun q hq t₀ => ?_⟩
      rw [Finset.mem_singleton] at hq
      exact ⟨t₀, le_rfl, hq.symm⟩
    obtain ⟨t, _, hge1, _⟩ :=
      hsol {p} ⟨p, Finset.mem_singleton_self p⟩ (idMemPerms N R) sched hfair
    have hne : (electedSet {p} A.decision (execRW A (idMemPerms N R) sched t)).Nonempty := by
      rw [← Finset.card_pos]
      exact hge1
    obtain ⟨q, hq⟩ := hne
    rw [electedSet, Finset.mem_filter, Finset.mem_singleton] at hq
    rcases hq with ⟨rfl, hdec⟩
    refine ⟨t, ?_⟩
    have hsolo_eq : soloCfg (ofAnonRWAlgo N A) q t = execRW A (idMemPerms N R) sched t := by
      rw [hexecRW_eq]
      unfold soloCfg
      congr 1
      apply List.ext_getElem <;> simp [soloPrefix, sched]
    rw [hsolo_eq]
    simpa [decision, ofAnonRWAlgo, AnonRWAlgo.decision] using hdec

/-- Realize any `RWAlgo` as a `MooreMach` from `Moore56SequentialMachineCore`. -/
def toMooreMach (A : RWAlgo N R S V) :
    MooreMach (SysCfg N R S V) (Fin N) (Fin N → Option ElectionDecision) where
  step := stepCfg A
  out := fun cfg p => decision A cfg p

/-- Running `A.toMooreMach` coincides identically with `execList A`. -/
theorem toMooreMach_run_eq_execList (A : RWAlgo N R S V) (cfg : SysCfg N R S V)
    (E : List (Fin N)) :
    A.toMooreMach.run cfg E = execList A cfg E := by
  induction E generalizing cfg with
  | nil => rfl
  | cons p E ih => exact ih (stepCfg A cfg p)

/-- Map `EGWZ19.Proc n` to `Fin (n + 1)` (`sig ↦ 0`, `reader i ↦ i.succ`). -/
def procToFin {n : ℕ} : Proc n → Fin (n + 1)
  | .sig => 0
  | .reader i => i.succ

/-- Embed any `(n + 1)`-process single-register (`R = 1`) `RWAlgo` into `EGWZ19.SignalDetectionSys`
with register `0` as the shared blackboard (`bb`) and process `0` as the signaller. -/
def toSignalDetectionSys {n : ℕ} (A : RWAlgo (n + 1) 1 S V) :
    SignalDetectionSys n V S S where
  initVal := A.initVal 0
  initSig := A.initState 0
  initReader := fun i => A.initState i.succ
  sigStep := fun s bb =>
    match A.step 0 s with
    | .done _ => (s, bb)
    | .localStep next => (next, bb)
    | .memOp _ op cont =>
        let res := applyRW bb op
        (cont res.2, res.1)
  readerStep := fun i s bb =>
    match A.step i.succ s with
    | .done _ => (s, bb, true)
    | .localStep next => (next, bb, false)
    | .memOp _ op cont =>
        let res := applyRW bb op
        (cont res.2, res.1, false)

/-- Exact configuration correspondence between `A.toSignalDetectionSys.exec` along `α` and
`RWAlgo.execList A` along `α.map procToFin`. -/
theorem toSignalDetectionSys_exec_eq {n : ℕ} (A : RWAlgo (n + 1) 1 S V)
    (α : Schedule n) :
    let cfg := execList A (initCfg A) (α.map procToFin)
    let C := A.toSignalDetectionSys.exec A.toSignalDetectionSys.initConfig α
    C.bb = cfg.mem 0 ∧ C.sigState = cfg.proc 0 ∧
      (∀ i : Fin n, C.readerState i = cfg.proc i.succ) := by
  have hgen :
      ∀ (cfg : SysCfg (n + 1) 1 S V) (C : Config n V S S),
        C.bb = cfg.mem 0 → C.sigState = cfg.proc 0 →
        (∀ i : Fin n, C.readerState i = cfg.proc i.succ) →
        let cfg' := execList A cfg (α.map procToFin)
        let C' := A.toSignalDetectionSys.exec C α
        C'.bb = cfg'.mem 0 ∧ C'.sigState = cfg'.proc 0 ∧
          (∀ i : Fin n, C'.readerState i = cfg'.proc i.succ) := by
    intro cfg C hbb hsig hread
    induction α generalizing cfg C with
    | nil => exact ⟨hbb, hsig, hread⟩
    | cons p α ih =>
        simp only [List.map_cons, execList_cons, SignalDetectionSys.exec_cons]
        apply ih
        · cases p with
          | sig =>
              simp only [procToFin, stepCfg, SignalDetectionSys.step, toSignalDetectionSys]
              rw [← hsig]
              cases hst : A.step 0 C.sigState with
              | done _ => exact hbb
              | localStep _ => exact hbb
              | memOp reg op cont =>
                  have hreg : reg = 0 := Subsingleton.elim reg 0
                  subst hreg
                  simp [Function.update, hbb]
          | reader j =>
              simp only [procToFin, stepCfg, SignalDetectionSys.step, toSignalDetectionSys]
              rw [← hread j]
              cases hst : A.step j.succ (C.readerState j) with
              | done _ => exact hbb
              | localStep _ => exact hbb
              | memOp reg op cont =>
                  have hreg : reg = 0 := Subsingleton.elim reg 0
                  subst hreg
                  simp [Function.update, hbb]
        · cases p with
          | sig =>
              simp only [procToFin, stepCfg, SignalDetectionSys.step, toSignalDetectionSys]
              rw [← hsig]
              cases hst : A.step 0 C.sigState with
              | done _ => exact hsig
              | localStep _ => simp [Function.update]
              | memOp reg op cont =>
                  have hreg : reg = 0 := Subsingleton.elim reg 0
                  subst hreg
                  simp [Function.update, hbb]
          | reader j =>
              have hne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
              simpa [procToFin, SignalDetectionSys.step, stepCfg_proc_ne A cfg hne] using hsig
        · intro i
          cases p with
          | sig =>
              have hne : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
              simpa [procToFin, SignalDetectionSys.step, stepCfg_proc_ne A cfg hne] using hread i
          | reader j =>
              by_cases hij : i = j
              · subst hij
                simp only [procToFin, stepCfg, SignalDetectionSys.step, toSignalDetectionSys]
                rw [← hread i]
                cases hst : A.step i.succ (C.readerState i) with
                | done _ => simpa [Function.update] using hread i
                | localStep _ => simp [Function.update]
                | memOp reg op cont =>
                    have hreg : reg = 0 := Subsingleton.elim reg 0
                    subst hreg
                    simp [Function.update, hbb]
              · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
                simp only [procToFin, SignalDetectionSys.step, Function.update_of_ne hij]
                rw [stepCfg_proc_ne A cfg hne]
                exact hread i
  exact hgen (initCfg A) A.toSignalDetectionSys.initConfig rfl rfl (fun _ => rfl)

end RWAlgo

end PNP.AlistarhEF25ValueContentionModelCore
