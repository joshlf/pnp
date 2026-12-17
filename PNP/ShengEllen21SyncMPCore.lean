/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Synchronous Message-Passing Model, FloodMin, and Extension-Based Games (Sheng & Ellen 2021)

This module formalizes Sections 2–4 and the schedule primitives of Section 5 from
Yilun Sheng and Faith Ellen, *"Extension-Based Proofs for Synchronous Message Passing"*,
*35th International Symposium on Distributed Computing (DISC 2021)*, LIPIcs Vol. 209,
Article No. 36, pp. 36:1–36:17, `doi:10.4230/LIPIcs.DISC.2021.36`.

## Main Components

1. **Synchronous Message-Passing Model (`Section 2`):**
   - `OneRoundSched`, `InitCfg`, `FullView`, `SyncConfig`, `stepConfig`, `runSched`,
     `ValidSched`, `QOnlySched`: Full-information synchronous crash-prone model over `Fin n`.
   - `SyncAlgo` and `SyncAlgo.toFullInfoAlgo`: General deterministic `t`-round algorithms
     compile to `FullInfoAlgo` preserving outputs on every schedule.
2. **The `FloodMin` Algorithm (`Section 3`):**
   - `FullView.adopt`, `adoptSet`, `floodMinAlgo`, `lemma1_adoptSet_subset` (**Lemma 1**),
     and `lemma2_adoptSet_card_le` (**Lemma 2**).
   - `floodMin_solves_kSetAgreement`: Validity and `k`-agreement for `n ≤ k * (t + 1)`
     processes in `t` rounds with at most `k` crashes per round.
   - `floodMin_sharpness_ce`: Explicit `(k + 1)`-value counterexample at `n = k * (t + 1) + 1`.
3. **Schedule Primitives (`Section 5`):**
   - `schedAlpha` (`α(C, Q)`), `schedBetaEq` (`β(C, Q, m)`), `schedBetaLt` (`β(C, Q, < m)`),
     and `extendFailFree` (`γ*`), with exact applicability, crash-count, and indistinguishability
     lemmas.
4. **Extension-Based Proof Game & Binary Consensus Prover (`Section 4`):**
   - `MidProver`, `ExtProver`, `ExtResponder`, `ConsistentTranscript`, `ProverLoses`, and
     `algOracle`.
-/

set_option autoImplicit false

namespace PNP.ShengEllen21SyncMPCore

/-! ## Section 1: Synchronous Message-Passing Model (Section 2) -/

/-- A one-round schedule for `n` processes (`Fin n`), mapping each process `i` to the set of
processes to which `i` sends messages (including `i` itself when active, or `∅` when inactive). -/
abbrev OneRoundSched (n : ℕ) := Fin n → Finset (Fin n)

/-- An initial configuration assigning an input value in `Val` to each of the `n` processes. -/
abbrev InitCfg (n : ℕ) (Val : Type) := Fin n → Val

/-- Inductive full-information local view of a process after finitely many synchronous rounds. -/
inductive FullView (n : ℕ) (Val : Type) where
  -- Initial local view containing only the process's input value.
  | init (v : Val)
  -- View after one synchronous round from prior view `self` and received list `recv`.
  | step (self : FullView n Val) (recv : List (Option (FullView n Val)))

/-- Round depth (number of elapsed synchronous rounds) of a full-information local view. -/
def FullView.depth {n : ℕ} {Val : Type} : FullView n Val → ℕ
  | .init _ => 0
  | .step self _ => self.depth + 1

/-- Look up the message received from process `j` in a round-receive list `recv`. -/
def getRecv {n : ℕ} {Val : Type}
    (recv : List (Option (FullView n Val))) (j : Fin n) : Option (FullView n Val) :=
  recv.getD j.val none

/-- Build the round-receive list for surviving process `i` from configuration `C` and schedule
`σ`. -/
def buildRecv {n : ℕ} {Val : Type}
    (C : Fin n → Option (FullView n Val)) (σ : OneRoundSched n) (i : Fin n) :
    List (Option (FullView n Val)) :=
  (List.finRange n).map fun j => if j ≠ i ∧ i ∈ σ j then C j else none

/-- Length of `buildRecv C σ i` is `n`. -/
@[simp]
theorem buildRecv_length {n : ℕ} {Val : Type}
    (C : Fin n → Option (FullView n Val)) (σ : OneRoundSched n) (i : Fin n) :
    (buildRecv C σ i).length = n := by
  simp [buildRecv]

/-- Indexing `buildRecv C σ i` at `j : Fin n` recovers `C j` iff `j ≠ i ∧ i ∈ σ j`. -/
@[simp]
theorem getRecv_buildRecv {n : ℕ} {Val : Type}
    (C : Fin n → Option (FullView n Val)) (σ : OneRoundSched n) (i j : Fin n) :
    getRecv (buildRecv C σ i) j = if j ≠ i ∧ i ∈ σ j then C j else none := by
  simp [getRecv, buildRecv, List.getD_eq_getElem?_getD]

/-- A full-information synchronous configuration on `n` processes: `some view` when process `i` is
active with view `view`, and `none` when process `i` has crashed. -/
abbrev SyncConfig (n : ℕ) (Val : Type) := Fin n → Option (FullView n Val)

/-- The initial full-information configuration corresponding to initial inputs `x`. -/
def initSyncCfg {n : ℕ} {Val : Type} (x : InitCfg n Val) : SyncConfig n Val :=
  fun i => some (.init (x i))

/-- The set of processes that are active (have not crashed) in configuration `C`. -/
def activeSet {n : ℕ} {Val : Type} (C : SyncConfig n Val) : Finset (Fin n) :=
  Finset.univ.filter fun i => (C i).isSome

/-- The set of active processes in `C` that crash during one-round schedule `σ`. -/
def OneRoundSched.crashesIn {n : ℕ} {Val : Type}
    (σ : OneRoundSched n) (C : SyncConfig n Val) : Finset (Fin n) :=
  Finset.univ.filter fun i => (C i).isSome ∧ σ i ≠ Finset.univ

/-- A one-round schedule `σ` is applicable to `C` if active processes include themselves and
inactive processes send nothing. -/
def OneRoundSched.Applicable {n : ℕ} {Val : Type}
    (σ : OneRoundSched n) (C : SyncConfig n Val) : Prop :=
  ∀ i : Fin n, ((C i).isSome → i ∈ σ i) ∧ ((C i).isNone → σ i = ∅)

/-- A one-round schedule `σ` is `Q`-only if processes outside `Q` send at most to themselves. -/
def OneRoundSched.QOnly {n : ℕ} (σ : OneRoundSched n) (Q : Finset (Fin n)) : Prop :=
  ∀ j : Fin n, j ∉ Q → σ j ⊆ {j}

/-- Advance configuration `C` by one synchronous round under schedule `σ`. -/
def stepConfig {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (σ : OneRoundSched n) : SyncConfig n Val :=
  fun i =>
    match C i with
    | none => none
    | some v =>
      if σ i = Finset.univ then some (.step v (buildRecv C σ i)) else none

/-- Execute a finite list of one-round schedules `σs` from configuration `C`. -/
def runSched {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) : List (OneRoundSched n) → SyncConfig n Val
  | [] => C
  | σ :: rest => runSched (stepConfig C σ) rest

/-- A multi-round schedule `σs` is valid from `C` with crash bound `u` per round. -/
def ValidSched {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (u : ℕ) : List (OneRoundSched n) → Prop
  | [] => True
  | σ :: rest => σ.Applicable C ∧ (σ.crashesIn C).card ≤ u ∧ ValidSched (stepConfig C σ) u rest

/-- A multi-round schedule `σs` is `Q`-only if every round in `σs` is `Q`-only. -/
def QOnlySched {n : ℕ} (Q : Finset (Fin n)) (σs : List (OneRoundSched n)) : Prop :=
  ∀ σ ∈ σs, σ.QOnly Q

/-- `runSched` on an empty schedule returns `C`. -/
@[simp]
theorem runSched_nil {n : ℕ} {Val : Type} (C : SyncConfig n Val) :
    runSched C [] = C := rfl

/-- `runSched` on `σ :: rest` steps by `σ` then runs `rest`. -/
@[simp]
theorem runSched_cons {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (σ : OneRoundSched n) (rest : List (OneRoundSched n)) :
    runSched C (σ :: rest) = runSched (stepConfig C σ) rest := rfl

/-- Executing concatenated schedules `s₁ ++ s₂` equals sequential execution. -/
theorem runSched_append {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (s₁ s₂ : List (OneRoundSched n)) :
    runSched C (s₁ ++ s₂) = runSched (runSched C s₁) s₂ := by
  induction s₁ generalizing C with
  | nil => rfl
  | cons σ rest ih => exact ih (stepConfig C σ)

/-- Validity of concatenated schedules splits into prefix and suffix validity. -/
theorem validSched_append {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {u : ℕ} {s₁ s₂ : List (OneRoundSched n)} :
    ValidSched C u (s₁ ++ s₂) ↔ ValidSched C u s₁ ∧ ValidSched (runSched C s₁) u s₂ := by
  induction s₁ generalizing C with
  | nil => simp [ValidSched, runSched]
  | cons σ rest ih =>
    simp only [List.cons_append, ValidSched, runSched_cons, ih]
    tauto

/-- Weakening the per-round crash bound preserves schedule validity. -/
theorem ValidSched.mono {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {u v : ℕ} {σs : List (OneRoundSched n)}
    (huv : u ≤ v) (h : ValidSched C u σs) : ValidSched C v σs := by
  induction σs generalizing C with
  | nil => trivial
  | cons σ rest ih => exact ⟨h.1, le_trans h.2.1 huv, ih h.2.2⟩

/-- `Q`-only predicate distributes over schedule concatenation. -/
theorem qOnlySched_append {n : ℕ} {Q : Finset (Fin n)} {s₁ s₂ : List (OneRoundSched n)} :
    QOnlySched Q (s₁ ++ s₂) ↔ QOnlySched Q s₁ ∧ QOnlySched Q s₂ := by
  simp only [QOnlySched, List.mem_append]
  exact ⟨fun h => ⟨fun σ hs => h σ (.inl hs), fun σ hs => h σ (.inr hs)⟩,
    fun ⟨h1, h2⟩ σ hs => hs.elim (h1 σ) (h2 σ)⟩

/-- Inactive processes remain `none` after `stepConfig`. -/
theorem stepConfig_none {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {σ : OneRoundSched n} {i : Fin n}
    (hi : C i = none) : stepConfig C σ i = none := by
  simp [stepConfig, hi]

/-- Inactive processes remain `none` after any multi-round schedule. -/
theorem runSched_none {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {σs : List (OneRoundSched n)} {i : Fin n}
    (hi : C i = none) : runSched C σs i = none := by
  induction σs generalizing C with
  | nil => exact hi
  | cons σ rest ih => exact ih (stepConfig_none hi)

/-- A process survives `stepConfig` iff it was active in `C` and sent to all `Finset.univ`. -/
theorem stepConfig_isSome_iff {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {σ : OneRoundSched n} {i : Fin n} :
    (stepConfig C σ i).isSome ↔ (C i).isSome ∧ σ i = Finset.univ := by
  cases hCi : C i with
  | none => simp [stepConfig, hCi]
  | some v => by_cases hσ : σ i = Finset.univ <;> simp [stepConfig, hCi, hσ]

/-- Active processes in `stepConfig C σ` equal `activeSet C \ σ.crashesIn C`. -/
theorem activeSet_stepConfig {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (σ : OneRoundSched n) :
    activeSet (stepConfig C σ) = activeSet C \ σ.crashesIn C := by
  ext i
  simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, OneRoundSched.crashesIn, stepConfig_isSome_iff]
  tauto

/-- `crashesIn` is a subset of `activeSet C`. -/
theorem crashesIn_subset_activeSet {n : ℕ} {Val : Type}
    (σ : OneRoundSched n) (C : SyncConfig n Val) :
    σ.crashesIn C ⊆ activeSet C := fun i hi => by
  simp only [OneRoundSched.crashesIn, activeSet, Finset.mem_filter, Finset.mem_univ,
    true_and] at hi ⊢
  exact hi.1

/-- Membership characterization for `activeSet C`. -/
theorem mem_activeSet_iff {n : ℕ} {Val : Type} {C : SyncConfig n Val} {i : Fin n} :
    i ∈ activeSet C ↔ (C i).isSome := by simp [activeSet]

/-- Active set is monotone non-increasing along a single round. -/
theorem activeSet_stepConfig_subset {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (σ : OneRoundSched n) :
    activeSet (stepConfig C σ) ⊆ activeSet C := by
  rw [activeSet_stepConfig]; exact Finset.sdiff_subset

/-- Active set is monotone non-increasing along any schedule. -/
theorem activeSet_runSched_subset {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (σs : List (OneRoundSched n)) :
    activeSet (runSched C σs) ⊆ activeSet C := by
  induction σs generalizing C with
  | nil => exact Finset.Subset.refl _
  | cons σ rest ih => exact Finset.Subset.trans (ih (stepConfig C σ)) (activeSet_stepConfig_subset C σ)

/-- Active count conservation: surviving plus crashing processes equal prior active processes. -/
theorem activeSet_card_add_crashesIn {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (σ : OneRoundSched n) :
    (activeSet (stepConfig C σ)).card + (σ.crashesIn C).card = (activeSet C).card := by
  rw [activeSet_stepConfig]
  exact Finset.card_sdiff_add_card_eq_card (crashesIn_subset_activeSet σ C)

/-- Lower bound on active count after `σs` under per-round crash bound `u`. -/
theorem activeSet_card_runSched_ge {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {u : ℕ} {σs : List (OneRoundSched n)}
    (hv : ValidSched C u σs) :
    (activeSet C).card ≤ (activeSet (runSched C σs)).card + u * σs.length := by
  induction σs generalizing C with
  | nil => simp
  | cons σ rest ih =>
    rcases hv with ⟨_, hc, hrest⟩
    have ih' := ih hrest
    have hcons := activeSet_card_add_crashesIn C σ
    simp only [runSched_cons, List.length_cons]
    nlinarith

/-- Active count of `initSyncCfg x` is `n`. -/
theorem activeSet_card_initSyncCfg {n : ℕ} {Val : Type} (x : InitCfg n Val) :
    (activeSet (initSyncCfg x)).card = n := by
  have : activeSet (initSyncCfg x) = Finset.univ := by ext i; simp [activeSet, initSyncCfg]
  rw [this, Finset.card_univ, Fintype.card_fin]

/-- Exact round depth invariant of every active process in `runSched (initSyncCfg x) σs`. -/
theorem depth_runSched_init {n : ℕ} {Val : Type}
    (x : InitCfg n Val) (σs : List (OneRoundSched n)) :
    ∀ i v, runSched (initSyncCfg x) σs i = some v → v.depth = σs.length := by
  suffices h : ∀ (d : ℕ) (C : SyncConfig n Val),
      (∀ i v, C i = some v → v.depth = d) →
      ∀ i v, runSched C σs i = some v → v.depth = d + σs.length by
    intro i v hv
    have := h 0 (initSyncCfg x) (fun j w hw => by
      simp only [initSyncCfg, Option.some.injEq] at hw; subst hw; rfl) i v hv
    simpa using this
  induction σs with
  | nil => intro d C hC i v hv; simpa using hC i v hv
  | cons σ rest ih =>
    intro d C hC i v hv
    have hstep : ∀ j w, stepConfig C σ j = some w → w.depth = d + 1 := by
      intro j w hw
      cases hCj : C j with
      | none => simp [stepConfig, hCj] at hw
      | some vj =>
        by_cases hσ : σ j = Finset.univ
        · simp only [stepConfig, hCj, hσ, ↓reduceIte, Option.some.injEq] at hw
          subst hw; simp [FullView.depth, hC j vj hCj]
        · simp [stepConfig, hCj, hσ] at hw
    have hres := ih (d + 1) (stepConfig C σ) hstep i v hv
    simp only [List.length_cons]; omega

/-- Local indistinguishability preservation over one round at process `i`. -/
theorem stepConfig_eq_of_indist {n : ℕ} {Val : Type}
    {C C' : SyncConfig n Val} {σ σ' : OneRoundSched n} {i : Fin n}
    (hCi : C i = C' i)
    (hSurv : σ i = Finset.univ ↔ σ' i = Finset.univ)
    (hRecv : ∀ j : Fin n, j ≠ i →
      ((if j ≠ i ∧ i ∈ σ j then C j else none) =
       (if j ≠ i ∧ i ∈ σ' j then C' j else none))) :
    stepConfig C σ i = stepConfig C' σ' i := by
  cases hC : C i with
  | none =>
    have hC' : C' i = none := hCi.symm.trans hC
    simp [stepConfig, hC, hC']
  | some v =>
    have hC' : C' i = some v := hCi.symm.trans hC
    by_cases hs : σ i = Finset.univ
    · have hs' : σ' i = Finset.univ := hSurv.mp hs
      simp only [stepConfig, hC, hC', hs, hs', ↓reduceIte, Option.some.injEq, buildRecv]
      congr 1
      apply List.map_congr_left
      intro j _
      by_cases hji : j = i
      · subst hji; simp
      · exact hRecv j hji
    · have hs' : σ' i ≠ Finset.univ := fun h => hs (hSurv.mpr h)
      simp [stepConfig, hC, hC', hs, hs']

/-- Multi-round `Q`-only indistinguishability across matching `Q`-only schedules. -/
theorem runSched_eq_of_QOnly {n : ℕ} {Val : Type}
    {Q : Finset (Fin n)} {C C' : SyncConfig n Val}
    (hCQ : ∀ q ∈ Q, C q = C' q)
    {σs σs' : List (OneRoundSched n)}
    (hlen : σs.length = σs'.length)
    (hQ : QOnlySched Q σs) (hQ' : QOnlySched Q σs')
    (hSame : List.Forall₂ (fun σ σ' => ∀ q ∈ Q, σ q = σ' q) σs σs') :
    ∀ q ∈ Q, runSched C σs q = runSched C' σs' q := by
  induction σs generalizing σs' C C' with
  | nil =>
    cases σs' with
    | nil => exact hCQ
    | cons _ _ => simp at hlen
  | cons σ rest ih =>
    cases σs' with
    | nil => simp at hlen
    | cons σ' rest' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.forall₂_cons] at hSame
      rcases hSame with ⟨hHead, hTail⟩
      have hQσ : σ.QOnly Q := hQ σ (by simp)
      have hQσ' : σ'.QOnly Q := hQ' σ' (by simp)
      apply ih _ hlen (fun s hs => hQ s (by simp [hs])) (fun s hs => hQ' s (by simp [hs])) hTail
      intro q hqQ
      apply stepConfig_eq_of_indist (hCQ q hqQ)
      · rw [hHead q hqQ]
      · intro j hji
        by_cases hjQ : j ∈ Q
        · rw [hHead j hjQ, hCQ j hjQ]
        · have h1 : q ∉ σ j := fun h => hji (Finset.mem_singleton.mp (hQσ j hjQ h)).symm
          have h2 : q ∉ σ' j := fun h => hji (Finset.mem_singleton.mp (hQσ' j hjQ h)).symm
          simp [h1, h2]

/-- Specialization of `runSched_eq_of_QOnly` for identical `Q`-only schedules. -/
theorem runSched_eq_of_QOnly_same {n : ℕ} {Val : Type}
    {Q : Finset (Fin n)} {C C' : SyncConfig n Val}
    (hCQ : ∀ q ∈ Q, C q = C' q)
    {σs : List (OneRoundSched n)} (hQ : QOnlySched Q σs) :
    ∀ q ∈ Q, runSched C σs q = runSched C' σs q := by
  apply runSched_eq_of_QOnly hCQ rfl hQ hQ
  clear hCQ hQ C C'
  induction σs with
  | nil => simp
  | cons σ rest ih => exact List.Forall₂.cons (fun _ _ => rfl) ih

/-- A `t`-round full-information algorithm decides an output value from `(proc, view)`. -/
structure FullInfoAlgo (n t : ℕ) (Val : Type) where
  -- Deterministic decision function at the end of round `t`.
  decide : Fin n → FullView n Val → Val

/-- An arbitrary deterministic `t`-round synchronous message-passing algorithm. -/
structure SyncAlgo (n t : ℕ) (State Msg Val : Type) where
  -- Initial local state from process ID and input value.
  init : Fin n → Val → State
  -- Outgoing message sent from process `i` to process `j` in round `r` given local state.
  send : ℕ → Fin n → State → Fin n → Msg
  -- Local state transition after receiving round-`r` messages.
  update : ℕ → Fin n → State → (Fin n → Option Msg) → State
  -- Final output value computed at the end of round `t`.
  out : Fin n → State → Val

mutual
  /-- Reconstruct the local state of a general `SyncAlgo` recursively from a `FullView`. -/
  def SyncAlgo.evalView {n t : ℕ} {State Msg Val : Type}
      (A : SyncAlgo n t State Msg Val) (i : Fin n) : FullView n Val → State
    | .init v => A.init i v
    | .step self recv =>
      A.update self.depth i (A.evalView i self)
        (fun j => A.evalRecvAt self.depth i 0 j.val recv)

  /-- Structurally recursive helper evaluating index `target` from a received list `recv`. -/
  def SyncAlgo.evalRecvAt {n t : ℕ} {State Msg Val : Type}
      (A : SyncAlgo n t State Msg Val) (r : ℕ) (i : Fin n) (idx target : ℕ) :
      List (Option (FullView n Val)) → Option Msg
    | [] => none
    | x :: xs =>
      if idx = target then
        match x with
        | none => none
        | some vj =>
          if h : idx < n then some (A.send r ⟨idx, h⟩ (A.evalView ⟨idx, h⟩ vj) i) else none
      else A.evalRecvAt r i (idx + 1) target xs
end

private theorem evalRecvAt_eq {n t : ℕ} {State Msg Val : Type}
    (A : SyncAlgo n t State Msg Val) (r : ℕ) (i : Fin n)
    (xs : List (Option (FullView n Val))) (idx : ℕ) (j : Fin n) (hij : idx ≤ j.val) :
    A.evalRecvAt r i idx j.val xs =
      match xs.getD (j.val - idx) none with
      | none => none
      | some vj => some (A.send r j (A.evalView j vj) i) := by
  induction xs generalizing idx with
  | nil => simp [SyncAlgo.evalRecvAt]
  | cons x xs ih =>
    rw [SyncAlgo.evalRecvAt.eq_def]
    by_cases hEq : idx = j.val
    · subst hEq
      simp only [↓reduceIte, Nat.sub_self, List.getD_cons_zero]
      cases x with
      | none => rfl
      | some vj =>
        simp only [j.isLt, ↓reduceDIte]
    · have hlt : idx < j.val := lt_of_le_of_ne hij hEq
      have hsub : j.val - idx = (j.val - (idx + 1)) + 1 := by omega
      simp only [hEq, ↓reduceIte, hsub, List.getD_cons_succ]
      exact ih (idx + 1) (by omega)

/-- Compile any general `SyncAlgo` into an equivalent `FullInfoAlgo`. -/
def SyncAlgo.toFullInfoAlgo {n t : ℕ} {State Msg Val : Type}
    (A : SyncAlgo n t State Msg Val) : FullInfoAlgo n t Val where
  decide i v := A.out i (A.evalView i v)

/-- Forward round-step for direct `SyncAlgo` execution. -/
def SyncAlgo.stepDirect {n t : ℕ} {State Msg Val : Type}
    (A : SyncAlgo n t State Msg Val) (r : ℕ)
    (C : Fin n → Option State) (σ : OneRoundSched n) : Fin n → Option State :=
  fun i =>
    match C i with
    | none => none
    | some st =>
      if σ i = Finset.univ then
        some (A.update r i st (fun j =>
          if j ≠ i ∧ i ∈ σ j then (C j).map fun stj => A.send r j stj i else none))
      else none

/-- Execute a schedule from round index `r` directly on `SyncAlgo` states. -/
def SyncAlgo.runDirectFrom {n t : ℕ} {State Msg Val : Type}
    (A : SyncAlgo n t State Msg Val) :
    ℕ → (Fin n → Option State) → List (OneRoundSched n) → Fin n → Option State
  | _, C, [] => C
  | r, C, σ :: rest => A.runDirectFrom (r + 1) (A.stepDirect r C σ) rest

/-- Equivalence theorem: `SyncAlgo.toFullInfoAlgo` matches direct execution on all schedules. -/
theorem SyncAlgo.toFullInfo_eq_direct {n t : ℕ} {State Msg Val : Type}
    (A : SyncAlgo n t State Msg Val) (x : InitCfg n Val) (σs : List (OneRoundSched n)) :
    ∀ i : Fin n,
      Option.map (A.evalView i) (runSched (initSyncCfg x) σs i) =
      A.runDirectFrom 0 (fun j => some (A.init j (x j))) σs i := by
  suffices h : ∀ (r : ℕ) (C : SyncConfig n Val) (S : Fin n → Option State),
      (∀ j, (∀ v, C j = some v → v.depth = r) ∧ Option.map (A.evalView j) (C j) = S j) →
      ∀ j, Option.map (A.evalView j) (runSched C σs j) = A.runDirectFrom r S σs j by
    exact h 0 (initSyncCfg x) (fun j => some (A.init j (x j))) fun j =>
      ⟨fun v hv => by simp only [initSyncCfg, Option.some.injEq] at hv; subst hv; rfl,
       by simp [initSyncCfg]; rfl⟩
  induction σs with
  | nil => intro r C S hCS j; exact (hCS j).2
  | cons σ rest ih =>
    intro r C S hCS j
    apply ih (r + 1) (stepConfig C σ) (A.stepDirect r S σ)
    intro k
    refine ⟨fun v hv => ?_, ?_⟩
    · cases hCk : C k with
      | none => simp [stepConfig, hCk] at hv
      | some vk =>
        by_cases hσ : σ k = Finset.univ
        · simp only [stepConfig, hCk, hσ, ↓reduceIte, Option.some.injEq] at hv
          subst hv; simp [FullView.depth, (hCS k).1 vk hCk]
        · simp [stepConfig, hCk, hσ] at hv
    · cases hCk : C k with
      | none =>
        have hSk : S k = none := by rw [← (hCS k).2, hCk]; rfl
        simp [stepConfig, SyncAlgo.stepDirect, hCk, hSk]
      | some vk =>
        have hSk : S k = some (A.evalView k vk) := by rw [← (hCS k).2, hCk]; rfl
        by_cases hσ : σ k = Finset.univ
        · simp only [stepConfig, SyncAlgo.stepDirect, hCk, hSk, hσ, ↓reduceIte,
            Option.map_some, Option.some.injEq]
          rw [SyncAlgo.evalView, (hCS k).1 vk hCk]
          congr 1
          funext m
          rw [evalRecvAt_eq A r k (buildRecv C σ k) 0 m (Nat.zero_le _), Nat.sub_zero]
          have hGet := getRecv_buildRecv C σ k m
          simp only [getRecv] at hGet
          rw [hGet]
          by_cases hm : m ≠ k ∧ k ∈ σ m
          · simp only [hm.1, hm.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            cases hCm : C m with
            | none =>
              have hSm : S m = none := by rw [← (hCS m).2, hCm]; rfl
              simp [hSm]
            | some vm =>
              have hSm : S m = some (A.evalView m vm) := by rw [← (hCS m).2, hCm]; rfl
              simp [hSm]
          · simp only [hm, ↓reduceIte]
        · simp [stepConfig, SyncAlgo.stepDirect, hCk, hSk, hσ]

/-- Outputs of a `FullInfoAlgo` in a configuration `C` as a `Finset`. -/
def outputSet {n t : ℕ} {Val : Type} [DecidableEq Val]
    (A : FullInfoAlgo n t Val) (C : SyncConfig n Val) : Finset Val :=
  Finset.univ.biUnion fun i =>
    match C i with
    | none => ∅
    | some v => {A.decide i v}

/-- Set of input values present in an initial configuration `x`. -/
def inputSet {n : ℕ} {Val : Type} [DecidableEq Val] (x : InitCfg n Val) : Finset Val :=
  Finset.univ.image x

/-- Validity for `k`-set agreement: every output in `C` is some process's initial input. -/
def SatisfiesValidity {n t : ℕ} {Val : Type} [DecidableEq Val]
    (A : FullInfoAlgo n t Val) (x : InitCfg n Val) (C : SyncConfig n Val) : Prop :=
  outputSet A C ⊆ inputSet x

/-- `k`-agreement: at most `k` distinct values are output in `C`. -/
def SatisfiesKAgreement {n t : ℕ} {Val : Type} [DecidableEq Val]
    (k : ℕ) (A : FullInfoAlgo n t Val) (C : SyncConfig n Val) : Prop :=
  (outputSet A C).card ≤ k

/-- A `t`-round full-information algorithm solves `k`-set agreement with at most `f` crashes per
round if validity and `k`-agreement hold on every valid `t`-round execution. -/
def SolvesKSetAgreement {n t f : ℕ} {Val : Type} [DecidableEq Val]
    (k : ℕ) (A : FullInfoAlgo n t Val) : Prop :=
  ∀ (x : InitCfg n Val) (σs : List (OneRoundSched n)),
    σs.length = t →
    ValidSched (initSyncCfg x) f σs →
    SatisfiesValidity A x (runSched (initSyncCfg x) σs) ∧
    SatisfiesKAgreement k A (runSched (initSyncCfg x) σs)

/-! ## Section 2: The FloodMin Algorithm (Section 3, Lemmas 1–2, and Sharpness) -/

mutual
  /-- Smallest input value seen by a process in its full-information view `v` (`adopt(C, p_i)`). -/
  def FullView.adopt {n k : ℕ} : FullView n (Fin (k + 1)) → Fin (k + 1)
    | .init v => v
    | .step self recv => adoptList self.adopt recv

  /-- Helper taking the minimum of `b` and all `some v` elements' adopted values in `recv`. -/
  def adoptList {n k : ℕ} (b : Fin (k + 1)) :
      List (Option (FullView n (Fin (k + 1)))) → Fin (k + 1)
    | [] => b
    | none :: xs => adoptList b xs
    | some v :: xs => adoptList (min b v.adopt) xs
end

private theorem adoptList_le_base {n k : ℕ} (b : Fin (k + 1))
    (xs : List (Option (FullView n (Fin (k + 1))))) :
    adoptList b xs ≤ b := by
  induction xs generalizing b with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih b
    | some v => exact le_trans (ih (min b v.adopt)) (min_le_left b v.adopt)

private theorem adoptList_le_mem {n k : ℕ} (b : Fin (k + 1))
    {xs : List (Option (FullView n (Fin (k + 1))))} {v : FullView n (Fin (k + 1))}
    (hv : some v ∈ xs) : adoptList b xs ≤ v.adopt := by
  induction xs generalizing b with
  | nil => cases hv
  | cons x xs ih =>
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact le_trans (adoptList_le_base (min b v.adopt) xs) (min_le_right b v.adopt)
    · cases x with
      | none => exact ih b hv
      | some w => exact ih (min b w.adopt) hv

private theorem adoptList_mem {n k : ℕ} (b : Fin (k + 1))
    (xs : List (Option (FullView n (Fin (k + 1))))) :
    adoptList b xs = b ∨ ∃ v, some v ∈ xs ∧ adoptList b xs = v.adopt := by
  induction xs generalizing b with
  | nil => exact .inl rfl
  | cons x xs ih =>
    cases x with
    | none =>
      rcases ih b with h | ⟨v, hv, heq⟩
      · exact .inl h
      · exact .inr ⟨v, by simp [hv], heq⟩
    | some w =>
      rcases ih (min b w.adopt) with h | ⟨v, hv, heq⟩
      · rw [adoptList, h]
        rcases le_total b w.adopt with hbw | hwb
        · exact .inl (min_eq_left hbw)
        · exact .inr ⟨w, by simp, min_eq_right hwb⟩
      · exact .inr ⟨v, by simp [hv], heq⟩

/-- Set of values adopted by active processes in configuration `C` (`adopt(C)`). -/
def adoptSet {n k : ℕ} (C : SyncConfig n (Fin (k + 1))) : Finset (Fin (k + 1)) :=
  Finset.univ.biUnion fun i =>
    match C i with
    | none => ∅
    | some v => {v.adopt}

/-- The `FloodMin` full-information algorithm: at round `t`, each active process outputs its
adopted value. -/
def floodMinAlgo (n t k : ℕ) : FullInfoAlgo n t (Fin (k + 1)) where
  decide _ v := v.adopt

/-- A process's newly adopted value after a round is at most its previously adopted value. -/
theorem adopt_stepConfig_le_self {n k : ℕ}
    {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n} {i : Fin n}
    {vi vi' : FullView n (Fin (k + 1))}
    (hCi : C i = some vi) (hStep : stepConfig C σ i = some vi') :
    vi'.adopt ≤ vi.adopt := by
  by_cases hσ : σ i = Finset.univ
  · simp only [stepConfig, hCi, hσ, ↓reduceIte, Option.some.injEq] at hStep
    subst hStep; exact adoptList_le_base vi.adopt _
  · simp [stepConfig, hCi, hσ] at hStep

/-- A process's newly adopted value after a round is at most any sender `j`'s adopted value. -/
theorem adopt_stepConfig_le_sender {n k : ℕ}
    {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n} {i j : Fin n}
    {vi vj vi' : FullView n (Fin (k + 1))}
    (hCi : C i = some vi) (hCj : C j = some vj)
    (hStep : stepConfig C σ i = some vi') (hSend : i ∈ σ j) :
    vi'.adopt ≤ vj.adopt := by
  by_cases hji : j = i
  · subst hji; rw [hCi] at hCj; injection hCj with heq; subst heq
    exact adopt_stepConfig_le_self hCi hStep
  · by_cases hσ : σ i = Finset.univ
    · simp only [stepConfig, hCi, hσ, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      apply adoptList_le_mem
      simp only [buildRecv, List.mem_map, List.mem_finRange]
      exact ⟨j, trivial, by simp [hji, hSend, hCj]⟩
    · simp [stepConfig, hCi, hσ] at hStep

private theorem adopt_stepConfig_mem_src {n k : ℕ}
    {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n} {i : Fin n}
    {vi vi' : FullView n (Fin (k + 1))}
    (hCi : C i = some vi) (hStep : stepConfig C σ i = some vi') :
    vi'.adopt = vi.adopt ∨
      ∃ j vj, C j = some vj ∧ i ∈ σ j ∧ vj.adopt = vi'.adopt := by
  by_cases hσ : σ i = Finset.univ
  · simp only [stepConfig, hCi, hσ, ↓reduceIte, Option.some.injEq] at hStep
    subst hStep
    rcases adoptList_mem vi.adopt (buildRecv C σ i) with hbase | ⟨w, hw, heq⟩
    · exact .inl hbase
    · simp only [buildRecv, List.mem_map, List.mem_finRange] at hw
      rcases hw with ⟨j, _, hj⟩
      by_cases hrecv : j ≠ i ∧ i ∈ σ j
      · simp only [hrecv.1, hrecv.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hj
        exact .inr ⟨j, w, hj, hrecv.2, heq.symm⟩
      · simp only [hrecv, ↓reduceIte] at hj
        cases hj
  · simp [stepConfig, hCi, hσ] at hStep

/-- Any value adopted by `i` in `stepConfig C σ` belongs to `adoptSet C`. -/
theorem adopt_stepConfig_mem {n k : ℕ}
    {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n} {i : Fin n}
    {vi' : FullView n (Fin (k + 1))}
    (hStep : stepConfig C σ i = some vi') :
    vi'.adopt ∈ adoptSet C := by
  cases hCi : C i with
  | none => simp [stepConfig, hCi] at hStep
  | some vi =>
    rcases adopt_stepConfig_mem_src hCi hStep with heq | ⟨j, vj, hCj, _, heq⟩
    · rw [heq]; simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, by simp [hCi]⟩
    · rw [← heq]; simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, by simp [hCj]⟩

/-- **Lemma 1 (`FloodMin` monotonicity):** `adopt(stepConfig C σ) ⊆ adopt(C)`. -/
theorem lemma1_adoptSet_subset {n k : ℕ}
    (C : SyncConfig n (Fin (k + 1))) (σ : OneRoundSched n) :
    adoptSet (stepConfig C σ) ⊆ adoptSet C := by
  intro m hm
  simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
  rcases hm with ⟨i, hi⟩
  cases hStep : stepConfig C σ i with
  | none => simp [hStep] at hi
  | some vi' =>
    rw [hStep, Finset.mem_singleton] at hi; subst hi
    exact adopt_stepConfig_mem hStep

/-- Multi-round version of Lemma 1: `adopt(runSched C σs) ⊆ adopt(C)`. -/
theorem adoptSet_runSched_subset {n k : ℕ}
    (C : SyncConfig n (Fin (k + 1))) (σs : List (OneRoundSched n)) :
    adoptSet (runSched C σs) ⊆ adoptSet C := by
  induction σs generalizing C with
  | nil => exact Finset.Subset.refl _
  | cons σ rest ih => exact Finset.Subset.trans (ih (stepConfig C σ)) (lemma1_adoptSet_subset C σ)

/-- **Lemma 2 (`FloodMin` crash-bounded value drop):** If strictly fewer than `d` active
processes of `C` crash during `σ`, then `#adopt(stepConfig C σ) ≤ d`. -/
theorem lemma2_adoptSet_card_le {n k d : ℕ}
    (C : SyncConfig n (Fin (k + 1))) (σ : OneRoundSched n)
    (hc : (σ.crashesIn C).card < d) :
    (adoptSet (stepConfig C σ)).card ≤ d := by
  by_cases hEmpty : (activeSet (stepConfig C σ)).Nonempty
  · let f : Fin n → Fin (k + 1) := fun j =>
      match C j with
      | some v => v.adopt
      | none => ⟨0, Nat.succ_pos k⟩
    obtain ⟨p0, hp0_mem, hp0_min⟩ := Finset.exists_min_image (activeSet (stepConfig C σ)) f hEmpty
    have hp0_step : (stepConfig C σ p0).isSome := by simpa [activeSet] using hp0_mem
    have hp0_σ : σ p0 = Finset.univ := (stepConfig_isSome_iff.mp hp0_step).2
    obtain ⟨vp0, hCp0⟩ := Option.isSome_iff_exists.mp (stepConfig_isSome_iff.mp hp0_step).1
    let crashVals : Finset (Fin (k + 1)) := (σ.crashesIn C).image f
    have hSub : adoptSet (stepConfig C σ) ⊆ insert (f p0) crashVals := by
      intro m hm
      simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
      rcases hm with ⟨q, hq⟩
      cases hStepQ : stepConfig C σ q with
      | none => simp [hStepQ] at hq
      | some vq' =>
        rw [hStepQ, Finset.mem_singleton] at hq; subst hq
        obtain ⟨vq, hCq⟩ := Option.isSome_iff_exists.mp
          (stepConfig_isSome_iff.mp (by rw [hStepQ]; rfl)).1
        have hle_p0 : vq'.adopt ≤ vp0.adopt :=
          adopt_stepConfig_le_sender hCq hCp0 hStepQ (by rw [hp0_σ]; exact Finset.mem_univ q)
        by_cases hEq : vq'.adopt = vp0.adopt
        · have hEq' : vq'.adopt = f p0 := by simp [f, hCp0, hEq]
          rw [hEq']; exact Finset.mem_insert_self (f p0) crashVals
        · have hlt : vq'.adopt < vp0.adopt := lt_of_le_of_ne hle_p0 hEq
          rcases adopt_stepConfig_mem_src hCq hStepQ with hself | ⟨c, vc, hCc, _, hcvq⟩
          · have hmin := hp0_min q (by simp [activeSet, hStepQ])
            simp only [f, hCp0, hCq] at hmin
            rw [← hself] at hmin
            exact absurd hlt (not_lt_of_ge hmin)
          · apply Finset.mem_insert_of_mem
            rw [Finset.mem_image]
            refine ⟨c, ?_, by simp [f, hCc, hcvq]⟩
            simp only [OneRoundSched.crashesIn, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by simp [hCc], fun hcUniv => ?_⟩
            have hc_surv : c ∈ activeSet (stepConfig C σ) := by
              simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and,
                stepConfig_isSome_iff]
              exact ⟨by simp [hCc], hcUniv⟩
            have hmin := hp0_min c hc_surv
            simp only [f, hCp0, hCc, hcvq] at hmin
            exact absurd hlt (not_lt_of_ge hmin)
    have hCrash : (insert (f p0) crashVals).card ≤ 1 + (σ.crashesIn C).card := by
      calc (insert (f p0) crashVals).card
          ≤ crashVals.card + 1 := Finset.card_insert_le _ _
        _ ≤ (σ.crashesIn C).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = 1 + (σ.crashesIn C).card := Nat.add_comm _ _
    exact le_trans (Finset.card_le_card hSub) (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hAdEmpty : adoptSet (stepConfig C σ) = ∅ := by
      ext m
      simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_exists]
      intro i
      cases hst : stepConfig C σ i with
      | none => simp
      | some _ =>
        have hmem : i ∈ activeSet (stepConfig C σ) := by simp [activeSet, hst]
        rw [hEmpty] at hmem; exact False.elim (Finset.notMem_empty i hmem)
    rw [hAdEmpty, Finset.card_empty]; exact Nat.zero_le d

/-- `outputSet` of `FloodMin` equals `adoptSet`. -/
theorem floodMin_outputSet_eq_adoptSet {n t k : ℕ} (C : SyncConfig n (Fin (k + 1))) :
    outputSet (floodMinAlgo n t k) C = adoptSet C := by
  ext m
  simp only [outputSet, adoptSet, floodMinAlgo, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩; cases h : C i <;> simp_all
  · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩; cases h : C i <;> simp_all

/-- `adoptSet` of `initSyncCfg x` equals `inputSet x`. -/
theorem adoptSet_initSyncCfg {n k : ℕ} (x : InitCfg n (Fin (k + 1))) :
    adoptSet (initSyncCfg x) = inputSet x := by
  ext m
  simp only [adoptSet, initSyncCfg, inputSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_singleton, FullView.adopt, Finset.mem_image]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

/-- Number of adopted values is at most the number of active processes. -/
theorem adoptSet_card_le_activeSet {n k : ℕ} (C : SyncConfig n (Fin (k + 1))) :
    (adoptSet C).card ≤ (activeSet C).card := by
  let f : Fin n → Fin (k + 1) := fun i =>
    match C i with
    | some v => v.adopt
    | none => ⟨0, Nat.succ_pos k⟩
  have hSub : adoptSet C ⊆ (activeSet C).image f := by
    intro m hm
    simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
    rcases hm with ⟨i, hi⟩
    cases hCi : C i with
    | none => simp [hCi] at hi
    | some v =>
      rw [hCi, Finset.mem_singleton] at hi
      rw [Finset.mem_image]
      exact ⟨i, by simp [activeSet, hCi], by simp [f, hCi, hi]⟩
  exact le_trans (Finset.card_le_card hSub) Finset.card_image_le

/-- **`FloodMin` Correctness (Section 3):** For `n ≤ k * (t + 1)` and `k ≥ 1`, `FloodMin` solves
`k`-set agreement in `t` rounds when at most `k` processes crash each round. -/
theorem floodMin_solves_kSetAgreement (n t k : ℕ) (_hk : 1 ≤ k) (hn : n ≤ k * (t + 1)) :
    SolvesKSetAgreement (f := k) (Val := Fin (k + 1)) k (floodMinAlgo n t k) := by
  intro x σs hlen hv
  constructor
  · rw [SatisfiesValidity, floodMin_outputSet_eq_adoptSet, ← adoptSet_initSyncCfg x]
    exact adoptSet_runSched_subset (initSyncCfg x) σs
  · rw [SatisfiesKAgreement, floodMin_outputSet_eq_adoptSet]
    suffices hGen : ∀ (C : SyncConfig n (Fin (k + 1))) (rs : List (OneRoundSched n)),
        ValidSched C k rs →
        (activeSet C).card ≤ k * (rs.length + 1) →
        (adoptSet (runSched C rs)).card ≤ k by
      apply hGen (initSyncCfg x) σs hv
      rw [activeSet_card_initSyncCfg, hlen]; exact hn
    intro C rs hrs hCard
    induction rs generalizing C with
    | nil =>
      simp only [runSched_nil, List.length_nil, Nat.zero_add, mul_one] at hCard ⊢
      exact le_trans (adoptSet_card_le_activeSet C) hCard
    | cons σ rest ih =>
      rcases hrs with ⟨_, hc, hrest⟩
      by_cases hlt : (σ.crashesIn C).card < k
      · exact le_trans (Finset.card_le_card (adoptSet_runSched_subset (stepConfig C σ) rest))
          (lemma2_adoptSet_card_le C σ hlt)
      · have hge : k ≤ (σ.crashesIn C).card := not_lt.mp hlt
        apply ih (stepConfig C σ) hrest
        have hcons := activeSet_card_add_crashesIn C σ
        simp only [List.length_cons] at hCard
        have hMul : k * (rest.length + 1 + 1) = k * (rest.length + 1) + k := by ring
        omega

/-- Initial configuration for the `FloodMin` sharpness counterexample at `n = k * (t + 1) + 1`. -/
def floodMinCeInit (t k : ℕ) : InitCfg (k * (t + 1) + 1) (Fin (k + 1)) :=
  fun i =>
    if _ : i.val ≤ k * t then
      ⟨k, Nat.lt_succ_self k⟩
    else
      ⟨k * (t + 1) - i.val, by
        have hmul : k * (t + 1) = k * t + k := by ring
        have := i.isLt
        omega⟩

/-- One-round schedule at step `r` (`0 ≤ r < t`) in the `FloodMin` sharpness counterexample. -/
def floodMinCeRound (t k r : ℕ) : OneRoundSched (k * (t + 1) + 1) :=
  fun i =>
    if i.val ≤ k * (t - r) then
      Finset.univ
    else if i.val ≤ k * (t + 1 - r) then
      {i, ⟨i.val - k, by omega⟩}
    else
      ∅

/-- Full `t`-round schedule list for the `FloodMin` sharpness counterexample. -/
def floodMinCeSched (t k : ℕ) : List (OneRoundSched (k * (t + 1) + 1)) :=
  (List.range t).map (floodMinCeRound t k)

private def FloodMinCeInv (t k r : ℕ)
    (C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1))) : Prop :=
  ∀ i : Fin (k * (t + 1) + 1),
    (i.val ≤ k * (t - r) →
      ∃ v, C i = some v ∧ v.adopt = ⟨k, Nat.lt_succ_self k⟩) ∧
    (∀ h : k * (t - r) < i.val ∧ i.val ≤ k * (t + 1 - r),
      ∃ v, C i = some v ∧ v.adopt = ⟨k * (t + 1 - r) - i.val, by
        have h1 : k * (t - r) < i.val := h.1
        have h2 : i.val ≤ k * (t + 1 - r) := h.2
        have hle : k * (t + 1 - r) ≤ k * (t - r) + k := by
          calc k * (t + 1 - r) ≤ k * ((t - r) + 1) := Nat.mul_le_mul_left k (by omega)
            _ = k * (t - r) + k := by rw [mul_add, mul_one]
        omega⟩) ∧
    (k * (t + 1 - r) < i.val → C i = none)

private theorem floodMinCe_step {t k r : ℕ} (hk : 1 ≤ k) (hr : r + 1 ≤ t)
    {C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1))} (hC : FloodMinCeInv t k r C) :
    let σ := floodMinCeRound t k r
    σ.Applicable C ∧ (σ.crashesIn C).card ≤ k ∧ FloodMinCeInv t k (r + 1) (stepConfig C σ) := by
  let n := k * (t + 1) + 1
  let σ := floodMinCeRound t k r
  have hSub1 : k * (t - (r + 1)) + k = k * (t - r) := by
    have : t - r = t - (r + 1) + 1 := by omega
    rw [this, mul_add, mul_one]
  have hSub2 : k * (t + 1 - (r + 1)) = k * (t - r) := by
    have : t + 1 - (r + 1) = t - r := by omega
    rw [this]
  have hSub3 : k * (t - r) + k = k * (t + 1 - r) := by
    have : t + 1 - r = t - r + 1 := by omega
    rw [this, mul_add, mul_one]
  have hLeN : k * (t + 1 - r) ≤ k * (t + 1) := Nat.mul_le_mul_left k (by omega)
  have hApp : σ.Applicable C := by
    intro i
    constructor
    · intro hi
      by_cases h1 : i.val ≤ k * (t - r)
      · simp [σ, floodMinCeRound, h1]
      · by_cases h2 : i.val ≤ k * (t + 1 - r)
        · simp [σ, floodMinCeRound, h1, h2]
        · have hc := (hC i).2.2 (by omega)
          simp [hc] at hi
    · intro hi
      have hc1 : ¬ (i.val ≤ k * (t - r)) := fun hle => by
        rcases (hC i).1 hle with ⟨v, hv, _⟩; simp [hv] at hi
      have hc2 : ¬ (i.val ≤ k * (t + 1 - r)) := fun hle => by
        rcases (hC i).2.1 ⟨by omega, hle⟩ with ⟨v, hv, _⟩; simp [hv] at hi
      simp [σ, floodMinCeRound, hc1, hc2]
  have hCrashSub : σ.crashesIn C ⊆ Finset.univ.filter
      fun i : Fin n => k * (t - r) < i.val ∧ i.val ≤ k * (t + 1 - r) := by
    intro i hi
    simp only [OneRoundSched.crashesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨his, hne⟩
    have h1 : ¬ (i.val ≤ k * (t - r)) := fun hle => hne (by simp [σ, floodMinCeRound, hle])
    have h2 : i.val ≤ k * (t + 1 - r) := by
      by_contra hgt; have hc := (hC i).2.2 (by omega); simp [hc] at his
    exact ⟨by omega, h2⟩
  have hCrashCard : (σ.crashesIn C).card ≤ k := by
    apply le_trans (Finset.card_le_card hCrashSub)
    let f : Fin k → Fin n := fun j => ⟨k * (t - r) + 1 + j.val, by omega⟩
    have hSubImg : (Finset.univ.filter fun i : Fin n =>
        k * (t - r) < i.val ∧ i.val ≤ k * (t + 1 - r)) ⊆ Finset.univ.image f := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hi ⊢
      exact ⟨⟨i.val - (k * (t - r) + 1), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    exact le_trans (Finset.card_le_card hSubImg) (le_trans Finset.card_image_le (by simp))
  refine ⟨hApp, hCrashCard, fun i => ?_⟩
  refine ⟨fun hi => ?_, fun ⟨h1, h2⟩ => ?_, fun hi => ?_⟩
  · have hi' : i.val ≤ k * (t - r) := by omega
    rcases (hC i).1 hi' with ⟨vi, hCi, hAd⟩
    have hσi : σ i = Finset.univ := by simp [σ, floodMinCeRound, hi']
    have hStep : stepConfig C σ i = some (.step vi (buildRecv C σ i)) := by
      simp [stepConfig, hCi, hσi]
    refine ⟨_, hStep, le_antisymm ?_ ?_⟩
    · exact le_trans (adopt_stepConfig_le_self hCi hStep) (by simp [hAd])
    · by_contra hlt
      have hlt' : (FullView.step vi (buildRecv C σ i)).adopt < ⟨k, Nat.lt_succ_self k⟩ :=
        not_le.mp hlt
      rcases adopt_stepConfig_mem_src hCi hStep with hself | ⟨j, vj, hCj, hjSend, hjAd⟩
      · rw [hself, hAd] at hlt'; exact Nat.lt_irrefl k hlt'
      · by_cases hj1 : j.val ≤ k * (t - r)
        · rcases (hC j).1 hj1 with ⟨vj', hCj', hAdj'⟩
          rw [hCj] at hCj'; injection hCj' with heq; subst heq
          rw [← hjAd, hAdj'] at hlt'; exact Nat.lt_irrefl k hlt'
        · by_cases hj2 : j.val ≤ k * (t + 1 - r)
          · have hσj : σ j = {j, ⟨j.val - k, by omega⟩} := by
              simp [σ, floodMinCeRound, hj1, hj2]
            rw [hσj, Finset.mem_insert, Finset.mem_singleton] at hjSend
            rcases hjSend with hEq | him
            · have hval := congrArg Fin.val hEq
              rcases (hC j).2.1 ⟨by omega, hj2⟩ with ⟨vj', hCj', hAdj'⟩
              rw [hCj] at hCj'; injection hCj' with heq; subst heq
              rw [← hjAd, hAdj'] at hlt'
              simp only [Fin.lt_def] at hlt'
              omega
            · have hval := congrArg Fin.val him; dsimp at hval; omega
          · have hc := (hC j).2.2 (by omega); simp [hc] at hCj
  · have hi' : i.val ≤ k * (t - r) := by omega
    rcases (hC i).1 hi' with ⟨vi, hCi, hAd⟩
    have hσi : σ i = Finset.univ := by simp [σ, floodMinCeRound, hi']
    have hStep : stepConfig C σ i = some (.step vi (buildRecv C σ i)) := by
      simp [stepConfig, hCi, hσi]
    let src : Fin n := ⟨i.val + k, by omega⟩
    have hsrc1 : ¬ (src.val ≤ k * (t - r)) := by dsimp [src]; omega
    have hsrc2 : src.val ≤ k * (t + 1 - r) := by dsimp [src]; omega
    rcases (hC src).2.1 ⟨by dsimp [src]; omega, hsrc2⟩ with ⟨vsrc, hCsrc, hAdSrc⟩
    have hSendSrc : i ∈ σ src := by
      simp only [σ, floodMinCeRound, hsrc1, hsrc2, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton]
      right; exact Fin.ext (by dsimp [src]; omega)
    have hle : (FullView.step vi (buildRecv C σ i)).adopt ≤
        ⟨k * (t + 1 - (r + 1)) - i.val, by omega⟩ := by
      have h1' := adopt_stepConfig_le_sender hCi hCsrc hStep hSendSrc
      rw [hAdSrc] at h1'
      exact le_trans h1' (Fin.le_def.mpr (by dsimp [src]; omega))
    refine ⟨_, hStep, le_antisymm hle ?_⟩
    by_contra hlt
    have hlt' : (FullView.step vi (buildRecv C σ i)).adopt <
        ⟨k * (t + 1 - (r + 1)) - i.val, by omega⟩ := not_le.mp hlt
    rcases adopt_stepConfig_mem_src hCi hStep with hself | ⟨j, vj, hCj, hjSend, hjAd⟩
    · rw [hself, hAd] at hlt'; simp only [Fin.lt_def] at hlt'; omega
    · by_cases hj1 : j.val ≤ k * (t - r)
      · rcases (hC j).1 hj1 with ⟨vj', hCj', hAdj'⟩
        rw [hCj] at hCj'; injection hCj' with heq; subst heq
        rw [← hjAd, hAdj'] at hlt'; simp only [Fin.lt_def] at hlt'; omega
      · by_cases hj2 : j.val ≤ k * (t + 1 - r)
        · have hσj : σ j = {j, ⟨j.val - k, by omega⟩} := by
            simp [σ, floodMinCeRound, hj1, hj2]
          rw [hσj, Finset.mem_insert, Finset.mem_singleton] at hjSend
          rcases (hC j).2.1 ⟨by omega, hj2⟩ with ⟨vj', hCj', hAdj'⟩
          rw [hCj] at hCj'; injection hCj' with heq; subst heq
          rcases hjSend with rfl | him
          · rw [← hjAd, hAdj'] at hlt'; simp only [Fin.lt_def] at hlt'; omega
          · have hval := congrArg Fin.val him; dsimp at hval
            rw [← hjAd, hAdj'] at hlt'; simp only [Fin.lt_def] at hlt'; omega
        · have hc := (hC j).2.2 (by omega); simp [hc] at hCj
  · by_cases hiPre : k * (t + 1 - r) < i.val
    · exact stepConfig_none ((hC i).2.2 hiPre)
    · have hi1 : ¬ (i.val ≤ k * (t - r)) := by omega
      have hi2 : i.val ≤ k * (t + 1 - r) := by omega
      have hne : σ i ≠ Finset.univ := by
        simp only [σ, floodMinCeRound, hi1, hi2, ↓reduceIte]
        intro hUniv
        have hZero : (⟨0, Nat.succ_pos _⟩ : Fin n) ∈
            ({i, ⟨i.val - k, by omega⟩} : Finset (Fin n)) := by
          rw [hUniv]; exact Finset.mem_univ _
        rw [Finset.mem_insert, Finset.mem_singleton] at hZero
        rcases hZero with hZ | hZ <;> (have := congrArg Fin.val hZ; dsimp at this; omega)
      cases hCi : C i with
      | none => simp [stepConfig, hCi]
      | some _ => simp [stepConfig, hCi]; intro hU; exact absurd hU hne

/-- **Sharpness of `FloodMin` (Section 3):** When `n = k * (t + 1) + 1` (`k ≥ 1`), there is a
valid `t`-round execution (`≤ k` crashes per round) in which `FloodMin` outputs all `k + 1`
values, violating `k`-agreement. -/
theorem floodMin_sharpness_ce (t k : ℕ) (hk : 1 ≤ k) :
    let n := k * (t + 1) + 1
    (floodMinCeSched t k).length = t ∧
    ValidSched (initSyncCfg (floodMinCeInit t k)) k (floodMinCeSched t k) ∧
    (outputSet (floodMinAlgo n t k)
      (runSched (initSyncCfg (floodMinCeInit t k)) (floodMinCeSched t k))).card = k + 1 := by
  dsimp only
  let n := k * (t + 1) + 1
  have hInv : ∀ (r : ℕ), r ≤ t →
      ValidSched (initSyncCfg (floodMinCeInit t k)) k
        ((List.range r).map (floodMinCeRound t k)) ∧
      FloodMinCeInv t k r (runSched (initSyncCfg (floodMinCeInit t k))
        ((List.range r).map (floodMinCeRound t k))) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨trivial, fun i => ?_⟩
      simp only [List.range_zero, List.map_nil, runSched_nil, Nat.sub_zero]
      have hmul : k * (t + 1) = k * t + k := by ring
      have := i.isLt
      refine ⟨fun hi => ⟨.init (floodMinCeInit t k i), rfl,
          by simp [floodMinCeInit, hi, FullView.adopt]⟩,
        fun ⟨h1, _⟩ => ⟨.init (floodMinCeInit t k i), rfl,
          by simp [floodMinCeInit, show ¬ (i.val ≤ k * t) from by omega, FullView.adopt]⟩,
        fun h => by omega⟩
    | succ r ih =>
      rcases ih (Nat.le_of_succ_le hr) with ⟨hValPre, hInvPre⟩
      rw [List.range_succ, List.map_append, List.map_singleton, validSched_append, runSched_append]
      rcases floodMinCe_step hk hr hInvPre with ⟨hApp, hCrash, hInvNext⟩
      exact ⟨⟨hValPre, hApp, hCrash, trivial⟩, hInvNext⟩
  rcases hInv t le_rfl with ⟨hVal, hEnd⟩
  refine ⟨by simp [floodMinCeSched], hVal, ?_⟩
  have hEqUniv : outputSet (floodMinAlgo n t k)
      (runSched (initSyncCfg (floodMinCeInit t k)) (floodMinCeSched t k)) = Finset.univ := by
    ext m
    simp only [Finset.mem_univ, iff_true, floodMin_outputSet_eq_adoptSet, adoptSet,
      Finset.mem_biUnion, true_and, floodMinCeSched]
    by_cases hmk : m.val = k
    · refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
      rcases (hEnd ⟨0, Nat.succ_pos _⟩).1 (by simp) with ⟨v, hv, had⟩
      rw [hv, Finset.mem_singleton, had]; exact Fin.ext (by dsimp; omega)
    · have hmlt : m.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt) hmk
      have hmle : k ≤ k * (t + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos t)
      have hkt0 : k * (t - t) = 0 := by simp
      have hkt10 : k * (t + 1 - t) = k := by simp
      let idx : Fin n := ⟨k - m.val, by omega⟩
      refine ⟨idx, ?_⟩
      rcases (hEnd idx).2.1 ⟨by dsimp [idx]; omega, by dsimp [idx]; omega⟩ with ⟨v, hv, had⟩
      rw [hv, Finset.mem_singleton, had]; exact Fin.ext (by dsimp [idx]; omega)
  rw [hEqUniv, Finset.card_univ, Fintype.card_fin]

/-! ## Section 3: Special One-Round Schedules for Section 5 (`α`, `β`, `β(< m)`, `γ*`) -/

/-- `α(C, Q)`: processes in `Q` broadcast to `Finset.univ`, all other active processes crash
without sending (`{i}`), and crashed processes send `∅`. -/
def schedAlpha {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (Q : Finset (Fin n)) : OneRoundSched n :=
  fun i => if (C i).isSome then (if i ∈ Q then Finset.univ else {i}) else ∅

/-- `β(C, Q, m)`: processes in `Q` with adopted value `≠ m` broadcast to `Finset.univ`, while
other active processes crash without sending (`{i}`). -/
def schedBetaEq {n k : ℕ}
    (C : SyncConfig n (Fin (k + 1))) (Q : Finset (Fin n))
    (m : Fin (k + 1)) : OneRoundSched n :=
  fun i =>
    match C i with
    | none => ∅
    | some v => if i ∈ Q ∧ v.adopt ≠ m then Finset.univ else {i}

/-- `β(C, Q, < m)`: processes in `Q` with adopted value `≥ m` broadcast to `Finset.univ`, while
other active processes crash without sending (`{i}`). -/
def schedBetaLt {n k : ℕ}
    (C : SyncConfig n (Fin (k + 1))) (Q : Finset (Fin n))
    (m : Fin (k + 1)) : OneRoundSched n :=
  fun i =>
    match C i with
    | none => ∅
    | some v => if i ∈ Q ∧ m ≤ v.adopt then Finset.univ else {i}

/-- Failure-free one-round schedule from `C`: every active process broadcasts to `Finset.univ`. -/
def schedFailFree {n : ℕ} {Val : Type} (C : SyncConfig n Val) : OneRoundSched n :=
  schedAlpha C (activeSet C)

/-- Extend a one-round schedule `γ` from `C` with `d` failure-free rounds (`γ*` from Section 5). -/
def extendFailFree {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (γ : OneRoundSched n) : ℕ → List (OneRoundSched n)
  | 0 => []
  | d + 1 => γ :: List.replicate d (schedFailFree (stepConfig C γ))

/-- `schedAlpha C Q` is applicable to `C`. -/
theorem schedAlpha_applicable {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (Q : Finset (Fin n)) : (schedAlpha C Q).Applicable C := by
  intro i
  refine ⟨fun hi => by by_cases hQ : i ∈ Q <;> simp [schedAlpha, hi, hQ],
    fun hi => by simp only [Option.isNone_iff_eq_none] at hi; simp [schedAlpha, hi]⟩

/-- `schedBetaEq C Q m` is applicable to `C`. -/
theorem schedBetaEq_applicable {n k : ℕ}
    (C : SyncConfig n (Fin (k + 1))) (Q : Finset (Fin n)) (m : Fin (k + 1)) :
    (schedBetaEq C Q m).Applicable C := by
  intro i
  cases hCi : C i with
  | none => simp [schedBetaEq, hCi]
  | some v =>
    refine ⟨fun _ => by by_cases h : i ∈ Q ∧ v.adopt ≠ m <;> simp [schedBetaEq, hCi, h],
      fun hi => by simp at hi⟩

/-- `schedBetaLt C Q m` is applicable to `C`. -/
theorem schedBetaLt_applicable {n k : ℕ}
    (C : SyncConfig n (Fin (k + 1))) (Q : Finset (Fin n)) (m : Fin (k + 1)) :
    (schedBetaLt C Q m).Applicable C := by
  intro i
  cases hCi : C i with
  | none => simp [schedBetaLt, hCi]
  | some v =>
    refine ⟨fun _ => by by_cases h : i ∈ Q ∧ m ≤ v.adopt <;> simp [schedBetaLt, hCi, h],
      fun hi => by simp at hi⟩

/-- `schedFailFree C` is applicable to `C`. -/
theorem schedFailFree_applicable {n : ℕ} {Val : Type} (C : SyncConfig n Val) :
    (schedFailFree C).Applicable C := schedAlpha_applicable C (activeSet C)

/-- `schedFailFree C` crashes zero processes. -/
theorem schedFailFree_crashesIn {n : ℕ} {Val : Type} (C : SyncConfig n Val) :
    (schedFailFree C).crashesIn C = ∅ := by
  ext i
  simp only [OneRoundSched.crashesIn, schedFailFree, schedAlpha, activeSet,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
  intro hi; simp [hi]

/-- Active set is preserved by a single `schedFailFree` step. -/
theorem activeSet_stepConfig_failFree {n : ℕ} {Val : Type} (C : SyncConfig n Val) :
    activeSet (stepConfig C (schedFailFree C)) = activeSet C := by
  rw [activeSet_stepConfig, schedFailFree_crashesIn, Finset.sdiff_empty]

/-- For `2 ≤ n` and `Q ⊆ activeSet C`, `activeSet (stepConfig C (schedAlpha C Q)) = Q`. -/
theorem activeSet_stepConfig_alpha {n : ℕ} {Val : Type} (hn : 2 ≤ n)
    (C : SyncConfig n Val) {Q : Finset (Fin n)} (hQ : Q ⊆ activeSet C) :
    activeSet (stepConfig C (schedAlpha C Q)) = Q := by
  ext i
  simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, stepConfig_isSome_iff]
  constructor
  · rintro ⟨hi, hσ⟩
    by_contra hiQ
    simp only [schedAlpha, hi, hiQ, ↓reduceIte] at hσ
    have hCard := congrArg Finset.card hσ
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hCard; omega
  · intro hiQ
    have hi : (C i).isSome := by simpa [activeSet] using hQ hiQ
    exact ⟨hi, by simp [schedAlpha, hi, hiQ]⟩

/-- `schedAlpha C Q` is `Q`-only. -/
theorem schedAlpha_qOnly {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (Q : Finset (Fin n)) :
    (schedAlpha C Q).QOnly Q := fun j hjQ => by
  by_cases hj : (C j).isSome <;> simp [schedAlpha, hj, hjQ]

/-- `schedBetaLt C Q m` is `Q`-only. -/
theorem schedBetaLt_qOnly {n k : ℕ}
    (C : SyncConfig n (Fin (k + 1))) (Q : Finset (Fin n)) (m : Fin (k + 1)) :
    (schedBetaLt C Q m).QOnly Q := fun j hjQ => by
  cases hCj : C j <;> simp [schedBetaLt, hCj, hjQ]

/-- `schedFailFree C` is `Q`-only whenever `activeSet C ⊆ Q`. -/
theorem schedFailFree_qOnly_of_sub {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {Q : Finset (Fin n)} (hSub : activeSet C ⊆ Q) :
    (schedFailFree C).QOnly Q := fun j hjQ => by
  have hNot : ¬ (C j).isSome := fun h => hjQ (hSub (by simp [activeSet, h]))
  simp [schedFailFree, schedAlpha, hNot]

/-- Length of `extendFailFree C γ d` is `d`. -/
theorem extendFailFree_length {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (γ : OneRoundSched n) (d : ℕ) :
    (extendFailFree C γ d).length = d := by
  cases d <;> simp [extendFailFree]

/-- `List.replicate d (schedFailFree C)` is valid for any `u` and preserves `activeSet C`. -/
theorem runSched_replicate_failFree_valid {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (u d : ℕ) :
    ValidSched C u (List.replicate d (schedFailFree C)) ∧
    activeSet (runSched C (List.replicate d (schedFailFree C))) = activeSet C := by
  suffices h : ∀ (C' : SyncConfig n Val), activeSet C' = activeSet C →
      ValidSched C' u (List.replicate d (schedFailFree C)) ∧
      activeSet (runSched C' (List.replicate d (schedFailFree C))) = activeSet C by
    exact h C rfl
  induction d with
  | zero => intro C' hEq; exact ⟨trivial, hEq⟩
  | succ d ih =>
    intro C' hEq
    have hSame : ∀ i, (C' i).isSome ↔ (C i).isSome := fun i => by
      have := Finset.ext_iff.mp hEq i; simpa [activeSet] using this
    have hApp : (schedFailFree C).Applicable C' := fun i =>
      ⟨fun hi => by simp [schedFailFree, schedAlpha, activeSet, (hSame i).mp hi],
       fun hi => by
         simp only [Option.isNone_iff_eq_none] at hi
         have : ¬ (C i).isSome := fun h => by have := (hSame i).mpr h; simp [hi] at this
         simp [schedFailFree, schedAlpha, this]⟩
    have hEmpty : (schedFailFree C).crashesIn C' = ∅ := by
      ext i
      simp only [OneRoundSched.crashesIn, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro hi; simp [schedFailFree, schedAlpha, activeSet, (hSame i).mp hi]
    have hActStep : activeSet (stepConfig C' (schedFailFree C)) = activeSet C := by
      rw [activeSet_stepConfig, hEmpty, Finset.sdiff_empty, hEq]
    rcases ih (stepConfig C' (schedFailFree C)) hActStep with ⟨hValidRest, hActRest⟩
    exact ⟨⟨hApp, by rw [hEmpty, Finset.card_empty]; exact Nat.zero_le u, hValidRest⟩, hActRest⟩

/-- Validity of `extendFailFree C γ (d + 1)` whenever `γ` is applicable to `C` with `≤ u` crashes. -/
theorem extendFailFree_valid {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {γ : OneRoundSched n} {u d : ℕ}
    (hApp : γ.Applicable C) (hCrash : (γ.crashesIn C).card ≤ u) :
    ValidSched C u (extendFailFree C γ (d + 1)) :=
  ⟨hApp, hCrash, (runSched_replicate_failFree_valid (stepConfig C γ) u d).1⟩

/-- Every surviving process in `stepConfig C' (schedFailFree C)` receives from all active
processes in `C'`. -/
theorem stepConfig_failFree_recv_eq {n : ℕ} {Val : Type}
    {C C' : SyncConfig n Val} {i : Fin n} {v : FullView n Val}
    (hAct : activeSet C' = activeSet C)
    (hStep : stepConfig C' (schedFailFree C) i = some v) :
    ∃ (self : FullView n Val) (recv : List (Option (FullView n Val))),
      v = .step self recv ∧
      C' i = some self ∧
      ∀ j : Fin n, getRecv recv j = if j ≠ i ∧ (C' j).isSome then C' j else none := by
  cases hCi' : C' i with
  | none => simp [stepConfig, hCi'] at hStep
  | some vi =>
    have hiAct : i ∈ activeSet C := by rw [← hAct]; simp [activeSet, hCi']
    have hσi : schedFailFree C i = Finset.univ := by
      simp [schedFailFree, schedAlpha, activeSet, mem_activeSet_iff.mp hiAct]
    simp only [stepConfig, hCi', hσi, ↓reduceIte, Option.some.injEq] at hStep
    refine ⟨vi, buildRecv C' (schedFailFree C) i, hStep.symm, rfl, fun j => ?_⟩
    rw [getRecv_buildRecv]
    by_cases hj : (C' j).isSome
    · have hjAct : j ∈ activeSet C := by rw [← hAct]; exact mem_activeSet_iff.mpr hj
      have hσj : schedFailFree C j = Finset.univ := by
        simp [schedFailFree, schedAlpha, activeSet, mem_activeSet_iff.mp hjAct]
      simp [hj, hσj]
    · have hjNone : C' j = none := by cases h : C' j <;> simp_all
      simp [hjNone]

/-! ## Section 4: Extension-Based Proof Game (Section 4) -/

/-- A Phase-0 query `(C, Q, u, m)`. -/
structure Phase0Query (n : ℕ) (Val : Type) where
  -- Initial configuration queried.
  initCfg : InitCfg n Val
  -- Allowed active participant subset `Q`.
  participants : Finset (Fin n)
  -- Per-round crash upper bound `u`.
  crashBound : ℕ
  -- Target output value `m`.
  targetVal : Val

/-- Validity predicate for a Phase-0 query: `u ≤ f` and `n - u ≤ #Q`. -/
def Phase0Query.Valid {n : ℕ} {Val : Type} (f : ℕ) (q : Phase0Query n Val) : Prop :=
  q.crashBound ≤ f ∧ n - q.crashBound ≤ q.participants.card

/-- Answer to a Phase-0 query. -/
abbrev Phase0Answer (n : ℕ) := Option (List (OneRoundSched n) × Fin n)

/-- A Phase-`r` (`1 ≤ r ≤ t - 1`) query `(σ', u, m)` from `C_{r-1}`. -/
structure PhaseRQuery (n : ℕ) (Val : Type) where
  -- Proposed one-round extension `σ'_r` from `C_{r-1}`.
  stepSched : OneRoundSched n
  -- Per-round crash upper bound `u` for the remaining `t - r` rounds.
  crashBound : ℕ
  -- Target output value `m`.
  targetVal : Val

/-- Validity predicate for a Phase-`r` query from `C`. -/
def PhaseRQuery.Valid {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (f : ℕ) (q : PhaseRQuery n Val) : Prop :=
  q.stepSched.Applicable C ∧ (q.stepSched.crashesIn C).card ≤ f ∧ q.crashBound ≤ f

/-- Answer to a Phase-`r` query. -/
abbrev PhaseRAnswer (n : ℕ) := Option (List (OneRoundSched n) × Fin n)

/-- A Phase-`t` query `(σ'_t, p_i)`. -/
structure PhaseTQuery (n : ℕ) where
  -- Proposed round-`t` schedule `σ'_t` from `C_{t-1}`.
  stepSched : OneRoundSched n
  -- Non-crashed recipient process `p_i` whose output is queried.
  proc : Fin n

/-- Validity predicate for a Phase-`t` query from `C`. -/
def PhaseTQuery.Valid {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (f : ℕ) (q : PhaseTQuery n) : Prop :=
  q.stepSched.Applicable C ∧ (q.stepSched.crashesIn C).card ≤ f ∧
    (stepConfig C q.stepSched q.proc).isSome

/-- Interactive responder (algorithm oracle) in the `t + 1`-phase extension-based game (`t ≥ 1`). -/
structure ExtResponder (n t f : ℕ) (Val : Type) where
  -- Phase-0 query responder.
  resp0 : Phase0Query n Val → Phase0Answer n
  -- Phase-`r` (`1 ≤ r ≤ t - 1`) query responder given current configuration `C_{r-1}`.
  respR : (r : ℕ) → 1 ≤ r → r ≤ t - 1 →
    SyncConfig n Val → PhaseRQuery n Val → PhaseRAnswer n
  -- Phase-`t` query responder given `C_{t-1}`.
  respT : SyncConfig n Val → PhaseTQuery n → Val

/-- Inductive prover strategy from round `1` through round `t` (`rem = t - r` remaining rounds
before Phase `t`). Direct `.ask`/`.done` constructors ensure strict positivity without nested
inductive parameters. -/
inductive MidProver (n : ℕ) (Val : Type) : ℕ → SyncConfig n Val → Type where
  -- Commit to final schedule `σ_t` at the end of Phase `t`.
  | phaseTDone {C : SyncConfig n Val} (σt : OneRoundSched n) : MidProver n Val 0 C
  -- Issue a Phase-`t` query `(σ'_t, p_i)` and continue adaptively.
  | phaseTAsk {C : SyncConfig n Val} (q : PhaseTQuery n)
      (cont : Val → MidProver n Val 0 C) : MidProver n Val 0 C
  -- Commit to `σ_r` at the end of Phase `r` and proceed to `stepConfig C σ_r`.
  | phaseRDone {rem : ℕ} {C : SyncConfig n Val} (σr : OneRoundSched n)
      (next : MidProver n Val rem (stepConfig C σr)) : MidProver n Val (rem + 1) C
  -- Issue a Phase-`r` query `(σ'_r, u, m)` and continue adaptively.
  | phaseRAsk {rem : ℕ} {C : SyncConfig n Val} (q : PhaseRQuery n Val)
      (cont : PhaseRAnswer n → MidProver n Val (rem + 1) C) : MidProver n Val (rem + 1) C

/-- Full `(t + 1)`-phase extension-based prover (`t ≥ 1`). -/
inductive ExtProver (n t : ℕ) (Val : Type) : Type where
  -- Commit to initial configuration `C_0` at the end of Phase `0` and enter Phase `1`.
  | phase0Done (x : InitCfg n Val) (next : MidProver n Val (t - 1) (initSyncCfg x)) :
      ExtProver n t Val
  -- Issue a Phase-0 query `(C, Q, u, m)` and continue adaptively.
  | phase0Ask (q : Phase0Query n Val) (cont : Phase0Answer n → ExtProver n t Val) :
      ExtProver n t Val

/-- Validity of `MidProver` moves and queries against crash budget `f`. -/
def MidProver.Valid {n : ℕ} (f : ℕ) {Val : Type} :
    {rem : ℕ} → {C : SyncConfig n Val} → MidProver n Val rem C → Prop
  | 0, C, .phaseTDone σt => σt.Applicable C ∧ (σt.crashesIn C).card ≤ f
  | 0, C, .phaseTAsk q cont =>
    PhaseTQuery.Valid C f q ∧ ∀ a, MidProver.Valid f (cont a)
  | _ + 1, C, .phaseRDone σr next =>
    σr.Applicable C ∧ (σr.crashesIn C).card ≤ f ∧ MidProver.Valid f next
  | _ + 1, C, .phaseRAsk q cont =>
    PhaseRQuery.Valid C f q ∧ ∀ a, MidProver.Valid f (cont a)

/-- Validity of a full `ExtProver` against crash budget `f`. -/
def ExtProver.Valid {n t : ℕ} (f : ℕ) {Val : Type} : ExtProver n t Val → Prop
  | .phase0Done _ next => MidProver.Valid f next
  | .phase0Ask q cont => Phase0Query.Valid f q ∧ ∀ a, ExtProver.Valid f (cont a)

/-- Outcome of running `MidProver` against `ExtResponder`. -/
structure MidOutcome (n : ℕ) (Val : Type) where
  -- Chosen suffix schedule of length `rem + 1`.
  sched : List (OneRoundSched n)
  -- Penultimate configuration `C_{t-1}` reached before round `t`.
  penultCfg : SyncConfig n Val
  -- Final configuration `C_t` reached at the end of round `t`.
  finalCfg : SyncConfig n Val
  -- Log of Phase-`r` (`1 ≤ r ≤ t - 1`) queries and answers.
  phaseRLog : List (ℕ × SyncConfig n Val × PhaseRQuery n Val × PhaseRAnswer n)
  -- Log of Phase-`t` queries and answers.
  phaseTLog : List (SyncConfig n Val × PhaseTQuery n × Val)

/-- Execute `MidProver` starting from phase index `r` against responder `R`. -/
def MidProver.run {n t f : ℕ} {Val : Type} (R : ExtResponder n t f Val) :
    {rem : ℕ} → {C : SyncConfig n Val} → (r : ℕ) → (hRem : r + rem = t) →
    (hr : 1 ≤ r) → MidProver n Val rem C → MidOutcome n Val
  | 0, C, _, _, _, .phaseTDone σt =>
    { sched := [σt], penultCfg := C, finalCfg := stepConfig C σt,
      phaseRLog := [], phaseTLog := [] }
  | 0, C, r, hRem, hr, .phaseTAsk q cont =>
    let a := R.respT C q
    let sub := (cont a).run R r hRem hr
    { sub with phaseTLog := (C, q, a) :: sub.phaseTLog }
  | _ + 1, C, r, hRem, hr, .phaseRDone σr next =>
    let sub := next.run R (r + 1) (by omega) (by omega)
    { sub with sched := σr :: sub.sched }
  | _ + 1, C, r, hRem, hr, .phaseRAsk q cont =>
    let hrt : r ≤ t - 1 := by omega
    let a := R.respR r hr hrt C q
    let sub := (cont a).run R r hRem hr
    { sub with phaseRLog := (r, C, q, a) :: sub.phaseRLog }

/-- Full execution record of an `ExtProver` playing against an `ExtResponder` (`1 ≤ t`). -/
structure GameOutcome (n : ℕ) (Val : Type) where
  -- Chosen initial configuration `C_0`.
  initCfg : InitCfg n Val
  -- Chosen `t`-round schedule `σ_1, ..., σ_t`.
  sched : List (OneRoundSched n)
  -- Penultimate configuration `C_{t-1}` chosen at the end of Phase `t - 1`.
  penultCfg : SyncConfig n Val
  -- Final configuration `C_t` chosen at the end of Phase `t`.
  finalCfg : SyncConfig n Val
  -- Phase-0 query-answer log.
  phase0Log : List (Phase0Query n Val × Phase0Answer n)
  -- Phase-`1..t-1` query-answer log.
  phaseRLog : List (ℕ × SyncConfig n Val × PhaseRQuery n Val × PhaseRAnswer n)
  -- Phase-`t` query-answer log.
  phaseTLog : List (SyncConfig n Val × PhaseTQuery n × Val)

/-- Execute a full `ExtProver` against `ExtResponder` (`ht : 1 ≤ t`). -/
def playGame {n t f : ℕ} {Val : Type} (ht : 1 ≤ t)
    (R : ExtResponder n t f Val) : ExtProver n t Val → GameOutcome n Val
  | .phase0Done x mid =>
    let sub := mid.run R 1 (by omega) (le_refl 1)
    { initCfg := x, sched := sub.sched, penultCfg := sub.penultCfg,
      finalCfg := sub.finalCfg, phase0Log := [],
      phaseRLog := sub.phaseRLog, phaseTLog := sub.phaseTLog }
  | .phase0Ask q cont =>
    let a := R.resp0 q
    let out := playGame ht R (cont a)
    { out with phase0Log := (q, a) :: out.phase0Log }

/-- Structural invariants of `MidProver.run` when `mid.Valid f`. -/
theorem MidProver.run_invariants {n t f : ℕ} {Val : Type} (R : ExtResponder n t f Val)
    {rem : ℕ} {C : SyncConfig n Val} (r : ℕ) (hRem : r + rem = t) (hr : 1 ≤ r)
    (mid : MidProver n Val rem C) (hv : mid.Valid f) :
    let out := mid.run R r hRem hr
    out.sched.length = rem + 1 ∧
    ValidSched C f out.sched ∧
    out.finalCfg = runSched C out.sched ∧
    (∃ σt, out.sched ≠ [] ∧ out.penultCfg = runSched C out.sched.dropLast ∧
      out.finalCfg = stepConfig out.penultCfg σt) ∧
    (∀ entry ∈ out.phaseRLog, 1 ≤ entry.1 ∧ entry.1 ≤ t - 1 ∧
      PhaseRQuery.Valid entry.2.1 f entry.2.2.1) ∧
    (∀ entry ∈ out.phaseTLog, PhaseTQuery.Valid entry.1 f entry.2.1) := by
  induction mid generalizing r with
  | phaseTDone σt =>
    exact ⟨rfl, ⟨hv.1, hv.2, trivial⟩, rfl, ⟨σt, by simp [MidProver.run], rfl, rfl⟩,
      fun _ h => by simp [MidProver.run] at h, fun _ h => by simp [MidProver.run] at h⟩
  | @phaseTAsk C q cont ih =>
    rcases hv with ⟨hq, hcont⟩
    have ih' := ih (R.respT C q) r hRem hr (hcont _)
    rcases ih' with ⟨hlen, hval, hfin, hpen, hR, hT⟩
    refine ⟨hlen, hval, hfin, hpen, hR, fun entry hmem => ?_⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hq
    · exact hT entry hmem
  | @phaseRDone rem C σr next ih =>
    rcases hv with ⟨hApp, hCrash, hNext⟩
    have ih' := ih (r + 1) (by omega) (by omega) hNext
    rcases ih' with ⟨hlen, hval, hfin, ⟨σt, hne, hpen, hstep⟩, hR, hT⟩
    refine ⟨by simp [MidProver.run, hlen], ⟨hApp, hCrash, hval⟩, by simp [MidProver.run, hfin],
      ⟨σt, by simp [MidProver.run], ?_, hstep⟩, hR, hT⟩
    simp only [MidProver.run]
    rw [List.dropLast_cons_of_ne_nil hne, runSched_cons]
    exact hpen
  | @phaseRAsk rem C q cont ih =>
    rcases hv with ⟨hq, hcont⟩
    let hrt : r ≤ t - 1 := by omega
    have ih' := ih (R.respR r hr hrt C q) r hRem hr (hcont _)
    rcases ih' with ⟨hlen, hval, hfin, hpen, hR, hT⟩
    refine ⟨hlen, hval, hfin, hpen, fun entry hmem => ?_, hT⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨hr, hrt, hq⟩
    · exact hR entry hmem

/-- Structural invariants of `playGame` when `P.Valid f`. -/
theorem playGame_invariants {n t f : ℕ} {Val : Type} (ht : 1 ≤ t)
    (R : ExtResponder n t f Val) (P : ExtProver n t Val) (hP : P.Valid f) :
    let out := playGame ht R P
    out.sched.length = t ∧
    ValidSched (initSyncCfg out.initCfg) f out.sched ∧
    out.finalCfg = runSched (initSyncCfg out.initCfg) out.sched ∧
    (∀ qa ∈ out.phase0Log, Phase0Query.Valid f qa.1) ∧
    (∀ entry ∈ out.phaseRLog, 1 ≤ entry.1 ∧ entry.1 ≤ t - 1 ∧
      PhaseRQuery.Valid entry.2.1 f entry.2.2.1) ∧
    (∀ entry ∈ out.phaseTLog, PhaseTQuery.Valid entry.1 f entry.2.1) := by
  induction P with
  | phase0Done x mid =>
    have hMid := MidProver.run_invariants R 1 (by omega) (le_refl 1) mid hP
    rcases hMid with ⟨hlen, hval, hfin, _, hRlog, hTlog⟩
    exact ⟨by simp [playGame]; omega, hval, hfin,
      fun _ h => by simp [playGame] at h, hRlog, hTlog⟩
  | phase0Ask q cont ih =>
    rcases hP with ⟨hq, hcont⟩
    have ih' := ih (R.resp0 q) (hcont _)
    rcases ih' with ⟨hlen, hval, hfin, h0, hR, hT⟩
    refine ⟨hlen, hval, hfin, fun qa hqa => ?_, hR, hT⟩
    rcases List.mem_cons.mp hqa with rfl | hqa
    · exact hq
    · exact h0 qa hqa

/-- What a Phase-0 witness `(σ, p)` means for a `FullInfoAlgo`. -/
def Phase0Witness {n t : ℕ} {Val : Type} (Alg : FullInfoAlgo n t Val)
    (q : Phase0Query n Val) (σ : List (OneRoundSched n)) (p : Fin n) : Prop :=
  σ.length = t ∧
  ValidSched (initSyncCfg q.initCfg) q.crashBound σ ∧
  QOnlySched q.participants σ ∧
  p ∈ q.participants ∧
  ∃ v, runSched (initSyncCfg q.initCfg) σ p = some v ∧ Alg.decide p v = q.targetVal

/-- Consistency of a Phase-0 query-answer pair `(q, a)` with `FullInfoAlgo`. -/
def Consistent0 {n t : ℕ} {Val : Type} (Alg : FullInfoAlgo n t Val)
    (q : Phase0Query n Val) (a : Phase0Answer n) : Prop :=
  match a with
  | some (σ, p) => Phase0Witness Alg q σ p
  | none => ¬ ∃ σ p, Phase0Witness Alg q σ p

/-- What a Phase-`r` witness `(σ, p)` from `C_{r-1}` means for a `FullInfoAlgo`. -/
def PhaseRWitness {n t : ℕ} {Val : Type} (Alg : FullInfoAlgo n t Val)
    (r : ℕ) (C : SyncConfig n Val) (q : PhaseRQuery n Val)
    (σ : List (OneRoundSched n)) (p : Fin n) : Prop :=
  σ.length = t - r ∧
  ValidSched (stepConfig C q.stepSched) q.crashBound σ ∧
  ∃ v, runSched (stepConfig C q.stepSched) σ p = some v ∧ Alg.decide p v = q.targetVal

/-- Consistency of a Phase-`r` query-answer pair with `FullInfoAlgo`. -/
def ConsistentR {n t : ℕ} {Val : Type} (Alg : FullInfoAlgo n t Val)
    (r : ℕ) (C : SyncConfig n Val) (q : PhaseRQuery n Val) (a : PhaseRAnswer n) : Prop :=
  match a with
  | some (σ, p) => PhaseRWitness Alg r C q σ p
  | none => ¬ ∃ σ p, PhaseRWitness Alg r C q σ p

/-- Consistency of a Phase-`t` query-answer pair with `FullInfoAlgo`. -/
def ConsistentT {n t : ℕ} {Val : Type} (Alg : FullInfoAlgo n t Val)
    (C : SyncConfig n Val) (q : PhaseTQuery n) (m : Val) : Prop :=
  ∃ v, stepConfig C q.stepSched q.proc = some v ∧ Alg.decide q.proc v = m

/-- A game transcript is consistent with `FullInfoAlgo`. -/
def ConsistentTranscript {n t : ℕ} {Val : Type}
    (Alg : FullInfoAlgo n t Val) (out : GameOutcome n Val) : Prop :=
  (∀ qa ∈ out.phase0Log, Consistent0 Alg qa.1 qa.2) ∧
  (∀ entry ∈ out.phaseRLog, ConsistentR Alg entry.1 entry.2.1 entry.2.2.1 entry.2.2.2) ∧
  (∀ entry ∈ out.phaseTLog, ConsistentT Alg entry.1 entry.2.1 entry.2.2)

/-- Task specification predicate on `(initCfg, finalCfg)` for a `FullInfoAlgo`. -/
def KSetTaskSpec {n t : ℕ} {Val : Type} [DecidableEq Val]
    (k : ℕ) (Alg : FullInfoAlgo n t Val) (x : InitCfg n Val) (C : SyncConfig n Val) : Prop :=
  SatisfiesValidity Alg x C ∧ SatisfiesKAgreement k Alg C

/-- The prover loses against responder `R` on `k`-set agreement if there exists a concrete
`t`-round algorithm `Alg` consistent with the transcript and solving the task on the final run. -/
def ProverLoses {n t f : ℕ} {Val : Type} [DecidableEq Val] (ht : 1 ≤ t)
    (k : ℕ) (R : ExtResponder n t f Val) (P : ExtProver n t Val) : Prop :=
  let out := playGame ht R P
  ∃ Alg : FullInfoAlgo n t Val,
    ConsistentTranscript Alg out ∧ KSetTaskSpec k Alg out.initCfg out.finalCfg

/-- Canonical noncomputable responder induced by any concrete `FullInfoAlgo`. -/
noncomputable def algOracle {n t f : ℕ} {Val : Type} [Inhabited Val]
    (Alg : FullInfoAlgo n t Val) : ExtResponder n t f Val where
  resp0 q :=
    let _ := Classical.propDecidable
    if h : ∃ σ p, Phase0Witness Alg q σ p then
      some (Classical.choose h, Classical.choose (Classical.choose_spec h))
    else none
  respR r _ _ C q :=
    let _ := Classical.propDecidable
    if h : ∃ σ p, PhaseRWitness Alg r C q σ p then
      some (Classical.choose h, Classical.choose (Classical.choose_spec h))
    else none
  respT C q :=
    match stepConfig C q.stepSched q.proc with
    | some v => Alg.decide q.proc v
    | none => default

private theorem midProver_run_eq_oracle {n t f : ℕ} {Val : Type}
    (R : ExtResponder n t f Val) {rem : ℕ} {C : SyncConfig n Val}
    (r : ℕ) (hRem : r + rem = t) (hr : 1 ≤ r) (mid : MidProver n Val rem C) :
    (∀ entry ∈ (mid.run R r hRem hr).phaseRLog,
      ∃ (h1 : 1 ≤ entry.1) (h2 : entry.1 ≤ t - 1),
        entry.2.2.2 = R.respR entry.1 h1 h2 entry.2.1 entry.2.2.1) ∧
    (∀ entry ∈ (mid.run R r hRem hr).phaseTLog,
      entry.2.2 = R.respT entry.1 entry.2.1) := by
  induction mid generalizing r with
  | phaseTDone _ =>
    exact ⟨fun _ h => by simp [MidProver.run] at h, fun _ h => by simp [MidProver.run] at h⟩
  | @phaseTAsk C q cont ih =>
    have ih' := ih (R.respT C q) r hRem hr
    refine ⟨ih'.1, fun entry hmem => ?_⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rfl
    · exact ih'.2 entry hmem
  | phaseRDone _ next ih =>
    exact ih (r + 1) (by omega) (by omega)
  | @phaseRAsk _ C q cont ih =>
    let hrt : r ≤ t - 1 := by omega
    have ih' := ih (R.respR r hr hrt C q) r hRem hr
    refine ⟨fun entry hmem => ?_, ih'.2⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨hr, hrt, rfl⟩
    · exact ih'.1 entry hmem

private theorem playGame_eq_oracle {n t f : ℕ} {Val : Type} (ht : 1 ≤ t)
    (R : ExtResponder n t f Val) (P : ExtProver n t Val) :
    (∀ qa ∈ (playGame ht R P).phase0Log, qa.2 = R.resp0 qa.1) ∧
    (∀ entry ∈ (playGame ht R P).phaseRLog,
      ∃ (h1 : 1 ≤ entry.1) (h2 : entry.1 ≤ t - 1),
        entry.2.2.2 = R.respR entry.1 h1 h2 entry.2.1 entry.2.2.1) ∧
    (∀ entry ∈ (playGame ht R P).phaseTLog,
      entry.2.2 = R.respT entry.1 entry.2.1) := by
  induction P with
  | phase0Done x mid =>
    have hMid := midProver_run_eq_oracle R 1 (by omega) (le_refl 1) mid
    exact ⟨fun _ h => by simp [playGame] at h, hMid.1, hMid.2⟩
  | phase0Ask q cont ih =>
    have ih' := ih (R.resp0 q)
    refine ⟨fun qa hqa => ?_, ih'.2.1, ih'.2.2⟩
    rcases List.mem_cons.mp hqa with rfl | hqa
    · rfl
    · exact ih'.1 qa hqa

/-- `algOracle Alg` is always consistent with `Alg` on every valid game play. -/
theorem algOracle_consistent {n t f : ℕ} {Val : Type} [Inhabited Val] (ht : 1 ≤ t)
    (Alg : FullInfoAlgo n t Val) (P : ExtProver n t Val) (hP : P.Valid f) :
    ConsistentTranscript Alg (playGame ht (algOracle (f := f) Alg) P) := by
  have hInv := playGame_invariants ht (algOracle (f := f) Alg) P hP
  have hEq := playGame_eq_oracle ht (algOracle (f := f) Alg) P
  refine ⟨fun qa hqa => ?_, fun entry hentry => ?_, fun entry hentry => ?_⟩
  · rw [hEq.1 qa hqa]; dsimp only [algOracle]
    by_cases h : ∃ σ p, Phase0Witness Alg qa.1 σ p
    · simp only [h, ↓reduceDIte]; exact Classical.choose_spec (Classical.choose_spec h)
    · simp only [h, ↓reduceDIte]; exact h
  · rcases hEq.2.1 entry hentry with ⟨_, _, hE⟩
    rw [hE]; dsimp only [algOracle]
    by_cases h : ∃ σ p, PhaseRWitness Alg entry.1 entry.2.1 entry.2.2.1 σ p
    · simp only [h, ↓reduceDIte]; exact Classical.choose_spec (Classical.choose_spec h)
    · simp only [h, ↓reduceDIte]; exact h
  · rw [hEq.2.2 entry hentry]; dsimp only [algOracle]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hInv.2.2.2.2.2 entry hentry).2.2
    rw [hv]; exact ⟨v, hv, rfl⟩

end PNP.ShengEllen21SyncMPCore
