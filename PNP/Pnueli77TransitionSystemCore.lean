/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Find

/-!
# Fair Transition Systems, Linear-Time Temporal Logic, and Safety–Liveness Topology

This module establishes the semantic foundation for the formalization of Amir Pnueli,
*"The temporal logic of programs"*, *18th Annual IEEE Symposium on Foundations of Computer
Science (FOCS 1977)*, pp. 46–57 (October 1977), `doi:10.1109/sfcs.1977.32`.

## Contents

1. **Fair Transition Systems (`FTS`):** State spaces equipped with a family of labeled atomic
   transitions `Step : Trans → State → State → Prop`, an initial-state predicate `Init`, a
   **justice** (weak fairness) family `Justice`, and a **compassion** (strong fairness) family
   `Compassion`. Stuttering (`s' = s`) is built into `AnyStep`, ensuring every finite prefix
   extends to an infinite run.
2. **Linear-Time Temporal Operators over Traces (`Trace`, `TraceProp`):**
   Suffix shift (`shift`), lifted state and step predicates (`StateP`, `StepP`), and the standard
   linear-time operators `Next` (`○`), `Always` (`□`), `Eventually` (`◇`), `Until` (`U`),
   `WeakUntil` (`W`), `Response` (`P ⇝ Q := □(P → ◇Q)`), `InfOften` (`□◇`), and
   `EventuallyAlways` (`◇□`), together with their algebraic and duality laws.
3. **Fair Computation Semantics (`Run`, `JustRun`, `FairRun`):**
   Unfair runs, weakly fair (just) runs, and strongly fair (compassionate) runs, with the
   inclusion chain `FairRun S σ → JustRun S σ → Run S σ` and suffix-shift preservation of
   justice and compassion.
4. **Alpern–Schneider / Pnueli Safety–Liveness Topology:**
   Prefix agreement (`AgreeOn`), safety properties (`IsSafetyProp`, closed sets in the Cantor
   topology on `ℕ → State`), liveness properties (`IsLivenessProp`, dense sets), closure under
   intersections and finite unions, proofs that `Always (StateP P)` and
   `WeakUntil (StateP P) (StateP Q)` are safety properties while `Eventually (StateP P)`,
   `InfOften (StateP P)`, and `Response (StateP P) (StateP Q)` are liveness properties (under
   satisfiability of the target predicate), the characterization that only the universal property
   is both safety and liveness, and the **Safety–Liveness Decomposition Theorem**
   (`pnueli77_safety_liveness_decomposition`): every trace property factors as the intersection
   of a safety property (`SafetyClosure`) and a liveness property (`LivenessComponent`).

## Prior-Art Context

This development follows Pnueli (1977 FOCS, `doi:10.1109/sfcs.1977.32`; 1981 TCS), the
deductive framework of Manna and Pnueli (1992/1995, *Temporal Verification of Reactive Systems*),
the safety–liveness topological characterization of Alpern and Schneider (1985), and Lamport's
TLA+ (1994). Temporal transition systems, linear-time temporal logic, and safety–liveness
verification have also been formalized previously in Isabelle/HOL, Coq, and Lean.
-/

namespace PNP.Pnueli77TransitionSystemCore

/-! ## Section 1: Traces, Predicates, and Linear-Time Temporal Operators -/

/-- An infinite execution trace over `State`, assigning a state to each discrete time step. -/
abbrev Trace (State : Type) := ℕ → State

/-- A linear-time temporal property over infinite traces. -/
abbrev TraceProp (State : Type) := Trace State → Prop

/-- A state predicate (first-order / semantic assertion over program states). -/
abbrev StatePred (State : Type) := State → Prop

/-- A binary transition relation between consecutive states. -/
abbrev RelPred (State : Type) := State → State → Prop

/-- The suffix of trace `σ` starting at position `k`. -/
def shift {State : Type} (k : ℕ) (σ : Trace State) : Trace State :=
  fun n => σ (n + k)

/-- Shifting by `0` leaves a trace unchanged. -/
theorem shift_zero {State : Type} (σ : Trace State) : shift 0 σ = σ := by
  funext n
  simp [shift]

/-- Composing two suffix shifts adds their offsets. -/
theorem shift_shift {State : Type} (j k : ℕ) (σ : Trace State) :
    shift j (shift k σ) = shift (j + k) σ := by
  funext n
  simp [shift, Nat.add_assoc]

/-- Lift a state predicate `P` to the trace property asserting `P` at the current position `0`. -/
def StateP {State : Type} (P : StatePred State) : TraceProp State :=
  fun σ => P (σ 0)

/-- Lift a binary relation `R` to the trace property asserting `R` on the first transition step. -/
def StepP {State : Type} (R : RelPred State) : TraceProp State :=
  fun σ => R (σ 0) (σ 1)

/-- Temporal `Next` (`○ Φ`): `Φ` holds on the 1-step suffix of `σ`. -/
def Next {State : Type} (Φ : TraceProp State) : TraceProp State :=
  fun σ => Φ (shift 1 σ)

/-- Temporal `Always` (`□ Φ`): `Φ` holds at every suffix `shift k σ`. -/
def Always {State : Type} (Φ : TraceProp State) : TraceProp State :=
  fun σ => ∀ k, Φ (shift k σ)

/-- Temporal `Eventually` (`◇ Φ`): `Φ` holds at some suffix `shift k σ`. -/
def Eventually {State : Type} (Φ : TraceProp State) : TraceProp State :=
  fun σ => ∃ k, Φ (shift k σ)

/-- Strong temporal `Until` (`Φ U Ψ`): `Ψ` eventually holds, and `Φ` holds at every strictly
earlier suffix. -/
def Until {State : Type} (Φ Ψ : TraceProp State) : TraceProp State :=
  fun σ => ∃ k, Ψ (shift k σ) ∧ ∀ j < k, Φ (shift j σ)

/-- Weak temporal `Until` / wait-for (`Φ W Ψ`): either `Φ U Ψ` holds, or `Φ` holds forever. -/
def WeakUntil {State : Type} (Φ Ψ : TraceProp State) : TraceProp State :=
  fun σ => Until Φ Ψ σ ∨ Always Φ σ

/-- Temporal `Response` (`Φ ⇝ Ψ := □(Φ → ◇Ψ)`): whenever `Φ` holds at a suffix, `Ψ` holds at
some equal or later suffix. -/
def Response {State : Type} (Φ Ψ : TraceProp State) : TraceProp State :=
  Always (fun σ => Φ σ → Eventually Ψ σ)

/-- Temporal `InfOften` (`□◇ Φ`): `Φ` holds at infinitely many suffixes. -/
def InfOften {State : Type} (Φ : TraceProp State) : TraceProp State :=
  Always (Eventually Φ)

/-- Temporal `EventuallyAlways` (`◇□ Φ`): from some position onward, `Φ` holds at every suffix. -/
def EventuallyAlways {State : Type} (Φ : TraceProp State) : TraceProp State :=
  Eventually (Always Φ)

/-- Pointwise evaluation of `Always (StateP P)`. -/
theorem always_stateP_iff {State : Type} (P : StatePred State) (σ : Trace State) :
    Always (StateP P) σ ↔ ∀ k, P (σ k) := by
  simp [Always, StateP, shift]

/-- Pointwise evaluation of `Eventually (StateP P)`. -/
theorem eventually_stateP_iff {State : Type} (P : StatePred State) (σ : Trace State) :
    Eventually (StateP P) σ ↔ ∃ k, P (σ k) := by
  simp [Eventually, StateP, shift]

/-- Pointwise evaluation of `Response (StateP P) (StateP Q)`. -/
theorem response_stateP_iff {State : Type} (P Q : StatePred State) (σ : Trace State) :
    Response (StateP P) (StateP Q) σ ↔ ∀ k, P (σ k) → ∃ m, k ≤ m ∧ Q (σ m) := by
  constructor
  · intro h k hP
    rcases h k (by simpa [StateP, shift] using hP) with ⟨d, hQ⟩
    refine ⟨d + k, Nat.le_add_left k d, ?_⟩
    simpa [StateP, shift] using hQ
  · intro h k hP
    rcases h k (by simpa [StateP, shift] using hP) with ⟨m, hkm, hQ⟩
    refine ⟨m - k, ?_⟩
    have hsub : m - k + k = m := Nat.sub_add_cancel hkm
    simpa [StateP, shift, hsub] using hQ

/-- Pointwise evaluation of `InfOften (StateP P)`. -/
theorem infOften_stateP_iff {State : Type} (P : StatePred State) (σ : Trace State) :
    InfOften (StateP P) σ ↔ ∀ k, ∃ m, k ≤ m ∧ P (σ m) := by
  constructor
  · intro h k
    rcases h k with ⟨d, hP⟩
    exact ⟨d + k, Nat.le_add_left k d, by simpa [StateP, shift] using hP⟩
  · intro h k
    rcases h k with ⟨m, hkm, hP⟩
    refine ⟨m - k, ?_⟩
    have hsub : m - k + k = m := Nat.sub_add_cancel hkm
    simpa [StateP, shift, hsub] using hP

/-- Pointwise evaluation of `InfOften (StepP R)`. -/
theorem infOften_stepP_iff {State : Type} (R : RelPred State) (σ : Trace State) :
    InfOften (StepP R) σ ↔ ∀ k, ∃ m, k ≤ m ∧ R (σ m) (σ (m + 1)) := by
  constructor
  · intro h k
    rcases h k with ⟨d, hR⟩
    refine ⟨d + k, Nat.le_add_left k d, ?_⟩
    have h1 : 1 + d + k = d + k + 1 := by omega
    simpa [StepP, shift, Nat.add_assoc, h1] using hR
  · intro h k
    rcases h k with ⟨m, hkm, hR⟩
    refine ⟨m - k, ?_⟩
    have h0 : m - k + k = m := Nat.sub_add_cancel hkm
    have h1 : 1 + (m - k) + k = m + 1 := by omega
    simpa [StepP, shift, Nat.add_assoc, h0, h1] using hR

/-- Pointwise evaluation of `EventuallyAlways (StateP P)`. -/
theorem eventuallyAlways_stateP_iff {State : Type} (P : StatePred State) (σ : Trace State) :
    EventuallyAlways (StateP P) σ ↔ ∃ k, ∀ m, k ≤ m → P (σ m) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, fun m hkm => ?_⟩
    have hsub : m - k + k = m := Nat.sub_add_cancel hkm
    simpa [StateP, shift, hsub] using hk (m - k)
  · rintro ⟨k, hk⟩
    exact ⟨k, fun d => by simpa [StateP, shift] using hk (d + k) (Nat.le_add_left k d)⟩

/-- `Always` is reflexive: `□Φ → Φ`. -/
theorem always_elim {State : Type} {Φ : TraceProp State} {σ : Trace State}
    (h : Always Φ σ) : Φ σ := by
  simpa [shift_zero] using h 0

/-- `Always` is idempotent: `□□Φ ↔ □Φ`. -/
theorem always_always_iff {State : Type} (Φ : TraceProp State) (σ : Trace State) :
    Always (Always Φ) σ ↔ Always Φ σ := by
  constructor
  · intro h k
    simpa [shift_zero] using h k 0
  · intro h k j
    simpa [shift_shift] using h (j + k)

/-- `Always` distributes across `Next`: `□Φ → ○□Φ`. -/
theorem always_next {State : Type} {Φ : TraceProp State} {σ : Trace State}
    (h : Always Φ σ) : Next (Always Φ) σ := by
  intro k
  simpa [Next, shift_shift] using h (k + 1)

/-- `EventuallyAlways` implies `InfOften` (`◇□Φ → □◇Φ`). -/
theorem eventuallyAlways_imp_infOften {State : Type} {Φ : TraceProp State} {σ : Trace State}
    (h : EventuallyAlways Φ σ) : InfOften Φ σ := by
  rcases h with ⟨k₀, hk₀⟩
  intro k
  refine ⟨k₀, ?_⟩
  have hcomm : k₀ + k = k + k₀ := Nat.add_comm k₀ k
  simpa [shift_shift, hcomm] using hk₀ k

/-- De Morgan duality between `Always` and `Eventually`: `¬□Φ ↔ ◇¬Φ`. -/
theorem not_always_iff_eventually_not {State : Type} (Φ : TraceProp State) (σ : Trace State) :
    ¬ Always Φ σ ↔ Eventually (fun τ => ¬ Φ τ) σ := by
  simp [Always, Eventually]

/-- De Morgan duality between `Eventually` and `Always`: `¬◇Φ ↔ □¬Φ`. -/
theorem not_eventually_iff_always_not {State : Type} (Φ : TraceProp State) (σ : Trace State) :
    ¬ Eventually Φ σ ↔ Always (fun τ => ¬ Φ τ) σ := by
  simp [Always, Eventually]

/-- `Always` expansion law: `□Φ ↔ Φ ∧ ○□Φ`. -/
theorem always_unfold {State : Type} (Φ : TraceProp State) (σ : Trace State) :
    Always Φ σ ↔ Φ σ ∧ Next (Always Φ) σ := by
  constructor
  · intro h
    exact ⟨always_elim h, always_next h⟩
  · rintro ⟨h0, hnext⟩ k
    cases k with
    | zero => simpa [shift_zero] using h0
    | succ k' => simpa [Next, shift_shift] using hnext k'

/-- `Until` expansion law: `Φ U Ψ ↔ Ψ ∨ (Φ ∧ ○(Φ U Ψ))`. -/
theorem until_unfold {State : Type} (Φ Ψ : TraceProp State) (σ : Trace State) :
    Until Φ Ψ σ ↔ Ψ σ ∨ (Φ σ ∧ Next (Until Φ Ψ) σ) := by
  constructor
  · rintro ⟨k, hΨ, hΦ⟩
    cases k with
    | zero => exact Or.inl (by simpa [shift_zero] using hΨ)
    | succ k' =>
      refine Or.inr ⟨by simpa [shift_zero] using hΦ 0 (Nat.zero_lt_succ k'), ?_⟩
      refine ⟨k', by simpa [Next, shift_shift] using hΨ, fun j hj => ?_⟩
      simpa [Next, shift_shift] using hΦ (j + 1) (Nat.succ_lt_succ hj)
  · rintro (hΨ | ⟨hΦ0, k', hΨ, hΦ⟩)
    · exact ⟨0, by simpa [shift_zero] using hΨ, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    · refine ⟨k' + 1, by simpa [Next, shift_shift] using hΨ, fun j hj => ?_⟩
      cases j with
      | zero => simpa [shift_zero] using hΦ0
      | succ j' => simpa [Next, shift_shift] using hΦ j' (Nat.lt_of_succ_lt_succ hj)

/-- `WeakUntil` expansion law: `Φ W Ψ ↔ Ψ ∨ (Φ ∧ ○(Φ W Ψ))`. -/
theorem weakUntil_unfold {State : Type} (Φ Ψ : TraceProp State) (σ : Trace State) :
    WeakUntil Φ Ψ σ ↔ Ψ σ ∨ (Φ σ ∧ Next (WeakUntil Φ Ψ) σ) := by
  constructor
  · rintro (hU | hA)
    · rcases (until_unfold Φ Ψ σ).mp hU with hΨ | ⟨hΦ, hnext⟩
      · exact Or.inl hΨ
      · exact Or.inr ⟨hΦ, Or.inl hnext⟩
    · exact Or.inr ⟨always_elim hA, Or.inr (always_next hA)⟩
  · rintro (hΨ | ⟨hΦ, hU | hA⟩)
    · exact Or.inl ((until_unfold Φ Ψ σ).mpr (Or.inl hΨ))
    · exact Or.inl ((until_unfold Φ Ψ σ).mpr (Or.inr ⟨hΦ, hU⟩))
    · exact Or.inr ((always_unfold Φ σ).mpr ⟨hΦ, hA⟩)

/-- `InfOften` is invariant under shifting the trace by any finite prefix `k`. -/
theorem infOften_shift_iff {State : Type} (Φ : TraceProp State) (k : ℕ) (σ : Trace State) :
    InfOften Φ (shift k σ) ↔ InfOften Φ σ := by
  constructor
  · intro h m
    rcases h m with ⟨d, hd⟩
    refine ⟨d + k, ?_⟩
    rw [shift_shift, shift_shift] at hd
    rw [shift_shift]
    have hidx : d + m + k = d + k + m := by omega
    simpa [hidx] using hd
  · intro h m
    rcases h (m + k) with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    rw [shift_shift, shift_shift]
    rw [shift_shift] at hd
    have hidx : d + m + k = d + (m + k) := by omega
    simpa [hidx] using hd

/-- `EventuallyAlways` is invariant under shifting the trace by any finite prefix `k`. -/
theorem eventuallyAlways_shift_iff {State : Type} (Φ : TraceProp State) (k : ℕ)
    (σ : Trace State) :
    EventuallyAlways Φ (shift k σ) ↔ EventuallyAlways Φ σ := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m + k, fun d => ?_⟩
    have hdm := hm d
    rw [shift_shift, shift_shift] at hdm
    rw [shift_shift]
    have hidx : d + m + k = d + (m + k) := by omega
    simpa [hidx] using hdm
  · rintro ⟨m, hm⟩
    refine ⟨m, fun d => ?_⟩
    have hdm := hm (d + k)
    rw [shift_shift] at hdm
    rw [shift_shift, shift_shift]
    have hidx : d + k + m = d + m + k := by omega
    simpa [hidx] using hdm

/-! ## Section 2: Fair Transition Systems and Fair Computations -/

/-- A **Fair Transition System (`FTS State`)** in the sense of Pnueli (1977) and Manna–Pnueli:
- `Trans` indexes the atomic program transitions,
- `Init` characterizes valid initial states,
- `Step τ s s'` is the next-state transition relation of `τ`,
- `Justice` designates weakly fair transitions (continuously enabled implies infinitely often
  taken), and
- `Compassion` designates strongly fair transitions (infinitely often enabled implies infinitely
  often taken). -/
structure FTS (State : Type) where
  -- Index type of atomic transitions.
  Trans : Type
  -- Initial-state predicate `Θ`.
  Init : StatePred State
  -- Transition relation `ρ_τ(s, s')` for each atomic transition `τ`.
  Step : Trans → RelPred State
  -- Justice (weak fairness) family `J`.
  Justice : Trans → Prop
  -- Compassion (strong fairness) family `C`.
  Compassion : Trans → Prop

/-- A transition `τ` is enabled in state `s` iff it admits at least one successor state. -/
def FTS.Enabled {State : Type} (S : FTS State) (τ : S.Trans) : StatePred State :=
  fun s => ∃ s', S.Step τ s s'

/-- One step of `S` is either some atomic transition `τ` or an idling (stuttering) step `s' = s`. -/
def FTS.AnyStep {State : Type} (S : FTS State) : RelPred State :=
  fun s s' => (∃ τ, S.Step τ s s') ∨ s' = s

/-- Stuttering is always an admissible `AnyStep`. -/
theorem FTS.anyStep_refl {State : Type} (S : FTS State) (s : State) : S.AnyStep s s :=
  Or.inr rfl

/-- Any atomic transition step is an admissible `AnyStep`. -/
theorem FTS.anyStep_of_step {State : Type} {S : FTS State} {τ : S.Trans} {s s' : State}
    (h : S.Step τ s s') : S.AnyStep s s' :=
  Or.inl ⟨τ, h⟩

/-- An unfair infinite computation (`Run S σ`): starts in `Init` and takes an `AnyStep` at every
position `k`. -/
def Run {State : Type} (S : FTS State) (σ : Trace State) : Prop :=
  S.Init (σ 0) ∧ ∀ k, S.AnyStep (σ k) (σ (k + 1))

/-- Weak fairness (**Justice**) on a trace `σ`: every just transition that is continuously enabled
from some point on (`◇□ Enabled τ`) is taken infinitely often (`□◇ Step τ`). -/
def IsJust {State : Type} (S : FTS State) (σ : Trace State) : Prop :=
  ∀ τ, S.Justice τ →
    EventuallyAlways (StateP (S.Enabled τ)) σ → InfOften (StepP (S.Step τ)) σ

/-- Strong fairness (**Compassion**) on a trace `σ`: every compassionate transition that is enabled
infinitely often (`□◇ Enabled τ`) is taken infinitely often (`□◇ Step τ`). -/
def IsCompassionate {State : Type} (S : FTS State) (σ : Trace State) : Prop :=
  ∀ τ, S.Compassion τ →
    InfOften (StateP (S.Enabled τ)) σ → InfOften (StepP (S.Step τ)) σ

/-- A **weakly fair (just) computation** of `S`: a valid `Run` satisfying `IsJust`. -/
def JustRun {State : Type} (S : FTS State) (σ : Trace State) : Prop :=
  Run S σ ∧ IsJust S σ

/-- A **strongly fair (compassionate & just) computation** of `S`: a valid `Run` satisfying both
`IsJust` and `IsCompassionate`. -/
def FairRun {State : Type} (S : FTS State) (σ : Trace State) : Prop :=
  Run S σ ∧ IsJust S σ ∧ IsCompassionate S σ

/-- Every strongly fair run is weakly fair (just). -/
theorem FairRun.toJustRun {State : Type} {S : FTS State} {σ : Trace State}
    (h : FairRun S σ) : JustRun S σ :=
  ⟨h.1, h.2.1⟩

/-- Every weakly fair run is a valid run. -/
theorem JustRun.toRun {State : Type} {S : FTS State} {σ : Trace State}
    (h : JustRun S σ) : Run S σ :=
  h.1

/-- Compassion on a transition `τ` implies justice on `τ` on every trace. -/
theorem compassion_implies_justice_for_trans {State : Type} (S : FTS State) (τ : S.Trans)
    (σ : Trace State)
    (hC : InfOften (StateP (S.Enabled τ)) σ → InfOften (StepP (S.Step τ)) σ) :
    EventuallyAlways (StateP (S.Enabled τ)) σ → InfOften (StepP (S.Step τ)) σ :=
  fun hEA => hC (eventuallyAlways_imp_infOften hEA)

/-- `IsJust` is invariant under shifting a trace by a finite prefix `k`. -/
theorem isJust_shift_iff {State : Type} (S : FTS State) (k : ℕ) (σ : Trace State) :
    IsJust S (shift k σ) ↔ IsJust S σ := by
  constructor
  · intro h τ hJ hEA
    exact (infOften_shift_iff _ k σ).mp
      (h τ hJ ((eventuallyAlways_shift_iff _ k σ).mpr hEA))
  · intro h τ hJ hEA
    exact (infOften_shift_iff _ k σ).mpr
      (h τ hJ ((eventuallyAlways_shift_iff _ k σ).mp hEA))

/-- `IsCompassionate` is invariant under shifting a trace by a finite prefix `k`. -/
theorem isCompassionate_shift_iff {State : Type} (S : FTS State) (k : ℕ) (σ : Trace State) :
    IsCompassionate S (shift k σ) ↔ IsCompassionate S σ := by
  constructor
  · intro h τ hC hIO
    exact (infOften_shift_iff _ k σ).mp (h τ hC ((infOften_shift_iff _ k σ).mpr hIO))
  · intro h τ hC hIO
    exact (infOften_shift_iff _ k σ).mpr (h τ hC ((infOften_shift_iff _ k σ).mp hIO))

/-- Any initial state extends by stuttering to a valid infinite `Run`. -/
theorem run_const_of_init {State : Type} {S : FTS State} {s : State} (h : S.Init s) :
    Run S (fun _ => s) :=
  ⟨h, fun _ => S.anyStep_refl s⟩

/-- Replacing the tail of a trace strictly after position `k` with a single admissible successor
state `s'` preserves `Run`. -/
theorem run_override_after {State : Type} {S : FTS State} {σ : Trace State} {k : ℕ}
    {s' : State} (hrun : Run S σ) (hstep : S.AnyStep (σ k) s') :
    Run S (fun n => if n ≤ k then σ n else s') := by
  constructor
  · simp [hrun.1]
  · intro n
    by_cases h1 : n < k
    · have hle : n ≤ k := Nat.le_of_lt h1
      have hle' : n + 1 ≤ k := h1
      simp only [hle, hle', ↓reduceIte]
      exact hrun.2 n
    · by_cases h2 : n = k
      · subst h2
        simp only [Nat.le_refl, ↓reduceIte, Nat.not_succ_le_self]
        exact hstep
      · have hgt : ¬ n ≤ k := by omega
        have hgt' : ¬ n + 1 ≤ k := by omega
        simp only [hgt, hgt', ↓reduceIte]
        exact S.anyStep_refl s'

/-! ## Section 3: Alpern–Schneider / Pnueli Safety–Liveness Topology -/

/-- Two traces `σ` and `σ'` agree on the finite prefix of length `n` (indices `0, ..., n - 1`). -/
def AgreeOn {State : Type} (n : ℕ) (σ σ' : Trace State) : Prop :=
  ∀ k < n, σ k = σ' k

/-- `AgreeOn n` is reflexive. -/
theorem agreeOn_refl {State : Type} (n : ℕ) (σ : Trace State) : AgreeOn n σ σ :=
  fun _ _ => rfl

/-- `AgreeOn n` is symmetric. -/
theorem agreeOn_symm {State : Type} {n : ℕ} {σ σ' : Trace State} (h : AgreeOn n σ σ') :
    AgreeOn n σ' σ :=
  fun k hk => (h k hk).symm

/-- `AgreeOn n` is transitive. -/
theorem agreeOn_trans {State : Type} {n : ℕ} {σ₁ σ₂ σ₃ : Trace State}
    (h12 : AgreeOn n σ₁ σ₂) (h23 : AgreeOn n σ₂ σ₃) : AgreeOn n σ₁ σ₃ :=
  fun k hk => (h12 k hk).trans (h23 k hk)

/-- Prefix agreement is antimonotone in the prefix length. -/
theorem agreeOn_mono {State : Type} {m n : ℕ} {σ σ' : Trace State} (hmn : m ≤ n)
    (h : AgreeOn n σ σ') : AgreeOn m σ σ' :=
  fun k hk => h k (Nat.lt_of_lt_of_le hk hmn)

/-- A trace property `Φ` is a **Safety Property** (Alpern–Schneider 1985; closed in the Cantor
topology on `ℕ → State`) iff every violating trace `σ` has a finite "bad prefix" of length `n`
such that no trace extending that prefix satisfies `Φ`. -/
def IsSafetyProp {State : Type} (Φ : TraceProp State) : Prop :=
  ∀ σ, ¬ Φ σ → ∃ n, ∀ σ', AgreeOn n σ σ' → ¬ Φ σ'

/-- A trace property `Φ` is a **Liveness Property** (Alpern–Schneider 1985; dense in the Cantor
topology on `ℕ → State`) iff every finite prefix of any trace extends to a trace in `Φ`. -/
def IsLivenessProp {State : Type} (Φ : TraceProp State) : Prop :=
  ∀ (σ : Trace State) (n : ℕ), ∃ σ', AgreeOn n σ σ' ∧ Φ σ'

/-- Safety properties are closed under arbitrary intersections. -/
theorem isSafetyProp_iInter {State ι : Type} (F : ι → TraceProp State)
    (hF : ∀ i, IsSafetyProp (F i)) : IsSafetyProp (fun σ => ∀ i, F i σ) := by
  intro σ hnot
  have hex : ∃ i, ¬ F i σ := Classical.not_forall.mp hnot
  rcases hex with ⟨i, hi⟩
  rcases hF i σ hi with ⟨n, hn⟩
  exact ⟨n, fun σ' hag hAll => hn σ' hag (hAll i)⟩

/-- Safety properties are closed under binary intersection. -/
theorem isSafetyProp_and {State : Type} {Φ Ψ : TraceProp State}
    (hΦ : IsSafetyProp Φ) (hΨ : IsSafetyProp Ψ) :
    IsSafetyProp (fun σ => Φ σ ∧ Ψ σ) := by
  intro σ hnot
  by_cases h1 : Φ σ
  · have h2 : ¬ Ψ σ := fun h => hnot ⟨h1, h⟩
    rcases hΨ σ h2 with ⟨n, hn⟩
    exact ⟨n, fun σ' hag hboth => hn σ' hag hboth.2⟩
  · rcases hΦ σ h1 with ⟨n, hn⟩
    exact ⟨n, fun σ' hag hboth => hn σ' hag hboth.1⟩

/-- Safety properties are closed under binary union. -/
theorem isSafetyProp_or {State : Type} {Φ Ψ : TraceProp State}
    (hΦ : IsSafetyProp Φ) (hΨ : IsSafetyProp Ψ) :
    IsSafetyProp (fun σ => Φ σ ∨ Ψ σ) := by
  intro σ hnot
  have h1 : ¬ Φ σ := fun h => hnot (Or.inl h)
  have h2 : ¬ Ψ σ := fun h => hnot (Or.inr h)
  rcases hΦ σ h1 with ⟨n₁, hn₁⟩
  rcases hΨ σ h2 with ⟨n₂, hn₂⟩
  refine ⟨max n₁ n₂, fun σ' hag hor => ?_⟩
  rcases hor with hΦ' | hΨ'
  · exact hn₁ σ' (agreeOn_mono (Nat.le_max_left n₁ n₂) hag) hΦ'
  · exact hn₂ σ' (agreeOn_mono (Nat.le_max_right n₁ n₂) hag) hΨ'

/-- The universal property `fun _ => True` is both a safety property and a liveness property. -/
theorem isSafetyProp_true {State : Type} : IsSafetyProp (fun (_ : Trace State) => True) :=
  fun _ h => (h trivial).elim

/-- The universal property `fun _ => True` is a liveness property. -/
theorem isLivenessProp_true {State : Type} : IsLivenessProp (fun (_ : Trace State) => True) :=
  fun σ n => ⟨σ, agreeOn_refl n σ, trivial⟩

/-- Any safety property that is also a liveness property is the universal property `True`
(Alpern–Schneider 1985). -/
theorem safety_and_liveness_iff_univ {State : Type} (Φ : TraceProp State) :
    (IsSafetyProp Φ ∧ IsLivenessProp Φ) ↔ ∀ σ, Φ σ := by
  constructor
  · rintro ⟨hS, hL⟩ σ
    by_contra hnot
    rcases hS σ hnot with ⟨n, hn⟩
    rcases hL σ n with ⟨σ', hag, hΦ'⟩
    exact hn σ' hag hΦ'
  · intro hAll
    refine ⟨fun σ hnot => (hnot (hAll σ)).elim, fun σ n => ⟨σ, agreeOn_refl n σ, hAll σ⟩⟩

/-- **Invariance is Safety:** `Always (StateP P)` (`□P`) is a safety property for every `P`. -/
theorem isSafetyProp_always {State : Type} (P : StatePred State) :
    IsSafetyProp (Always (StateP P)) := by
  intro σ hnot
  have hex : ∃ k, ¬ P (σ k) := by
    rw [always_stateP_iff] at hnot
    exact Classical.not_forall.mp hnot
  rcases hex with ⟨k, hk⟩
  refine ⟨k + 1, fun σ' hag hAll => ?_⟩
  rw [always_stateP_iff] at hAll
  have heq : σ k = σ' k := hag k (Nat.lt_succ_self k)
  exact hk (heq ▸ hAll k)

/-- **Wait-For is Safety:** `WeakUntil (StateP P) (StateP Q)` (`P W Q`) is a safety property. -/
theorem isSafetyProp_weakUntil {State : Type} (P Q : StatePred State) :
    IsSafetyProp (WeakUntil (StateP P) (StateP Q)) := by
  classical
  intro σ hnot
  have hnotA : ¬ Always (StateP P) σ := fun hA => hnot (Or.inr hA)
  have hex : ∃ k, ¬ P (σ k) := by
    rw [always_stateP_iff] at hnotA
    exact Classical.not_forall.mp hnotA
  let k₀ := Nat.find hex
  have hk₀_notP : ¬ P (σ k₀) := Nat.find_spec hex
  have hk₀_min : ∀ j < k₀, P (σ j) := fun j hj =>
    Classical.not_not.mp (Nat.find_min hex hj)
  have hnoQ : ∀ j ≤ k₀, ¬ Q (σ j) := by
    intro j hjk hQj
    apply hnot
    refine Or.inl ⟨j, by simpa [StateP, shift] using hQj, fun i hij => ?_⟩
    simpa [StateP, shift] using hk₀_min i (Nat.lt_of_lt_of_le hij hjk)
  refine ⟨k₀ + 1, fun σ' hag hWU => ?_⟩
  rcases hWU with ⟨m, hQm, hPm⟩ | hA
  · by_cases hm : m ≤ k₀
    · have heq : σ m = σ' m := hag m (Nat.lt_succ_of_le hm)
      exact hnoQ m hm (heq ▸ by simpa [StateP, shift] using hQm)
    · have hlt : k₀ < m := Nat.lt_of_not_le hm
      have heq : σ k₀ = σ' k₀ := hag k₀ (Nat.lt_succ_self k₀)
      exact hk₀_notP (heq ▸ by simpa [StateP, shift] using hPm k₀ hlt)
  · rw [always_stateP_iff] at hA
    have heq : σ k₀ = σ' k₀ := hag k₀ (Nat.lt_succ_self k₀)
    exact hk₀_notP (heq ▸ hA k₀)

/-- **Run membership is Safety:** the set `Run S` of all valid (unfair) computations of any FTS
`S` is a safety property. -/
theorem isSafetyProp_run {State : Type} (S : FTS State) : IsSafetyProp (Run S) := by
  intro σ hnot
  by_cases hinit : S.Init (σ 0)
  · have hstep : ¬ ∀ k, S.AnyStep (σ k) (σ (k + 1)) := fun h => hnot ⟨hinit, h⟩
    rcases Classical.not_forall.mp hstep with ⟨k, hk⟩
    refine ⟨k + 2, fun σ' hag hrun' => ?_⟩
    have h0 : σ k = σ' k := hag k (by omega)
    have h1 : σ (k + 1) = σ' (k + 1) := hag (k + 1) (by omega)
    exact hk (h0 ▸ h1 ▸ hrun'.2 k)
  · refine ⟨1, fun σ' hag hrun' => ?_⟩
    have h0 : σ 0 = σ' 0 := hag 0 (Nat.zero_lt_one)
    exact hinit (h0 ▸ hrun'.1)

/-- Splice a finite prefix of length `n` from `σ` with a constant suffix `s₀`. -/
def spliceConst {State : Type} (n : ℕ) (σ : Trace State) (s₀ : State) : Trace State :=
  fun k => if k < n then σ k else s₀

/-- `spliceConst n σ s₀` agrees with `σ` on the prefix of length `n`. -/
theorem agreeOn_spliceConst {State : Type} (n : ℕ) (σ : Trace State) (s₀ : State) :
    AgreeOn n σ (spliceConst n σ s₀) := by
  intro k hk
  simp [spliceConst, hk]

/-- **Eventuality is Liveness:** if `P` is satisfiable (`∃ s₀, P s₀`), then `Eventually (StateP P)`
(`◇P`) is a liveness property. -/
theorem isLivenessProp_eventually {State : Type} {P : StatePred State} (hP : ∃ s₀, P s₀) :
    IsLivenessProp (Eventually (StateP P)) := by
  rcases hP with ⟨s₀, hs₀⟩
  intro σ n
  refine ⟨spliceConst n σ s₀, agreeOn_spliceConst n σ s₀, ?_⟩
  rw [eventually_stateP_iff]
  exact ⟨n, by simp [spliceConst] ; exact hs₀⟩

/-- **Infinitely-Often is Liveness:** if `P` is satisfiable, then `InfOften (StateP P)` (`□◇P`) is
a liveness property. -/
theorem isLivenessProp_infOften {State : Type} {P : StatePred State} (hP : ∃ s₀, P s₀) :
    IsLivenessProp (InfOften (StateP P)) := by
  rcases hP with ⟨s₀, hs₀⟩
  intro σ n
  refine ⟨spliceConst n σ s₀, agreeOn_spliceConst n σ s₀, ?_⟩
  rw [infOften_stateP_iff]
  intro k
  refine ⟨max k n, Nat.le_max_left k n, ?_⟩
  have hnotlt : ¬ max k n < n := Nat.not_lt.mpr (Nat.le_max_right k n)
  simp [spliceConst, hnotlt, hs₀]

/-- **Response is Liveness:** if `Q` is satisfiable, then `Response (StateP P) (StateP Q)`
(`□(P → ◇Q)`) is a liveness property. -/
theorem isLivenessProp_response {State : Type} (P : StatePred State) {Q : StatePred State}
    (hQ : ∃ s₀, Q s₀) : IsLivenessProp (Response (StateP P) (StateP Q)) := by
  rcases hQ with ⟨s₀, hs₀⟩
  intro σ n
  refine ⟨spliceConst n σ s₀, agreeOn_spliceConst n σ s₀, ?_⟩
  rw [response_stateP_iff]
  intro k _
  refine ⟨max k n, Nat.le_max_left k n, ?_⟩
  have hnotlt : ¬ max k n < n := Nat.not_lt.mpr (Nat.le_max_right k n)
  simp [spliceConst, hnotlt, hs₀]

/-- Topological closure (the strongest safety property implied by `Φ`): `σ` lies in
`SafetyClosure Φ` iff every finite prefix of `σ` extends to some trace in `Φ`. -/
def SafetyClosure {State : Type} (Φ : TraceProp State) : TraceProp State :=
  fun σ => ∀ n, ∃ σ', AgreeOn n σ σ' ∧ Φ σ'

/-- Canonical liveness residual `Φ ∪ ¬SafetyClosure Φ` (written implicationally as
`SafetyClosure Φ σ → Φ σ`). -/
def LivenessComponent {State : Type} (Φ : TraceProp State) : TraceProp State :=
  fun σ => SafetyClosure Φ σ → Φ σ

/-- `SafetyClosure Φ` is always a safety property (closed in the Cantor topology). -/
theorem isSafetyProp_safetyClosure {State : Type} (Φ : TraceProp State) :
    IsSafetyProp (SafetyClosure Φ) := by
  intro σ hnot
  rcases Classical.not_forall.mp hnot with ⟨n, hn⟩
  refine ⟨n, fun τ hag hSC => ?_⟩
  rcases hSC n with ⟨τ', hag', hΦ'⟩
  exact hn ⟨τ', agreeOn_trans hag hag', hΦ'⟩

/-- `LivenessComponent Φ` is always a liveness property (dense in the Cantor topology). -/
theorem isLivenessProp_livenessComponent {State : Type} (Φ : TraceProp State) :
    IsLivenessProp (LivenessComponent Φ) := by
  intro σ n
  by_cases hex : ∃ σ', AgreeOn n σ σ' ∧ Φ σ'
  · rcases hex with ⟨σ', hag, hΦ'⟩
    exact ⟨σ', hag, fun _ => hΦ'⟩
  · refine ⟨σ, agreeOn_refl n σ, fun hSC => ?_⟩
    exact (hex (hSC n)).elim

/-- A trace property is a safety property iff it equals its `SafetyClosure`. -/
theorem isSafetyProp_iff_eq_safetyClosure {State : Type} (Φ : TraceProp State) :
    IsSafetyProp Φ ↔ Φ = SafetyClosure Φ := by
  constructor
  · intro hS
    funext σ
    apply propext
    constructor
    · intro hΦ n
      exact ⟨σ, agreeOn_refl n σ, hΦ⟩
    · intro hSC
      by_contra hnot
      rcases hS σ hnot with ⟨n, hn⟩
      rcases hSC n with ⟨σ', hag, hΦ'⟩
      exact hn σ' hag hΦ'
  · intro heq
    rw [heq]
    exact isSafetyProp_safetyClosure Φ

/-- **Alpern–Schneider / Pnueli Safety–Liveness Decomposition Theorem:**
Every linear-time trace property `Φ : TraceProp State` equals the intersection of a safety
property `S` and a liveness property `L` (`Φ = fun σ => S σ ∧ L σ`). -/
theorem pnueli77_safety_liveness_decomposition {State : Type} (Φ : TraceProp State) :
    ∃ (S L : TraceProp State),
      IsSafetyProp S ∧ IsLivenessProp L ∧ Φ = (fun σ => S σ ∧ L σ) := by
  refine ⟨SafetyClosure Φ, LivenessComponent Φ,
    isSafetyProp_safetyClosure Φ, isLivenessProp_livenessComponent Φ, ?_⟩
  funext σ
  apply propext
  constructor
  · intro hΦ
    exact ⟨fun n => ⟨σ, agreeOn_refl n σ, hΦ⟩, fun _ => hΦ⟩
  · rintro ⟨hSC, hL⟩
    exact hL hSC

end PNP.Pnueli77TransitionSystemCore
