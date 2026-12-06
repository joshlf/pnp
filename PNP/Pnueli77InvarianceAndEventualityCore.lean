/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import PNP.Pnueli77TransitionSystemCore

/-!
# Pnueli's Deductive Invariance, Wait-For, and Well-Founded Eventuality Rules

This module formalizes the core deductive proof rules of Amir Pnueli, *"The temporal logic of
programs"*, *18th Annual IEEE Symposium on Foundations of Computer Science (FOCS 1977)*,
pp. 46–57 (October 1977), `doi:10.1109/sfcs.1977.32`, establishing both **soundness** over
arbitrary (possibly infinite-state) Fair Transition Systems and **semantic completeness**.

## Contents

1. **Reachability and Finite Traces (`Reachable`, `WaitReach`):**
   Inductive reachability characterization `reachable_iff_exists_run` and `Q`-free wait-region
   reachability `waitReach_iff_exists_run`.
2. **Flagship Theorem 1 — Safety Rules `INV` and `WAIT` (Soundness and Completeness):**
   - **Invariance Rule (`InvPremises`):** Soundness (`pnueli77_inv_sound`) and semantic
     completeness (`pnueli77_inv_complete`, witnessing `I := Reachable S`) over arbitrary state
     spaces, packaged as `pnueli77_inv_sound_and_complete`.
   - **Wait-For / Precedence Rule (`WaitPremises`):** Soundness (`pnueli77_wait_sound`) and
     semantic completeness (`pnueli77_wait_complete`, witnessing `I := Reachable S` and
     `φ := WaitReach S P R`) for `□(P → Q W R)`, packaged as
     `pnueli77_wait_sound_and_complete`.
3. **Flagship Theorem 2 — Eventuality Rule `WELL` (Soundness and Finite-State Completeness):**
   - **Well-Founded Helpful-Justice Rule (`WellPremises`):** Soundness (`pnueli77_well_sound`)
     for arbitrary state spaces and arbitrary well-founded orders `(W, lt)`: every `JustRun`
     satisfies `□(P → ◇Q)`.
   - **Compassion Eventuality Rule (`CompassionPremises`, `pnueli77_compassion_sound`):**
     Soundness of strong-fairness response proofs where a helpful compassionate transition is
     enabled infinitely often along any suffix remaining in `φ ∧ ¬Q`.
   - **Finite-State Semantic Completeness of `WELL` (`pnueli77_eventuality_complete`):**
     For every finite-state, finite-transition FTS (`[Fintype State] [Fintype S.Trans]`), if
     every `JustRun` satisfies `□(P → ◇Q)`, then there exists a natural-number ranking
     `δ : State → ℕ` and helpful-transition map `helpful : ℕ → S.Trans` satisfying all premises
     of `WellPremises S P Q (· < ·) (Reachable S) (WaitReach S P Q) δ helpful`, constructed via
     terminal-SCC peeling and periodic lasso counterexample extraction.

## Prior-Art Context

The invariance (`INV`), wait-for (`WAIT`), and well-founded justice (`WELL`) rules originate
in Pnueli (1977 FOCS, `doi:10.1109/sfcs.1977.32`; 1981 TCS) and were systematically developed
in Manna and Pnueli (1992/1995, *Temporal Verification of Reactive Systems*). Semantic
completeness over arbitrary `State → Prop` assertions (rather than first-order arithmetic
expressibility) follows the standard semantic-completeness tradition in temporal logic and
TLA+ (Lamport 1994), alongside prior Isabelle/HOL, Coq, and Lean mechanizations.
-/

namespace PNP.Pnueli77InvarianceAndEventualityCore

open PNP.Pnueli77TransitionSystemCore

/-! ## Section 1: Reachability and Wait-Region Predicates -/

/-- Inductive set of states reachable from `S.Init` via zero or more `S.AnyStep` transitions. -/
inductive Reachable {State : Type} (S : FTS State) : State → Prop where
  | base {s : State} : S.Init s → Reachable S s
  | step {s s' : State} : Reachable S s → S.AnyStep s s' → Reachable S s'

/-- Every state visited along a valid `Run` is `Reachable`. -/
theorem reachable_of_run {State : Type} {S : FTS State} {σ : Trace State}
    (hrun : Run S σ) (k : ℕ) : Reachable S (σ k) := by
  induction k with
  | zero => exact Reachable.base hrun.1
  | succ k ih => exact Reachable.step ih (hrun.2 k)

/-- A state is `Reachable` iff it appears at some position `k` of some valid infinite `Run`. -/
theorem reachable_iff_exists_run {State : Type} (S : FTS State) (s : State) :
    Reachable S s ↔ ∃ σ k, Run S σ ∧ σ k = s := by
  constructor
  · intro hr
    induction hr with
    | base hinit =>
      exact ⟨fun _ => _, 0, run_const_of_init hinit, rfl⟩
    | step _ hstep ih =>
      rcases ih with ⟨σ, k, hrun, hσk⟩
      refine ⟨fun n => if n ≤ k then σ n else _, k + 1,
        run_override_after hrun (hσk.symm ▸ hstep), ?_⟩
      simp
  · rintro ⟨σ, k, hrun, rfl⟩
    exact reachable_of_run hrun k

/-- States reachable from a reachable `P`-state via an `R`-free finite `AnyStep` path. -/
inductive WaitReach {State : Type} (S : FTS State) (P R : StatePred State) : State → Prop where
  | start {s : State} : Reachable S s → P s → ¬ R s → WaitReach S P R s
  | step {s s' : State} : WaitReach S P R s → S.AnyStep s s' → ¬ R s' → WaitReach S P R s'

/-- Every state in `WaitReach S P R` is `Reachable`. -/
theorem waitReach_reachable {State : Type} {S : FTS State} {P R : StatePred State} {s : State}
    (hw : WaitReach S P R s) : Reachable S s := by
  induction hw with
  | start hr _ _ => exact hr
  | step _ hstep _ ih => exact Reachable.step ih hstep

/-- Every state in `WaitReach S P R` satisfies `¬ R`. -/
theorem waitReach_not_target {State : Type} {S : FTS State} {P R : StatePred State} {s : State}
    (hw : WaitReach S P R s) : ¬ R s := by
  cases hw with
  | start _ _ hnotR => exact hnotR
  | step _ _ hnotR => exact hnotR

/-- Every state in `WaitReach S P R` is witnessed by a valid `Run` that enters `P` at some `k`,
reaches `s` at some `m ≥ k`, and avoids `R` throughout `[k, m]`. -/
theorem waitReach_exists_run {State : Type} {S : FTS State} {P R : StatePred State} {s : State}
    (hw : WaitReach S P R s) :
    ∃ σ k m, Run S σ ∧ k ≤ m ∧ P (σ k) ∧ σ m = s ∧ ∀ j, k ≤ j → j ≤ m → ¬ R (σ j) := by
  induction hw with
  | start hr hP hnotR =>
    rcases (reachable_iff_exists_run S _).mp hr with ⟨σ, k, hrun, hσk⟩
    refine ⟨σ, k, k, hrun, Nat.le_refl k, hσk.symm ▸ hP, hσk, fun j hkj hjk => ?_⟩
    have hjeq : j = k := Nat.le_antisymm hjk hkj
    subst hjeq
    exact hσk.symm ▸ hnotR
  | @step s s' _ hstep hnotR' ih =>
    rcases ih with ⟨σ, k, m, hrun, hkm, hPk, hσm, hnoR⟩
    let σ' : Trace State := fun n => if n ≤ m then σ n else s'
    refine ⟨σ', k, m + 1, run_override_after hrun (hσm.symm ▸ hstep), Nat.le_succ_of_le hkm,
      ?_, ?_, ?_⟩
    · simp only [σ', hkm, ↓reduceIte]
      exact hPk
    · simp [σ']
    · intro j hkj hjm
      by_cases hle : j ≤ m
      · simp only [σ', hle, ↓reduceIte]
        exact hnoR j hkj hle
      · simp only [σ', hle, ↓reduceIte]
        exact hnotR'

/-! ## Section 2: Flagship Theorem 1 — Invariance (`INV`) and Wait-For (`WAIT`) Rules -/

/-- Premises of Pnueli's **Invariance Rule (`INV`)** for proving `□P` using an inductive
strengthening invariant `I`. -/
structure InvPremises {State : Type} (S : FTS State) (P I : StatePred State) : Prop where
  -- Initiation: every initial state satisfies `I`.
  init_imp : ∀ s, S.Init s → I s
  -- Property implication: `I` implies the target safety predicate `P`.
  inv_imp : ∀ s, I s → P s
  -- Consecution: every `AnyStep` preserves `I`.
  consecution : ∀ s s', I s → S.AnyStep s s' → I s'

/-- Construct `InvPremises` by checking consecution only on atomic transitions `S.Step τ`
(stuttering `s' = s` preserves `I` automatically). -/
theorem InvPremises.ofTrans {State : Type} {S : FTS State} {P I : StatePred State}
    (hinit : ∀ s, S.Init s → I s)
    (himp : ∀ s, I s → P s)
    (htrans : ∀ τ s s', I s → S.Step τ s s' → I s') :
    InvPremises S P I where
  init_imp := hinit
  inv_imp := himp
  consecution := by
    intro s s' hI hstep
    rcases hstep with ⟨τ, hτ⟩ | rfl
    · exact htrans τ s s' hI hτ
    · exact hI

/-- Every `Reachable` state satisfies any inductive invariant `I`. -/
theorem invariant_on_reachable {State : Type} {S : FTS State} {I : StatePred State}
    (hinit : ∀ s, S.Init s → I s)
    (hstep : ∀ s s', I s → S.AnyStep s s' → I s')
    {s : State} (hr : Reachable S s) : I s := by
  induction hr with
  | base h => exact hinit _ h
  | step _ hs ih => exact hstep _ _ ih hs

/-- **Soundness of Pnueli's Invariance Rule (`INV`):** if `InvPremises S P I` holds, then every
run of `S` satisfies `□P`. -/
theorem pnueli77_inv_sound {State : Type} {S : FTS State} {P I : StatePred State}
    (h : InvPremises S P I) : ∀ σ, Run S σ → Always (StateP P) σ := by
  intro σ hrun
  rw [always_stateP_iff]
  intro k
  exact h.inv_imp (σ k) (invariant_on_reachable h.init_imp h.consecution (reachable_of_run hrun k))

/-- **Semantic Completeness of Pnueli's Invariance Rule (`INV`):** if every run of `S` satisfies
`□P`, then there exists an inductive invariant `I` (namely `Reachable S`) satisfying
`InvPremises S P I`. -/
theorem pnueli77_inv_complete {State : Type} {S : FTS State} {P : StatePred State}
    (h : ∀ σ, Run S σ → Always (StateP P) σ) : ∃ I, InvPremises S P I := by
  refine ⟨Reachable S, fun _ => Reachable.base, ?_, fun _ _ hr hs => Reachable.step hr hs⟩
  intro s hr
  rcases (reachable_iff_exists_run S s).mp hr with ⟨σ, k, hrun, rfl⟩
  exact (always_stateP_iff P σ).mp (h σ hrun) k

/-- **Soundness and Semantic Completeness of `INV` (Pnueli 1977):** `□P` holds on all runs of
`S` iff there exists an inductive invariant `I` satisfying `InvPremises S P I`. -/
theorem pnueli77_inv_sound_and_complete {State : Type} (S : FTS State) (P : StatePred State) :
    (∀ σ, Run S σ → Always (StateP P) σ) ↔ ∃ I, InvPremises S P I :=
  ⟨pnueli77_inv_complete, fun ⟨_, h⟩ => pnueli77_inv_sound h⟩

/-- Premises of Pnueli's **Wait-For / Precedence Rule (`WAIT`)** for proving `□(P → Q W R)` using
an inductive invariant `I` and waiting invariant `φ`. -/
structure WaitPremises {State : Type} (S : FTS State) (P Q R I φ : StatePred State) : Prop where
  -- Initiation of the supporting inductive invariant `I`.
  init_inv : ∀ s, S.Init s → I s
  -- Consecution of `I`.
  inv_step : ∀ s s', I s → S.AnyStep s s' → I s'
  -- Entry: every reachable `P`-state either satisfies `R` immediately or enters `φ`.
  entry : ∀ s, I s → P s → φ s ∨ R s
  -- Wait implication: every `φ`-state satisfies `Q ∨ R`.
  imp_q : ∀ s, φ s → Q s ∨ R s
  -- Wait consecution: from `φ ∧ ¬R`, every step stays in `φ` or establishes `R`.
  step_wait : ∀ s s', φ s → ¬ R s → S.AnyStep s s' → φ s' ∨ R s'

/-- **Soundness of Pnueli's Wait-For Rule (`WAIT`):** if `WaitPremises S P Q R I φ` holds, then
every run of `S` satisfies `□(P → Q W R)`. -/
theorem pnueli77_wait_sound {State : Type} {S : FTS State} {P Q R I φ : StatePred State}
    (h : WaitPremises S P Q R I φ) :
    ∀ σ, Run S σ →
      Always (fun τ => StateP P τ → WeakUntil (StateP Q) (StateP R) τ) σ := by
  classical
  intro σ hrun k hPk
  have hIk : I (σ k) := invariant_on_reachable h.init_inv h.inv_step (reachable_of_run hrun k)
  have hentry : φ (σ k) ∨ R (σ k) := h.entry (σ k) hIk (by simpa [StateP, shift] using hPk)
  by_cases hexR : ∃ m, R (σ (m + k))
  · left
    let m₀ := Nat.find hexR
    have hm₀R : R (σ (m₀ + k)) := Nat.find_spec hexR
    have hm₀min : ∀ j < m₀, ¬ R (σ (j + k)) := fun j hj => Nat.find_min hexR hj
    have hφ_lt : ∀ j < m₀, φ (σ (j + k)) := by
      intro j
      induction j with
      | zero =>
        intro h0
        have hnotR0 : ¬ R (σ k) := by simpa using hm₀min 0 h0
        simpa using hentry.resolve_right hnotR0
      | succ j ih =>
        intro hj
        have hφj : φ (σ (j + k)) := ih (Nat.lt_of_succ_lt hj)
        have hnotRj : ¬ R (σ (j + k)) := hm₀min j (Nat.lt_of_succ_lt hj)
        have hstep : S.AnyStep (σ (j + k)) (σ (j + 1 + k)) := by
          have hidx : j + k + 1 = j + 1 + k := by omega
          simpa [hidx] using hrun.2 (j + k)
        have hnext := h.step_wait _ _ hφj hnotRj hstep
        exact hnext.resolve_right (hm₀min (j + 1) hj)
    refine ⟨m₀, by simpa [StateP, shift] using hm₀R, fun j hj => ?_⟩
    have hQorR := h.imp_q (σ (j + k)) (hφ_lt j hj)
    have hQj := hQorR.resolve_right (hm₀min j hj)
    simpa [StateP, shift] using hQj
  · right
    have hnoR : ∀ m, ¬ R (σ (m + k)) := fun m hm => hexR ⟨m, hm⟩
    have hφ_all : ∀ m, φ (σ (m + k)) := by
      intro m
      induction m with
      | zero =>
        simpa using hentry.resolve_right (by simpa using hnoR 0)
      | succ m ih =>
        have hstep : S.AnyStep (σ (m + k)) (σ (m + 1 + k)) := by
          have hidx : m + k + 1 = m + 1 + k := by omega
          simpa [hidx] using hrun.2 (m + k)
        exact (h.step_wait _ _ ih (hnoR m) hstep).resolve_right (hnoR (m + 1))
    intro m
    have hQm := (h.imp_q (σ (m + k)) (hφ_all m)).resolve_right (hnoR m)
    simpa [StateP, shift] using hQm

/-- **Semantic Completeness of Pnueli's Wait-For Rule (`WAIT`):** if every run of `S` satisfies
`□(P → Q W R)`, then `I := Reachable S` and `φ := WaitReach S P R` satisfy all premises of
`WaitPremises`. -/
theorem pnueli77_wait_complete {State : Type} {S : FTS State} {P Q R : StatePred State}
    (h : ∀ σ, Run S σ →
      Always (fun τ => StateP P τ → WeakUntil (StateP Q) (StateP R) τ) σ) :
    ∃ I φ, WaitPremises S P Q R I φ := by
  refine ⟨Reachable S, WaitReach S P R, fun _ => Reachable.base,
    fun _ _ hr hs => Reachable.step hr hs, ?_, ?_, ?_⟩
  · intro s hr hP
    by_cases hR : R s
    · exact Or.inr hR
    · exact Or.inl (WaitReach.start hr hP hR)
  · intro s hw
    rcases waitReach_exists_run hw with ⟨σ, k, m, hrun, hkm, hPk, hσm, hnoR⟩
    have hWU := h σ hrun k (by simpa [StateP, shift] using hPk)
    left
    rcases hWU with ⟨r, hRr, hQr⟩ | hA
    · have hgt : m - k < r := by
        by_contra hnot
        have hrle : r + k ≤ m := by omega
        have hRrk : R (σ (r + k)) := by simpa [StateP, shift] using hRr
        exact hnoR (r + k) (Nat.le_add_left k r) hrle hRrk
      have hQmk := hQr (m - k) hgt
      have hsub : m - k + k = m := Nat.sub_add_cancel hkm
      simpa [StateP, shift, hsub, hσm] using hQmk
    · have hQmk := hA (m - k)
      have hsub : m - k + k = m := Nat.sub_add_cancel hkm
      simpa [StateP, shift, hsub, hσm] using hQmk
  · intro s s' hw _ hstep
    by_cases hR' : R s'
    · exact Or.inr hR'
    · exact Or.inl (WaitReach.step hw hstep hR')

/-- **Soundness and Semantic Completeness of `WAIT` (Pnueli 1977):** `□(P → Q W R)` holds on all
runs of `S` iff there exist `I, φ` satisfying `WaitPremises S P Q R I φ`. -/
theorem pnueli77_wait_sound_and_complete {State : Type} (S : FTS State) (P Q R : StatePred State) :
    (∀ σ, Run S σ → Always (fun τ => StateP P τ → WeakUntil (StateP Q) (StateP R) τ) σ) ↔
      ∃ I φ, WaitPremises S P Q R I φ :=
  ⟨pnueli77_wait_complete, fun ⟨_, _, h⟩ => pnueli77_wait_sound h⟩

/-! ## Section 3: Flagship Theorem 2 — Eventuality Rule `WELL` Soundness & Compassion Rule -/

/-- Premises of Pnueli's **Well-Founded Justice Eventuality Rule (`WELL`)** for proving
`□(P → ◇Q)` over all `JustRun`s of `S`. Given a well-founded order `(W, lt)`, an inductive
invariant `I`, a waiting assertion `φ`, a ranking function `δ : State → W`, and a rank-indexed
helpful transition selector `helpful : W → S.Trans`:
- every reachable `P`-state enters `φ ∨ Q`,
- at every `I ∧ φ ∧ ¬Q` state of rank `w = δ s`, `helpful w` is just and enabled,
- every `AnyStep` from `I ∧ φ ∧ ¬Q` either reaches `Q` or stays in `φ` without increasing `δ`,
- every execution of `helpful (δ s)` from `I ∧ φ ∧ ¬Q` either reaches `Q` or strictly decreases
  `δ` while remaining in `φ`. -/
structure WellPremises {State : Type} (S : FTS State) (P Q : StatePred State)
    {W : Type} (lt : W → W → Prop)
    (I φ : StatePred State) (δ : State → W) (helpful : W → S.Trans) : Prop where
  -- The ranking order `(W, lt)` is well-founded.
  wf : WellFounded lt
  -- Initiation of supporting invariant `I`.
  init_inv : ∀ s, S.Init s → I s
  -- Consecution of supporting invariant `I`.
  inv_step : ∀ s s', I s → S.AnyStep s s' → I s'
  -- Entry from `I ∧ P` into `φ ∨ Q`.
  entry : ∀ s, I s → P s → φ s ∨ Q s
  -- The helpful transition for rank `δ s` belongs to `S.Justice`.
  helpful_just : ∀ s, I s → φ s → ¬ Q s → S.Justice (helpful (δ s))
  -- The helpful transition for rank `δ s` is enabled at `s`.
  helpful_enabled : ∀ s, I s → φ s → ¬ Q s → S.Enabled (helpful (δ s)) s
  -- Non-helpful (and arbitrary) steps from `I ∧ φ ∧ ¬Q` never increase rank unless reaching `Q`.
  no_increase : ∀ s s', I s → φ s → ¬ Q s → S.AnyStep s s' →
    Q s' ∨ (φ s' ∧ (lt (δ s') (δ s) ∨ δ s' = δ s))
  -- Executing the helpful transition from `I ∧ φ ∧ ¬Q` either reaches `Q` or strictly lowers rank.
  helpful_decrease : ∀ s s', I s → φ s → ¬ Q s → S.Step (helpful (δ s)) s s' →
    Q s' ∨ (φ s' ∧ lt (δ s') (δ s))

/-- **Soundness of Pnueli's `WELL` Eventuality Rule (Pnueli 1977):** if `WellPremises` holds for
some well-founded `(W, lt)`, `I`, `φ`, `δ`, and `helpful`, then every `JustRun` of `S` satisfies
the response property `□(P → ◇Q)`. -/
theorem pnueli77_well_sound {State W : Type} {S : FTS State} {P Q : StatePred State}
    {lt : W → W → Prop} {I φ : StatePred State} {δ : State → W} {helpful : W → S.Trans}
    (h : WellPremises S P Q lt I φ δ helpful) :
    ∀ σ, JustRun S σ → Response (StateP P) (StateP Q) σ := by
  intro σ hjust
  have hI : ∀ n, I (σ n) := fun n =>
    invariant_on_reachable h.init_inv h.inv_step (reachable_of_run hjust.1 n)
  have key : ∀ w : W, ∀ k : ℕ, φ (σ k) → δ (σ k) = w → ∃ m, Q (σ (m + k)) := by
    intro w
    induction w using h.wf.induction with
    | h w ih =>
      intro k hφk hδk
      by_contra hnoQ
      have hnotQ : ∀ m, ¬ Q (σ (m + k)) := fun m hm => hnoQ ⟨m, hm⟩
      by_cases hdrop : ∃ m, φ (σ (m + k)) ∧ lt (δ (σ (m + k))) w
      · rcases hdrop with ⟨m, hφm, hltm⟩
        rcases ih (δ (σ (m + k))) hltm (m + k) hφm rfl with ⟨r, hQr⟩
        exact hnotQ (r + m) (by simpa [Nat.add_assoc] using hQr)
      · have hconst : ∀ m, φ (σ (m + k)) ∧ δ (σ (m + k)) = w := by
          intro m
          induction m with
          | zero => exact ⟨by simpa using hφk, by simpa using hδk⟩
          | succ m ihm =>
            have hstep : S.AnyStep (σ (m + k)) (σ (m + 1 + k)) := by
              have hidx : m + k + 1 = m + 1 + k := by omega
              simpa [hidx] using hjust.1.2 (m + k)
            have hni := h.no_increase _ _ (hI (m + k)) ihm.1 (hnotQ m) hstep
            rcases hni with hQ' | ⟨hφ', hlt | heq⟩
            · exact (hnotQ (m + 1) hQ').elim
            · exact (hdrop ⟨m + 1, hφ', ihm.2 ▸ hlt⟩).elim
            · exact ⟨hφ', heq.trans ihm.2⟩
        let τ := helpful w
        have hJτ : S.Justice τ := by
          have h0 := h.helpful_just (σ k) (hI k) hφk (by simpa using hnotQ 0)
          simpa [τ, hδk] using h0
        have hEA : EventuallyAlways (StateP (S.Enabled τ)) σ := by
          refine ⟨k, fun m => ?_⟩
          have hm := hconst m
          have hen := h.helpful_enabled (σ (m + k)) (hI (m + k)) hm.1 (hnotQ m)
          simpa [StateP, shift, τ, hm.2] using hen
        have hIO : InfOften (StepP (S.Step τ)) σ := hjust.2 τ hJτ hEA
        rcases (infOften_stepP_iff (S.Step τ) σ).mp hIO k with ⟨n, hkn, hstepτ⟩
        let d := n - k
        have hdk : d + k = n := Nat.sub_add_cancel hkn
        have hd := hconst d
        have hstepτ' : S.Step (helpful (δ (σ (d + k)))) (σ (d + k)) (σ (d + 1 + k)) := by
          have h1 : n + 1 = d + 1 + k := by omega
          rw [hd.2, hdk, ← h1]
          exact hstepτ
        have hdec := h.helpful_decrease _ _ (hI (d + k)) hd.1 (hnotQ d) hstepτ'
        rcases hdec with hQ' | ⟨hφ', hlt⟩
        · exact hnotQ (d + 1) hQ'
        · exact hdrop ⟨d + 1, hφ', hd.2 ▸ hlt⟩
  rw [response_stateP_iff]
  intro k hPk
  rcases h.entry (σ k) (hI k) hPk with hφk | hQk
  · rcases key (δ (σ k)) k hφk rfl with ⟨m, hQm⟩
    exact ⟨m + k, Nat.le_add_left k m, hQm⟩
  · exact ⟨k, Nat.le_refl k, hQk⟩

/-- Premises for a single-step **Compassion (Strong Fairness) Response Rule**: whenever `σ` enters
`φ ∧ ¬Q`, if `φ` is preserved by all transitions until `Q`, a compassionate transition `τ` exits
`φ` directly into `Q`, and every run remaining in `φ ∧ ¬Q` enables `τ` infinitely often, then
every `FairRun` satisfies `□(P → ◇Q)`. -/
structure CompassionPremises {State : Type} (S : FTS State) (P Q I φ : StatePred State)
    (τ : S.Trans) : Prop where
  -- Initiation of supporting invariant `I`.
  init_inv : ∀ s, S.Init s → I s
  -- Consecution of supporting invariant `I`.
  inv_step : ∀ s s', I s → S.AnyStep s s' → I s'
  -- Entry from `I ∧ P` into `φ ∨ Q`.
  entry : ∀ s, I s → P s → φ s ∨ Q s
  -- Wait preservation: while in `I ∧ φ ∧ ¬Q`, every step preserves `φ` or establishes `Q`.
  preserve : ∀ s s', I s → φ s → ¬ Q s → S.AnyStep s s' → φ s' ∨ Q s'
  -- The helpful transition `τ` belongs to `S.Compassion`.
  helpful_comp : S.Compassion τ
  -- Executing `τ` from `I ∧ φ ∧ ¬Q` reaches `Q`.
  helpful_goal : ∀ s s', I s → φ s → ¬ Q s → S.Step τ s s' → Q s'
  -- Any `FairRun` that remains in `φ ∧ ¬Q` from some position `k` onward enables `τ` infinitely
  -- often.
  enabled_io : ∀ σ k, FairRun S σ → (∀ m, φ (σ (m + k)) ∧ ¬ Q (σ (m + k))) →
    InfOften (StateP (S.Enabled τ)) σ

/-- **Soundness of the Compassion Response Rule:** under `CompassionPremises`, every `FairRun`
satisfies `□(P → ◇Q)`. -/
theorem pnueli77_compassion_sound {State : Type} {S : FTS State} {P Q I φ : StatePred State}
    {τ : S.Trans} (h : CompassionPremises S P Q I φ τ) :
    ∀ σ, FairRun S σ → Response (StateP P) (StateP Q) σ := by
  intro σ hfair
  have hI : ∀ n, I (σ n) := fun n =>
    invariant_on_reachable h.init_inv h.inv_step (reachable_of_run hfair.1 n)
  rw [response_stateP_iff]
  intro k hPk
  rcases h.entry (σ k) (hI k) hPk with hφk | hQk
  · by_contra hnoQ
    have hnotQ : ∀ m, ¬ Q (σ (m + k)) := fun m hm =>
      hnoQ ⟨m + k, Nat.le_add_left k m, hm⟩
    have hstay : ∀ m, φ (σ (m + k)) ∧ ¬ Q (σ (m + k)) := by
      intro m
      induction m with
      | zero => exact ⟨by simpa using hφk, hnotQ 0⟩
      | succ m ihm =>
        have hstep : S.AnyStep (σ (m + k)) (σ (m + 1 + k)) := by
          have hidx : m + k + 1 = m + 1 + k := by omega
          simpa [hidx] using hfair.1.2 (m + k)
        have hnext := h.preserve _ _ (hI (m + k)) ihm.1 ihm.2 hstep
        exact ⟨hnext.resolve_right (hnotQ (m + 1)), hnotQ (m + 1)⟩
    have hIOen := h.enabled_io σ k hfair hstay
    have hIOstep := hfair.2.2 τ h.helpful_comp hIOen
    rcases (infOften_stepP_iff (S.Step τ) σ).mp hIOstep k with ⟨n, hkn, hstepτ⟩
    let d := n - k
    have hdk : d + k = n := Nat.sub_add_cancel hkn
    have hstayd := hstay d
    have hQn1 : Q (σ (n + 1)) :=
      h.helpful_goal (σ n) (σ (n + 1)) (hI n) (hdk ▸ hstayd.1) (hdk ▸ hstayd.2) hstepτ
    exact hnoQ ⟨n + 1, Nat.le_succ_of_le hkn, hQn1⟩
  · exact ⟨k, Nat.le_refl k, hQk⟩

/-! ## Section 4: Finite-State Semantic Completeness of `WELL` -/

/-- Reachability inside a restricted subset `U : Finset State` via `S.AnyStep` transitions. -/
inductive ReachIn {State : Type} (S : FTS State) (U : Finset State) : State → State → Prop where
  | refl {x : State} : x ∈ U → ReachIn S U x x
  | step {x y z : State} : ReachIn S U x y → z ∈ U → S.AnyStep y z → ReachIn S U x z

/-- `ReachIn S U` is transitive. -/
theorem ReachIn.trans {State : Type} {S : FTS State} {U : Finset State} {x y z : State}
    (hxy : ReachIn S U x y) (hyz : ReachIn S U y z) : ReachIn S U x z := by
  induction hyz with
  | refl _ => exact hxy
  | step _ hz hstep ih => exact ReachIn.step ih hz hstep

/-- Every node reachable via `ReachIn S U x y` belongs to `U`. -/
theorem ReachIn.right_mem {State : Type} {S : FTS State} {U : Finset State} {x y : State}
    (h : ReachIn S U x y) : y ∈ U := by
  cases h with
  | refl hx => exact hx
  | step _ hz _ => exact hz

/-- A finite `AnyStep`-walk inside `U` is a list of states `w` (all in `U`) whose consecutive
elements satisfy `S.AnyStep`. Here `ValidWalk S U a b w` means `w` is the nonempty list of states
starting at `a` (exclusive) and ending at `b` (or `w = []` when `a = b`), i.e., `a :: w` is a
valid path from `a` to `b` inside `U`. -/
inductive TailWalk {State : Type} (S : FTS State) (U : Finset State) :
    State → State → List State → Prop where
  | nil {x : State} : x ∈ U → TailWalk S U x x []
  | cons {x y z : State} {w : List State} :
      x ∈ U → S.AnyStep x y → TailWalk S U y z w → TailWalk S U x z (y :: w)

/-- Concatenate two `TailWalk`s inside `U`. -/
theorem TailWalk.append {State : Type} {S : FTS State} {U : Finset State}
    {x y z : State} {w₁ w₂ : List State}
    (h₁ : TailWalk S U x y w₁) (h₂ : TailWalk S U y z w₂) :
    TailWalk S U x z (w₁ ++ w₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons hx hxy _ ih => exact TailWalk.cons hx hxy (ih h₂)

/-- Every `ReachIn S U x y` admits an explicit finite `TailWalk S U x y w`. -/
theorem exists_tailWalk_of_reachIn {State : Type} {S : FTS State} {U : Finset State}
    {x y : State} (h : ReachIn S U x y) : ∃ w, TailWalk S U x y w := by
  induction h with
  | refl hx => exact ⟨[], TailWalk.nil hx⟩
  | step hxy hz hstep ih =>
    rcases ih with ⟨w, hw⟩
    exact ⟨w ++ [_], hw.append (TailWalk.cons hxy.right_mem hstep (TailWalk.nil hz))⟩

/-- Every element in `w` of a `TailWalk S U x y w` belongs to `U`. -/
theorem TailWalk.mem_subset {State : Type} {S : FTS State} {U : Finset State}
    {x y : State} {w : List State} (h : TailWalk S U x y w) :
    ∀ s ∈ w, s ∈ U := by
  induction h with
  | nil _ => intro _ hs; simp at hs
  | cons _ _ hrest ih =>
    intro s hs
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs'
    · cases hrest with
      | nil hy => exact hy
      | cons hy _ _ => exact hy
    · exact ih s hs'

/-- Every index `i` of the full walk `x :: w` satisfies `S.AnyStep` to the next state (wrapping
`x` after the last element when `y = x`). -/
theorem TailWalk.getElem_mem {State : Type} {S : FTS State} {U : Finset State}
    {x y : State} {w : List State} (h : TailWalk S U x y w) :
    ∀ i (hi : i < (x :: w).length), (x :: w)[i] ∈ U := by
  induction h with
  | nil hx =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact hx
  | cons hx _ _ ih =>
    intro i hi
    cases i with
    | zero => exact hx
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

/-- Consecutive elements of `x :: w` in a `TailWalk S U x y w` satisfy `S.AnyStep`. -/
theorem TailWalk.step_at {State : Type} {S : FTS State} {U : Finset State}
    {x y : State} {w : List State} (h : TailWalk S U x y w) :
    ∀ i (hi : i + 1 < (x :: w).length), S.AnyStep (x :: w)[i] (x :: w)[i + 1] := by
  induction h with
  | nil _ =>
    intro i hi
    simp at hi
  | cons _ hxy _ ih =>
    intro i hi
    cases i with
    | zero => exact hxy
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

/-- The last element of `x :: w` in a `TailWalk S U x y w` equals `y`. -/
theorem TailWalk.getLast_eq {State : Type} {S : FTS State} {U : Finset State}
    {x y : State} {w : List State} (h : TailWalk S U x y w) :
    (x :: w)[w.length] = y := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ ih => exact ih

/-- For any nonempty finite set `U` and `Nat`-valued score `f`, there exists an element of `U`
minimizing `f`. -/
theorem exists_min_nat {α : Type} (U : Finset α) (hU : U.Nonempty) (f : α → ℕ) :
    ∃ x ∈ U, ∀ y ∈ U, f x ≤ f y := by
  classical
  induction U using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hU).elim
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rcases ih hs with ⟨x, hx, hmin⟩
      by_cases hax : f a ≤ f x
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact Nat.le_refl _
        · exact Nat.le_trans hax (hmin y hys)
      · refine ⟨x, Finset.mem_insert_of_mem hx, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · omega
        · exact hmin y hys
    · have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hsempty
      refine ⟨a, Finset.mem_singleton_self a, fun y hy => ?_⟩
      rw [Finset.mem_singleton.mp hy]

/-- Every nonempty finite subset `U : Finset State` admits a **terminal strongly connected
component** `C ⊆ U`: nonempty, closed under `S.AnyStep` within `U`, and strongly connected inside
`C`. -/
theorem exists_terminal_scc {State : Type} [DecidableEq State] (S : FTS State)
    (U : Finset State) (hU : U.Nonempty) :
    ∃ C : Finset State,
      C.Nonempty ∧
      C ⊆ U ∧
      (∀ x ∈ C, ∀ y ∈ U, S.AnyStep x y → y ∈ C) ∧
      (∀ x ∈ C, ∀ y ∈ C, ReachIn S C x y) := by
  classical
  let R : State → Finset State := fun x => U.filter (fun y => ReachIn S U x y)
  rcases exists_min_nat U hU (fun x => (R x).card) with ⟨x₀, hx₀U, hmin⟩
  let C : Finset State := R x₀
  have hCsub : C ⊆ U := Finset.filter_subset _ U
  have hx₀C : x₀ ∈ C := Finset.mem_filter.mpr ⟨hx₀U, ReachIn.refl hx₀U⟩
  have hclosed : ∀ x ∈ C, ∀ y ∈ U, S.AnyStep x y → y ∈ C := by
    intro x hx y hyU hstep
    have hrx : ReachIn S U x₀ x := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨hyU, ReachIn.step hrx hyU hstep⟩
  have hReq : ∀ x ∈ C, R x = C := by
    intro x hx
    have hrx : ReachIn S U x₀ x := (Finset.mem_filter.mp hx).2
    have hsub : R x ⊆ C := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzU, hxz⟩
      exact Finset.mem_filter.mpr ⟨hzU, hrx.trans hxz⟩
    have hcard : C.card ≤ (R x).card := hmin x (hCsub hx)
    exact Finset.eq_of_subset_of_card_le hsub hcard
  have hreach_in_C : ∀ {x y}, x ∈ C → ReachIn S U x y → ReachIn S C x y := by
    intro x y hx hxy
    induction hxy with
    | refl _ => exact ReachIn.refl hx
    | step hprev hzU hstep ih =>
      exact ReachIn.step ih (hclosed _ ih.right_mem _ hzU hstep) hstep
  refine ⟨C, ⟨x₀, hx₀C⟩, hCsub, hclosed, ?_⟩
  intro x hx y hy
  have hx₀_in_Rx : x₀ ∈ R x := (hReq x hx).symm ▸ hx₀C
  have hxx₀ : ReachIn S U x x₀ := (Finset.mem_filter.mp hx₀_in_Rx).2
  have hx₀y : ReachIn S U x₀ y := (Finset.mem_filter.mp hy).2
  exact hreach_in_C hx (hxx₀.trans hx₀y)

/-- Indexing into `x :: (l₁ ++ l₂)` within the prefix `x :: l₁` agrees with indexing into
`x :: l₁`. -/
theorem getElem_cons_append_left {α : Type} (x : α) (l₁ l₂ : List α) {i : ℕ}
    (hi : i < (x :: l₁).length) :
    (x :: (l₁ ++ l₂))[i]'(by simp at hi ⊢; omega) = (x :: l₁)[i]'hi := by
  cases i with
  | zero => rfl
  | succ i' =>
    simp only [List.getElem_cons_succ]
    exact List.getElem_append_left (by simp at hi; omega)

/-- Indexing into `x :: (l₁ ++ l₂)` past `x :: l₁` agrees with indexing into `l₂`. -/
theorem getElem_cons_append_right {α : Type} (x : α) (l₁ l₂ : List α) {j : ℕ}
    (hj : j < l₂.length) :
    (x :: (l₁ ++ l₂))[l₁.length + 1 + j]'(by simp; omega) = l₂[j]'hj := by
  have hidx : l₁.length + 1 + j = (l₁.length + j) + 1 := by omega
  simp only [hidx, List.getElem_cons_succ]
  have h1 : (l₁ ++ l₂)[l₁.length + j]'(by simp; omega) =
      l₂[l₁.length + j - l₁.length]'(by omega) :=
    List.getElem_append_right (Nat.le_add_right l₁.length j)
  rw [h1]
  simp [Nat.add_sub_cancel_left]

/-- Equal lists have equal elements at every valid index. -/
theorem getElem_congr_list {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h
  rfl

/-- Build a `TailWalk` inside a strongly connected component `C` starting at `curr ∈ C` that
satisfies every transition in a finite list `ts` of just transitions (assuming each `τ ∈ ts` is
either disabled somewhere in `C` or has an internal `Step τ` edge in `C`). -/
theorem exists_fair_walk_for_list {State : Type} (S : FTS State) (C : Finset State)
    (hCsc : ∀ x ∈ C, ∀ y ∈ C, ReachIn S C x y)
    (ts : List S.Trans)
    (hsat : ∀ τ ∈ ts,
      (∃ u ∈ C, ¬ S.Enabled τ u) ∨ (∃ u ∈ C, ∃ v ∈ C, S.Step τ u v)) :
    ∀ curr ∈ C, ∃ next ∈ C, ∃ w : List State,
      TailWalk S C curr next w ∧
      ∀ τ ∈ ts,
        (∃ i, ∃ hi : i < (curr :: w).length, ¬ S.Enabled τ (curr :: w)[i]) ∨
        (∃ i, ∃ hi : i + 1 < (curr :: w).length,
          S.Step τ (curr :: w)[i] (curr :: w)[i + 1]) := by
  induction ts with
  | nil =>
    intro curr hcurr
    exact ⟨curr, hcurr, [], TailWalk.nil hcurr, fun _ h => (List.not_mem_nil h).elim⟩
  | cons τ rest ih =>
    intro curr hcurr
    have hτ := hsat τ List.mem_cons_self
    have hrest : ∀ τ' ∈ rest,
        (∃ u ∈ C, ¬ S.Enabled τ' u) ∨ (∃ u ∈ C, ∃ v ∈ C, S.Step τ' u v) :=
      fun τ' hmem => hsat τ' (List.mem_cons_of_mem τ hmem)
    have hseg : ∃ mid ∈ C, ∃ w₁ : List State,
        TailWalk S C curr mid w₁ ∧
        ((∃ i, ∃ hi : i < (curr :: w₁).length, ¬ S.Enabled τ (curr :: w₁)[i]) ∨
         (∃ i, ∃ hi : i + 1 < (curr :: w₁).length,
            S.Step τ (curr :: w₁)[i] (curr :: w₁)[i + 1])) := by
      rcases hτ with ⟨u, huC, hdis⟩ | ⟨u, huC, v, hvC, hstepτ⟩
      · rcases exists_tailWalk_of_reachIn (hCsc curr hcurr u huC) with ⟨w₁, hw₁⟩
        refine ⟨u, huC, w₁, hw₁, Or.inl ⟨w₁.length, by simp, ?_⟩⟩
        simpa [hw₁.getLast_eq] using hdis
      · rcases exists_tailWalk_of_reachIn (hCsc curr hcurr u huC) with ⟨w₀, hw₀⟩
        have hw₁ : TailWalk S C curr v (w₀ ++ [v]) :=
          hw₀.append (TailWalk.cons huC (S.anyStep_of_step hstepτ) (TailWalk.nil hvC))
        refine ⟨v, hvC, w₀ ++ [v], hw₁, Or.inr ⟨w₀.length, by simp, ?_⟩⟩
        have hget1 : (curr :: (w₀ ++ [v]))[w₀.length]'(by simp; omega) = u := by
          rw [getElem_cons_append_left curr w₀ [v] (by simp), hw₀.getLast_eq]
        have hget2 : (curr :: (w₀ ++ [v]))[w₀.length + 1]'(by simp) = v :=
          getElem_cons_append_right curr w₀ [v] (j := 0) (by simp)
        rw [hget1, hget2]
        exact hstepτ
    rcases hseg with ⟨mid, hmidC, w₁, hw₁, hτsat⟩
    rcases ih hrest mid hmidC with ⟨next, hnextC, w₂, hw₂, hrestsat⟩
    refine ⟨next, hnextC, w₁ ++ w₂, hw₁.append hw₂, ?_⟩
    intro τ' hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rcases hτsat with ⟨i, hi, hdis⟩ | ⟨i, hi, hst⟩
      · left
        refine ⟨i, by simp at hi ⊢; omega, ?_⟩
        rw [getElem_cons_append_left curr w₁ w₂ hi]
        exact hdis
      · right
        refine ⟨i, by simp at hi ⊢; omega, ?_⟩
        rw [getElem_cons_append_left curr w₁ w₂ (by omega),
            getElem_cons_append_left curr w₁ w₂ hi]
        exact hst
    · have hget : ∀ j (hj : j < (mid :: w₂).length),
          (curr :: (w₁ ++ w₂))[w₁.length + j]'(by simp at hj ⊢; omega) = (mid :: w₂)[j]'hj := by
        intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [getElem_cons_append_left curr w₁ w₂ (by simp)]
          exact hw₁.getLast_eq
        | succ j' =>
          have hj' : j' < w₂.length := by simp at hj; omega
          have h := getElem_cons_append_right curr w₁ w₂ hj'
          have hidx : w₁.length + (j' + 1) = w₁.length + 1 + j' := by omega
          simpa [hidx] using h
      rcases hrestsat τ' hmem' with ⟨i, hi, hdis⟩ | ⟨i, hi, hst⟩
      · left
        refine ⟨w₁.length + i, by simp at hi ⊢; omega, ?_⟩
        rw [hget i hi]
        exact hdis
      · right
        refine ⟨w₁.length + i, by simp at hi ⊢; omega, ?_⟩
        have h1 := hget i (by omega)
        have h2 := hget (i + 1) hi
        have hidx : w₁.length + i + 1 = w₁.length + (i + 1) := by omega
        simp only [hidx]
        rw [h1, h2]
        exact hst

/-- **Justice-SCC Lemma (Core of Pnueli's Completeness Proof):**
In a finite-transition FTS where every `JustRun` satisfies `□(P → ◇Q)`, every nonempty strongly
connected subset `C ⊆ WaitReach S P Q` admits a **single helpful just transition `τ`** that is
enabled at every state of `C` and whose every transition from `C` exits `C`. -/
theorem justice_scc_helpful_exists {State : Type}
    (S : FTS State) [Fintype S.Trans] (P Q : StatePred State)
    (hresp : ∀ σ, JustRun S σ → Response (StateP P) (StateP Q) σ)
    (C : Finset State) (hCne : C.Nonempty)
    (hCsub : ∀ s ∈ C, WaitReach S P Q s)
    (hCsc : ∀ x ∈ C, ∀ y ∈ C, ReachIn S C x y) :
    ∃ τ : S.Trans, S.Justice τ ∧ (∀ s ∈ C, S.Enabled τ s) ∧
      (∀ s ∈ C, ∀ s', S.Step τ s s' → s' ∉ C) := by
  classical
  by_contra hno
  have hsat : ∀ τ : S.Trans, S.Justice τ →
      (∃ u ∈ C, ¬ S.Enabled τ u) ∨ (∃ u ∈ C, ∃ v ∈ C, S.Step τ u v) := by
    intro τ hJ
    by_contra hnot
    apply hno
    refine ⟨τ, hJ, ?_, ?_⟩
    · intro s hs
      by_contra hdis
      exact hnot (Or.inl ⟨s, hs, hdis⟩)
    · intro s hs s' hstep hs'C
      exact hnot (Or.inr ⟨s, hs, s', hs'C, hstep⟩)
  rcases hCne with ⟨s₀, hs₀C⟩
  rcases waitReach_exists_run (hCsub s₀ hs₀C) with ⟨σ₀, k₀, p₀, hrun₀, hk₀p₀, hPk₀, hσp₀, hnoQ₀⟩
  let ts : List S.Trans := (Finset.univ.filter S.Justice).toList
  have hts_mem : ∀ τ, S.Justice τ → τ ∈ ts := fun τ hJ =>
    Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hJ⟩)
  have hts_sat : ∀ τ ∈ ts,
      (∃ u ∈ C, ¬ S.Enabled τ u) ∨ (∃ u ∈ C, ∃ v ∈ C, S.Step τ u v) := fun τ hmem =>
    hsat τ (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
  rcases exists_fair_walk_for_list S C hCsc ts hts_sat s₀ hs₀C with ⟨mid, hmidC, w₁, hw₁, hwalksat⟩
  rcases exists_tailWalk_of_reachIn (hCsc mid hmidC s₀ hs₀C) with ⟨w₂, hw₂⟩
  let w : List State := w₁ ++ w₂ ++ [s₀]
  have hw : TailWalk S C s₀ s₀ w :=
    (hw₁.append hw₂).append (TailWalk.cons hs₀C (S.anyStep_refl s₀) (TailWalk.nil hs₀C))
  let cyc : List State := s₀ :: (w₁ ++ w₂)
  have hcyc_len : 0 < cyc.length := by simp [cyc]
  have hcyc_eq : s₀ :: w = cyc ++ [s₀] := by simp [cyc, w, List.cons_append, List.append_assoc]
  have hcyc_mem : ∀ i (hi : i < cyc.length), cyc[i] ∈ C := by
    intro i hi
    have hlt : i < (s₀ :: w).length := by rw [hcyc_eq]; simp; omega
    have hget : (s₀ :: w)[i]'hlt = cyc[i]'hi := by
      rw [getElem_congr_list hcyc_eq hlt (by simp; omega)]
      exact List.getElem_append_left hi
    rw [← hget]
    exact hw.getElem_mem i hlt
  have hcyc_step : ∀ i (hi : i < cyc.length),
      S.AnyStep (cyc[i]'hi) (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ hcyc_len)) := by
    intro i hi
    have hlt : i + 1 < (s₀ :: w).length := by rw [hcyc_eq]; simp; omega
    have hst := hw.step_at i hlt
    have h1 : (s₀ :: w)[i]'(by omega) = cyc[i]'hi := by
      rw [getElem_congr_list hcyc_eq (by omega) (by simp; omega)]
      exact List.getElem_append_left hi
    by_cases hlast : i + 1 < cyc.length
    · have hmod : (i + 1) % cyc.length = i + 1 := Nat.mod_eq_of_lt hlast
      have h2 : (s₀ :: w)[i + 1]'hlt = cyc[i + 1]'hlast := by
        rw [getElem_congr_list hcyc_eq hlt (by simp; omega)]
        exact List.getElem_append_left hlast
      simp only [hmod]
      rw [← h1, ← h2]
      exact hst
    · have heqlen : i + 1 = cyc.length := by omega
      have hmod : (i + 1) % cyc.length = 0 := by rw [heqlen, Nat.mod_self]
      have h2 : (s₀ :: w)[i + 1]'hlt = s₀ := by
        rw [getElem_congr_list hcyc_eq hlt (by simp [heqlen])]
        have hright : (cyc ++ [s₀])[i + 1]'(by simp [heqlen]) =
            [s₀][i + 1 - cyc.length]'(by simp [heqlen]) :=
          List.getElem_append_right (by omega)
        rw [hright]
        simp [heqlen]
      have h0 : cyc[0]'hcyc_len = s₀ := rfl
      simp only [hmod, h0]
      rw [h1, h2] at hst
      exact hst
  let σ : Trace State := fun n =>
    if n < p₀ then σ₀ n else cyc[(n - p₀) % cyc.length]'(Nat.mod_lt _ hcyc_len)
  have hσ_ge : ∀ d, σ (p₀ + d) = cyc[d % cyc.length]'(Nat.mod_lt _ hcyc_len) := by
    intro d
    have hnot : ¬ (p₀ + d < p₀) := by omega
    simp [σ, hnot]
  have hσ_p₀ : σ p₀ = s₀ := by
    have h0 := hσ_ge 0
    simpa [cyc] using h0
  have hrun : Run S σ := by
    constructor
    · by_cases hp0 : 0 < p₀
      · simp [σ, hp0, hrun₀.1]
      · have hp0eq : p₀ = 0 := by omega
        subst hp0eq
        rw [hσ_p₀, ← hσp₀]
        exact hrun₀.1
    · intro n
      by_cases h1 : n + 1 < p₀
      · have h0 : n < p₀ := by omega
        simp only [σ, h0, h1, ↓reduceIte]
        exact hrun₀.2 n
      · by_cases h2 : n < p₀
        · have heq : n + 1 = p₀ := by omega
          have hσn : σ n = σ₀ n := by simp [σ, h2]
          rw [hσn, heq, hσ_p₀, ← hσp₀, ← heq]
          exact hrun₀.2 n
        · have hge : p₀ ≤ n := Nat.le_of_not_lt h2
          let d := n - p₀
          have hn : p₀ + d = n := by omega
          rw [← hn, Nat.add_assoc, hσ_ge d, hσ_ge (d + 1)]
          have hmod : (d + 1) % cyc.length = (d % cyc.length + 1) % cyc.length := by
            simp [Nat.add_mod]
          simp only [hmod]
          exact hcyc_step (d % cyc.length) (Nat.mod_lt _ hcyc_len)
  have hjust : IsJust S σ := by
    intro τ hJ hEA
    have hmem : τ ∈ ts := hts_mem τ hJ
    rcases hwalksat τ hmem with ⟨i, hi, hdis⟩ | ⟨i, hi, hst⟩
    · exfalso
      rcases (eventuallyAlways_stateP_iff (S.Enabled τ) σ).mp hEA with ⟨K, hK⟩
      have hi_cyc : i < cyc.length := by simp [cyc] at hi ⊢; omega
      have hget : cyc[i]'hi_cyc = (s₀ :: w₁)[i]'hi :=
        getElem_cons_append_left s₀ w₁ w₂ hi
      let pos := p₀ + (K * cyc.length + i)
      have hpos_ge : K ≤ pos := by
        have hle : K ≤ K * cyc.length := Nat.le_mul_of_pos_right K hcyc_len
        omega
      have hmod : (K * cyc.length + i) % cyc.length = i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_cyc]
      have hσpos : σ pos = (s₀ :: w₁)[i]'hi := by
        rw [hσ_ge]
        simp only [hmod]
        exact hget
      exact hdis (hσpos ▸ hK pos hpos_ge)
    · rw [infOften_stepP_iff]
      intro K
      have hi1_cyc : i + 1 < cyc.length := by simp [cyc] at hi ⊢; omega
      have hi_cyc : i < cyc.length := by omega
      have hget1 : cyc[i]'hi_cyc = (s₀ :: w₁)[i]'(by omega) :=
        getElem_cons_append_left s₀ w₁ w₂ (by omega)
      have hget2 : cyc[i + 1]'hi1_cyc = (s₀ :: w₁)[i + 1]'hi :=
        getElem_cons_append_left s₀ w₁ w₂ hi
      let pos := p₀ + (K * cyc.length + i)
      have hpos_ge : K ≤ pos := by
        have hle : K ≤ K * cyc.length := Nat.le_mul_of_pos_right K hcyc_len
        omega
      have hmod1 : (K * cyc.length + i) % cyc.length = i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_cyc]
      have hmod2 : (K * cyc.length + i + 1) % cyc.length = i + 1 := by
        have heq : K * cyc.length + i + 1 = K * cyc.length + (i + 1) := by omega
        rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1_cyc]
      have hσ1 : σ pos = (s₀ :: w₁)[i]'(by omega) := by
        rw [hσ_ge]
        simp only [hmod1]
        exact hget1
      have hσ2 : σ (pos + 1) = (s₀ :: w₁)[i + 1]'hi := by
        have hidx : pos + 1 = p₀ + (K * cyc.length + i + 1) := by omega
        rw [hidx, hσ_ge]
        simp only [hmod2]
        exact hget2
      exact ⟨pos, hpos_ge, by rw [hσ1, hσ2]; exact hst⟩
  -- Apply `hresp` at `k₀` to derive a contradiction.
  have hPk₀' : P (σ k₀) := by
    by_cases hlt : k₀ < p₀
    · simp [σ, hlt, hPk₀]
    · have heq : k₀ = p₀ := by omega
      rw [heq, hσ_p₀, ← hσp₀, ← heq]
      exact hPk₀
  rcases (response_stateP_iff P Q σ).mp (hresp σ ⟨hrun, hjust⟩) k₀ hPk₀' with ⟨m, hk₀m, hQm⟩
  by_cases hlt : m < p₀
  · simp only [σ, hlt, ↓reduceIte] at hQm
    exact hnoQ₀ m hk₀m (Nat.le_of_lt hlt) hQm
  · have hge : p₀ ≤ m := Nat.le_of_not_lt hlt
    have hm_eq : p₀ + (m - p₀) = m := by omega
    rw [← hm_eq, hσ_ge] at hQm
    have hmemC := hcyc_mem ((m - p₀) % cyc.length) (Nat.mod_lt _ hcyc_len)
    exact waitReach_not_target (hCsub _ hmemC) hQm

/-- Peeling induction: given any finite subset `U` of `WaitReach S P Q` and a target predicate `T`
such that every `AnyStep` out of `U` enters `T` or stays in `U`, and every nonempty strongly
connected subset of `WaitReach S P Q` admits an exiting helpful just transition, there exist
`δ : State → ℕ` and `helpful : ℕ → S.Trans` satisfying the `WELL` rank conditions on `U` toward
`T`. -/
theorem peel_wait_region {State : Type} [DecidableEq State] (S : FTS State)
    (P Q : StatePred State) (τ₀ : S.Trans)
    (hSCC : ∀ C : Finset State, C.Nonempty → (∀ s ∈ C, WaitReach S P Q s) →
      (∀ x ∈ C, ∀ y ∈ C, ReachIn S C x y) →
      ∃ τ, S.Justice τ ∧ (∀ s ∈ C, S.Enabled τ s) ∧ (∀ s ∈ C, ∀ s', S.Step τ s s' → s' ∉ C)) :
    ∀ n : ℕ, ∀ (T : StatePred State) (U : Finset State), U.card ≤ n →
      (∀ s ∈ U, WaitReach S P Q s) →
      (∀ s ∈ U, ∀ s', S.AnyStep s s' → T s' ∨ s' ∈ U) →
      ∃ (δ : State → ℕ) (helpful : ℕ → S.Trans),
        (∀ s ∈ U, S.Justice (helpful (δ s))) ∧
        (∀ s ∈ U, S.Enabled (helpful (δ s)) s) ∧
        (∀ s ∈ U, ∀ s', S.AnyStep s s' → T s' ∨ (s' ∈ U ∧ δ s' ≤ δ s)) ∧
        (∀ s ∈ U, ∀ s', S.Step (helpful (δ s)) s s' → T s' ∨ (s' ∈ U ∧ δ s' < δ s)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T U hcard _ _
    have hU : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hU
    exact ⟨fun _ => 0, fun _ => τ₀,
      fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim⟩
  | succ n ih =>
    intro T U hcard hUwait hUclosed
    by_cases hUne : U.Nonempty
    · rcases exists_terminal_scc S U hUne with ⟨C, hCne, hCsub, hCclosed, hCsc⟩
      have hCwait : ∀ s ∈ C, WaitReach S P Q s := fun s hs => hUwait s (hCsub hs)
      rcases hSCC C hCne hCwait hCsc with ⟨τC, hJτC, henτC, hexitτC⟩
      let T' : StatePred State := fun s => T s ∨ s ∈ C
      let U' : Finset State := U \ C
      have hU'card : U'.card ≤ n := by
        have hlt : U'.card < U.card := by
          rcases hCne with ⟨c, hcC⟩
          have hcU : c ∈ U := hCsub hcC
          have hsub : U' ⊂ U := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
            have hcU' : c ∈ U' := heq.symm ▸ hcU
            exact (Finset.mem_sdiff.mp hcU').2 hcC
          exact Finset.card_lt_card hsub
        omega
      have hU'wait : ∀ s ∈ U', WaitReach S P Q s := fun s hs =>
        hUwait s (Finset.mem_sdiff.mp hs).1
      have hU'closed : ∀ s ∈ U', ∀ s', S.AnyStep s s' → T' s' ∨ s' ∈ U' := by
        intro s hs s' hstep
        rcases hUclosed s (Finset.mem_sdiff.mp hs).1 s' hstep with hT' | hs'U
        · exact Or.inl (Or.inl hT')
        · by_cases hs'C : s' ∈ C
          · exact Or.inl (Or.inr hs'C)
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨hs'U, hs'C⟩)
      rcases ih T' U' hU'card hU'wait hU'closed with ⟨δ', helpful', hJ', hen', hnoinc', hdec'⟩
      let δ : State → ℕ := fun s => if s ∈ C then 0 else δ' s + 1
      let helpful : ℕ → S.Trans := fun r => match r with | 0 => τC | r' + 1 => helpful' r'
      refine ⟨δ, helpful, ?_, ?_, ?_, ?_⟩
      · intro s hsU
        by_cases hsC : s ∈ C
        · simp [δ, helpful, hsC, hJτC]
        · have hsU' : s ∈ U' := Finset.mem_sdiff.mpr ⟨hsU, hsC⟩
          simp [δ, helpful, hsC, hJ' s hsU']
      · intro s hsU
        by_cases hsC : s ∈ C
        · simp [δ, helpful, hsC, henτC s hsC]
        · have hsU' : s ∈ U' := Finset.mem_sdiff.mpr ⟨hsU, hsC⟩
          simp [δ, helpful, hsC, hen' s hsU']
      · intro s hsU s' hstep
        by_cases hsC : s ∈ C
        · rcases hUclosed s hsU s' hstep with hT' | hs'U
          · exact Or.inl hT'
          · have hs'C : s' ∈ C := hCclosed s hsC s' hs'U hstep
            exact Or.inr ⟨hs'U, by simp [δ, hsC, hs'C]⟩
        · have hsU' : s ∈ U' := Finset.mem_sdiff.mpr ⟨hsU, hsC⟩
          rcases hnoinc' s hsU' s' hstep with (hT' | hs'C) | ⟨hs'U', hle⟩
          · exact Or.inl hT'
          · exact Or.inr ⟨hCsub hs'C, by simp [δ, hsC, hs'C]⟩
          · have hs'notC : s' ∉ C := (Finset.mem_sdiff.mp hs'U').2
            refine Or.inr ⟨(Finset.mem_sdiff.mp hs'U').1, ?_⟩
            simp [δ, hsC, hs'notC]
            omega
      · intro s hsU s' hstep
        by_cases hsC : s ∈ C
        · have hstepC : S.Step τC s s' := by simpa [δ, helpful, hsC] using hstep
          have hs'notC : s' ∉ C := hexitτC s hsC s' hstepC
          rcases hUclosed s hsU s' (S.anyStep_of_step hstepC) with hT' | hs'U
          · exact Or.inl hT'
          · exact (hs'notC (hCclosed s hsC s' hs'U (S.anyStep_of_step hstepC))).elim
        · have hsU' : s ∈ U' := Finset.mem_sdiff.mpr ⟨hsU, hsC⟩
          have hstep' : S.Step (helpful' (δ' s)) s s' := by simpa [δ, helpful, hsC] using hstep
          rcases hdec' s hsU' s' hstep' with (hT' | hs'C) | ⟨hs'U', hlt⟩
          · exact Or.inl hT'
          · exact Or.inr ⟨hCsub hs'C, by simp [δ, hsC, hs'C]⟩
          · have hs'notC : s' ∉ C := (Finset.mem_sdiff.mp hs'U').2
            refine Or.inr ⟨(Finset.mem_sdiff.mp hs'U').1, ?_⟩
            simp [δ, hsC, hs'notC]
            omega
    · have hU : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
      subst hU
      exact ⟨fun _ => 0, fun _ => τ₀,
        fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim⟩

/-- **Finite-State Semantic Completeness of Pnueli's `WELL` Eventuality Rule:**
For any finite-state, finite-transition FTS (`[Fintype State] [Fintype S.Trans] [Nonempty S.Trans]`),
if every `JustRun` satisfies `□(P → ◇Q)`, then there exist a natural-number ranking function
`δ : State → ℕ` and a rank-indexed helpful transition selector `helpful : ℕ → S.Trans` satisfying
all premises of `WellPremises S P Q (· < ·) (Reachable S) (WaitReach S P Q) δ helpful`. -/
theorem pnueli77_eventuality_complete {State : Type} [Fintype State] [DecidableEq State]
    (S : FTS State) [Fintype S.Trans] [Nonempty S.Trans]
    (P Q : StatePred State)
    (hresp : ∀ σ, JustRun S σ → Response (StateP P) (StateP Q) σ) :
    ∃ (δ : State → ℕ) (helpful : ℕ → S.Trans),
      WellPremises S P Q (· < ·) (Reachable S) (WaitReach S P Q) δ helpful := by
  classical
  let τ₀ : S.Trans := Classical.arbitrary S.Trans
  let U : Finset State := Finset.univ.filter (fun s => WaitReach S P Q s)
  have hUmem : ∀ s, s ∈ U ↔ WaitReach S P Q s := fun s => by simp [U]
  have hUwait : ∀ s ∈ U, WaitReach S P Q s := fun s hs => (hUmem s).mp hs
  have hUclosed : ∀ s ∈ U, ∀ s', S.AnyStep s s' → Q s' ∨ s' ∈ U := by
    intro s hs s' hstep
    by_cases hQ' : Q s'
    · exact Or.inl hQ'
    · exact Or.inr ((hUmem s').mpr (WaitReach.step ((hUmem s).mp hs) hstep hQ'))
  have hSCC : ∀ C : Finset State, C.Nonempty → (∀ s ∈ C, WaitReach S P Q s) →
      (∀ x ∈ C, ∀ y ∈ C, ReachIn S C x y) →
      ∃ τ, S.Justice τ ∧ (∀ s ∈ C, S.Enabled τ s) ∧ (∀ s ∈ C, ∀ s', S.Step τ s s' → s' ∉ C) :=
    fun C hCne hCsub hCsc => justice_scc_helpful_exists S P Q hresp C hCne hCsub hCsc
  rcases peel_wait_region S P Q τ₀ hSCC U.card Q U (Nat.le_refl _) hUwait hUclosed with
    ⟨δ, helpful, hJ, hen, hnoinc, hdec⟩
  refine ⟨δ, helpful, ?_⟩
  exact
    { wf := Nat.lt_wfRel.wf
      init_inv := fun _ => Reachable.base
      inv_step := fun _ _ hr hs => Reachable.step hr hs
      entry := fun s hr hP => by
        by_cases hQ : Q s
        · exact Or.inr hQ
        · exact Or.inl (WaitReach.start hr hP hQ)
      helpful_just := fun s _ hw _ => hJ s ((hUmem s).mpr hw)
      helpful_enabled := fun s _ hw _ => hen s ((hUmem s).mpr hw)
      no_increase := fun s s' _ hw _ hstep => by
        rcases hnoinc s ((hUmem s).mpr hw) s' hstep with hQ' | ⟨hs'U, hle⟩
        · exact Or.inl hQ'
        · refine Or.inr ⟨(hUmem s').mp hs'U, ?_⟩
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr heq
      helpful_decrease := fun s s' _ hw _ hstep => by
        rcases hdec s ((hUmem s).mpr hw) s' hstep with hQ' | ⟨hs'U, hlt⟩
        · exact Or.inl hQ'
        · exact Or.inr ⟨(hUmem s').mp hs'U, hlt⟩ }

/-- **Finite-State Soundness and Completeness of `WELL` (Pnueli 1977):**
In any finite-state, finite-transition FTS with at least one transition, every `JustRun`
satisfies `□(P → ◇Q)` iff there exist an inductive invariant `I`, wait assertion `φ`,
natural-number ranking `δ`, and helpful transition selector `helpful` satisfying
`WellPremises S P Q (· < ·) I φ δ helpful`. -/
theorem pnueli77_eventuality_sound_and_complete {State : Type} [Fintype State] [DecidableEq State]
    (S : FTS State) [Fintype S.Trans] [Nonempty S.Trans] (P Q : StatePred State) :
    (∀ σ, JustRun S σ → Response (StateP P) (StateP Q) σ) ↔
      ∃ (I φ : StatePred State) (δ : State → ℕ) (helpful : ℕ → S.Trans),
        WellPremises S P Q (· < ·) I φ δ helpful := by
  constructor
  · intro h
    rcases pnueli77_eventuality_complete S P Q h with ⟨δ, helpful, hw⟩
    exact ⟨Reachable S, WaitReach S P Q, δ, helpful, hw⟩
  · rintro ⟨_, _, _, _, hw⟩
    exact pnueli77_well_sound hw

end PNP.Pnueli77InvarianceAndEventualityCore

