/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import PNP.LinWonhamObservabilityNormalityCore
import PNP.Post43WordProblemAndSharpnessTheorem

/-!
# Rudie–Wonham (1992) Decentralized Co-Observability & Tripakis (2004) Undecidability

This module formalizes decentralized supervisory control under partial observation, the Post
Correspondence Problem (PCP) undecidability foundation, and the undecidability of regular
decentralized control and joint observability:

1. **Rudie–Wonham (1992) Decentralized Co-Observability (`doi:10.1109/9.173140`):**
   - `n`-agent conjunctive decentralized supervisors (`DecentSupervisorFam`, `conjSupervisor`)
     with local controllable sets `Σc : Fin n → Set α` and local observable sets
     `Σo : Fin n → Finset α`.
   - Co-observability (`IsCoObservable`), equivalence to its contrapositive form
     (`isCoObservable_iff_contrapositive`), collapse to Lin–Wonham (1988) observability for `n = 1`
     (`isCoObservable_one_iff_isObservable`), and the **Rudie–Wonham Decentralized Supervisor
     Existence Theorem** (`rw92_decentralized_supervisor_existence`).
   - Strict separation between `2`-agent co-observability and single-agent observability
     (`rw92_two_agent_strictly_stronger_than_single_agent`), plus the blocking-range minimal
     supervisor sharpness contrast (`rw92_blocking_range_minimal_supervisor`).
2. **Post Correspondence Problem (PCP) Undecidability (`pcp_nat_undecidable`,
   `pcp_bool_undecidable`):**
   - Constructive computable reduction from the tracked Post (1943) Semi-Thue word problem
     (`PNP.Post43.post43_semiThue_word_problem_undecidable`) to PCP with strictly nonempty tiles
     over `ℕ` (`pcpOfSemiThue`) and binary alphabet `Bool` (`encodePCPToBool`), yielding
     promise-problem undecidability for nonempty all-nonempty binary PCP instances.
3. **Tripakis (2004) Undecidability of Decentralized Observation & Control on Regular Languages
   (`doi:10.1016/j.ipl.2004.01.004`):**
   - Inductive PCP prefix-cancellation reachability characterization (`PCPReach`,
     `pcpReach_nil_iff_pcpHasSolution`).
   - Concrete fixed-alphabet regular-language reduction (`TripEvent`, explicit `RegularExpression`
     realizations proving `Language.IsRegular` for every language in the construction) reducing
     binary PCP to both `2`-agent joint observability (`tripakis04_joint_observability_iff_not_pcp`)
     and nonblocking `2`-controller decentralized supervisory control
     (`tripakis04_decentralized_control_iff_not_pcp`), proving both problems undecidable on
     regular languages (`tripakis04_regular_joint_observability_undecidable`,
     `tripakis04_regular_decentralized_control_undecidable`).
-/

set_option autoImplicit false

namespace PNP.RudieWonhamTripakisDecentralizedControl

open PNP.RamadgeWonhamControllabilityCore
open PNP.LinWonhamObservabilityNormalityCore
open PNP.Post43

/-! ## Section 1: Rudie–Wonham (1992) Decentralized Supervisory Control & Co-Observability -/

section DecentralizedControl

variable {α : Type*} [DecidableEq α]

/-- System-wide uncontrollable event set for an `n`-agent decentralized architecture with local
controllable event sets `Σc : Fin n → Set α`: an event is uncontrollable iff no agent can control
it. -/
def systemUnctrl {n : ℕ} (Ec : Fin n → Set α) : Set α :=
  { σ | ∀ i : Fin n, σ ∉ Ec i }

/-- An `n`-agent family of locally admissible, locally feasible partial-observation supervisors:
agent `i` can only disable events in `Σc i` (so `(Σc i)ᶜ ⊆ enable s`) and its control decision
depends solely on `proj (Σo i) s`. -/
structure DecentSupervisorFam (n : ℕ) (α : Type*) [DecidableEq α]
    (Ec : Fin n → Set α) (Eo : Fin n → Finset α) where
  -- Local supervisor for agent `i : Fin n`.
  localSup : (i : Fin n) → PartialObsSupervisor α (Ec i)ᶜ (Eo i)

/-- Conjunctive fusion (`⋀_i f_i`) of an `n`-agent decentralized supervisor family: an event is
enabled globally iff every agent enables it. -/
def conjSupervisor {n : ℕ} {Ec : Fin n → Set α} {Eo : Fin n → Finset α}
    (fam : DecentSupervisorFam n α Ec Eo) : Supervisor α (systemUnctrl Ec) where
  enable s := ⋂ i : Fin n, (fam.localSup i).enable s
  admissible s _ hσ := Set.mem_iInter.mpr fun i => (fam.localSup i).admissible s (hσ i)

/-- **Rudie–Wonham (1992) Co-Observability:** a language `K` is co-observable with respect to
`(L, Σc, Σo)` when whenever `s ∈ prefixClosure K` has an illegal extension
`s ++ [σ] ∈ L \ prefixClosure K`, at least one agent `i` controlling `σ` (`σ ∈ Σc i`) can
distinguish `s` from every trace `s' ∈ prefixClosure K` that legally continues with `σ`. -/
def IsCoObservable {n : ℕ} (L : DESLang α) (Ec : Fin n → Set α) (Eo : Fin n → Finset α)
    (K : DESLang α) : Prop :=
  ∀ s ∈ prefixClosure K, ∀ σ : α,
    s ++ [σ] ∈ L → s ++ [σ] ∉ prefixClosure K →
      ∃ i : Fin n, σ ∈ Ec i ∧
        ∀ s' ∈ prefixClosure K, proj (Eo i) s' = proj (Eo i) s → s' ++ [σ] ∉ prefixClosure K

/-- Contrapositive form of Rudie–Wonham (1992) co-observability: if for every agent `i`
controlling `σ` there is a `proj (Σo i)`-indistinguishable `s' ∈ prefixClosure K` allowing `σ`,
then `s ++ [σ] ∈ prefixClosure K` (assuming `s ++ [σ] ∈ L`). -/
theorem isCoObservable_iff_contrapositive {n : ℕ} {L K : DESLang α}
    {Ec : Fin n → Set α} {Eo : Fin n → Finset α} :
    IsCoObservable L Ec Eo K ↔
      ∀ s ∈ prefixClosure K, ∀ σ : α, s ++ [σ] ∈ L →
        (∀ i : Fin n, σ ∈ Ec i →
          ∃ s' ∈ prefixClosure K, proj (Eo i) s' = proj (Eo i) s ∧ s' ++ [σ] ∈ prefixClosure K) →
        s ++ [σ] ∈ prefixClosure K := by
  constructor
  · intro hco s hs σ hsL hall
    by_contra hnot
    rcases hco s hs σ hsL hnot with ⟨i, hσi, hforbid⟩
    rcases hall i hσi with ⟨s', hs', hproj, hs'σ⟩
    exact hforbid s' hs' hproj hs'σ
  · intro hcontra s hs σ hsL hnot
    by_contra hnone
    push Not at hnone
    exact hnot (hcontra s hs σ hsL hnone)

/-- Co-observability implies controllability with respect to `systemUnctrl Σc`. -/
theorem isControllable_of_isCoObservable {n : ℕ} {L K : DESLang α}
    {Ec : Fin n → Set α} {Eo : Fin n → Finset α}
    (hco : IsCoObservable L Ec Eo K) :
    IsControllable L (systemUnctrl Ec) K := by
  intro s hs σ hσ hsL
  by_contra hnot
  rcases hco s hs σ hsL hnot with ⟨i, hσi, _⟩
  exact hσ i hσi

/-- For `n = 1` agent, co-observability collapses identically to Lin–Wonham (1988)
controllability + observability. -/
theorem isCoObservable_one_iff_isObservable {L K : DESLang α}
    {Ec : Fin 1 → Set α} {Eo : Fin 1 → Finset α} :
    IsCoObservable L Ec Eo K ↔
      IsControllable L (systemUnctrl Ec) K ∧
      IsObservable L (systemUnctrl Ec) (Eo 0) K := by
  constructor
  · intro hco
    refine ⟨isControllable_of_isCoObservable hco, ?_⟩
    intro s s' σ _ hproj _ hsσ hs' hs'L
    by_contra hnot
    rcases hco s' hs' σ hs'L hnot with ⟨i, _, hforbid⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact hforbid s (by
      rcases hsσ with ⟨v, hv⟩
      exact ⟨[σ] ++ v, by simpa [List.append_assoc] using hv⟩) hproj hsσ
  · rintro ⟨hctrl, hobs⟩ s hs σ hsL hnot
    have hnotuc : σ ∉ systemUnctrl Ec := fun huc => hnot (hctrl s hs σ huc hsL)
    have hσ0 : σ ∈ Ec 0 := by
      by_contra h0
      apply hnotuc
      intro i
      rw [Fin.eq_zero i]
      exact h0
    refine ⟨0, hσ0, fun s' hs' hproj hs'σ => ?_⟩
    exact hnot (hobs s' s σ hnotuc hproj hs' hs'σ hs hsL)

/-- Canonical Rudie–Wonham decentralized supervisor family realizing a prefix-closed co-observable
specification `K`. -/
def canonicalDecentSupFam {n : ℕ} (Ec : Fin n → Set α) (Eo : Fin n → Finset α)
    (K : DESLang α) : DecentSupervisorFam n α Ec Eo where
  localSup i :=
    { enable := fun s => (Ec i)ᶜ ∪ { σ | ∃ s' ∈ K, proj (Eo i) s' = proj (Eo i) s ∧ s' ++ [σ] ∈ K }
      admissible := fun _ _ hσ => Or.inl hσ
      feasible := fun _ _ hproj => by simp [hproj] }

/-- **Rudie–Wonham (1992) Decentralized Supervisor Existence Theorem:**
Let `L` be a plant language and `K ⊆ L` be nonempty. There exists an `n`-agent locally admissible,
locally feasible decentralized supervisor family `fam` with
`closedLoopLang L (conjSupervisor fam) = K` iff `K` is prefix-closed, controllable with respect to
`systemUnctrl Σc`, and co-observable with respect to `(L, Σc, Σo)`. -/
theorem rw92_decentralized_supervisor_existence {n : ℕ} {L K : DESLang α}
    {Ec : Fin n → Set α} {Eo : Fin n → Finset α}
    (hKsub : K ⊆ L) (hKne : K.Nonempty) :
    (∃ fam : DecentSupervisorFam n α Ec Eo, closedLoopLang L (conjSupervisor fam) = K) ↔
      IsPrefixClosed K ∧ IsControllable L (systemUnctrl Ec) K ∧ IsCoObservable L Ec Eo K := by
  constructor
  · rintro ⟨fam, rfl⟩
    refine ⟨isPrefixClosed_closedLoopLang _, isControllable_closedLoopLang _, ?_⟩
    have hpc : IsPrefixClosed (closedLoopLang L (conjSupervisor fam)) :=
      isPrefixClosed_closedLoopLang (conjSupervisor fam)
    intro s hs σ hsL hnot
    rw [hpc.prefixClosure_eq] at hs hnot ⊢
    have hnotEn : σ ∉ (conjSupervisor fam).enable s := fun hσ =>
      hnot (closedLoopLang.snoc hs hσ hsL)
    simp only [conjSupervisor, Set.mem_iInter, not_forall] at hnotEn
    rcases hnotEn with ⟨i, hi⟩
    have hσc : σ ∈ Ec i := by
      by_contra hnc
      exact hi ((fam.localSup i).admissible s hnc)
    refine ⟨i, hσc, fun s' _ hproj hs'σ => ?_⟩
    have hσ' : σ ∈ (conjSupervisor fam).enable s' := (closedLoopLang_dropLast hs'σ).2
    have hσ'i : σ ∈ (fam.localSup i).enable s' := Set.mem_iInter.mp hσ' i
    rw [(fam.localSup i).feasible s' s hproj] at hσ'i
    exact hi hσ'i
  · rintro ⟨hKpc, _, hKco⟩
    refine ⟨canonicalDecentSupFam Ec Eo K, ?_⟩
    apply Set.Subset.antisymm
    · intro w hw
      induction hw with
      | nil _ => exact hKpc.nil_mem hKne
      | snoc _ hσ hsL ih =>
        rename_i s σ _
        by_contra hnot
        have hco' := hKco s (subset_prefixClosure K ih) σ hsL
          (by rwa [hKpc.prefixClosure_eq])
        rcases hco' with ⟨i, hσc, hforbid⟩
        have hσi := Set.mem_iInter.mp hσ i
        rcases hσi with hnc | ⟨s', hs'K, hproj, hs'σ⟩
        · exact hnc hσc
        · exact hforbid s' (subset_prefixClosure K hs'K) hproj (subset_prefixClosure K hs'σ)
    · intro w hw
      induction w using List.reverseRecOn with
      | nil => exact closedLoopLang.nil (hKsub hw)
      | append_singleton s σ ih =>
        have hsK : s ∈ K := hKpc (s ++ [σ]) hw s ⟨[σ], rfl⟩
        have hσ : σ ∈ (conjSupervisor (canonicalDecentSupFam Ec Eo K)).enable s :=
          Set.mem_iInter.mpr fun _ => Or.inr ⟨s, hsK, rfl, hw⟩
        exact closedLoopLang.snoc (ih hsK) hσ (hKsub hw)

/-- **Blocking-Range Minimal Supervisor Sharpness (Contrast with Nonblocking Undecidability):**
For any prefix-closed lower/upper specification pair `A ⊆ E ⊆ L`, there exists an `n`-agent
conjunctive decentralized supervisor family `fam` with
`A ⊆ closedLoopLang L (conjSupervisor fam) ⊆ E` iff the canonical minimal family
`canonicalDecentSupFam Σc Σo A` satisfies
`closedLoopLang L (conjSupervisor (canonicalDecentSupFam Σc Σo A)) ⊆ E`. -/
theorem rw92_blocking_range_minimal_supervisor {n : ℕ} {L A E : DESLang α}
    {Ec : Fin n → Set α} {Eo : Fin n → Finset α}
    (hApc : IsPrefixClosed A) (hAL : A ⊆ L) :
    (∃ fam : DecentSupervisorFam n α Ec Eo,
        A ⊆ closedLoopLang L (conjSupervisor fam) ∧
        closedLoopLang L (conjSupervisor fam) ⊆ E) ↔
      closedLoopLang L (conjSupervisor (canonicalDecentSupFam Ec Eo A)) ⊆ E := by
  have hAmin : A ⊆ closedLoopLang L (conjSupervisor (canonicalDecentSupFam Ec Eo A)) := by
    intro w hw
    induction w using List.reverseRecOn with
    | nil => exact closedLoopLang.nil (hAL hw)
    | append_singleton s σ ih =>
      have hsA : s ∈ A := hApc (s ++ [σ]) hw s ⟨[σ], rfl⟩
      exact closedLoopLang.snoc (ih hsA)
        (Set.mem_iInter.mpr fun _ => Or.inr ⟨s, hsA, rfl, hw⟩) (hAL hw)
  constructor
  · rintro ⟨fam, hAfam, hfamE⟩
    have hmono : ∀ s, (conjSupervisor (canonicalDecentSupFam Ec Eo A)).enable s ⊆
        (conjSupervisor fam).enable s := by
      intro s σ hσ
      apply Set.mem_iInter.mpr
      intro i
      rcases Set.mem_iInter.mp hσ i with hnc | ⟨s', _, hproj, hs'σ⟩
      · exact (fam.localSup i).admissible s hnc
      · have hcl : s' ++ [σ] ∈ closedLoopLang L (conjSupervisor fam) := hAfam hs'σ
        have hσ' : σ ∈ (fam.localSup i).enable s' :=
          Set.mem_iInter.mp (closedLoopLang_dropLast hcl).2 i
        rwa [(fam.localSup i).feasible s' s hproj] at hσ'
    exact (closedLoopLang_mono hmono).trans hfamE
  · intro hminE
    exact ⟨canonicalDecentSupFam Ec Eo A, hAmin, hminE⟩

end DecentralizedControl

/-! ## Section 2: Concrete 2-Agent vs. 1-Agent Co-Observability Separation Witness -/

section CoObsSeparationWitness

/-- Three-event alphabet for the 2-agent co-observability separation witness. -/
inductive CoObsEvent : Type
  | a
  | b
  | c
  deriving DecidableEq, Repr

/-- Plant language `L = {[], [a], [b], [c], [a, c], [b, c]}`. -/
def coObsPlantL : DESLang CoObsEvent :=
  { w | w = [] ∨ w = [.a] ∨ w = [.b] ∨ w = [.c] ∨ w = [.a, .c] ∨ w = [.b, .c] }

/-- Specification `K = {[], [a], [b], [c]}` forbidding `[a, c]` and `[b, c]` while allowing `[c]`. -/
def coObsSpecK : DESLang CoObsEvent :=
  { w | w = [] ∨ w = [.a] ∨ w = [.b] ∨ w = [.c] }

/-- Two-agent controllable sets: both agents control `{c}`. -/
def coObsCtrl : Fin 2 → Set CoObsEvent := fun _ => { CoObsEvent.c }

/-- Two-agent observable sets: agent `0` observes `{a}` and agent `1` observes `{b}`. -/
def coObsObs : Fin 2 → Finset CoObsEvent
  | ⟨0, _⟩ => { CoObsEvent.a }
  | ⟨1, _⟩ => { CoObsEvent.b }

private theorem coObsSpecK_isPrefixClosed : IsPrefixClosed coObsSpecK := by
  intro w hw u hu
  rcases hu with ⟨v, rfl⟩
  rcases hw with h | h | h | h
  · rcases List.append_eq_nil_iff.mp h with ⟨rfl, _⟩; exact Or.inl rfl
  · cases u with
    | nil => exact Or.inl rfl
    | cons x u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      rcases List.append_eq_nil_iff.mp h' with ⟨rfl, _⟩
      exact Or.inr (Or.inl rfl)
  · cases u with
    | nil => exact Or.inl rfl
    | cons x u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      rcases List.append_eq_nil_iff.mp h' with ⟨rfl, _⟩
      exact Or.inr (Or.inr (Or.inl rfl))
  · cases u with
    | nil => exact Or.inl rfl
    | cons x u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      rcases List.append_eq_nil_iff.mp h' with ⟨rfl, _⟩
      exact Or.inr (Or.inr (Or.inr rfl))

/-- **Strict 2-Agent vs. 1-Agent Separation (`rw92_two_agent_strictly_stronger_than_single_agent`):**
`coObsSpecK` is co-observable for `(Σo₀ = {a}, Σo₁ = {b})` (hence realizable by a 2-agent
decentralized supervisor), yet observable for NEITHER agent `0` alone nor agent `1` alone. -/
theorem rw92_two_agent_strictly_stronger_than_single_agent :
    IsCoObservable coObsPlantL coObsCtrl coObsObs coObsSpecK ∧
    ¬ IsObservable coObsPlantL (systemUnctrl coObsCtrl) (coObsObs 0) coObsSpecK ∧
    ¬ IsObservable coObsPlantL (systemUnctrl coObsCtrl) (coObsObs 1) coObsSpecK := by
  have hco : IsCoObservable coObsPlantL coObsCtrl coObsObs coObsSpecK := by
    intro s hs σ hsL hnot
    rw [coObsSpecK_isPrefixClosed.prefixClosure_eq] at hs hnot ⊢
    rcases hs with rfl | rfl | rfl | rfl <;> cases σ
    · exfalso; exact hnot (Or.inr (Or.inl rfl))
    · exfalso; exact hnot (Or.inr (Or.inr (Or.inl rfl)))
    · exfalso; exact hnot (Or.inr (Or.inr (Or.inr rfl)))
    · exfalso; simp [coObsPlantL] at hsL
    · exfalso; simp [coObsPlantL] at hsL
    · refine ⟨0, rfl, fun s' hs' hproj hs'σ => ?_⟩
      rcases hs' with rfl | rfl | rfl | rfl
      · simp [proj, coObsObs] at hproj
      · simp [coObsSpecK] at hs'σ
      · simp [proj, coObsObs] at hproj
      · simp [proj, coObsObs] at hproj
    · exfalso; simp [coObsPlantL] at hsL
    · exfalso; simp [coObsPlantL] at hsL
    · refine ⟨1, rfl, fun s' hs' hproj hs'σ => ?_⟩
      rcases hs' with rfl | rfl | rfl | rfl
      · simp [proj, coObsObs] at hproj
      · simp [proj, coObsObs] at hproj
      · simp [coObsSpecK] at hs'σ
      · simp [proj, coObsObs] at hproj
    · exfalso; simp [coObsPlantL] at hsL
    · exfalso; simp [coObsPlantL] at hsL
    · exfalso; simp [coObsPlantL] at hsL
  have hnot0 : ¬ IsObservable coObsPlantL (systemUnctrl coObsCtrl) (coObsObs 0) coObsSpecK := by
    intro hobs
    have hnotuc : CoObsEvent.c ∉ systemUnctrl coObsCtrl := fun h => h 0 rfl
    have hbc : [CoObsEvent.b, CoObsEvent.c] ∈ coObsSpecK :=
      (isObservable_iff_of_prefixClosed coObsSpecK_isPrefixClosed).mp hobs
        [] [.b] .c hnotuc (by decide)
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    rcases hbc with h | h | h | h <;> cases h
  have hnot1 : ¬ IsObservable coObsPlantL (systemUnctrl coObsCtrl) (coObsObs 1) coObsSpecK := by
    intro hobs
    have hnotuc : CoObsEvent.c ∉ systemUnctrl coObsCtrl := fun h => h 1 rfl
    have hac : [CoObsEvent.a, CoObsEvent.c] ∈ coObsSpecK :=
      (isObservable_iff_of_prefixClosed coObsSpecK_isPrefixClosed).mp hobs
        [] [.a] .c hnotuc (by decide)
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    rcases hac with h | h | h | h <;> cases h
  exact ⟨hco, hnot0, hnot1⟩

end CoObsSeparationWitness

/-! ## Section 3: Post Correspondence Problem (PCP) Undecidability from `Post43` -/

section PCPUndecidability

/-- A finite Post Correspondence Problem (PCP) instance over alphabet `α`: a finite list of
`(top, bottom)` domino pairs. -/
abbrev PCPInstance (α : Type*) : Type _ :=
  List (List α × List α)

/-- Every domino pair in `P` has nonempty top and nonempty bottom strings. -/
def PCPInstance.AllNonempty {α : Type*} (P : PCPInstance α) : Prop :=
  ∀ p ∈ P, p.1 ≠ [] ∧ p.2 ≠ []

/-- Concatenation of top strings along a tile index sequence `seq : List (Fin P.length)`. -/
def pcpTop {α : Type*} (P : PCPInstance α) (seq : List (Fin P.length)) : List α :=
  (seq.map fun i => (P.get i).1).flatten

/-- Concatenation of bottom strings along a tile index sequence `seq : List (Fin P.length)`. -/
def pcpBot {α : Type*} (P : PCPInstance α) (seq : List (Fin P.length)) : List α :=
  (seq.map fun i => (P.get i).2).flatten

/-- `PCPHasSolution P` holds iff there is a nonempty sequence of tile indices whose top and bottom
concatenations coincide. -/
def PCPHasSolution {α : Type*} (P : PCPInstance α) : Prop :=
  ∃ seq : List (Fin P.length), seq ≠ [] ∧ pcpTop P seq = pcpBot P seq

/-- Equivalent list-of-pairs formulation of `PCPHasSolution`: there is a nonempty list of tiles
drawn from `P` with equal top and bottom concatenations. -/
theorem pcpHasSolution_iff_mem_list {α : Type*} (P : PCPInstance α) :
    PCPHasSolution P ↔
      ∃ ts : List (List α × List α), ts ≠ [] ∧ (∀ p ∈ ts, p ∈ P) ∧
        (ts.map Prod.fst).flatten = (ts.map Prod.snd).flatten := by
  constructor
  · rintro ⟨seq, hne, heq⟩
    refine ⟨seq.map P.get, by simpa using hne, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      exact List.get_mem P i
    · simpa [pcpTop, pcpBot, List.map_map, Function.comp_def] using heq
  · rintro ⟨ts, hne, hmem, heq⟩
    have hex : ∀ ts : List (List α × List α), (∀ p ∈ ts, p ∈ P) →
        ∃ seq : List (Fin P.length), seq.map P.get = ts := by
      intro ts hmem
      induction ts with
      | nil => exact ⟨[], rfl⟩
      | cons p tl ih =>
        rcases List.mem_iff_get.mp (hmem p List.mem_cons_self) with ⟨i, hi⟩
        rcases ih (fun q hq => hmem q (List.mem_cons_of_mem p hq)) with ⟨seq, hseq⟩
        exact ⟨i :: seq, by rw [List.map_cons, hi, hseq]⟩
    rcases hex ts hmem with ⟨seq, hseq⟩
    refine ⟨seq, ?_, ?_⟩
    · intro hnil; subst hnil; exact hne hseq.symm
    · have h1 : (seq.map fun i => (P.get i).1) = ts.map Prod.fst := by
        rw [← hseq, List.map_map]; rfl
      have h2 : (seq.map fun i => (P.get i).2) = ts.map Prod.snd := by
        rw [← hseq, List.map_map]; rfl
      simp only [pcpTop, pcpBot, h1, h2, heq]

/-- Right-star interleaving `[a₁, star, a₂, star, ...]` used in the MPCP → PCP reduction. -/
def rightStar (star : ℕ) (w : List ℕ) : List ℕ :=
  w.flatMap fun a => [a, star]

/-- Left-star interleaving `[star, a₁, star, a₂, ...]` used in the MPCP → PCP reduction. -/
def leftStar (star : ℕ) (w : List ℕ) : List ℕ :=
  w.flatMap fun a => [star, a]

private theorem star_cons_rightStar (star : ℕ) (w : List ℕ) :
    star :: rightStar star w = leftStar star w ++ [star] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [rightStar, leftStar, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [ih]

private theorem rightStar_append (star : ℕ) (u v : List ℕ) :
    rightStar star (u ++ v) = rightStar star u ++ rightStar star v := by
  simp [rightStar, List.flatMap_append]

private theorem leftStar_append (star : ℕ) (u v : List ℕ) :
    leftStar star (u ++ v) = leftStar star u ++ leftStar star v := by
  simp [leftStar, List.flatMap_append]

private theorem filter_rightStar (star : ℕ) (w : List ℕ) (h : ∀ a ∈ w, a ≠ star) :
    (rightStar star w).filter (fun x => decide (x ≠ star)) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : a ≠ star := h a List.mem_cons_self
    have hw : ∀ b ∈ w, b ≠ star := fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [rightStar, List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
      ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte, not_true_eq_false, decide_false,
      Bool.false_eq_true]
    exact congrArg (a :: ·) (ih hw)

private theorem filter_leftStar (star : ℕ) (w : List ℕ) (h : ∀ a ∈ w, a ≠ star) :
    (leftStar star w).filter (fun x => decide (x ≠ star)) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : a ≠ star := h a List.mem_cons_self
    have hw : ∀ b ∈ w, b ≠ star := fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [leftStar, List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
      ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte, not_true_eq_false, decide_false,
      Bool.false_eq_true]
    exact congrArg (a :: ·) (ih hw)

private theorem rightStar_ne_nil {star : ℕ} {w : List ℕ} (h : w ≠ []) :
    rightStar star w ≠ [] := by
  cases w with
  | nil => exact False.elim (h rfl)
  | cons a w => simp [rightStar]

private theorem leftStar_ne_nil {star : ℕ} {w : List ℕ} (h : w ≠ []) :
    leftStar star w ≠ [] := by
  cases w with
  | nil => exact False.elim (h rfl)
  | cons a w => simp [leftStar]

local notation "symStar" => (0 : ℕ)
local notation "symEnd" => (1 : ℕ)
local notation "symHash" => (2 : ℕ)
local notation "symLeft" => (3 : ℕ)
local notation "symRight" => (4 : ℕ)
local notation "symInit" => (5 : ℕ)

/-- Encode a `Fin k` symbol into the Semi-Thue → PCP working alphabet (`≥ 6`). -/
def encSTSym {k : ℕ} (c : Fin k) : ℕ := 6 + c.val

/-- Encode a word over `Fin k` into the Semi-Thue → PCP working alphabet. -/
def encSTWord {k : ℕ} (w : List (Fin k)) : List ℕ :=
  w.map encSTSym

/-- Unstarred MPCP regular tiles for Semi-Thue system `S` over `Fin k` (all nonempty on both
sides, containing no `symStar` or `symEnd`): axiom tiles, nonempty/padded rule tiles, and copy
tiles for `#`, `L`, `R`, and every symbol `c : Fin k`. -/
def mpcpRegTiles (k : ℕ) (S : SemiThueSys (Fin k)) : List (List ℕ × List ℕ) :=
  let wallAndSyms : List ℕ := symLeft :: (List.finRange k).map encSTSym
  let axiomTiles : List (List ℕ × List ℕ) :=
    S.axioms.map fun a => ([symLeft, symInit, symRight], symLeft :: encSTWord a ++ [symRight])
  let ruleTiles : List (List ℕ × List ℕ) :=
    S.rules.flatMap fun r =>
      if r.lhs.isEmpty then
        if r.rhs.isEmpty then []
        else wallAndSyms.map fun x => ([x], x :: encSTWord r.rhs)
      else
        if r.rhs.isEmpty then
          wallAndSyms.map fun x => (x :: encSTWord r.lhs, [x])
        else
          [(encSTWord r.lhs, encSTWord r.rhs)]
  let copyTiles : List (List ℕ × List ℕ) :=
    ([symHash, symLeft, symRight] ++ (List.finRange k).map encSTSym).map fun x => ([x], [x])
  axiomTiles ++ ruleTiles ++ copyTiles

/-- Start tile of the PCP instance reducing `SemiThueDerives S t`:
`(★ :: rightStar [#], leftStar [#, L, Init, R, #])`. -/
def pcpStartTile : List ℕ × List ℕ :=
  (symStar :: rightStar symStar [symHash],
   leftStar symStar [symHash, symLeft, symInit, symRight, symHash])

/-- Fused end tile of the PCP instance reducing `SemiThueDerives S t`:
`(rightStar (L :: encSTWord t ++ [R, #]) ++ [$], [★, $])`. -/
def pcpEndTile {k : ℕ} (t : List (Fin k)) : List ℕ × List ℕ :=
  (rightStar symStar (symLeft :: encSTWord t ++ [symRight, symHash]) ++ [symEnd],
   [symStar, symEnd])

/-- Complete PCP instance over `ℕ` reducing `SemiThueDerives S t` with strictly nonempty tiles. -/
def pcpOfSemiThue (k : ℕ) (S : SemiThueSys (Fin k)) (t : List (Fin k)) : PCPInstance ℕ :=
  pcpStartTile :: (mpcpRegTiles k S).map (fun p => (rightStar symStar p.1, leftStar symStar p.2))
    ++ [pcpEndTile t]

private theorem mpcpRegTiles_props (k : ℕ) (S : SemiThueSys (Fin k))
    {p : List ℕ × List ℕ} (hp : p ∈ mpcpRegTiles k S) :
    p.1 ≠ [] ∧ p.2 ≠ [] ∧
    (∀ x ∈ p.1, 2 ≤ x) ∧ (∀ x ∈ p.2, 2 ≤ x) := by
  simp only [mpcpRegTiles, List.mem_append, List.mem_map, List.mem_flatMap] at hp
  rcases hp with (⟨a, _, rfl⟩ | ⟨r, _, hr⟩) | ⟨x, hx, rfl⟩
  · refine ⟨by simp, by simp, ?_, ?_⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, encSTWord,
        List.mem_map] at hx
      rcases hx with (rfl | ⟨c, _, rfl⟩) | rfl
      · omega
      · simp [encSTSym]; omega
      · omega
  · cases hl : r.lhs.isEmpty with
    | true =>
      cases hrr : r.rhs.isEmpty with
      | true => simp [hl, hrr] at hr
      | false =>
        simp only [hl, hrr, ↓reduceIte, Bool.false_eq_true, List.mem_map] at hr
        rcases hr with ⟨x, hx, rfl⟩
        have hx2 : 2 ≤ x := by
          simp only [List.mem_cons, List.mem_map] at hx
          rcases hx with rfl | ⟨c, _, rfl⟩
          · omega
          · simp [encSTSym]; omega
        refine ⟨by simp, by simp, fun y hy => by simpa [List.mem_singleton.mp hy] using hx2, ?_⟩
        intro y hy
        simp only [List.mem_cons, encSTWord, List.mem_map] at hy
        rcases hy with rfl | ⟨c, _, rfl⟩
        · exact hx2
        · simp [encSTSym]; omega
    | false =>
      cases hrr : r.rhs.isEmpty with
      | true =>
        simp only [hl, hrr, ↓reduceIte, Bool.false_eq_true, List.mem_map] at hr
        rcases hr with ⟨x, hx, rfl⟩
        have hx2 : 2 ≤ x := by
          simp only [List.mem_cons, List.mem_map] at hx
          rcases hx with rfl | ⟨c, _, rfl⟩
          · omega
          · simp [encSTSym]; omega
        refine ⟨by simp, by simp, ?_, fun y hy => by simpa [List.mem_singleton.mp hy] using hx2⟩
        intro y hy
        simp only [List.mem_cons, encSTWord, List.mem_map] at hy
        rcases hy with rfl | ⟨c, _, rfl⟩
        · exact hx2
        · simp [encSTSym]; omega
      | false =>
        simp only [hl, hrr, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hr
        subst hr
        have hlne : r.lhs ≠ [] := by intro h; simp [h] at hl
        have hrne : r.rhs ≠ [] := by intro h; simp [h] at hrr
        refine ⟨by simp [encSTWord, hlne], by simp [encSTWord, hrne], ?_, ?_⟩
        · intro y hy; rcases List.mem_map.mp hy with ⟨c, _, rfl⟩; simp [encSTSym]; omega
        · intro y hy; rcases List.mem_map.mp hy with ⟨c, _, rfl⟩; simp [encSTSym]; omega
  · have hx2 : 2 ≤ x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl) | ⟨c, _, rfl⟩
      · omega
      · omega
      · omega
      · simp [encSTSym]; omega
    exact ⟨by simp, by simp, fun y hy => by simpa [List.mem_singleton.mp hy] using hx2,
      fun y hy => by simpa [List.mem_singleton.mp hy] using hx2⟩

/-- Every tile in `pcpOfSemiThue k S t` is strictly nonempty on both sides. -/
theorem pcpOfSemiThue_allNonempty (k : ℕ) (S : SemiThueSys (Fin k)) (t : List (Fin k)) :
    (pcpOfSemiThue k S t).AllNonempty := by
  intro p hp
  simp only [pcpOfSemiThue, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | (⟨q, hq, rfl⟩ | rfl)
  · exact ⟨by simp [pcpStartTile], by simp [pcpStartTile, leftStar]⟩
  · have hqp := mpcpRegTiles_props k S hq
    exact ⟨rightStar_ne_nil hqp.1, leftStar_ne_nil hqp.2.1⟩
  · exact ⟨by simp [pcpEndTile], by simp [pcpEndTile]⟩

private theorem mpcpRegTiles_copy_word {k : ℕ} {S : SemiThueSys (Fin k)} (w : List (Fin k)) :
    ∃ ts : List (List ℕ × List ℕ), (∀ p ∈ ts, p ∈ mpcpRegTiles k S) ∧
      (ts.map Prod.fst).flatten = encSTWord w ∧ (ts.map Prod.snd).flatten = encSTWord w := by
  induction w with
  | nil => exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl, rfl⟩
  | cons c tl ih =>
    rcases ih with ⟨ts, hmem, h1, h2⟩
    have hc : ([encSTSym c], [encSTSym c]) ∈ mpcpRegTiles k S := by
      simp only [mpcpRegTiles, List.mem_append, List.mem_map]
      exact Or.inr ⟨encSTSym c, Or.inr ⟨c, List.mem_finRange c, rfl⟩, rfl⟩
    refine ⟨([encSTSym c], [encSTSym c]) :: ts, ?_, by simp [encSTWord, h1], by simp [encSTWord, h2]⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htl
    · exact hc
    · exact hmem p htl

private theorem mpcpRegTiles_of_semiThueStep {k : ℕ} {S : SemiThueSys (Fin k)}
    {w₁ w₂ : List (Fin k)} (hstep : SemiThueStep S w₁ w₂) :
    ∃ ts : List (List ℕ × List ℕ), (∀ p ∈ ts, p ∈ mpcpRegTiles k S) ∧
      (ts.map Prod.fst).flatten = symLeft :: encSTWord w₁ ++ [symRight] ∧
      (ts.map Prod.snd).flatten = symLeft :: encSTWord w₂ ++ [symRight] := by
  rcases hstep with ⟨r, hr, x, y, rfl, rfl⟩
  have hLcopy : ([symLeft], [symLeft]) ∈ mpcpRegTiles k S := by
    simp only [mpcpRegTiles, List.mem_append, List.mem_map]
    exact Or.inr ⟨symLeft, Or.inl (by simp), rfl⟩
  have hRcopy : ([symRight], [symRight]) ∈ mpcpRegTiles k S := by
    simp only [mpcpRegTiles, List.mem_append, List.mem_map]
    exact Or.inr ⟨symRight, Or.inl (by simp), rfl⟩
  rcases mpcpRegTiles_copy_word (S := S) x with ⟨tsx, hmx, hx1, hx2⟩
  rcases mpcpRegTiles_copy_word (S := S) y with ⟨tsy, hmy, hy1, hy2⟩
  cases hl : r.lhs.isEmpty with
  | true =>
    have hlnil : r.lhs = [] := List.isEmpty_iff.mp hl
    cases hrr : r.rhs.isEmpty with
    | true =>
      have hrnil : r.rhs = [] := List.isEmpty_iff.mp hrr
      refine ⟨([symLeft], [symLeft]) :: tsx ++ tsy ++ [([symRight], [symRight])], ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ((rfl | h) | h) | rfl
        · exact hLcopy
        · exact hmx p h
        · exact hmy p h
        · exact hRcopy
      · simp [hlnil, encSTWord, hx1, hy1, List.append_assoc]
      · simp [hrnil, encSTWord, hx2, hy2, List.append_assoc]
    | false =>
      have hwall : ∀ z ∈ symLeft :: (List.finRange k).map encSTSym,
          ([z], z :: encSTWord r.rhs) ∈ mpcpRegTiles k S := by
        intro z hz
        simp only [mpcpRegTiles, List.mem_append, List.mem_flatMap]
        refine Or.inl (Or.inr ⟨r, hr, ?_⟩)
        simp only [hl, hrr, ↓reduceIte, Bool.false_eq_true, List.mem_map]
        exact ⟨z, hz, rfl⟩
      cases hxrev : x.reverse with
      | nil =>
        have hxnil : x = [] := List.reverse_eq_nil_iff.mp hxrev
        subst hxnil
        have htile := hwall symLeft List.mem_cons_self
        refine ⟨([symLeft], symLeft :: encSTWord r.rhs) :: tsy ++ [([symRight], [symRight])],
          ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with (rfl | h) | rfl
          · exact htile
          · exact hmy p h
          · exact hRcopy
        · simp [hlnil, encSTWord, hy1]
        · simp [encSTWord, hy2, List.append_assoc]
      | cons c xrev =>
        have hxeq : x = xrev.reverse ++ [c] := by
          have := congrArg List.reverse hxrev
          simpa using this
        subst hxeq
        rcases mpcpRegTiles_copy_word (S := S) xrev.reverse with ⟨tsx', hmx', hx1', hx2'⟩
        have htile := hwall (encSTSym c)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩))
        refine ⟨([symLeft], [symLeft]) :: tsx' ++ [([encSTSym c], encSTSym c :: encSTWord r.rhs)] ++
            tsy ++ [([symRight], [symRight])], ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with (((rfl | h) | rfl) | h) | rfl
          · exact hLcopy
          · exact hmx' p h
          · exact htile
          · exact hmy p h
          · exact hRcopy
        · simp [hlnil, encSTWord, hx1', hy1, List.append_assoc]
        · simp [encSTWord, hx2', hy2, List.append_assoc]
  | false =>
    cases hrr : r.rhs.isEmpty with
    | true =>
      have hrnil : r.rhs = [] := List.isEmpty_iff.mp hrr
      have hwall : ∀ z ∈ symLeft :: (List.finRange k).map encSTSym,
          (z :: encSTWord r.lhs, [z]) ∈ mpcpRegTiles k S := by
        intro z hz
        simp only [mpcpRegTiles, List.mem_append, List.mem_flatMap]
        refine Or.inl (Or.inr ⟨r, hr, ?_⟩)
        simp only [hl, hrr, ↓reduceIte, Bool.false_eq_true, List.mem_map]
        exact ⟨z, hz, rfl⟩
      cases hxrev : x.reverse with
      | nil =>
        have hxnil : x = [] := List.reverse_eq_nil_iff.mp hxrev
        subst hxnil
        have htile := hwall symLeft List.mem_cons_self
        refine ⟨(symLeft :: encSTWord r.lhs, [symLeft]) :: tsy ++ [([symRight], [symRight])],
          ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with (rfl | h) | rfl
          · exact htile
          · exact hmy p h
          · exact hRcopy
        · simp [encSTWord, hy1, List.append_assoc]
        · simp [hrnil, encSTWord, hy2]
      | cons c xrev =>
        have hxeq : x = xrev.reverse ++ [c] := by
          have := congrArg List.reverse hxrev
          simpa using this
        subst hxeq
        rcases mpcpRegTiles_copy_word (S := S) xrev.reverse with ⟨tsx', hmx', hx1', hx2'⟩
        have htile := hwall (encSTSym c)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩))
        refine ⟨([symLeft], [symLeft]) :: tsx' ++ [(encSTSym c :: encSTWord r.lhs, [encSTSym c])] ++
            tsy ++ [([symRight], [symRight])], ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with (((rfl | h) | rfl) | h) | rfl
          · exact hLcopy
          · exact hmx' p h
          · exact htile
          · exact hmy p h
          · exact hRcopy
        · simp [encSTWord, hx1', hy1, List.append_assoc]
        · simp [hrnil, encSTWord, hx2', hy2, List.append_assoc]
    | false =>
      have htile : (encSTWord r.lhs, encSTWord r.rhs) ∈ mpcpRegTiles k S := by
        simp only [mpcpRegTiles, List.mem_append, List.mem_flatMap]
        refine Or.inl (Or.inr ⟨r, hr, ?_⟩)
        simp [hl, hrr]
      refine ⟨([symLeft], [symLeft]) :: tsx ++ [(encSTWord r.lhs, encSTWord r.rhs)] ++
          tsy ++ [([symRight], [symRight])], ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with (((rfl | h) | rfl) | h) | rfl
        · exact hLcopy
        · exact hmx p h
        · exact htile
        · exact hmy p h
        · exact hRcopy
      · simp [encSTWord, hx1, hy1, List.append_assoc]
      · simp [encSTWord, hx2, hy2, List.append_assoc]

private theorem pcpOfSemiThue_of_semiThueDerives {k : ℕ} {S : SemiThueSys (Fin k)}
    {t : List (Fin k)} (hder : SemiThueDerives S t) :
    PCPHasSolution (pcpOfSemiThue k S t) := by
  have hhash : ([symHash], [symHash]) ∈ mpcpRegTiles k S := by
    simp only [mpcpRegTiles, List.mem_append, List.mem_map]
    exact Or.inr ⟨symHash, Or.inl (by simp), rfl⟩
  have hmid : ∀ {w : List (Fin k)}, SemiThueDerives S w →
      ∃ mid : List (List ℕ × List ℕ), (∀ p ∈ mid, p ∈ mpcpRegTiles k S) ∧
        symHash :: (mid.map Prod.fst).flatten ++ (symLeft :: encSTWord w ++ [symRight, symHash]) =
          [symHash, symLeft, symInit, symRight, symHash] ++ (mid.map Prod.snd).flatten := by
    intro w hw
    induction hw with
    | @axiom_mem a ha =>
      have hax : ([symLeft, symInit, symRight], symLeft :: encSTWord a ++ [symRight]) ∈
          mpcpRegTiles k S := by
        simp only [mpcpRegTiles, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
      refine ⟨[([symLeft, symInit, symRight], symLeft :: encSTWord a ++ [symRight]),
        ([symHash], [symHash])], ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | h
        · exact hax
        · rcases List.mem_singleton.mp h with rfl; exact hhash
      · simp [List.append_assoc]
    | @step w₁ w₂ _ hstep ih =>
      rcases ih with ⟨mid, hmem, heq⟩
      rcases mpcpRegTiles_of_semiThueStep hstep with ⟨ts, hts, ht1, ht2⟩
      refine ⟨mid ++ ts ++ [([symHash], [symHash])], ?_, ?_⟩
      · intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with (h | h) | rfl
        · exact hmem p h
        · exact hts p h
        · exact hhash
      · simp only [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton,
          ht1, ht2]
        have hstepEq :
            symHash :: ((mid.map Prod.fst).flatten ++
              ((symLeft :: encSTWord w₁ ++ [symRight]) ++ [symHash])) =
            ([symHash, symLeft, symInit, symRight, symHash] ++ (mid.map Prod.snd).flatten) := by
          simpa [List.append_assoc] using heq
        simpa [List.append_assoc] using
          congrArg (· ++ (symLeft :: encSTWord w₂ ++ [symRight, symHash])) hstepEq
  rcases hmid hder with ⟨mid, hmem, heq⟩
  rw [pcpHasSolution_iff_mem_list]
  let starMid := mid.map fun p => (rightStar symStar p.1, leftStar symStar p.2)
  refine ⟨pcpStartTile :: starMid ++ [pcpEndTile t], by simp, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, starMid,
      List.mem_map] at hp
    simp only [pcpOfSemiThue, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map]
    rcases hp with (rfl | ⟨q, hq, rfl⟩) | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨q, hmem q hq, rfl⟩)
    · exact Or.inr rfl
  · have hflatR : ∀ l : List (List ℕ × List ℕ),
        ((l.map fun p => (rightStar symStar p.1, leftStar symStar p.2)).map Prod.fst).flatten =
        rightStar symStar (l.map Prod.fst).flatten := by
      intro l
      induction l with
      | nil => rfl
      | cons p tl ih =>
        simp only [List.map_cons, List.flatten_cons, ih, rightStar_append]
    have hflatL : ∀ l : List (List ℕ × List ℕ),
        ((l.map fun p => (rightStar symStar p.1, leftStar symStar p.2)).map Prod.snd).flatten =
        leftStar symStar (l.map Prod.snd).flatten := by
      intro l
      induction l with
      | nil => rfl
      | cons p tl ih =>
        simp only [List.map_cons, List.flatten_cons, ih, leftStar_append]
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, pcpStartTile, pcpEndTile,
      starMid, hflatR, hflatL]
    have h1' : (symStar :: rightStar symStar [symHash] ++
          rightStar symStar (mid.map Prod.fst).flatten) ++
        (rightStar symStar (symLeft :: encSTWord t ++ [symRight, symHash]) ++ [symEnd]) =
        (symStar :: rightStar symStar (symHash :: (mid.map Prod.fst).flatten ++
          (symLeft :: encSTWord t ++ [symRight, symHash]))) ++ [symEnd] := by
      have hsub : rightStar symStar [symHash] ++ rightStar symStar (mid.map Prod.fst).flatten ++
          rightStar symStar (symLeft :: encSTWord t ++ [symRight, symHash]) =
          rightStar symStar (symHash :: (mid.map Prod.fst).flatten ++
            (symLeft :: encSTWord t ++ [symRight, symHash])) := by
        rw [← rightStar_append, ← rightStar_append]
        rfl
      simpa [List.append_assoc] using congrArg (fun l => symStar :: l ++ [symEnd]) hsub
    have h2' : (leftStar symStar [symHash, symLeft, symInit, symRight, symHash] ++
          leftStar symStar (mid.map Prod.snd).flatten) ++ [symStar, symEnd] =
        (leftStar symStar ([symHash, symLeft, symInit, symRight, symHash] ++
          (mid.map Prod.snd).flatten) ++ [symStar]) ++ [symEnd] := by
      rw [← leftStar_append]
      simp [List.append_assoc]
    rw [h1', h2', heq, star_cons_rightStar]

private theorem decode_reg_block_no_hash {k : ℕ} {S : SemiThueSys (Fin k)} :
    ∀ (ts : List (List ℕ × List ℕ)),
      (∀ p ∈ ts, p ∈ mpcpRegTiles k S ∧ symHash ∉ p.1) →
      (∀ w₁ : List (Fin k),
        (ts.map Prod.fst).flatten = symLeft :: encSTWord w₁ ++ [symRight] →
        ∃ w₂ : List (Fin k),
          (ts.map Prod.snd).flatten = symLeft :: encSTWord w₂ ++ [symRight] ∧
          SemiThueReach S w₁ w₂) ∧
      ((ts.map Prod.fst).flatten = [symLeft, symInit, symRight] →
        ∃ a ∈ S.axioms, (ts.map Prod.snd).flatten = symLeft :: encSTWord a ++ [symRight]) := by
  have hclass : ∀ p ∈ mpcpRegTiles k S, symHash ∉ p.1 →
      (∃ a ∈ S.axioms, p = ([symLeft, symInit, symRight], symLeft :: encSTWord a ++ [symRight])) ∨
      p = ([symLeft], [symLeft]) ∨
      p = ([symRight], [symRight]) ∨
      (∃ c : Fin k, p = ([encSTSym c], [encSTSym c])) ∨
      (∃ r ∈ S.rules, r.lhs = [] ∧ p = ([symLeft], symLeft :: encSTWord r.rhs)) ∨
      (∃ r ∈ S.rules, r.lhs = [] ∧ ∃ c : Fin k,
        p = ([encSTSym c], encSTSym c :: encSTWord r.rhs)) ∨
      (∃ r ∈ S.rules, r.rhs = [] ∧ p = (symLeft :: encSTWord r.lhs, [symLeft])) ∨
      (∃ r ∈ S.rules, r.rhs = [] ∧ ∃ c : Fin k,
        p = (encSTSym c :: encSTWord r.lhs, [encSTSym c])) ∨
      (∃ r ∈ S.rules, p = (encSTWord r.lhs, encSTWord r.rhs)) := by
    intro p hp hnohash
    simp only [mpcpRegTiles, List.mem_append, List.mem_map, List.mem_flatMap] at hp
    rcases hp with (⟨a, ha, rfl⟩ | ⟨r, hr, hrt⟩) | ⟨x, hx, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · cases hl : r.lhs.isEmpty with
      | true =>
        have hlnil : r.lhs = [] := List.isEmpty_iff.mp hl
        cases hrr : r.rhs.isEmpty with
        | true => simp [hl, hrr] at hrt
        | false =>
          simp only [hl, hrr, ↓reduceIte, Bool.false_eq_true, List.mem_map] at hrt
          rcases hrt with ⟨x, hx, rfl⟩
          simp only [List.mem_cons, List.mem_map] at hx
          rcases hx with rfl | ⟨c, _, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, hlnil, rfl⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, hlnil, c, rfl⟩)))))
      | false =>
        cases hrr : r.rhs.isEmpty with
        | true =>
          have hrnil : r.rhs = [] := List.isEmpty_iff.mp hrr
          simp only [hl, hrr, ↓reduceIte, Bool.false_eq_true, List.mem_map] at hrt
          rcases hrt with ⟨x, hx, rfl⟩
          simp only [List.mem_cons, List.mem_map] at hx
          rcases hx with rfl | ⟨c, _, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, hrnil, rfl⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, hrnil, c, rfl⟩)))))))
        | false =>
          simp only [hl, hrr, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hrt
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, hrt⟩)))))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl) | ⟨c, _, rfl⟩
      · exact False.elim (hnohash List.mem_cons_self)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))
  have hnot_in_enc : ∀ (x : ℕ) (w : List (Fin k)), x < 6 → x ∉ encSTWord w := by
    intro x w hx hmem
    rcases List.mem_map.mp hmem with ⟨c, _, hc⟩
    simp [encSTSym] at hc; omega
  have henc_split : ∀ {u v : List (Fin k)} {z : List ℕ},
      encSTWord u ++ z = encSTWord v ++ [symRight] →
      ∃ rem : List (Fin k), z = encSTWord rem ++ [symRight] ∧ v = u ++ rem := by
    intro u
    induction u with
    | nil =>
      intro v z h
      exact ⟨v, by simpa [encSTWord] using h, rfl⟩
    | cons a u ih =>
      intro v z h
      cases v with
      | nil =>
        simp [encSTWord, encSTSym] at h
        omega
      | cons b v =>
        simp only [encSTWord, List.map_cons, List.cons_append, List.cons.injEq] at h
        have hab : a = b := Fin.ext (by simp [encSTSym] at h; omega)
        subst hab
        rcases ih h.2 with ⟨rem, hz, hv⟩
        exact ⟨rem, hz, by simp [hv]⟩
  have hinterior : ∀ (ts : List (List ℕ × List ℕ)),
      (∀ p ∈ ts, p ∈ mpcpRegTiles k S ∧ symHash ∉ p.1) →
      ∀ w₁ : List (Fin k), (ts.map Prod.fst).flatten = encSTWord w₁ ++ [symRight] →
      ∃ w₂ : List (Fin k),
        (ts.map Prod.snd).flatten = encSTWord w₂ ++ [symRight] ∧
        SemiThueReach S w₁ w₂ := by
    intro ts
    induction ts with
    | nil =>
      intro _ w₁ h
      simp at h
    | cons p tl ih =>
      intro hmem w₁ hflat
      have hp := hmem p List.mem_cons_self
      have htl := fun q hq => hmem q (List.mem_cons_of_mem p hq)
      simp only [List.map_cons, List.flatten_cons] at hflat ⊢
      rcases hclass p hp.1 hp.2 with
        ⟨a, _, rfl⟩ | rfl | rfl | ⟨c, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨r, hr, hlnil, c, rfl⟩ |
        ⟨r, _, _, rfl⟩ | ⟨r, hr, hrnil, c, rfl⟩ | ⟨r, hr, rfl⟩
      · exfalso
        have hmemL : symLeft ∈ encSTWord w₁ ++ [symRight] := by rw [← hflat]; simp
        simp only [List.mem_append, List.mem_singleton] at hmemL
        rcases hmemL with h | h
        · exact hnot_in_enc symLeft w₁ (by omega) h
        · omega
      · exfalso
        have hmemL : symLeft ∈ encSTWord w₁ ++ [symRight] := by rw [← hflat]; simp
        simp only [List.mem_append, List.mem_singleton] at hmemL
        rcases hmemL with h | h
        · exact hnot_in_enc symLeft w₁ (by omega) h
        · omega
      · cases w₁ with
        | nil =>
          simp only [encSTWord, List.map_nil, List.nil_append, List.cons_append,
            List.cons.injEq] at hflat
          have htlnil : tl = [] := by
            cases tl with
            | nil => rfl
            | cons q tl' =>
              have hq1 := (mpcpRegTiles_props k S (htl q List.mem_cons_self).1).1
              simp only [List.map_cons, List.flatten_cons, List.append_eq_nil_iff, true_and] at hflat
              exact False.elim (hq1 hflat.1)
          subst htlnil
          exact ⟨[], by simp [encSTWord], Relation.ReflTransGen.refl⟩
        | cons c w₁' =>
          simp [encSTWord, encSTSym] at hflat
          omega
      · cases w₁ with
        | nil => simp [encSTWord, encSTSym] at hflat; omega
        | cons c' w₁' =>
          simp only [encSTWord, List.map_cons, List.cons_append, List.nil_append,
            List.cons.injEq] at hflat
          have hc : c = c' := Fin.ext (by simp [encSTSym] at hflat; omega)
          subst hc
          rcases ih htl w₁' hflat.2 with ⟨w₂', hw₂', hreach⟩
          refine ⟨c :: w₂', by simp [encSTWord, hw₂'], ?_⟩
          have hlift : ∀ {u v : List (Fin k)}, SemiThueReach S u v →
              SemiThueReach S (c :: u) (c :: v) := by
            intro u v hr'
            induction hr' with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hst ih' =>
              rcases hst with ⟨r', hr', x, y, rfl, rfl⟩
              exact ih'.tail ⟨r', hr', c :: x, y, by simp [List.cons_append],
                by simp [List.cons_append]⟩
          exact hlift hreach
      · exfalso
        have hmemL : symLeft ∈ encSTWord w₁ ++ [symRight] := by rw [← hflat]; simp
        simp only [List.mem_append, List.mem_singleton] at hmemL
        rcases hmemL with h | h
        · exact hnot_in_enc symLeft w₁ (by omega) h
        · omega
      · cases w₁ with
        | nil => simp [encSTWord, encSTSym] at hflat; omega
        | cons c' w₁' =>
          simp only [encSTWord, List.map_cons, List.cons_append, List.nil_append,
            List.cons.injEq] at hflat
          have hc : c = c' := Fin.ext (by simp [encSTSym] at hflat; omega)
          subst hc
          rcases ih htl w₁' hflat.2 with ⟨w₂', hw₂', hreach⟩
          refine ⟨c :: r.rhs ++ w₂', by simp [encSTWord, hw₂', List.append_assoc], ?_⟩
          have hstep1 : SemiThueStep S (c :: w₁') (c :: r.rhs ++ w₁') :=
            ⟨r, hr, [c], w₁', by simp [hlnil], by simp⟩
          have hlift : ∀ {u v : List (Fin k)}, SemiThueReach S u v →
              SemiThueReach S (c :: r.rhs ++ u) (c :: r.rhs ++ v) := by
            intro u v hr'
            induction hr' with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hst ih' =>
              rcases hst with ⟨r', hr', x, y, rfl, rfl⟩
              exact ih'.tail ⟨r', hr', c :: r.rhs ++ x, y, by simp [List.append_assoc],
                by simp [List.append_assoc]⟩
          exact Relation.ReflTransGen.head hstep1 (hlift hreach)
      · exfalso
        have hmemL : symLeft ∈ encSTWord w₁ ++ [symRight] := by rw [← hflat]; simp
        simp only [List.mem_append, List.mem_singleton] at hmemL
        rcases hmemL with h | h
        · exact hnot_in_enc symLeft w₁ (by omega) h
        · omega
      · have hflat' : encSTWord (c :: r.lhs) ++ (tl.map Prod.fst).flatten =
            encSTWord w₁ ++ [symRight] := by simpa [encSTWord] using hflat
        rcases henc_split hflat' with ⟨rem, hrem, hw₁⟩
        subst hw₁
        rcases ih htl rem hrem with ⟨w₂', hw₂', hreach⟩
        refine ⟨c :: w₂', by simp [encSTWord, hw₂'], ?_⟩
        have hstep1 : SemiThueStep S ((c :: r.lhs) ++ rem) (c :: rem) :=
          ⟨r, hr, [c], rem, by simp, by simp [hrnil]⟩
        have hlift : ∀ {u v : List (Fin k)}, SemiThueReach S u v →
            SemiThueReach S (c :: u) (c :: v) := by
          intro u v hr'
          induction hr' with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hst ih' =>
            rcases hst with ⟨r', hr', x, y, rfl, rfl⟩
            exact ih'.tail ⟨r', hr', c :: x, y, by simp, by simp⟩
        exact Relation.ReflTransGen.head hstep1 (hlift hreach)
      · rcases henc_split hflat with ⟨rem, hrem, hw₁⟩
        subst hw₁
        rcases ih htl rem hrem with ⟨w₂', hw₂', hreach⟩
        refine ⟨r.rhs ++ w₂', by simp [encSTWord, hw₂', List.append_assoc], ?_⟩
        have hstep1 : SemiThueStep S (r.lhs ++ rem) (r.rhs ++ rem) :=
          ⟨r, hr, [], rem, by simp, by simp⟩
        have hlift : ∀ {u v : List (Fin k)}, SemiThueReach S u v →
            SemiThueReach S (r.rhs ++ u) (r.rhs ++ v) := by
          intro u v hr'
          induction hr' with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hst ih' =>
            rcases hst with ⟨r', hr', x, y, rfl, rfl⟩
            exact ih'.tail ⟨r', hr', r.rhs ++ x, y, by simp [List.append_assoc],
              by simp [List.append_assoc]⟩
        exact Relation.ReflTransGen.head hstep1 (hlift hreach)
  -- Helper: no list of non-`#` tiles in `mpcpRegTiles` can flatten to `[symInit, symRight]`.
  have hno_init_tail : ∀ (tl : List (List ℕ × List ℕ)),
      (∀ q ∈ tl, q ∈ mpcpRegTiles k S ∧ symHash ∉ q.1) →
      (tl.map Prod.fst).flatten ≠ [symInit, symRight] := by
    intro tl htl hflat
    cases tl with
    | nil => simp at hflat
    | cons q tl' =>
      have hq := htl q List.mem_cons_self
      simp only [List.map_cons, List.flatten_cons] at hflat
      rcases hclass q hq.1 hq.2 with
        ⟨_, _, rfl⟩ | rfl | rfl | ⟨c, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, c, rfl⟩ |
        ⟨_, _, _, rfl⟩ | ⟨_, _, _, c, rfl⟩ | ⟨r, _, rfl⟩
      · simp at hflat
      · simp at hflat
      · simp at hflat
      · simp only [List.cons_append, List.nil_append, List.cons.injEq, encSTSym] at hflat; omega
      · simp at hflat
      · simp only [List.cons_append, List.nil_append, List.cons.injEq, encSTSym] at hflat; omega
      · simp at hflat
      · simp only [List.cons_append, List.cons.injEq, encSTSym] at hflat; omega
      · cases hrl : r.lhs with
        | nil =>
          have hne := (mpcpRegTiles_props k S hq.1).1
          simp [encSTWord, hrl] at hne
        | cons c rest =>
          simp only [encSTWord, hrl, List.map_cons, List.cons_append, List.cons.injEq,
            encSTSym] at hflat
          omega
  intro ts hmem
  constructor
  · intro w₁ hflat
    cases ts with
    | nil => simp at hflat
    | cons p tl =>
      have hp := hmem p List.mem_cons_self
      have htl := fun q hq => hmem q (List.mem_cons_of_mem p hq)
      simp only [List.map_cons, List.flatten_cons] at hflat ⊢
      rcases hclass p hp.1 hp.2 with
        ⟨a, _, rfl⟩ | rfl | rfl | ⟨c, rfl⟩ | ⟨r, hr, hlnil, rfl⟩ | ⟨r, _, _, c, rfl⟩ |
        ⟨r, hr, hrnil, rfl⟩ | ⟨r, _, _, c, rfl⟩ | ⟨r, _, rfl⟩
      · exfalso
        simp only [List.cons_append, List.cons.injEq] at hflat
        have hinit : symInit ∈ encSTWord w₁ ++ [symRight] := by rw [← hflat.2]; simp
        simp only [List.mem_append, List.mem_singleton] at hinit
        rcases hinit with h | h
        · exact hnot_in_enc symInit w₁ (by omega) h
        · omega
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hflat
        rcases hinterior tl htl w₁ hflat.2 with ⟨w₂, hw₂, hreach⟩
        exact ⟨w₂, by simp [hw₂], hreach⟩
      · simp at hflat
      · simp only [List.cons_append, List.nil_append, List.cons.injEq, encSTSym] at hflat; omega
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hflat
        rcases hinterior tl htl w₁ hflat.2 with ⟨w₂, hw₂, hreach⟩
        refine ⟨r.rhs ++ w₂, by simp [encSTWord, hw₂, List.append_assoc], ?_⟩
        have hstep1 : SemiThueStep S w₁ (r.rhs ++ w₁) :=
          ⟨r, hr, [], w₁, by simp [hlnil], by simp⟩
        have hlift : ∀ {u v : List (Fin k)}, SemiThueReach S u v →
            SemiThueReach S (r.rhs ++ u) (r.rhs ++ v) := by
          intro u v hr'
          induction hr' with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hst ih' =>
            rcases hst with ⟨r', hr', x, y, rfl, rfl⟩
            exact ih'.tail ⟨r', hr', r.rhs ++ x, y, by simp [List.append_assoc],
              by simp [List.append_assoc]⟩
        exact Relation.ReflTransGen.head hstep1 (hlift hreach)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq, encSTSym] at hflat; omega
      · simp only [List.cons_append, List.cons.injEq] at hflat
        rcases henc_split hflat.2 with ⟨rem, hrem, hw₁⟩
        subst hw₁
        rcases hinterior tl htl rem hrem with ⟨w₂, hw₂, hreach⟩
        refine ⟨w₂, by simp [hw₂], ?_⟩
        have hstep1 : SemiThueStep S (r.lhs ++ rem) rem :=
          ⟨r, hr, [], rem, by simp, by simp [hrnil]⟩
        exact Relation.ReflTransGen.head hstep1 hreach
      · simp only [List.cons_append, List.cons.injEq, encSTSym] at hflat; omega
      · exfalso
        cases hrl : r.lhs with
        | nil =>
          have hne := (mpcpRegTiles_props k S hp.1).1
          simp [encSTWord, hrl] at hne
        | cons c rest =>
          simp only [encSTWord, hrl, List.map_cons, List.cons_append, List.cons.injEq,
            encSTSym] at hflat
          omega
  · intro hflat
    cases ts with
    | nil => simp at hflat
    | cons p tl =>
      have hp := hmem p List.mem_cons_self
      have htl := fun q hq => hmem q (List.mem_cons_of_mem p hq)
      simp only [List.map_cons, List.flatten_cons] at hflat ⊢
      rcases hclass p hp.1 hp.2 with
        ⟨a, ha, rfl⟩ | rfl | rfl | ⟨c, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨r, _, _, c, rfl⟩ |
        ⟨r, _, _, rfl⟩ | ⟨r, _, _, c, rfl⟩ | ⟨r, _, rfl⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hflat
        have htlnil : tl = [] := by
          cases tl with
          | nil => rfl
          | cons q tl' =>
            have hq1 := (mpcpRegTiles_props k S (htl q List.mem_cons_self).1).1
            simp only [List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at hflat
            exact False.elim (hq1 hflat.1)
        subst htlnil
        exact ⟨a, ha, by simp⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hflat
        exact False.elim (hno_init_tail tl htl hflat)
      · simp at hflat
      · simp only [List.cons_append, List.nil_append, List.cons.injEq, encSTSym] at hflat; omega
      · simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hflat
        exact False.elim (hno_init_tail tl htl hflat)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq, encSTSym] at hflat; omega
      · simp only [List.cons_append, List.cons.injEq, true_and] at hflat
        cases hrl : r.lhs with
        | nil =>
          simp only [encSTWord, hrl, List.map_nil, List.nil_append] at hflat
          exact False.elim (hno_init_tail tl htl hflat)
        | cons c rest =>
          simp only [encSTWord, hrl, List.map_cons, List.cons_append, List.cons.injEq,
            encSTSym] at hflat
          omega
      · simp only [List.cons_append, List.cons.injEq, encSTSym] at hflat; omega
      · exfalso
        cases hrl : r.lhs with
        | nil =>
          have hne := (mpcpRegTiles_props k S hp.1).1
          simp [encSTWord, hrl] at hne
        | cons c rest =>
          simp only [encSTWord, hrl, List.map_cons, List.cons_append, List.cons.injEq,
            encSTSym] at hflat
          omega

private theorem list_split_first {α : Type*} (p : α → Prop) [DecidablePred p] :
    ∀ l : List α, (∃ x ∈ l, p x) →
      ∃ pre x post, l = pre ++ x :: post ∧ (∀ y ∈ pre, ¬ p y) ∧ p x := by
  intro l
  induction l with
  | nil => rintro ⟨_, h, _⟩; cases h
  | cons a tl ih =>
    intro hex
    by_cases ha : p a
    · exact ⟨[], a, tl, rfl, (fun _ h => by cases h), ha⟩
    · rcases hex with ⟨x, hx, hpx⟩
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact False.elim (ha hpx)
      · rcases ih ⟨x, hxtl, hpx⟩ with ⟨pre, y, post, rfl, hpre, hy⟩
        refine ⟨a :: pre, y, post, rfl, ?_, hy⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ha
        · exact hpre z hz'

private theorem semiThueDerives_of_mpcp_mid {k : ℕ} {S : SemiThueSys (Fin k)} {t : List (Fin k)}
    (mid : List (List ℕ × List ℕ)) (hmem : ∀ p ∈ mid, p ∈ mpcpRegTiles k S)
    (heq : symHash :: (mid.map Prod.fst).flatten ++ (symLeft :: encSTWord t ++ [symRight, symHash]) =
      [symHash, symLeft, symInit, symRight, symHash] ++ (mid.map Prod.snd).flatten) :
    SemiThueDerives S t := by
  have hhash_only : ∀ p ∈ mpcpRegTiles k S,
      (symHash ∈ p.1 ∨ symHash ∈ p.2) → p = ([symHash], [symHash]) := by
    intro p hp hh
    simp only [mpcpRegTiles, List.mem_append, List.mem_map, List.mem_flatMap] at hp
    rcases hp with (⟨a, _, rfl⟩ | ⟨r, _, hrt⟩) | ⟨x, hx, rfl⟩
    · exfalso
      rcases hh with h | h
      · simp at h
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, encSTWord,
          List.mem_map] at h
        rcases h with (h | ⟨c, _, hc⟩) | h
        · omega
        · simp [encSTSym] at hc; omega
        · omega
    · exfalso
      cases hl : r.lhs.isEmpty with
      | true =>
        cases hrr : r.rhs.isEmpty with
        | true => simp [hl, hrr] at hrt
        | false =>
          simp only [hl, hrr, ↓reduceIte, Bool.false_eq_true, List.mem_map] at hrt
          rcases hrt with ⟨x, hx, rfl⟩
          have hx3 : 3 ≤ x := by
            simp only [List.mem_cons, List.mem_map] at hx
            rcases hx with rfl | ⟨c, _, rfl⟩
            · omega
            · simp [encSTSym]; omega
          rcases hh with h | h
          · simp only [List.mem_singleton] at h; omega
          · simp only [List.mem_cons, encSTWord, List.mem_map] at h
            rcases h with h | ⟨c, _, hc⟩
            · omega
            · simp [encSTSym] at hc; omega
      | false =>
        cases hrr : r.rhs.isEmpty with
        | true =>
          simp only [hl, hrr, ↓reduceIte, Bool.false_eq_true, List.mem_map] at hrt
          rcases hrt with ⟨x, hx, rfl⟩
          have hx3 : 3 ≤ x := by
            simp only [List.mem_cons, List.mem_map] at hx
            rcases hx with rfl | ⟨c, _, rfl⟩
            · omega
            · simp [encSTSym]; omega
          rcases hh with h | h
          · simp only [List.mem_cons, encSTWord, List.mem_map] at h
            rcases h with h | ⟨c, _, hc⟩
            · omega
            · simp [encSTSym] at hc; omega
          · simp only [List.mem_singleton] at h; omega
        | false =>
          simp only [hl, hrr, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hrt
          subst hrt
          rcases hh with h | h <;>
            (rcases List.mem_map.mp h with ⟨c, _, hc⟩; simp [encSTSym] at hc; omega)
    · rcases hh with h | h <;> (simp only [List.mem_singleton] at h; subst h; rfl)
  have hsplit_hash : ∀ {u v u' v' : List ℕ},
      symHash ∉ u → symHash ∉ u' →
      u ++ symHash :: v = u' ++ symHash :: v' → u = u' ∧ v = v' := by
    intro u
    induction u with
    | nil =>
      intro v u' v' _ hu' h
      cases u' with
      | nil => simpa using h
      | cons x tl =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact False.elim (hu' (h.1 ▸ List.mem_cons_self))
    | cons a u ih =>
      intro v u' v' hu hu' h
      cases u' with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        exact False.elim (hu (h.1.symm ▸ List.mem_cons_self))
      | cons b u' =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases ih (fun hm => hu (List.mem_cons_of_mem a hm))
          (fun hm => hu' (List.mem_cons_of_mem b hm)) h.2 with ⟨rfl, rfl⟩
        exact ⟨by simp [h.1], rfl⟩
  have hno_hash_block : ∀ w : List (Fin k), symHash ∉ symLeft :: encSTWord w ++ [symRight] := by
    intro w h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, encSTWord,
      List.mem_map] at h
    rcases h with (h | ⟨c, _, hc⟩) | h
    · omega
    · simp [encSTSym] at hc; omega
    · omega
  have hind : ∀ (n : ℕ) (ms : List (List ℕ × List ℕ)), ms.length ≤ n →
      (∀ p ∈ ms, p ∈ mpcpRegTiles k S) →
      ∀ (B : List ℕ),
        (B = [symLeft, symInit, symRight] ∨
          ∃ w : List (Fin k), SemiThueDerives S w ∧ B = symLeft :: encSTWord w ++ [symRight]) →
        (ms.map Prod.fst).flatten ++ (symLeft :: encSTWord t ++ [symRight, symHash]) =
          B ++ symHash :: (ms.map Prod.snd).flatten →
        SemiThueDerives S t := by
    intro n
    induction n with
    | zero =>
      intro ms hlen _ B hB heq'
      have hnil : ms = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hnil
      simp only [List.map_nil, List.flatten_nil, List.nil_append] at heq'
      have hno1 : symHash ∉ symLeft :: encSTWord t ++ [symRight] := hno_hash_block t
      have hnoB : symHash ∉ B := by
        rcases hB with rfl | ⟨w, _, rfl⟩
        · simp
        · exact hno_hash_block w
      have hBeq : symLeft :: encSTWord t ++ [symRight] = B :=
        (hsplit_hash hno1 hnoB (by simpa [List.append_assoc] using heq')).1
      rcases hB with rfl | ⟨w, hw, rfl⟩
      · exfalso
        simp only [List.cons_append, List.cons.injEq, true_and] at hBeq
        have hinit : symInit ∈ encSTWord t ++ [symRight] := by rw [hBeq]; simp
        simp only [List.mem_append, List.mem_singleton, encSTWord, List.mem_map] at hinit
        rcases hinit with ⟨c, _, hc⟩ | h
        · simp [encSTSym] at hc; omega
        · omega
      · simp only [List.cons_append, List.cons.injEq, true_and] at hBeq
        have hweq : encSTWord t = encSTWord w := List.append_inj_left' hBeq rfl
        have hteq : t = w :=
          List.map_injective_iff.mpr (fun a b hab => Fin.ext (by simp [encSTSym] at hab; omega)) hweq
        rwa [hteq]
    | succ n ih =>
      intro ms hlen hms B hB heq'
      by_cases hhas : ∃ p ∈ ms, symHash ∈ p.1
      · rcases list_split_first (fun p : List ℕ × List ℕ => symHash ∈ p.1) ms hhas with
          ⟨pref, htile, rest, hmsEq, hprefNoHash, htileHash⟩
        have hprefNo : ∀ p ∈ pref, p ∈ mpcpRegTiles k S ∧ symHash ∉ p.1 := fun p hp =>
          ⟨hms p (by rw [hmsEq]; simp [hp]), hprefNoHash p hp⟩
        have htileMem : htile ∈ ms := by rw [hmsEq]; simp
        have htileEq : htile = ([symHash], [symHash]) :=
          hhash_only htile (hms htile htileMem) (Or.inl htileHash)
        subst htileEq
        have hnoPref1 : symHash ∉ (pref.map Prod.fst).flatten := by
          intro h
          rcases List.mem_flatten.mp h with ⟨l, hl, hxl⟩
          rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
          exact (hprefNo p hp).2 hxl
        have hnoB : symHash ∉ B := by
          rcases hB with rfl | ⟨w, _, rfl⟩
          · simp
          · exact hno_hash_block w
        rw [hmsEq] at heq'
        simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
          List.cons_append, List.nil_append, List.append_assoc] at heq'
        rcases hsplit_hash hnoPref1 hnoB heq' with ⟨hBmatch, hrestEq⟩
        have hlenRest : rest.length ≤ n := by
          have h1 := congrArg List.length hmsEq
          simp only [List.length_append, List.length_cons] at h1
          omega
        have hrestMem : ∀ p ∈ rest, p ∈ mpcpRegTiles k S := fun p hp =>
          hms p (by rw [hmsEq]; simp [hp])
        have hdec := decode_reg_block_no_hash pref hprefNo
        rcases hB with rfl | ⟨w, hw, rfl⟩
        · rcases hdec.2 hBmatch with ⟨a, ha, hBnext⟩
          exact ih rest hlenRest hrestMem (symLeft :: encSTWord a ++ [symRight])
            (Or.inr ⟨a, SemiThueDerives.axiom_mem ha, rfl⟩)
            (by simpa [hBnext, List.append_assoc] using hrestEq)
        · rcases hdec.1 w hBmatch with ⟨w', hw'eq, hreach⟩
          exact ih rest hlenRest hrestMem (symLeft :: encSTWord w' ++ [symRight])
            (Or.inr ⟨w', semiThueDerives_of_reach hw hreach, rfl⟩)
            (by simpa [hw'eq, List.append_assoc] using hrestEq)
      · push Not at hhas
        have hno1 : symHash ∉ (ms.map Prod.fst).flatten ++
            (symLeft :: encSTWord t ++ [symRight]) := by
          intro h
          rcases List.mem_append.mp h with h1 | h2
          · rcases List.mem_flatten.mp h1 with ⟨l, hl, hxl⟩
            rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
            exact hhas p hp hxl
          · exact hno_hash_block t h2
        have hnoB : symHash ∉ B := by
          rcases hB with rfl | ⟨w, _, rfl⟩
          · simp
          · exact hno_hash_block w
        rcases hsplit_hash hno1 hnoB (by simpa [List.append_assoc] using heq') with ⟨hBeq, hmsSnd⟩
        have hmsNil : ms = [] := by
          cases ms with
          | nil => rfl
          | cons p tl =>
            have hp2 := (mpcpRegTiles_props k S (hms p List.mem_cons_self)).2.1
            simp only [List.map_cons, List.flatten_cons] at hmsSnd
            exact False.elim (hp2 (List.append_eq_nil_iff.mp hmsSnd.symm).1)
        subst hmsNil
        simp only [List.map_nil, List.flatten_nil, List.nil_append] at hBeq
        rcases hB with rfl | ⟨w, hw, rfl⟩
        · exfalso
          simp only [List.cons_append, List.cons.injEq, true_and] at hBeq
          have hinit : symInit ∈ encSTWord t ++ [symRight] := by rw [hBeq]; simp
          simp only [List.mem_append, List.mem_singleton, encSTWord, List.mem_map] at hinit
          rcases hinit with ⟨c, _, hc⟩ | h
          · simp [encSTSym] at hc; omega
          · omega
        · simp only [List.cons_append, List.cons.injEq, true_and] at hBeq
          have hweq : encSTWord t = encSTWord w := List.append_inj_left' hBeq rfl
          have hteq : t = w :=
            List.map_injective_iff.mpr (fun a b hab => Fin.ext (by simp [encSTSym] at hab; omega)) hweq
          rwa [hteq]
  simp only [List.cons_append, List.cons.injEq, true_and] at heq
  exact hind mid.length mid (le_refl _) hmem [symLeft, symInit, symRight] (Or.inl rfl)
    (by simpa [List.append_assoc] using heq)

private theorem semiThueDerives_of_pcpOfSemiThue {k : ℕ} {S : SemiThueSys (Fin k)}
    {t : List (Fin k)} (hsol : PCPHasSolution (pcpOfSemiThue k S t)) :
    SemiThueDerives S t := by
  rw [pcpHasSolution_iff_mem_list] at hsol
  rcases hsol with ⟨ts, hne, hmem, heq⟩
  have hmem_class : ∀ p ∈ ts,
      p = pcpStartTile ∨
      (∃ q ∈ mpcpRegTiles k S, p = (rightStar symStar q.1, leftStar symStar q.2)) ∨
      p = pcpEndTile t := by
    intro p hp
    have h := hmem p hp
    simp only [pcpOfSemiThue, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | ⟨q, hq, rfl⟩ | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨q, hq, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  cases ts with
  | nil => exact False.elim (hne rfl)
  | cons p0 rest =>
    have hp0_eq : p0 = pcpStartTile := by
      have hsnd_head : ((p0 :: rest).map Prod.snd).flatten.head? = some symStar := by
        simp only [List.map_cons, List.flatten_cons]
        rcases hmem_class p0 List.mem_cons_self with rfl | ⟨q, hq, rfl⟩ | rfl
        · rfl
        · rcases List.exists_cons_of_ne_nil (mpcpRegTiles_props k S hq).2.1 with ⟨a, qa, hqa⟩
          simp [hqa, leftStar]
        · rfl
      rw [← heq] at hsnd_head
      simp only [List.map_cons, List.flatten_cons] at hsnd_head
      rcases hmem_class p0 List.mem_cons_self with rfl | ⟨q, hq, rfl⟩ | rfl
      · rfl
      · exfalso
        have hqp := mpcpRegTiles_props k S hq
        rcases List.exists_cons_of_ne_nil hqp.1 with ⟨a, qa, hqa⟩
        have ha2 : 2 ≤ a := hqp.2.2.1 a (by simp [hqa])
        simp [hqa, rightStar] at hsnd_head
        omega
      · exfalso
        simp [pcpEndTile, rightStar] at hsnd_head
    subst hp0_eq
    have hno_end_count : ∀ l : List (List ℕ × List ℕ),
        (∀ p ∈ l, p = pcpStartTile ∨
          ∃ q ∈ mpcpRegTiles k S, p = (rightStar symStar q.1, leftStar symStar q.2)) →
        (l.map Prod.fst).flatten.count symHash ≤ (l.map Prod.snd).flatten.count symHash := by
      intro l hl
      induction l with
      | nil => simp
      | cons p tl ih =>
        have htl := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
        simp only [List.map_cons, List.flatten_cons, List.count_append]
        rcases hl p List.mem_cons_self with rfl | ⟨q, hq, rfl⟩
        · have h1 : pcpStartTile.1.count symHash = 1 := by decide
          have h2 : pcpStartTile.2.count symHash = 2 := by decide
          omega
        · have hcnt : ∀ w : List ℕ, (rightStar symStar w).count symHash = w.count symHash ∧
              (leftStar symStar w).count symHash = w.count symHash := by
            intro w
            induction w with
            | nil => simp [rightStar, leftStar]
            | cons a w ihw =>
              simp only [rightStar, leftStar, List.flatMap_cons, List.count_append,
                List.count_cons, List.count_nil] at ihw ⊢
              by_cases ha : a = symHash
              · subst ha
                have h02 : (symStar == symHash) = false := rfl
                simp only [beq_self_eq_true, h02, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                omega
              · have hne : (a == symHash) = false := beq_false_of_ne ha
                have h02 : (symStar == symHash) = false := rfl
                simp only [hne, h02, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
                exact ihw
          have hqeq : q.1.count symHash = q.2.count symHash := by
            simp only [mpcpRegTiles, List.mem_append, List.mem_map, List.mem_flatMap] at hq
            rcases hq with (⟨a, _, rfl⟩ | ⟨r, _, hrt⟩) | ⟨x, _, rfl⟩
            · have hno : symHash ∉ encSTWord a := by
                intro h; rcases List.mem_map.mp h with ⟨c, _, hc⟩; simp [encSTSym] at hc; omega
              simp [List.count_eq_zero.mpr hno]
            · have hno : ∀ u : List (Fin k), (encSTWord u).count symHash = 0 := fun u =>
                List.count_eq_zero.mpr fun h => by
                  rcases List.mem_map.mp h with ⟨c, _, hc⟩; simp [encSTSym] at hc; omega
              cases hle : r.lhs.isEmpty with
              | true =>
                cases hre : r.rhs.isEmpty with
                | true => simp [hle, hre] at hrt
                | false =>
                  simp only [hle, hre, ↓reduceIte, Bool.false_eq_true, List.mem_map] at hrt
                  rcases hrt with ⟨x, _, rfl⟩
                  simp [List.count_cons, hno]
              | false =>
                cases hre : r.rhs.isEmpty with
                | true =>
                  simp only [hle, hre, ↓reduceIte, Bool.false_eq_true, List.mem_map] at hrt
                  rcases hrt with ⟨x, _, rfl⟩
                  simp [List.count_cons, hno]
                | false =>
                  simp only [hle, hre, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hrt
                  subst hrt
                  simp [hno]
            · rfl
          rw [(hcnt q.1).1, (hcnt q.2).2, hqeq]
          omega
    have hasEnd : pcpEndTile t ∈ rest := by
      by_contra hno
      have hrest : ∀ p ∈ rest, p = pcpStartTile ∨
          ∃ q ∈ mpcpRegTiles k S, p = (rightStar symStar q.1, leftStar symStar q.2) := by
        intro p hp
        rcases hmem_class p (List.mem_cons_of_mem _ hp) with h | h | rfl
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hno hp)
      have hle := hno_end_count rest hrest
      have hcntEq := congrArg (List.count symHash) heq
      simp only [List.map_cons, List.flatten_cons, List.count_append] at hcntEq
      have h1 : pcpStartTile.1.count symHash = 1 := by decide
      have h2 : pcpStartTile.2.count symHash = 2 := by decide
      omega
    rcases list_split_first (fun p => p = pcpEndTile t) rest ⟨pcpEndTile t, hasEnd, rfl⟩ with
      ⟨pre, pend, tail, hrestEq, hpreNoEnd, hpendEq⟩
    subst hpendEq
    have hpre_no_end : ∀ p ∈ pre, p = pcpStartTile ∨
        ∃ q ∈ mpcpRegTiles k S, p = (rightStar symStar q.1, leftStar symStar q.2) := by
      intro p hp
      have hneEnd : p ≠ pcpEndTile t := hpreNoEnd p hp
      have hmemP : p ∈ rest := by rw [hrestEq]; simp [hp]
      rcases hmem_class p (List.mem_cons_of_mem _ hmemP) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hneEnd h)
    have hpre_not_mem_end :
        symEnd ∉ pcpStartTile.1 ++ (pre.map Prod.fst).flatten ++
          rightStar symStar (symLeft :: encSTWord t ++ [symRight, symHash]) ∧
        symEnd ∉ pcpStartTile.2 ++ (pre.map Prod.snd).flatten ++ [symStar] := by
      have hnot_star : ∀ w : List ℕ, (∀ x ∈ w, 2 ≤ x) →
          symEnd ∉ rightStar symStar w ∧ symEnd ∉ leftStar symStar w := by
        intro w hw
        constructor
        · intro h
          simp only [rightStar, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with ⟨x, hx, h1 | h1⟩
          · have := hw x hx; omega
          · omega
        · intro h
          simp only [leftStar, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with ⟨x, hx, h1 | h1⟩
          · omega
          · have := hw x hx; omega
      have h1 : ∀ p ∈ pre, symEnd ∉ p.1 ∧ symEnd ∉ p.2 := by
        intro p hp
        rcases hpre_no_end p hp with rfl | ⟨q, hq, rfl⟩
        · exact ⟨by decide, by decide⟩
        · have hqp := mpcpRegTiles_props k S hq
          exact ⟨(hnot_star q.1 hqp.2.2.1).1, (hnot_star q.2 hqp.2.2.2).2⟩
      have hno_t : ∀ x ∈ symLeft :: encSTWord t ++ [symRight, symHash], 2 ≤ x := by
        intro x hx
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, encSTWord,
          List.mem_map] at hx
        rcases hx with (rfl | ⟨c, _, rfl⟩) | (rfl | rfl)
        · omega
        · simp [encSTSym]; omega
        · omega
        · omega
      constructor
      · intro h
        simp only [List.mem_append] at h
        rcases h with (h | h) | h
        · exact (by decide : symEnd ∉ pcpStartTile.1) h
        · rcases List.mem_flatten.mp h with ⟨l, hl, hxl⟩
          rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
          exact (h1 p hp).1 hxl
        · exact (hnot_star _ hno_t).1 h
      · intro h
        simp only [List.mem_append, List.mem_singleton] at h
        rcases h with (h | h) | h
        · exact (by decide : symEnd ∉ pcpStartTile.2) h
        · rcases List.mem_flatten.mp h with ⟨l, hl, hxl⟩
          rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
          exact (h1 p hp).2 hxl
        · omega
    have hsplit_end : ∀ {u v u' v' : List ℕ},
        symEnd ∉ u → symEnd ∉ u' →
        u ++ symEnd :: v = u' ++ symEnd :: v' → u = u' := by
      intro u
      induction u with
      | nil =>
        intro v u' v' _ hu' h
        cases u' with
        | nil => rfl
        | cons x tl =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact False.elim (hu' (h.1 ▸ List.mem_cons_self))
      | cons a u ih =>
        intro v u' v' hu hu' h
        cases u' with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          exact False.elim (hu (h.1.symm ▸ List.mem_cons_self))
        | cons b u' =>
          simp only [List.cons_append, List.cons.injEq] at h
          rw [ih (fun hm => hu (List.mem_cons_of_mem a hm))
            (fun hm => hu' (List.mem_cons_of_mem b hm)) h.2, h.1]
    rw [hrestEq] at heq
    simp only [List.map_cons, List.map_append, List.flatten_cons, List.flatten_append,
      pcpEndTile, List.append_assoc] at heq
    have hpreEq :
        pcpStartTile.1 ++ (pre.map Prod.fst).flatten ++
          rightStar symStar (symLeft :: encSTWord t ++ [symRight, symHash]) =
        pcpStartTile.2 ++ (pre.map Prod.snd).flatten ++ [symStar] := by
      apply hsplit_end hpre_not_mem_end.1 hpre_not_mem_end.2
      simpa [List.append_assoc] using heq
    have hno_adj_star : ∀ (l : List ℕ), (∀ x ∈ l, x ≠ symStar) →
        ∀ u v : List ℕ, leftStar symStar l ++ [symStar] ≠ u ++ [symStar, symStar] ++ v := by
      intro l
      induction l with
      | nil =>
        intro _ u v h
        have hlen := congrArg List.length h
        simp [leftStar] at hlen
        omega
      | cons a l ih =>
        intro hl u v h
        have ha : a ≠ symStar := hl a List.mem_cons_self
        have hl' : ∀ x ∈ l, x ≠ symStar := fun x hx => hl x (List.mem_cons_of_mem a hx)
        simp only [leftStar, List.flatMap_cons, List.cons_append, List.nil_append] at h
        cases u with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact ha h.2.1
        | cons x u' =>
          cases u' with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
            exact ha h.2.1
          | cons y u'' =>
            simp only [List.cons_append, List.cons.injEq] at h
            exact ih hl' u'' v (by simpa [leftStar, List.append_assoc] using h.2.2)
    have hrhs_leftStar : ∃ W : List ℕ, (∀ x ∈ W, 2 ≤ x) ∧
        pcpStartTile.2 ++ (pre.map Prod.snd).flatten = leftStar symStar W := by
      have haux : ∀ l : List (List ℕ × List ℕ),
          (∀ p ∈ l, p = pcpStartTile ∨
            ∃ q ∈ mpcpRegTiles k S, p = (rightStar symStar q.1, leftStar symStar q.2)) →
          ∃ W : List ℕ, (∀ x ∈ W, 2 ≤ x) ∧ (l.map Prod.snd).flatten = leftStar symStar W := by
        intro l hl
        induction l with
        | nil => exact ⟨[], (fun _ h => nomatch h), rfl⟩
        | cons p tl ih =>
          rcases ih (fun q hq => hl q (List.mem_cons_of_mem p hq)) with ⟨W, hW, hWeq⟩
          rcases hl p List.mem_cons_self with rfl | ⟨q, hq, rfl⟩
          · refine ⟨[symHash, symLeft, symInit, symRight, symHash] ++ W, ?_, ?_⟩
            · intro x hx
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with (rfl | rfl | rfl | rfl | rfl) | h
              · omega
              · omega
              · omega
              · omega
              · omega
              · exact hW x h
            · simp only [List.map_cons, List.flatten_cons, pcpStartTile, hWeq, ← leftStar_append]
          · refine ⟨q.2 ++ W, ?_, ?_⟩
            · intro x hx
              rcases List.mem_append.mp hx with h | h
              · exact (mpcpRegTiles_props k S hq).2.2.2 x h
              · exact hW x h
            · simp [leftStar_append, hWeq]
      rcases haux pre hpre_no_end with ⟨W, hW, hWeq⟩
      refine ⟨[symHash, symLeft, symInit, symRight, symHash] ++ W, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl | rfl | rfl) | h
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact hW x h
      · simp only [pcpStartTile, hWeq, ← leftStar_append]
    have hpre_reg : ∀ p ∈ pre, ∃ q ∈ mpcpRegTiles k S,
        p = (rightStar symStar q.1, leftStar symStar q.2) := by
      intro p hp
      rcases hpre_no_end p hp with rfl | hreg
      · exfalso
        rcases List.append_of_mem hp with ⟨pre1, pre2, hpreSplit⟩
        have hendsStar : ∀ l : List (List ℕ × List ℕ),
            (∀ r ∈ l, r = pcpStartTile ∨
              ∃ q ∈ mpcpRegTiles k S, r = (rightStar symStar q.1, leftStar symStar q.2)) →
            ∃ u : List ℕ, pcpStartTile.1 ++ (l.map Prod.fst).flatten = u ++ [symStar] := by
          intro l hl
          induction l using List.reverseRecOn with
          | nil => exact ⟨[symStar, symHash], rfl⟩
          | append_singleton l r _ =>
            have hr := hl r (by simp)
            rcases hr with rfl | ⟨q, hq, rfl⟩
            · exact ⟨pcpStartTile.1 ++ (l.map Prod.fst).flatten ++ [symStar, symHash],
                by simp [pcpStartTile, rightStar, List.append_assoc]⟩
            · have hq1ne := (mpcpRegTiles_props k S hq).1
              have hrevNe : q.1.reverse ≠ [] := by simp [hq1ne]
              rcases List.exists_cons_of_ne_nil hrevNe with ⟨a, revRest, hrev⟩
              have hqa : q.1 = revRest.reverse ++ [a] := by
                have := congrArg List.reverse hrev
                simpa using this
              refine ⟨pcpStartTile.1 ++ (l.map Prod.fst).flatten ++
                rightStar symStar revRest.reverse ++ [a], ?_⟩
              simp [hqa, rightStar, List.append_assoc]
        rcases hendsStar pre1 (fun r hr => hpre_no_end r (by rw [hpreSplit]; simp [hr])) with
          ⟨u, hu⟩
        rcases hrhs_leftStar with ⟨W, hW, hWeq⟩
        rw [hWeq, hpreSplit] at hpreEq
        simp only [List.map_append, List.map_cons, List.flatten_append,
          List.flatten_cons] at hpreEq
        have hbad : leftStar symStar W ++ [symStar] =
            u ++ [symStar, symStar] ++
              (rightStar symStar [symHash] ++ (pre2.map Prod.fst).flatten ++
                rightStar symStar (symLeft :: encSTWord t ++ [symRight, symHash])) := by
          rw [← hpreEq]
          have hassoc :
              pcpStartTile.1 ++ ((pre1.map Prod.fst).flatten ++
                (pcpStartTile.1 ++ (pre2.map Prod.fst).flatten)) ++
                rightStar symStar (symLeft :: encSTWord t ++ [symRight, symHash]) =
              (pcpStartTile.1 ++ (pre1.map Prod.fst).flatten) ++ pcpStartTile.1 ++
                ((pre2.map Prod.fst).flatten ++
                  rightStar symStar (symLeft :: encSTWord t ++ [symRight, symHash])) := by
            simp [List.append_assoc]
          rw [hassoc, hu]
          simp [pcpStartTile, List.append_assoc]
        exact hno_adj_star W (fun x hx => by have := hW x hx; omega) u _ hbad
      · exact hreg
    have hexMid : ∀ l : List (List ℕ × List ℕ),
        (∀ p ∈ l, ∃ q ∈ mpcpRegTiles k S,
          p = (rightStar symStar q.1, leftStar symStar q.2)) →
        ∃ mid : List (List ℕ × List ℕ), (∀ q ∈ mid, q ∈ mpcpRegTiles k S) ∧
          l = mid.map fun q => (rightStar symStar q.1, leftStar symStar q.2) := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], (fun _ h => nomatch h), rfl⟩
      | cons p tl ih =>
        intro hl
        rcases hl p List.mem_cons_self with ⟨q, hq, rfl⟩
        rcases ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) with ⟨mid, hmid, rfl⟩
        refine ⟨q :: mid, ?_, rfl⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | h
        · exact hq
        · exact hmid r h
    rcases hexMid pre hpre_reg with ⟨mid, hmid, rfl⟩
    have hfilt := congrArg (List.filter fun x => decide (x ≠ symStar)) hpreEq
    have hflatR : ∀ l : List (List ℕ × List ℕ),
        ((l.map fun p => (rightStar symStar p.1, leftStar symStar p.2)).map Prod.fst).flatten =
        rightStar symStar (l.map Prod.fst).flatten := by
      intro l; induction l with
      | nil => rfl
      | cons p tl ih => simp only [List.map_cons, List.flatten_cons, ih, ← rightStar_append]
    have hflatL : ∀ l : List (List ℕ × List ℕ),
        ((l.map fun p => (rightStar symStar p.1, leftStar symStar p.2)).map Prod.snd).flatten =
        leftStar symStar (l.map Prod.snd).flatten := by
      intro l; induction l with
      | nil => rfl
      | cons p tl ih => simp only [List.map_cons, List.flatten_cons, ih, ← leftStar_append]
    rw [hflatR, hflatL] at hfilt
    simp only [List.filter_append, pcpStartTile, List.filter_cons] at hfilt
    have hmidNo1 : ∀ x ∈ (mid.map Prod.fst).flatten, x ≠ symStar := by
      intro x hx
      rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩
      rcases List.mem_map.mp hl with ⟨q, hq, rfl⟩
      have := (mpcpRegTiles_props k S (hmid q hq)).2.2.1 x hxl; omega
    have hmidNo2 : ∀ x ∈ (mid.map Prod.snd).flatten, x ≠ symStar := by
      intro x hx
      rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩
      rcases List.mem_map.mp hl with ⟨q, hq, rfl⟩
      have := (mpcpRegTiles_props k S (hmid q hq)).2.2.2 x hxl; omega
    have htNo : ∀ x ∈ symLeft :: encSTWord t ++ [symRight, symHash], x ≠ symStar := by
      intro x hx
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, encSTWord,
        List.mem_map] at hx
      rcases hx with (rfl | ⟨c, _, rfl⟩) | (rfl | rfl)
      · omega
      · simp [encSTSym]
      · omega
      · omega
    rw [filter_rightStar _ _ (by intro x hx; simp at hx; subst hx; decide),
      filter_rightStar _ _ hmidNo1, filter_rightStar _ _ htNo,
      filter_leftStar _ _ (by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide),
      filter_leftStar _ _ hmidNo2] at hfilt
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.append_nil] at hfilt
    exact semiThueDerives_of_mpcp_mid mid hmid (by simpa [List.append_assoc] using hfilt)

/-- **Exact Semi-Thue → PCP Equivalence:** `PCPHasSolution (pcpOfSemiThue k S t) ↔ SemiThueDerives S t`. -/
theorem pcpOfSemiThue_iff_semiThueDerives (k : ℕ) (S : SemiThueSys (Fin k)) (t : List (Fin k)) :
    PCPHasSolution (pcpOfSemiThue k S t) ↔ SemiThueDerives S t :=
  ⟨semiThueDerives_of_pcpOfSemiThue, pcpOfSemiThue_of_semiThueDerives⟩

private theorem computablePred_comp {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  rcases hp with ⟨inst, hdec⟩
  let : DecidablePred (fun a => p (f a)) := fun a => inst (f a)
  exact ⟨inferInstance, hdec.comp hf⟩

/-- Computability of `fun w : List Bool => pcpOfSemiThue k S (w.map ι)` for any fixed Semi-Thue
system `S` over `Fin k` and embedding `ι : Bool → Fin k`. -/
theorem computable_pcpOfSemiThue (k : ℕ) (S : SemiThueSys (Fin k)) (ι : Bool → Fin k) :
    Computable (fun w : List Bool => pcpOfSemiThue k S (w.map ι)) := by
  have henc : Primrec (fun w : List Bool => encSTWord (w.map ι)) := by
    have hmap : Primrec (fun w : List Bool => w.map (fun b => encSTSym (ι b))) := by
      have hf : Primrec (fun b : Bool => encSTSym (ι b)) :=
        (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
          (Primrec.const (encSTSym (ι true)))
          (Primrec.const (encSTSym (ι false)))).of_eq fun b => by cases b <;> rfl
      exact Primrec.list_map Primrec.id (hf.comp Primrec.snd).to₂
    have heq : (fun w : List Bool => encSTWord (w.map ι)) =
        fun w : List Bool => w.map (fun b => encSTSym (ι b)) := by
      funext w
      simp [encSTWord, List.map_map, Function.comp_def]
    rwa [heq]
  have hright : Primrec (rightStar symStar) := by
    have hstep : Primrec (fun a : ℕ => ([a, symStar] : List ℕ)) :=
      Primrec.list_cons.comp Primrec.id (Primrec.const [symStar])
    exact Primrec.list_flatMap Primrec.id (hstep.comp Primrec.snd).to₂
  have hend : Primrec (fun w : List Bool => pcpEndTile (w.map ι)) := by
    have hinner : Primrec (fun w : List Bool =>
        symLeft :: encSTWord (w.map ι) ++ [symRight, symHash]) :=
      Primrec.list_cons.comp (Primrec.const symLeft)
        (Primrec.list_append.comp henc (Primrec.const [symRight, symHash]))
    have hfst : Primrec (fun w : List Bool =>
        rightStar symStar (symLeft :: encSTWord (w.map ι) ++ [symRight, symHash]) ++ [symEnd]) :=
      Primrec.list_append.comp (hright.comp hinner) (Primrec.const [symEnd])
    exact Primrec.pair hfst (Primrec.const [symStar, symEnd])
  let pref : PCPInstance ℕ :=
    pcpStartTile :: (mpcpRegTiles k S).map (fun p => (rightStar symStar p.1, leftStar symStar p.2))
  have hall : Primrec (fun w : List Bool => pref ++ [pcpEndTile (w.map ι)]) :=
    Primrec.list_append.comp (Primrec.const pref)
      (Primrec.list_cons.comp hend (Primrec.const []))
  exact hall.to_comp

/-- **Undecidability of PCP Over `ℕ` (Promise Form with Nonempty All-Nonempty Instances):**
no computable predicate agrees with `PCPHasSolution` on all nonempty all-nonempty instances over `ℕ`. -/
theorem pcp_nat_undecidable :
    ¬ ∃ q : PCPInstance ℕ → Prop, ComputablePred q ∧
      ∀ P : PCPInstance ℕ, P ≠ [] → P.AllNonempty → (q P ↔ PCPHasSolution P) := by
  rintro ⟨q, hqcomp, hqagree⟩
  rcases post43_semiThue_word_problem_undecidable with ⟨k, S, ι, _, hundec⟩
  have hcomp : ComputablePred (fun w : List Bool => q (pcpOfSemiThue k S (w.map ι))) :=
    computablePred_comp hqcomp (computable_pcpOfSemiThue k S ι)
  have heq : (fun w : List Bool => q (pcpOfSemiThue k S (w.map ι))) =
      (fun w : List Bool => SemiThueDerives S (w.map ι)) := by
    funext w
    apply propext
    have hne : pcpOfSemiThue k S (w.map ι) ≠ [] := by simp [pcpOfSemiThue]
    exact (hqagree _ hne (pcpOfSemiThue_allNonempty k S (w.map ι))).trans
      (pcpOfSemiThue_iff_semiThueDerives k S (w.map ι))
  rw [heq] at hcomp
  exact hundec hcomp

/-- Prefix-free unary-delimited binary encoding of a natural number: `c ↦ true :: replicate c false`. -/
def encodeNatToBool (c : ℕ) : List Bool :=
  true :: List.replicate c false

/-- Binary encoding of a word over `ℕ`. -/
def encodeWordToBool (w : List ℕ) : List Bool :=
  w.flatMap encodeNatToBool

/-- Binary encoding of a `PCPInstance ℕ` into a `PCPInstance Bool`. -/
def encodePCPToBool (P : PCPInstance ℕ) : PCPInstance Bool :=
  P.map fun p => (encodeWordToBool p.1, encodeWordToBool p.2)

private theorem encodeWordToBool_append (u v : List ℕ) :
    encodeWordToBool (u ++ v) = encodeWordToBool u ++ encodeWordToBool v := by
  simp [encodeWordToBool, List.flatMap_append]

private theorem countLeadingFalse_replicate (n : ℕ) (rest : List Bool)
    (h : rest = [] ∨ rest.head? = some true) :
    (List.replicate n false ++ rest).takeWhile (· == false) = List.replicate n false := by
  induction n with
  | zero =>
    rcases h with rfl | hh
    · rfl
    · cases rest with
      | nil => simp at hh
      | cons b tl =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, List.takeWhile_cons, beq_self_eq_true,
      ↓reduceIte, ih]

private theorem encodeWordToBool_injective : Function.Injective encodeWordToBool := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b v' => simp [encodeWordToBool, encodeNatToBool] at h
  | cons a u ih =>
    intro v h
    cases v with
    | nil => simp [encodeWordToBool, encodeNatToBool] at h
    | cons b v' =>
      simp only [encodeWordToBool, List.flatMap_cons, encodeNatToBool, List.cons_append,
        List.cons.injEq] at h
      have hhead : ∀ w : List ℕ,
          encodeWordToBool w = [] ∨ (encodeWordToBool w).head? = some true := by
        intro w
        cases w with
        | nil => exact Or.inl rfl
        | cons x w' => exact Or.inr (by simp [encodeWordToBool, encodeNatToBool])
      have htw := congrArg (List.takeWhile (· == false)) h.2
      change (List.replicate a false ++ encodeWordToBool u).takeWhile (· == false) =
        (List.replicate b false ++ encodeWordToBool v').takeWhile (· == false) at htw
      rw [countLeadingFalse_replicate a _ (hhead u),
        countLeadingFalse_replicate b _ (hhead v')] at htw
      have hab : a = b := by
        have := congrArg List.length htw
        simpa using this
      subst hab
      have htail : encodeWordToBool u = encodeWordToBool v' := List.append_cancel_left h.2
      rw [ih htail]

/-- Binary encoding preserves `AllNonempty`. -/
theorem encodePCPToBool_allNonempty {P : PCPInstance ℕ} (h : P.AllNonempty) :
    (encodePCPToBool P).AllNonempty := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  rcases h q hq with ⟨h1, h2⟩
  rcases List.exists_cons_of_ne_nil h1 with ⟨a, _, ha⟩
  rcases List.exists_cons_of_ne_nil h2 with ⟨b, _, hb⟩
  exact ⟨by simp [ha, encodeWordToBool, encodeNatToBool],
    by simp [hb, encodeWordToBool, encodeNatToBool]⟩

/-- Binary encoding preserves PCP solvability identically. -/
theorem encodePCPToBool_iff (P : PCPInstance ℕ) :
    PCPHasSolution (encodePCPToBool P) ↔ PCPHasSolution P := by
  rw [pcpHasSolution_iff_mem_list, pcpHasSolution_iff_mem_list]
  have hflat : ∀ ts : List (List ℕ × List ℕ),
      ((ts.map fun p => (encodeWordToBool p.1, encodeWordToBool p.2)).map Prod.fst).flatten =
        encodeWordToBool (ts.map Prod.fst).flatten ∧
      ((ts.map fun p => (encodeWordToBool p.1, encodeWordToBool p.2)).map Prod.snd).flatten =
        encodeWordToBool (ts.map Prod.snd).flatten := by
    intro ts
    induction ts with
    | nil => simp [encodeWordToBool]
    | cons p tl ih =>
      simp only [List.map_cons, List.flatten_cons, encodeWordToBool_append, ih.1, ih.2, and_self]
  constructor
  · rintro ⟨ts, hne, hmem, heq⟩
    have hex : ∀ l : List (List Bool × List Bool), (∀ p ∈ l, p ∈ encodePCPToBool P) →
        ∃ l₀ : List (List ℕ × List ℕ), (∀ q ∈ l₀, q ∈ P) ∧
          l = l₀.map fun p => (encodeWordToBool p.1, encodeWordToBool p.2) := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], (fun _ h => nomatch h), rfl⟩
      | cons p tl ih =>
        intro hl
        rcases List.mem_map.mp (hl p List.mem_cons_self) with ⟨q, hq, rfl⟩
        rcases ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) with ⟨l₀, hl₀, rfl⟩
        refine ⟨q :: l₀, ?_, rfl⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | h
        · exact hq
        · exact hl₀ r h
    rcases hex ts hmem with ⟨l₀, hl₀, rfl⟩
    refine ⟨l₀, fun h => hne (by simp [h]), hl₀, ?_⟩
    rw [(hflat l₀).1, (hflat l₀).2] at heq
    exact encodeWordToBool_injective heq
  · rintro ⟨ts, hne, hmem, heq⟩
    refine ⟨ts.map fun p => (encodeWordToBool p.1, encodeWordToBool p.2),
      by simpa using hne, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact List.mem_map.mpr ⟨q, hmem q hq, rfl⟩
    · rw [(hflat ts).1, (hflat ts).2, heq]

/-- `encodePCPToBool` is computable (in fact primitive recursive). -/
theorem computable_encodePCPToBool : Computable encodePCPToBool := by
  have hrep : Primrec (fun c : ℕ => List.replicate c false) := by
    have hrec : Primrec (fun n : ℕ =>
        @Nat.rec (fun _ => List Bool) [] (fun _ acc => false :: acc) n) :=
      Primrec.nat_rec' Primrec.id (Primrec.const ([] : List Bool))
        (Primrec.list_cons.comp (Primrec.const false) (Primrec.snd.comp Primrec.snd)).to₂
    have heq : (fun c : ℕ => List.replicate c false) =
        fun n : ℕ => @Nat.rec (fun _ => List Bool) [] (fun _ acc => false :: acc) n := by
      funext n
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    rwa [heq]
  have hencNat : Primrec encodeNatToBool :=
    Primrec.list_cons.comp (Primrec.const true) hrep
  have hencWord : Primrec encodeWordToBool :=
    Primrec.list_flatMap Primrec.id (hencNat.comp Primrec.snd).to₂
  have hpair : Primrec (fun p : List ℕ × List ℕ => (encodeWordToBool p.1, encodeWordToBool p.2)) :=
    Primrec.pair (hencWord.comp Primrec.fst) (hencWord.comp Primrec.snd)
  exact (Primrec.list_map Primrec.id (hpair.comp Primrec.snd).to₂).to_comp

/-- **Undecidability of Binary PCP (`pcp_bool_undecidable`):**
no computable predicate agrees with `PCPHasSolution` on all nonempty all-nonempty binary PCP
instances `P : PCPInstance Bool`. -/
theorem pcp_bool_undecidable :
    ¬ ∃ q : PCPInstance Bool → Prop, ComputablePred q ∧
      ∀ P : PCPInstance Bool, P ≠ [] → P.AllNonempty → (q P ↔ PCPHasSolution P) := by
  rintro ⟨q, hqcomp, hqagree⟩
  apply pcp_nat_undecidable
  refine ⟨fun P => q (encodePCPToBool P), computablePred_comp hqcomp computable_encodePCPToBool, ?_⟩
  intro P hne hall
  have hne' : encodePCPToBool P ≠ [] := by simp [encodePCPToBool, hne]
  exact (hqagree _ hne' (encodePCPToBool_allNonempty hall)).trans (encodePCPToBool_iff P)

end PCPUndecidability

/-! ## Section 4: Tripakis (2004) PCP Undecidability of Regular Decentralized Control & Joint Obs -/

section Tripakis04Undecidability

/-- Prefix-cancellation reachability relation `PCPReach P (u, v)` on residual pairs `(u, v)` for a
binary PCP instance `P`: starts from any tile `(u_i, v_i) ∈ P`, closes under appending any tile
`(u_i, v_i) ∈ P`, and closes under cancelling equal leading symbols `(b :: u, b :: v) ↦ (u, v)`. -/
inductive PCPReach (P : PCPInstance Bool) : List Bool × List Bool → Prop where
  | base {p : List Bool × List Bool} : p ∈ P → PCPReach P p
  | append {u v : List Bool} {p : List Bool × List Bool} :
      PCPReach P (u, v) → p ∈ P → PCPReach P (u ++ p.1, v ++ p.2)
  | cancel {b : Bool} {u v : List Bool} :
      PCPReach P (b :: u, b :: v) → PCPReach P (u, v)

/-- **Exact Reachability-PCP Equivalence (`pcpReach_nil_iff_pcpHasSolution`):**
`([], [])` is reachable via tile-append and head-cancellation iff `P` has a PCP solution. -/
theorem pcpReach_nil_iff_pcpHasSolution (P : PCPInstance Bool) :
    PCPReach P ([], []) ↔ PCPHasSolution P := by
  rw [pcpHasSolution_iff_mem_list]
  constructor
  · intro h
    have hinv : ∀ pair, PCPReach P pair →
        ∃ (pref : List Bool) (ts : List (List Bool × List Bool)),
          ts ≠ [] ∧ (∀ p ∈ ts, p ∈ P) ∧
          pref ++ pair.1 = (ts.map Prod.fst).flatten ∧
          pref ++ pair.2 = (ts.map Prod.snd).flatten := by
      intro pair hp
      induction hp with
      | base hmem =>
        rename_i p
        exact ⟨[], [p], by simp, fun q hq => by simpa [List.mem_singleton.mp hq] using hmem,
          by simp, by simp⟩
      | append _ hmem ih =>
        rename_i u v p _
        rcases ih with ⟨pref, ts, hne, hts, h1, h2⟩
        refine ⟨pref, ts ++ [p], by simp, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.mp hq with hq' | hq'
          · exact hts q hq'
          · simpa [List.mem_singleton.mp hq'] using hmem
        · simp [← List.append_assoc, h1]
        · simp [← List.append_assoc, h2]
      | cancel _ ih =>
        rename_i b u v _
        rcases ih with ⟨pref, ts, hne, hts, h1, h2⟩
        exact ⟨pref ++ [b], ts, hne, hts, by simpa [List.append_assoc] using h1,
          by simpa [List.append_assoc] using h2⟩
    rcases hinv ([], []) h with ⟨pref, ts, hne, hts, h1, h2⟩
    simp only [List.append_nil] at h1 h2
    exact ⟨ts, hne, hts, h1.symm.trans h2⟩
  · rintro ⟨ts, hne, hmem, heq⟩
    have hreach : ∀ l : List (List Bool × List Bool), l ≠ [] → (∀ p ∈ l, p ∈ P) →
        PCPReach P ((l.map Prod.fst).flatten, (l.map Prod.snd).flatten) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro h; exact False.elim (h rfl)
      | append_singleton l p ih =>
        intro _ hl
        cases l with
        | nil =>
          simpa using PCPReach.base (hl p List.mem_cons_self)
        | cons q l' =>
          have hprev := ih (by simp) (fun r hr => hl r (List.mem_append_left _ hr))
          have hp := hl p (by simp)
          simpa using PCPReach.append hprev hp
    have hpair := hreach ts hne hmem
    rw [heq] at hpair
    have hcancelAll : ∀ w : List Bool, PCPReach P (w, w) → PCPReach P ([], []) := by
      intro w
      induction w with
      | nil => exact id
      | cons b w ih => intro hw; exact ih (PCPReach.cancel hw)
    exact hcancelAll _ hpair

/-- Fixed 13-event alphabet for Tripakis (2004)'s regular decentralized control and joint
observability reduction from binary PCP (`endW` is an unobservable, uncontrollable word delimiter
separating the regular body from the controllable decision events `c1`, `c2`). -/
inductive TripEvent : Type
  | sym1 (b : Bool)
  | hash1
  | sym2 (b : Bool)
  | hash2
  | bInit
  | bBad
  | bImp
  | bOr
  | endW
  | c1
  | c2
  deriving DecidableEq, Repr

/-- Agent `0` controls `{c1}`; agent `1` controls `{c2}`. -/
def tripCtrl : Fin 2 → Set TripEvent
  | ⟨0, _⟩ => { TripEvent.c1 }
  | ⟨1, _⟩ => { TripEvent.c2 }

/-- Agent `0` observes `{sym1 false, sym1 true, hash1}`; agent `1` observes
`{sym2 false, sym2 true, hash2}`. All branch markers, `endW`, `c1`, and `c2` are unobservable. -/
def tripObs : Fin 2 → Finset TripEvent
  | ⟨0, _⟩ => { .sym1 false, .sym1 true, .hash1 }
  | ⟨1, _⟩ => { .sym2 false, .sym2 true, .hash2 }

/-- Encode a binary pair `(u, v)` in Agent `0`'s observable alphabet (`u # v`). -/
def encPair1 (u v : List Bool) : List TripEvent :=
  u.map TripEvent.sym1 ++ [.hash1] ++ v.map TripEvent.sym1

/-- Encode a binary pair `(u, v)` in Agent `1`'s observable alphabet (`u # v`). -/
def encPair2 (u v : List Bool) : List TripEvent :=
  u.map TripEvent.sym2 ++ [.hash2] ++ v.map TripEvent.sym2

/-- Interleaved synchronized copy of a binary word `w` across both observable alphabets. -/
def syncWord (w : List Bool) : List TripEvent :=
  w.flatMap fun b => [.sym1 b, .sym2 b]

/-- Synchronized pair word `syncWord u ++ [hash1, hash2] ++ syncWord v`. -/
def syncPair (u v : List Bool) : List TripEvent :=
  syncWord u ++ [.hash1, .hash2] ++ syncWord v

/-- Tile-append implication trace for tile `(uᵢ, vᵢ) ∈ P`. -/
def tileStepWord (u v uᵢ vᵢ : List Bool) : List TripEvent :=
  syncWord u ++ uᵢ.map TripEvent.sym2 ++ [.hash1, .hash2] ++ syncWord v ++ vᵢ.map TripEvent.sym2

/-- Head-cancellation implication trace for bit `b`. -/
def cancelStepWord (b : Bool) (u v : List Bool) : List TripEvent :=
  [.sym1 b] ++ syncWord u ++ [.hash1, .hash2] ++ [.sym1 b] ++ syncWord v

private theorem proj0_syncWord (w : List Bool) :
    proj (tripObs 0) (syncWord w) = w.map TripEvent.sym1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [syncWord, proj, tripObs] at ih ⊢ <;> exact ih

private theorem proj1_syncWord (w : List Bool) :
    proj (tripObs 1) (syncWord w) = w.map TripEvent.sym2 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [syncWord, proj, tripObs] at ih ⊢ <;> exact ih

private theorem proj0_map_sym1 (w : List Bool) :
    proj (tripObs 0) (w.map TripEvent.sym1) = w.map TripEvent.sym1 := by
  apply proj_eq_self
  intro e he
  rcases List.mem_map.mp he with ⟨b, _, rfl⟩
  cases b <;> simp [tripObs]

private theorem proj0_map_sym2 (w : List Bool) :
    proj (tripObs 0) (w.map TripEvent.sym2) = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [proj, tripObs] at ih ⊢ <;> exact ih

private theorem proj1_map_sym2 (w : List Bool) :
    proj (tripObs 1) (w.map TripEvent.sym2) = w.map TripEvent.sym2 := by
  apply proj_eq_self
  intro e he
  rcases List.mem_map.mp he with ⟨b, _, rfl⟩
  cases b <;> simp [tripObs]

private theorem proj0_encPair1 (u v : List Bool) :
    proj (tripObs 0) (encPair1 u v) = encPair1 u v := by
  rw [encPair1, proj_append, proj_append, proj0_map_sym1, proj0_map_sym1]
  rfl

private theorem proj0_syncPair (u v : List Bool) :
    proj (tripObs 0) (syncPair u v) = encPair1 u v := by
  rw [syncPair, proj_append, proj_append, proj0_syncWord, proj0_syncWord]
  rfl

private theorem proj1_syncPair (u v : List Bool) :
    proj (tripObs 1) (syncPair u v) = encPair2 u v := by
  rw [syncPair, proj_append, proj_append, proj1_syncWord, proj1_syncWord]
  rfl

private theorem proj0_tileStepWord (u v uᵢ vᵢ : List Bool) :
    proj (tripObs 0) (tileStepWord u v uᵢ vᵢ) = encPair1 u v := by
  rw [tileStepWord, proj_append, proj_append, proj_append, proj_append,
    proj0_syncWord, proj0_map_sym2, proj0_syncWord, proj0_map_sym2]
  simp [encPair1, proj, tripObs]

private theorem proj1_tileStepWord (u v uᵢ vᵢ : List Bool) :
    proj (tripObs 1) (tileStepWord u v uᵢ vᵢ) = encPair2 (u ++ uᵢ) (v ++ vᵢ) := by
  rw [tileStepWord, proj_append, proj_append, proj_append, proj_append,
    proj1_syncWord, proj1_map_sym2, proj1_syncWord, proj1_map_sym2]
  have hhash : proj (tripObs 1) [.hash1, .hash2] = [.hash2] := rfl
  rw [hhash]
  simp [encPair2, List.map_append, List.append_assoc]

private theorem proj0_cancelStepWord (b : Bool) (u v : List Bool) :
    proj (tripObs 0) (cancelStepWord b u v) = encPair1 (b :: u) (b :: v) := by
  rw [cancelStepWord, proj_append, proj_append, proj_append, proj_append,
    proj0_syncWord, proj0_syncWord]
  have hhash : proj (tripObs 0) [.hash1, .hash2] = [.hash1] := rfl
  have hb : proj (tripObs 0) [.sym1 b] = [.sym1 b] := by cases b <;> rfl
  rw [hhash, hb]
  simp [encPair1]

private theorem proj1_cancelStepWord (b : Bool) (u v : List Bool) :
    proj (tripObs 1) (cancelStepWord b u v) = encPair2 u v := by
  rw [cancelStepWord, proj_append, proj_append, proj_append, proj_append,
    proj1_syncWord, proj1_syncWord]
  have hhash : proj (tripObs 1) [.hash1, .hash2] = [.hash2] := rfl
  have hb : proj (tripObs 1) [.sym1 b] = [] := by cases b <;> rfl
  rw [hhash, hb]
  simp [encPair2]

private theorem encPair1_injective {u₁ v₁ u₂ v₂ : List Bool}
    (h : encPair1 u₁ v₁ = encPair1 u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hsplit : ∀ (a b c d : List Bool),
      a.map TripEvent.sym1 ++ TripEvent.hash1 :: b.map TripEvent.sym1 =
      c.map TripEvent.sym1 ++ TripEvent.hash1 :: d.map TripEvent.sym1 → a = c ∧ b = d := by
    intro a
    induction a with
    | nil =>
      intro b c d h'
      cases c with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at h'
        exact ⟨rfl, List.map_injective_iff.mpr (fun _ _ hx => TripEvent.sym1.inj hx) h'⟩
      | cons x c' => simp at h'
    | cons x a' ih =>
      intro b c d h'
      cases c with
      | nil => simp at h'
      | cons y c' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at h'
        have hxy : x = y := TripEvent.sym1.inj h'.1
        subst hxy
        rcases ih b c' d h'.2 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  exact hsplit u₁ v₁ u₂ v₂ (by simpa [encPair1, List.append_assoc] using h)

private theorem encPair2_injective {u₁ v₁ u₂ v₂ : List Bool}
    (h : encPair2 u₁ v₁ = encPair2 u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hsplit : ∀ (a b c d : List Bool),
      a.map TripEvent.sym2 ++ TripEvent.hash2 :: b.map TripEvent.sym2 =
      c.map TripEvent.sym2 ++ TripEvent.hash2 :: d.map TripEvent.sym2 → a = c ∧ b = d := by
    intro a
    induction a with
    | nil =>
      intro b c d h'
      cases c with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at h'
        exact ⟨rfl, List.map_injective_iff.mpr (fun _ _ hx => TripEvent.sym2.inj hx) h'⟩
      | cons x c' => simp at h'
    | cons x a' ih =>
      intro b c d h'
      cases c with
      | nil => simp at h'
      | cons y c' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at h'
        have hxy : x = y := TripEvent.sym2.inj h'.1
        subst hxy
        rcases ih b c' d h'.2 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  exact hsplit u₁ v₁ u₂ v₂ (by simpa [encPair2, List.append_assoc] using h)

/-- Initial-tile regular language `{ encPair1 p.1 p.2 | p ∈ P }`. -/
def tripInitLang (P : PCPInstance Bool) : DESLang TripEvent :=
  { w | ∃ p ∈ P, w = encPair1 p.1 p.2 }

/-- Singleton bad-state regular language `{ [hash1] }`. -/
def tripBadLang : DESLang TripEvent :=
  { w | w = encPair1 [] [] }

/-- Regular implication-edge language combining tile-append and head-cancellation transitions. -/
def tripImpLang (P : PCPInstance Bool) : DESLang TripEvent :=
  { w | (∃ (p : List Bool × List Bool) (_ : p ∈ P) (u v : List Bool),
          w = tileStepWord u v p.1 p.2) ∨
        (∃ (b : Bool) (u v : List Bool), w = cancelStepWord b u v) }

/-- Regular identity-synchronization language `{ syncPair u v }`. -/
def tripOrLang : DESLang TripEvent :=
  { w | ∃ u v : List Bool, w = syncPair u v }

/-- Build a `RegularExpression` matching a single literal word `w`. -/
def wordRegex {α : Type*} : List α → RegularExpression α
  | [] => 1
  | a :: w => RegularExpression.char a * wordRegex w

private theorem wordRegex_matches {α : Type*} (w : List α) :
    (wordRegex w).matches' = { w } := by
  induction w with
  | nil =>
    ext u
    exact Iff.rfl
  | cons a w ih =>
    ext u
    simp only [wordRegex, RegularExpression.matches'_mul, RegularExpression.matches'_char, ih,
      Language.mem_mul]
    constructor
    · rintro ⟨x, rfl, y, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨[a], rfl, w, rfl, rfl⟩

/-- Regular expression for `syncWord` (`([sym1 false, sym2 false] + [sym1 true, sym2 true])*`). -/
def syncWordRegex : RegularExpression TripEvent :=
  (wordRegex [TripEvent.sym1 false, TripEvent.sym2 false] +
    wordRegex [TripEvent.sym1 true, TripEvent.sym2 true]).star

private theorem syncWordRegex_matches :
    syncWordRegex.matches' = { w | ∃ u : List Bool, w = syncWord u } := by
  ext w
  simp only [syncWordRegex, RegularExpression.matches'_star, RegularExpression.matches'_add,
    wordRegex_matches, Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    induction L with
    | nil => exact ⟨[], rfl⟩
    | cons seg tl ih =>
      rcases ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) with ⟨u, hu⟩
      have hseg := hL seg List.mem_cons_self
      simp only [Language.mem_add] at hseg
      rcases hseg with rfl | rfl
      · exact ⟨false :: u, by simp [syncWord, hu]⟩
      · exact ⟨true :: u, by simp [syncWord, hu]⟩
  · rintro ⟨u, rfl⟩
    refine ⟨u.map fun b => [TripEvent.sym1 b, TripEvent.sym2 b], ?_, ?_⟩
    · induction u with
      | nil => rfl
      | cons b tl ih =>
        rw [List.map_cons, List.flatten_cons, ← ih]
        rfl
    · intro y hy
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- Regular expression for `tripInitLang P`. -/
def tripInitRegex (P : PCPInstance Bool) : RegularExpression TripEvent :=
  P.foldr (fun p acc => wordRegex (encPair1 p.1 p.2) + acc) 0

/-- Regular expression for `tripBadLang`. -/
def tripBadRegex : RegularExpression TripEvent :=
  wordRegex (encPair1 [] [])

/-- Regular expression for `tripOrLang`. -/
def tripOrRegex : RegularExpression TripEvent :=
  syncWordRegex * wordRegex [.hash1, .hash2] * syncWordRegex

/-- Regular expression for `tripImpLang P`. -/
def tripImpRegex (P : PCPInstance Bool) : RegularExpression TripEvent :=
  P.foldr (fun p acc =>
      (syncWordRegex * wordRegex (p.1.map TripEvent.sym2) * wordRegex [.hash1, .hash2] *
        syncWordRegex * wordRegex (p.2.map TripEvent.sym2)) + acc)
    ((wordRegex [.sym1 false] * syncWordRegex * wordRegex [.hash1, .hash2] *
        wordRegex [.sym1 false] * syncWordRegex) +
     (wordRegex [.sym1 true] * syncWordRegex * wordRegex [.hash1, .hash2] *
        wordRegex [.sym1 true] * syncWordRegex))

/-- All four Tripakis (2004) constraint languages match their explicit regular expressions identically
(establishing regularity of every component language in the PCP reduction). -/
theorem tripakis_constraint_languages_match_regex (P : PCPInstance Bool) :
    (tripInitRegex P).matches' = tripInitLang P ∧
    tripBadRegex.matches' = tripBadLang ∧
    tripOrRegex.matches' = tripOrLang ∧
    (tripImpRegex P).matches' = tripImpLang P := by
  have hinit : (tripInitRegex P).matches' = tripInitLang P := by
    induction P with
    | nil =>
      ext w
      constructor
      · intro h; exact False.elim h
      · rintro ⟨_, h, _⟩; cases h
    | cons p tl ih =>
      ext w
      change w ∈ (wordRegex (encPair1 p.1 p.2) + tripInitRegex tl).matches' ↔ _
      rw [RegularExpression.matches'_add, Language.mem_add, wordRegex_matches, ih]
      simp only [tripInitLang, List.mem_cons]
      constructor
      · rintro (rfl | ⟨q, hq, rfl⟩)
        · exact ⟨p, Or.inl rfl, rfl⟩
        · exact ⟨q, Or.inr hq, rfl⟩
      · rintro ⟨q, rfl | hq, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨q, hq, rfl⟩
  have hbad : tripBadRegex.matches' = tripBadLang := by
    rw [tripBadRegex, wordRegex_matches]
    rfl
  have hor : tripOrRegex.matches' = tripOrLang := by
    ext w
    simp only [tripOrRegex, RegularExpression.matches'_mul, syncWordRegex_matches,
      wordRegex_matches]
    constructor
    · rintro ⟨_, ⟨_, ⟨u, rfl⟩, _, rfl, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
      exact ⟨u, v, rfl⟩
    · rintro ⟨u, v, rfl⟩
      exact ⟨syncWord u ++ [.hash1, .hash2], ⟨syncWord u, ⟨u, rfl⟩, [.hash1, .hash2], rfl, rfl⟩,
        syncWord v, ⟨v, rfl⟩, rfl⟩
  have himp : (tripImpRegex P).matches' = tripImpLang P := by
    have hbase : ((wordRegex [TripEvent.sym1 false] * syncWordRegex *
            wordRegex [TripEvent.hash1, TripEvent.hash2] *
            wordRegex [TripEvent.sym1 false] * syncWordRegex) +
          (wordRegex [TripEvent.sym1 true] * syncWordRegex *
            wordRegex [TripEvent.hash1, TripEvent.hash2] *
            wordRegex [TripEvent.sym1 true] * syncWordRegex)).matches' =
        { w | ∃ (b : Bool) (u v : List Bool), w = cancelStepWord b u v } := by
      ext w
      simp only [RegularExpression.matches'_add, RegularExpression.matches'_mul,
        wordRegex_matches, syncWordRegex_matches, Language.mem_add]
      constructor
      · rintro (⟨_, ⟨_, ⟨_, ⟨_, rfl, _, ⟨u, rfl⟩, rfl⟩, _, rfl, rfl⟩, _, rfl, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ |
                ⟨_, ⟨_, ⟨_, ⟨_, rfl, _, ⟨u, rfl⟩, rfl⟩, _, rfl, rfl⟩, _, rfl, rfl⟩, _, ⟨v, rfl⟩, rfl⟩)
        · exact ⟨false, u, v, rfl⟩
        · exact ⟨true, u, v, rfl⟩
      · rintro ⟨b, u, v, rfl⟩
        cases b
        · exact Or.inl ⟨_, ⟨_, ⟨_, ⟨[.sym1 false], rfl, syncWord u, ⟨u, rfl⟩, rfl⟩,
            [.hash1, .hash2], rfl, rfl⟩, [.sym1 false], rfl, rfl⟩, syncWord v, ⟨v, rfl⟩, rfl⟩
        · exact Or.inr ⟨_, ⟨_, ⟨_, ⟨[.sym1 true], rfl, syncWord u, ⟨u, rfl⟩, rfl⟩,
            [.hash1, .hash2], rfl, rfl⟩, [.sym1 true], rfl, rfl⟩, syncWord v, ⟨v, rfl⟩, rfl⟩
    clear hinit
    induction P with
    | nil =>
      simpa [tripImpRegex, tripImpLang] using hbase
    | cons p tl ih =>
      ext w
      change w ∈ ((syncWordRegex * wordRegex (p.1.map TripEvent.sym2) *
            wordRegex [TripEvent.hash1, TripEvent.hash2] * syncWordRegex *
            wordRegex (p.2.map TripEvent.sym2)) + tripImpRegex tl).matches' ↔ _
      rw [RegularExpression.matches'_add, Language.mem_add, ih]
      simp only [RegularExpression.matches'_mul, syncWordRegex_matches, wordRegex_matches,
        tripImpLang, List.mem_cons]
      constructor
      · rintro (⟨_, ⟨_, ⟨_, ⟨_, ⟨u, rfl⟩, _, rfl, rfl⟩, _, rfl, rfl⟩, _, ⟨v, rfl⟩, rfl⟩, _, rfl, rfl⟩ |
                (⟨q, hq, u, v, rfl⟩ | ⟨b, u, v, rfl⟩))
        · exact Or.inl ⟨p, Or.inl rfl, u, v, rfl⟩
        · exact Or.inl ⟨q, Or.inr hq, u, v, rfl⟩
        · exact Or.inr ⟨b, u, v, rfl⟩
      · rintro (⟨q, hqp | hq, u, v, rfl⟩ | ⟨b, u, v, rfl⟩)
        · subst hqp
          exact Or.inl ⟨_, ⟨_, ⟨_, ⟨syncWord u, ⟨u, rfl⟩, q.1.map TripEvent.sym2, rfl, rfl⟩,
            [.hash1, .hash2], rfl, rfl⟩, syncWord v, ⟨v, rfl⟩, rfl⟩,
            q.2.map TripEvent.sym2, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨q, hq, u, v, rfl⟩)
        · exact Or.inr (Or.inr ⟨b, u, v, rfl⟩)
  exact ⟨hinit, hbad, hor, himp⟩

/-- **Tripakis (2004) 2-Agent Joint Observability Constraint Problem:**
existence of local Boolean classifiers `f₁, f₂ : List TripEvent → Bool` (applied to
`proj (tripObs 0)` and `proj (tripObs 1)`) simultaneously separating the four regular languages
`tripInitLang P`, `tripBadLang`, `tripImpLang P`, and `tripOrLang`. -/
def TripakisJointObs (P : PCPInstance Bool) : Prop :=
  ∃ (f₁ f₂ : List TripEvent → Bool),
    (∀ w ∈ tripInitLang P, f₁ (proj (tripObs 0) w) = true) ∧
    (∀ w ∈ tripBadLang, f₁ (proj (tripObs 0) w) = false) ∧
    (∀ w ∈ tripImpLang P, ¬ (f₁ (proj (tripObs 0) w) = true ∧ f₂ (proj (tripObs 1) w) = true)) ∧
    (∀ w ∈ tripOrLang, f₁ (proj (tripObs 0) w) = true ∨ f₂ (proj (tripObs 1) w) = true)

/-- **Tripakis (2004) Joint Observability ↔ `¬ PCPHasSolution P`:**
the 4 regular constraint languages admit a 2-agent joint observer iff `P` has no PCP solution. -/
theorem tripakis04_joint_observability_iff_not_pcp (P : PCPInstance Bool) :
    TripakisJointObs P ↔ ¬ PCPHasSolution P := by
  rw [← pcpReach_nil_iff_pcpHasSolution]
  constructor
  · rintro ⟨f₁, f₂, hinit, hbad, himp, hor⟩ hnil
    have hprop : ∀ pair, PCPReach P pair → f₁ (encPair1 pair.1 pair.2) = true := by
      intro pair hr
      induction hr with
      | base hmem =>
        have h := hinit _ ⟨_, hmem, rfl⟩
        rwa [proj0_encPair1] at h
      | append _ hmem ih =>
        rename_i u v p _
        have hi := himp (tileStepWord u v p.1 p.2) (Or.inl ⟨p, hmem, u, v, rfl⟩)
        rw [proj0_tileStepWord, proj1_tileStepWord] at hi
        have hf2 : f₂ (encPair2 (u ++ p.1) (v ++ p.2)) ≠ true := fun h2 => hi ⟨ih, h2⟩
        have ho := hor (syncPair (u ++ p.1) (v ++ p.2)) ⟨u ++ p.1, v ++ p.2, rfl⟩
        rw [proj0_syncPair, proj1_syncPair] at ho
        rcases ho with h1 | h2
        · exact h1
        · exact False.elim (hf2 h2)
      | cancel _ ih =>
        rename_i b u v _
        have hi := himp (cancelStepWord b u v) (Or.inr ⟨b, u, v, rfl⟩)
        rw [proj0_cancelStepWord, proj1_cancelStepWord] at hi
        have hf2 : f₂ (encPair2 u v) ≠ true := fun h2 => hi ⟨ih, h2⟩
        have ho := hor (syncPair u v) ⟨u, v, rfl⟩
        rw [proj0_syncPair, proj1_syncPair] at ho
        rcases ho with h1 | h2
        · exact h1
        · exact False.elim (hf2 h2)
    have h1 := hprop ([], []) hnil
    have h0 := hbad (encPair1 [] []) rfl
    rw [proj0_encPair1] at h0
    rw [h1] at h0
    cases h0
  · intro hnot
    classical
    let f₁ : List TripEvent → Bool := fun x =>
      decide (∃ u v : List Bool, x = encPair1 u v ∧ PCPReach P (u, v))
    let f₂ : List TripEvent → Bool := fun y =>
      !decide (∃ u v : List Bool, y = encPair2 u v ∧ PCPReach P (u, v))
    refine ⟨f₁, f₂, ?_, ?_, ?_, ?_⟩
    · rintro w ⟨p, hp, rfl⟩
      rw [proj0_encPair1]
      simp only [f₁, decide_eq_true_eq]
      exact ⟨p.1, p.2, rfl, PCPReach.base hp⟩
    · intro w hw
      have hweq : w = encPair1 [] [] := hw
      subst hweq
      rw [proj0_encPair1]
      simp only [f₁, decide_eq_false_iff_not]
      rintro ⟨u, v, heq, hr⟩
      rcases encPair1_injective heq with ⟨rfl, rfl⟩
      exact hnot hr
    · rintro w (⟨p, hp, u, v, rfl⟩ | ⟨b, u, v, rfl⟩) ⟨h1, h2⟩
      · rw [proj0_tileStepWord] at h1
        rw [proj1_tileStepWord] at h2
        simp only [f₁, decide_eq_true_eq] at h1
        simp only [f₂, Bool.not_eq_true', decide_eq_false_iff_not] at h2
        rcases h1 with ⟨u', v', heq, hr⟩
        rcases encPair1_injective heq with ⟨rfl, rfl⟩
        exact h2 ⟨u ++ p.1, v ++ p.2, rfl, PCPReach.append hr hp⟩
      · rw [proj0_cancelStepWord] at h1
        rw [proj1_cancelStepWord] at h2
        simp only [f₁, decide_eq_true_eq] at h1
        simp only [f₂, Bool.not_eq_true', decide_eq_false_iff_not] at h2
        rcases h1 with ⟨u', v', heq, hr⟩
        rcases encPair1_injective heq with ⟨rfl, rfl⟩
        exact h2 ⟨u, v, rfl, PCPReach.cancel hr⟩
    · rintro w ⟨u, v, rfl⟩
      rw [proj0_syncPair, proj1_syncPair]
      by_cases hr : PCPReach P (u, v)
      · left
        simp only [f₁, decide_eq_true_eq]
        exact ⟨u, v, rfl, hr⟩
      · right
        simp only [f₂, Bool.not_eq_true', decide_eq_false_iff_not]
        rintro ⟨u', v', heq, hr'⟩
        rcases encPair2_injective heq with ⟨rfl, rfl⟩
        exact hr hr'

/-- Prefix-closed plant language `L(P)` for Tripakis (2004)'s 2-controller nonblocking
decentralized control reduction from binary PCP `P`: four disjoint uncontrollable-prefix branches
delimited by `endW` before controllable events `c1`, `c2`. -/
def tripPlantL (P : PCPInstance Bool) : DESLang TripEvent :=
  prefixClosure
    ({ s | ∃ w ∈ tripInitLang P, s = TripEvent.bInit :: w ++ [.endW, .c1] } ∪
     { s | ∃ w ∈ tripBadLang, s = TripEvent.bBad :: w ++ [.endW, .c1] } ∪
     { s | ∃ w ∈ tripImpLang P, s = TripEvent.bImp :: w ++ [.endW, .c1, .c2] } ∪
     { s | ∃ w ∈ tripOrLang,
       s = TripEvent.bOr :: w ++ [.endW, .c1] ∨ s = TripEvent.bOr :: w ++ [.endW, .c2] })

/-- Marked language `Lm(P)` for Tripakis (2004)'s plant. -/
def tripPlantLm (P : PCPInstance Bool) : DESLang TripEvent :=
  { s | (∃ w ∈ tripInitLang P, s = TripEvent.bInit :: w ++ [.endW, .c1]) ∨
        (∃ w ∈ tripBadLang, s = TripEvent.bBad :: w ++ [.endW]) ∨
        (∃ w ∈ tripImpLang P,
          s = TripEvent.bImp :: w ++ [.endW] ∨ s = TripEvent.bImp :: w ++ [.endW, .c1]) ∨
        (∃ w ∈ tripOrLang,
          s = TripEvent.bOr :: w ++ [.endW, .c1] ∨ s = TripEvent.bOr :: w ++ [.endW, .c2]) }

/-- Legal specification `E(P) ⊆ L(P)`: forbids `bBad :: w ++ [endW, c1]` and
`bImp :: w ++ [endW, c1, c2]`. -/
def tripSpecE (P : PCPInstance Bool) : DESLang TripEvent :=
  tripPlantL P \
    ({ s | ∃ w ∈ tripBadLang, s = TripEvent.bBad :: w ++ [.endW, .c1] } ∪
     { s | ∃ w ∈ tripImpLang P, s = TripEvent.bImp :: w ++ [.endW, .c1, .c2] })

private theorem trip_word_uncontrollable {w : List TripEvent}
    (h : ∀ e ∈ w, e ≠ .c1 ∧ e ≠ .c2) :
    ∀ e ∈ w, e ∈ systemUnctrl tripCtrl := by
  intro e he i
  match i with
  | ⟨0, _⟩ => exact (h e he).1
  | ⟨1, _⟩ => exact (h e he).2

private theorem trip_body_events_syncWord (w : List Bool) :
    ∀ e ∈ syncWord w, e ≠ .endW ∧ e ≠ .c1 ∧ e ≠ .c2 := by
  intro e he
  simp only [syncWord, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨_, _, rfl | rfl⟩ <;> simp

private theorem trip_body_events_langs (P : PCPInstance Bool) :
    (∀ w ∈ tripInitLang P, ∀ e ∈ w, e ≠ .endW ∧ e ≠ .c1 ∧ e ≠ .c2) ∧
    (∀ w ∈ tripBadLang, ∀ e ∈ w, e ≠ .endW ∧ e ≠ .c1 ∧ e ≠ .c2) ∧
    (∀ w ∈ tripImpLang P, ∀ e ∈ w, e ≠ .endW ∧ e ≠ .c1 ∧ e ≠ .c2) ∧
    (∀ w ∈ tripOrLang, ∀ e ∈ w, e ≠ .endW ∧ e ≠ .c1 ∧ e ≠ .c2) := by
  have hm1 : ∀ u : List Bool, ∀ e ∈ u.map TripEvent.sym1, e ≠ .endW ∧ e ≠ .c1 ∧ e ≠ .c2 := by
    intro u e he; rcases List.mem_map.mp he with ⟨_, _, rfl⟩; simp
  have hm2 : ∀ u : List Bool, ∀ e ∈ u.map TripEvent.sym2, e ≠ .endW ∧ e ≠ .c1 ∧ e ≠ .c2 := by
    intro u e he; rcases List.mem_map.mp he with ⟨_, _, rfl⟩; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro w ⟨p, _, rfl⟩ e he
    simp only [encPair1, List.mem_append, List.mem_singleton] at he
    rcases he with (h | rfl) | h
    · exact hm1 _ e h
    · simp
    · exact hm1 _ e h
  · rintro w rfl e he
    simp only [encPair1, List.map_nil, List.nil_append, List.append_nil, List.mem_singleton] at he
    subst he; simp
  · rintro w (⟨p, _, u, v, rfl⟩ | ⟨b, u, v, rfl⟩) e he
    · simp only [tileStepWord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (((h | h) | (rfl | rfl)) | h) | h
      · exact trip_body_events_syncWord u e h
      · exact hm2 _ e h
      · simp
      · simp
      · exact trip_body_events_syncWord v e h
      · exact hm2 _ e h
    · simp only [cancelStepWord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (((rfl | h) | (rfl | rfl)) | rfl) | h
      · simp
      · exact trip_body_events_syncWord u e h
      · simp
      · simp
      · simp
      · exact trip_body_events_syncWord v e h
  · rintro w ⟨u, v, rfl⟩ e he
    simp only [syncPair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (h | (rfl | rfl)) | h
    · exact trip_body_events_syncWord u e h
    · simp
    · simp
    · exact trip_body_events_syncWord v e h

private theorem split_at_endW {u v u' v' : List TripEvent}
    (hu : TripEvent.endW ∉ u) (hu' : TripEvent.endW ∉ u')
    (h : u ++ TripEvent.endW :: v = u' ++ TripEvent.endW :: v') : u = u' ∧ v = v' := by
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => simpa using h
    | cons x tl =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact False.elim (hu' (h.1 ▸ List.mem_cons_self))
  | cons a u ih =>
    cases u' with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact False.elim (hu (h.1.symm ▸ List.mem_cons_self))
    | cons b u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih (fun hm => hu (List.mem_cons_of_mem a hm))
        (fun hm => hu' (List.mem_cons_of_mem b hm)) h.2 with ⟨rfl, rfl⟩
      exact ⟨by simp [h.1], rfl⟩

private theorem proj_branch_endW (b : TripEvent)
    (hb0 : b ∉ tripObs 0) (hb1 : b ∉ tripObs 1) (w : List TripEvent) :
    proj (tripObs 0) (b :: w ++ [.endW]) = proj (tripObs 0) w ∧
    proj (tripObs 1) (b :: w ++ [.endW]) = proj (tripObs 1) w := by
  constructor
  · rw [List.cons_append, proj_cons]
    simp only [hb0, ↓reduceIte, proj_append]
    simp [proj, tripObs]
  · rw [List.cons_append, proj_cons]
    simp only [hb1, ↓reduceIte, proj_append]
    simp [proj, tripObs]

private theorem prefix_of_append_two {α : Type*} {u s : List α} {x y : α}
    (h : s <+: u ++ [x, y]) :
    s = u ++ [x, y] ∨ s = u ++ [x] ∨ s <+: u := by
  rcases h with ⟨v, hv⟩
  cases v with
  | nil => exact Or.inl (by simpa using hv)
  | cons a v' =>
    cases v' with
    | nil =>
      have h1 : s ++ [a] = (u ++ [x]) ++ [y] := by simpa [List.append_assoc] using hv
      exact Or.inr (Or.inl (List.append_inj_left' h1 rfl))
    | cons b v'' =>
      have hlen : s.length ≤ u.length := by
        have := congrArg List.length hv
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      have htake : (u ++ [x, y]).take s.length = s := by
        rw [← hv, List.take_left]
      rw [List.take_append_of_le_length hlen] at htake
      exact Or.inr (Or.inr (htake ▸ List.take_prefix s.length u))

private theorem prefix_of_append_one {α : Type*} {u s : List α} {x : α}
    (h : s <+: u ++ [x]) :
    s = u ++ [x] ∨ s <+: u := by
  rcases h with ⟨v, hv⟩
  cases v with
  | nil => exact Or.inl (by simpa using hv)
  | cons a v' =>
    have hlen : s.length ≤ u.length := by
      have := congrArg List.length hv
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    have htake : (u ++ [x]).take s.length = s := by
      rw [← hv, List.take_left]
    rw [List.take_append_of_le_length hlen] at htake
    exact Or.inr (htake ▸ List.take_prefix s.length u)

/-- **Tripakis (2004) Nonblocking 2-Controller Decentralized Control ↔ `¬ PCPHasSolution P`:**
for any binary PCP instance `P`, there exists a 2-agent nonblocking decentralized supervisor family
`fam` keeping `closedLoopLang (tripPlantL P) (conjSupervisor fam) ⊆ tripSpecE P` iff `P` has no
PCP solution. -/
theorem tripakis04_decentralized_control_iff_not_pcp (P : PCPInstance Bool) :
    (∃ fam : DecentSupervisorFam 2 TripEvent tripCtrl tripObs,
      IsNonblocking (tripPlantL P) (tripPlantLm P) (conjSupervisor fam) ∧
      closedLoopLang (tripPlantL P) (conjSupervisor fam) ⊆ tripSpecE P) ↔
      ¬ PCPHasSolution P := by
  rw [← tripakis04_joint_observability_iff_not_pcp]
  have hpcL : IsPrefixClosed (tripPlantL P) := isPrefixClosed_prefixClosure _
  have hnilL : ([] : List TripEvent) ∈ tripPlantL P :=
    ⟨TripEvent.bBad :: encPair1 [] [] ++ [.endW, .c1],
      Or.inl (Or.inl (Or.inr ⟨_, rfl, rfl⟩))⟩
  have hbody := trip_body_events_langs P
  constructor
  · rintro ⟨fam, hnb, hsub⟩
    classical
    let f₁ : List TripEvent → Bool := fun x =>
      decide (∃ s : List TripEvent, proj (tripObs 0) s = x ∧
        TripEvent.c1 ∈ (fam.localSup 0).enable s)
    let f₂ : List TripEvent → Bool := fun y =>
      decide (∃ s : List TripEvent, proj (tripObs 1) s = y ∧
        TripEvent.c2 ∈ (fam.localSup 1).enable s)
    have hf1_iff : ∀ s : List TripEvent,
        f₁ (proj (tripObs 0) s) = true ↔ TripEvent.c1 ∈ (fam.localSup 0).enable s := by
      intro s
      simp only [f₁, decide_eq_true_eq]
      constructor
      · rintro ⟨s', hproj, hmem⟩
        rwa [(fam.localSup 0).feasible s' s hproj] at hmem
      · intro hmem; exact ⟨s, rfl, hmem⟩
    have hf2_iff : ∀ s : List TripEvent,
        f₂ (proj (tripObs 1) s) = true ↔ TripEvent.c2 ∈ (fam.localSup 1).enable s := by
      intro s
      simp only [f₂, decide_eq_true_eq]
      constructor
      · rintro ⟨s', hproj, hmem⟩
        rwa [(fam.localSup 1).feasible s' s hproj] at hmem
      · intro hmem; exact ⟨s, rfl, hmem⟩
    have hcl_un : ∀ (b : TripEvent) (hb : b ≠ .c1 ∧ b ≠ .c2) (w : List TripEvent),
        (∀ e ∈ w, e ≠ .endW ∧ e ≠ .c1 ∧ e ≠ .c2) → (b :: w ++ [.endW]) ∈ tripPlantL P →
        (b :: w ++ [.endW]) ∈ closedLoopLang (tripPlantL P) (conjSupervisor fam) := by
      intro b hb w hw hL
      have hall : ∀ e ∈ b :: w ++ [.endW], e ∈ systemUnctrl tripCtrl :=
        trip_word_uncontrollable fun e he => by
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
            or_false] at he
          rcases he with rfl | h' | rfl
          · exact hb
          · exact ⟨(hw e h').2.1, (hw e h').2.2⟩
          · simp
      simpa using closedLoopLang_append_uncontrollable hpcL (conjSupervisor fam)
        (closedLoopLang.nil hnilL) hall (by simpa using hL)
    refine ⟨f₁, f₂, ?_, ?_, ?_, ?_⟩
    · -- `tripInitLang P`
      intro w hw
      have hbwL : TripEvent.bInit :: w ++ [.endW] ∈ tripPlantL P :=
        ⟨[.c1], Or.inl (Or.inl (Or.inl ⟨w, hw, by simp [List.append_assoc]⟩))⟩
      have hbwCL := hcl_un .bInit (by simp) w (hbody.1 w hw) hbwL
      rw [← hnb] at hbwCL
      rcases hbwCL with ⟨v, hvCL, hvLm⟩
      rcases hvLm with ⟨w', hw', heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq | heq⟩ | ⟨_, _, heq | heq⟩
      · simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
        have hno1 : TripEvent.endW ∉ w := fun h => (hbody.1 w hw .endW h).1 rfl
        have hno2 : TripEvent.endW ∉ w' := fun h => (hbody.1 w' hw' .endW h).1 rfl
        rcases split_at_endW hno1 hno2 (by simpa [List.append_assoc] using heq) with ⟨rfl, hvEq⟩
        have hv1 : v = [.c1] := by simpa using hvEq
        subst hv1
        have hdrop := closedLoopLang_dropLast hvCL
        have hc1 : TripEvent.c1 ∈ (fam.localSup 0).enable (TripEvent.bInit :: w ++ [.endW]) :=
          Set.mem_iInter.mp hdrop.2 0
        rw [← (proj_branch_endW .bInit (by decide) (by decide) w).1]
        exact (hf1_iff _).mpr hc1
      · simp at heq
      · simp at heq
      · simp at heq
      · simp at heq
      · simp at heq
    · -- `tripBadLang`
      rintro w rfl
      have hbwL : TripEvent.bBad :: encPair1 [] [] ++ [.endW] ∈ tripPlantL P :=
        ⟨[.c1], Or.inl (Or.inl (Or.inr ⟨_, rfl, by simp [List.append_assoc]⟩))⟩
      have hbwCL := hcl_un .bBad (by simp) _ (hbody.2.1 _ rfl) hbwL
      rw [← (proj_branch_endW .bBad (by decide) (by decide) _).1]
      apply Bool.eq_false_iff.mpr
      intro h1
      have hc1 := (hf1_iff _).mp h1
      have hboth : TripEvent.c1 ∈
          (conjSupervisor fam).enable (TripEvent.bBad :: encPair1 [] [] ++ [.endW]) :=
        Set.mem_iInter.mpr fun i => match i with
          | ⟨0, _⟩ => hc1
          | ⟨1, _⟩ => (fam.localSup 1).admissible _ (by simp [tripCtrl])
      have hbadCL : (TripEvent.bBad :: encPair1 [] [] ++ [.endW]) ++ [.c1] ∈
          closedLoopLang (tripPlantL P) (conjSupervisor fam) :=
        closedLoopLang.snoc hbwCL hboth
          (subset_prefixClosure _ (Or.inl (Or.inl (Or.inr ⟨_, rfl, by simp [List.append_assoc]⟩))))
      exact (hsub hbadCL).2 (Or.inl ⟨_, rfl, by simp [List.append_assoc]⟩)
    · -- `tripImpLang P`
      intro w hw ⟨h1, h2⟩
      have hbwL : TripEvent.bImp :: w ++ [.endW] ∈ tripPlantL P :=
        ⟨[.c1, .c2], Or.inl (Or.inr ⟨w, hw, by simp [List.append_assoc]⟩)⟩
      have hbwCL := hcl_un .bImp (by simp) w (hbody.2.2.1 w hw) hbwL
      rw [← (proj_branch_endW .bImp (by decide) (by decide) w).1] at h1
      have hc1 := (hf1_iff _).mp h1
      have hc1_all : TripEvent.c1 ∈
          (conjSupervisor fam).enable (TripEvent.bImp :: w ++ [.endW]) :=
        Set.mem_iInter.mpr fun i => match i with
          | ⟨0, _⟩ => hc1
          | ⟨1, _⟩ => (fam.localSup 1).admissible _ (by simp [tripCtrl])
      have hstep1L : (TripEvent.bImp :: w ++ [.endW]) ++ [.c1] ∈ tripPlantL P :=
        ⟨[.c2], Or.inl (Or.inr ⟨w, hw, by simp [List.append_assoc]⟩)⟩
      have hstep1CL := closedLoopLang.snoc hbwCL hc1_all hstep1L
      have hproj1 : proj (tripObs 1) ((TripEvent.bImp :: w ++ [.endW]) ++ [.c1]) =
          proj (tripObs 1) w := by
        rw [proj_append, (proj_branch_endW .bImp (by decide) (by decide) w).2]
        simp [proj, tripObs]
      rw [← hproj1] at h2
      have hc2 := (hf2_iff _).mp h2
      have hc2_all : TripEvent.c2 ∈
          (conjSupervisor fam).enable ((TripEvent.bImp :: w ++ [.endW]) ++ [.c1]) :=
        Set.mem_iInter.mpr fun i => match i with
          | ⟨0, _⟩ => (fam.localSup 0).admissible _ (by simp [tripCtrl])
          | ⟨1, _⟩ => hc2
      have hstep2L : ((TripEvent.bImp :: w ++ [.endW]) ++ [.c1]) ++ [.c2] ∈ tripPlantL P :=
        subset_prefixClosure _ (Or.inl (Or.inr ⟨w, hw, by simp [List.append_assoc]⟩))
      have hstep2CL := closedLoopLang.snoc hstep1CL hc2_all hstep2L
      exact (hsub hstep2CL).2 (Or.inr ⟨w, hw, by simp [List.append_assoc]⟩)
    · -- `tripOrLang`
      intro w hw
      have hbwL : TripEvent.bOr :: w ++ [.endW] ∈ tripPlantL P :=
        ⟨[.c1], Or.inr ⟨w, hw, Or.inl (by simp [List.append_assoc])⟩⟩
      have hbwCL := hcl_un .bOr (by simp) w (hbody.2.2.2 w hw) hbwL
      rw [← hnb] at hbwCL
      rcases hbwCL with ⟨v, hvCL, hvLm⟩
      rcases hvLm with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq | heq⟩ | ⟨w', hw', heq | heq⟩
      · simp at heq
      · simp at heq
      · simp at heq
      · simp at heq
      · simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
        have hno1 : TripEvent.endW ∉ w := fun h => (hbody.2.2.2 w hw .endW h).1 rfl
        have hno2 : TripEvent.endW ∉ w' := fun h => (hbody.2.2.2 w' hw' .endW h).1 rfl
        rcases split_at_endW hno1 hno2 (by simpa [List.append_assoc] using heq) with ⟨rfl, hvEq⟩
        have hv1 : v = [.c1] := by simpa using hvEq
        subst hv1
        have hdrop := closedLoopLang_dropLast hvCL
        have hc1 : TripEvent.c1 ∈ (fam.localSup 0).enable (TripEvent.bOr :: w ++ [.endW]) :=
          Set.mem_iInter.mp hdrop.2 0
        rw [← (proj_branch_endW .bOr (by decide) (by decide) w).1]
        exact Or.inl ((hf1_iff _).mpr hc1)
      · simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
        have hno1 : TripEvent.endW ∉ w := fun h => (hbody.2.2.2 w hw .endW h).1 rfl
        have hno2 : TripEvent.endW ∉ w' := fun h => (hbody.2.2.2 w' hw' .endW h).1 rfl
        rcases split_at_endW hno1 hno2 (by simpa [List.append_assoc] using heq) with ⟨rfl, hvEq⟩
        have hv2 : v = [.c2] := by simpa using hvEq
        subst hv2
        have hdrop := closedLoopLang_dropLast hvCL
        have hc2 : TripEvent.c2 ∈ (fam.localSup 1).enable (TripEvent.bOr :: w ++ [.endW]) :=
          Set.mem_iInter.mp hdrop.2 1
        rw [← (proj_branch_endW .bOr (by decide) (by decide) w).2]
        exact Or.inr ((hf2_iff _).mpr hc2)
  · rintro ⟨f₁, f₂, hinit, hbad, himp, hor⟩
    let fam : DecentSupervisorFam 2 TripEvent tripCtrl tripObs :=
      { localSup := fun i =>
          match i with
          | ⟨0, _⟩ =>
            { enable := fun s =>
                (tripCtrl 0)ᶜ ∪ { e | e = .c1 ∧ f₁ (proj (tripObs 0) s) = true }
              admissible := fun _ _ h => Or.inl h
              feasible := fun _ _ hproj => by
                have h0 : tripObs ⟨0, by decide⟩ = tripObs 0 := rfl
                rw [h0] at hproj; rw [hproj] }
          | ⟨1, _⟩ =>
            { enable := fun s =>
                (tripCtrl 1)ᶜ ∪ { e | e = .c2 ∧ f₂ (proj (tripObs 1) s) = true }
              admissible := fun _ _ h => Or.inl h
              feasible := fun _ _ hproj => by
                have h1 : tripObs ⟨1, by decide⟩ = tripObs 1 := rfl
                rw [h1] at hproj; rw [hproj] } }
    have hen1 : ∀ s, TripEvent.c1 ∈ (conjSupervisor fam).enable s ↔
        f₁ (proj (tripObs 0) s) = true := by
      intro s
      constructor
      · intro h
        rcases Set.mem_iInter.mp h 0 with hnc | ⟨_, hf1⟩
        · exact False.elim (hnc rfl)
        · exact hf1
      · intro hf1
        apply Set.mem_iInter.mpr
        intro i
        match i with
        | ⟨0, _⟩ => exact Or.inr ⟨rfl, hf1⟩
        | ⟨1, _⟩ => exact Or.inl (by simp [tripCtrl])
    have hen2 : ∀ s, TripEvent.c2 ∈ (conjSupervisor fam).enable s ↔
        f₂ (proj (tripObs 1) s) = true := by
      intro s
      constructor
      · intro h
        rcases Set.mem_iInter.mp h 1 with hnc | ⟨_, hf2⟩
        · exact False.elim (hnc rfl)
        · exact hf2
      · intro hf2
        apply Set.mem_iInter.mpr
        intro i
        match i with
        | ⟨0, _⟩ => exact Or.inl (by simp [tripCtrl])
        | ⟨1, _⟩ => exact Or.inr ⟨rfl, hf2⟩
    have hcl_un : ∀ (b : TripEvent) (hb : b ≠ .c1 ∧ b ≠ .c2) (w : List TripEvent),
        (∀ e ∈ w, e ≠ .endW ∧ e ≠ .c1 ∧ e ≠ .c2) → (b :: w ++ [.endW]) ∈ tripPlantL P →
        (b :: w ++ [.endW]) ∈ closedLoopLang (tripPlantL P) (conjSupervisor fam) := by
      intro b hb w hw hL
      have hall : ∀ e ∈ b :: w ++ [.endW], e ∈ systemUnctrl tripCtrl :=
        trip_word_uncontrollable fun e he => by
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
            or_false] at he
          rcases he with rfl | h' | rfl
          · exact hb
          · exact ⟨(hw e h').2.1, (hw e h').2.2⟩
          · simp
      simpa using closedLoopLang_append_uncontrollable hpcL (conjSupervisor fam)
        (closedLoopLang.nil hnilL) hall (by simpa using hL)
    have hsubE : closedLoopLang (tripPlantL P) (conjSupervisor fam) ⊆ tripSpecE P := by
      intro s hs
      refine ⟨closedLoopLang_subset_L _ hs, ?_⟩
      rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · have hs' : (TripEvent.bBad :: w ++ [.endW]) ++ [.c1] ∈
            closedLoopLang (tripPlantL P) (conjSupervisor fam) := by
          simpa [List.append_assoc] using hs
        have hc1 := (hen1 _).mp (closedLoopLang_dropLast hs').2
        rw [(proj_branch_endW .bBad (by decide) (by decide) w).1, hbad w hw] at hc1
        cases hc1
      · have hs' : ((TripEvent.bImp :: w ++ [.endW]) ++ [.c1]) ++ [.c2] ∈
            closedLoopLang (tripPlantL P) (conjSupervisor fam) := by
          simpa [List.append_assoc] using hs
        obtain ⟨hs1, hc2⟩ := closedLoopLang_dropLast hs'
        have hc1 := (hen1 _).mp (closedLoopLang_dropLast hs1).2
        have hc2' := (hen2 _).mp hc2
        rw [(proj_branch_endW .bImp (by decide) (by decide) w).1] at hc1
        have hp1 : proj (tripObs 1) ((TripEvent.bImp :: w ++ [.endW]) ++ [.c1]) =
            proj (tripObs 1) w := by
          rw [proj_append, (proj_branch_endW .bImp (by decide) (by decide) w).2]
          simp [proj, tripObs]
        rw [hp1] at hc2'
        exact himp w hw ⟨hc1, hc2'⟩
    refine ⟨fam, ?_, hsubE⟩
    apply Set.Subset.antisymm
    · rintro s ⟨v, hvCL, _⟩
      exact isPrefixClosed_closedLoopLang _ _ hvCL s ⟨v, rfl⟩
    · intro s hsCL
      have hsL : s ∈ tripPlantL P := closedLoopLang_subset_L _ hsCL
      rw [tripPlantL, mem_prefixClosure_iff] at hsL
      rcases hsL with ⟨full, hfull, hpre⟩
      rcases hfull with (((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl | rfl⟩)
      · -- `bInit` branch
        have hbwL : TripEvent.bInit :: w ++ [.endW] ∈ tripPlantL P :=
          ⟨[.c1], Or.inl (Or.inl (Or.inl ⟨w, hw, by simp [List.append_assoc]⟩))⟩
        have hbwCL := hcl_un .bInit (by simp) w (hbody.1 w hw) hbwL
        have hc1 : TripEvent.c1 ∈ (conjSupervisor fam).enable (TripEvent.bInit :: w ++ [.endW]) := by
          rw [hen1, (proj_branch_endW .bInit (by decide) (by decide) w).1]
          exact hinit w hw
        have hfullCL : TripEvent.bInit :: w ++ [.endW, .c1] ∈
            closedLoopLang (tripPlantL P) (conjSupervisor fam) := by
          simpa [List.append_assoc] using closedLoopLang.snoc hbwCL hc1
            (subset_prefixClosure _ (Or.inl (Or.inl (Or.inl ⟨w, hw, by simp [List.append_assoc]⟩))))
        exact mem_prefixClosure_iff.mpr ⟨_, ⟨hfullCL, Or.inl ⟨w, hw, rfl⟩⟩, hpre⟩
      · -- `bBad` branch: `s ≠ full` since `s ∈ tripSpecE P`
        have hneFull : s ≠ TripEvent.bBad :: w ++ [.endW, .c1] := fun heq =>
          (hsubE hsCL).2 (Or.inl ⟨w, hw, heq⟩)
        have hpre' : s <+: (TripEvent.bBad :: w ++ [.endW]) ++ [.c1] := by
          simpa [List.append_assoc] using hpre
        rcases prefix_of_append_one hpre' with hEq | hsubPre
        · exact False.elim (hneFull (by simpa [List.append_assoc] using hEq))
        · have hbwL : TripEvent.bBad :: w ++ [.endW] ∈ tripPlantL P :=
            ⟨[.c1], Or.inl (Or.inl (Or.inr ⟨w, hw, by simp [List.append_assoc]⟩))⟩
          have hbwCL := hcl_un .bBad (by simp) w (hbody.2.1 w hw) hbwL
          exact mem_prefixClosure_iff.mpr
            ⟨_, ⟨hbwCL, Or.inr (Or.inl ⟨w, hw, rfl⟩)⟩, hsubPre⟩
      · -- `bImp` branch: `s ≠ full` since `s ∈ tripSpecE P`
        have hneFull : s ≠ TripEvent.bImp :: w ++ [.endW, .c1, .c2] := fun heq =>
          (hsubE hsCL).2 (Or.inr ⟨w, hw, heq⟩)
        have hpre' : s <+: (TripEvent.bImp :: w ++ [.endW]) ++ [.c1, .c2] := by
          simpa [List.append_assoc] using hpre
        rcases prefix_of_append_two hpre' with hEq | hEq1 | hsubPre
        · exact False.elim (hneFull (by simpa [List.append_assoc] using hEq))
        · exact subset_prefixClosure _ ⟨hsCL,
            Or.inr (Or.inr (Or.inl ⟨w, hw, Or.inr (by simpa [List.append_assoc] using hEq1)⟩))⟩
        · have hbwL : TripEvent.bImp :: w ++ [.endW] ∈ tripPlantL P :=
            ⟨[.c1, .c2], Or.inl (Or.inr ⟨w, hw, by simp [List.append_assoc]⟩)⟩
          have hbwCL := hcl_un .bImp (by simp) w (hbody.2.2.1 w hw) hbwL
          exact mem_prefixClosure_iff.mpr
            ⟨_, ⟨hbwCL, Or.inr (Or.inr (Or.inl ⟨w, hw, Or.inl rfl⟩))⟩, hsubPre⟩
      · -- `bOr` branch (`c1` full)
        have hpre' : s <+: (TripEvent.bOr :: w ++ [.endW]) ++ [.c1] := by
          simpa [List.append_assoc] using hpre
        rcases prefix_of_append_one hpre' with hEq | hsubPre
        · exact subset_prefixClosure _ ⟨hsCL,
            Or.inr (Or.inr (Or.inr ⟨w, hw, Or.inl (by simpa [List.append_assoc] using hEq)⟩))⟩
        · have hbwL : TripEvent.bOr :: w ++ [.endW] ∈ tripPlantL P :=
            ⟨[.c1], Or.inr ⟨w, hw, Or.inl (by simp [List.append_assoc])⟩⟩
          have hbwCL := hcl_un .bOr (by simp) w (hbody.2.2.2 w hw) hbwL
          rcases hor w hw with hf1 | hf2
          · have hc1 : TripEvent.c1 ∈ (conjSupervisor fam).enable (TripEvent.bOr :: w ++ [.endW]) := by
              rw [hen1, (proj_branch_endW .bOr (by decide) (by decide) w).1]; exact hf1
            have hCL1 : (TripEvent.bOr :: w ++ [.endW]) ++ [.c1] ∈
                closedLoopLang (tripPlantL P) (conjSupervisor fam) :=
              closedLoopLang.snoc hbwCL hc1
                (subset_prefixClosure _ (Or.inr ⟨w, hw, Or.inl (by simp [List.append_assoc])⟩))
            exact mem_prefixClosure_iff.mpr
              ⟨_, ⟨hCL1, Or.inr (Or.inr (Or.inr ⟨w, hw, Or.inl (by simp [List.append_assoc])⟩))⟩,
                hsubPre.trans ⟨[.c1], rfl⟩⟩
          · have hc2 : TripEvent.c2 ∈ (conjSupervisor fam).enable (TripEvent.bOr :: w ++ [.endW]) := by
              rw [hen2, (proj_branch_endW .bOr (by decide) (by decide) w).2]; exact hf2
            have hCL2 : (TripEvent.bOr :: w ++ [.endW]) ++ [.c2] ∈
                closedLoopLang (tripPlantL P) (conjSupervisor fam) :=
              closedLoopLang.snoc hbwCL hc2
                (subset_prefixClosure _ (Or.inr ⟨w, hw, Or.inr (by simp [List.append_assoc])⟩))
            exact mem_prefixClosure_iff.mpr
              ⟨_, ⟨hCL2, Or.inr (Or.inr (Or.inr ⟨w, hw, Or.inr (by simp [List.append_assoc])⟩))⟩,
                hsubPre.trans ⟨[.c2], rfl⟩⟩
      · -- `bOr` branch (`c2` full)
        have hpre' : s <+: (TripEvent.bOr :: w ++ [.endW]) ++ [.c2] := by
          simpa [List.append_assoc] using hpre
        rcases prefix_of_append_one hpre' with hEq | hsubPre
        · exact subset_prefixClosure _ ⟨hsCL,
            Or.inr (Or.inr (Or.inr ⟨w, hw, Or.inr (by simpa [List.append_assoc] using hEq)⟩))⟩
        · have hbwL : TripEvent.bOr :: w ++ [.endW] ∈ tripPlantL P :=
            ⟨[.c1], Or.inr ⟨w, hw, Or.inl (by simp [List.append_assoc])⟩⟩
          have hbwCL := hcl_un .bOr (by simp) w (hbody.2.2.2 w hw) hbwL
          rcases hor w hw with hf1 | hf2
          · have hc1 : TripEvent.c1 ∈ (conjSupervisor fam).enable (TripEvent.bOr :: w ++ [.endW]) := by
              rw [hen1, (proj_branch_endW .bOr (by decide) (by decide) w).1]; exact hf1
            have hCL1 : (TripEvent.bOr :: w ++ [.endW]) ++ [.c1] ∈
                closedLoopLang (tripPlantL P) (conjSupervisor fam) :=
              closedLoopLang.snoc hbwCL hc1
                (subset_prefixClosure _ (Or.inr ⟨w, hw, Or.inl (by simp [List.append_assoc])⟩))
            exact mem_prefixClosure_iff.mpr
              ⟨_, ⟨hCL1, Or.inr (Or.inr (Or.inr ⟨w, hw, Or.inl (by simp [List.append_assoc])⟩))⟩,
                hsubPre.trans ⟨[.c1], rfl⟩⟩
          · have hc2 : TripEvent.c2 ∈ (conjSupervisor fam).enable (TripEvent.bOr :: w ++ [.endW]) := by
              rw [hen2, (proj_branch_endW .bOr (by decide) (by decide) w).2]; exact hf2
            have hCL2 : (TripEvent.bOr :: w ++ [.endW]) ++ [.c2] ∈
                closedLoopLang (tripPlantL P) (conjSupervisor fam) :=
              closedLoopLang.snoc hbwCL hc2
                (subset_prefixClosure _ (Or.inr ⟨w, hw, Or.inr (by simp [List.append_assoc])⟩))
            exact mem_prefixClosure_iff.mpr
              ⟨_, ⟨hCL2, Or.inr (Or.inr (Or.inr ⟨w, hw, Or.inr (by simp [List.append_assoc])⟩))⟩,
                hsubPre.trans ⟨[.c2], rfl⟩⟩

/-- **Tripakis (2004) Undecidability of Regular 2-Agent Joint Observability:**
no computable predicate decides `TripakisJointObs` on regular constraint languages compiled from
binary PCP instances. -/
theorem tripakis04_regular_joint_observability_undecidable :
    ¬ ComputablePred TripakisJointObs := by
  intro hcomp
  apply pcp_bool_undecidable
  refine ⟨fun P => ¬ TripakisJointObs P, hcomp.not, ?_⟩
  intro P _ _
  dsimp only
  rw [tripakis04_joint_observability_iff_not_pcp, not_not]

/-- **Tripakis (2004) Undecidability of Regular Nonblocking 2-Controller Decentralized Control:**
no computable predicate decides whether the regular plant `(tripPlantL P, tripPlantLm P)` and
regular legal specification `tripSpecE P` admit a nonblocking 2-agent decentralized supervisor. -/
theorem tripakis04_regular_decentralized_control_undecidable :
    ¬ ComputablePred (fun P : PCPInstance Bool =>
      ∃ fam : DecentSupervisorFam 2 TripEvent tripCtrl tripObs,
        IsNonblocking (tripPlantL P) (tripPlantLm P) (conjSupervisor fam) ∧
        closedLoopLang (tripPlantL P) (conjSupervisor fam) ⊆ tripSpecE P) := by
  intro hcomp
  apply pcp_bool_undecidable
  refine ⟨fun P => ¬ (∃ fam : DecentSupervisorFam 2 TripEvent tripCtrl tripObs,
      IsNonblocking (tripPlantL P) (tripPlantLm P) (conjSupervisor fam) ∧
      closedLoopLang (tripPlantL P) (conjSupervisor fam) ⊆ tripSpecE P), hcomp.not, ?_⟩
  intro P _ _
  dsimp only
  rw [tripakis04_decentralized_control_iff_not_pcp, not_not]

end Tripakis04Undecidability

/-! ## Section 5: Rudie–Wonham (1992) & Tripakis (2004) Core Synthesis -/

/-- **Rudie–Wonham (1992) & Tripakis (2004) Core Synthesis (`rudie_wonham92_tripakis04_synthesis`):**
bundles decentralized supervisor existence via co-observability, the 2-agent vs. 1-agent separation,
blocking-range minimal supervisor sharpness, binary PCP undecidability, regular-expression
realizations, and Tripakis (2004) undecidability of joint observability and nonblocking
decentralized control on regular languages. -/
theorem rudie_wonham92_tripakis04_synthesis :
    (∀ {α : Type} [DecidableEq α] {n : ℕ} {L K : DESLang α}
      {Ec : Fin n → Set α} {Eo : Fin n → Finset α},
      K ⊆ L → K.Nonempty →
        ((∃ fam : DecentSupervisorFam n α Ec Eo, closedLoopLang L (conjSupervisor fam) = K) ↔
          IsPrefixClosed K ∧ IsControllable L (systemUnctrl Ec) K ∧ IsCoObservable L Ec Eo K)) ∧
    (IsCoObservable coObsPlantL coObsCtrl coObsObs coObsSpecK ∧
      ¬ IsObservable coObsPlantL (systemUnctrl coObsCtrl) (coObsObs 0) coObsSpecK ∧
      ¬ IsObservable coObsPlantL (systemUnctrl coObsCtrl) (coObsObs 1) coObsSpecK) ∧
    (¬ ∃ q : PCPInstance Bool → Prop, ComputablePred q ∧
      ∀ P : PCPInstance Bool, P ≠ [] → P.AllNonempty → (q P ↔ PCPHasSolution P)) ∧
    (¬ ComputablePred TripakisJointObs) ∧
    (¬ ComputablePred (fun P : PCPInstance Bool =>
      ∃ fam : DecentSupervisorFam 2 TripEvent tripCtrl tripObs,
        IsNonblocking (tripPlantL P) (tripPlantLm P) (conjSupervisor fam) ∧
        closedLoopLang (tripPlantL P) (conjSupervisor fam) ⊆ tripSpecE P)) :=
  ⟨fun hsub hne => rw92_decentralized_supervisor_existence hsub hne,
   rw92_two_agent_strictly_stronger_than_single_agent,
   pcp_bool_undecidable,
   tripakis04_regular_joint_observability_undecidable,
   tripakis04_regular_decentralized_control_undecidable⟩

end PNP.RudieWonhamTripakisDecentralizedControl
