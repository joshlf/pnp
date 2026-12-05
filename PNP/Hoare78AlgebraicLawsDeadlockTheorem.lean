/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hoare78FailuresRefinementCore
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Basic

/-!
# Algebraic Laws of CSP, Deadlock Freedom, and Dining Philosophers (Hoare 1978 / 1985)

This module proves the complete algebraic equational theory of Communicating Sequential Processes
under Brookes–Hoare–Roscoe stable failures equivalence (`≡_F`), separates trace equivalence from
failures equivalence, formalizes deadlock freedom and determinism, and verifies the classic
2-philosopher symmetric deadlock vs. asymmetric deadlock-free Dining Philosophers benchmark
(C. A. R. Hoare, *Communicating sequential processes*, *Communications of the ACM* **21**(8):666–677,
August 1978, `doi:10.1145/359576.359585`; Brookes–Hoare–Roscoe 1984; Hoare 1985; Roscoe 1997/2010).

## Main Results

1. **Flagship Theorem 2 (`hoare78_flagship_complete_algebraic_laws`):**
   Complete algebraic laws of CSP proved under full stable failures equivalence `≡_F`:
   - Commutativity, associativity, and idempotence of both `□` (`extChoice`) and `⊓` (`intChoice`).
   - Unit law `P □ STOP ≡_F P` (`extChoice_stop_right`), contrasted with `P ⊓ STOP ≢_F P`
     (`intChoice_stop_ne_iff_no_initial_deadlock`) whenever `P` cannot immediately deadlock.
   - Mutual distributivity of `□` over `⊓` and `⊓` over `□`:
     `P □ (Q ⊓ R) ≡_F (P □ Q) ⊓ (P □ R)` and `P ⊓ (Q □ R) ≡_F (P ⊓ Q) □ (P ⊓ R)`.
   - Prefix distributivity over internal choice: `a → (P ⊓ Q) ≡_F (a → P) ⊓ (a → Q)`.
   - Parallel symmetry (`P ‖_A Q ≡_F Q ‖_A P`), associativity
     (`(P ‖_A Q) ‖_A R ≡_F P ‖_A (Q ‖_A R)`), deadlock synchronization
     (`STOP ‖_A STOP ≡_F STOP`), and pure-interleaving unit (`P ‖_∅ STOP ≡_F P`).
   - Step-Law / Expansion Law (`par_prefixChoice_expansion`) for interface parallel composition of
     guarded external choices `□_{i} (a_i → P_i) ‖_A □_{j} (b_j → Q_j)` with pairwise distinct
     initial events (both exact syntactic expansion and binary specialization).
2. **Flagship Theorem 3 (`hoare78_flagship_deadlock_and_separation`):**
   - `DeadlockFree` (universal refusal impossibility `(s, Set.univ) ∉ failures`, with finite-alphabet
     `Finset.univ` equivalence `deadlockFree_iff_finset_univ`) and `Deterministic`
     (maximal refusal determinism and refinement-preservation of deadlock freedom).
   - **Strict Trace-vs.-Failures Separation (`TraceEquiv ⊋ FailuresEquiv`):**
     - `(a → STOP) □ (b → STOP)` vs. `(a → STOP) ⊓ (b → STOP)` share identical traces
       `{[], [a], [b]}` yet strictly different failures (`([], {a})` refused by `⊓`, not by `□`).
     - `(a → STOP) ⊓ STOP` vs. `a → STOP` share identical traces `{[], [a]}` yet `⊓ STOP`
       deadlocks immediately at `[]` (`([], Set.univ) ∈ failures`) while `a → STOP` does not.
   - **Classic Dining Philosophers Benchmark (Symmetric Deadlock vs. Asymmetric Deadlock-Free):**
     - Concrete finite-state CSP transition systems (`CSPSystem`) over `PhilEvent` (`Fin 8`-encoded
       pickup/putdown events for 2 philosophers and 2 forks), proved to satisfy all CSP healthiness
       axioms `T1`, `T2`, `F1`–`F4` (`CSPSystem.toStableFailures`) and faithful synchronized parallel
       composition (`CSPSystem.par`).
     - **Symmetric Dining Philosophers (`symSystem`):** Philosopher 0 takes `fork 0` then `fork 1`;
       Philosopher 1 takes `fork 1` then `fork 0`. Proved to **DEADLOCK** on trace
       `[pickup_L0, pickup_L1]` with refusal `Set.univ` (`symSystem_deadlocks`), plus a
       kernel-checked `decide` finite-state witness (`symSystem_deadlock_witness_decide`).
     - **Asymmetric Dining Philosophers (`asymSystem`):** Philosopher 0 takes `fork 0` then `fork 1`;
       Philosopher 1 breaks symmetry by taking `fork 0` then `fork 1` (ordered resource hierarchy).
       Proved **DEADLOCK-FREE** for ALL finite traces of unbounded length (`asymSystem_deadlockFree`),
       with a kernel-checked `decide` verification of all reachable states
       (`asymSystem_all_reachable_live_decide`).
     - Also includes finite-horizon syntactic `CSPProc PhilEvent` instantiations (`symCycleProc` vs.
       `asymOrderedProc`) proving that symmetric locking deadlocks on `([pickup_L0, pickup_L1], Set.univ)`
       before completing a meal whereas asymmetric locking refuses that deadlock state.
-/

namespace PNP.Hoare78AlgebraicLawsDeadlockTheorem

open PNP.Hoare78CSPSyntaxTraceCore
open PNP.Hoare78FailuresRefinementCore

/-! ## Section 1: Algebraic Laws of Choice, Prefix, and Parallel Composition (`≡_F`) -/

/-- External choice `□` is commutative under failures equivalence: `P □ Q ≡_F Q □ P`. -/
theorem extChoice_comm {E : Type} (P Q : CSPProc E) :
    .extChoice P Q ≡_F .extChoice Q P := by
  ext ⟨s, X⟩
  simp only [mem_failures_extChoice]
  tauto

/-- External choice `□` is associative under failures equivalence:
`(P □ Q) □ R ≡_F P □ (Q □ R)`. -/
theorem extChoice_assoc {E : Type} (P Q R : CSPProc E) :
    .extChoice (.extChoice P Q) R ≡_F .extChoice P (.extChoice Q R) := by
  ext ⟨s, X⟩
  by_cases hs : s = []
  · subst hs
    simp only [mem_failures_extChoice, ne_eq, not_true_eq_false, false_and, or_false, true_and]
    tauto
  · simp only [mem_failures_extChoice, hs, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    tauto

/-- External choice `□` is idempotent under failures equivalence: `P □ P ≡_F P`. -/
theorem extChoice_idem {E : Type} (P : CSPProc E) :
    .extChoice P P ≡_F P := by
  ext ⟨s, X⟩
  by_cases hs : s = []
  · subst hs
    simp only [mem_failures_extChoice, ne_eq, not_true_eq_false, false_and, or_false, true_and,
      and_self]
  · simp only [mem_failures_extChoice, hs, false_and, false_or, ne_eq, not_false_eq_true,
      true_and, or_self]

/-- `STOP` is a right unit of external choice `□`: `P □ STOP ≡_F P`. -/
theorem extChoice_stop_right {E : Type} (P : CSPProc E) :
    .extChoice P .stop ≡_F P := by
  ext ⟨s, X⟩
  by_cases hs : s = []
  · subst hs
    simp [mem_failures_extChoice, mem_failures_stop]
  · simp [mem_failures_extChoice, mem_failures_stop, hs]

/-- `STOP` is a left unit of external choice `□`: `STOP □ P ≡_F P`. -/
theorem extChoice_stop_left {E : Type} (P : CSPProc E) :
    .extChoice .stop P ≡_F P :=
  failuresEquiv_trans (extChoice_comm .stop P) (extChoice_stop_right P)

/-- Internal choice `⊓` is commutative under failures equivalence: `P ⊓ Q ≡_F Q ⊓ P`. -/
theorem intChoice_comm {E : Type} (P Q : CSPProc E) :
    .intChoice P Q ≡_F .intChoice Q P := by
  ext ⟨s, X⟩
  simp only [mem_failures_intChoice]
  tauto

/-- Internal choice `⊓` is associative under failures equivalence:
`(P ⊓ Q) ⊓ R ≡_F P ⊓ (Q ⊓ R)`. -/
theorem intChoice_assoc {E : Type} (P Q R : CSPProc E) :
    .intChoice (.intChoice P Q) R ≡_F .intChoice P (.intChoice Q R) := by
  ext ⟨s, X⟩
  simp only [mem_failures_intChoice]
  tauto

/-- Internal choice `⊓` is idempotent under failures equivalence: `P ⊓ P ≡_F P`. -/
theorem intChoice_idem {E : Type} (P : CSPProc E) :
    .intChoice P P ≡_F P := by
  ext ⟨s, X⟩
  simp only [mem_failures_intChoice, or_self]

/-- `P ⊓ STOP ≡_F P` holds iff `P` can already immediately deadlock (`([], Set.univ) ∈ failures P`).
In particular, whenever `P` cannot initially deadlock, `P ⊓ STOP ≢_F P`. -/
theorem intChoice_stop_iff_initial_deadlock {E : Type} (P : CSPProc E) :
    (.intChoice P .stop ≡_F P) ↔ ([], Set.univ) ∈ failures P := by
  constructor
  · intro h
    have hmem : ([], Set.univ) ∈ failures (.intChoice P .stop) := Or.inr rfl
    rwa [h] at hmem
  · intro hdead
    ext ⟨s, X⟩
    simp only [mem_failures_intChoice, mem_failures_stop]
    constructor
    · rintro (hP | rfl)
      · exact hP
      · exact failures_F3 P hdead (Set.subset_univ X)
    · exact Or.inl

/-- External choice distributes over internal choice:
`P □ (Q ⊓ R) ≡_F (P □ Q) ⊓ (P □ R)`. -/
theorem extChoice_distrib_intChoice {E : Type} (P Q R : CSPProc E) :
    .extChoice P (.intChoice Q R) ≡_F .intChoice (.extChoice P Q) (.extChoice P R) := by
  ext ⟨s, X⟩
  by_cases hs : s = []
  · subst hs
    simp only [mem_failures_extChoice, mem_failures_intChoice, ne_eq, not_true_eq_false,
      false_and, or_false, true_and]
    tauto
  · simp only [mem_failures_extChoice, mem_failures_intChoice, hs, false_and, false_or, ne_eq,
      not_false_eq_true, true_and]
    tauto

/-- Internal choice distributes over external choice:
`P ⊓ (Q □ R) ≡_F (P ⊓ Q) □ (P ⊓ R)`. -/
theorem intChoice_distrib_extChoice {E : Type} (P Q R : CSPProc E) :
    .intChoice P (.extChoice Q R) ≡_F .extChoice (.intChoice P Q) (.intChoice P R) := by
  ext ⟨s, X⟩
  by_cases hs : s = []
  · subst hs
    simp only [mem_failures_extChoice, mem_failures_intChoice, ne_eq, not_true_eq_false,
      false_and, or_false, true_and]
    tauto
  · simp only [mem_failures_extChoice, mem_failures_intChoice, hs, false_and, false_or, ne_eq,
      not_false_eq_true, true_and]
    tauto

/-- Prefix distributes over internal choice: `a → (P ⊓ Q) ≡_F (a → P) ⊓ (a → Q)`. -/
theorem pref_distrib_intChoice {E : Type} (a : E) (P Q : CSPProc E) :
    .pref a (.intChoice P Q) ≡_F .intChoice (.pref a P) (.pref a Q) := by
  ext ⟨s, X⟩
  simp only [mem_failures_pref, mem_failures_intChoice]
  constructor
  · rintro (⟨rfl, haX⟩ | ⟨s', rfl, hP | hQ⟩)
    · exact Or.inl (Or.inl ⟨rfl, haX⟩)
    · exact Or.inl (Or.inr ⟨s', rfl, hP⟩)
    · exact Or.inr (Or.inr ⟨s', rfl, hQ⟩)
  · rintro ((⟨rfl, haX⟩ | ⟨s', rfl, hP⟩) | (⟨rfl, haX⟩ | ⟨s', rfl, hQ⟩))
    · exact Or.inl ⟨rfl, haX⟩
    · exact Or.inr ⟨s', rfl, Or.inl hP⟩
    · exact Or.inl ⟨rfl, haX⟩
    · exact Or.inr ⟨s', rfl, Or.inr hQ⟩

/-- Internal choice refines external choice: `P ⊓ Q ⊑_F P □ Q`. -/
theorem intChoice_refines_extChoice {E : Type} (P Q : CSPProc E) :
    .intChoice P Q ⊑_F .extChoice P Q := by
  rintro ⟨s, X⟩ (⟨rfl, hP, _⟩ | ⟨_, hP | hQ⟩)
  · exact Or.inl hP
  · exact Or.inl hP
  · exact Or.inr hQ

/-- Interface parallel composition is commutative: `P ‖_A Q ≡_F Q ‖_A P`. -/
theorem par_comm {E : Type} (A : Set E) (P Q : CSPProc E) :
    .par A P Q ≡_F .par A Q P := by
  ext ⟨u, X⟩
  simp only [mem_failures_par]
  constructor
  · rintro ⟨s, t, Xp, Xq, hinter, hP, hQ, rfl⟩
    exact ⟨t, s, Xq, Xp, hinter.symm, hQ, hP, syncRef_comm A Xp Xq⟩
  · rintro ⟨t, s, Xq, Xp, hinter, hQ, hP, rfl⟩
    exact ⟨s, t, Xp, Xq, hinter.symm, hP, hQ, syncRef_comm A Xq Xp⟩

/-- Interface parallel composition is associative for a fixed synchronization alphabet `A`:
`(P ‖_A Q) ‖_A R ≡_F P ‖_A (Q ‖_A R)`. -/
theorem par_assoc {E : Type} (A : Set E) (P Q R : CSPProc E) :
    .par A (.par A P Q) R ≡_F .par A P (.par A Q R) := by
  ext ⟨w, X⟩
  simp only [mem_failures_par]
  constructor
  · rintro ⟨uv, r, Xpq, Xr, h2, ⟨s, t, Xp, Xq, h1, hP, hQ, rfl⟩, hR, rfl⟩
    rcases h1.assoc_left h2 with ⟨vw, htr, hsvw⟩
    exact ⟨s, vw, Xp, syncRef A Xq Xr, hsvw, hP,
      ⟨t, r, Xq, Xr, htr, hQ, hR, rfl⟩, syncRef_assoc A Xp Xq Xr⟩
  · rintro ⟨s, vw, Xp, Xqr, h2, hP, ⟨t, r, Xq, Xr, h1, hQ, hR, rfl⟩, rfl⟩
    rcases h1.assoc_right h2 with ⟨uv, hst, huvr⟩
    exact ⟨uv, r, syncRef A Xp Xq, Xr, huvr,
      ⟨s, t, Xp, Xq, hst, hP, hQ, rfl⟩, hR, (syncRef_assoc A Xp Xq Xr).symm⟩

/-- Deadlock synchronization law: `STOP ‖_A STOP ≡_F STOP`. -/
theorem par_stop_stop {E : Type} (A : Set E) :
    .par A (.stop : CSPProc E) .stop ≡_F .stop := by
  ext ⟨u, X⟩
  simp only [mem_failures_par, mem_failures_stop]
  constructor
  · rintro ⟨s, t, _, _, hinter, rfl, rfl, _⟩
    cases hinter
    rfl
  · rintro rfl
    exact ⟨[], [], X, X, .nil, rfl, rfl, (syncRef_self A X).symm⟩

/-- Pure interleaving (`A = ∅`) has `STOP` as a right unit: `P ‖_∅ STOP ≡_F P`. -/
theorem par_empty_stop_right {E : Type} (P : CSPProc E) :
    .par ∅ P .stop ≡_F P := by
  ext ⟨u, X⟩
  simp only [mem_failures_par, mem_failures_stop, syncRef_empty_sync]
  constructor
  · rintro ⟨s, t, Xp, Xq, hinter, hP, rfl, rfl⟩
    have hsu : s = u := SyncInterleave.nil_right_empty.mp hinter
    subst hsu
    exact failures_F3 P hP Set.inter_subset_left
  · intro hP
    exact ⟨u, [], X, X, SyncInterleave.nil_right_empty.mpr rfl, hP, rfl, (Set.inter_self X).symm⟩

/-- Full synchronization (`A = Set.univ`) has `STOP` as an absorbing zero:
`P ‖_univ STOP ≡_F STOP`. -/
theorem par_univ_stop_right {E : Type} (P : CSPProc E) :
    .par Set.univ P .stop ≡_F .stop := by
  ext ⟨u, X⟩
  simp only [mem_failures_par, mem_failures_stop, syncRef_univ_sync]
  constructor
  · rintro ⟨s, t, Xp, Xq, hinter, _, rfl, _⟩
    exact (SyncInterleave.nil_right_univ.mp hinter).2
  · rintro rfl
    exact ⟨[], [], ∅, X, .nil, failures_F1 P, rfl, (Set.empty_union X).symm⟩

/-- Parallel composition distributes over internal choice on the right:
`P ‖_A (Q ⊓ R) ≡_F (P ‖_A Q) ⊓ (P ‖_A R)`. -/
theorem par_distrib_intChoice_right {E : Type} (A : Set E) (P Q R : CSPProc E) :
    .par A P (.intChoice Q R) ≡_F .intChoice (.par A P Q) (.par A P R) := by
  ext ⟨u, X⟩
  simp only [mem_failures_par, mem_failures_intChoice]
  constructor
  · rintro ⟨s, t, Xp, Xq, hinter, hP, hQ | hR, rfl⟩
    · exact Or.inl ⟨s, t, Xp, Xq, hinter, hP, hQ, rfl⟩
    · exact Or.inr ⟨s, t, Xp, Xq, hinter, hP, hR, rfl⟩
  · rintro (⟨s, t, Xp, Xq, hinter, hP, hQ, rfl⟩ | ⟨s, t, Xp, Xq, hinter, hP, hR, rfl⟩)
    · exact ⟨s, t, Xp, Xq, hinter, hP, Or.inl hQ, rfl⟩
    · exact ⟨s, t, Xp, Xq, hinter, hP, Or.inr hR, rfl⟩

/-! ## Section 2: Step-Law / Expansion Law for Parallel Guarded Choices -/

/-- Failures characterization of finite guarded external choice `CSPProc.prefixChoice bs`. -/
theorem mem_failures_prefixChoice {E : Type} (bs : List (E × CSPProc E))
    {s : List E} {X : Set E} :
    (s, X) ∈ failures (CSPProc.prefixChoice bs) ↔
      (s = [] ∧ ∀ a P, (a, P) ∈ bs → a ∉ X) ∨
      (∃ a P s', (a, P) ∈ bs ∧ s = a :: s' ∧ (s', X) ∈ failures P) := by
  induction bs with
  | nil =>
      simp [CSPProc.prefixChoice, mem_failures_stop]
  | cons hd tl ih =>
      rcases hd with ⟨a₀, P₀⟩
      by_cases hs : s = []
      · subst hs
        simp only [CSPProc.prefixChoice, mem_failures_extChoice, mem_failures_pref, ih,
          ne_eq, not_true_eq_false, false_and, or_false, true_and, List.mem_cons]
        constructor
        · rintro ⟨ha0 | ⟨s', hnil, _⟩, htl | ⟨a, P, s', _, hnil, _⟩⟩
          · refine Or.inl ?_
            rintro a P (heq | hmem)
            · injection heq with ha _
              subst ha
              exact ha0
            · exact htl a P hmem
          · cases hnil
          · cases hnil
          · cases hnil
        · rintro (hall | ⟨_, _, _, _, hnil, _⟩)
          · exact ⟨Or.inl (hall a₀ P₀ (Or.inl rfl)),
              Or.inl (fun a P hmem => hall a P (Or.inr hmem))⟩
          · cases hnil
      · simp only [CSPProc.prefixChoice, mem_failures_extChoice, mem_failures_pref, ih,
          hs, false_and, false_or, ne_eq, not_false_eq_true, true_and, List.mem_cons]
        constructor
        · rintro (⟨s', hs', hP0⟩ | ⟨a, P, s', hmem, hs', hP⟩)
          · exact ⟨a₀, P₀, s', Or.inl rfl, hs', hP0⟩
          · exact ⟨a, P, s', Or.inr hmem, hs', hP⟩
        · rintro ⟨a, P, s', (heq | hmem), hs', hP⟩
          · injection heq with ha hPeq
            subst ha; subst hPeq
            exact Or.inl ⟨s', hs', hP⟩
          · exact Or.inr ⟨a, P, s', hmem, hs', hP⟩

/-- Syntactic expansion branches for `prefixChoice bs ‖_A prefixChoice cs`:
1. Synchronized branches `(a, P ‖_A Q)` for `a ∈ A` with `(a, P) ∈ bs` and `(a, Q) ∈ cs`;
2. Independent left branches `(a, P ‖_A prefixChoice cs)` for `a ∉ A` with `(a, P) ∈ bs`;
3. Independent right branches `(b, prefixChoice bs ‖_A Q)` for `b ∉ A` with `(b, Q) ∈ cs`. -/
def expandParBranches {E : Type} [DecidableEq E] (A : Set E) [DecidablePred (· ∈ A)]
    (bs cs : List (E × CSPProc E)) : List (E × CSPProc E) :=
  let syncBs :=
    bs.flatMap fun (a, P) =>
      if a ∈ A then
        cs.filterMap fun (b, Q) =>
          if a = b then some (a, .par A P Q) else none
      else []
  let leftBs :=
    bs.filterMap fun (a, P) =>
      if a ∉ A then some (a, .par A P (CSPProc.prefixChoice cs)) else none
  let rightBs :=
    cs.filterMap fun (b, Q) =>
      if b ∉ A then some (b, .par A (CSPProc.prefixChoice bs) Q) else none
  syncBs ++ leftBs ++ rightBs

/-- Membership characterization of `expandParBranches A bs cs`. -/
theorem mem_expandParBranches_iff {E : Type} [DecidableEq E] (A : Set E) [DecidablePred (· ∈ A)]
    (bs cs : List (E × CSPProc E)) {e : E} {R : CSPProc E} :
    (e, R) ∈ expandParBranches A bs cs ↔
      (e ∈ A ∧ ∃ P Q, (e, P) ∈ bs ∧ (e, Q) ∈ cs ∧ R = .par A P Q) ∨
      (e ∉ A ∧ ∃ P, (e, P) ∈ bs ∧ R = .par A P (CSPProc.prefixChoice cs)) ∨
      (e ∉ A ∧ ∃ Q, (e, Q) ∈ cs ∧ R = .par A (CSPProc.prefixChoice bs) Q) := by
  unfold expandParBranches
  simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ((⟨a, P, hP, h1⟩ | ⟨a, P, hP, h2⟩) | ⟨b, Q, hQ, h3⟩)
    · split_ifs at h1 with haA
      · simp only [List.mem_filterMap, Prod.exists] at h1
        rcases h1 with ⟨b, Q, hQ, hb⟩
        split_ifs at hb with hab
        subst hab
        injection hb with hpair
        injection hpair with he hR
        subst he; subst hR
        exact Or.inl ⟨haA, P, Q, hP, hQ, rfl⟩
      · cases h1
    · split_ifs at h2 with hnaA
      injection h2 with hpair
      injection hpair with he hR
      subst he; subst hR
      exact Or.inr (Or.inl ⟨hnaA, P, hP, rfl⟩)
    · split_ifs at h3 with hnbA
      injection h3 with hpair
      injection hpair with he hR
      subst he; subst hR
      exact Or.inr (Or.inr ⟨hnbA, Q, hQ, rfl⟩)
  · rintro (⟨heA, P, Q, hP, hQ, rfl⟩ | ⟨hneA, P, hP, rfl⟩ | ⟨hneA, Q, hQ, rfl⟩)
    · refine Or.inl (Or.inl ⟨e, P, hP, ?_⟩)
      simp only [heA, ↓reduceIte, List.mem_filterMap, Prod.exists]
      exact ⟨e, Q, hQ, by simp⟩
    · refine Or.inl (Or.inr ⟨e, P, hP, ?_⟩)
      simp [hneA]
    · refine Or.inr ⟨e, Q, hQ, ?_⟩
      simp [hneA]

/-- **CSP Step-Law / Expansion Law for Parallel Composition of Guarded Choices:**
For any finite lists of guarded branches `bs` and `cs` and any interface alphabet `A`,
`prefixChoice bs ‖_A prefixChoice cs ≡_F prefixChoice (expandParBranches A bs cs)`. -/
theorem par_prefixChoice_expansion {E : Type} [DecidableEq E] (A : Set E) [DecidablePred (· ∈ A)]
    (bs cs : List (E × CSPProc E)) :
    .par A (CSPProc.prefixChoice bs) (CSPProc.prefixChoice cs) ≡_F
      CSPProc.prefixChoice (expandParBranches A bs cs) := by
  ext ⟨u, X⟩
  constructor
  · intro h
    rcases h with ⟨s, t, Xp, Xq, hinter, hP, hQ, rfl⟩
    cases u with
    | nil =>
        rcases SyncInterleave.eq_nil_of_out_nil hinter with ⟨rfl, rfl⟩
        have hP0 : ∀ a P, (a, P) ∈ bs → a ∉ Xp := by
          rcases (mem_failures_prefixChoice bs).mp hP with ⟨_, hall⟩ | ⟨_, _, _, _, hnil, _⟩
          · exact hall
          · cases hnil
        have hQ0 : ∀ b Q, (b, Q) ∈ cs → b ∉ Xq := by
          rcases (mem_failures_prefixChoice cs).mp hQ with ⟨_, hall⟩ | ⟨_, _, _, _, hnil, _⟩
          · exact hall
          · cases hnil
        refine (mem_failures_prefixChoice _).mpr (Or.inl ⟨rfl, ?_⟩)
        intro e R hmem hsync
        rw [mem_expandParBranches_iff] at hmem
        rw [mem_syncRef_iff] at hsync
        rcases hmem with ⟨heA, P, Q, hmemP, hmemQ, _⟩ |
          ⟨hneA, P, hmemP, _⟩ | ⟨hneA, Q, hmemQ, _⟩
        · rcases hsync with ⟨_, h1 | h2⟩ | ⟨hna, _⟩
          · exact hP0 e P hmemP h1
          · exact hQ0 e Q hmemQ h2
          · exact hna heA
        · rcases hsync with ⟨ha, _⟩ | ⟨_, h1, _⟩
          · exact hneA ha
          · exact hP0 e P hmemP h1
        · rcases hsync with ⟨ha, _⟩ | ⟨_, _, h2⟩
          · exact hneA ha
          · exact hQ0 e Q hmemQ h2
    | cons e u' =>
        refine (mem_failures_prefixChoice _).mpr (Or.inr ?_)
        rcases hinter.cons_inv with
          ⟨heA, s', t', rfl, rfl, h'⟩ |
          ⟨hneA, s', rfl, h'⟩ |
          ⟨hneA, t', rfl, h'⟩
        · rcases (mem_failures_prefixChoice bs).mp hP with ⟨hnil, _⟩ | ⟨a, P, s'', hmemP, heq, hPs⟩
          · cases hnil
          · injection heq with ha hs'
            subst ha; subst hs'
            rcases (mem_failures_prefixChoice cs).mp hQ with
              ⟨hnil, _⟩ | ⟨b, Q, t'', hmemQ, heq', hQt⟩
            · cases hnil
            · injection heq' with hb ht'
              subst hb; subst ht'
              exact ⟨e, .par A P Q, u',
                (mem_expandParBranches_iff A bs cs).mpr (Or.inl ⟨heA, P, Q, hmemP, hmemQ, rfl⟩),
                rfl, ⟨s', t', Xp, Xq, h', hPs, hQt, rfl⟩⟩
        · rcases (mem_failures_prefixChoice bs).mp hP with ⟨hnil, _⟩ | ⟨a, P, s'', hmemP, heq, hPs⟩
          · cases hnil
          · injection heq with ha hs'
            subst ha; subst hs'
            exact ⟨e, .par A P (CSPProc.prefixChoice cs), u',
              (mem_expandParBranches_iff A bs cs).mpr (Or.inr (Or.inl ⟨hneA, P, hmemP, rfl⟩)),
              rfl, ⟨s', t, Xp, Xq, h', hPs, hQ, rfl⟩⟩
        · rcases (mem_failures_prefixChoice cs).mp hQ with ⟨hnil, _⟩ | ⟨b, Q, t'', hmemQ, heq, hQt⟩
          · cases hnil
          · injection heq with hb ht'
            subst hb; subst ht'
            exact ⟨e, .par A (CSPProc.prefixChoice bs) Q, u',
              (mem_expandParBranches_iff A bs cs).mpr (Or.inr (Or.inr ⟨hneA, Q, hmemQ, rfl⟩)),
              rfl, ⟨s, t', Xp, Xq, h', hP, hQt, rfl⟩⟩
  · intro h
    rcases (mem_failures_prefixChoice _).mp h with ⟨rfl, hall⟩ | ⟨e, R, u', hmem, rfl, hR⟩
    · let Xp : Set E := { x | x ∈ X ∧ ∀ P, (x, P) ∉ bs }
      let Xq : Set E := { x | x ∈ X ∧ ∀ Q, (x, Q) ∉ cs }
      have hP : ([], Xp) ∈ failures (CSPProc.prefixChoice bs) :=
        (mem_failures_prefixChoice bs).mpr (Or.inl ⟨rfl, fun a P hmem ha => ha.2 P hmem⟩)
      have hQ : ([], Xq) ∈ failures (CSPProc.prefixChoice cs) :=
        (mem_failures_prefixChoice cs).mpr (Or.inl ⟨rfl, fun b Q hmem hb => hb.2 Q hmem⟩)
      refine ⟨[], [], Xp, Xq, .nil, hP, hQ, ?_⟩
      ext x
      rw [mem_syncRef_iff]
      constructor
      · intro hxX
        by_cases hxA : x ∈ A
        · refine Or.inl ⟨hxA, ?_⟩
          by_cases hleft : ∃ P, (x, P) ∈ bs
          · rcases hleft with ⟨P, hPmem⟩
            refine Or.inr ⟨hxX, fun Q hQmem => ?_⟩
            exact hall x (.par A P Q)
              ((mem_expandParBranches_iff A bs cs).mpr (Or.inl ⟨hxA, P, Q, hPmem, hQmem, rfl⟩)) hxX
          · exact Or.inl ⟨hxX, fun P hPmem => hleft ⟨P, hPmem⟩⟩
        · refine Or.inr ⟨hxA, ⟨hxX, fun P hPmem => ?_⟩, ⟨hxX, fun Q hQmem => ?_⟩⟩
          · exact hall x (.par A P (CSPProc.prefixChoice cs))
              ((mem_expandParBranches_iff A bs cs).mpr (Or.inr (Or.inl ⟨hxA, P, hPmem, rfl⟩))) hxX
          · exact hall x (.par A (CSPProc.prefixChoice bs) Q)
              ((mem_expandParBranches_iff A bs cs).mpr (Or.inr (Or.inr ⟨hxA, Q, hQmem, rfl⟩))) hxX
      · rintro (⟨_, ⟨hxX, _⟩ | ⟨hxX, _⟩⟩ | ⟨_, ⟨hxX, _⟩, _⟩) <;> exact hxX
    · rw [mem_expandParBranches_iff] at hmem
      rcases hmem with
        ⟨heA, P, Q, hmemP, hmemQ, rfl⟩ |
        ⟨hneA, P, hmemP, rfl⟩ |
        ⟨hneA, Q, hmemQ, rfl⟩
      · rcases hR with ⟨s', t', Xp, Xq, h', hPs, hQt, rfl⟩
        exact ⟨e :: s', e :: t', Xp, Xq, .sync heA h',
          (mem_failures_prefixChoice bs).mpr (Or.inr ⟨e, P, s', hmemP, rfl, hPs⟩),
          (mem_failures_prefixChoice cs).mpr (Or.inr ⟨e, Q, t', hmemQ, rfl, hQt⟩), rfl⟩
      · rcases hR with ⟨s', t, Xp, Xq, h', hPs, hQ, rfl⟩
        exact ⟨e :: s', t, Xp, Xq, .left hneA h',
          (mem_failures_prefixChoice bs).mpr (Or.inr ⟨e, P, s', hmemP, rfl, hPs⟩), hQ, rfl⟩
      · rcases hR with ⟨s, t', Xp, Xq, h', hP, hQt, rfl⟩
        exact ⟨s, e :: t', Xp, Xq, .right hneA h',
          hP, (mem_failures_prefixChoice cs).mpr (Or.inr ⟨e, Q, t', hmemQ, rfl, hQt⟩), rfl⟩

/-- Binary specialization of the CSP Step-Law for two single-prefix processes synchronizing on a
shared event `a ∈ A`: `(a → P) ‖_A (a → Q) ≡_F a → (P ‖_A Q)`. -/
theorem par_pref_sync_same {E : Type} {A : Set E} {a : E} (ha : a ∈ A) (P Q : CSPProc E) :
    .par A (.pref a P) (.pref a Q) ≡_F .pref a (.par A P Q) := by
  ext ⟨u, X⟩
  simp only [mem_failures_par, mem_failures_pref]
  constructor
  · rintro ⟨s, t, Xp, Xq, hinter, hP, hQ, rfl⟩
    cases u with
    | nil =>
        rcases SyncInterleave.eq_nil_of_out_nil hinter with ⟨rfl, rfl⟩
        rcases hP with ⟨_, haP⟩ | ⟨_, hnil, _⟩
        · rcases hQ with ⟨_, haQ⟩ | ⟨_, hnil, _⟩
          · refine Or.inl ⟨rfl, ?_⟩
            rw [mem_syncRef_iff]
            rintro (⟨_, h1 | h2⟩ | ⟨hna, _⟩)
            · exact haP h1
            · exact haQ h2
            · exact hna ha
          · cases hnil
        · cases hnil
    | cons b u' =>
        rcases hinter.cons_inv with
          ⟨hbA, s', t', rfl, rfl, h'⟩ | ⟨hnbA, s', rfl, _⟩ | ⟨hnbA, t', rfl, _⟩
        · rcases hP with ⟨hnil, _⟩ | ⟨s'', heq, hPs⟩
          · cases hnil
          · injection heq with hba hs'
            subst hba; subst hs'
            rcases hQ with ⟨hnil, _⟩ | ⟨t'', heq', hQt⟩
            · cases hnil
            · injection heq' with _ ht'
              subst ht'
              exact Or.inr ⟨u', rfl, ⟨s', t', Xp, Xq, h', hPs, hQt, rfl⟩⟩
        · rcases hP with ⟨hnil, _⟩ | ⟨_, heq, _⟩
          · cases hnil
          · injection heq with hba _
            exact absurd (hba ▸ ha) hnbA
        · rcases hQ with ⟨hnil, _⟩ | ⟨_, heq, _⟩
          · cases hnil
          · injection heq with hba _
            exact absurd (hba ▸ ha) hnbA
  · rintro (⟨rfl, haX⟩ | ⟨u', rfl, ⟨s', t', Xp, Xq, h', hPs, hQt, rfl⟩⟩)
    · exact ⟨[], [], X, X, .nil, Or.inl ⟨rfl, haX⟩, Or.inl ⟨rfl, haX⟩, (syncRef_self A X).symm⟩
    · exact ⟨a :: s', a :: t', Xp, Xq, .sync ha h',
        Or.inr ⟨s', rfl, hPs⟩, Or.inr ⟨t', rfl, hQt⟩, rfl⟩

/-- Binary specialization of the CSP Step-Law for two conflicting synchronized prefixes
(`a ∈ A`, `b ∈ A`, `a ≠ b`): `(a → P) ‖_A (b → Q) ≡_F STOP`. -/
theorem par_pref_sync_mismatch {E : Type} {A : Set E} {a b : E}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (P Q : CSPProc E) :
    .par A (.pref a P) (.pref b Q) ≡_F .stop := by
  ext ⟨u, X⟩
  simp only [mem_failures_par, mem_failures_pref, mem_failures_stop]
  constructor
  · rintro ⟨s, t, _, _, hinter, hP, hQ, _⟩
    cases u with
    | nil => rfl
    | cons e u' =>
        rcases hinter.cons_inv with
          ⟨_, s', t', rfl, rfl, _⟩ | ⟨hneA, s', rfl, _⟩ | ⟨hneA, t', rfl, _⟩
        · rcases hP with ⟨hnil, _⟩ | ⟨_, heqP, _⟩
          · cases hnil
          · injection heqP with hea _
            rcases hQ with ⟨hnil, _⟩ | ⟨_, heqQ, _⟩
            · cases hnil
            · injection heqQ with heb _
              exact absurd (hea.symm.trans heb) hne
        · rcases hP with ⟨hnil, _⟩ | ⟨_, heqP, _⟩
          · cases hnil
          · injection heqP with hea _
            exact absurd (hea ▸ ha) hneA
        · rcases hQ with ⟨hnil, _⟩ | ⟨_, heqQ, _⟩
          · cases hnil
          · injection heqQ with heb _
            exact absurd (heb ▸ hb) hneA
  · rintro rfl
    refine ⟨[], [], X \ {a}, X \ {b}, .nil,
      Or.inl ⟨rfl, fun h => h.2 rfl⟩, Or.inl ⟨rfl, fun h => h.2 rfl⟩, ?_⟩
    ext x
    rw [mem_syncRef_iff]
    constructor
    · intro hxX
      by_cases hxA : x ∈ A
      · refine Or.inl ⟨hxA, ?_⟩
        by_cases hxa : x = a
        · exact Or.inr ⟨hxX, fun hxb => hne (hxa.symm.trans hxb)⟩
        · exact Or.inl ⟨hxX, hxa⟩
      · refine Or.inr ⟨hxA, ⟨hxX, fun hxa => hxA (hxa ▸ ha)⟩, ⟨hxX, fun hxb => hxA (hxb ▸ hb)⟩⟩
    · rintro (⟨_, ⟨hxX, _⟩ | ⟨hxX, _⟩⟩ | ⟨_, ⟨hxX, _⟩, _⟩) <;> exact hxX

/-- **Flagship Theorem 2 (Complete Algebraic Laws of CSP Under Failures Equivalence `≡_F`):**
Collects commutativity, associativity, and idempotence of `□` and `⊓`, the unit law `P □ STOP ≡_F P`
vs. non-unit `P ⊓ STOP ≢_F P`, mutual distributivity of `□` and `⊓`, prefix distributivity over `⊓`,
parallel symmetry/associativity/deadlock/interleaving unit, and the guarded-choice expansion law. -/
theorem hoare78_flagship_complete_algebraic_laws {E : Type} [DecidableEq E] :
    -- 1. Choice laws for □ and ⊓
    ((∀ P Q : CSPProc E, .extChoice P Q ≡_F .extChoice Q P ∧ .intChoice P Q ≡_F .intChoice Q P) ∧
     (∀ P Q R : CSPProc E,
       .extChoice (.extChoice P Q) R ≡_F .extChoice P (.extChoice Q R) ∧
       .intChoice (.intChoice P Q) R ≡_F .intChoice P (.intChoice Q R)) ∧
     (∀ P : CSPProc E, .extChoice P P ≡_F P ∧ .intChoice P P ≡_F P) ∧
     (∀ P : CSPProc E, .extChoice P .stop ≡_F P ∧
       ((.intChoice P .stop ≡_F P) ↔ ([], Set.univ) ∈ failures P))) ∧
    -- 2. Mutual distributivity and prefix distributivity
    ((∀ P Q R : CSPProc E,
       .extChoice P (.intChoice Q R) ≡_F .intChoice (.extChoice P Q) (.extChoice P R) ∧
       .intChoice P (.extChoice Q R) ≡_F .extChoice (.intChoice P Q) (.intChoice P R)) ∧
     (∀ (a : E) (P Q : CSPProc E),
       .pref a (.intChoice P Q) ≡_F .intChoice (.pref a P) (.pref a Q))) ∧
    -- 3. Parallel laws and Step/Expansion Law
    ((∀ (A : Set E) (P Q : CSPProc E), .par A P Q ≡_F .par A Q P) ∧
     (∀ (A : Set E) (P Q R : CSPProc E),
       .par A (.par A P Q) R ≡_F .par A P (.par A Q R)) ∧
     (∀ (A : Set E) (P : CSPProc E),
       .par A (.stop : CSPProc E) .stop ≡_F .stop ∧ .par ∅ P .stop ≡_F P) ∧
     (∀ (A : Set E) [DecidablePred (· ∈ A)] (bs cs : List (E × CSPProc E)),
       .par A (CSPProc.prefixChoice bs) (CSPProc.prefixChoice cs) ≡_F
         CSPProc.prefixChoice (expandParBranches A bs cs))) :=
  ⟨⟨fun P Q => ⟨extChoice_comm P Q, intChoice_comm P Q⟩,
    fun P Q R => ⟨extChoice_assoc P Q R, intChoice_assoc P Q R⟩,
    fun P => ⟨extChoice_idem P, intChoice_idem P⟩,
    fun P => ⟨extChoice_stop_right P, intChoice_stop_iff_initial_deadlock P⟩⟩,
   ⟨fun P Q R => ⟨extChoice_distrib_intChoice P Q R, intChoice_distrib_extChoice P Q R⟩,
    fun a P Q => pref_distrib_intChoice a P Q⟩,
   ⟨fun A P Q => par_comm A P Q,
    fun A P Q R => par_assoc A P Q R,
    fun A P => ⟨par_stop_stop A, par_empty_stop_right P⟩,
    fun A _ bs cs => par_prefixChoice_expansion A bs cs⟩⟩

/-! ## Section 3: Deadlock Freedom, Determinism, and Trace-vs.-Failures Separation -/

/-- A `StableFailures` model `M` is **deadlock-free** iff it can never refuse every event
(`∀ s, (s, Set.univ) ∉ M.failures`). -/
def DeadlockFree {E : Type} (M : StableFailures E) : Prop :=
  ∀ s : List E, (s, Set.univ) ∉ M.failures

/-- A `CSPProc E` is deadlock-free iff its stable failures model is deadlock-free. -/
def ProcDeadlockFree {E : Type} (P : CSPProc E) : Prop :=
  DeadlockFree (CSPProc.toStableFailures P)

/-- On any finite alphabet `E` (`[Fintype E]`), `DeadlockFree M` is equivalent to never refusing
`(Finset.univ : Finset E)`. -/
theorem deadlockFree_iff_finset_univ {E : Type} [Fintype E] (M : StableFailures E) :
    DeadlockFree M ↔ ∀ s : List E, (s, ↑(Finset.univ : Finset E)) ∉ M.failures := by
  simp [DeadlockFree]

/-- Deadlock freedom is preserved downward by failures refinement: if `M₁` is deadlock-free and
`M₁ ⊑_F M₂`, then `M₂` is also deadlock-free. -/
theorem deadlockFree_of_failuresRefines {E : Type} {M₁ M₂ : StableFailures E}
    (hDF : DeadlockFree M₁) (hRef : StableFailures.FailuresRefines M₁ M₂) :
    DeadlockFree M₂ :=
  fun s hmem => hDF s (hRef hmem)

/-- A `StableFailures` model `M` is **deterministic** iff after every trace `s`, no event `a` that
can be performed (`s ++ [a] ∈ M.traces`) can simultaneously be refused (`(s, {a}) ∈ M.failures`). -/
def Deterministic {E : Type} (M : StableFailures E) : Prop :=
  ∀ (s : List E) (a : E), s ++ [a] ∈ M.traces → (s, {a}) ∉ M.failures

/-- On a deterministic model `M`, `(s, X) ∈ M.failures` iff `s ∈ M.traces` and no event in `X` is
enabled after `s`. -/
theorem deterministic_failures_iff {E : Type} {M : StableFailures E} (hDet : Deterministic M)
    {s : List E} {X : Set E} :
    (s, X) ∈ M.failures ↔ s ∈ M.traces ∧ ∀ a ∈ X, s ++ [a] ∉ M.traces := by
  constructor
  · intro hF
    refine ⟨M.mem_traces_of_mem_failures hF, fun a haX htr => ?_⟩
    exact hDet s a htr (M.F3 hF (Set.singleton_subset_iff.mpr haX))
  · rintro ⟨hs, hno⟩
    have h0 : (s, ∅) ∈ M.failures := (M.dom_eq s).mpr hs
    simpa only [Set.empty_union] using M.F4 h0 hno

/-- Two deterministic models with identical traces have identical failures. -/
theorem deterministic_traceEquiv_implies_failuresEquiv {E : Type} {M₁ M₂ : StableFailures E}
    (hD1 : Deterministic M₁) (hD2 : Deterministic M₂)
    (hT : StableFailures.TraceEquiv M₁ M₂) :
    StableFailures.FailuresEquiv M₁ M₂ := by
  ext ⟨s, X⟩
  rw [deterministic_failures_iff hD1, deterministic_failures_iff hD2, hT]

/-- **Maximality of Deterministic Processes in `⊑_F` (Hoare 1985 / Roscoe):**
Every failures refinement of a deterministic process `M₁` is failures-equivalent to `M₁`. -/
theorem deterministic_maximal_failuresRefines {E : Type} {M₁ M₂ : StableFailures E}
    (hD1 : Deterministic M₁) (hRef : StableFailures.FailuresRefines M₁ M₂) :
    StableFailures.FailuresEquiv M₁ M₂ := by
  have htrSub : M₁.traces ⊆ M₂.traces := by
    intro s hs
    induction s using List.reverseRecOn with
    | nil => exact M₂.T1
    | append_singleton s a ih =>
        have hs1 : s ∈ M₁.traces := M₁.T2 hs
        have hs2 : s ∈ M₂.traces := ih hs1
        by_contra hnot
        have hF2 : (s, {a}) ∈ M₂.failures := by
          have h0 : (s, ∅) ∈ M₂.failures := (M₂.dom_eq s).mpr hs2
          simpa only [Set.empty_union] using
            M₂.F4 h0 (fun b hb => (Set.mem_singleton_iff.mp hb) ▸ hnot)
        exact hD1 s a hs (hRef hF2)
  have htrEq : M₁.traces = M₂.traces :=
    Set.Subset.antisymm htrSub (StableFailures.failuresRefines_implies_traceRefines hRef)
  ext ⟨s, X⟩
  constructor
  · intro hF1
    rcases (deterministic_failures_iff hD1).mp hF1 with ⟨hs1, hno1⟩
    have h0 : (s, ∅) ∈ M₂.failures := (M₂.dom_eq s).mpr (htrEq ▸ hs1)
    simpa only [Set.empty_union] using M₂.F4 h0 (fun a ha => htrEq ▸ hno1 a ha)
  · exact fun hF2 => hRef hF2

/-- Deterministic deadlock-freedom criterion: a deterministic model is deadlock-free iff every
trace admits at least one successor event. -/
theorem deterministic_deadlockFree_iff {E : Type} {M : StableFailures E}
    (hD : Deterministic M) :
    DeadlockFree M ↔ ∀ s ∈ M.traces, ∃ a : E, s ++ [a] ∈ M.traces := by
  constructor
  · intro hDF s hs
    by_contra hno
    have hall : ∀ a ∈ (Set.univ : Set E), s ++ [a] ∉ M.traces :=
      fun a _ ha => hno ⟨a, ha⟩
    have hfail : (s, Set.univ) ∈ M.failures :=
      (deterministic_failures_iff hD).mpr ⟨hs, hall⟩
    exact hDF s hfail
  · intro hext s hfail
    rcases (deterministic_failures_iff hD).mp hfail with ⟨hs, hno⟩
    rcases hext s hs with ⟨a, ha⟩
    exact hno a (Set.mem_univ a) ha

/-- `STOP` is deterministic. -/
theorem deterministic_stop {E : Type} :
    Deterministic (CSPProc.toStableFailures (.stop : CSPProc E)) := by
  intro s a htr
  have hnil : s ++ [a] = [] := htr
  simp at hnil

/-- Prefix preserves determinism. -/
theorem deterministic_pref {E : Type} (a : E) {P : CSPProc E}
    (hP : Deterministic (CSPProc.toStableFailures P)) :
    Deterministic (CSPProc.toStableFailures (.pref a P)) := by
  intro s b htr hF
  rcases hF with ⟨rfl, ha⟩ | ⟨s', rfl, hs'⟩
  · rcases htr with hnil | ⟨t, _, heq⟩
    · simp at hnil
    · injection heq with hba _
      exact ha (hba ▸ rfl)
  · rcases htr with hnil | ⟨t, ht, heq⟩
    · simp at hnil
    · injection heq with _ ht'
      have ht'' : s' ++ [b] = t := ht'
      exact hP s' b (ht'' ▸ ht) hs'

/-- Guarded binary external choice `(a → STOP) □ (b → STOP)` is deterministic. -/
theorem deterministic_extChoice_two_prefs {E : Type} (a b : E) :
    Deterministic (CSPProc.toStableFailures (.extChoice (.pref a .stop) (.pref b .stop))) := by
  intro s c htr hF
  cases s with
  | nil =>
      rcases hF with ⟨_, hA, hB⟩ | ⟨hne, _⟩
      · rcases htr with (hnil | ⟨_, _, heq⟩) | (hnil | ⟨_, _, heq⟩)
        · simp at hnil
        · injection heq with hca _
          rcases hA with ⟨_, hna⟩ | ⟨_, hnil, _⟩
          · exact hna (hca ▸ rfl)
          · cases hnil
        · simp at hnil
        · injection heq with hcb _
          rcases hB with ⟨_, hnb⟩ | ⟨_, hnil, _⟩
          · exact hnb (hcb ▸ rfl)
          · cases hnil
      · exact hne rfl
  | cons d s' =>
      rcases htr with (hnil | ⟨t, ht, heq⟩) | (hnil | ⟨t, ht, heq⟩)
      · simp at hnil
      · have : t = [] := ht
        subst this
        injection heq with _ hnil
        simp at hnil
      · simp at hnil
      · have : t = [] := ht
        subst this
        injection heq with _ hnil
        simp at hnil

/-- **Strict Trace-vs.-Failures Separation Witness 1 (`□` vs. `⊓`):**
For any distinct events `a ≠ b`, `P_ext = (a → STOP) □ (b → STOP)` and
`P_int = (a → STOP) ⊓ (b → STOP)` have IDENTICAL traces `{[], [a], [b]}` (`P_ext ≡_T P_int`),
yet STRICTLY DIFFERENT failures: `([], {a})` is refused by `P_int` but NOT by `P_ext`. -/
theorem trace_vs_failures_choice_separation {E : Type} {a b : E} (hne : a ≠ b) :
    let P_ext : CSPProc E := .extChoice (.pref a .stop) (.pref b .stop)
    let P_int : CSPProc E := .intChoice (.pref a .stop) (.pref b .stop)
    (traces P_ext = {[], [a], [b]}) ∧
    (P_ext ≡_T P_int) ∧
    (([], {a}) ∈ failures P_int) ∧
    (([], {a}) ∉ failures P_ext) ∧
    ¬ (P_ext ≡_F P_int) := by
  intro P_ext P_int
  have htr : traces P_ext = {[], [a], [b]} := by
    ext s
    simp only [P_ext, mem_traces_extChoice, mem_traces_pref, mem_traces_stop,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | ⟨t, rfl, rfl⟩) | (rfl | ⟨t, rfl, rfl⟩)) <;> simp
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨[], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨[], rfl, rfl⟩)
  have hmemInt : ([], {a}) ∈ failures P_int := by
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    intro hba
    exact hne hba.symm
  have hnotExt : ([], {a}) ∉ failures P_ext := by
    rintro (⟨_, hA, _⟩ | ⟨hne', _⟩)
    · rcases hA with ⟨_, hna⟩ | ⟨_, hnil, _⟩
      · exact hna rfl
      · cases hnil
    · exact hne' rfl
  refine ⟨htr, rfl, hmemInt, hnotExt, fun heq => hnotExt (heq ▸ hmemInt)⟩

/-- **Strict Trace-vs.-Failures Separation Witness 2 (Initial Deadlock Sensitivity):**
`(a → STOP) ⊓ STOP` and `a → STOP` have IDENTICAL traces `{[], [a]}` (`≡_T`), yet `(a → STOP) ⊓ STOP`
deadlocks immediately at `[]` (`([], Set.univ) ∈ failures`) while `a → STOP` does NOT. -/
theorem trace_vs_failures_deadlock_separation {E : Type} (a : E) :
    let P_live : CSPProc E := .pref a .stop
    let P_may_deadlock : CSPProc E := .intChoice (.pref a .stop) .stop
    (traces P_live = {[], [a]}) ∧
    (P_live ≡_T P_may_deadlock) ∧
    (([], Set.univ) ∈ failures P_may_deadlock) ∧
    (([], Set.univ) ∉ failures P_live) ∧
    ¬ (P_live ≡_F P_may_deadlock) := by
  intro P_live P_may_deadlock
  have htr : traces P_live = {[], [a]} := by
    ext s
    simp only [P_live, mem_traces_pref, mem_traces_stop, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨t, rfl, rfl⟩) <;> simp
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨[], rfl, rfl⟩
  have htrEq : P_live ≡_T P_may_deadlock := by
    ext s
    simp only [P_live, P_may_deadlock, mem_traces_intChoice, mem_traces_pref, mem_traces_stop]
    constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact Or.inl rfl
  have hdead : ([], Set.univ) ∈ failures P_may_deadlock := Or.inr rfl
  have hnotDead : ([], Set.univ) ∉ failures P_live := by
    rintro (⟨_, hna⟩ | ⟨_, hnil, _⟩)
    · exact hna (Set.mem_univ a)
    · cases hnil
  exact ⟨htr, htrEq, hdead, hnotDead, fun heq => hnotDead (heq ▸ hdead)⟩

/-! ## Section 4: Cyclic CSP Transition Systems & Dining Philosophers Benchmark -/

/-- A concrete deterministic-step / nondeterministic-branching finite-state CSP labelled transition
system over state space `S` and event alphabet `E`, enabling unbounded cyclic processes (such as
Hoare's Dining Philosophers) to inhabit the exact same `StableFailures E` semantic domain. -/
structure CSPSystem (S E : Type) : Type where
  -- Initial state of the process.
  init : S
  -- Labelled transition relation `step q e q'`.
  step : S → E → S → Prop

namespace CSPSystem

/-- Multi-step execution `Run sys q s q'` following event trace `s` from state `q` to `q'`. -/
inductive Run {S E : Type} (sys : CSPSystem S E) : S → List E → S → Prop where
  -- Zero events stay in the same state.
  | nil {q : S} : Run sys q [] q
  -- Performing event `e` from `q` to `q₁`, then `s` to `q₂`.
  | cons {q q₁ q₂ : S} {e : E} {s : List E} :
      sys.step q e q₁ → Run sys q₁ s q₂ → Run sys q (e :: s) q₂

/-- Multi-step runs compose under trace concatenation. -/
theorem Run.append {S E : Type} {sys : CSPSystem S E} {q₀ q₁ q₂ : S} {s t : List E}
    (h₁ : sys.Run q₀ s q₁) (h₂ : sys.Run q₁ t q₂) : sys.Run q₀ (s ++ t) q₂ := by
  induction h₁ with
  | nil => exact h₂
  | cons hstep _ ih => exact .cons hstep (ih h₂)

/-- Splitting a run along `s ++ t` yields an intermediate state `q₁`. -/
theorem Run.split {S E : Type} {sys : CSPSystem S E} {q₀ q₂ : S} {s t : List E}
    (h : sys.Run q₀ (s ++ t) q₂) : ∃ q₁, sys.Run q₀ s q₁ ∧ sys.Run q₁ t q₂ := by
  induction s generalizing q₀ with
  | nil => exact ⟨q₀, .nil, h⟩
  | cons e s' ih =>
      cases h with
      | cons hstep hrest =>
          rcases ih hrest with ⟨q₁, h1, h2⟩
          exact ⟨q₁, .cons hstep h1, h2⟩

/-- Event `e` is enabled at state `q` iff there exists a successor `q'` with `sys.step q e q'`. -/
def Enabled {S E : Type} (sys : CSPSystem S E) (q : S) (e : E) : Prop :=
  ∃ q', sys.step q e q'

/-- Observable trace set of a CSP transition system. -/
def traces {S E : Type} (sys : CSPSystem S E) : Set (List E) :=
  { s | ∃ q, sys.Run sys.init s q }

/-- Stable failures set of a CSP transition system: `(s, X)` is a failure iff `sys` can execute
trace `s` to some state `q` where no event in `X` is enabled. -/
def failures {S E : Type} (sys : CSPSystem S E) : Set (List E × Set E) :=
  { p | ∃ q, sys.Run sys.init p.1 q ∧ ∀ e ∈ p.2, ¬ sys.Enabled q e }

/-- Every `CSPSystem` satisfies all CSP healthiness axioms (`T1`, `T2`, `F1`–`F4`, domain coherence),
embedding canonically into `StableFailures E`. -/
def toStableFailures {S E : Type} (sys : CSPSystem S E) : StableFailures E where
  traces := sys.traces
  failures := sys.failures
  T1 := ⟨sys.init, .nil⟩
  T2 := by
    rintro s t ⟨q, hrun⟩
    rcases hrun.split with ⟨q₁, h1, _⟩
    exact ⟨q₁, h1⟩
  F1 := ⟨sys.init, .nil, fun _ h => False.elim h⟩
  F2 := by
    rintro s t ⟨q, hrun, _⟩
    rcases hrun.split with ⟨q₁, h1, _⟩
    exact ⟨q₁, h1, fun _ h => False.elim h⟩
  F3 := by
    rintro s X Y ⟨q, hrun, href⟩ hXY
    exact ⟨q, hrun, fun e heX => href e (hXY heX)⟩
  F4 := by
    rintro s X Y ⟨q, hrun, href⟩ hno
    refine ⟨q, hrun, ?_⟩
    rintro e (heX | heY)
    · exact href e heX
    · rintro ⟨q', hstep⟩
      exact hno e heY ⟨q', hrun.append (.cons hstep .nil)⟩
  dom_eq := by
    intro s
    constructor
    · rintro ⟨q, hrun, _⟩
      exact ⟨q, hrun⟩
    · rintro ⟨q, hrun⟩
      exact ⟨q, hrun, fun _ h => False.elim h⟩

/-- A state `q` of `sys` is live if at least one event is enabled from `q`.
If every reachable state is live, then `sys.toStableFailures` is `DeadlockFree`! -/
theorem deadlockFree_of_all_reachable_live {S E : Type} (sys : CSPSystem S E)
    (hlive : ∀ s q, sys.Run sys.init s q → ∃ e, sys.Enabled q e) :
    DeadlockFree sys.toStableFailures := by
  intro s hfail
  rcases hfail with ⟨q, hrun, href⟩
  rcases hlive s q hrun with ⟨e, hen⟩
  exact href e (Set.mem_univ e) hen

/-- Interface parallel composition `sys₁ ‖_A sys₂` of two CSP transition systems. -/
def par {S₁ S₂ E : Type} (A : Set E) (sys₁ : CSPSystem S₁ E) (sys₂ : CSPSystem S₂ E) :
    CSPSystem (S₁ × S₂) E where
  init := (sys₁.init, sys₂.init)
  step := fun (q₁, q₂) e (q₁', q₂') =>
    (e ∈ A ∧ sys₁.step q₁ e q₁' ∧ sys₂.step q₂ e q₂') ∨
    (e ∉ A ∧ sys₁.step q₁ e q₁' ∧ q₂' = q₂) ∨
    (e ∉ A ∧ q₁' = q₁ ∧ sys₂.step q₂ e q₂')

/-- Exact trace correspondence: runs of `sys₁.par A sys₂` correspond bijectively to
`SyncInterleave A`-synchronized runs of `sys₁` and `sys₂`. -/
theorem par_run_iff {S₁ S₂ E : Type} (A : Set E)
    (sys₁ : CSPSystem S₁ E) (sys₂ : CSPSystem S₂ E)
    (q₁ q₁' : S₁) (q₂ q₂' : S₂) (u : List E) :
    (sys₁.par A sys₂).Run (q₁, q₂) u (q₁', q₂') ↔
      ∃ s t, SyncInterleave A s t u ∧ sys₁.Run q₁ s q₁' ∧ sys₂.Run q₂ t q₂' := by
  constructor
  · intro h
    generalize hp0 : (q₁, q₂) = p₀ at h
    generalize hp1 : (q₁', q₂') = p₁ at h
    induction h generalizing q₁ q₂ q₁' q₂' with
    | nil =>
        subst hp0
        injection hp1 with h1 h2
        subst h1; subst h2
        exact ⟨[], [], .nil, .nil, .nil⟩
    | cons hstep hrest ih =>
        subst hp0; subst hp1
        rename_i pMid _ _
        rcases pMid with ⟨m₁, m₂⟩
        rcases ih m₁ q₁' m₂ q₂' rfl rfl with ⟨s', t', hinter, hr1, hr2⟩
        rcases hstep with ⟨heA, hs1, hs2⟩ | ⟨hneA, hs1, rfl⟩ | ⟨hneA, rfl, hs2⟩
        · exact ⟨_ :: s', _ :: t', .sync heA hinter, .cons hs1 hr1, .cons hs2 hr2⟩
        · exact ⟨_ :: s', t', .left hneA hinter, .cons hs1 hr1, hr2⟩
        · exact ⟨s', _ :: t', .right hneA hinter, hr1, .cons hs2 hr2⟩
  · rintro ⟨s, t, hinter, hr1, hr2⟩
    induction hinter generalizing q₁ q₂ with
    | nil =>
        cases hr1; cases hr2
        exact .nil
    | sync ha _ ih =>
        cases hr1 with
        | cons hs1 hr1' =>
            cases hr2 with
            | cons hs2 hr2' =>
                exact .cons (Or.inl ⟨ha, hs1, hs2⟩) (ih _ _ hr1' hr2')
    | left hna _ ih =>
        cases hr1 with
        | cons hs1 hr1' =>
            exact .cons (Or.inr (Or.inl ⟨hna, hs1, rfl⟩)) (ih _ _ hr1' hr2)
    | right hna _ ih =>
        cases hr2 with
        | cons hs2 hr2' =>
            exact .cons (Or.inr (Or.inr ⟨hna, rfl, hs2⟩)) (ih _ _ hr1 hr2')

/-- Exact refusal synchronization for `sys₁.par A sys₂`: a set `X` is refused at `(q₁, q₂)` iff
there exist component refusal sets `Xp, Xq` refused at `q₁, q₂` with `X = syncRef A Xp Xq`. -/
theorem par_refusal_iff {S₁ S₂ E : Type} (A : Set E)
    (sys₁ : CSPSystem S₁ E) (sys₂ : CSPSystem S₂ E) (q₁ : S₁) (q₂ : S₂) (X : Set E) :
    (∀ e ∈ X, ¬ (sys₁.par A sys₂).Enabled (q₁, q₂) e) ↔
      ∃ Xp Xq, (∀ e ∈ Xp, ¬ sys₁.Enabled q₁ e) ∧
               (∀ e ∈ Xq, ¬ sys₂.Enabled q₂ e) ∧
               X = syncRef A Xp Xq := by
  constructor
  · intro href
    let Xp : Set E := { e | e ∈ X ∧ ¬ sys₁.Enabled q₁ e }
    let Xq : Set E := { e | e ∈ X ∧ ¬ sys₂.Enabled q₂ e }
    refine ⟨Xp, Xq, fun _ h => h.2, fun _ h => h.2, ?_⟩
    ext e
    rw [mem_syncRef_iff]
    constructor
    · intro heX
      by_cases heA : e ∈ A
      · refine Or.inl ⟨heA, ?_⟩
        by_cases h1 : sys₁.Enabled q₁ e
        · refine Or.inr ⟨heX, fun h2 => ?_⟩
          rcases h1 with ⟨q₁', hs1⟩
          rcases h2 with ⟨q₂', hs2⟩
          exact href e heX ⟨(q₁', q₂'), Or.inl ⟨heA, hs1, hs2⟩⟩
        · exact Or.inl ⟨heX, h1⟩
      · refine Or.inr ⟨heA, ⟨heX, fun ⟨q₁', hs1⟩ => ?_⟩, ⟨heX, fun ⟨q₂', hs2⟩ => ?_⟩⟩
        · exact href e heX ⟨(q₁', q₂), Or.inr (Or.inl ⟨heA, hs1, rfl⟩)⟩
        · exact href e heX ⟨(q₁, q₂'), Or.inr (Or.inr ⟨heA, rfl, hs2⟩)⟩
    · rintro (⟨_, ⟨heX, _⟩ | ⟨heX, _⟩⟩ | ⟨_, ⟨heX, _⟩, _⟩) <;> exact heX
  · rintro ⟨Xp, Xq, h1, h2, rfl⟩ e he ⟨⟨q₁', q₂'⟩, hstep⟩
    rw [mem_syncRef_iff] at he
    rcases hstep with ⟨heA, hs1, hs2⟩ | ⟨hneA, hs1, _⟩ | ⟨hneA, _, hs2⟩
    · rcases he with ⟨_, hp | hq⟩ | ⟨hna, _⟩
      · exact h1 e hp ⟨q₁', hs1⟩
      · exact h2 e hq ⟨q₂', hs2⟩
      · exact hna heA
    · rcases he with ⟨ha, _⟩ | ⟨_, hp, _⟩
      · exact hneA ha
      · exact h1 e hp ⟨q₁', hs1⟩
    · rcases he with ⟨ha, _⟩ | ⟨_, _, hq⟩
      · exact hneA ha
      · exact h2 e hq ⟨q₂', hs2⟩

/-- Exact compositional failures theorem for `CSPSystem.par`: the stable failures of
`sys₁.par A sys₂` obey the exact Brookes–Hoare–Roscoe synchronization equation. -/
theorem par_failures_eq {S₁ S₂ E : Type} (A : Set E)
    (sys₁ : CSPSystem S₁ E) (sys₂ : CSPSystem S₂ E) (u : List E) (X : Set E) :
    (u, X) ∈ (sys₁.par A sys₂).failures ↔
      ∃ s t Xp Xq,
        SyncInterleave A s t u ∧
        (s, Xp) ∈ sys₁.failures ∧
        (t, Xq) ∈ sys₂.failures ∧
        X = syncRef A Xp Xq := by
  constructor
  · rintro ⟨⟨q₁', q₂'⟩, hrun, href⟩
    rcases (par_run_iff A sys₁ sys₂ _ _ _ _ u).mp hrun with ⟨s, t, hinter, hr1, hr2⟩
    rcases (par_refusal_iff A sys₁ sys₂ q₁' q₂' X).mp href with ⟨Xp, Xq, hp, hq, rfl⟩
    exact ⟨s, t, Xp, Xq, hinter, ⟨q₁', hr1, hp⟩, ⟨q₂', hr2, hq⟩, rfl⟩
  · rintro ⟨s, t, Xp, Xq, hinter, ⟨q₁', hr1, hp⟩, ⟨q₂', hr2, hq⟩, rfl⟩
    exact ⟨(q₁', q₂'),
      (par_run_iff A sys₁ sys₂ _ _ _ _ u).mpr ⟨s, t, hinter, hr1, hr2⟩,
      (par_refusal_iff A sys₁ sys₂ q₁' q₂' (syncRef A Xp Xq)).mpr ⟨Xp, Xq, hp, hq, rfl⟩⟩

end CSPSystem

/-! ## Section 5: Classic Dining Philosophers (Symmetric Deadlock vs. Asymmetric Deadlock-Free) -/

/-- Events of the classic 2-philosopher, 2-fork Dining Philosophers college (Hoare 1978/1985):
- `pickup_L0`: Philosopher 0 picks up fork 0 (left fork of Phil 0),
- `pickup_R0`: Philosopher 0 picks up fork 1 (right fork of Phil 0),
- `putdown_L0`: Philosopher 0 puts down fork 0,
- `putdown_R0`: Philosopher 0 puts down fork 1,
- `pickup_L1`: Philosopher 1 picks up fork 1 (left fork of Phil 1 in the symmetric ring),
- `pickup_R1`: Philosopher 1 picks up fork 0 (right fork of Phil 1 in the symmetric ring),
- `putdown_L1`: Philosopher 1 puts down fork 1,
- `putdown_R1`: Philosopher 1 puts down fork 0. -/
inductive PhilEvent : Type where
  -- Philosopher 0 picks up fork 0.
  | pickup_L0
  -- Philosopher 0 picks up fork 1.
  | pickup_R0
  -- Philosopher 0 puts down fork 0.
  | putdown_L0
  -- Philosopher 0 puts down fork 1.
  | putdown_R0
  -- Philosopher 1 picks up fork 1.
  | pickup_L1
  -- Philosopher 1 picks up fork 0.
  | pickup_R1
  -- Philosopher 1 puts down fork 1.
  | putdown_L1
  -- Philosopher 1 puts down fork 0.
  | putdown_R1
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `PhilEvent` (cardinality 8). -/
instance : Fintype PhilEvent where
  elems := {.pickup_L0, .pickup_R0, .putdown_L0, .putdown_R0,
            .pickup_L1, .pickup_R1, .putdown_L1, .putdown_R1}
  complete := by intro e; cases e <;> decide

/-- Local state of one philosopher in the 4-phase cycle:
`thinking → hasFirst → eating → puttingDown → thinking`. -/
inductive PhilState : Type where
  -- Holding no forks.
  | thinking
  -- Holding first fork, waiting for second fork.
  | hasFirst
  -- Holding both forks (eating).
  | eating
  -- Released first fork, holding second fork.
  | releasing
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `PhilState`. -/
instance : Fintype PhilState where
  elems := {.thinking, .hasFirst, .eating, .releasing}
  complete := by intro s; cases s <;> decide

/-- State of one shared fork: either `free`, held by Philosopher 0 (`held0`), or held by
Philosopher 1 (`held1`). -/
inductive ForkState : Type where
  -- Fork is on the table.
  | free
  -- Fork is held by Philosopher 0.
  | held0
  -- Fork is held by Philosopher 1.
  | held1
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `ForkState`. -/
instance : Fintype ForkState where
  elems := {.free, .held0, .held1}
  complete := by intro s; cases s <;> decide

/-- Philosopher 0: acquires fork 0 (`pickup_L0`), then fork 1 (`pickup_R0`), then releases
fork 0 (`putdown_L0`) and fork 1 (`putdown_R0`). -/
def phil0Sys : CSPSystem PhilState PhilEvent where
  init := .thinking
  step := fun q e q' =>
    (q = .thinking ∧ e = .pickup_L0 ∧ q' = .hasFirst) ∨
    (q = .hasFirst ∧ e = .pickup_R0 ∧ q' = .eating) ∨
    (q = .eating ∧ e = .putdown_L0 ∧ q' = .releasing) ∨
    (q = .releasing ∧ e = .putdown_R0 ∧ q' = .thinking)

/-- Symmetric Philosopher 1: acquires fork 1 (`pickup_L1`), then fork 0 (`pickup_R1`), then
releases fork 1 (`putdown_L1`) and fork 0 (`putdown_R1`). -/
def phil1SymSys : CSPSystem PhilState PhilEvent where
  init := .thinking
  step := fun q e q' =>
    (q = .thinking ∧ e = .pickup_L1 ∧ q' = .hasFirst) ∨
    (q = .hasFirst ∧ e = .pickup_R1 ∧ q' = .eating) ∨
    (q = .eating ∧ e = .putdown_L1 ∧ q' = .releasing) ∨
    (q = .releasing ∧ e = .putdown_R1 ∧ q' = .thinking)

/-- Asymmetric Philosopher 1 (Hoare's symmetry-breaking / ordered-fork philosopher):
acquires fork 0 FIRST (`pickup_R1`), then fork 1 (`pickup_L1`), then releases fork 1
(`putdown_L1`) and fork 0 (`putdown_R1`). -/
def phil1AsymSys : CSPSystem PhilState PhilEvent where
  init := .thinking
  step := fun q e q' =>
    (q = .thinking ∧ e = .pickup_R1 ∧ q' = .hasFirst) ∨
    (q = .hasFirst ∧ e = .pickup_L1 ∧ q' = .eating) ∨
    (q = .eating ∧ e = .putdown_L1 ∧ q' = .releasing) ∨
    (q = .releasing ∧ e = .putdown_R1 ∧ q' = .thinking)

/-- Fork 0 process: mutually exclusively acquired by Phil 0 (`pickup_L0`/`putdown_L0`) or
Phil 1 (`pickup_R1`/`putdown_R1`). -/
def fork0Sys : CSPSystem ForkState PhilEvent where
  init := .free
  step := fun q e q' =>
    (q = .free ∧ e = .pickup_L0 ∧ q' = .held0) ∨
    (q = .held0 ∧ e = .putdown_L0 ∧ q' = .free) ∨
    (q = .free ∧ e = .pickup_R1 ∧ q' = .held1) ∨
    (q = .held1 ∧ e = .putdown_R1 ∧ q' = .free)

/-- Fork 1 process: mutually exclusively acquired by Phil 0 (`pickup_R0`/`putdown_R0`) or
Phil 1 (`pickup_L1`/`putdown_L1`). -/
def fork1Sys : CSPSystem ForkState PhilEvent where
  init := .free
  step := fun q e q' =>
    (q = .free ∧ e = .pickup_R0 ∧ q' = .held0) ∨
    (q = .held0 ∧ e = .putdown_R0 ∧ q' = .free) ∨
    (q = .free ∧ e = .pickup_L1 ∧ q' = .held1) ∨
    (q = .held1 ∧ e = .putdown_L1 ∧ q' = .free)

/-- Composite state space `(Phil0 × Phil1) × (Fork0 × Fork1)` of the 2-philosopher college. -/
abbrev CollegeState := (PhilState × PhilState) × (ForkState × ForkState)

/-- Complete 2-philosopher **symmetric** Dining Philosophers college:
`(PHIL₀ ‖_∅ PHIL₁^sym) ‖_Set.univ (FORK₀ ‖_∅ FORK₁)`. -/
def symCollege : CSPSystem CollegeState PhilEvent :=
  (phil0Sys.par ∅ phil1SymSys).par Set.univ (fork0Sys.par ∅ fork1Sys)

/-- Complete 2-philosopher **asymmetric** Dining Philosophers college:
`(PHIL₀ ‖_∅ PHIL₁^asym) ‖_Set.univ (FORK₀ ‖_∅ FORK₁)`. -/
def asymCollege : CSPSystem CollegeState PhilEvent :=
  (phil0Sys.par ∅ phil1AsymSys).par Set.univ (fork0Sys.par ∅ fork1Sys)

/-- Decidable Boolean step checker for `symCollege`, mirroring `symCollege.step` exactly. -/
def symStepBool : CollegeState → PhilEvent → Option CollegeState
  | ((.thinking, p1), (.free, f1)), .pickup_L0 => some ((.hasFirst, p1), (.held0, f1))
  | ((.hasFirst, p1), (f0, .free)), .pickup_R0 => some ((.eating, p1), (f0, .held0))
  | ((.eating, p1), (.held0, f1)), .putdown_L0 => some ((.releasing, p1), (.free, f1))
  | ((.releasing, p1), (f0, .held0)), .putdown_R0 => some ((.thinking, p1), (f0, .free))
  | ((p0, .thinking), (f0, .free)), .pickup_L1 => some ((p0, .hasFirst), (f0, .held1))
  | ((p0, .hasFirst), (.free, f1)), .pickup_R1 => some ((p0, .eating), (.held1, f1))
  | ((p0, .eating), (f0, .held1)), .putdown_L1 => some ((p0, .releasing), (f0, .free))
  | ((p0, .releasing), (.held1, f1)), .putdown_R1 => some ((p0, .thinking), (.free, f1))
  | _, _ => none

/-- Decidable Boolean step checker for `asymCollege`, mirroring `asymCollege.step` exactly. -/
def asymStepBool : CollegeState → PhilEvent → Option CollegeState
  | ((.thinking, p1), (.free, f1)), .pickup_L0 => some ((.hasFirst, p1), (.held0, f1))
  | ((.hasFirst, p1), (f0, .free)), .pickup_R0 => some ((.eating, p1), (f0, .held0))
  | ((.eating, p1), (.held0, f1)), .putdown_L0 => some ((.releasing, p1), (.free, f1))
  | ((.releasing, p1), (f0, .held0)), .putdown_R0 => some ((.thinking, p1), (f0, .free))
  | ((p0, .thinking), (.free, f1)), .pickup_R1 => some ((p0, .hasFirst), (.held1, f1))
  | ((p0, .hasFirst), (f0, .free)), .pickup_L1 => some ((p0, .eating), (f0, .held1))
  | ((p0, .eating), (f0, .held1)), .putdown_L1 => some ((p0, .releasing), (f0, .free))
  | ((p0, .releasing), (.held1, f1)), .putdown_R1 => some ((p0, .thinking), (.free, f1))
  | _, _ => none

/-- Exact soundness/completeness link between `symCollege.step` and `symStepBool`. -/
theorem symCollege_step_iff (q q' : CollegeState) (e : PhilEvent) :
    symCollege.step q e q' ↔ symStepBool q e = some q' := by
  rcases q with ⟨⟨p0, p1⟩, ⟨f0, f1⟩⟩
  rcases q' with ⟨⟨p0', p1'⟩, ⟨f0', f1'⟩⟩
  cases e
  · cases p0 <;> cases f0 <;>
      simp [symCollege, CSPSystem.par, phil0Sys, phil1SymSys, fork0Sys, fork1Sys, symStepBool,
        eq_comm]
  · cases p0 <;> cases f1 <;>
      simp [symCollege, CSPSystem.par, phil0Sys, phil1SymSys, fork0Sys, fork1Sys, symStepBool,
        eq_comm]
  · cases p0 <;> cases f0 <;>
      simp [symCollege, CSPSystem.par, phil0Sys, phil1SymSys, fork0Sys, fork1Sys, symStepBool,
        eq_comm]
  · cases p0 <;> cases f1 <;>
      simp [symCollege, CSPSystem.par, phil0Sys, phil1SymSys, fork0Sys, fork1Sys, symStepBool,
        eq_comm]
  · cases p1 <;> cases f1 <;>
      simp [symCollege, CSPSystem.par, phil0Sys, phil1SymSys, fork0Sys, fork1Sys, symStepBool,
        eq_comm]
  · cases p1 <;> cases f0 <;>
      simp [symCollege, CSPSystem.par, phil0Sys, phil1SymSys, fork0Sys, fork1Sys, symStepBool,
        eq_comm]
  · cases p1 <;> cases f1 <;>
      simp [symCollege, CSPSystem.par, phil0Sys, phil1SymSys, fork0Sys, fork1Sys, symStepBool,
        eq_comm]
  · cases p1 <;> cases f0 <;>
      simp [symCollege, CSPSystem.par, phil0Sys, phil1SymSys, fork0Sys, fork1Sys, symStepBool,
        eq_comm]

/-- Exact soundness/completeness link between `asymCollege.step` and `asymStepBool`. -/
theorem asymCollege_step_iff (q q' : CollegeState) (e : PhilEvent) :
    asymCollege.step q e q' ↔ asymStepBool q e = some q' := by
  rcases q with ⟨⟨p0, p1⟩, ⟨f0, f1⟩⟩
  rcases q' with ⟨⟨p0', p1'⟩, ⟨f0', f1'⟩⟩
  cases e
  · cases p0 <;> cases f0 <;>
      simp [asymCollege, CSPSystem.par, phil0Sys, phil1AsymSys, fork0Sys, fork1Sys, asymStepBool,
        eq_comm]
  · cases p0 <;> cases f1 <;>
      simp [asymCollege, CSPSystem.par, phil0Sys, phil1AsymSys, fork0Sys, fork1Sys, asymStepBool,
        eq_comm]
  · cases p0 <;> cases f0 <;>
      simp [asymCollege, CSPSystem.par, phil0Sys, phil1AsymSys, fork0Sys, fork1Sys, asymStepBool,
        eq_comm]
  · cases p0 <;> cases f1 <;>
      simp [asymCollege, CSPSystem.par, phil0Sys, phil1AsymSys, fork0Sys, fork1Sys, asymStepBool,
        eq_comm]
  · cases p1 <;> cases f1 <;>
      simp [asymCollege, CSPSystem.par, phil0Sys, phil1AsymSys, fork0Sys, fork1Sys, asymStepBool,
        eq_comm]
  · cases p1 <;> cases f0 <;>
      simp [asymCollege, CSPSystem.par, phil0Sys, phil1AsymSys, fork0Sys, fork1Sys, asymStepBool,
        eq_comm]
  · cases p1 <;> cases f1 <;>
      simp [asymCollege, CSPSystem.par, phil0Sys, phil1AsymSys, fork0Sys, fork1Sys, asymStepBool,
        eq_comm]
  · cases p1 <;> cases f0 <;>
      simp [asymCollege, CSPSystem.par, phil0Sys, phil1AsymSys, fork0Sys, fork1Sys, asymStepBool,
        eq_comm]

/-- Explicit computable list of all eight `PhilEvent` actions. -/
def allPhilEvents : List PhilEvent :=
  [.pickup_L0, .pickup_R0, .putdown_L0, .putdown_R0,
   .pickup_L1, .pickup_R1, .putdown_L1, .putdown_R1]

/-- Decidable check whether a `CollegeState` has at least one enabled event in `symCollege`. -/
def symHasEnabled (q : CollegeState) : Bool :=
  allPhilEvents.any fun e => (symStepBool q e).isSome

/-- Decidable check whether a `CollegeState` has at least one enabled event in `asymCollege`. -/
def asymHasEnabled (q : CollegeState) : Bool :=
  allPhilEvents.any fun e => (asymStepBool q e).isSome

/-- The classic symmetric deadlock state: Phil 0 holds fork 0 (`hasFirst`), Phil 1 holds fork 1
(`hasFirst`), fork 0 is `held0`, fork 1 is `held1`. -/
def symDeadlockState : CollegeState :=
  ((.hasFirst, .hasFirst), (.held0, .held1))

/-- Kernel-verified `decide` witness confirming `symDeadlockState` has ZERO enabled events in
`symCollege`. -/
theorem symDeadlockState_no_enabled_decide :
    ∀ e : PhilEvent, symStepBool symDeadlockState e = none := by
  decide

/-- **Symmetric Dining Philosophers Deadlocks:**
In `symCollege`, executing trace `[pickup_L0, pickup_L1]` reaches `symDeadlockState`, where every
event in `Set.univ` is refused: `([pickup_L0, pickup_L1], Set.univ) ∈ symCollege.failures`.
Consequently, `¬ DeadlockFree symCollege.toStableFailures`. -/
theorem symCollege_deadlocks :
    ([PhilEvent.pickup_L0, PhilEvent.pickup_L1], Set.univ) ∈ symCollege.toStableFailures.failures ∧
    ¬ DeadlockFree symCollege.toStableFailures := by
  have hstep1 : symCollege.step symCollege.init .pickup_L0
      ((.hasFirst, .thinking), (.held0, .free)) := by
    rw [symCollege_step_iff]; rfl
  have hstep2 : symCollege.step ((.hasFirst, .thinking), (.held0, .free)) .pickup_L1
      symDeadlockState := by
    rw [symCollege_step_iff]; rfl
  have hrun : symCollege.Run symCollege.init [.pickup_L0, .pickup_L1] symDeadlockState :=
    .cons hstep1 (.cons hstep2 .nil)
  have href : ∀ e ∈ (Set.univ : Set PhilEvent), ¬ symCollege.Enabled symDeadlockState e := by
    intro e _ ⟨q', hstep⟩
    rw [symCollege_step_iff, symDeadlockState_no_enabled_decide e] at hstep
    cases hstep
  have hfail : ([PhilEvent.pickup_L0, PhilEvent.pickup_L1], Set.univ) ∈
      symCollege.toStableFailures.failures := ⟨symDeadlockState, hrun, href⟩
  exact ⟨hfail, fun hDF => hDF [.pickup_L0, .pickup_L1] hfail⟩

/-- Exact inductive safety invariant characterizing the reachable states of `asymCollege`:
- `fork 0` ownership matches whether Phil 0 holds fork 0 (`hasFirst`/`eating`) or Phil 1 holds
  fork 0 (`hasFirst`/`eating`/`releasing`), and they are mutually exclusive;
- `fork 1` ownership matches whether Phil 0 holds fork 1 (`eating`/`releasing`) or Phil 1 holds
  fork 1 (`eating`), and they are mutually exclusive. -/
def AsymInv (q : CollegeState) : Bool :=
  match q with
  | ((p0, p1), (f0, f1)) =>
      let p0Holds0 := p0 == .hasFirst || p0 == .eating
      let p1Holds0 := p1 == .hasFirst || p1 == .eating || p1 == .releasing
      let p0Holds1 := p0 == .eating || p0 == .releasing
      let p1Holds1 := p1 == .eating
      let ok0 :=
        if p0Holds0 && p1Holds0 then false
        else if p0Holds0 then f0 == .held0
        else if p1Holds0 then f0 == .held1
        else f0 == .free
      let ok1 :=
        if p0Holds1 && p1Holds1 then false
        else if p0Holds1 then f1 == .held0
        else if p1Holds1 then f1 == .held1
        else f1 == .free
      ok0 && ok1

/-- Explicit computable list of all four `PhilState` values. -/
def allPhilStates : List PhilState := [.thinking, .hasFirst, .eating, .releasing]

/-- Explicit computable list of all three `ForkState` values. -/
def allForkStates : List ForkState := [.free, .held0, .held1]

/-- Every `PhilState` belongs to `allPhilStates`. -/
theorem mem_allPhilStates (p : PhilState) : p ∈ allPhilStates := by
  cases p <;> decide

/-- Every `ForkState` belongs to `allForkStates`. -/
theorem mem_allForkStates (f : ForkState) : f ∈ allForkStates := by
  cases f <;> decide

/-- Every `PhilEvent` belongs to `allPhilEvents`. -/
theorem mem_allPhilEvents (e : PhilEvent) : e ∈ allPhilEvents := by
  cases e <;> decide

/-- Executable Boolean verifier checking that every transition of `asymCollege` preserves
`AsymInv` across all `4 × 4 × 3 × 3 × 8 = 1,152` state-event pairs. -/
def checkAsymInvPreserved : Bool :=
  allPhilStates.all fun p0 =>
  allPhilStates.all fun p1 =>
  allForkStates.all fun f0 =>
  allForkStates.all fun f1 =>
  allPhilEvents.all fun e =>
    let q : CollegeState := ((p0, p1), (f0, f1))
    !AsymInv q ||
    match asymStepBool q e with
    | some q' => AsymInv q'
    | none => true

/-- Executable Boolean verifier checking that every `AsymInv`-valid state of `asymCollege` has at
least one enabled event across all `144` college states. -/
def checkAsymInvLive : Bool :=
  allPhilStates.all fun p0 =>
  allPhilStates.all fun p1 =>
  allForkStates.all fun f0 =>
  allForkStates.all fun f1 =>
    let q : CollegeState := ((p0, p1), (f0, f1))
    !AsymInv q || allPhilEvents.any fun e => (asymStepBool q e).isSome

/-- Kernel-verified `decide` check: `asymCollege.init` satisfies `AsymInv`. -/
theorem asymInv_init : AsymInv asymCollege.init = true := by
  decide

/-- Kernel-verified `rfl` check: `checkAsymInvPreserved = true`. -/
theorem checkAsymInvPreserved_eq_true : checkAsymInvPreserved = true := rfl

/-- Kernel-verified `rfl` check: `checkAsymInvLive = true`. -/
theorem checkAsymInvLive_eq_true : checkAsymInvLive = true := rfl

/-- Every transition of `asymCollege` preserves `AsymInv`. -/
theorem asymInv_preserved_decide (q : CollegeState) (e : PhilEvent)
    (hinv : AsymInv q = true) {q' : CollegeState} (hstep : asymStepBool q e = some q') :
    AsymInv q' = true := by
  rcases q with ⟨⟨p0, p1⟩, ⟨f0, f1⟩⟩
  have h1 := List.all_eq_true.mp checkAsymInvPreserved_eq_true p0 (mem_allPhilStates p0)
  have h2 := List.all_eq_true.mp h1 p1 (mem_allPhilStates p1)
  have h3 := List.all_eq_true.mp h2 f0 (mem_allForkStates f0)
  have h4 := List.all_eq_true.mp h3 f1 (mem_allForkStates f1)
  have h5 := List.all_eq_true.mp h4 e (mem_allPhilEvents e)
  simp only [hinv, hstep, Bool.not_true, Bool.false_or] at h5
  exact h5

/-- Every `AsymInv`-valid state of `asymCollege` has at least one enabled event. -/
theorem asymInv_live_decide (q : CollegeState) (hinv : AsymInv q = true) :
    ∃ e : PhilEvent, (asymStepBool q e).isSome = true := by
  rcases q with ⟨⟨p0, p1⟩, ⟨f0, f1⟩⟩
  have h1 := List.all_eq_true.mp checkAsymInvLive_eq_true p0 (mem_allPhilStates p0)
  have h2 := List.all_eq_true.mp h1 p1 (mem_allPhilStates p1)
  have h3 := List.all_eq_true.mp h2 f0 (mem_allForkStates f0)
  have h4 := List.all_eq_true.mp h3 f1 (mem_allForkStates f1)
  simp only [hinv, Bool.not_true, Bool.false_or] at h4
  rcases List.any_eq_true.mp h4 with ⟨e, _, he⟩
  exact ⟨e, he⟩

private theorem asymInv_of_run_aux {q₀ q : CollegeState} {s : List PhilEvent}
    (hrun : asymCollege.Run q₀ s q) : AsymInv q₀ = true → AsymInv q = true := by
  induction hrun with
  | nil => exact id
  | @cons q₁ q₂ q₃ e s' hstep _ ih =>
      intro hinv
      exact ih (asymInv_preserved_decide q₁ e hinv ((asymCollege_step_iff q₁ q₂ e).mp hstep))

/-- Every reachable state of `asymCollege` satisfies `AsymInv`. -/
theorem asymInv_of_run {s : List PhilEvent} {q : CollegeState}
    (h : asymCollege.Run asymCollege.init s q) : AsymInv q = true :=
  asymInv_of_run_aux h asymInv_init

/-- **Asymmetric Dining Philosophers Is Deadlock-Free (Hoare 1978/1985):**
Every finite trace of arbitrary length in `asymCollege` leaves at least one transition enabled;
equivalently, `DeadlockFree asymCollege.toStableFailures` holds unconditionally! -/
theorem asymCollege_deadlockFree :
    DeadlockFree asymCollege.toStableFailures := by
  refine CSPSystem.deadlockFree_of_all_reachable_live asymCollege ?_
  intro s q hrun
  rcases asymInv_live_decide q (asymInv_of_run hrun) with ⟨e, hsome⟩
  cases h : asymStepBool q e with
  | none => simp [h] at hsome
  | some q' => exact ⟨e, q', (asymCollege_step_iff q q' e).mpr h⟩

/-- Concrete syntactic finite-horizon CSP (`CSPProc PhilEvent`) comparison of symmetric vs.
asymmetric 1-meal locking:
- `symOneMealProc` synchronizes Phil 0 (`pickup_L0 → pickup_R0 → STOP`) with symmetric Phil 1
  (`pickup_L1 → pickup_R1 → STOP`) and single-use forks on `Set.univ`, deadlocking on
  `([pickup_L0, pickup_L1], Set.univ)`.
- `asymOneMealProc` reverses Phil 1's lock order (`pickup_R1 → pickup_L1 → STOP`), ruling out the
  deadlock trace `[pickup_L0, pickup_L1]` completely (`∉ traces`)! -/
def symOneMealProc : CSPProc PhilEvent :=
  let phil0 : CSPProc PhilEvent := .pref .pickup_L0 (.pref .pickup_R0 .stop)
  let phil1Sym : CSPProc PhilEvent := .pref .pickup_L1 (.pref .pickup_R1 .stop)
  let fork0 : CSPProc PhilEvent := .extChoice (.pref .pickup_L0 .stop) (.pref .pickup_R1 .stop)
  let fork1 : CSPProc PhilEvent := .extChoice (.pref .pickup_R0 .stop) (.pref .pickup_L1 .stop)
  .par Set.univ (.par ∅ phil0 phil1Sym) (.par ∅ fork0 fork1)

/-- Asymmetric ordered-lock 1-meal syntactic CSP process (`CSPProc PhilEvent`). -/
def asymOneMealProc : CSPProc PhilEvent :=
  let phil0 : CSPProc PhilEvent := .pref .pickup_L0 (.pref .pickup_R0 .stop)
  let phil1Asym : CSPProc PhilEvent := .pref .pickup_R1 (.pref .pickup_L1 .stop)
  let fork0 : CSPProc PhilEvent := .extChoice (.pref .pickup_L0 .stop) (.pref .pickup_R1 .stop)
  let fork1 : CSPProc PhilEvent := .extChoice (.pref .pickup_R0 .stop) (.pref .pickup_L1 .stop)
  .par Set.univ (.par ∅ phil0 phil1Asym) (.par ∅ fork0 fork1)

/-- In `symOneMealProc`, the deadlock trace `[pickup_L0, pickup_L1]` leads to total refusal
`Set.univ`, whereas in `asymOneMealProc` that deadlock trace is impossible (`∉ traces`). -/
theorem oneMealProc_sym_deadlock_vs_asym_blocked :
    ([PhilEvent.pickup_L0, PhilEvent.pickup_L1], Set.univ) ∈ failures symOneMealProc ∧
    [PhilEvent.pickup_L0, PhilEvent.pickup_L1] ∉ traces asymOneMealProc := by
  constructor
  · have hP0 : ([PhilEvent.pickup_L0], (Set.univ \ {.pickup_R0} : Set PhilEvent)) ∈
        failures (.pref .pickup_L0 (.pref .pickup_R0 .stop)) :=
      Or.inr ⟨[], rfl, Or.inl ⟨rfl, fun h => h.2 rfl⟩⟩
    have hP1 : ([PhilEvent.pickup_L1], (Set.univ \ {.pickup_R1} : Set PhilEvent)) ∈
        failures (.pref .pickup_L1 (.pref .pickup_R1 .stop)) :=
      Or.inr ⟨[], rfl, Or.inl ⟨rfl, fun h => h.2 rfl⟩⟩
    have hPhils :
        ([PhilEvent.pickup_L0, PhilEvent.pickup_L1],
          (Set.univ \ {.pickup_R0} : Set PhilEvent) ∩ (Set.univ \ {.pickup_R1})) ∈
        failures (.par ∅ (.pref .pickup_L0 (.pref .pickup_R0 .stop))
                         (.pref .pickup_L1 (.pref .pickup_R1 .stop))) :=
      ⟨[.pickup_L0], [.pickup_L1], _, _,
       .left (Set.notMem_empty _) (.right (Set.notMem_empty _) .nil),
       hP0, hP1, (syncRef_empty_sync _ _).symm⟩
    have hF0 : ([PhilEvent.pickup_L0], (Set.univ : Set PhilEvent)) ∈
        failures (.extChoice (.pref .pickup_L0 .stop) (.pref .pickup_R1 .stop)) :=
      Or.inr ⟨by decide, Or.inl (Or.inr ⟨[], rfl, rfl⟩)⟩
    have hF1 : ([PhilEvent.pickup_L1], (Set.univ : Set PhilEvent)) ∈
        failures (.extChoice (.pref .pickup_R0 .stop) (.pref .pickup_L1 .stop)) :=
      Or.inr ⟨by decide, Or.inr (Or.inr ⟨[], rfl, rfl⟩)⟩
    have hForks :
        ([PhilEvent.pickup_L0, PhilEvent.pickup_L1], (Set.univ : Set PhilEvent)) ∈
        failures (.par ∅ (.extChoice (.pref .pickup_L0 .stop) (.pref .pickup_R1 .stop))
                         (.extChoice (.pref .pickup_R0 .stop) (.pref .pickup_L1 .stop))) :=
      ⟨[.pickup_L0], [.pickup_L1], Set.univ, Set.univ,
       .left (Set.notMem_empty _) (.right (Set.notMem_empty _) .nil),
       hF0, hF1, by simp⟩
    refine ⟨[.pickup_L0, .pickup_L1], [.pickup_L0, .pickup_L1], _, Set.univ,
      .sync (Set.mem_univ _) (.sync (Set.mem_univ _) .nil), hPhils, hForks, ?_⟩
    simp
  · intro htr
    rcases htr with ⟨s, hs, _, _, hinter⟩
    cases hinter with
    | sync _ hinter1 =>
        cases hinter1 with
        | sync _ hinter2 =>
            cases hinter2
            rcases hs with ⟨sp0, hsp0, sp1, hsp1, hpinter⟩
            cases hpinter with
            | sync hna _ => exact False.elim hna
            | left _ hpinter1 =>
                cases hpinter1 with
                | sync hna _ => exact False.elim hna
                | left _ hpinter2 =>
                    cases hpinter2
                    rcases hsp0 with hnil | ⟨t, ht, heq⟩
                    · cases hnil
                    · injection heq with _ ht'
                      subst ht'
                      rcases ht with hnil | ⟨_, _, heq2⟩
                      · cases hnil
                      · cases heq2
                | right _ hpinter2 =>
                    cases hpinter2
                    rcases hsp1 with hnil | ⟨_, _, heq⟩
                    · cases hnil
                    · cases heq
            | right _ hpinter1 =>
                rcases hsp1 with hnil | ⟨_, _, heq⟩
                · cases hnil
                · cases heq
        | left hna _ => exact absurd (Set.mem_univ _) hna
        | right hna _ => exact absurd (Set.mem_univ _) hna
    | left hna _ => exact absurd (Set.mem_univ _) hna
    | right hna _ => exact absurd (Set.mem_univ _) hna

/-- **Flagship Theorem 3 (Deadlock Freedom, Deterministic Safety, Strict Trace-vs.-Failures
Separation, & Dining Philosophers Benchmark):**
Unites:
1. Downward preservation of `DeadlockFree` under failures refinement and exact trace-determination
   of failures for deterministic processes;
2. Strict `TraceEquiv ⊋ FailuresEquiv` separation via both `(a → STOP) □ (b → STOP)` vs.
   `(a → STOP) ⊓ (b → STOP)` and `a → STOP` vs. `(a → STOP) ⊓ STOP`;
3. Symmetric Dining Philosophers deadlock (`([pickup_L0, pickup_L1], Set.univ) ∈ failures`) vs.
   Asymmetric Dining Philosophers unconditional deadlock freedom (`DeadlockFree`) with
   kernel-checked `decide` finite-state witnesses. -/
theorem hoare78_flagship_deadlock_and_separation :
    -- 1. Deadlock-freedom refinement preservation & determinism
    ((∀ {E : Type} {M₁ M₂ : StableFailures E},
       DeadlockFree M₁ → StableFailures.FailuresRefines M₁ M₂ → DeadlockFree M₂) ∧
     (∀ {E : Type} {M₁ M₂ : StableFailures E},
       Deterministic M₁ → Deterministic M₂ → StableFailures.TraceEquiv M₁ M₂ →
         StableFailures.FailuresEquiv M₁ M₂)) ∧
    -- 2. Strict Trace-vs.-Failures separation (both □ vs ⊓ and deadlock sensitivity)
    ((∀ {E : Type} {a b : E}, a ≠ b →
       let P_ext : CSPProc E := .extChoice (.pref a .stop) (.pref b .stop)
       let P_int : CSPProc E := .intChoice (.pref a .stop) (.pref b .stop)
       (P_ext ≡_T P_int) ∧ (([], {a}) ∈ failures P_int) ∧ (([], {a}) ∉ failures P_ext) ∧
       ¬ (P_ext ≡_F P_int)) ∧
     (∀ {E : Type} (a : E),
       let P_live : CSPProc E := .pref a .stop
       let P_dead : CSPProc E := .intChoice (.pref a .stop) .stop
       (P_live ≡_T P_dead) ∧ (([], Set.univ) ∈ failures P_dead) ∧
       (([], Set.univ) ∉ failures P_live) ∧ ¬ (P_live ≡_F P_dead))) ∧
    -- 3. Classic Dining Philosophers: Symmetric Deadlock vs. Asymmetric Deadlock-Free
    ((([PhilEvent.pickup_L0, PhilEvent.pickup_L1], Set.univ) ∈ symCollege.toStableFailures.failures ∧
      ¬ DeadlockFree symCollege.toStableFailures) ∧
     DeadlockFree asymCollege.toStableFailures ∧
     (([PhilEvent.pickup_L0, PhilEvent.pickup_L1], Set.univ) ∈ failures symOneMealProc ∧
      [PhilEvent.pickup_L0, PhilEvent.pickup_L1] ∉ traces asymOneMealProc)) :=
  ⟨⟨fun hDF hRef => deadlockFree_of_failuresRefines hDF hRef,
    fun hD1 hD2 hT => deterministic_traceEquiv_implies_failuresEquiv hD1 hD2 hT⟩,
   ⟨fun hne =>
      let h := trace_vs_failures_choice_separation hne
      ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    fun a =>
      let h := trace_vs_failures_deadlock_separation a
      ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩,
   ⟨symCollege_deadlocks, asymCollege_deadlockFree, oneMealProc_sym_deadlock_vs_asym_blocked⟩⟩

end PNP.Hoare78AlgebraicLawsDeadlockTheorem
