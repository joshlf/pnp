/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hoare78CSPSyntaxTraceCore
import Mathlib.Data.Set.Basic
import Mathlib.Order.Basic

/-!
# Brookes–Hoare–Roscoe Stable Failures Semantics & Refinement Congruence

This module formalizes the stable failures semantic model (`failures P`) of Communicating
Sequential Processes introduced by Brookes, Hoare, and Roscoe (1984, *A Theory of Communicating
Sequential Processes*) and Hoare (1985, *Communicating Sequential Processes*), building directly on
C. A. R. Hoare's 1978 landmark (*Communicating sequential processes*, *Communications of the ACM*
**21**(8):666–677, `doi:10.1145/359576.359585`) and the syntax/traces core in
`PNP.Hoare78CSPSyntaxTraceCore`.

## Main Definitions and Results

1. **Synchronization Refusal Combinator (`syncRef A Xp Xq`):**
   - Exact interface refusal rule `syncRef A Xp Xq = (Xp ∩ A) ∪ (Xq ∩ A) ∪ ((Xp ∩ Xq) \ A)`:
     a synchronized event `a ∈ A` is refused when either component refuses it, whereas an
     unsynchronized event `a ∉ A` is refused only when both components refuse it.
   - Algebraic laws (`syncRef_comm`, `syncRef_assoc`, `syncRef_self`, `syncRef_inter_self`).
2. **Brookes–Hoare–Roscoe Stable Failures (`failures P`) & Healthiness (`F1`–`F4`):**
   - Exact compositional semantics for `STOP`, `a → P`, `P □ Q`, `P ⊓ Q`, `P ‖_A Q`, and `P \ H`.
   - Simultaneous proof (`failures_healthy`) establishing domain coherence
     `((s, ∅) ∈ failures P ↔ s ∈ traces P)` together with all four CSP failures healthiness axioms:
     - `F1` (`failures_F1`): `([], ∅) ∈ failures P`,
     - `F2` (`failures_F2`): `(s ++ t, ∅) ∈ failures P → (s, ∅) ∈ failures P`,
     - `F3` (`failures_F3`): refusal subset-closure `(s, Y) ∈ failures P ∧ X ⊆ Y → (s, X) ∈ failures P`,
     - `F4` (`failures_F4`): impossible-event refusal extension
       `(s, X) ∈ failures P ∧ (∀ a ∈ Y, s ++ [a] ∉ traces P) → (s, X ∪ Y) ∈ failures P`.
   - Note that `hide H P` on finite processes is unconditionally divergence-free; its `F1`/`F2`
     proof locates a maximal hidden extension via `traces_length_le_depth` and applies `F4`.
3. **Semantic Domain (`StableFailures E`):**
   - Packages any `(traces, failures)` pair satisfying `T1`, `T2`, `F1`–`F4`, and domain coherence,
     with canonical embedding `CSPProc.toStableFailures`.
4. **Flagship Theorem 1 (`hoare78_flagship_failures_refinement_congruence`):**
   - Defines failures refinement `P ⊑_F Q ↔ failures Q ⊆ failures P` and failures equivalence
     `P ≡_F Q ↔ failures P = failures Q`.
   - Proves `⊑_F` is a preorder strictly finer than `⊑_T` (`failuresRefines_implies_traceRefines`
     and `failuresRefines_strictly_finer_than_traceRefines`).
   - Proves full monotonicity and congruence of ALL CSP operators (`pref`, `extChoice`,
     `intChoice`, `par`, `hide`) under both `⊑_F` and `≡_F`.
-/

namespace PNP.Hoare78FailuresRefinementCore

open PNP.Hoare78CSPSyntaxTraceCore

/-! ## Section 1: Synchronization Refusal Combinator (`syncRef`) -/

/-- Exact Brookes–Hoare–Roscoe refusal synchronization rule over interface alphabet `A`:
an event `a ∈ A` is refused iff either component refuses it; an unsynchronized event `a ∉ A`
is refused iff both components refuse it. -/
def syncRef {E : Type} (A Xp Xq : Set E) : Set E :=
  (Xp ∩ A) ∪ (Xq ∩ A) ∪ ((Xp ∩ Xq) \ A)

/-- Pointwise membership characterization of `syncRef A Xp Xq`. -/
theorem mem_syncRef_iff {E : Type} {A Xp Xq : Set E} {a : E} :
    a ∈ syncRef A Xp Xq ↔
      (a ∈ A ∧ (a ∈ Xp ∨ a ∈ Xq)) ∨ (a ∉ A ∧ a ∈ Xp ∧ a ∈ Xq) := by
  unfold syncRef
  by_cases ha : a ∈ A <;> simp [ha, and_or_left]

/-- `syncRef A` is commutative. -/
theorem syncRef_comm {E : Type} (A Xp Xq : Set E) :
    syncRef A Xp Xq = syncRef A Xq Xp := by
  ext a
  simp only [mem_syncRef_iff]
  tauto

/-- `syncRef A` is associative for a fixed synchronization alphabet `A`. -/
theorem syncRef_assoc {E : Type} (A Xp Xq Xr : Set E) :
    syncRef A (syncRef A Xp Xq) Xr = syncRef A Xp (syncRef A Xq Xr) := by
  ext a
  simp only [mem_syncRef_iff]
  by_cases ha : a ∈ A <;> simp [ha] <;> tauto

/-- `syncRef A` is idempotent. -/
@[simp] theorem syncRef_self {E : Type} (A X : Set E) :
    syncRef A X X = X := by
  ext a
  simp only [mem_syncRef_iff]
  by_cases ha : a ∈ A <;> simp [ha]

/-- `syncRef` with empty refusal sets yields the empty refusal set. -/
@[simp] theorem syncRef_empty_empty {E : Type} (A : Set E) :
    syncRef A ∅ ∅ = ∅ :=
  syncRef_self A ∅

/-- Under pure interleaving (`A = ∅`), `syncRef` reduces to intersection `Xp ∩ Xq`. -/
@[simp] theorem syncRef_empty_sync {E : Type} (Xp Xq : Set E) :
    syncRef (∅ : Set E) Xp Xq = Xp ∩ Xq := by
  ext a
  simp [mem_syncRef_iff]

/-- Under full synchronization (`A = Set.univ`), `syncRef` reduces to union `Xp ∪ Xq`. -/
@[simp] theorem syncRef_univ_sync {E : Type} (Xp Xq : Set E) :
    syncRef (Set.univ : Set E) Xp Xq = Xp ∪ Xq := by
  ext a
  simp [mem_syncRef_iff]

/-- `syncRef A` is monotone in both refusal-set arguments. -/
theorem syncRef_mono {E : Type} {A Xp₁ Xp₂ Xq₁ Xq₂ : Set E}
    (hP : Xp₁ ⊆ Xp₂) (hQ : Xq₁ ⊆ Xq₂) :
    syncRef A Xp₁ Xq₁ ⊆ syncRef A Xp₂ Xq₂ := by
  intro a ha
  rw [mem_syncRef_iff] at ha ⊢
  rcases ha with ⟨haA, h1 | h2⟩ | ⟨hnaA, h1, h2⟩
  · exact Or.inl ⟨haA, Or.inl (hP h1)⟩
  · exact Or.inl ⟨haA, Or.inr (hQ h2)⟩
  · exact Or.inr ⟨hnaA, hP h1, hQ h2⟩

/-- Restricting component refusals `Xp, Xq` to any subset `X ⊆ syncRef A Xp Xq` recovers `X`
exactly via `syncRef A (Xp ∩ X) (Xq ∩ X)`. -/
theorem syncRef_inter_self {E : Type} {A Xp Xq X : Set E} (hX : X ⊆ syncRef A Xp Xq) :
    X = syncRef A (Xp ∩ X) (Xq ∩ X) := by
  ext a
  constructor
  · intro haX
    have hmem := (mem_syncRef_iff.mp (hX haX))
    rw [mem_syncRef_iff]
    rcases hmem with ⟨haA, h1 | h2⟩ | ⟨hnaA, h1, h2⟩
    · exact Or.inl ⟨haA, Or.inl ⟨h1, haX⟩⟩
    · exact Or.inl ⟨haA, Or.inr ⟨h2, haX⟩⟩
    · exact Or.inr ⟨hnaA, ⟨h1, haX⟩, ⟨h2, haX⟩⟩
  · intro ha
    rw [mem_syncRef_iff] at ha
    rcases ha with ⟨_, ⟨_, haX⟩ | ⟨_, haX⟩⟩ | ⟨_, ⟨_, haX⟩, _⟩ <;> exact haX

/-- Subset characterization of `X ⊆ syncRef A Xp Xq`. -/
theorem subset_syncRef_iff {E : Type} {A Xp Xq X : Set E} :
    X ⊆ syncRef A Xp Xq ↔ (X ∩ A ⊆ Xp ∪ Xq) ∧ (X \ A ⊆ Xp ∩ Xq) := by
  constructor
  · intro h
    refine ⟨fun a ⟨haX, haA⟩ => ?_, fun a ⟨haX, hnaA⟩ => ?_⟩
    · rcases mem_syncRef_iff.mp (h haX) with ⟨_, hmem⟩ | ⟨hnaA, _⟩
      · exact hmem
      · exact absurd haA hnaA
    · rcases mem_syncRef_iff.mp (h haX) with ⟨haA, _⟩ | ⟨_, h1, h2⟩
      · exact absurd haA hnaA
      · exact ⟨h1, h2⟩
  · rintro ⟨hA, hnotA⟩ a haX
    rw [mem_syncRef_iff]
    by_cases haA : a ∈ A
    · exact Or.inl ⟨haA, hA ⟨haX, haA⟩⟩
    · rcases hnotA ⟨haX, haA⟩ with ⟨h1, h2⟩
      exact Or.inr ⟨haA, h1, h2⟩

/-! ## Section 2: Brookes–Hoare–Roscoe Stable Failures Semantics (`failures`) -/

/-- The Brookes–Hoare–Roscoe stable failures semantics `failures P : Set (List E × Set E)`:
`(s, X) ∈ failures P` means that after engaging in trace `s`, process `P` can reach a stable state
refusing every event in `X`. -/
def failures {E : Type} : CSPProc E → Set (List E × Set E)
  | .stop => { p | p.1 = [] }
  | .pref a P =>
      { p | (p.1 = [] ∧ a ∉ p.2) ∨ ∃ s', p.1 = a :: s' ∧ (s', p.2) ∈ failures P }
  | .extChoice P Q =>
      { p | (p.1 = [] ∧ ([], p.2) ∈ failures P ∧ ([], p.2) ∈ failures Q) ∨
            (p.1 ≠ [] ∧ ((p.1, p.2) ∈ failures P ∨ (p.1, p.2) ∈ failures Q)) }
  | .intChoice P Q => failures P ∪ failures Q
  | .par A P Q =>
      { p | ∃ s t Xp Xq,
          SyncInterleave A s t p.1 ∧
          (s, Xp) ∈ failures P ∧
          (t, Xq) ∈ failures Q ∧
          p.2 = syncRef A Xp Xq }
  | .hide H P =>
      { p | ∃ s, HideTrace H s p.1 ∧ (s, p.2 ∪ H) ∈ failures P }

/-- Failures characterization of `STOP`: refuses any `X` on `[]` and performs no other trace. -/
@[simp] theorem mem_failures_stop {E : Type} {s : List E} {X : Set E} :
    (s, X) ∈ failures (.stop : CSPProc E) ↔ s = [] := Iff.rfl

/-- Failures characterization of event prefix `a → P`. -/
@[simp] theorem mem_failures_pref {E : Type} {a : E} {P : CSPProc E} {s : List E} {X : Set E} :
    (s, X) ∈ failures (.pref a P) ↔
      (s = [] ∧ a ∉ X) ∨ ∃ s', s = a :: s' ∧ (s', X) ∈ failures P := Iff.rfl

/-- Failures characterization of external choice `P □ Q`: on `[]`, both branches must refuse `X`;
after any non-empty trace, either branch suffices. -/
@[simp] theorem mem_failures_extChoice {E : Type} {P Q : CSPProc E} {s : List E} {X : Set E} :
    (s, X) ∈ failures (.extChoice P Q) ↔
      (s = [] ∧ ([], X) ∈ failures P ∧ ([], X) ∈ failures Q) ∨
      (s ≠ [] ∧ ((s, X) ∈ failures P ∨ (s, X) ∈ failures Q)) := Iff.rfl

/-- Failures characterization of internal choice `P ⊓ Q`: refuses `X` if either branch does. -/
@[simp] theorem mem_failures_intChoice {E : Type} {P Q : CSPProc E} {s : List E} {X : Set E} :
    (s, X) ∈ failures (.intChoice P Q) ↔ (s, X) ∈ failures P ∨ (s, X) ∈ failures Q := Iff.rfl

/-- Failures characterization of interface parallel composition `P ‖_A Q`. -/
@[simp] theorem mem_failures_par {E : Type} {A : Set E} {P Q : CSPProc E}
    {u : List E} {X : Set E} :
    (u, X) ∈ failures (.par A P Q) ↔
      ∃ s t Xp Xq,
        SyncInterleave A s t u ∧
        (s, Xp) ∈ failures P ∧
        (t, Xq) ∈ failures Q ∧
        X = syncRef A Xp Xq := Iff.rfl

/-- Failures characterization of finite-process event hiding `P \ H`. -/
@[simp] theorem mem_failures_hide {E : Type} {H : Set E} {P : CSPProc E}
    {u : List E} {X : Set E} :
    (u, X) ∈ failures (.hide H P) ↔
      ∃ s, HideTrace H s u ∧ (s, X ∪ H) ∈ failures P := Iff.rfl

/-! ## Section 3: CSP Failures Healthiness Axioms (`F1`–`F4`) & Domain Coherence -/

private theorem exists_maximal_of_bdd {Q : ℕ → Prop} (B : ℕ)
    (h0 : Q 0) (hbdd : ∀ k, Q k → k ≤ B) :
    ∃ m, Q m ∧ ∀ k, m < k → ¬ Q k := by
  suffices h : ∀ d m, B - m ≤ d → Q m → ∃ m', Q m' ∧ ∀ k, m' < k → ¬ Q k from
    h B 0 (by omega) h0
  intro d
  induction d with
  | zero =>
      intro m hdm hm
      refine ⟨m, hm, fun k hlt hk => ?_⟩
      have := hbdd k hk
      omega
  | succ d ih =>
      intro m hdm hm
      by_cases hex : ∃ k, m < k ∧ Q k
      · rcases hex with ⟨k, hmk, hk⟩
        exact ih k (by omega) hk
      · exact ⟨m, hm, fun k hlt hk => hex ⟨k, hlt, hk⟩⟩

/-- Simultaneous structural proof of domain coherence (`(s, ∅) ∈ failures P ↔ s ∈ traces P`),
refusal subset-closure (`F3`), and impossible-event refusal extension (`F4`) for every finite
CSP process `P`. -/
theorem failures_healthy {E : Type} (P : CSPProc E) :
    (∀ s, (s, ∅) ∈ failures P ↔ s ∈ traces P) ∧
    (∀ s X Y, (s, Y) ∈ failures P → X ⊆ Y → (s, X) ∈ failures P) ∧
    (∀ s X Y, (s, X) ∈ failures P →
      (∀ a ∈ Y, s ++ [a] ∉ traces P) → (s, X ∪ Y) ∈ failures P) := by
  induction P with
  | stop =>
      refine ⟨fun s => Iff.rfl, fun _ _ _ h _ => h, fun _ _ _ h _ => h⟩
  | pref a P ih =>
      rcases ih with ⟨ihDom, ihF3, ihF4⟩
      refine ⟨?_, ?_, ?_⟩
      · intro s
        simp only [mem_failures_pref, mem_traces_pref, Set.notMem_empty, not_false_eq_true,
          and_true]
        constructor
        · rintro (rfl | ⟨s', rfl, hs'⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨s', (ihDom s').mp hs', rfl⟩
        · rintro (rfl | ⟨s', hs', rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨s', rfl, (ihDom s').mpr hs'⟩
      · intro s X Y h hXY
        rcases h with ⟨rfl, haY⟩ | ⟨s', rfl, hs'⟩
        · exact Or.inl ⟨rfl, fun haX => haY (hXY haX)⟩
        · exact Or.inr ⟨s', rfl, ihF3 s' X Y hs' hXY⟩
      · intro s X Y h hno
        rcases h with ⟨rfl, haX⟩ | ⟨s', rfl, hs'⟩
        · refine Or.inl ⟨rfl, ?_⟩
          rintro (h1 | h2)
          · exact haX h1
          · exact hno a h2 (Or.inr ⟨[], traces_T1 P, rfl⟩)
        · refine Or.inr ⟨s', rfl, ihF4 s' X Y hs' ?_⟩
          intro b hbY htr
          exact hno b hbY (Or.inr ⟨s' ++ [b], htr, rfl⟩)
  | extChoice P Q ihP ihQ =>
      rcases ihP with ⟨ihDomP, ihF3P, ihF4P⟩
      rcases ihQ with ⟨ihDomQ, ihF3Q, ihF4Q⟩
      refine ⟨?_, ?_, ?_⟩
      · intro s
        by_cases hs : s = []
        · subst hs
          simp only [mem_failures_extChoice, mem_traces_extChoice, ne_eq, not_true_eq_false,
            false_and, or_false, true_and, ihDomP, ihDomQ]
          exact ⟨fun h => Or.inl h.1, fun _ => ⟨traces_T1 P, traces_T1 Q⟩⟩
        · simp only [mem_failures_extChoice, mem_traces_extChoice, hs, false_and, false_or,
            ne_eq, not_false_eq_true, true_and, ihDomP, ihDomQ]
      · intro s X Y h hXY
        rcases h with ⟨rfl, hP, hQ⟩ | ⟨hne, hP | hQ⟩
        · exact Or.inl ⟨rfl, ihF3P [] X Y hP hXY, ihF3Q [] X Y hQ hXY⟩
        · exact Or.inr ⟨hne, Or.inl (ihF3P s X Y hP hXY)⟩
        · exact Or.inr ⟨hne, Or.inr (ihF3Q s X Y hQ hXY)⟩
      · intro s X Y h hno
        have hnoP : ∀ a ∈ Y, s ++ [a] ∉ traces P := fun a ha htr => hno a ha (Or.inl htr)
        have hnoQ : ∀ a ∈ Y, s ++ [a] ∉ traces Q := fun a ha htr => hno a ha (Or.inr htr)
        rcases h with ⟨rfl, hP, hQ⟩ | ⟨hne, hP | hQ⟩
        · exact Or.inl ⟨rfl, ihF4P [] X Y hP hnoP, ihF4Q [] X Y hQ hnoQ⟩
        · exact Or.inr ⟨hne, Or.inl (ihF4P s X Y hP hnoP)⟩
        · exact Or.inr ⟨hne, Or.inr (ihF4Q s X Y hQ hnoQ)⟩
  | intChoice P Q ihP ihQ =>
      rcases ihP with ⟨ihDomP, ihF3P, ihF4P⟩
      rcases ihQ with ⟨ihDomQ, ihF3Q, ihF4Q⟩
      refine ⟨?_, ?_, ?_⟩
      · intro s
        simp only [mem_failures_intChoice, mem_traces_intChoice, ihDomP, ihDomQ]
      · intro s X Y h hXY
        rcases h with hP | hQ
        · exact Or.inl (ihF3P s X Y hP hXY)
        · exact Or.inr (ihF3Q s X Y hQ hXY)
      · intro s X Y h hno
        rcases h with hP | hQ
        · exact Or.inl (ihF4P s X Y hP fun a ha htr => hno a ha (Or.inl htr))
        · exact Or.inr (ihF4Q s X Y hQ fun a ha htr => hno a ha (Or.inr htr))
  | par A P Q ihP ihQ =>
      rcases ihP with ⟨ihDomP, ihF3P, ihF4P⟩
      rcases ihQ with ⟨ihDomQ, ihF3Q, ihF4Q⟩
      refine ⟨?_, ?_, ?_⟩
      · intro u
        constructor
        · rintro ⟨s, t, Xp, Xq, hinter, hP, hQ, _⟩
          have hs : s ∈ traces P := (ihDomP s).mp (ihF3P s ∅ Xp hP (Set.empty_subset _))
          have ht : t ∈ traces Q := (ihDomQ t).mp (ihF3Q t ∅ Xq hQ (Set.empty_subset _))
          exact ⟨s, hs, t, ht, hinter⟩
        · rintro ⟨s, hs, t, ht, hinter⟩
          exact ⟨s, t, ∅, ∅, hinter, (ihDomP s).mpr hs, (ihDomQ t).mpr ht,
            (syncRef_empty_empty A).symm⟩
      · intro u X Y h hXY
        rcases h with ⟨s, t, Yp, Yq, hinter, hP, hQ, rfl⟩
        exact ⟨s, t, Yp ∩ X, Yq ∩ X, hinter,
          ihF3P s (Yp ∩ X) Yp hP Set.inter_subset_left,
          ihF3Q t (Yq ∩ X) Yq hQ Set.inter_subset_left,
          syncRef_inter_self hXY⟩
      · intro u X Y h hno
        rcases h with ⟨s, t, Xp, Xq, hinter, hP, hQ, rfl⟩
        have hs : s ∈ traces P := (ihDomP s).mp (ihF3P s ∅ Xp hP (Set.empty_subset _))
        have ht : t ∈ traces Q := (ihDomQ t).mp (ihF3Q t ∅ Xq hQ (Set.empty_subset _))
        let Yp : Set E := (Y \ A) ∪ { a | a ∈ Y ∧ a ∈ A ∧ s ++ [a] ∉ traces P }
        let Yq : Set E := (Y \ A) ∪ { a | a ∈ Y ∧ a ∈ A ∧ t ++ [a] ∉ traces Q }
        have hYp : ∀ a ∈ Yp, s ++ [a] ∉ traces P := by
          rintro a (⟨haY, hnaA⟩ | ⟨_, _, hnoP⟩) htr
          · exact hno a haY ⟨s ++ [a], htr, t, ht, hinter.snoc_left hnaA⟩
          · exact hnoP htr
        have hYq : ∀ a ∈ Yq, t ++ [a] ∉ traces Q := by
          rintro a (⟨haY, hnaA⟩ | ⟨_, _, hnoQ⟩) htr
          · exact hno a haY ⟨s, hs, t ++ [a], htr, hinter.snoc_right hnaA⟩
          · exact hnoQ htr
        refine ⟨s, t, Xp ∪ Yp, Xq ∪ Yq, hinter, ihF4P s Xp Yp hP hYp, ihF4Q t Xq Yq hQ hYq, ?_⟩
        ext a
        simp only [Set.mem_union, mem_syncRef_iff, Yp, Yq, Set.mem_sdiff, Set.mem_ofPred_eq]
        by_cases haA : a ∈ A
        · simp only [haA, not_true_eq_false, false_and, or_false, true_and, and_false, false_or]
          constructor
          · rintro ((h1 | h2) | haY)
            · exact Or.inl (Or.inl h1)
            · exact Or.inr (Or.inl h2)
            · by_cases hsp : s ++ [a] ∈ traces P
              · refine Or.inr (Or.inr ⟨haY, fun htq => ?_⟩)
                exact hno a haY ⟨s ++ [a], hsp, t ++ [a], htq, hinter.snoc_sync haA⟩
              · exact Or.inl (Or.inr ⟨haY, hsp⟩)
          · rintro ((h1 | ⟨haY, _⟩) | (h2 | ⟨haY, _⟩))
            · exact Or.inl (Or.inl h1)
            · exact Or.inr haY
            · exact Or.inl (Or.inr h2)
            · exact Or.inr haY
        · simp only [haA, false_and, false_or, not_false_eq_true, true_and, and_true]
          tauto
  | hide H P ih =>
      rcases ih with ⟨ihDom, ihF3, ihF4⟩
      refine ⟨?_, ?_, ?_⟩
      · intro u
        constructor
        · rintro ⟨s, hhide, hP⟩
          have hs : s ∈ traces P := (ihDom s).mp (ihF3 s ∅ (∅ ∪ H) hP (Set.empty_subset _))
          exact ⟨s, hs, hhide⟩
        · rintro ⟨s₀, hs₀, hhide₀⟩
          let Q : ℕ → Prop := fun k =>
            ∃ w : List E, w.length = k ∧ s₀ ++ w ∈ traces P ∧ ∀ a ∈ w, a ∈ H
          have hQ0 : Q 0 := ⟨[], rfl, by simpa using hs₀, fun _ ha => by cases ha⟩
          have hQbdd : ∀ k, Q k → k ≤ P.depth := by
            rintro k ⟨w, rfl, htr, _⟩
            have hle := traces_length_le_depth P htr
            simp only [List.length_append] at hle
            omega
          rcases exists_maximal_of_bdd P.depth hQ0 hQbdd with ⟨m, ⟨w, hlen, htr, hall⟩, hmax⟩
          have hnoH : ∀ a ∈ H, (s₀ ++ w) ++ [a] ∉ traces P := by
            intro a haH htr'
            refine hmax (m + 1) (Nat.lt_succ_self m) ⟨w ++ [a], by simp [hlen], ?_, ?_⟩
            · simpa [List.append_assoc] using htr'
            · intro b hb
              rcases List.mem_append.mp hb with hb1 | hb2
              · exact hall b hb1
              · simp only [List.mem_singleton] at hb2
                exact hb2 ▸ haH
          have hfail : (s₀ ++ w, ∅ ∪ H) ∈ failures P :=
            ihF4 (s₀ ++ w) ∅ H ((ihDom (s₀ ++ w)).mpr htr) hnoH
          exact ⟨s₀ ++ w, hhide₀.append_all_mem hall, hfail⟩
      · intro u X Y h hXY
        rcases h with ⟨s, hhide, hP⟩
        exact ⟨s, hhide, ihF3 s (X ∪ H) (Y ∪ H) hP (Set.union_subset_union_left H hXY)⟩
      · intro u X Y h hno
        rcases h with ⟨s, hhide, hP⟩
        have hnoYH : ∀ a ∈ Y \ H, s ++ [a] ∉ traces P := by
          rintro a ⟨haY, hnaH⟩ htr
          exact hno a haY ⟨s ++ [a], htr, hhide.snoc_keep hnaH⟩
        have hfail := ihF4 s (X ∪ H) (Y \ H) hP hnoYH
        have heq : (X ∪ H) ∪ (Y \ H) = (X ∪ Y) ∪ H := by
          ext a
          by_cases ha : a ∈ H <;> simp [ha]
        exact ⟨s, hhide, heq ▸ hfail⟩

/-- **Trace–Failure Domain Coherence:** A trace `s` belongs to `traces P` iff `(s, ∅) ∈ failures P`. -/
theorem failures_empty_iff_mem_traces {E : Type} (P : CSPProc E) (s : List E) :
    (s, ∅) ∈ failures P ↔ s ∈ traces P :=
  (failures_healthy P).1 s

/-- **CSP Failures Healthiness Axiom `F1`:** Every process admits the initial empty-refusal pair
`([], ∅)`. -/
theorem failures_F1 {E : Type} (P : CSPProc E) : ([], ∅) ∈ failures P :=
  (failures_empty_iff_mem_traces P []).mpr (traces_T1 P)

/-- **CSP Failures Healthiness Axiom `F2` (Trace Prefix Closure):** If `(s ++ t, ∅)` is a failure
of `P`, then `(s, ∅)` is also a failure of `P`. -/
theorem failures_F2 {E : Type} (P : CSPProc E) {s t : List E}
    (h : (s ++ t, ∅) ∈ failures P) : (s, ∅) ∈ failures P :=
  (failures_empty_iff_mem_traces P s).mpr
    (traces_T2 P ((failures_empty_iff_mem_traces P (s ++ t)).mp h))

/-- **CSP Failures Healthiness Axiom `F3` (Refusal Subset Closure):** Refusals are closed downward
under subset inclusion. -/
theorem failures_F3 {E : Type} (P : CSPProc E) {s : List E} {X Y : Set E}
    (h : (s, Y) ∈ failures P) (hXY : X ⊆ Y) : (s, X) ∈ failures P :=
  (failures_healthy P).2.1 s X Y h hXY

/-- **CSP Failures Healthiness Axiom `F4` (Impossible-Event Extension):** Any refusal set `X` after
trace `s` may be extended by any set `Y` of events impossible for `P` after `s`. -/
theorem failures_F4 {E : Type} (P : CSPProc E) {s : List E} {X Y : Set E}
    (h : (s, X) ∈ failures P) (hno : ∀ a ∈ Y, s ++ [a] ∉ traces P) :
    (s, X ∪ Y) ∈ failures P :=
  (failures_healthy P).2.2 s X Y h hno

/-- Every failure `(s, X) ∈ failures P` projects to a valid trace `s ∈ traces P`. -/
theorem mem_traces_of_mem_failures {E : Type} (P : CSPProc E) {s : List E} {X : Set E}
    (h : (s, X) ∈ failures P) : s ∈ traces P :=
  (failures_empty_iff_mem_traces P s).mp (failures_F3 P h (Set.empty_subset X))

/-- General prefix closure of failures: `(s ++ t, X) ∈ failures P → (s, ∅) ∈ failures P`. -/
theorem failures_prefix_closed {E : Type} (P : CSPProc E) {s t : List E} {X : Set E}
    (h : (s ++ t, X) ∈ failures P) : (s, ∅) ∈ failures P :=
  failures_F2 P (failures_F3 P h (Set.empty_subset X))

/-- Equivalent subset-based characterization of failures for interface parallel composition `P ‖_A Q`:
`X` is refused iff component refusals `Xp, Xq` satisfy `X ∩ A ⊆ Xp ∪ Xq` and `X \ A ⊆ Xp ∩ Xq`. -/
theorem mem_failures_par_subset_iff {E : Type} {A : Set E} {P Q : CSPProc E}
    {u : List E} {X : Set E} :
    (u, X) ∈ failures (.par A P Q) ↔
      ∃ s t Xp Xq,
        SyncInterleave A s t u ∧
        (s, Xp) ∈ failures P ∧
        (t, Xq) ∈ failures Q ∧
        (X ∩ A ⊆ Xp ∪ Xq) ∧
        (X \ A ⊆ Xp ∩ Xq) := by
  constructor
  · rintro ⟨s, t, Xp, Xq, hinter, hP, hQ, rfl⟩
    rcases subset_syncRef_iff.mp (Set.Subset.refl _) with ⟨hA, hnotA⟩
    exact ⟨s, t, Xp, Xq, hinter, hP, hQ, hA, hnotA⟩
  · rintro ⟨s, t, Xp, Xq, hinter, hP, hQ, hA, hnotA⟩
    have hsub : X ⊆ syncRef A Xp Xq := subset_syncRef_iff.mpr ⟨hA, hnotA⟩
    exact ⟨s, t, Xp ∩ X, Xq ∩ X, hinter,
      failures_F3 P hP Set.inter_subset_left,
      failures_F3 Q hQ Set.inter_subset_left,
      syncRef_inter_self hsub⟩

/-! ## Section 4: Semantic Domain `StableFailures E` -/

/-- A Brookes–Hoare–Roscoe stable failures semantic object over event alphabet `E`:
a pair `(traces, failures)` satisfying `T1`, `T2`, `F1`–`F4`, and trace–failure domain coherence.
Both finite syntactic processes (`CSPProc E`) and cyclic finite-state CSP transition systems embed
into `StableFailures E`. -/
structure StableFailures (E : Type) : Type where
  -- Observable trace set.
  traces : Set (List E)
  -- Stable failures set `(s, X)`.
  failures : Set (List E × Set E)
  -- Trace axiom `T1`: empty trace membership.
  T1 : [] ∈ traces
  -- Trace axiom `T2`: prefix closure.
  T2 : ∀ {s t : List E}, s ++ t ∈ traces → s ∈ traces
  -- Failures axiom `F1`: initial empty refusal.
  F1 : ([], ∅) ∈ failures
  -- Failures axiom `F2`: trace prefix closure of empty refusals.
  F2 : ∀ {s t : List E}, (s ++ t, ∅) ∈ failures → (s, ∅) ∈ failures
  -- Failures axiom `F3`: downward closure of refusal sets.
  F3 : ∀ {s : List E} {X Y : Set E}, (s, Y) ∈ failures → X ⊆ Y → (s, X) ∈ failures
  -- Failures axiom `F4`: impossible-event refusal extension.
  F4 : ∀ {s : List E} {X Y : Set E}, (s, X) ∈ failures →
      (∀ a ∈ Y, s ++ [a] ∉ traces) → (s, X ∪ Y) ∈ failures
  -- Domain coherence between empty-refusal failures and traces.
  dom_eq : ∀ s : List E, (s, ∅) ∈ failures ↔ s ∈ traces

namespace StableFailures

/-- Semantic trace refinement between two `StableFailures` models (`M₂.traces ⊆ M₁.traces`). -/
def TraceRefines {E : Type} (M₁ M₂ : StableFailures E) : Prop :=
  M₂.traces ⊆ M₁.traces

/-- Semantic trace equivalence between two `StableFailures` models. -/
def TraceEquiv {E : Type} (M₁ M₂ : StableFailures E) : Prop :=
  M₁.traces = M₂.traces

/-- Semantic failures refinement between two `StableFailures` models
(`M₂.failures ⊆ M₁.failures`). -/
def FailuresRefines {E : Type} (M₁ M₂ : StableFailures E) : Prop :=
  M₂.failures ⊆ M₁.failures

/-- Semantic failures equivalence between two `StableFailures` models. -/
def FailuresEquiv {E : Type} (M₁ M₂ : StableFailures E) : Prop :=
  M₁.failures = M₂.failures

/-- Semantic failures refinement implies semantic trace refinement. -/
theorem failuresRefines_implies_traceRefines {E : Type} {M₁ M₂ : StableFailures E}
    (h : FailuresRefines M₁ M₂) : TraceRefines M₁ M₂ := by
  intro s hs
  exact (M₁.dom_eq s).mp (h ((M₂.dom_eq s).mpr hs))

/-- Semantic failures equivalence implies semantic trace equivalence. -/
theorem failuresEquiv_implies_traceEquiv {E : Type} {M₁ M₂ : StableFailures E}
    (h : FailuresEquiv M₁ M₂) : TraceEquiv M₁ M₂ := by
  ext s
  rw [← M₁.dom_eq s, ← M₂.dom_eq s, h]

/-- Every failure pair `(s, X)` of a `StableFailures` model projects to a valid trace `s`. -/
theorem mem_traces_of_mem_failures {E : Type} (M : StableFailures E) {s : List E} {X : Set E}
    (h : (s, X) ∈ M.failures) : s ∈ M.traces :=
  (M.dom_eq s).mp (M.F3 h (Set.empty_subset X))

end StableFailures

/-- Canonical embedding of a finite syntactic process `P : CSPProc E` into `StableFailures E`. -/
def CSPProc.toStableFailures {E : Type} (P : CSPProc E) : StableFailures E where
  traces := traces P
  failures := failures P
  T1 := traces_T1 P
  T2 := traces_T2 P
  F1 := failures_F1 P
  F2 := failures_F2 P
  F3 := failures_F3 P
  F4 := failures_F4 P
  dom_eq := failures_empty_iff_mem_traces P

/-! ## Section 5: Flagship Theorem 1 — Failures Refinement (`⊑_F`), Strictness, & Congruence -/

/-- **CSP Failures Refinement (`P ⊑_F Q`):** `Q` failures-refines `P` iff every failure of `Q`
is already a failure of `P` (`failures Q ⊆ failures P`). -/
def FailuresRefines {E : Type} (P Q : CSPProc E) : Prop :=
  failures Q ⊆ failures P

/-- **CSP Failures Equivalence (`P ≡_F Q`):** `P` and `Q` have identical failure sets. -/
def FailuresEquiv {E : Type} (P Q : CSPProc E) : Prop :=
  failures P = failures Q

-- Scoped infix notation for failures refinement.
scoped infix:50 " ⊑_F " => FailuresRefines

-- Scoped infix notation for failures equivalence.
scoped infix:50 " ≡_F " => FailuresEquiv

/-- Failures refinement is reflexive. -/
theorem failuresRefines_refl {E : Type} (P : CSPProc E) : P ⊑_F P :=
  Set.Subset.refl _

/-- Failures refinement is transitive. -/
theorem failuresRefines_trans {E : Type} {P Q R : CSPProc E}
    (hPQ : P ⊑_F Q) (hQR : Q ⊑_F R) : P ⊑_F R :=
  Set.Subset.trans hQR hPQ

/-- Failures equivalence is reflexive. -/
theorem failuresEquiv_refl {E : Type} (P : CSPProc E) : P ≡_F P := rfl

/-- Failures equivalence is symmetric. -/
theorem failuresEquiv_symm {E : Type} {P Q : CSPProc E} (h : P ≡_F Q) : Q ≡_F P := h.symm

/-- Failures equivalence is transitive. -/
theorem failuresEquiv_trans {E : Type} {P Q R : CSPProc E}
    (hPQ : P ≡_F Q) (hQR : Q ≡_F R) : P ≡_F R := hPQ.trans hQR

/-- Failures equivalence coincides with mutual failures refinement. -/
theorem failuresEquiv_iff_refines_both {E : Type} {P Q : CSPProc E} :
    P ≡_F Q ↔ (P ⊑_F Q ∧ Q ⊑_F P) :=
  ⟨fun h => ⟨by simp [FailuresRefines, FailuresEquiv] at h ⊢; rw [h],
             by simp [FailuresRefines, FailuresEquiv] at h ⊢; rw [h]⟩,
   fun ⟨h1, h2⟩ => Set.Subset.antisymm h2 h1⟩

/-- **Failures Refinement Implies Trace Refinement (`P ⊑_F Q → P ⊑_T Q`).** -/
theorem failuresRefines_implies_traceRefines {E : Type} {P Q : CSPProc E} (h : P ⊑_F Q) :
    P ⊑_T Q := by
  intro s hs
  exact (failures_empty_iff_mem_traces P s).mp (h ((failures_empty_iff_mem_traces Q s).mpr hs))

/-- Failures equivalence implies trace equivalence (`P ≡_F Q → P ≡_T Q`). -/
theorem failuresEquiv_implies_traceEquiv {E : Type} {P Q : CSPProc E} (h : P ≡_F Q) :
    P ≡_T Q := by
  rw [traceEquiv_iff_refines_both]
  rw [failuresEquiv_iff_refines_both] at h
  exact ⟨failuresRefines_implies_traceRefines h.1, failuresRefines_implies_traceRefines h.2⟩

/-- **Strictness of Failures Refinement Over Trace Refinement:**
External choice `(true → STOP) □ (false → STOP)` and internal choice `(true → STOP) ⊓ (false → STOP)`
are mutually trace-equivalent (`⊑_T` both ways), yet external choice is NOT failures-refined by
internal choice (`([], {true})` is refused by `⊓` but not by `□`). -/
theorem failuresRefines_strictly_finer_than_traceRefines :
    ∃ P Q : CSPProc Bool, (P ⊑_T Q) ∧ (Q ⊑_T P) ∧ ¬ (P ⊑_F Q) := by
  refine ⟨.extChoice (.pref true .stop) (.pref false .stop),
          .intChoice (.pref true .stop) (.pref false .stop),
          traceRefines_refl _, traceRefines_refl _, ?_⟩
  intro hF
  have hmemQ : ([], ({true} : Set Bool)) ∈
      failures (.intChoice (.pref true .stop) (.pref false .stop)) := by
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    intro h
    cases h
  have hmemP := hF hmemQ
  rcases hmemP with ⟨_, hleft, _⟩ | ⟨hne, _⟩
  · rcases hleft with ⟨_, hnt⟩ | ⟨s', hnil, _⟩
    · exact hnt rfl
    · cases hnil
  · exact hne rfl

/-- Prefix `a → ·` is monotone under failures refinement. -/
theorem failuresRefines_pref {E : Type} (a : E) {P₁ P₂ : CSPProc E} (h : P₁ ⊑_F P₂) :
    .pref a P₁ ⊑_F .pref a P₂ := by
  rintro ⟨s, X⟩ hp
  rcases hp with ⟨rfl, haX⟩ | ⟨s', rfl, hs'⟩
  · exact Or.inl ⟨rfl, haX⟩
  · exact Or.inr ⟨s', rfl, h hs'⟩

/-- External choice `□` is monotone under failures refinement in both arguments. -/
theorem failuresRefines_extChoice {E : Type} {P₁ P₂ Q₁ Q₂ : CSPProc E}
    (hP : P₁ ⊑_F P₂) (hQ : Q₁ ⊑_F Q₂) :
    .extChoice P₁ Q₁ ⊑_F .extChoice P₂ Q₂ := by
  rintro ⟨s, X⟩ hp
  rcases hp with ⟨rfl, h1, h2⟩ | ⟨hne, h1 | h2⟩
  · exact Or.inl ⟨rfl, hP h1, hQ h2⟩
  · exact Or.inr ⟨hne, Or.inl (hP h1)⟩
  · exact Or.inr ⟨hne, Or.inr (hQ h2)⟩

/-- Internal choice `⊓` is monotone under failures refinement in both arguments. -/
theorem failuresRefines_intChoice {E : Type} {P₁ P₂ Q₁ Q₂ : CSPProc E}
    (hP : P₁ ⊑_F P₂) (hQ : Q₁ ⊑_F Q₂) :
    .intChoice P₁ Q₁ ⊑_F .intChoice P₂ Q₂ := by
  rintro ⟨s, X⟩ (h1 | h2)
  · exact Or.inl (hP h1)
  · exact Or.inr (hQ h2)

/-- Interface parallel composition `‖_A` is monotone under failures refinement in both arguments. -/
theorem failuresRefines_par {E : Type} (A : Set E) {P₁ P₂ Q₁ Q₂ : CSPProc E}
    (hP : P₁ ⊑_F P₂) (hQ : Q₁ ⊑_F Q₂) :
    .par A P₁ Q₁ ⊑_F .par A P₂ Q₂ := by
  rintro ⟨u, X⟩ ⟨s, t, Xp, Xq, hinter, h1, h2, rfl⟩
  exact ⟨s, t, Xp, Xq, hinter, hP h1, hQ h2, rfl⟩

/-- Event hiding `\ H` is monotone under failures refinement. -/
theorem failuresRefines_hide {E : Type} (H : Set E) {P₁ P₂ : CSPProc E} (h : P₁ ⊑_F P₂) :
    .hide H P₁ ⊑_F .hide H P₂ := by
  rintro ⟨u, X⟩ ⟨s, hhide, hs⟩
  exact ⟨s, hhide, h hs⟩

/-- Prefix congruence under failures equivalence. -/
theorem failuresEquiv_pref {E : Type} (a : E) {P₁ P₂ : CSPProc E} (h : P₁ ≡_F P₂) :
    .pref a P₁ ≡_F .pref a P₂ := by
  rw [failuresEquiv_iff_refines_both] at h ⊢
  exact ⟨failuresRefines_pref a h.1, failuresRefines_pref a h.2⟩

/-- External choice congruence under failures equivalence. -/
theorem failuresEquiv_extChoice {E : Type} {P₁ P₂ Q₁ Q₂ : CSPProc E}
    (hP : P₁ ≡_F P₂) (hQ : Q₁ ≡_F Q₂) :
    .extChoice P₁ Q₁ ≡_F .extChoice P₂ Q₂ := by
  rw [failuresEquiv_iff_refines_both] at hP hQ ⊢
  exact ⟨failuresRefines_extChoice hP.1 hQ.1, failuresRefines_extChoice hP.2 hQ.2⟩

/-- Internal choice congruence under failures equivalence. -/
theorem failuresEquiv_intChoice {E : Type} {P₁ P₂ Q₁ Q₂ : CSPProc E}
    (hP : P₁ ≡_F P₂) (hQ : Q₁ ≡_F Q₂) :
    .intChoice P₁ Q₁ ≡_F .intChoice P₂ Q₂ := by
  rw [failuresEquiv_iff_refines_both] at hP hQ ⊢
  exact ⟨failuresRefines_intChoice hP.1 hQ.1, failuresRefines_intChoice hP.2 hQ.2⟩

/-- Interface parallel congruence under failures equivalence. -/
theorem failuresEquiv_par {E : Type} (A : Set E) {P₁ P₂ Q₁ Q₂ : CSPProc E}
    (hP : P₁ ≡_F P₂) (hQ : Q₁ ≡_F Q₂) :
    .par A P₁ Q₁ ≡_F .par A P₂ Q₂ := by
  rw [failuresEquiv_iff_refines_both] at hP hQ ⊢
  exact ⟨failuresRefines_par A hP.1 hQ.1, failuresRefines_par A hP.2 hQ.2⟩

/-- Event hiding congruence under failures equivalence. -/
theorem failuresEquiv_hide {E : Type} (H : Set E) {P₁ P₂ : CSPProc E} (h : P₁ ≡_F P₂) :
    .hide H P₁ ≡_F .hide H P₂ := by
  rw [failuresEquiv_iff_refines_both] at h ⊢
  exact ⟨failuresRefines_hide H h.1, failuresRefines_hide H h.2⟩

/-- **Flagship Theorem 1 (Brookes–Hoare–Roscoe Stable Failures Healthiness, Strictness Over
Trace Refinement, & Full Operator Congruence):**
Every finite CSP process satisfies `F1`–`F4` and trace–failure coherence; `⊑_F` is a preorder
strictly finer than `⊑_T`; and all five CSP combinators (`pref`, `extChoice`, `intChoice`, `par`,
`hide`) are monotone under `⊑_F` and congruences under `≡_F`. -/
theorem hoare78_flagship_failures_refinement_congruence {E : Type} :
    -- 1. All four CSP stable failures healthiness axioms F1–F4
    ((∀ P : CSPProc E, ([], ∅) ∈ failures P) ∧
     (∀ (P : CSPProc E) (s t : List E), (s ++ t, ∅) ∈ failures P → (s, ∅) ∈ failures P) ∧
     (∀ (P : CSPProc E) (s : List E) (X Y : Set E),
       (s, Y) ∈ failures P → X ⊆ Y → (s, X) ∈ failures P) ∧
     (∀ (P : CSPProc E) (s : List E) (X Y : Set E),
       (s, X) ∈ failures P → (∀ a ∈ Y, s ++ [a] ∉ traces P) → (s, X ∪ Y) ∈ failures P)) ∧
    -- 2. Preorder, implication to trace refinement, and strictness over ⊑_T
    ((∀ P : CSPProc E, P ⊑_F P) ∧
     (∀ P Q R : CSPProc E, P ⊑_F Q → Q ⊑_F R → P ⊑_F R) ∧
     (∀ P Q : CSPProc E, P ⊑_F Q → P ⊑_T Q) ∧
     (∃ P Q : CSPProc Bool, (P ⊑_T Q) ∧ (Q ⊑_T P) ∧ ¬ (P ⊑_F Q))) ∧
    -- 3. Full monotonicity / congruence of all CSP operators under ⊑_F
    ((∀ (a : E) (P₁ P₂ : CSPProc E), P₁ ⊑_F P₂ → .pref a P₁ ⊑_F .pref a P₂) ∧
     (∀ (P₁ P₂ Q₁ Q₂ : CSPProc E), P₁ ⊑_F P₂ → Q₁ ⊑_F Q₂ →
       .extChoice P₁ Q₁ ⊑_F .extChoice P₂ Q₂ ∧ .intChoice P₁ Q₁ ⊑_F .intChoice P₂ Q₂) ∧
     (∀ (A : Set E) (P₁ P₂ Q₁ Q₂ : CSPProc E), P₁ ⊑_F P₂ → Q₁ ⊑_F Q₂ →
       .par A P₁ Q₁ ⊑_F .par A P₂ Q₂) ∧
     (∀ (H : Set E) (P₁ P₂ : CSPProc E), P₁ ⊑_F P₂ → .hide H P₁ ⊑_F .hide H P₂)) :=
  ⟨⟨failures_F1, fun P _ _ h => failures_F2 P h,
    fun P _ _ _ h hsub => failures_F3 P h hsub,
    fun P _ _ _ h hno => failures_F4 P h hno⟩,
   ⟨failuresRefines_refl, fun _ _ _ => failuresRefines_trans,
    fun _ _ => failuresRefines_implies_traceRefines,
    failuresRefines_strictly_finer_than_traceRefines⟩,
   ⟨fun a _ _ h => failuresRefines_pref a h,
    fun _ _ _ _ hP hQ => ⟨failuresRefines_extChoice hP hQ, failuresRefines_intChoice hP hQ⟩,
    fun A _ _ _ _ hP hQ => failuresRefines_par A hP hQ,
    fun H _ _ h => failuresRefines_hide H h⟩⟩

end PNP.Hoare78FailuresRefinementCore
