/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VEK76HerbrandAndImmediateCore

/-!
# Van Emden–Kowalski (1976): Fixed-Point Equivalence, SLD-Resolution & Refutation Completeness

This module proves the two central semantic equivalence theorems of M. H. Van Emden and
R. A. Kowalski, *"The Semantics of Predicate Logic as a Programming Language"*,
*Journal of the ACM* **23**(4):733–742 (October 1976), `doi:10.1145/321978.321991`:

1. **Flagship Theorem 1 (`vek76_three_way_semantics_equiv`):**
   For every definite Horn logic program `P`, the least Herbrand model `leastHerbrandModel P`,
   the Knaster–Tarski least fixed point `lfpTP P := OrderHom.lfp (immediateConsequenceHom P)`,
   the Kleene `ω`-closure `tpOmega P := ⋃ n : ℕ, T_P^[n](∅)`, the Herbrand entailment set
   `{ A | HerbrandEntails P A }`, and the general first-order entailment set
   `{ A | FOLEntails P A }` are all identical.
2. **Flagship Theorem 2 (`vek76_sld_iff_least_herbrand_model`):**
   Operational ground SLD-resolution (`SLDRefutes P G`, resolving the leftmost goal atom against
   a ground instance of a clause in `P` until the empty goal `[]`) is sound and complete:
   `SLDRefutes P G ↔ ∀ A ∈ G, A ∈ leastHerbrandModel P`, and in particular
   `SLDRefutes P [A] ↔ A ∈ leastHerbrandModel P`. We also prove selection-rule independence
   (`sldRefutesAny_iff_sldRefutes`: arbitrary-position ground resolution coincides with
   leftmost SLD-resolution).
3. **Refutation Completeness, Definite-Horn Consistency & Finite-Support Compactness:**
   - Every definite Horn program `P` is satisfiable (`Set.univ` is always a model), and
     `P ∪ { ← G }` is unsatisfiable (over Herbrand interpretations or over all first-order
     structures) if and only if `SLDRefutes P G` (`unsatWithGoal_iff_sldRefutes`,
     `folUnsatWithGoal_iff_sldRefutes`).
   - **Compactness / Finite Ground Support (`vek76_compactness_ground_support`):**
     every derivable ground atom `A ∈ leastHerbrandModel P` is already entailed by a finite
     list `F` of ground instances drawn from `groundInstances P` and within a finite Kleene
     stage `n` and finite SLD derivation length `k`.
-/

set_option autoImplicit false

namespace PNP.VEK76FixedPointAndSLDCore

open PNP.VEK76HerbrandAndImmediateCore

/-! ## Section 1: Flagship Theorem 1 — Least Herbrand Model, `lfp(T_P)`, and `T_P ↑ ω` -/

/-- The Knaster–Tarski least fixed point `lfp(T_P)` of the monotone immediate consequence
operator `immediateConsequenceHom P` on the complete lattice `HerbrandInterp σ`. -/
def lfpTP {σ : Signature} {V : Type} (P : LogicProgram σ V) : HerbrandInterp σ :=
  OrderHom.lfp (immediateConsequenceHom P)

/-- `lfpTP P` is a fixed point of `T_P`. -/
theorem immediateConsequence_lfpTP {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    immediateConsequence P (lfpTP P) = lfpTP P :=
  OrderHom.map_lfp (immediateConsequenceHom P)

/-- `lfpTP P` is contained in every prefixpoint of `T_P`. -/
theorem lfpTP_le_of_prefixpoint {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {I : HerbrandInterp σ} (hI : immediateConsequence P I ⊆ I) :
    lfpTP P ⊆ I :=
  OrderHom.lfp_le (immediateConsequenceHom P) hI

/-- **Kleene Fixed-Point Identity (`lfp(T_P) = ⋃ n, T_P^[n](∅)`):**
Because `T_P` is `ω`-continuous, its Knaster–Tarski least fixed point equals the countable
Kleene union `tpOmega P`. -/
theorem lfpTP_eq_tpOmega {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    lfpTP P = tpOmega P := by
  apply Set.Subset.antisymm
  · exact lfpTP_le_of_prefixpoint (le_of_eq (immediateConsequence_tpOmega P))
  · exact tpOmega_subset_of_prefixpoint (le_of_eq (immediateConsequence_lfpTP P))

/-- **Knaster–Tarski / Model Identity (`M_P = lfp(T_P)`):**
The least Herbrand model equals the least fixed point of `T_P`. -/
theorem leastHerbrandModel_eq_lfpTP {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    leastHerbrandModel P = lfpTP P := by
  apply Set.Subset.antisymm
  · exact leastHerbrandModel_subset
      ((isHerbrandModel_iff_prefixpoint P (lfpTP P)).mpr (le_of_eq (immediateConsequence_lfpTP P)))
  · exact lfpTP_le_of_prefixpoint
      ((isHerbrandModel_iff_prefixpoint P (leastHerbrandModel P)).mp
        (isHerbrandModel_leastHerbrandModel P))

/-- The least Herbrand model equals the Kleene `ω`-closure `⋃ n, T_P^[n](∅)`. -/
theorem leastHerbrandModel_eq_tpOmega {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    leastHerbrandModel P = tpOmega P :=
  (leastHerbrandModel_eq_lfpTP P).trans (lfpTP_eq_tpOmega P)

/-- The least Herbrand model is a fixed point of `T_P`. -/
theorem immediateConsequence_leastHerbrandModel {σ : Signature} {V : Type}
    (P : LogicProgram σ V) :
    immediateConsequence P (leastHerbrandModel P) = leastHerbrandModel P := by
  rw [leastHerbrandModel_eq_lfpTP]
  exact immediateConsequence_lfpTP P

/-- **Flagship Theorem 1 (`vek76_three_way_semantics_equiv`, Van Emden & Kowalski 1976, §5–6):**
Exact semantic identity uniting model theory (`M_P`), Knaster–Tarski fixed-point semantics
(`lfp(T_P)`), bottom-up Kleene iteration (`⋃ n, T_P^[n](∅)`), Herbrand logical consequence
(`{ A | P ⊨_H A }`), and general first-order logical consequence (`{ A | P ⊨_FOL A }`). -/
theorem vek76_three_way_semantics_equiv {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    leastHerbrandModel P = lfpTP P ∧
    lfpTP P = tpOmega P ∧
    tpOmega P = { A : GroundAtom σ | HerbrandEntails P A } ∧
    { A : GroundAtom σ | HerbrandEntails P A } = { A : GroundAtom σ | FOLEntails P A } := by
  refine ⟨leastHerbrandModel_eq_lfpTP P, lfpTP_eq_tpOmega P, ?_, ?_⟩
  · rw [← leastHerbrandModel_eq_tpOmega P]
    ext A
    exact mem_leastHerbrandModel_iff_herbrandEntails P A
  · ext A
    exact herbrandEntails_iff_folEntails P A

/-- Stage characterization of membership in the least Herbrand model:
`A ∈ M_P ↔ ∃ n : ℕ, A ∈ T_P^[n](∅)`. -/
theorem mem_leastHerbrandModel_iff_exists_tpIter {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (A : GroundAtom σ) :
    A ∈ leastHerbrandModel P ↔ ∃ n : ℕ, A ∈ tpIter P n := by
  rw [leastHerbrandModel_eq_tpOmega P, tpOmega, Set.mem_iUnion]

/-! ## Section 2: Concrete Ground SLD-Resolution & Selection-Rule Independence -/

/-- A single leftmost ground SLD-resolution step: the leftmost goal atom `A` is resolved
against a ground instance `gc ∈ groundInstances P` with `gc.head = A`, replacing `A` by
`gc.body`. -/
inductive SLDStep {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    List (GroundAtom σ) → List (GroundAtom σ) → Prop
  -- Resolve the head goal atom `A` using ground clause `gc`.
  | resolve (A : GroundAtom σ) (rest : List (GroundAtom σ)) (gc : GroundClause σ) :
      gc ∈ groundInstances P → gc.head = A →
      SLDStep P (A :: rest) (gc.body ++ rest)

/-- Multi-step leftmost ground SLD-refutation deriving the empty goal `[]` from goal `G`. -/
inductive SLDRefutes {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    List (GroundAtom σ) → Prop
  -- The empty goal `[]` is immediately refuted.
  | nil : SLDRefutes P []
  -- If `G` steps to `G'` and `G'` is refuted, then `G` is refuted.
  | step {G G' : List (GroundAtom σ)} :
      SLDStep P G G' → SLDRefutes P G' → SLDRefutes P G

/-- Step-count indexed leftmost ground SLD-refutation taking exactly `k` resolution steps. -/
inductive SLDRefutesN {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    ℕ → List (GroundAtom σ) → Prop
  -- Zero-step refutation of the empty goal `[]`.
  | nil : SLDRefutesN P 0 []
  -- One resolution step followed by a `k`-step refutation.
  | step {k : ℕ} {G G' : List (GroundAtom σ)} :
      SLDStep P G G' → SLDRefutesN P k G' → SLDRefutesN P (k + 1) G

/-- Unindexed SLD-refutation is equivalent to existence of a finite-length SLD-refutation. -/
theorem sldRefutes_iff_exists_sldRefutesN {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (G : List (GroundAtom σ)) :
    SLDRefutes P G ↔ ∃ k : ℕ, SLDRefutesN P k G := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨0, .nil⟩
    | step hstep _ ih =>
      rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, .step hstep hk⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | nil => exact .nil
    | step hstep _ ih => exact .step hstep ih

/-- Appending a suffix goal `G₂` on the right preserves a single leftmost SLD step. -/
theorem sldStep_append_right {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {G₁ G₁' : List (GroundAtom σ)} (hstep : SLDStep P G₁ G₁') (G₂ : List (GroundAtom σ)) :
    SLDStep P (G₁ ++ G₂) (G₁' ++ G₂) := by
  cases hstep with
  | resolve A rest gc hgc hhead =>
    simpa [List.cons_append, List.append_assoc] using
      SLDStep.resolve A (rest ++ G₂) gc hgc hhead

/-- **Goal Concatenation Lemma for SLD-Resolution:**
`SLDRefutes P (G₁ ++ G₂) ↔ SLDRefutes P G₁ ∧ SLDRefutes P G₂`. -/
theorem sldRefutes_append {σ : Signature} {V : Type} (P : LogicProgram σ V)
    (G₁ G₂ : List (GroundAtom σ)) :
    SLDRefutes P (G₁ ++ G₂) ↔ SLDRefutes P G₁ ∧ SLDRefutes P G₂ := by
  constructor
  · intro h
    generalize hG : G₁ ++ G₂ = G at h
    induction h generalizing G₁ G₂ with
    | nil =>
      rcases List.append_eq_nil_iff.mp hG with ⟨rfl, rfl⟩
      exact ⟨.nil, .nil⟩
    | step hstep hrest ih =>
      cases G₁ with
      | nil =>
        simp only [List.nil_append] at hG
        subst hG
        exact ⟨.nil, .step hstep hrest⟩
      | cons A tail =>
        simp only [List.cons_append] at hG
        subst hG
        cases hstep with
        | resolve _ _ gc hgc hhead =>
          have hsub : (gc.body ++ tail) ++ G₂ = gc.body ++ (tail ++ G₂) :=
            List.append_assoc gc.body tail G₂
          obtain ⟨h1, h2⟩ := ih (gc.body ++ tail) G₂ hsub
          exact ⟨.step (.resolve A tail gc hgc hhead) h1, h2⟩
  · rintro ⟨h1, h2⟩
    induction h1 with
    | nil => simpa using h2
    | step hstep _ ih =>
      exact .step (sldStep_append_right hstep G₂) ih

/-- If every atom in a goal list `G` has a singleton SLD-refutation, then `G` is SLD-refuted. -/
theorem sldRefutes_of_forall_singleton {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    ∀ (G : List (GroundAtom σ)), (∀ A ∈ G, SLDRefutes P [A]) → SLDRefutes P G
  | [], _ => .nil
  | A :: rest, h => by
    have hA : SLDRefutes P [A] := h A List.mem_cons_self
    have hrest : SLDRefutes P rest :=
      sldRefutes_of_forall_singleton P rest (fun B hB => h B (List.mem_cons_of_mem A hB))
    exact (sldRefutes_append P [A] rest).mpr ⟨hA, hrest⟩

/-- **SLD-Resolution Soundness (for every Herbrand model):**
If `SLDRefutes P G`, then every Herbrand model `I` of `P` contains every atom in `G`. -/
theorem sldRefutes_sound {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {G : List (GroundAtom σ)} (h : SLDRefutes P G) :
    ∀ I : HerbrandInterp σ, IsHerbrandModel P I → ∀ A ∈ G, A ∈ I := by
  induction h with
  | nil =>
    intro _ _ _ hmem
    exact False.elim (List.not_mem_nil hmem)
  | step hstep _ ih =>
    intro I hI B hB
    cases hstep with
    | resolve A rest gc hgc hhead =>
      have hbodyRest := ih I hI
      rcases List.mem_cons.mp hB with rfl | htail
      · have hsat : SatisfiesGroundClause I gc :=
          (isHerbrandModel_iff_groundInstances P I).mp hI gc hgc
        rw [← hhead]
        exact hsat fun b hb => hbodyRest b (List.mem_append_left rest hb)
      · exact hbodyRest B (List.mem_append_right gc.body htail)

/-- **SLD-Resolution Completeness over Kleene Iterates:**
Every ground atom in `T_P^[n](∅)` has a leftmost SLD-refutation from `[A]`. -/
theorem sldRefutes_of_mem_tpIter {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    ∀ (n : ℕ) (A : GroundAtom σ), A ∈ tpIter P n → SLDRefutes P [A]
  | 0, _, h => False.elim h
  | n + 1, A, h => by
    rw [tpIter_succ] at h
    rcases h with ⟨gc, hgc, hhead, hbody⟩
    have hrefBody : SLDRefutes P gc.body :=
      sldRefutes_of_forall_singleton P gc.body
        (fun b hb => sldRefutes_of_mem_tpIter P n b (hbody b hb))
    have hstep : SLDStep P [A] (gc.body ++ []) :=
      SLDStep.resolve A [] gc hgc hhead
    rw [List.append_nil] at hstep
    exact .step hstep hrefBody

/-- **General Goal Soundness & Completeness:**
A goal list `G` is SLD-refutable iff every atom in `G` belongs to the least Herbrand model. -/
theorem sldRefutes_iff_forall_mem_leastHerbrandModel {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (G : List (GroundAtom σ)) :
    SLDRefutes P G ↔ ∀ A ∈ G, A ∈ leastHerbrandModel P := by
  constructor
  · intro href
    exact sldRefutes_sound href (leastHerbrandModel P) (isHerbrandModel_leastHerbrandModel P)
  · intro hall
    refine sldRefutes_of_forall_singleton P G fun A hA => ?_
    rcases (mem_leastHerbrandModel_iff_exists_tpIter P A).mp (hall A hA) with ⟨n, hn⟩
    exact sldRefutes_of_mem_tpIter P n A hn

/-- **Flagship Theorem 2 (`vek76_sld_iff_least_herbrand_model`, Van Emden & Kowalski 1976, §7–8):**
A ground atom `A` has an SLD-refutation from `[A]` under `P` if and only if `A ∈ M_P`. -/
theorem vek76_sld_iff_least_herbrand_model {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (A : GroundAtom σ) :
    SLDRefutes P [A] ↔ A ∈ leastHerbrandModel P := by
  rw [sldRefutes_iff_forall_mem_leastHerbrandModel]
  simp

/-- Arbitrary-position ground resolution step (`SLDStepAny`): any selected goal atom `A`
in `G₁ ++ [A] ++ G₂` is resolved against a ground instance `gc ∈ groundInstances P`. -/
inductive SLDStepAny {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    List (GroundAtom σ) → List (GroundAtom σ) → Prop
  -- Resolve an atom `A` at an arbitrary split `G₁ ++ [A] ++ G₂`.
  | resolve (G₁ G₂ : List (GroundAtom σ)) (A : GroundAtom σ) (gc : GroundClause σ) :
      gc ∈ groundInstances P → gc.head = A →
      SLDStepAny P (G₁ ++ A :: G₂) (G₁ ++ gc.body ++ G₂)

/-- Multi-step ground SLD-refutation under an arbitrary atom selection rule. -/
inductive SLDRefutesAny {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    List (GroundAtom σ) → Prop
  -- Empty goal is immediately refuted.
  | nil : SLDRefutesAny P []
  -- One arbitrary-selection resolution step followed by a refutation.
  | step {G G' : List (GroundAtom σ)} :
      SLDStepAny P G G' → SLDRefutesAny P G' → SLDRefutesAny P G

/-- Every leftmost SLD step is an instance of arbitrary-position resolution. -/
theorem sldStep_to_any {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {G G' : List (GroundAtom σ)} (h : SLDStep P G G') :
    SLDStepAny P G G' := by
  cases h with
  | resolve A rest gc hgc hhead =>
    exact SLDStepAny.resolve [] rest A gc hgc hhead

/-- Every leftmost SLD-refutation is also an arbitrary-selection refutation. -/
theorem sldRefutes_to_any {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {G : List (GroundAtom σ)} (h : SLDRefutes P G) :
    SLDRefutesAny P G := by
  induction h with
  | nil => exact .nil
  | step hstep _ ih => exact .step (sldStep_to_any hstep) ih

/-- Soundness of arbitrary-selection ground SLD-resolution across all Herbrand models. -/
theorem sldRefutesAny_sound {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {G : List (GroundAtom σ)} (h : SLDRefutesAny P G) :
    ∀ I : HerbrandInterp σ, IsHerbrandModel P I → ∀ A ∈ G, A ∈ I := by
  induction h with
  | nil =>
    intro _ _ _ hmem
    exact False.elim (List.not_mem_nil hmem)
  | step hstep _ ih =>
    intro I hI B hB
    cases hstep with
    | resolve G₁ G₂ A gc hgc hhead =>
      have hnext := ih I hI
      rcases List.mem_append.mp hB with h1 | h2
      · exact hnext B (List.mem_append_left G₂ (List.mem_append_left gc.body h1))
      · rcases List.mem_cons.mp h2 with rfl | htail
        · have hsat : SatisfiesGroundClause I gc :=
            (isHerbrandModel_iff_groundInstances P I).mp hI gc hgc
          rw [← hhead]
          exact hsat fun b hb =>
            hnext b (List.mem_append_left G₂ (List.mem_append_right G₁ hb))
        · exact hnext B (List.mem_append_right (G₁ ++ gc.body) htail)

/-- **Selection-Rule Independence (Ground SLD):**
Arbitrary-position ground resolution refutes `G` iff leftmost SLD-resolution refutes `G`. -/
theorem sldRefutesAny_iff_sldRefutes {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (G : List (GroundAtom σ)) :
    SLDRefutesAny P G ↔ SLDRefutes P G := by
  constructor
  · intro hany
    exact (sldRefutes_iff_forall_mem_leastHerbrandModel P G).mpr
      (sldRefutesAny_sound hany (leastHerbrandModel P) (isHerbrandModel_leastHerbrandModel P))
  · exact sldRefutes_to_any

/-- **Full Five-Way Semantic & Operational Equivalence:**
Unites leftmost SLD-resolution, arbitrary-selection SLD-resolution, least Herbrand model
membership, Knaster–Tarski `lfp(T_P)`, Kleene `ω`-closure `T_P ↑ ω`, Herbrand logical
consequence, and general first-order logical consequence. -/
theorem vek76_five_way_equivalence {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (A : GroundAtom σ) :
    (SLDRefutes P [A] ↔ SLDRefutesAny P [A]) ∧
    (SLDRefutesAny P [A] ↔ A ∈ leastHerbrandModel P) ∧
    (A ∈ leastHerbrandModel P ↔ A ∈ lfpTP P) ∧
    (A ∈ lfpTP P ↔ A ∈ tpOmega P) ∧
    (A ∈ tpOmega P ↔ HerbrandEntails P A) ∧
    (HerbrandEntails P A ↔ FOLEntails P A) := by
  have h3 := vek76_three_way_semantics_equiv P
  refine ⟨(sldRefutesAny_iff_sldRefutes P [A]).symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sldRefutesAny_iff_sldRefutes]
    exact vek76_sld_iff_least_herbrand_model P A
  · rw [h3.1]
  · rw [h3.2.1]
  · rw [h3.2.2.1]
    rfl
  · exact herbrandEntails_iff_folEntails P A

/-! ## Section 3: Refutation Completeness, Definite-Horn Consistency & Compactness -/

/-- A Herbrand interpretation `I` satisfies the negative goal clause `← G₁, ..., G_m`
(representing `¬(G₁ ∧ ... ∧ G_m)`) iff at least one atom of `G` is false in `I`. -/
def SatisfiesGoalClause {σ : Signature} (I : HerbrandInterp σ)
    (G : List (GroundAtom σ)) : Prop :=
  ∃ A ∈ G, A ∉ I

/-- A general first-order structure `ℳ` satisfies the negative goal clause `← G₁, ..., G_m`
iff at least one atom of `G` is false in `ℳ`. -/
def FOLSatisfiesGoalClause {σ : Signature} (ℳ : FOLStructure σ)
    (G : List (GroundAtom σ)) : Prop :=
  ∃ A ∈ G, ¬ A.eval ℳ

/-- `P ∪ { ← G }` is Herbrand-unsatisfiable: no Herbrand model of `P` satisfies `← G`. -/
def UnsatWithGoal {σ : Signature} {V : Type} (P : LogicProgram σ V)
    (G : List (GroundAtom σ)) : Prop :=
  ∀ I : HerbrandInterp σ, IsHerbrandModel P I → ¬ SatisfiesGoalClause I G

/-- `P ∪ { ← G }` is first-order unsatisfiable: no first-order model of `P` satisfies `← G`. -/
def FOLUnsatWithGoal {σ : Signature} {V : Type} (P : LogicProgram σ V)
    (G : List (GroundAtom σ)) : Prop :=
  ∀ ℳ : FOLStructure σ, IsFOLModel P ℳ → ¬ FOLSatisfiesGoalClause ℳ G

/-- **Refutation Completeness over Herbrand Models:**
`P ∪ { ← G }` is Herbrand-unsatisfiable if and only if `SLDRefutes P G`. -/
theorem unsatWithGoal_iff_sldRefutes {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (G : List (GroundAtom σ)) :
    UnsatWithGoal P G ↔ SLDRefutes P G := by
  rw [sldRefutes_iff_forall_mem_leastHerbrandModel]
  constructor
  · intro hunsat A hA
    have hnot := hunsat (leastHerbrandModel P) (isHerbrandModel_leastHerbrandModel P)
    by_contra hnotin
    exact hnot ⟨A, hA, hnotin⟩
  · intro hall I hI ⟨A, hA, hnotin⟩
    exact hnotin (leastHerbrandModel_subset hI (hall A hA))

/-- **Refutation Completeness over All First-Order Structures:**
`P ∪ { ← G }` is first-order unsatisfiable if and only if `SLDRefutes P G`. -/
theorem folUnsatWithGoal_iff_sldRefutes {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (G : List (GroundAtom σ)) :
    FOLUnsatWithGoal P G ↔ SLDRefutes P G := by
  rw [← unsatWithGoal_iff_sldRefutes]
  constructor
  · intro hfol I hI ⟨A, hA, hnotin⟩
    have hFM : IsFOLModel P (herbrandStructure I) :=
      (isHerbrandModel_iff_isFOLModel_herbrandStructure P I).mp hI
    apply hfol (herbrandStructure I) hFM
    refine ⟨A, hA, ?_⟩
    rw [GroundAtom.eval_herbrandStructure]
    exact hnotin
  · intro hherb ℳ hM ⟨A, hA, hneval⟩
    exact hherb (inducedHerbrandInterp ℳ) (isHerbrandModel_inducedHerbrandInterp hM)
      ⟨A, hA, hneval⟩

/-- A definite Horn program `P` extended with goal `← G` is satisfiable iff `G` has no
SLD-refutation. -/
theorem satWithGoal_iff_not_sldRefutes {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (G : List (GroundAtom σ)) :
    (∃ I : HerbrandInterp σ, IsHerbrandModel P I ∧ SatisfiesGoalClause I G) ↔
      ¬ SLDRefutes P G := by
  rw [← unsatWithGoal_iff_sldRefutes]
  constructor
  · rintro ⟨I, hI, hG⟩ hunsat
    exact hunsat I hI hG
  · intro hnot
    unfold UnsatWithGoal at hnot
    push Not at hnot
    exact hnot

/-- Helper: ground instances of a list of variable-free clauses embedded over `Empty` equal
exactly the list elements. -/
theorem groundInstances_map_toDefiniteClause {σ : Signature} (F : List (GroundClause σ)) :
    groundInstances (F.map (GroundClause.toDefiniteClause (V := Empty))) =
      { gc | gc ∈ F } := by
  ext gc
  simp only [mem_groundInstances_iff, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨gc', hgc', rfl⟩, θ, rfl⟩
    simpa [DefiniteClause.subst_toDefiniteClause] using hgc'
  · intro hgc
    exact ⟨gc.toDefiniteClause, ⟨gc, hgc, rfl⟩, Empty.elim,
      (DefiniteClause.subst_toDefiniteClause Empty.elim gc).symm⟩

/-- Every SLD-refutation uses only finitely many ground instances from `groundInstances P`. -/
theorem exists_finite_ground_subprogram_of_sldRefutes {σ : Signature} {V : Type}
    {P : LogicProgram σ V} {G : List (GroundAtom σ)} (h : SLDRefutes P G) :
    ∃ F : List (GroundClause σ),
      (∀ gc ∈ F, gc ∈ groundInstances P) ∧
      SLDRefutes (F.map (GroundClause.toDefiniteClause (V := Empty))) G := by
  induction h with
  | nil =>
    exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), .nil⟩
  | step hstep _ ih =>
    cases hstep with
    | resolve A rest gc hgc hhead =>
      rcases ih with ⟨F, hFsub, hFref⟩
      refine ⟨gc :: F, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | htail
        · exact hgc
        · exact hFsub c htail
      · have hgcMem : gc ∈ groundInstances ((gc :: F).map
            (GroundClause.toDefiniteClause (V := Empty))) := by
          rw [groundInstances_map_toDefiniteClause]
          exact List.mem_cons_self
        have hlift : SLDRefutes ((gc :: F).map (GroundClause.toDefiniteClause (V := Empty)))
            (gc.body ++ rest) := by
          rw [sldRefutes_iff_forall_mem_leastHerbrandModel] at hFref ⊢
          intro B hB
          exact leastHerbrandModel_mono
            (fun c hc => List.mem_cons_of_mem _ hc) (hFref B hB)
        exact .step (.resolve A rest gc hgcMem hhead) hlift

/-- **Compactness / Finite Ground Support (`vek76_compactness_ground_support`):**
A ground atom `A` belongs to `leastHerbrandModel P` if and only if there exists a finite list
`F` of ground instances drawn from `groundInstances P` whose variable-free finite program
`F.map GroundClause.toDefiniteClause` already entails `A`. -/
theorem vek76_compactness_ground_support {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (A : GroundAtom σ) :
    A ∈ leastHerbrandModel P ↔
      ∃ F : List (GroundClause σ),
        (∀ gc ∈ F, gc ∈ groundInstances P) ∧
        A ∈ leastHerbrandModel (F.map (GroundClause.toDefiniteClause (V := Empty))) := by
  constructor
  · intro hA
    have href : SLDRefutes P [A] := (vek76_sld_iff_least_herbrand_model P A).mpr hA
    rcases exists_finite_ground_subprogram_of_sldRefutes href with ⟨F, hFsub, hFref⟩
    exact ⟨F, hFsub, (vek76_sld_iff_least_herbrand_model _ A).mp hFref⟩
  · rintro ⟨F, hFsub, hFA⟩
    have hM : IsHerbrandModel (F.map (GroundClause.toDefiniteClause (V := Empty)))
        (leastHerbrandModel P) := by
      rw [isHerbrandModel_iff_groundInstances, groundInstances_map_toDefiniteClause]
      intro gc hgc
      exact (isHerbrandModel_iff_groundInstances P (leastHerbrandModel P)).mp
        (isHerbrandModel_leastHerbrandModel P) gc (hFsub gc hgc)
    exact leastHerbrandModel_subset hM hFA

end PNP.VEK76FixedPointAndSLDCore
