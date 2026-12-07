/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Robinson65HerbrandCompletenessCore

/-!
# First-Order Resolution Completeness, Sharpness, & Concrete Traces (Robinson 1965)

Assembles the main theorem and sharpness counterexamples of J. A. Robinson,
*"A Machine-Oriented Logic Based on the Resolution Principle"*, *Journal of the ACM*
**12**(1):23–41 (January 1965), `doi:10.1145/321250.321253`:

1. **First-Order Resolution + Factoring Proof Systems:**
   - Inductive derivation `FOResDerives S C` (axioms from `S`, binary factoring `FOFactor`, and
     standardized-apart binary resolution `FOBinaryResolvent`) and refutation predicate
     `FOResRefutes S := FOResDerives S []`.
   - Parallel inductive derivation `FORobinsonSubsetDerives S C` directly using Robinson's 1965
     simultaneous multi-literal subset resolution rule `FORobinsonSubsetResolvent`.
2. **Flagship Theorem 1 — Soundness & Refutation Completeness (`robinson65_sound_and_complete`):**
   - Inductive lifting (`lift_ground_derivation`) combines `robinson65_herbrand_theorem`,
     `ground_resolution_complete`, and `robinson65_lifting_lemma` to prove
     `FOResRefutes S ↔ UnsatClauseSet S` (and likewise `FORobinsonSubsetRefutes S ↔ UnsatClauseSet S`).
3. **Flagship Theorem 2 — Sharpness Separations:**
   - **Factoring Indispensability (`factoring_indispensable_for_binary_resolution`):** On the
     2-clause unsatisfiable set `{ {P(x), P(y)}, {¬P(u), ¬P(v)} }`, pure binary resolution
     without factoring (`PureBinaryResDerives`) preserves clause length `≥ 2` and therefore
     cannot derive `[]`, whereas binary factoring + resolution derives `[]` explicitly.
   - **Refutation Completeness vs. Deductive Incompleteness
     (`resolution_refutation_complete_yet_deductively_incomplete`):** `{P(a)} ⊨ P(a) ∨ Q(b)`,
     yet `P(a) ∨ Q(b)` is not derivable from `{P(a)}` by first-order resolution + factoring.
4. **Kernel-Verified Concrete Traces (`rfl` / `decide`):**
   - Verified MGU computation and occurs-check failure (`f(x)` vs `x`), plus explicit first-order
     resolution refutations of the Aristotelian syllogism, the Barber paradox (`Shaves(b, x)`),
     and the factoring-necessity witness (`robinson65_concrete_traces`).
-/

namespace PNP.Robinson65ResolutionTheorem

open PNP.Robinson65UnificationLiftingCore
open PNP.Robinson65HerbrandCompletenessCore

/-! ## Section 1: First-Order Resolution Derivation Systems & Soundness -/

/-- First-order resolution derivation from a clause set `S` using binary factoring (`FOFactor`)
and standardized-apart binary resolution (`FOBinaryResolvent`). -/
inductive FOResDerives (S : CNFSet) : FOClause → Prop where
  | axiom_ (C : FOClause) (h : S C) : FOResDerives S C
  | factor {C C' : FOClause} (h : FOResDerives S C) (hf : FOFactor C C') :
      FOResDerives S C'
  | resolve {C₁ C₂ R : FOClause} (h₁ : FOResDerives S C₁) (h₂ : FOResDerives S C₂)
      (hres : FOBinaryResolvent C₁ C₂ R) : FOResDerives S R

/-- First-order resolution refutes `S` iff it derives the empty clause `[]`. -/
def FOResRefutes (S : CNFSet) : Prop :=
  FOResDerives S []

/-- Closure of `FOResDerives` under zero-or-more factoring steps `FOFactorStar`. -/
theorem foResDerives_factorStar {S : CNFSet} {C F : FOClause}
    (hC : FOResDerives S C) (hstar : FOFactorStar C F) : FOResDerives S F := by
  induction hstar with
  | refl _ => exact hC
  | step h₁ _ ih => exact ih (FOResDerives.factor hC h₁)

/-- Closure of `FOResDerives` under `FOResolventWithFactoring`. -/
theorem foResDerives_resolventWithFactoring {S : CNFSet} {C₁ C₂ R : FOClause}
    (h₁ : FOResDerives S C₁) (h₂ : FOResDerives S C₂)
    (hres : FOResolventWithFactoring C₁ C₂ R) : FOResDerives S R := by
  rcases hres with ⟨F₁, F₂, hstar₁, hstar₂, hbin⟩
  exact FOResDerives.resolve (foResDerives_factorStar h₁ hstar₁)
    (foResDerives_factorStar h₂ hstar₂) hbin

/-- **Soundness of First-Order Resolution + Factoring (`foResDerives_sound`):**
Every clause derivable from `S` is satisfied by every first-order model of `S`. -/
theorem foResDerives_sound {S : CNFSet} {C : FOClause} (h : FOResDerives S C) :
    ∀ M : FOStruct, SatisfiesSet M S → SatisfiesClause M C := by
  induction h with
  | axiom_ C hSC =>
    intro M hM
    exact hM C hSC
  | factor _ hf ih =>
    intro M hM
    exact foFactor_sound (ih M hM) hf
  | resolve _ _ hres ih₁ ih₂ =>
    intro M hM
    exact foBinaryResolvent_sound (ih₁ M hM) (ih₂ M hM) hres

/-- Refutation soundness: if `FOResRefutes S`, then `S` is first-order unsatisfiable. -/
theorem foResRefutes_implies_unsat {S : CNFSet} (href : FOResRefutes S) : UnsatClauseSet S := by
  rintro ⟨M, hM⟩
  exact not_satisfiesClause_nil M (foResDerives_sound href M hM)

/-- First-order derivation using Robinson's original single simultaneous multi-literal subset
resolution rule (`FORobinsonSubsetResolvent`). -/
inductive FORobinsonSubsetDerives (S : CNFSet) : FOClause → Prop where
  | axiom_ (C : FOClause) (h : S C) : FORobinsonSubsetDerives S C
  | resolve {C₁ C₂ R : FOClause}
      (h₁ : FORobinsonSubsetDerives S C₁) (h₂ : FORobinsonSubsetDerives S C₂)
      (hres : FORobinsonSubsetResolvent C₁ C₂ R) : FORobinsonSubsetDerives S R

/-- Simultaneous subset resolution refutes `S` iff it derives `[]`. -/
def FORobinsonSubsetRefutes (S : CNFSet) : Prop :=
  FORobinsonSubsetDerives S []

/-- Soundness of one step of Robinson's simultaneous subset resolution. -/
theorem foRobinsonSubsetResolvent_sound {M : FOStruct} {C₁ C₂ R : FOClause}
    (hC₁ : SatisfiesClause M C₁) (hC₂ : SatisfiesClause M C₂)
    (hres : FORobinsonSubsetResolvent C₁ C₂ R) : SatisfiesClause M R := by
  rcases hres with ⟨b, L₁, L₂, σ, hL₁ne, hL₂ne, hL₁, hL₂, hunif, rfl⟩
  have hσatoms := ((foUnifyAtomList_spec ((L₁ ++ L₂).map FOLit.atom)).2 σ hunif).1
  intro ρ
  have h1 : evalClause M ρ (applySubstClause σ.toFn (renameLeft C₁)) :=
    satisfiesClause_applySubst (satisfiesClause_applySubst hC₁ _) σ.toFn ρ
  have h2 : evalClause M ρ (applySubstClause σ.toFn (renameRight C₂)) :=
    satisfiesClause_applySubst (satisfiesClause_applySubst hC₂ _) σ.toFn ρ
  rcases h1 with ⟨l₁, hl₁, hsat₁⟩
  rcases List.mem_map.mp hl₁ with ⟨l₁₀, hl₁₀, rfl⟩
  by_cases hmem₁ : l₁₀ ∈ L₁
  · rcases h2 with ⟨l₂, hl₂, hsat₂⟩
    rcases List.mem_map.mp hl₂ with ⟨l₂₀, hl₂₀, rfl⟩
    by_cases hmem₂ : l₂₀ ∈ L₂
    · exfalso
      have ha₁ : l₁₀.atom ∈ (L₁ ++ L₂).map FOLit.atom :=
        List.mem_map.mpr ⟨l₁₀, List.mem_append_left L₂ hmem₁, rfl⟩
      have ha₂ : l₂₀.atom ∈ (L₁ ++ L₂).map FOLit.atom :=
        List.mem_map.mpr ⟨l₂₀, List.mem_append_right L₁ hmem₂, rfl⟩
      have hatomEq : applySubstAtom σ.toFn l₁₀.atom = applySubstAtom σ.toFn l₂₀.atom :=
        hσatoms l₁₀.atom ha₁ l₂₀.atom ha₂
      have hp₁ : l₁₀.pos = b := (hL₁ l₁₀ hmem₁).2
      have hp₂ : l₂₀.pos = !b := (hL₂ l₂₀ hmem₂).2
      cases b
      · have hs₁ : ¬ evalAtom M ρ (applySubstAtom σ.toFn l₁₀.atom) := by
          simpa [evalLit, applySubstLit, hp₁] using hsat₁
        have hs₂ : evalAtom M ρ (applySubstAtom σ.toFn l₂₀.atom) := by
          simpa [evalLit, applySubstLit, hp₂] using hsat₂
        exact hs₁ (hatomEq.symm ▸ hs₂)
      · have hs₁ : evalAtom M ρ (applySubstAtom σ.toFn l₁₀.atom) := by
          simpa [evalLit, applySubstLit, hp₁] using hsat₁
        have hs₂ : ¬ evalAtom M ρ (applySubstAtom σ.toFn l₂₀.atom) := by
          simpa [evalLit, applySubstLit, hp₂] using hsat₂
        exact hs₂ (hatomEq ▸ hs₁)
    · refine ⟨applySubstLit σ.toFn l₂₀, ?_, hsat₂⟩
      rw [applySubstClause, List.mem_map]
      exact ⟨l₂₀, List.mem_append_right _ (List.mem_filter.mpr ⟨hl₂₀, decide_eq_true hmem₂⟩), rfl⟩
  · refine ⟨applySubstLit σ.toFn l₁₀, ?_, hsat₁⟩
    rw [applySubstClause, List.mem_map]
    exact ⟨l₁₀, List.mem_append_left _ (List.mem_filter.mpr ⟨hl₁₀, decide_eq_true hmem₁⟩), rfl⟩

/-- Soundness of `FORobinsonSubsetDerives`. -/
theorem foRobinsonSubsetDerives_sound {S : CNFSet} {C : FOClause}
    (h : FORobinsonSubsetDerives S C) :
    ∀ M : FOStruct, SatisfiesSet M S → SatisfiesClause M C := by
  induction h with
  | axiom_ C hSC => intro M hM; exact hM C hSC
  | resolve _ _ hres ih₁ ih₂ =>
    intro M hM
    exact foRobinsonSubsetResolvent_sound (ih₁ M hM) (ih₂ M hM) hres

/-! ## Section 2: Flagship Theorem 1 — Ground-to-FOL Lifting & Refutation Completeness -/

/-- Helper: filtering a mapped clause by an injective embedding commutes with `ListEquiv`. -/
theorem listEquiv_filter_toFOClause {D : FOClause} {σ : FOSubst} {C' : GroundClause}
    {gl : GroundLit} (hequiv : ListEquiv (applySubstClause σ D) (GroundClause.toFOClause C')) :
    ListEquiv ((applySubstClause σ D).filter (fun l => l != gl.toFOLit))
      (GroundClause.toFOClause (C'.filter (fun l => l != gl))) := by
  intro x
  simp only [List.mem_filter, bne_iff_ne, ne_eq, GroundClause.toFOClause, List.mem_map]
  constructor
  · rintro ⟨hx, hne⟩
    rcases List.mem_map.mp ((hequiv x).mp hx) with ⟨l, hl, rfl⟩
    exact ⟨l, ⟨hl, fun heq => hne (congrArg GroundLit.toFOLit heq)⟩, rfl⟩
  · rintro ⟨l, ⟨hl, hne⟩, rfl⟩
    exact ⟨(hequiv l.toFOLit).mpr (List.mem_map.mpr ⟨l, hl, rfl⟩),
           fun heq => hne (GroundLit.toFOLit_injective heq)⟩

/-- **Inductive Lifting Theorem (`lift_ground_derivation`):**
Every ground resolution derivation `GroundResDerives S₀ D'` from ground instances `S₀` of `S`
lifts to a first-order resolution + factoring derivation `FOResDerives S D` whose instance
`applySubstClause σ D` has the exact same literal set as `D'.toFOClause`. -/
theorem lift_ground_derivation {S : CNFSet} {S₀ : List GroundClause}
    (hinst : ∀ C' ∈ S₀, IsGroundInstanceOfSet S C') {D' : GroundClause}
    (hd : GroundResDerives S₀ D') :
    ∃ (D : FOClause) (σ : FOSubst),
      FOResDerives S D ∧ ListEquiv (applySubstClause σ D) (GroundClause.toFOClause D') := by
  induction hd with
  | axiom_ C' hC' =>
    rcases hinst C' hC' with ⟨C, hSC, gσ, rfl⟩
    refine ⟨C, GroundSubst.toFOSubst gσ, FOResDerives.axiom_ C hSC, ?_⟩
    rw [← groundClause_toFOClause gσ C]
    exact ListEquiv.refl _
  | resolve C₁' C₂' A _ _ hpos hneg ih₁ ih₂ =>
    rcases ih₁ with ⟨D₁, σ₁, hD₁, hequiv₁⟩
    rcases ih₂ with ⟨D₂, σ₂, hD₂, hequiv₂⟩
    have hposFO : ⟨true, A.toFOAtom⟩ ∈ applySubstClause σ₁ D₁ := by
      apply (hequiv₁ _).mpr
      exact List.mem_map.mpr ⟨⟨true, A⟩, hpos, rfl⟩
    have hnegFO : ⟨false, A.toFOAtom⟩ ∈ applySubstClause σ₂ D₂ := by
      apply (hequiv₂ _).mpr
      exact List.mem_map.mpr ⟨⟨false, A⟩, hneg, rfl⟩
    rcases robinson65_lifting_lemma D₁ D₂ σ₁ σ₂ A.toFOAtom hposFO hnegFO with
      ⟨R, hres, hequivR⟩
    refine ⟨R, combineSubst σ₁ σ₂, foResDerives_resolventWithFactoring hD₁ hD₂ hres, fun x => ?_⟩
    rw [hequivR x, GroundClause.toFOClause, List.map_append, List.mem_append, List.mem_append]
    change x ∈ _ ∨ x ∈ _ ↔
      x ∈ GroundClause.toFOClause (C₁'.filter (fun l => l != ⟨true, A⟩)) ∨
      x ∈ GroundClause.toFOClause (C₂'.filter (fun l => l != ⟨false, A⟩))
    have hf₁ := listEquiv_filter_toFOClause (gl := ⟨true, A⟩) hequiv₁ x
    have hf₂ := listEquiv_filter_toFOClause (gl := ⟨false, A⟩) hequiv₂ x
    exact ⟨fun h => h.elim (Or.inl ∘ hf₁.mp) (Or.inr ∘ hf₂.mp),
           fun h => h.elim (Or.inl ∘ hf₁.mpr) (Or.inr ∘ hf₂.mpr)⟩

/-- Helper: if `applySubstClause σ D` is set-equivalent to `[]`, then `D = []`. -/
theorem eq_nil_of_listEquiv_applySubst_nil {σ : FOSubst} {D : FOClause}
    (h : ListEquiv (applySubstClause σ D) []) : D = [] := by
  cases D with
  | nil => rfl
  | cons l ls =>
    exfalso
    have hmem : applySubstLit σ l ∈ applySubstClause σ (l :: ls) := by
      simp [applySubstClause]
    have hnil := (h (applySubstLit σ l)).mp hmem
    cases hnil

/-- **Flagship Theorem 1 — Robinson's First-Order Resolution Soundness & Refutation Completeness
Theorem (1965) (`robinson65_sound_and_complete`):**
A (possibly infinite) set `S` of first-order clauses is first-order unsatisfiable IF AND ONLY IF
the empty clause `[]` is derivable from `S` by first-order binary resolution + binary factoring. -/
theorem robinson65_sound_and_complete (S : CNFSet) :
    FOResRefutes S ↔ UnsatClauseSet S := by
  constructor
  · exact foResRefutes_implies_unsat
  · intro hunsat
    rcases (robinson65_herbrand_theorem S).mp hunsat with ⟨S₀, hinst, hgunsat⟩
    have hground : GroundResDerives S₀ [] := ground_resolution_complete S₀ hgunsat
    rcases lift_ground_derivation hinst hground with ⟨D, σ, hD, hequiv⟩
    have hDnil : D = [] := eq_nil_of_listEquiv_applySubst_nil hequiv
    subst hDnil
    exact hD

/-- Finite-list specialization of Robinson's 1965 Soundness & Refutation Completeness Theorem. -/
theorem robinson65_finite_list_sound_and_complete (S : List FOClause) :
    FOResRefutes (fun C => C ∈ S) ↔ UnsatClauseSet (fun C => C ∈ S) :=
  robinson65_sound_and_complete (fun C => C ∈ S)

/-- **Inductive Lifting for Robinson's Simultaneous Subset Resolution (`lift_ground_derivation_subset`):**
Every ground resolution derivation lifts directly to `FORobinsonSubsetDerives`. -/
theorem lift_ground_derivation_subset {S : CNFSet} {S₀ : List GroundClause}
    (hinst : ∀ C' ∈ S₀, IsGroundInstanceOfSet S C') {D' : GroundClause}
    (hd : GroundResDerives S₀ D') :
    ∃ (D : FOClause) (σ : FOSubst),
      FORobinsonSubsetDerives S D ∧
      ListEquiv (applySubstClause σ D) (GroundClause.toFOClause D') := by
  induction hd with
  | axiom_ C' hC' =>
    rcases hinst C' hC' with ⟨C, hSC, gσ, rfl⟩
    refine ⟨C, GroundSubst.toFOSubst gσ, FORobinsonSubsetDerives.axiom_ C hSC, ?_⟩
    rw [← groundClause_toFOClause gσ C]
    exact ListEquiv.refl _
  | resolve C₁' C₂' A _ _ hpos hneg ih₁ ih₂ =>
    rcases ih₁ with ⟨D₁, σ₁, hD₁, hequiv₁⟩
    rcases ih₂ with ⟨D₂, σ₂, hD₂, hequiv₂⟩
    have hposFO : ⟨true, A.toFOAtom⟩ ∈ applySubstClause σ₁ D₁ :=
      (hequiv₁ _).mpr (List.mem_map.mpr ⟨⟨true, A⟩, hpos, rfl⟩)
    have hnegFO : ⟨false, A.toFOAtom⟩ ∈ applySubstClause σ₂ D₂ :=
      (hequiv₂ _).mpr (List.mem_map.mpr ⟨⟨false, A⟩, hneg, rfl⟩)
    rcases robinson65_subset_lifting_lemma D₁ D₂ σ₁ σ₂ A.toFOAtom hposFO hnegFO with
      ⟨R, hres, hequivR⟩
    refine ⟨R, combineSubst σ₁ σ₂, FORobinsonSubsetDerives.resolve hD₁ hD₂ hres, fun x => ?_⟩
    rw [hequivR x, GroundClause.toFOClause, List.map_append, List.mem_append, List.mem_append]
    change x ∈ _ ∨ x ∈ _ ↔
      x ∈ GroundClause.toFOClause (C₁'.filter (fun l => l != ⟨true, A⟩)) ∨
      x ∈ GroundClause.toFOClause (C₂'.filter (fun l => l != ⟨false, A⟩))
    have hf₁ := listEquiv_filter_toFOClause (gl := ⟨true, A⟩) hequiv₁ x
    have hf₂ := listEquiv_filter_toFOClause (gl := ⟨false, A⟩) hequiv₂ x
    exact ⟨fun h => h.elim (Or.inl ∘ hf₁.mp) (Or.inr ∘ hf₂.mp),
           fun h => h.elim (Or.inl ∘ hf₁.mpr) (Or.inr ∘ hf₂.mpr)⟩

/-- **Robinson's Simultaneous Subset Resolution Completeness (`robinson65_subset_sound_and_complete`):**
Robinson's original single-rule multi-literal subset resolution system is also sound and
refutation-complete (`FORobinsonSubsetRefutes S ↔ UnsatClauseSet S`). -/
theorem robinson65_subset_sound_and_complete (S : CNFSet) :
    FORobinsonSubsetRefutes S ↔ UnsatClauseSet S := by
  constructor
  · intro href ⟨M, hM⟩
    exact not_satisfiesClause_nil M (foRobinsonSubsetDerives_sound href M hM)
  · intro hunsat
    rcases (robinson65_herbrand_theorem S).mp hunsat with ⟨S₀, hinst, hgunsat⟩
    have hground : GroundResDerives S₀ [] := ground_resolution_complete S₀ hgunsat
    rcases lift_ground_derivation_subset hinst hground with ⟨D, σ, hD, hequiv⟩
    have hDnil : D = [] := eq_nil_of_listEquiv_applySubst_nil hequiv
    subst hDnil
    exact hD

/-! ## Section 3: Flagship Theorem 2 — Sharpness Separations -/

/-- Pure binary first-order resolution derivation WITHOUT factoring. -/
inductive PureBinaryResDerives (S : CNFSet) : FOClause → Prop where
  | axiom_ (C : FOClause) (h : S C) : PureBinaryResDerives S C
  | resolve {C₁ C₂ R : FOClause}
      (h₁ : PureBinaryResDerives S C₁) (h₂ : PureBinaryResDerives S C₂)
      (hres : FOBinaryResolvent C₁ C₂ R) : PureBinaryResDerives S R

/-- **Clause-Length Invariant for Pure Binary Resolution (`pureBinary_length_ge_two`):**
If every clause in `S` has length `≥ 2`, then EVERY clause derived by pure binary resolution
(without factoring) also has length `≥ 2`, because resolving two clauses of lengths `m, n ≥ 2`
produces a resolvent of length `(m - 1) + (n - 1) ≥ 2`. -/
theorem pureBinary_length_ge_two {S : CNFSet} (hge : ∀ C, S C → 2 ≤ C.length) {D : FOClause}
    (hd : PureBinaryResDerives S D) : 2 ≤ D.length := by
  induction hd with
  | axiom_ C hSC => exact hge C hSC
  | resolve _ _ hres ih₁ ih₂ =>
    rcases hres with ⟨i, j, hi, hj, σ, _, _, rfl⟩
    simp only [applySubstClause, List.length_map, List.length_append, List.length_eraseIdx,
      hi, hj, ↓reduceIte]
    simp only [renameLeft, renameRight, renameClause, applySubstClause, List.length_map]
    omega

/-- Positive 2-literal clause `P(x₀) ∨ P(x₁)` for the factoring-necessity sharpness witness. -/
def factorClausePos : FOClause :=
  [⟨true, ⟨0, [.var 0]⟩⟩, ⟨true, ⟨0, [.var 1]⟩⟩]

/-- Negative 2-literal clause `¬P(x₀) ∨ ¬P(x₁)` for the factoring-necessity sharpness witness. -/
def factorClauseNeg : FOClause :=
  [⟨false, ⟨0, [.var 0]⟩⟩, ⟨false, ⟨0, [.var 1]⟩⟩]

/-- Classic 2-clause factoring-necessity set `{ {P(x), P(y)}, {¬P(u), ¬P(v)} }`. -/
def factorWitnessCNF : CNFSet :=
  fun C => C = factorClausePos ∨ C = factorClauseNeg

/-- `factorWitnessCNF` is first-order unsatisfiable. -/
theorem factorWitnessCNF_unsat : UnsatClauseSet factorWitnessCNF := by
  rintro ⟨M, hM⟩
  rcases M.nonempty with ⟨d₀⟩
  have hpos := hM factorClausePos (Or.inl rfl) (fun _ => d₀)
  have hneg := hM factorClauseNeg (Or.inr rfl) (fun _ => d₀)
  rcases hpos with ⟨l₁, hl₁, hs₁⟩
  rcases hneg with ⟨l₂, hl₂, hs₂⟩
  simp only [factorClausePos, List.mem_cons, List.not_mem_nil, or_false] at hl₁
  simp only [factorClauseNeg, List.mem_cons, List.not_mem_nil, or_false] at hl₂
  rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl <;>
  · simp only [evalLit, evalAtom, evalTerm, List.map_cons, List.map_nil, ↓reduceIte,
      Bool.false_eq_true] at hs₁ hs₂
    exact hs₂ hs₁

/-- Pure binary resolution WITHOUT factoring cannot refute `factorWitnessCNF`. -/
theorem factorWitnessCNF_no_pureBinary_refutation :
    ¬ PureBinaryResDerives factorWitnessCNF [] := by
  intro h
  have hge : 2 ≤ ([] : FOClause).length := by
    apply pureBinary_length_ge_two _ h
    intro C hC
    rcases hC with rfl | rfl <;> decide
  simp at hge

/-- Explicit 3-step first-order resolution + factoring refutation of `factorWitnessCNF`:
factor `P(x) ∨ P(y)` to `P(y)`, factor `¬P(u) ∨ ¬P(v)` to `¬P(v)`, then resolve to `[]`. -/
theorem factorWitnessCNF_foRes_refutes : FOResRefutes factorWitnessCNF := by
  have hAxPos : FOResDerives factorWitnessCNF factorClausePos :=
    FOResDerives.axiom_ factorClausePos (Or.inl rfl)
  have hAxNeg : FOResDerives factorWitnessCNF factorClauseNeg :=
    FOResDerives.axiom_ factorClauseNeg (Or.inr rfl)
  have hUnif01 : foUnifyAtom ⟨0, [.var 0]⟩ ⟨0, [.var 1]⟩ = some [(0, .var 1)] :=
    foUnifyAtomFuel_eq (n := 4) rfl
  have hFacPos : FOFactor factorClausePos [⟨true, ⟨0, [.var 1]⟩⟩] := by
    refine ⟨0, 1, by decide, by decide, by decide, [(0, .var 1)], rfl, hUnif01, ?_⟩
    rfl
  have hFacNeg : FOFactor factorClauseNeg [⟨false, ⟨0, [.var 1]⟩⟩] := by
    refine ⟨0, 1, by decide, by decide, by decide, [(0, .var 1)], rfl, hUnif01, ?_⟩
    rfl
  have hUnitPos : FOResDerives factorWitnessCNF [⟨true, ⟨0, [.var 1]⟩⟩] :=
    FOResDerives.factor hAxPos hFacPos
  have hUnitNeg : FOResDerives factorWitnessCNF [⟨false, ⟨0, [.var 1]⟩⟩] :=
    FOResDerives.factor hAxNeg hFacNeg
  have hUnif23 : foUnifyAtom ⟨0, [.var 2]⟩ ⟨0, [.var 3]⟩ = some [(2, .var 3)] :=
    foUnifyAtomFuel_eq (n := 4) rfl
  have hRes : FOBinaryResolvent [⟨true, ⟨0, [.var 1]⟩⟩] [⟨false, ⟨0, [.var 1]⟩⟩] [] := by
    refine ⟨0, 0, by decide, by decide, [(2, .var 3)], rfl, hUnif23, ?_⟩
    rfl
  exact FOResDerives.resolve hUnitPos hUnitNeg hRes

/-- **Flagship Theorem 2a — Factoring Indispensability Sharpness
(`factoring_indispensable_for_binary_resolution`):**
On `{ {P(x), P(y)}, {¬P(u), ¬P(v)} }`, first-order unsatisfiability holds and first-order
resolution + factoring derives `[]`, yet pure binary resolution without factoring CANNOT derive `[]`. -/
theorem factoring_indispensable_for_binary_resolution :
    UnsatClauseSet factorWitnessCNF ∧
    ¬ PureBinaryResDerives factorWitnessCNF [] ∧
    FOResRefutes factorWitnessCNF :=
  ⟨factorWitnessCNF_unsat, factorWitnessCNF_no_pureBinary_refutation, factorWitnessCNF_foRes_refutes⟩

/-- Semantic entailment of a clause `C` by a clause set `S`: every model of `S` satisfies `C`. -/
def EntailsClause (S : CNFSet) (C : FOClause) : Prop :=
  ∀ M : FOStruct, SatisfiesSet M S → SatisfiesClause M C

/-- Ground unit clause `P(a)` (predicate `0`, constant `0`). -/
def unitPaClause : FOClause :=
  [⟨true, ⟨0, [.app 0 []]⟩⟩]

/-- Weakened clause `P(a) ∨ Q(b)` (entailed by `{P(a)}` yet not derivable by resolution). -/
def weakenedPaQbClause : FOClause :=
  [⟨true, ⟨0, [.app 0 []]⟩⟩, ⟨true, ⟨1, [.app 1 []]⟩⟩]

/-- Singleton clause set `{ P(a) }`. -/
def singletonPaCNF : CNFSet :=
  fun C => C = unitPaClause

/-- `{P(a)}` semantically entails `P(a) ∨ Q(b)`. -/
theorem singletonPa_entails_weakened : EntailsClause singletonPaCNF weakenedPaQbClause := by
  intro M hM ρ
  rcases hM unitPaClause rfl ρ with ⟨l, hl, hsat⟩
  rcases List.mem_singleton.mp hl with rfl
  exact ⟨⟨true, ⟨0, [.app 0 []]⟩⟩, List.mem_cons_self, hsat⟩

/-- Every clause derivable from `{P(a)}` by `FOResDerives` is identically `unitPaClause`. -/
theorem foResDerives_singletonPa_eq {D : FOClause} (h : FOResDerives singletonPaCNF D) :
    D = unitPaClause := by
  induction h with
  | axiom_ C hSC => exact hSC
  | factor _ hf ih =>
    subst ih
    rcases hf with ⟨i, j, hi, hj, hlt, _, _, _, _⟩
    simp only [unitPaClause, List.length_singleton] at hi hj
    omega
  | resolve _ _ hres ih₁ ih₂ =>
    subst ih₁; subst ih₂
    rcases hres with ⟨i, j, hi, hj, _, hcompl, _, _⟩
    have hi0 : i = 0 := by simp [renameLeft, renameClause, applySubstClause, unitPaClause] at hi; omega
    have hj0 : j = 0 := by simp [renameRight, renameClause, applySubstClause, unitPaClause] at hj; omega
    subst hi0; subst hj0
    simp [renameLeft, renameRight, renameClause, applySubstClause, applySubstLit, unitPaClause] at hcompl

/-- `P(a) ∨ Q(b)` is NOT derivable from `{P(a)}` by first-order resolution + factoring. -/
theorem not_foResDerives_weakened : ¬ FOResDerives singletonPaCNF weakenedPaQbClause := by
  intro h
  have heq := foResDerives_singletonPa_eq h
  have hlen := congrArg List.length heq
  simp [weakenedPaQbClause, unitPaClause] at hlen

/-- **Flagship Theorem 2b — Refutation Completeness vs. Deductive Incompleteness Sharpness
(`resolution_refutation_complete_yet_deductively_incomplete`):**
First-order resolution + factoring is refutation-complete (`FOResRefutes S ↔ UnsatClauseSet S`),
yet NOT deductively complete (`∃ S C, EntailsClause S C ∧ ¬ FOResDerives S C`). -/
theorem resolution_refutation_complete_yet_deductively_incomplete :
    (∀ S : CNFSet, FOResRefutes S ↔ UnsatClauseSet S) ∧
    (∃ (S : CNFSet) (C : FOClause), EntailsClause S C ∧ ¬ FOResDerives S C) :=
  ⟨robinson65_sound_and_complete,
   ⟨singletonPaCNF, weakenedPaQbClause, singletonPa_entails_weakened, not_foResDerives_weakened⟩⟩

/-! ## Section 4: Kernel-Verified Concrete Unification & Refutation Traces -/

/-- Sample term `f(x₀, g(x₁))` for concrete unification trace (`f = 1`, `g = 2`, `a = 0`). -/
def sampleTermL : FOTerm :=
  .app 1 [.var 0, .app 2 [.var 1]]

/-- Sample term `f(g(a), x₂)` for concrete unification trace. -/
def sampleTermR : FOTerm :=
  .app 1 [.app 2 [.app 0 []], .var 2]

/-- Expected computable MGU `[(0, g(a)), (2, g(x₁))]` (expressed as composition output). -/
def sampleMGU : SubstMap :=
  [(0, .app 2 [.app 0 []]), (2, .app 2 [.var 1])]

/-- Kernel-verified (`rfl`) fuel-bounded MGU computation on `f(x₀, g(x₁))` and `f(g(a), x₂)`. -/
theorem sample_unify_fuel_rfl :
    foUnifyFuel 8 sampleTermL sampleTermR = some (some sampleMGU) := by
  rfl

/-- Kernel-verified MGU computation on `f(x₀, g(x₁))` and `f(g(a), x₂)` via `foUnifyFuel_eq`. -/
theorem sample_unify_mgu_rfl : foUnify sampleTermL sampleTermR = some sampleMGU :=
  foUnifyFuel_eq sample_unify_fuel_rfl

/-- Kernel-verified (`rfl`) verification that `sampleMGU` equalizes `sampleTermL` and `sampleTermR`. -/
theorem sample_unify_equal_rfl :
    applySubst sampleMGU.toFn sampleTermL = applySubst sampleMGU.toFn sampleTermR := by
  rfl

/-- Kernel-verified (`rfl`) fuel-bounded occurs-check rejection: `x₀` vs `f(x₀)`. -/
theorem occurs_check_fuel_rfl : foUnifyFuel 4 (.var 0) (.app 1 [.var 0]) = some none := by
  rfl

/-- Kernel-verified occurs-check rejection: `x₀` does NOT unify with `f(x₀)`. -/
theorem occurs_check_reject_rfl : foUnify (.var 0) (.app 1 [.var 0]) = none :=
  foUnifyFuel_eq occurs_check_fuel_rfl

/-- Semantic confirmation that no substitution unifies `x₀` with `f(x₀)`. -/
theorem occurs_check_no_unifier :
    ¬ ∃ τ : FOSubst, applySubst τ (.var 0) = applySubst τ (.app 1 [.var 0]) := by
  intro hex
  rcases (robinson65_unification_mgu (.var 0) (.app 1 [.var 0])).1.mpr hex with ⟨σ, hσ⟩
  rw [occurs_check_reject_rfl] at hσ
  cases hσ

/-- Aristotelian syllogism clauses:
- `C₁ = [¬Human(x), Mortal(x)]` (`Human = 0`, `Mortal = 1`, `socrates = 0`)
- `C₂ = [Human(socrates)]`
- `C₃ = [¬Mortal(socrates)]` -/
def syllogismCNF : CNFSet :=
  fun C =>
    C = [⟨false, ⟨0, [.var 0]⟩⟩, ⟨true, ⟨1, [.var 0]⟩⟩] ∨
    C = [⟨true, ⟨0, [.app 0 []]⟩⟩] ∨
    C = [⟨false, ⟨1, [.app 0 []]⟩⟩]

/-- Explicit kernel-verified 2-step first-order resolution refutation of the Aristotelian syllogism. -/
theorem syllogism_refuted : FOResRefutes syllogismCNF := by
  let C₁ : FOClause := [⟨false, ⟨0, [.var 0]⟩⟩, ⟨true, ⟨1, [.var 0]⟩⟩]
  let C₂ : FOClause := [⟨true, ⟨0, [.app 0 []]⟩⟩]
  let C₃ : FOClause := [⟨false, ⟨1, [.app 0 []]⟩⟩]
  have h₁ : FOResDerives syllogismCNF C₁ := FOResDerives.axiom_ C₁ (Or.inl rfl)
  have h₂ : FOResDerives syllogismCNF C₂ := FOResDerives.axiom_ C₂ (Or.inr (Or.inl rfl))
  have h₃ : FOResDerives syllogismCNF C₃ := FOResDerives.axiom_ C₃ (Or.inr (Or.inr rfl))
  have hUnif1 : foUnifyAtom ⟨0, [.var 0]⟩ ⟨0, [.app 0 []]⟩ = some [(0, .app 0 [])] :=
    foUnifyAtomFuel_eq (n := 4) rfl
  have hRes1 : FOBinaryResolvent C₁ C₂ [⟨true, ⟨1, [.app 0 []]⟩⟩] := by
    refine ⟨0, 0, by decide, by decide, [(0, .app 0 [])], rfl, hUnif1, ?_⟩
    rfl
  have hMortalSoc : FOResDerives syllogismCNF [⟨true, ⟨1, [.app 0 []]⟩⟩] :=
    FOResDerives.resolve h₁ h₂ hRes1
  have hUnif2 : foUnifyAtom ⟨1, [.app 0 []]⟩ ⟨1, [.app 0 []]⟩ = some [] :=
    foUnifyAtomFuel_eq (n := 4) rfl
  have hRes2 : FOBinaryResolvent [⟨true, ⟨1, [.app 0 []]⟩⟩] C₃ [] := by
    refine ⟨0, 0, by decide, by decide, [], rfl, hUnif2, ?_⟩
    rfl
  exact FOResDerives.resolve hMortalSoc h₃ hRes2

/-- Classic Barber paradox clauses (`Shaves = 0`, `barber = 0`):
- `B₁ = [Shaves(barber, x), Shaves(x, x)]`
- `B₂ = [¬Shaves(barber, y), ¬Shaves(y, y)]` -/
def barberParadoxCNF : CNFSet :=
  fun C =>
    C = [⟨true, ⟨0, [.app 0 [], .var 0]⟩⟩, ⟨true, ⟨0, [.var 0, .var 0]⟩⟩] ∨
    C = [⟨false, ⟨0, [.app 0 [], .var 0]⟩⟩, ⟨false, ⟨0, [.var 0, .var 0]⟩⟩]

/-- Explicit kernel-verified factoring + resolution refutation of the Barber paradox:
factoring collapses `Shaves(barber, x) ∨ Shaves(x, x)` to `Shaves(barber, barber)` via `{x ↦ barber}`
and `¬Shaves(barber, y) ∨ ¬Shaves(y, y)` to `¬Shaves(barber, barber)` via `{y ↦ barber}`. -/
theorem barber_paradox_refuted : FOResRefutes barberParadoxCNF := by
  let B₁ : FOClause := [⟨true, ⟨0, [.app 0 [], .var 0]⟩⟩, ⟨true, ⟨0, [.var 0, .var 0]⟩⟩]
  let B₂ : FOClause := [⟨false, ⟨0, [.app 0 [], .var 0]⟩⟩, ⟨false, ⟨0, [.var 0, .var 0]⟩⟩]
  have h₁ : FOResDerives barberParadoxCNF B₁ := FOResDerives.axiom_ B₁ (Or.inl rfl)
  have h₂ : FOResDerives barberParadoxCNF B₂ := FOResDerives.axiom_ B₂ (Or.inr rfl)
  have hUnifB : foUnifyAtom ⟨0, [.app 0 [], .var 0]⟩ ⟨0, [.var 0, .var 0]⟩ =
      some [(0, .app 0 [])] :=
    foUnifyAtomFuel_eq (n := 6) rfl
  have hFac₁ : FOFactor B₁ [⟨true, ⟨0, [.app 0 [], .app 0 []]⟩⟩] := by
    refine ⟨0, 1, by decide, by decide, by decide, [(0, .app 0 [])], rfl, hUnifB, ?_⟩
    rfl
  have hFac₂ : FOFactor B₂ [⟨false, ⟨0, [.app 0 [], .app 0 []]⟩⟩] := by
    refine ⟨0, 1, by decide, by decide, by decide, [(0, .app 0 [])], rfl, hUnifB, ?_⟩
    rfl
  have hUnit₁ : FOResDerives barberParadoxCNF [⟨true, ⟨0, [.app 0 [], .app 0 []]⟩⟩] :=
    FOResDerives.factor h₁ hFac₁
  have hUnit₂ : FOResDerives barberParadoxCNF [⟨false, ⟨0, [.app 0 [], .app 0 []]⟩⟩] :=
    FOResDerives.factor h₂ hFac₂
  have hUnifG : foUnifyAtom ⟨0, [.app 0 [], .app 0 []]⟩ ⟨0, [.app 0 [], .app 0 []]⟩ =
      some [] :=
    foUnifyAtomFuel_eq (n := 6) rfl
  have hRes : FOBinaryResolvent [⟨true, ⟨0, [.app 0 [], .app 0 []]⟩⟩]
      [⟨false, ⟨0, [.app 0 [], .app 0 []]⟩⟩] [] := by
    refine ⟨0, 0, by decide, by decide, [], rfl, hUnifG, ?_⟩
    rfl
  exact FOResDerives.resolve hUnit₁ hUnit₂ hRes

/-- **Concrete Verification Package (`robinson65_concrete_traces`):**
Packages the kernel-verified MGU computation, occurs-check rejection, Aristotelian syllogism
refutation, Barber paradox refutation (with factoring), and factoring-indispensability witness. -/
theorem robinson65_concrete_traces :
    foUnify sampleTermL sampleTermR = some sampleMGU ∧
    applySubst sampleMGU.toFn sampleTermL = applySubst sampleMGU.toFn sampleTermR ∧
    foUnify (.var 0) (.app 1 [.var 0]) = none ∧
    FOResRefutes syllogismCNF ∧
    FOResRefutes barberParadoxCNF ∧
    FOResRefutes factorWitnessCNF :=
  ⟨sample_unify_mgu_rfl, sample_unify_equal_rfl, occurs_check_reject_rfl,
   syllogism_refuted, barber_paradox_refuted, factorWitnessCNF_foRes_refutes⟩

end PNP.Robinson65ResolutionTheorem
