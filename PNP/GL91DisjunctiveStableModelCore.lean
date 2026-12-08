/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VGRS91WellFoundedAndStableTheorem
import PNP.Wrathall76QBFkCompletenessCore

/-!
# Disjunctive Stable Models (GL 1991) and Normal-Program NP-Completeness (MT 1991)

This module establishes the semantic and complexity-theoretic foundations for disjunctive answer-set
programming (ASP) over finite ground Herbrand bases:

1. **Gelfond–Lifschitz (1991) Disjunctive Stable-Model Semantics:**
   - Ground positive disjunctive rules (`PosDisjRule A`, `PosDisjProg A`) and general disjunctive
     rules with default negation (`DisjRule A`, `DisjProg A`).
   - The Gelfond–Lifschitz reduct `disjReduct P M`, positive disjunctive models `IsPosDisjModel`,
     minimal positive models `IsMinPosDisjModel`, and disjunctive stable models
     `IsDisjStableModel P M` (*New Generation Computing* **9**(3–4):365–385, 1991,
     `doi:10.1007/bf03037169`).
   - Classical soundness (`isDisjStableModel_isClassical`), minimality among classical models
     (`isDisjStableModel_minimal_classical`), anti-chain property (`isDisjStableModel_antichain`),
     single-head supportedness (`isDisjStableModel_supported`), and exact coincidence with live
     `PNP.VGRS91WellFoundedAndStableTheorem.IsStableModel` on embedded normal programs
     (`isDisjStableModel_ofNormal_iff`).
2. **Marek–Truszczyński (1991) Odd-Cycle Boundary and Level-Mapping Theorem:**
   - Explicit `w ← ¬w` self-negating constraint boundary (`addConstraintRule`,
     `addConstraintRule_iff`), proving that adding a fresh constraint atom `w ← pos, ¬neg, ¬w`
     forces `w ∉ M` and eliminates every stable model satisfying `pos ⊆ M ∧ neg ∩ M = ∅`.
   - General negative-cycle parity dichotomy (`negCycleProg`): every odd negative cycle
     `2k + 1` has zero stable models (`oddNegCycle_no_stableModel`), while every even negative cycle
     `2(k + 1)` has two distinct stable models (`evenNegCycle_two_stableModels`).
   - Exact finite level-mapping characterization (`isStableModel_iff_model_and_levelMap`): `M` is a
     stable model of a finite ground normal program `P` iff `M` is a classical model of `P` admitting
     an acyclic positive-reduct derivation ranking `lvl : A → ℕ` bounded by `|A|`.
3. **Unified Fixed-Width Binary Codec (`DisjProgInst`) & Normal-Program `NP`-Completeness:**
   - Lossless fixed-width binary codec `encodeDisjProg` / `decodeDisjProg` for arbitrary finite
     ground disjunctive and normal logic programs over `Fin N`, with exact round-trip theorem
     `decodeDisjProg_encodeDisjProg` and unpacking law `decodeDisjProg_eq_some_iff`.
   - Concrete `InQuantSigma 1` (`NP`) membership of `NormalStableExistLang` via the level-mapping
     witness `(M, lvl)` checked by a concrete `BoolProg` (`normalStableExist_in_sigma1`).
   - Constructive polynomial-time many-one reduction `QBFkLang 1 ≤_m^p NormalStableExistLang` via a
     concrete `PolyTimeTransducer` (`qbf1_reduces_to_normalStableExist`), establishing full
     `NP`-completeness (`mt91_normal_stable_exist_np_complete`, *J. ACM* **38**(3):587–618, 1991,
     `doi:10.1145/116825.116836`).

## Prior Art Credit

- M. Gelfond and V. Lifschitz, *"Classical negation in logic programs and disjunctive databases"*,
  *New Generation Computing* **9**(3–4):365–385 (1991), `doi:10.1007/bf03037169`.
- W. Marek and M. Truszczyński, *"Autoepistemic logic"*, *Journal of the ACM* **38**(3):587–618
  (1991), `doi:10.1145/116825.116836`.
- Explicitly credits `google-deepmind/formal-papers @ e40841e3`
  `Logic/AnswerSet/{Defs,Basic,DisjunctiveEmbedding}.lean` for prior Lean 4 definitions of stable
  models and disjunctive program embeddings (definitions only; zero HCF shifting and zero
  complexity-theoretic proofs), and matches the open `NP`-completeness specification in
  `facebookresearch/atlas-lean` `StableModelExistenceWanted.lean` (lines 58 and 65) within this
  repository's uniform `WordProg`/`BoolProg` reduction framework.
-/

set_option autoImplicit false

namespace PNP.GL91DisjunctiveStableModelCore

open PNP.VGRS91NormalLogicProgCore
open PNP.VGRS91AlternatingFixpointCore
open PNP.VGRS91WellFoundedAndStableTheorem
open PNP.Wrathall76AlternatingQuantifierCore
open PNP.Wrathall76QBFkCompletenessCore

/-! ## Section 1: Gelfond–Lifschitz (1991) Disjunctive Logic Programs and Stable Semantics -/

/-- A ground positive (negation-free) disjunctive rule `h₁ ∨ ... ∨ h_k ← pos₁, ..., pos_m`.
An empty head (`head = []`) represents an integrity constraint forbidding `pos ⊆ S`. -/
structure PosDisjRule (A : Type) where
  /- Disjunctive head atoms (at least one must hold when `pos` holds). -/
  head : List A
  /- Positive body atoms required to hold. -/
  pos : List A
  deriving DecidableEq, Repr

/-- A finite ground positive disjunctive logic program over Herbrand base `A`. -/
abbrev PosDisjProg (A : Type) := List (PosDisjRule A)

/-- A ground disjunctive logic-programming rule
`h₁ ∨ ... ∨ h_k ← pos₁, ..., pos_m, ¬neg₁, ..., ¬neg_l` (Gelfond–Lifschitz 1991). -/
structure DisjRule (A : Type) where
  /- Disjunctive head atoms. -/
  head : List A
  /- Positive body atoms required to hold. -/
  pos : List A
  /- Default-negated body atoms required to be absent. -/
  neg : List A
  deriving DecidableEq, Repr

/-- A finite ground disjunctive logic program over Herbrand base `A`. -/
abbrev DisjProg (A : Type) := List (DisjRule A)

/-- Embeds a positive Horn rule `PosRule A` as a singleton-head positive disjunctive rule. -/
def PosDisjRule.ofPos {A : Type} (r : PosRule A) : PosDisjRule A :=
  ⟨[r.head], r.pos⟩

/-- Embeds a positive Horn program `PosProg A` into `PosDisjProg A`. -/
def PosDisjProg.ofPos {A : Type} (Q : PosProg A) : PosDisjProg A :=
  Q.map PosDisjRule.ofPos

/-- Embeds a normal rule `NormalRule A` as a singleton-head disjunctive rule. -/
def DisjRule.ofNormal {A : Type} (r : NormalRule A) : DisjRule A :=
  ⟨[r.head], r.pos, r.neg⟩

/-- Embeds a normal logic program `NormalProg A` into `DisjProg A`. -/
def DisjProg.ofNormal {A : Type} (P : NormalProg A) : DisjProg A :=
  P.map DisjRule.ofNormal

/-- Convenience predicate: every rule in `P` has a nonempty disjunctive head. -/
def HasNonEmptyHeads {A : Type} (P : DisjProg A) : Prop :=
  ∀ r ∈ P, r.head ≠ []

/-- Decidability of `HasNonEmptyHeads`. -/
instance {A : Type} (P : DisjProg A) : Decidable (HasNonEmptyHeads P) :=
  inferInstanceAs (Decidable (∀ r ∈ P, r.head ≠ []))

/-- Convenience predicate: every rule in `P` is negation-free (`r.neg = []`). -/
def IsPositiveDisjProg {A : Type} (P : DisjProg A) : Prop :=
  ∀ r ∈ P, r.neg = []

/-- Decidability of `IsPositiveDisjProg`. -/
instance {A : Type} (P : DisjProg A) : Decidable (IsPositiveDisjProg P) :=
  inferInstanceAs (Decidable (∀ r ∈ P, r.neg = []))

section DisjSemantics

variable {A : Type} [DecidableEq A]

/-- **Gelfond–Lifschitz (1991) Disjunctive Reduct (`disjReduct P M`):**
Retains every rule `r ∈ P` whose negative body `r.neg` is disjoint from `M` and strips `r.neg`. -/
def disjReduct (P : DisjProg A) (M : Finset A) : PosDisjProg A :=
  (P.filter (fun r => r.neg.all (fun c => decide (c ∉ M)))).map (fun r => ⟨r.head, r.pos⟩)

/-- Membership characterization for `disjReduct P M`. -/
theorem mem_disjReduct_iff (P : DisjProg A) (M : Finset A) (q : PosDisjRule A) :
    q ∈ disjReduct P M ↔
      ∃ r ∈ P, r.head = q.head ∧ r.pos = q.pos ∧ ∀ c ∈ r.neg, c ∉ M := by
  simp only [disjReduct, List.mem_map, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hrP, hneg⟩, hq⟩
    cases hq; exact ⟨r, hrP, rfl, rfl, hneg⟩
  · rintro ⟨r, hrP, hhead, hpos, hneg⟩
    refine ⟨r, ⟨hrP, hneg⟩, ?_⟩
    cases q; simp only at hhead hpos; subst hhead; subst hpos; rfl

/-- Antitonicity of `disjReduct`: enlarging `M` can only remove rules from the reduct. -/
theorem disjReduct_antitone (P : DisjProg A) {M₁ M₂ : Finset A} (hsub : M₁ ⊆ M₂) :
    ∀ q ∈ disjReduct P M₂, q ∈ disjReduct P M₁ := by
  intro q hq
  rw [mem_disjReduct_iff] at hq ⊢
  rcases hq with ⟨r, hrP, hhead, hpos, hneg⟩
  exact ⟨r, hrP, hhead, hpos, fun c hc hc₁ => hneg c hc (hsub hc₁)⟩

/-- Positive disjunctive model predicate: `S` satisfies every rule `q ∈ Q`. -/
def IsPosDisjModel (Q : PosDisjProg A) (S : Finset A) : Prop :=
  ∀ q ∈ Q, (∀ b ∈ q.pos, b ∈ S) → ∃ h ∈ q.head, h ∈ S

/-- Decidability of `IsPosDisjModel`. -/
instance (Q : PosDisjProg A) (S : Finset A) : Decidable (IsPosDisjModel Q S) :=
  inferInstanceAs (Decidable (∀ q ∈ Q, (∀ b ∈ q.pos, b ∈ S) → ∃ h ∈ q.head, h ∈ S))

/-- Classical two-valued model predicate for a general disjunctive program `P`. -/
def IsClassicalDisjModel (P : DisjProg A) (M : Finset A) : Prop :=
  ∀ r ∈ P, (∀ b ∈ r.pos, b ∈ M) → (∀ c ∈ r.neg, c ∉ M) → ∃ h ∈ r.head, h ∈ M

/-- Decidability of `IsClassicalDisjModel`. -/
instance (P : DisjProg A) (M : Finset A) : Decidable (IsClassicalDisjModel P M) :=
  inferInstanceAs
    (Decidable (∀ r ∈ P, (∀ b ∈ r.pos, b ∈ M) → (∀ c ∈ r.neg, c ∉ M) → ∃ h ∈ r.head, h ∈ M))

/-- `M` is a classical model of `P` iff `M` is a positive model of `disjReduct P M`. -/
theorem isClassicalDisjModel_iff_reduct (P : DisjProg A) (M : Finset A) :
    IsClassicalDisjModel P M ↔ IsPosDisjModel (disjReduct P M) M := by
  constructor
  · intro hM q hq hpos
    rw [mem_disjReduct_iff] at hq
    rcases hq with ⟨r, hrP, hhead, hposEq, hneg⟩
    obtain ⟨h, hh, hhM⟩ := hM r hrP (fun b hb => hpos b (hposEq ▸ hb)) hneg
    exact ⟨h, hhead ▸ hh, hhM⟩
  · intro hM r hrP hpos hneg
    have hq : ⟨r.head, r.pos⟩ ∈ disjReduct P M :=
      (mem_disjReduct_iff P M ⟨r.head, r.pos⟩).mpr ⟨r, hrP, rfl, rfl, hneg⟩
    exact hM ⟨r.head, r.pos⟩ hq hpos

/-- Minimal-model predicate for a positive disjunctive program `Q`: `M` is a model of `Q` and no
strict subset `S ⊂ M` is a model of `Q`. -/
def IsMinPosDisjModel (Q : PosDisjProg A) (M : Finset A) : Prop :=
  IsPosDisjModel Q M ∧ ∀ S : Finset A, S ⊆ M → IsPosDisjModel Q S → S = M

/-- Decidability of `IsMinPosDisjModel` via finite powerset search over subsets of `M`. -/
instance (Q : PosDisjProg A) (M : Finset A) : Decidable (IsMinPosDisjModel Q M) :=
  decidable_of_iff
    (IsPosDisjModel Q M ∧ ∀ S ∈ M.powerset, IsPosDisjModel Q S → S = M)
    (by simp [IsMinPosDisjModel, Finset.mem_powerset])

/-- **Gelfond–Lifschitz (1991) Disjunctive Stable Model (`IsDisjStableModel P M`):**
`M` is a stable model (answer set) of disjunctive logic program `P` iff `M` is a minimal model of
its Gelfond–Lifschitz reduct `disjReduct P M`. -/
def IsDisjStableModel (P : DisjProg A) (M : Finset A) : Prop :=
  IsMinPosDisjModel (disjReduct P M) M

/-- Decidability of `IsDisjStableModel`. -/
instance (P : DisjProg A) (M : Finset A) : Decidable (IsDisjStableModel P M) :=
  inferInstanceAs (Decidable (IsMinPosDisjModel (disjReduct P M) M))

/-- Every disjunctive stable model is a classical model of `P`. -/
theorem isDisjStableModel_isClassical {P : DisjProg A} {M : Finset A}
    (hM : IsDisjStableModel P M) : IsClassicalDisjModel P M :=
  (isClassicalDisjModel_iff_reduct P M).mpr hM.1

/-- Every disjunctive stable model is a minimal classical model of `P`. -/
theorem isDisjStableModel_minimal_classical {P : DisjProg A} {M S : Finset A}
    (hM : IsDisjStableModel P M) (hS : IsClassicalDisjModel P S) (hsub : S ⊆ M) : S = M := by
  refine hM.2 S hsub ?_
  intro q hq hpos
  rw [mem_disjReduct_iff] at hq
  rcases hq with ⟨r, hrP, hhead, hposEq, hneg⟩
  obtain ⟨h, hh, hhS⟩ := hS r hrP (fun b hb => hpos b (hposEq ▸ hb))
    (fun c hc hcS => hneg c hc (hsub hcS))
  exact ⟨h, hhead ▸ hh, hhS⟩

/-- **Anti-Chain Theorem:** Distinct disjunctive stable models of `P` are incomparable under `⊆`. -/
theorem isDisjStableModel_antichain {P : DisjProg A} {M₁ M₂ : Finset A}
    (h₁ : IsDisjStableModel P M₁) (h₂ : IsDisjStableModel P M₂) (hsub : M₁ ⊆ M₂) : M₁ = M₂ :=
  isDisjStableModel_minimal_classical h₂ (isDisjStableModel_isClassical h₁) hsub

/-- **Single-Head Support Property:** Every atom `a ∈ M` in a disjunctive stable model `M` is
uniquely supported in `M` by some rule `r ∈ P` whose body fires under `M` and whose remaining head
atoms are all absent from `M`. -/
theorem isDisjStableModel_supported {P : DisjProg A} {M : Finset A}
    (hM : IsDisjStableModel P M) {a : A} (ha : a ∈ M) :
    ∃ r ∈ P, a ∈ r.head ∧ (∀ h ∈ r.head, h ≠ a → h ∉ M) ∧
      (∀ b ∈ r.pos, b ∈ M) ∧ (∀ c ∈ r.neg, c ∉ M) := by
  by_contra hnone
  have hS : IsPosDisjModel (disjReduct P M) (M.erase a) := by
    intro q hq hpos
    rw [mem_disjReduct_iff] at hq
    rcases hq with ⟨r, hrP, hhead, hposEq, hneg⟩
    have hposM : ∀ b ∈ r.pos, b ∈ M := fun b hb => (Finset.mem_erase.mp (hpos b (hposEq ▸ hb))).2
    obtain ⟨h, hh, hhM⟩ := (isDisjStableModel_isClassical hM) r hrP hposM hneg
    by_cases hha : h = a
    · subst hha
      by_cases hex : ∃ h' ∈ r.head, h' ≠ h ∧ h' ∈ M
      · obtain ⟨h', hh', hne, hh'M⟩ := hex
        exact ⟨h', hhead ▸ hh', Finset.mem_erase.mpr ⟨hne, hh'M⟩⟩
      · exfalso
        exact hnone ⟨r, hrP, hh, fun h' hh' hne hh'M => hex ⟨h', hh', hne, hh'M⟩, hposM, hneg⟩
    · exact ⟨h, hhead ▸ hh, Finset.mem_erase.mpr ⟨hha, hhM⟩⟩
  have heq : M.erase a = M := hM.2 (M.erase a) (Finset.erase_subset a M) hS
  rw [← heq] at ha
  exact (Finset.mem_erase.mp ha).1 rfl

/-- Embedding normal reducts commutes with `DisjProg.ofNormal`. -/
theorem disjReduct_ofNormal (P : NormalProg A) (M : Finset A) :
    disjReduct (DisjProg.ofNormal P) M = PosDisjProg.ofPos (reduct P M) := by
  unfold disjReduct DisjProg.ofNormal PosDisjProg.ofPos reduct
  rw [List.filter_map, List.map_map, List.map_map]
  rfl

omit [DecidableEq A] in
/-- `IsPosDisjModel` on an embedded positive Horn program coincides with `IsPosModel`. -/
theorem isPosDisjModel_ofPos_iff (Q : PosProg A) (S : Finset A) :
    IsPosDisjModel (PosDisjProg.ofPos Q) S ↔ IsPosModel Q S := by
  simp only [IsPosDisjModel, PosDisjProg.ofPos, PosDisjRule.ofPos, IsPosModel, List.mem_map]
  constructor
  · intro h r hrQ hpos
    obtain ⟨h', hh', hh'S⟩ := h ⟨[r.head], r.pos⟩ ⟨r, hrQ, rfl⟩ hpos
    simp only [List.mem_singleton] at hh'
    exact hh' ▸ hh'S
  · rintro h q ⟨r, hrQ, rfl⟩ hpos
    exact ⟨r.head, List.mem_singleton_self r.head, h r hrQ hpos⟩

/-- **Exact Coincidence on Normal Programs (GL 1991 Proposition 1):**
A finite atom set `M` is a disjunctive stable model of `DisjProg.ofNormal P` iff `M` is a stable
model of `P` under live `PNP.VGRS91WellFoundedAndStableTheorem.IsStableModel`. -/
theorem isDisjStableModel_ofNormal_iff [Fintype A] (P : NormalProg A) (M : Finset A) :
    IsDisjStableModel (DisjProg.ofNormal P) M ↔ IsStableModel P M := by
  unfold IsDisjStableModel IsMinPosDisjModel IsStableModel
  rw [disjReduct_ofNormal]
  simp only [isPosDisjModel_ofPos_iff]
  constructor
  · rintro ⟨hM, hmin⟩
    have hsub : gamma P M ⊆ M := posLFP_subset_of_isPosModel (reduct P M) hM
    exact hmin (gamma P M) hsub (posLFP_isPosModel (reduct P M))
  · intro hgam
    have hpm : IsPosModel (reduct P M) (gamma P M) := posLFP_isPosModel (reduct P M)
    rw [hgam] at hpm
    refine ⟨hpm, fun S hsub hS => ?_⟩
    have hsub2 : gamma P M ⊆ S := posLFP_subset_of_isPosModel (reduct P M) hS
    rw [hgam] at hsub2
    exact Finset.Subset.antisymm hsub hsub2

/-- For a positive disjunctive program `P`, `disjReduct P M` is independent of `M`. -/
theorem disjReduct_of_isPositive {P : DisjProg A} (hpos : IsPositiveDisjProg P) (M : Finset A) :
    disjReduct P M = P.map (fun r => ⟨r.head, r.pos⟩) := by
  unfold disjReduct; congr 1
  exact List.filter_eq_self.mpr fun r hrP => by simp [hpos r hrP]

omit [DecidableEq A] in
/-- Adding an inert self-loop rule `w ← w` does not alter `IsPosDisjModel`. -/
theorem isPosDisjModel_cons_selfLoop (Q : PosDisjProg A) (w : A) (S : Finset A) :
    IsPosDisjModel (⟨[w], [w]⟩ :: Q) S ↔ IsPosDisjModel Q S := by
  constructor
  · intro h q hq; exact h q (List.mem_cons_of_mem _ hq)
  · intro h q hq hpos
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨w, List.mem_singleton_self w, hpos w (List.mem_singleton_self w)⟩
    · exact h q hq' hpos

omit [DecidableEq A] in
/-- Appending a positive disjunctive program preserves `IsPosDisjModel` as a conjunction. -/
theorem isPosDisjModel_append (Q₁ Q₂ : PosDisjProg A) (S : Finset A) :
    IsPosDisjModel (Q₁ ++ Q₂) S ↔ IsPosDisjModel Q₁ S ∧ IsPosDisjModel Q₂ S := by
  constructor
  · intro h
    exact ⟨fun q hq => h q (List.mem_append_left _ hq), fun q hq => h q (List.mem_append_right _ hq)⟩
  · rintro ⟨h₁, h₂⟩ q hq
    rcases List.mem_append.mp hq with hq₁ | hq₂
    · exact h₁ q hq₁
    · exact h₂ q hq₂

end DisjSemantics

/-! ## Section 2: Marek–Truszczyński (1991) Odd-Cycle Boundary and Level-Mapping Theorem -/

section OddCyclesAndLevelMapping

variable {A : Type} [DecidableEq A]

/-- Appends a self-negating constraint rule `w ← pos, ¬neg, ¬w` to a normal program `P`. -/
def addConstraintRule (P : NormalProg A) (w : A) (pos neg : List A) : NormalProg A :=
  ⟨w, pos, w :: neg⟩ :: P

/-- **`w ← ¬w` Self-Negating Constraint Boundary (Marek–Truszczyński 1991):**
If `w` never appears as the head of any rule in `P`, then adding `w ← pos, ¬neg, ¬w` forces `w ∉ M`
and forbids `pos ⊆ M ∧ neg ∩ M = ∅` in every stable model `M`; conversely, any stable model `M` of
`P` with `w ∉ M` violating the constraint body remains a stable model of the extended program. -/
theorem addConstraintRule_iff [Fintype A] (P : NormalProg A) (w : A) (pos neg : List A)
    (hfresh : ∀ r ∈ P, r.head ≠ w) (M : Finset A) :
    IsStableModel (addConstraintRule P w pos neg) M ↔
      IsStableModel P M ∧ w ∉ M ∧ ¬ ((∀ b ∈ pos, b ∈ M) ∧ (∀ c ∈ neg, c ∉ M)) := by
  have hmono : gamma P M ⊆ gamma (addConstraintRule P w pos neg) M :=
    posLFP_mono_prog (fun q hq => by
      rw [mem_reduct_iff] at hq ⊢
      rcases hq with ⟨r, hrP, h1, h2, h3⟩
      exact ⟨r, List.mem_cons_of_mem _ hrP, h1, h2, h3⟩)
  constructor
  · intro hM
    have hwNotM : w ∉ M := by
      intro hwM
      obtain ⟨r, hr, hhead, hneg, _⟩ := (isStableModel_supported hM w).mp hwM
      rcases List.mem_cons.mp hr with rfl | hrP
      · exact hneg w (List.mem_cons_self ..) hwM
      · exact hfresh r hrP hhead
    have hbodyFail : ¬ ((∀ b ∈ pos, b ∈ M) ∧ (∀ c ∈ neg, c ∉ M)) := by
      rintro ⟨hpos, hneg⟩
      have hcl := isStableModel_isClassicalModel hM
      have hwM : w ∈ M := hcl ⟨w, pos, w :: neg⟩ (List.mem_cons_self ..) hpos (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hwNotM
        · exact hneg c hc')
      exact hwNotM hwM
    have hsubM : gamma P M ⊆ M := hmono.trans (le_of_eq hM)
    have hstP : IsStableModel P M := by
      unfold IsStableModel
      apply Finset.Subset.antisymm hsubM
      calc M = gamma (addConstraintRule P w pos neg) M := hM.symm
        _ ⊆ gamma P M := by
            refine gamma_le_of_prefix (addConstraintRule P w pos neg) M ?_
            intro a ha
            rw [mem_posTP_reduct_iff] at ha
            rcases ha with ⟨r, hr, rfl, hneg, hpos⟩
            rcases List.mem_cons.mp hr with rfl | hrP
            · exact (hbodyFail ⟨fun b hb => hsubM (hpos b hb),
                fun c hc => hneg c (List.mem_cons_of_mem _ hc)⟩).elim
            · rw [← posTP_reduct_gamma P M]
              exact (mem_posTP_reduct_iff P M (gamma P M) r.head).mpr ⟨r, hrP, rfl, hneg, hpos⟩
    exact ⟨hstP, hwNotM, hbodyFail⟩
  · rintro ⟨hM, hwNotM, hbodyFail⟩
    unfold IsStableModel
    apply Finset.Subset.antisymm
    · refine gamma_le_of_prefix (addConstraintRule P w pos neg) M ?_
      intro a ha
      rw [mem_posTP_reduct_iff] at ha
      rcases ha with ⟨r, hr, rfl, hneg, hpos⟩
      rcases List.mem_cons.mp hr with rfl | hrP
      · exact (hbodyFail ⟨hpos, fun c hc => hneg c (List.mem_cons_of_mem _ hc)⟩).elim
      · exact isStableModel_isClassicalModel hM r hrP hpos hneg
    · exact (le_of_eq hM.symm).trans hmono

/-- Canonical `n`-atom negative cycle normal program: `i ← ¬((i + 1) % n)` for `i : Fin n`. -/
def negCycleProg (n : ℕ) : NormalProg (Fin n) :=
  (List.finRange n).map fun i =>
    ⟨i, [], [⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩]⟩

private theorem mem_negCycleProg_iff {n : ℕ} (r : NormalRule (Fin n)) :
    r ∈ negCycleProg n ↔
      ∃ i : Fin n,
        r = ⟨i, [], [⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩]⟩ := by
  simp [negCycleProg, eq_comm]

private theorem negCycle_step_iff {n : ℕ} (M : Finset (Fin n)) (hM : IsStableModel (negCycleProg n) M)
    (i : Fin n) :
    i ∈ M ↔
      (⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ : Fin n) ∉ M := by
  rw [isStableModel_supported hM i]
  constructor
  · rintro ⟨r, hr, hhead, hneg, _⟩
    obtain ⟨j, rfl⟩ := (mem_negCycleProg_iff r).mp hr
    simp only at hhead; subst hhead
    exact hneg _ (List.mem_singleton_self _)
  · intro hnot
    refine ⟨⟨i, [], [⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩]⟩,
      (mem_negCycleProg_iff _).mpr ⟨i, rfl⟩, rfl, ?_, fun _ hb => (List.not_mem_nil hb).elim⟩
    intro c hc; rw [List.mem_singleton.mp hc]; exact hnot

private theorem negCycle_parity {n : ℕ} (hn : 0 < n) (M : Finset (Fin n))
    (hM : IsStableModel (negCycleProg n) M) :
    ∀ k : ℕ, (⟨k % n, Nat.mod_lt k hn⟩ ∈ M) ↔ (if k % 2 = 0 then (⟨0, hn⟩ ∈ M) else (⟨0, hn⟩ ∉ M)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := negCycle_step_iff M hM ⟨k % n, Nat.mod_lt k hn⟩
    have hmod : (k % n + 1) % n = (k + 1) % n := by simp [Nat.add_mod]
    have hfin : (⟨(k % n + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨(k + 1) % n, Nat.mod_lt _ hn⟩ :=
      Fin.ext hmod
    rw [hfin] at hstep
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp only [hk, ↓reduceIte] at ih
      simp only [hk1, show ¬(1 = 0) by decide, ↓reduceIte]; tauto
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk, ↓reduceIte] at ih
      simp only [hk1, ↓reduceIte]; tauto

/-- **Odd Negative-Cycle Boundary (`oddNegCycle_no_stableModel`):**
Every odd negative cycle `i ← ¬((i + 1) % (2k + 1))` has zero stable models. -/
theorem oddNegCycle_no_stableModel (k : ℕ) (M : Finset (Fin (2 * k + 1))) :
    ¬ IsStableModel (negCycleProg (2 * k + 1)) M := by
  intro hM
  have hn : 0 < 2 * k + 1 := by omega
  have h := negCycle_parity hn M hM (2 * k + 1)
  have hmod0 : (2 * k + 1) % (2 * k + 1) = 0 := Nat.mod_self _
  have hodd : (2 * k + 1) % 2 = 1 := by omega
  have hfin : (⟨(2 * k + 1) % (2 * k + 1), Nat.mod_lt _ hn⟩ : Fin (2 * k + 1)) = ⟨0, hn⟩ :=
    Fin.ext hmod0
  rw [hfin] at h
  simp only [hodd, show ¬(1 = 0) by decide, ↓reduceIte] at h
  tauto

/-- **Even Negative-Cycle Contrast (`evenNegCycle_two_stableModels`):**
Every even negative cycle of length `2(k + 1)` admits two distinct stable models (even vs. odd
indices). -/
theorem evenNegCycle_two_stableModels (k : ℕ) :
    let n := 2 * (k + 1)
    let M₀ : Finset (Fin n) := Finset.univ.filter (fun i => i.val % 2 = 0)
    let M₁ : Finset (Fin n) := Finset.univ.filter (fun i => i.val % 2 = 1)
    M₀ ≠ M₁ ∧ IsStableModel (negCycleProg n) M₀ ∧ IsStableModel (negCycleProg n) M₁ := by
  intro n M₀ M₁
  have hn : 0 < n := by omega
  have hne : M₀ ≠ M₁ := by
    intro heq
    have h0 : (⟨0, hn⟩ : Fin n) ∈ M₀ := by simp [M₀]
    rw [heq] at h0; simp [M₁] at h0
  have hcheck : ∀ (p : ℕ), p < 2 →
      IsStableModel (negCycleProg n) (Finset.univ.filter (fun i : Fin n => i.val % 2 = p)) := by
    intro p hp
    set Mp : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val % 2 = p)
    have hsucc : ∀ i : Fin n, ((i.val + 1) % n) % 2 = p ↔ i.val % 2 ≠ p := by
      intro i
      by_cases hlast : i.val + 1 = n
      · have hmod : (i.val + 1) % n = 0 := by rw [hlast, Nat.mod_self]
        have hi : i.val % 2 = 1 := by omega
        rw [hmod, hi]; omega
      · have hlt : i.val + 1 < n := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
    unfold IsStableModel
    apply Finset.Subset.antisymm
    · refine gamma_le_of_prefix (negCycleProg n) Mp ?_
      intro a ha
      rw [mem_posTP_reduct_iff] at ha
      rcases ha with ⟨r, hr, hhead, hneg, _⟩
      obtain ⟨i, rfl⟩ := (mem_negCycleProg_iff r).mp hr
      simp only at hhead; subst hhead
      have hnmem : (⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) ∉ Mp :=
        hneg _ (List.mem_singleton_self _)
      simp only [Mp, Finset.mem_filter, Finset.mem_univ, true_and] at hnmem ⊢
      have := hsucc i; omega
    · intro a ha
      rw [← posTP_reduct_gamma (negCycleProg n) Mp]
      refine (mem_posTP_reduct_iff (negCycleProg n) Mp (gamma (negCycleProg n) Mp) a).mpr
        ⟨⟨a, [], [⟨(a.val + 1) % n, Nat.mod_lt _ hn⟩]⟩,
          (mem_negCycleProg_iff _).mpr ⟨a, rfl⟩, rfl, ?_, fun _ hb => (List.not_mem_nil hb).elim⟩
      intro c hc hcM
      rw [List.mem_singleton.mp hc] at hcM
      simp only [Mp, Finset.mem_filter, Finset.mem_univ, true_and] at ha hcM
      exact (hsucc a).mp hcM ha
  exact ⟨hne, hcheck 0 (by decide), hcheck 1 (by decide)⟩

private theorem posTP_iter_subset_posLFP [Fintype A] (Q : PosProg A) (t : ℕ) :
    (posTP Q)^[t] ∅ ⊆ posLFP Q := by
  induction t with
  | zero => exact Finset.empty_subset _
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← posLFP_fixed Q]
    exact posTP_mono Q ih

/-- Sufficient half of the level-mapping characterization without requiring an explicit upper bound
on `lvl`: any `ℕ`-valued strict derivation ranking on a classical model certifies stability. -/
theorem isStableModel_of_model_and_levelMap [Fintype A] {P : NormalProg A} {M : Finset A}
    (hcl : IsClassicalModel P M) (lvl : A → ℕ)
    (hsupp : ∀ a ∈ M, ∃ r ∈ P, r.head = a ∧ (∀ c ∈ r.neg, c ∉ M) ∧
      ∀ b ∈ r.pos, b ∈ M ∧ lvl b < lvl a) :
    IsStableModel P M := by
  unfold IsStableModel
  apply Finset.Subset.antisymm
  · exact gamma_le_of_prefix P M ((isClassicalModel_iff_posTP_reduct_subset P M).mp hcl)
  · have hstrong : ∀ n : ℕ, ∀ a ∈ M, lvl a < n → a ∈ gamma P M := by
      intro n
      induction n with
      | zero => intro a _ hlt; exact (Nat.not_lt_zero _ hlt).elim
      | succ n ih =>
        intro a ha hlt
        obtain ⟨r, hrP, hhead, hneg, hpos⟩ := hsupp a ha
        rw [← posTP_reduct_gamma P M]
        refine (mem_posTP_reduct_iff P M (gamma P M) a).mpr ⟨r, hrP, hhead, hneg, fun b hb => ?_⟩
        obtain ⟨hbM, hblt⟩ := hpos b hb
        exact ih b hbM (by omega)
    intro a ha
    exact hstrong (lvl a + 1) a ha (Nat.lt_succ_self _)

/-- **Finite Level-Mapping Characterization of Normal Stable Models (Marek–Truszczyński 1991 /
Fages 1994):**
A finite atom set `M` is a stable model of a ground normal logic program `P` iff `M` is a classical
model of `P` and admits a strict derivation-level witness `lvl : A → ℕ` bounded by `|A|` such that
every `a ∈ M` is derived by some rule `r ∈ P` whose negative body is disjoint from `M` and whose
positive body atoms all lie in `M` at strictly lower level (`lvl b < lvl a`). -/
theorem isStableModel_iff_model_and_levelMap [Fintype A] (P : NormalProg A) (M : Finset A) :
    IsStableModel P M ↔
      IsClassicalModel P M ∧
      ∃ lvl : A → ℕ, (∀ a : A, lvl a < Fintype.card A) ∧
        ∀ a ∈ M, ∃ r ∈ P, r.head = a ∧ (∀ c ∈ r.neg, c ∉ M) ∧
          ∀ b ∈ r.pos, b ∈ M ∧ lvl b < lvl a := by
  classical
  constructor
  · intro hM
    refine ⟨isStableModel_isClassicalModel hM, ?_⟩
    set Q := reduct P M
    have hM_eq : (posTP Q)^[Fintype.card A] ∅ = M := hM
    have hex : ∀ a ∈ M, ∃ t : ℕ, a ∈ (posTP Q)^[t + 1] ∅ := by
      intro a ha
      have hcard : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
      refine ⟨Fintype.card A - 1, ?_⟩
      rw [Nat.sub_add_cancel hcard]
      exact hM_eq.symm ▸ ha
    let lvl : A → ℕ := fun a =>
      if h : a ∈ M then Nat.find (hex a h) else 0
    have hlvl_lt : ∀ a : A, lvl a < Fintype.card A := by
      intro a
      have hcard : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
      by_cases ha : a ∈ M
      · simp only [lvl, ha, ↓reduceDIte]
        have hle : Nat.find (hex a ha) ≤ Fintype.card A - 1 :=
          Nat.find_min' (hex a ha) (by rw [Nat.sub_add_cancel hcard]; exact hM_eq.symm ▸ ha)
        omega
      · simp only [lvl, ha, ↓reduceDIte]; exact hcard
    refine ⟨lvl, hlvl_lt, fun a ha => ?_⟩
    set t := Nat.find (hex a ha)
    have hat : a ∈ (posTP Q)^[t + 1] ∅ := Nat.find_spec (hex a ha)
    rw [Function.iterate_succ_apply'] at hat
    rw [mem_posTP_reduct_iff] at hat
    rcases hat with ⟨r, hrP, hhead, hneg, hpos⟩
    refine ⟨r, hrP, hhead, hneg, fun b hb => ?_⟩
    have hbt : b ∈ (posTP Q)^[t] ∅ := hpos b hb
    have hbM : b ∈ M := hM_eq ▸ posTP_iter_subset_posLFP Q t hbt
    refine ⟨hbM, ?_⟩
    have htpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with ht0 | htp
      · rw [ht0] at hbt; exact (Finset.notMem_empty b hbt).elim
      · exact htp
    have hble : Nat.find (hex b hbM) ≤ t - 1 :=
      Nat.find_min' (hex b hbM) (by rwa [Nat.sub_add_cancel htpos])
    simp only [lvl, ha, hbM, ↓reduceDIte]
    omega
  · rintro ⟨hcl, lvl, _, hsupp⟩
    exact isStableModel_of_model_and_levelMap hcl lvl hsupp

end OddCyclesAndLevelMapping

/-! ## Section 3: Unified Fixed-Width Binary Codec for Ground Disjunctive & Normal Programs -/

/-- A raw fixed-width ground disjunctive rule whose head, positive body, and negative body are
lists of optional zero-based atom indices (`none` = unused slot, `some v` = atom `v`). -/
structure RawDisjRule where
  /- Optional head atom slots. -/
  head : List (Option ℕ)
  /- Optional positive body atom slots. -/
  pos : List (Option ℕ)
  /- Optional negative body atom slots. -/
  neg : List (Option ℕ)
  deriving DecidableEq, Repr

/-- A concrete ground disjunctive logic program instance with uniform slot widths
`(headWidth, posWidth, negWidth)` and fixed `atomWidth`-bit atom indices over `Fin numAtoms`. -/
structure DisjProgInst where
  /- Number of ground atoms `N` in the Herbrand base `Fin N`. -/
  numAtoms : ℕ
  /- Fixed bit-width `W` for encoding atom indices in LSB-first binary. -/
  atomWidth : ℕ
  /- Fixed number of head slots `H` per rule. -/
  headWidth : ℕ
  /- Fixed number of positive body slots `P` per rule. -/
  posWidth : ℕ
  /- Fixed number of negative body slots `Q` per rule. -/
  negWidth : ℕ
  /- List of ground rules. -/
  rules : List RawDisjRule
  deriving DecidableEq, Repr

/-- Well-formedness of a `DisjProgInst`: every rule matches `(headWidth, posWidth, negWidth)` and
every present atom index `v` satisfies `v < numAtoms` and `v < 2 ^ atomWidth`. -/
def DisjProgInst.WellFormed (inst : DisjProgInst) : Prop :=
  ∀ r ∈ inst.rules,
    r.head.length = inst.headWidth ∧
    r.pos.length = inst.posWidth ∧
    r.neg.length = inst.negWidth ∧
    (∀ o ∈ r.head ++ r.pos ++ r.neg, ∀ v, o = some v → v < inst.numAtoms ∧ v < 2 ^ inst.atomWidth)

/-- A `DisjProgInst` is **normal** iff `headWidth = 1` and every rule has a present singleton head. -/
def DisjProgInst.IsNormal (inst : DisjProgInst) : Prop :=
  inst.headWidth = 1 ∧ ∀ r ∈ inst.rules, ∃ a, r.head = [some a]

/-- Decidability of `DisjProgInst.IsNormal`. -/
instance (inst : DisjProgInst) : Decidable inst.IsNormal :=
  decidable_of_iff
    (inst.headWidth = 1 ∧
      (inst.rules.all fun r => match r.head with | [some _] => true | _ => false) = true)
    (by
      unfold DisjProgInst.IsNormal
      simp only [List.all_eq_true]
      refine and_congr_right fun _ => forall_congr' fun r => imp_congr_right fun _ => ?_
      cases r.head with
      | nil => simp
      | cons o os =>
        cases o <;> cases os <;> simp)

/-- Converts a list of optional atom indices to `List (Fin N)`, retaining every index `< N`. -/
def toFinAtoms (N : ℕ) (xs : List (Option ℕ)) : List (Fin N) :=
  xs.filterMap fun o =>
    match o with
    | none => none
    | some v => if h : v < N then some ⟨v, h⟩ else none

/-- Membership characterization for `toFinAtoms N xs`. -/
theorem mem_toFinAtoms_iff (N : ℕ) (xs : List (Option ℕ)) (a : Fin N) :
    a ∈ toFinAtoms N xs ↔ some a.val ∈ xs := by
  simp only [toFinAtoms, List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, hsome⟩
    cases o with
    | none => simp at hsome
    | some v =>
      simp only at hsome
      split_ifs at hsome with hlt
      · simp only [Option.some.injEq] at hsome; subst hsome; exact ho
  · intro hmem
    exact ⟨some a.val, hmem, by simp [a.isLt]⟩

/-- Semantic ground disjunctive logic program `DisjProg (Fin inst.numAtoms)` denoted by `inst`. -/
def DisjProgInst.toDisjProg (inst : DisjProgInst) : DisjProg (Fin inst.numAtoms) :=
  inst.rules.map fun r =>
    ⟨toFinAtoms inst.numAtoms r.head, toFinAtoms inst.numAtoms r.pos, toFinAtoms inst.numAtoms r.neg⟩

/-- Semantic ground normal logic program `NormalProg (Fin inst.numAtoms)` denoted by a normal
`DisjProgInst`. -/
def DisjProgInst.toNormalProg (inst : DisjProgInst) : NormalProg (Fin inst.numAtoms) :=
  inst.rules.filterMap fun r =>
    match r.head with
    | [some v] =>
      if h : v < inst.numAtoms then
        some ⟨⟨v, h⟩, toFinAtoms inst.numAtoms r.pos, toFinAtoms inst.numAtoms r.neg⟩
      else none
    | _ => none

/-- For every well-formed normal `DisjProgInst`, embedding `inst.toNormalProg` recovers
`inst.toDisjProg` verbatim. -/
theorem DisjProgInst.ofNormal_toNormalProg {inst : DisjProgInst}
    (hwf : inst.WellFormed) (hnorm : inst.IsNormal) :
    DisjProg.ofNormal inst.toNormalProg = inst.toDisjProg := by
  unfold DisjProg.ofNormal DisjProgInst.toNormalProg DisjProgInst.toDisjProg
  have haux : ∀ rs : List RawDisjRule,
      (∀ r ∈ rs, (∃ a, r.head = [some a]) ∧
        ∀ o ∈ r.head, ∀ v, o = some v → v < inst.numAtoms) →
      (rs.filterMap fun r =>
        match r.head with
        | [some v] =>
          if h : v < inst.numAtoms then
            some ⟨⟨v, h⟩, toFinAtoms inst.numAtoms r.pos, toFinAtoms inst.numAtoms r.neg⟩
          else none
        | _ => none).map DisjRule.ofNormal =
      rs.map fun r =>
        ⟨toFinAtoms inst.numAtoms r.head, toFinAtoms inst.numAtoms r.pos, toFinAtoms inst.numAtoms r.neg⟩ := by
    intro rs hrs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have hr := hrs r (List.mem_cons_self ..)
      obtain ⟨a, hhead⟩ := hr.1
      have ha : a < inst.numAtoms := hr.2 (some a) (by simp [hhead]) a rfl
      simp only [List.filterMap_cons, hhead, ha, ↓reduceDIte, List.map_cons, DisjRule.ofNormal,
        toFinAtoms, List.filterMap_nil]
      exact congrArg (List.cons _) (ih fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
  exact haux inst.rules fun r hr =>
    ⟨hnorm.2 r hr, fun o ho v hv => ((hwf r hr).2.2.2 o (by simp [ho]) v hv).1⟩

/-- Converts an `N`-bit word into a `Finset (Fin N)`. -/
def wordToFinset (N : ℕ) (w : Word) : Finset (Fin N) :=
  Finset.univ.filter fun i => w.getD i.val false = true

/-- Converts a `Finset (Fin N)` into its exact-length `N`-bit characteristic word. -/
def finsetToWord (N : ℕ) (S : Finset (Fin N)) : Word :=
  (List.finRange N).map fun i => decide (i ∈ S)

/-- Membership law for `wordToFinset`. -/
@[simp] theorem mem_wordToFinset_iff (N : ℕ) (w : Word) (i : Fin N) :
    i ∈ wordToFinset N w ↔ w.getD i.val false = true := by
  simp [wordToFinset]

/-- Exact length of `finsetToWord N S` is `N`. -/
@[simp] theorem finsetToWord_length (N : ℕ) (S : Finset (Fin N)) :
    (finsetToWord N S).length = N := by
  simp [finsetToWord]

/-- Indexing law for `finsetToWord N S`. -/
theorem finsetToWord_getD (N : ℕ) (S : Finset (Fin N)) (i : Fin N) :
    (finsetToWord N S).getD i.val false = decide (i ∈ S) := by
  simp only [finsetToWord, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp : i.val < (List.finRange N).length),
    List.getElem_finRange, Option.map_some, Option.getD_some]
  congr 2

/-- Exact round-trip law: `wordToFinset N (finsetToWord N S) = S`. -/
@[simp] theorem wordToFinset_finsetToWord (N : ℕ) (S : Finset (Fin N)) :
    wordToFinset N (finsetToWord N S) = S := by
  ext i
  rw [mem_wordToFinset_iff, finsetToWord_getD]
  simp

/-- Exact round-trip law: `finsetToWord N (wordToFinset N w) = w` when `w.length = N`. -/
theorem finsetToWord_wordToFinset {N : ℕ} {w : Word} (hw : w.length = N) :
    finsetToWord N (wordToFinset N w) = w := by
  apply List.ext_getElem
  · simp [hw]
  · intro i hi₁ hi₂
    have hiN : i < N := by omega
    have hget : (finsetToWord N (wordToFinset N w))[i] =
        (finsetToWord N (wordToFinset N w)).getD i false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁]
    rw [hget, finsetToWord_getD N (wordToFinset N w) ⟨i, hiN⟩]
    simp only [mem_wordToFinset_iff, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi₂, Option.getD_some]
    cases w[i] <;> decide

/-- Encodes one optional atom slot in `W + 1` bits: `false :: 0^W` for `none`,
`true :: natToBits W v` for `some v`. -/
def encodeSlot (W : ℕ) : Option ℕ → Word
  | none => false :: List.replicate W false
  | some v => true :: natToBits W v

/-- Exact length of `encodeSlot W o` is `W + 1`. -/
@[simp] theorem encodeSlot_length (W : ℕ) (o : Option ℕ) : (encodeSlot W o).length = W + 1 := by
  cases o <;> simp [encodeSlot]

/-- Decodes one optional atom slot from a `(W + 1)`-bit slice. -/
def decodeSlot (W : ℕ) (bits : Word) : Option ℕ :=
  if bits.headD false then some (bitsToNat ((bits.drop 1).take W)) else none

/-- Round-trip law for `decodeSlot W (encodeSlot W o)`. -/
theorem decodeSlot_encodeSlot {W : ℕ} {o : Option ℕ}
    (hb : ∀ v, o = some v → v < 2 ^ W) :
    decodeSlot W (encodeSlot W o) = o := by
  cases o with
  | none => rfl
  | some v =>
    have hv := hb v rfl
    simp [encodeSlot, decodeSlot, List.take_of_length_le (by simp : (natToBits W v).length ≤ W),
      bitsToNat_natToBits_of_lt hv]

/-- Upper bound `bitsToNat bs < 2 ^ bs.length`. -/
theorem bitsToNat_lt_two_pow : ∀ bs : Word, bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt_two_pow bs
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Right-padding with `false` preserves `bitsToNat`. -/
theorem bitsToNat_append_replicate_false (bs : Word) (k : ℕ) :
    bitsToNat (bs ++ List.replicate k false) = bitsToNat bs := by
  induction bs with
  | nil =>
    rw [List.nil_append]
    induction k with
    | zero => rfl
    | succ k ihk => simp [List.replicate_succ, bitsToNat, ihk]
  | cons b bs ih =>
    simp [bitsToNat, ih]

/-- `bitsToNat (fixWidth m bs) = bitsToNat bs` whenever `bs.length ≤ m`. -/
theorem bitsToNat_fixWidth {m : ℕ} {bs : Word} (h : bs.length ≤ m) :
    bitsToNat (fixWidth m bs) = bitsToNat bs := by
  unfold fixWidth
  rw [List.take_of_length_le h, bitsToNat_append_replicate_false]

/-- Decodes `k` consecutive `(W + 1)`-bit slots from `bits`. -/
def decodeSlots (W : ℕ) : ℕ → Word → List (Option ℕ)
  | 0, _ => []
  | k + 1, bits => decodeSlot W (bits.take (W + 1)) :: decodeSlots W k (bits.drop (W + 1))

/-- Length of `decodeSlots W k bits` is always `k`. -/
@[simp] theorem decodeSlots_length (W : ℕ) : ∀ (k : ℕ) (bits : Word), (decodeSlots W k bits).length = k
  | 0, _ => rfl
  | k + 1, bits => by simp [decodeSlots, decodeSlots_length W k]

/-- Round-trip law for `decodeSlots` on encoded slots. -/
theorem decodeSlots_encodeSlots (W : ℕ) : ∀ (os : List (Option ℕ)),
    (∀ o ∈ os, ∀ v, o = some v → v < 2 ^ W) →
    decodeSlots W os.length (os.flatMap (encodeSlot W)) = os
  | [], _ => rfl
  | o :: os, h => by
    have ho := h o (List.mem_cons_self ..)
    have hos := decodeSlots_encodeSlots W os fun o' ho' => h o' (List.mem_cons_of_mem _ ho')
    simp only [List.length_cons, decodeSlots, List.flatMap_cons]
    have hlen : (encodeSlot W o).length = W + 1 := encodeSlot_length W o
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, decodeSlot_encodeSlot ho, hos]

/-- Encodes a single `RawDisjRule` as `head ++ pos ++ neg` slots. -/
def encodeRawRule (W : ℕ) (r : RawDisjRule) : Word :=
  (r.head ++ r.pos ++ r.neg).flatMap (encodeSlot W)

/-- Exact bit-length of `encodeRawRule W r`. -/
theorem encodeRawRule_length (W : ℕ) (r : RawDisjRule) :
    (encodeRawRule W r).length = (r.head.length + r.pos.length + r.neg.length) * (W + 1) := by
  have haux : ∀ os : List (Option ℕ), (os.flatMap (encodeSlot W)).length = os.length * (W + 1) := by
    intro os
    induction os with
    | nil => simp
    | cons o os ih => simp [List.flatMap_cons, ih, Nat.succ_mul]; omega
  rw [encodeRawRule, haux, List.length_append, List.length_append]

/-- Decodes a single `RawDisjRule` of slot widths `(H, P, Q)` from `bits`. -/
def decodeRawRule (W H P Q : ℕ) (bits : Word) : RawDisjRule :=
  let sw := W + 1
  let hBits := bits.take (H * sw)
  let pBits := (bits.drop (H * sw)).take (P * sw)
  let qBits := (bits.drop ((H + P) * sw)).take (Q * sw)
  ⟨decodeSlots W H hBits, decodeSlots W P pBits, decodeSlots W Q qBits⟩

/-- Round-trip law for `decodeRawRule W H P Q (encodeRawRule W r)`. -/
theorem decodeRawRule_encodeRawRule {W H P Q : ℕ} {r : RawDisjRule}
    (hh : r.head.length = H) (hp : r.pos.length = P) (hq : r.neg.length = Q)
    (hb : ∀ o ∈ r.head ++ r.pos ++ r.neg, ∀ v, o = some v → v < 2 ^ W) :
    decodeRawRule W H P Q (encodeRawRule W r) = r := by
  have hlenFlat : ∀ os : List (Option ℕ), (os.flatMap (encodeSlot W)).length = os.length * (W + 1) := by
    intro os; induction os with
    | nil => simp
    | cons o os ih => simp [List.flatMap_cons, ih, Nat.succ_mul]; omega
  set hs := r.head.flatMap (encodeSlot W)
  set ps := r.pos.flatMap (encodeSlot W)
  set qs := r.neg.flatMap (encodeSlot W)
  have hhs : hs.length = H * (W + 1) := by rw [hlenFlat, hh]
  have hps : ps.length = P * (W + 1) := by rw [hlenFlat, hp]
  have hqs : qs.length = Q * (W + 1) := by rw [hlenFlat, hq]
  have hflat : encodeRawRule W r = hs ++ ps ++ qs := by
    simp [encodeRawRule, hs, ps, qs, List.flatMap_append]
  have ht1 : (hs ++ ps ++ qs).take (H * (W + 1)) = hs := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hd1 : (hs ++ ps ++ qs).drop (H * (W + 1)) = ps ++ qs := by
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append]
  have ht2 : (ps ++ qs).take (P * (W + 1)) = ps := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hd2 : (hs ++ ps ++ qs).drop ((H + P) * (W + 1)) = qs := by
    have hhp : (hs ++ ps).length = (H + P) * (W + 1) := by
      rw [List.length_append, hhs, hps, Nat.add_mul]
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  have ht3 : qs.take (Q * (W + 1)) = qs := List.take_of_length_le (by omega)
  dsimp only [decodeRawRule]
  rw [hflat, ht1, hd1, ht2, hd2, ht3]
  have dH : decodeSlots W H hs = r.head := hh ▸ decodeSlots_encodeSlots W r.head
    (fun o ho => hb o (by simp [ho]))
  have dP : decodeSlots W P ps = r.pos := hp ▸ decodeSlots_encodeSlots W r.pos
    (fun o ho => hb o (by simp [ho]))
  have dQ : decodeSlots W Q qs = r.neg := hq ▸ decodeSlots_encodeSlots W r.neg
    (fun o ho => hb o (by simp [ho]))
  cases r; simp only [dH, dP, dQ]

/-- Decodes `R` consecutive rules of widths `(W, H, P, Q)` from `bodyW`. -/
def decodeRawRules (W H P Q : ℕ) : ℕ → Word → List RawDisjRule
  | 0, _ => []
  | R + 1, bodyW =>
    let rwBits := (H + P + Q) * (W + 1)
    decodeRawRule W H P Q (bodyW.take rwBits) :: decodeRawRules W H P Q R (bodyW.drop rwBits)

/-- Length of `decodeRawRules W H P Q R bodyW` is `R`. -/
@[simp] theorem decodeRawRules_length (W H P Q : ℕ) :
    ∀ (R : ℕ) (bodyW : Word), (decodeRawRules W H P Q R bodyW).length = R
  | 0, _ => rfl
  | R + 1, bodyW => by simp [decodeRawRules, decodeRawRules_length W H P Q R]

/-- Every rule decoded by `decodeRawRules` has exact section lengths `(H, P, Q)` and values `< 2^W`. -/
theorem decodeRawRules_mem_spec (W H P Q : ℕ) :
    ∀ (R : ℕ) (bodyW : Word) (r : RawDisjRule),
      r ∈ decodeRawRules W H P Q R bodyW →
      r.head.length = H ∧ r.pos.length = P ∧ r.neg.length = Q ∧
      ∀ o ∈ r.head ++ r.pos ++ r.neg, ∀ v, o = some v → v < 2 ^ W := by
  have hslotLt : ∀ (k : ℕ) (bits : Word) (o : Option ℕ),
      o ∈ decodeSlots W k bits → ∀ v, o = some v → v < 2 ^ W := by
    intro k; induction k with
    | zero => intro _ _ ho; exact (List.not_mem_nil ho).elim
    | succ k ih =>
      intro bits o ho v hv
      rcases List.mem_cons.mp ho with rfl | ho'
      · unfold decodeSlot at hv
        split_ifs at hv with hb
        · simp only [Option.some.injEq] at hv; subst hv
          exact Nat.lt_of_lt_of_le (bitsToNat_lt_two_pow _)
            (Nat.pow_le_pow_right (by decide) (by simp))
      · exact ih _ o ho' v hv
  intro R; induction R with
  | zero => intro _ _ hr; exact (List.not_mem_nil hr).elim
  | succ R ih =>
    intro bodyW r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · refine ⟨decodeSlots_length .., decodeSlots_length .., decodeSlots_length .., ?_⟩
      intro o ho v hv
      simp only [decodeRawRule, List.mem_append] at ho
      rcases ho with (ho | ho) | ho
      · exact hslotLt _ _ o ho v hv
      · exact hslotLt _ _ o ho v hv
      · exact hslotLt _ _ o ho v hv
    · exact ih _ r hr'

/-- Round-trip law for `decodeRawRules` on encoded rule lists. -/
theorem decodeRawRules_encodeRawRules (W H P Q : ℕ) :
    ∀ rs : List RawDisjRule,
      (∀ r ∈ rs, r.head.length = H ∧ r.pos.length = P ∧ r.neg.length = Q ∧
        ∀ o ∈ r.head ++ r.pos ++ r.neg, ∀ v, o = some v → v < 2 ^ W) →
      decodeRawRules W H P Q rs.length (rs.flatMap (encodeRawRule W)) = rs
  | [], _ => rfl
  | r :: rs, h => by
    have hr := h r (List.mem_cons_self ..)
    have hrs := decodeRawRules_encodeRawRules W H P Q rs fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    simp only [List.length_cons, decodeRawRules, List.flatMap_cons]
    have hlen : (encodeRawRule W r).length = (H + P + Q) * (W + 1) := by
      rw [encodeRawRule_length, hr.1, hr.2.1, hr.2.2.1]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, decodeRawRule_encodeRawRule hr.1 hr.2.1 hr.2.2.1 hr.2.2.2, hrs]

/-- Checks whether every present atom index in `rs` is strictly `< N`. -/
def allAtomsLt (N : ℕ) (rs : List RawDisjRule) : Bool :=
  rs.all fun r => (r.head ++ r.pos ++ r.neg).all fun o =>
    match o with
    | none => true
    | some v => decide (v < N)

/-- Linear fixed-width binary encoding of a `DisjProgInst`. -/
def encodeDisjProg (inst : DisjProgInst) : Word :=
  let hdr1 := pairWord (List.replicate inst.numAtoms true) (List.replicate inst.atomWidth true)
  let hdr2 := pairWord (List.replicate inst.headWidth true)
    (pairWord (List.replicate inst.posWidth true) (List.replicate inst.negWidth true))
  let hdr := pairWord hdr1 hdr2
  let bodyPair := pairWord (List.replicate inst.rules.length true)
    (inst.rules.flatMap (encodeRawRule inst.atomWidth))
  pairWord hdr bodyPair

/-- Exact inverse decoder for `encodeDisjProg`; returns `none` on malformed inputs or out-of-range
atom indices (`v ≥ numAtoms`). -/
def decodeDisjProg (w : Word) : Option DisjProgInst :=
  match unpairWord w with
  | none => none
  | some (hdr, bodyPair) =>
    match unpairWord hdr, unpairWord bodyPair with
    | some (hdr1, hdr2), some (rUnary, bodyW) =>
      match unpairWord hdr1, unpairWord hdr2 with
      | some (nUnary, wUnary), some (hUnary, pqPair) =>
        match unpairWord pqPair with
        | some (pUnary, qUnary) =>
          let N := nUnary.length; let W := wUnary.length
          let H := hUnary.length; let P := pUnary.length; let Q := qUnary.length
          let R := rUnary.length
          if nUnary.all (· == true) && wUnary.all (· == true) &&
              hUnary.all (· == true) && pUnary.all (· == true) &&
              qUnary.all (· == true) && rUnary.all (· == true) &&
              decide (bodyW.length = R * ((H + P + Q) * (W + 1))) then
            let rs := decodeRawRules W H P Q R bodyW
            if allAtomsLt N rs then
              some ⟨N, W, H, P, Q, rs⟩
            else none
          else none
        | none => none
      | _, _ => none
    | _, _ => none

/-- Helper: if `u.all (· == true) = true`, then `u = List.replicate u.length true`. -/
theorem eq_replicate_true_of_all {u : Word} (h : u.all (· == true) = true) :
    u = List.replicate u.length true := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, List.length_cons, List.replicate_succ]
    exact congrArg (List.cons true) (ih h.2)

/-- **Structural Unpacking Law for `decodeDisjProg`:**
`decodeDisjProg w = some inst` iff `w` has the exact nested `pairWord` header with unary fields
and body word `bodyW` decoding to `inst.rules` with all present atoms `< inst.numAtoms`. -/
theorem decodeDisjProg_eq_some_iff (w : Word) (inst : DisjProgInst) :
    decodeDisjProg w = some inst ↔
      ∃ bodyW : Word,
        w = pairWord
              (pairWord (pairWord (List.replicate inst.numAtoms true) (List.replicate inst.atomWidth true))
                (pairWord (List.replicate inst.headWidth true)
                  (pairWord (List.replicate inst.posWidth true) (List.replicate inst.negWidth true))))
              (pairWord (List.replicate inst.rules.length true) bodyW) ∧
        bodyW.length =
          inst.rules.length * ((inst.headWidth + inst.posWidth + inst.negWidth) * (inst.atomWidth + 1)) ∧
        inst.rules =
          decodeRawRules inst.atomWidth inst.headWidth inst.posWidth inst.negWidth inst.rules.length bodyW ∧
        allAtomsLt inst.numAtoms inst.rules = true := by
  constructor
  · intro hdec
    unfold decodeDisjProg at hdec
    cases hu : unpairWord w with
    | none => simp [hu] at hdec
    | some p =>
      rcases p with ⟨hdr, bodyPair⟩; simp only [hu] at hdec
      cases hu1 : unpairWord hdr with
      | none => simp [hu1] at hdec
      | some p1 =>
        rcases p1 with ⟨hdr1, hdr2⟩
        cases hu2 : unpairWord bodyPair with
        | none => simp [hu1, hu2] at hdec
        | some p2 =>
          rcases p2 with ⟨rU, bodyW⟩; simp only [hu1, hu2] at hdec
          cases hu3 : unpairWord hdr1 with
          | none => simp [hu3] at hdec
          | some p3 =>
            rcases p3 with ⟨nU, wU⟩
            cases hu4 : unpairWord hdr2 with
            | none => simp [hu3, hu4] at hdec
            | some p4 =>
              rcases p4 with ⟨hU, pqPair⟩; simp only [hu3, hu4] at hdec
              cases hu5 : unpairWord pqPair with
              | none => simp [hu5] at hdec
              | some p5 =>
                rcases p5 with ⟨pU, qU⟩; simp only [hu5] at hdec
                split_ifs at hdec with hcond halt
                simp only [Option.some.injEq] at hdec; subst hdec
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                have hwEq := unpairWord_sound hu
                rw [unpairWord_sound hu1, unpairWord_sound hu2, unpairWord_sound hu3,
                  unpairWord_sound hu4, unpairWord_sound hu5] at hwEq
                rw [eq_replicate_true_of_all hcond.1.1.1.1.1.1,
                  eq_replicate_true_of_all hcond.1.1.1.1.1.2,
                  eq_replicate_true_of_all hcond.1.1.1.1.2,
                  eq_replicate_true_of_all hcond.1.1.1.2,
                  eq_replicate_true_of_all hcond.1.1.2,
                  eq_replicate_true_of_all hcond.1.2] at hwEq
                refine ⟨bodyW, ?_, ?_, ?_, halt⟩
                · simpa [decodeRawRules_length] using hwEq
                · simpa [decodeRawRules_length] using hcond.2
                · simp [decodeRawRules_length]
  · rintro ⟨bodyW, rfl, hlen, hrules, halt⟩
    have hrep : ∀ k : ℕ, (List.replicate k true).all (· == true) = true := fun k => by simp
    unfold decodeDisjProg
    simp only [unpairWord_pairWord, hrep, List.length_replicate, hlen, decide_true, Bool.and_self,
      ↓reduceIte, ← hrules, halt]

/-- Exact round-trip theorem: `decodeDisjProg (encodeDisjProg inst) = some inst` for every
well-formed `DisjProgInst`. -/
theorem decodeDisjProg_encodeDisjProg {inst : DisjProgInst} (hwf : inst.WellFormed) :
    decodeDisjProg (encodeDisjProg inst) = some inst := by
  rw [decodeDisjProg_eq_some_iff]
  refine ⟨inst.rules.flatMap (encodeRawRule inst.atomWidth), rfl, ?_, ?_, ?_⟩
  · have haux : ∀ rs : List RawDisjRule,
        (∀ r ∈ rs, r.head.length = inst.headWidth ∧ r.pos.length = inst.posWidth ∧
          r.neg.length = inst.negWidth) →
        (rs.flatMap (encodeRawRule inst.atomWidth)).length =
          rs.length * ((inst.headWidth + inst.posWidth + inst.negWidth) * (inst.atomWidth + 1)) := by
      intro rs hrs; induction rs with
      | nil => simp
      | cons r rs ih =>
        have hr := hrs r (List.mem_cons_self ..)
        rw [List.flatMap_cons, List.length_append, encodeRawRule_length, hr.1, hr.2.1, hr.2.2,
          ih fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')]
        simp only [List.length_cons, Nat.succ_mul]; omega
    exact haux inst.rules fun r hr => ⟨(hwf r hr).1, (hwf r hr).2.1, (hwf r hr).2.2.1⟩
  · exact (decodeRawRules_encodeRawRules inst.atomWidth inst.headWidth inst.posWidth inst.negWidth
      inst.rules fun r hr => ⟨(hwf r hr).1, (hwf r hr).2.1, (hwf r hr).2.2.1,
        fun o ho v hv => ((hwf r hr).2.2.2 o ho v hv).2⟩).symm
  · unfold allAtomsLt
    simp only [List.all_eq_true]
    intro r hr o ho
    cases o with
    | none => rfl
    | some v => simp only [decide_eq_true_eq]; exact ((hwf r hr).2.2.2 (some v) ho v rfl).1

/-- Every instance returned by `decodeDisjProg` automatically satisfies `WellFormed`, and its
unary parameters are bounded by the input word length. -/
theorem decodeDisjProg_wf_and_bounds {w : Word} {inst : DisjProgInst}
    (hdec : decodeDisjProg w = some inst) :
    inst.WellFormed ∧
    inst.numAtoms ≤ w.length ∧ inst.atomWidth ≤ w.length ∧
    inst.headWidth ≤ w.length ∧ inst.posWidth ≤ w.length ∧
    inst.negWidth ≤ w.length ∧ inst.rules.length ≤ w.length := by
  obtain ⟨bodyW, rfl, _, hrules, halt⟩ := (decodeDisjProg_eq_some_iff w inst).mp hdec
  have hlen : (pairWord
      (pairWord (pairWord (List.replicate inst.numAtoms true) (List.replicate inst.atomWidth true))
        (pairWord (List.replicate inst.headWidth true)
          (pairWord (List.replicate inst.posWidth true) (List.replicate inst.negWidth true))))
      (pairWord (List.replicate inst.rules.length true) bodyW)).length ≥
      inst.numAtoms + inst.atomWidth + inst.headWidth + inst.posWidth + inst.negWidth + inst.rules.length := by
    simp only [pairWord_length, List.length_replicate]; omega
  refine ⟨fun r hr => ?_, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hr' : r ∈ decodeRawRules inst.atomWidth inst.headWidth inst.posWidth inst.negWidth
      inst.rules.length bodyW := hrules ▸ hr
  have hsp := decodeRawRules_mem_spec inst.atomWidth inst.headWidth inst.posWidth inst.negWidth
    inst.rules.length bodyW r hr'
  refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, fun o ho v hv => ⟨?_, hsp.2.2.2 o ho v hv⟩⟩
  unfold allAtomsLt at halt
  have hc := (List.all_eq_true.mp (List.all_eq_true.mp halt r hr)) o ho
  rw [hv] at hc
  exact of_decide_eq_true hc

/-! ### Slot-Access Lemmas Connecting `decodeRawRules` to Bit-Level `BoolProg` Indexing -/

private theorem list_drop_eq_cons_getElem_gl {α : Type} :
    ∀ (l : List α) {i : ℕ} (hi : i < l.length), l.drop i = l[i] :: l.drop (i + 1)
  | [], _, hi => by cases hi
  | _ :: _, 0, _ => rfl
  | _ :: as, i + 1, hi => list_drop_eq_cons_getElem_gl as (by simpa using hi)

/-- Exact bit-level decoding of the `j`-th slot from `decodeSlots W K bits`. -/
theorem decodeSlots_getElem (W : ℕ) :
    ∀ (K : ℕ) (bits : Word) (j : ℕ),
      bits.length = K * (W + 1) → j < K →
      (decodeSlots W K bits).getD j none =
        if bits.getD (j * (W + 1)) false then
          some (bitsToNat ((bits.drop (j * (W + 1) + 1)).take W))
        else none
  | 0, _, _, _, hj => by cases hj
  | K + 1, bits, 0, hlen, _ => by
    have hpos : 0 < bits.length := by rw [hlen, Nat.succ_mul]; omega
    simp only [decodeSlots, List.getD_cons_zero, Nat.zero_mul, Nat.zero_add, decodeSlot]
    have hcons : bits = bits[0] :: bits.drop 1 := by
      simpa [List.drop_zero] using list_drop_eq_cons_getElem_gl bits hpos
    conv_lhs => rw [hcons]
    simp only [List.take_succ_cons, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      List.take_take, Nat.min_self, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos,
      Option.getD_some]
  | K + 1, bits, j + 1, hlen, hj => by
    have hdlen : (bits.drop (W + 1)).length = K * (W + 1) := by
      rw [List.length_drop, hlen, Nat.succ_mul]; omega
    have ih := decodeSlots_getElem W K (bits.drop (W + 1)) j hdlen (by omega)
    simp only [decodeSlots, List.drop_drop, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_drop] at ih ⊢
    rw [show W + 1 + j * (W + 1) = (j + 1) * (W + 1) by ring,
        show W + 1 + (j * (W + 1) + 1) = (j + 1) * (W + 1) + 1 by ring] at ih
    exact ih

/-- Exact bit-level decoding of rule `r`, section offset (`0`, `H`, or `H + P`), and slot index `j`
from `decodeRawRules W H P Q R bodyW`. -/
theorem decodeRawRules_slot_getD (W H P Q : ℕ) :
    ∀ (R : ℕ) (bodyW : Word) (r : ℕ),
      bodyW.length = R * ((H + P + Q) * (W + 1)) → r < R →
      let rule := (decodeRawRules W H P Q R bodyW).getD r ⟨[], [], []⟩
      let base := r * (H + P + Q)
      (∀ j < H, rule.head.getD j none =
        if bodyW.getD ((base + j) * (W + 1)) false then
          some (bitsToNat ((bodyW.drop ((base + j) * (W + 1) + 1)).take W))
        else none) ∧
      (∀ j < P, rule.pos.getD j none =
        if bodyW.getD ((base + H + j) * (W + 1)) false then
          some (bitsToNat ((bodyW.drop ((base + H + j) * (W + 1) + 1)).take W))
        else none) ∧
      (∀ j < Q, rule.neg.getD j none =
        if bodyW.getD ((base + (H + P) + j) * (W + 1)) false then
          some (bitsToNat ((bodyW.drop ((base + (H + P) + j) * (W + 1) + 1)).take W))
        else none)
  | 0, _, _, _, hr => by cases hr
  | R + 1, bodyW, 0, hlen, _ => by
    set sw := W + 1
    set rwBits := (H + P + Q) * sw
    have hrwLe : rwBits ≤ bodyW.length := by rw [hlen, Nat.succ_mul]; omega
    have hslice : ∀ (off K : ℕ), off + K ≤ H + P + Q →
        (((bodyW.take rwBits).drop (off * sw)).take (K * sw)) =
        ((bodyW.drop (off * sw)).take (K * sw)) := by
      intro off K hle
      rw [List.drop_take, List.take_take, Nat.min_eq_left]
      have : (off + K) * sw ≤ rwBits := Nat.mul_le_mul_right sw hle
      rw [Nat.add_mul] at this; omega
    have hsliceLen : ∀ (off K : ℕ), off + K ≤ H + P + Q →
        ((bodyW.drop (off * sw)).take (K * sw)).length = K * sw := by
      intro off K hle
      rw [List.length_take, List.length_drop, Nat.min_eq_left]
      have : (off + K) * sw ≤ rwBits := Nat.mul_le_mul_right sw hle
      rw [Nat.add_mul] at this; omega
    have hsec : ∀ (off K j : ℕ), off + K ≤ H + P + Q → j < K →
        (decodeSlots W K (((bodyW.take rwBits).drop (off * sw)).take (K * sw))).getD j none =
          if bodyW.getD ((off + j) * sw) false then
            some (bitsToNat ((bodyW.drop ((off + j) * sw + 1)).take W))
          else none := by
      intro off K j hle hj
      rw [hslice off K hle, decodeSlots_getElem W K _ j (hsliceLen off K hle) hj]
      have hj1 : j * sw < K * sw := Nat.mul_lt_mul_of_pos_right hj (by omega)
      have hjW : j * sw + 1 + W ≤ K * sw := by
        have h1 : (j + 1) * sw ≤ K * sw := Nat.mul_le_mul_right sw hj
        rw [Nat.succ_mul] at h1; omega
      have hget : ((bodyW.drop (off * sw)).take (K * sw)).getD (j * sw) false =
          bodyW.getD ((off + j) * sw) false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj1, List.getElem?_drop,
          ← List.getD_eq_getElem?_getD, Nat.add_mul]
      have hdrop : (((bodyW.drop (off * sw)).take (K * sw)).drop (j * sw + 1)).take W =
          (bodyW.drop ((off + j) * sw + 1)).take W := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
          show off * sw + (j * sw + 1) = (off + j) * sw + 1 by rw [Nat.add_mul]; omega]
      rw [hget, hdrop]
    simp only [decodeRawRules, List.getD_cons_zero, decodeRawRule, Nat.zero_mul, Nat.zero_add]
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · simpa [sw, rwBits] using hsec 0 H j (by omega) hj
    · simpa [sw, rwBits] using hsec H P j (by omega) hj
    · simpa [sw, rwBits] using hsec (H + P) Q j (by omega) hj
  | R + 1, bodyW, r + 1, hlen, hr => by
    set sw := W + 1
    set rwBits := (H + P + Q) * sw
    have hdlen : (bodyW.drop rwBits).length = R * rwBits := by
      rw [List.length_drop, hlen, Nat.succ_mul]; omega
    have ih := decodeRawRules_slot_getD W H P Q R (bodyW.drop rwBits) r hdlen (by omega)
    simp only [decodeRawRules, List.drop_drop, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_drop] at ih ⊢
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · have h1 := ih.1 j hj
      rw [show rwBits + (r * (H + P + Q) + j) * sw = ((r + 1) * (H + P + Q) + j) * sw by
          dsimp [rwBits, sw]; ring,
        show rwBits + ((r * (H + P + Q) + j) * sw + 1) = ((r + 1) * (H + P + Q) + j) * sw + 1 by
          dsimp [rwBits, sw]; ring] at h1
      exact h1
    · have h2 := ih.2.1 j hj
      rw [show rwBits + (r * (H + P + Q) + H + j) * sw = ((r + 1) * (H + P + Q) + H + j) * sw by
          dsimp [rwBits, sw]; ring,
        show rwBits + ((r * (H + P + Q) + H + j) * sw + 1) =
          ((r + 1) * (H + P + Q) + H + j) * sw + 1 by dsimp [rwBits, sw]; ring] at h2
      exact h2
    · have h3 := ih.2.2 j hj
      rw [show rwBits + (r * (H + P + Q) + (H + P) + j) * sw =
          ((r + 1) * (H + P + Q) + (H + P) + j) * sw by dsimp [rwBits, sw]; ring,
        show rwBits + ((r * (H + P + Q) + (H + P) + j) * sw + 1) =
          ((r + 1) * (H + P + Q) + (H + P) + j) * sw + 1 by dsimp [rwBits, sw]; ring] at h3
      exact h3

/-! ### Reusable `BoolProg` Combinators for `DisjProgInst` Header & Model Checking -/

/-- `WordProg` extracting `nUnary` (`1^N`) from an encoded `DisjProgInst`. -/
def dpNUnary (w : WordProg) : WordProg := .fst (.fst (.fst w))
/-- `WordProg` extracting `wUnary` (`1^W`) from an encoded `DisjProgInst`. -/
def dpWUnary (w : WordProg) : WordProg := .snd (.fst (.fst w))
/-- `WordProg` extracting `hUnary` (`1^H`) from an encoded `DisjProgInst`. -/
def dpHUnary (w : WordProg) : WordProg := .fst (.snd (.fst w))
/-- `WordProg` extracting `pUnary` (`1^P`) from an encoded `DisjProgInst`. -/
def dpPUnary (w : WordProg) : WordProg := .fst (.snd (.snd (.fst w)))
/-- `WordProg` extracting `qUnary` (`1^Q`) from an encoded `DisjProgInst`. -/
def dpQUnary (w : WordProg) : WordProg := .snd (.snd (.snd (.fst w)))
/-- `WordProg` extracting `rUnary` (`1^R`) from an encoded `DisjProgInst`. -/
def dpRUnary (w : WordProg) : WordProg := .fst (.snd w)
/-- `WordProg` extracting `bodyW` from an encoded `DisjProgInst`. -/
def dpBodyW (w : WordProg) : WordProg := .snd (.snd w)

/-- `BoolProg` testing whether unary word `u` has length strictly less than `v` (`|u| < |v|`). -/
def ltLenProg (u v : WordProg) : BoolProg := .leLen (.cons true u) v

/-- `BoolProg` testing exact length equality `|u| = |v|`. -/
def eqLenProg (u v : WordProg) : BoolProg := .and (.leLen u v) (.leLen v u)

/-- `BoolProg` testing `bitsToNat (binW) = |unaryIdx|` using two `.bitAtBin` probes. -/
def binEqUnaryProg (binW unaryIdx : WordProg) : BoolProg :=
  .and (.not (.bitAtBin unaryIdx binW)) (.bitAtBin (.cons true unaryIdx) binW)

/-- Helper: lookup in `List.replicate m true` equals `decide (v < m)`. -/
theorem getD_replicate_true (m v : ℕ) : (List.replicate m true).getD v false = decide (v < m) := by
  by_cases h : v < m
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

/-- Evaluation lemma for `binEqUnaryProg` when `unaryIdx` is `List.replicate k true`. -/
theorem evalB_binEqUnaryProg (binW unaryIdx : WordProg) (x : Word) (env : List ℕ) (k : ℕ)
    (hrep : evalW unaryIdx x env = List.replicate k true) :
    evalB (binEqUnaryProg binW unaryIdx) x env = decide (bitsToNat (evalW binW x env) = k) := by
  simp only [binEqUnaryProg, evalB, evalW_cons, hrep]
  rw [show true :: List.replicate k true = List.replicate (k + 1) true from rfl,
    getD_replicate_true, getD_replicate_true, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- `WordProg` computing the starting bit offset `(r * (H + P + Q) + secOff + j) * (W + 1)`
as a unary word. -/
def dpSlotBitOffProg (w : WordProg) (rUnary secOff jUnary : WordProg) : WordProg :=
  let ruleSlots := .append (.append (dpHUnary w) (dpPUnary w)) (dpQUnary w)
  let slotIdx := .append (.append (.mulUnary rUnary ruleSlots) secOff) jUnary
  .mulUnary slotIdx (.cons true (dpWUnary w))

/-- `BoolProg` checking `decodeDisjProg (evalW w x []) |>.isSome`. -/
def validDisjProgProg (w : WordProg) : BoolProg :=
  let hdr := .fst w; let bodyPair := .snd w
  let hdr1 := .fst hdr; let hdr2 := .snd hdr
  let nU := .fst hdr1; let wU := .snd hdr1
  let hU := .fst hdr2; let pq := .snd hdr2
  let pU := .fst pq; let qU := .snd pq
  let rU := .fst bodyPair; let bW := .snd bodyPair
  let ruleSlots := .append (.append hU pU) qU
  let expectedLen := .mulUnary rU (.mulUnary ruleSlots (.cons true wU))
  let hdrOk :=
    .and (.and (.and (.and (.and (.isPair w) (.isPair hdr)) (.isPair bodyPair))
      (.and (.isPair hdr1) (.isPair hdr2))) (.isPair pq))
    (.and (.and (.and (allTrueProg nU) (allTrueProg wU))
      (.and (allTrueProg hU) (allTrueProg pU)))
      (.and (.and (allTrueProg qU) (allTrueProg rU)) (eqLenProg bW expectedLen)))
  let slotCheck :=
    .forAllIdx .inputLen (
      .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) rU))
      (.forAllIdx .inputLen (
        .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) ruleSlots))
        (let bitOff := .mulUnary
            (.append (.mulUnary (.unaryExpr (.loopVar 1)) ruleSlots) (.unaryExpr (.loopVar 0)))
            (.cons true wU)
         .or (.not (.bitAt bW bitOff)) (.bitAtBin nU (.slice bW (.cons true bitOff) wU))))))
  .and hdrOk slotCheck

/-- Self-contained evaluation lemma for `allTrueProg`. -/
theorem evalB_allTrueProg_eq (u : WordProg) (x : Word) (env : List ℕ) :
    evalB (allTrueProg u) x env = (evalW u x env).all (· == true) := by
  rw [Bool.eq_iff_iff]
  simp only [allTrueProg, evalB, evalB_bitAt, evalW, List.all_eq_true, List.mem_range, PolyNatExpr.eval]
  constructor
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have h1 := h i hi
    simp only [List.length_replicate, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, List.getElem?_eq_getElem hi] at h1
    simp [h1]
  · intro h i hi
    have h1 := h ((evalW u x env)[i]) (List.getElem_mem hi); simp only [beq_iff_eq] at h1
    simp only [List.length_replicate, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, List.getElem?_eq_getElem hi, h1]

/-- Exact correctness of `validDisjProgProg` when `w` is loop-environment-independent and
`(evalW w x []).length ≤ x.length`. -/
theorem evalB_validDisjProgProg (w : WordProg) (x : Word)
    (hwEnv : ∀ env : List ℕ, evalW w x env = evalW w x [])
    (hwLen : (evalW w x []).length ≤ x.length) :
    evalB (validDisjProgProg w) x [] = (decodeDisjProg (evalW w x [])).isSome := by
  unfold validDisjProgProg decodeDisjProg
  simp only [evalB, evalB_allTrueProg_eq, eqLenProg, evalW]
  cases hu : unpairWord (evalW w x []) with
  | none => simp [fstWord, sndWord, hu]
  | some p =>
    rcases p with ⟨hdr, bodyPair⟩
    have hlenW := congrArg List.length (unpairWord_sound hu); rw [pairWord_length] at hlenW
    simp only [fstWord, sndWord, hu, Option.isSome_some, Bool.true_and]
    cases hu1 : unpairWord hdr with
    | none => simp
    | some p1 =>
      rcases p1 with ⟨hdr1, hdr2⟩
      cases hu2 : unpairWord bodyPair with
      | none => simp
      | some p2 =>
        rcases p2 with ⟨rUnary, bodyW⟩
        have hlen1 := congrArg List.length (unpairWord_sound hu1); rw [pairWord_length] at hlen1
        have hlen2 := congrArg List.length (unpairWord_sound hu2); rw [pairWord_length] at hlen2
        simp only [Option.isSome_some, Bool.true_and]
        cases hu3 : unpairWord hdr1 with
        | none => simp
        | some p3 =>
          rcases p3 with ⟨nUnary, wUnary⟩
          cases hu4 : unpairWord hdr2 with
          | none => simp
          | some p4 =>
            rcases p4 with ⟨hUnary, pqPair⟩
            have hlen3 := congrArg List.length (unpairWord_sound hu3); rw [pairWord_length] at hlen3
            have hlen4 := congrArg List.length (unpairWord_sound hu4); rw [pairWord_length] at hlen4
            simp only [Option.isSome_some, Bool.true_and]
            cases hu5 : unpairWord pqPair with
            | none => simp
            | some p5 =>
              rcases p5 with ⟨pUnary, qUnary⟩
              have hlen5 := congrArg List.length (unpairWord_sound hu5); rw [pairWord_length] at hlen5
              simp only [Option.isSome_some, Bool.true_and, evalW_cons, List.length_append,
                List.length_replicate, List.length_cons]
              simp only [evalW, fstWord, sndWord, hu, hu1, hu3]
              set N := nUnary.length; set W := wUnary.length
              set H := hUnary.length; set P := pUnary.length; set Q := qUnary.length
              set R := rUnary.length
              have heqLen : (decide (bodyW.length ≤ R * ((H + P + Q) * (W + 1))) &&
                  decide (R * ((H + P + Q) * (W + 1)) ≤ bodyW.length)) =
                  decide (bodyW.length = R * ((H + P + Q) * (W + 1))) := by
                rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
              rw [heqLen]
              by_cases hcond :
                  (nUnary.all (· == true) && wUnary.all (· == true) &&
                    hUnary.all (· == true) && pUnary.all (· == true) &&
                    qUnary.all (· == true) && rUnary.all (· == true) &&
                    decide (bodyW.length = R * ((H + P + Q) * (W + 1)))) = true
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                rcases hcond with ⟨⟨⟨⟨⟨⟨hn, hwt⟩, hh⟩, hp⟩, hq⟩, hr⟩, hbodyEq⟩
                have hbodyDec : decide (bodyW.length = R * ((H + P + Q) * (W + 1))) = true :=
                  decide_eq_true hbodyEq
                simp only [hn, hwt, hh, hp, hq, hr, hbodyDec, Bool.true_and, ↓reduceIte]
                have hnRep : nUnary = List.replicate N true := eq_replicate_true_of_all hn
                have hRle : R ≤ x.length := by omega
                have hSlt : H + P + Q ≤ x.length := by omega
                rw [Bool.eq_iff_iff]
                have hIsSome : ∀ b : Bool,
                    ((if b = true then some (⟨N, W, H, P, Q, decodeRawRules W H P Q R bodyW⟩ : DisjProgInst)
                      else none).isSome = true) ↔ b = true := fun b => by cases b <;> simp
                rw [hIsSome]
                simp only [evalB_or, evalB_bitAt, ltLenProg, evalB, evalW, evalW_cons,
                  PolyNatExpr.eval, List.all_eq_true, List.mem_range, Bool.or_eq_true,
                  Bool.not_eq_true', decide_eq_false_iff_not,
                  List.length_cons, List.length_replicate, List.length_append,
                  List.getD_cons_zero, List.getD_cons_succ, allAtomsLt]
                constructor
                · intro hall r hrMem o hoMem
                  obtain ⟨ri, hri', rfl⟩ := List.mem_iff_getElem.mp hrMem
                  have hri : ri < R := by rwa [decodeRawRules_length] at hri'
                  have hspec := decodeRawRules_mem_spec W H P Q R bodyW _ (List.getElem_mem hri')
                  have hslot := decodeRawRules_slot_getD W H P Q R bodyW ri hbodyEq hri
                  have hgetR : (decodeRawRules W H P Q R bodyW).getD ri ⟨[], [], []⟩ =
                      (decodeRawRules W H P Q R bodyW)[ri]'hri' := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri']
                  rw [hgetR] at hslot
                  have hcheckSlot : ∀ s < H + P + Q,
                      bodyW.getD ((ri * (H + P + Q) + s) * (W + 1)) false = true →
                      bitsToNat ((bodyW.drop ((ri * (H + P + Q) + s) * (W + 1) + 1)).take W) < N := by
                    intro s hs hpres
                    have h1 := hall ri (by omega)
                    rw [hwEnv [ri]] at h1; simp only [fstWord, sndWord, hu, hu2] at h1
                    rcases h1 with hbad | hok
                    · exact (hbad (by omega)).elim
                    · have h2 := hok s (by omega)
                      rw [hwEnv [s, ri]] at h2
                      simp only [hu, hu1, hu2, hu3, hu4, hu5] at h2
                      rcases h2 with hbad' | (hnp | hin)
                      · exact (hbad' (by omega)).elim
                      · rw [hpres] at hnp; cases hnp
                      · rw [hnRep, getD_replicate_true] at hin; exact of_decide_eq_true hin
                  simp only [List.mem_append] at hoMem
                  rcases hoMem with (hoH | hoP) | hoQ
                  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hoH
                    have hjH : j < H := by omega
                    have heq := hslot.1 j hjH
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at heq
                    rw [heq]; split_ifs with hpres
                    · simp [hcheckSlot j (by omega) hpres]
                    · rfl
                  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hoP
                    have hjP : j < P := by omega
                    have heq := hslot.2.1 j hjP
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at heq
                    rw [heq]; split_ifs with hpres
                    · have hidx : ri * (H + P + Q) + H + j = ri * (H + P + Q) + (H + j) := by omega
                      rw [hidx] at hpres ⊢
                      exact decide_eq_true (hcheckSlot (H + j) (by omega) hpres)
                    · rfl
                  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hoQ
                    have hjQ : j < Q := by omega
                    have heq := hslot.2.2 j hjQ
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at heq
                    rw [heq]; split_ifs with hpres
                    · have hidx : ri * (H + P + Q) + (H + P) + j = ri * (H + P + Q) + (H + P + j) := by omega
                      rw [hidx] at hpres ⊢
                      exact decide_eq_true (hcheckSlot (H + P + j) (by omega) hpres)
                    · rfl
                · intro hall ri _
                  rw [hwEnv [ri]]; simp only [fstWord, sndWord, hu, hu2]
                  by_cases hri : ri < R
                  · right; intro s _
                    rw [hwEnv [s, ri]]
                    simp only [hu, hu1, hu2, hu3, hu4, hu5]
                    by_cases hs : s < H + P + Q
                    · right
                      by_cases hpres : bodyW.getD ((ri * (H + P + Q) + s) * (W + 1)) false = true
                      · right
                        have hri' : ri < (decodeRawRules W H P Q R bodyW).length := by
                          rw [decodeRawRules_length]; exact hri
                        set rObj := (decodeRawRules W H P Q R bodyW)[ri]'hri'
                        have hspec := decodeRawRules_mem_spec W H P Q R bodyW rObj (List.getElem_mem hri')
                        have hslot := decodeRawRules_slot_getD W H P Q R bodyW ri hbodyEq hri
                        have hrEq : (decodeRawRules W H P Q R bodyW).getD ri ⟨[], [], []⟩ = rObj := by
                          simp [rObj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri']
                        rw [hrEq] at hslot
                        set v := bitsToNat ((bodyW.drop ((ri * (H + P + Q) + s) * (W + 1) + 1)).take W)
                        have hltVal : v < N := by
                          by_cases hs1 : s < H
                          · have heq := hslot.1 s hs1; rw [hpres] at heq; simp only [↓reduceIte] at heq
                            have hhl : s < rObj.head.length := by omega
                            have hmem : some v ∈ rObj.head := by
                              rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhl, Option.getD_some]
                              exact List.getElem_mem hhl
                            exact of_decide_eq_true
                              (hall rObj (List.getElem_mem hri') (some v) (by simp [hmem]))
                          · by_cases hs2 : s < H + P
                            · have heq := hslot.2.1 (s - H) (by omega)
                              have hidx : ri * (H + P + Q) + H + (s - H) = ri * (H + P + Q) + s := by omega
                              rw [hidx, hpres] at heq; simp only [↓reduceIte] at heq
                              have hpl : s - H < rObj.pos.length := by omega
                              have hmem : some v ∈ rObj.pos := by
                                rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpl, Option.getD_some]
                                exact List.getElem_mem hpl
                              exact of_decide_eq_true
                                (hall rObj (List.getElem_mem hri') (some v) (by simp [hmem]))
                            · have heq := hslot.2.2 (s - (H + P)) (by omega)
                              have hidx : ri * (H + P + Q) + (H + P) + (s - (H + P)) = ri * (H + P + Q) + s := by omega
                              rw [hidx, hpres] at heq; simp only [↓reduceIte] at heq
                              have hql : s - (H + P) < rObj.neg.length := by omega
                              have hmem : some v ∈ rObj.neg := by
                                rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hql, Option.getD_some]
                                exact List.getElem_mem hql
                              exact of_decide_eq_true
                                (hall rObj (List.getElem_mem hri') (some v) (by simp [hmem]))
                        rw [hnRep, getD_replicate_true]; exact decide_eq_true hltVal
                      · left; cases h : bodyW.getD ((ri * (H + P + Q) + s) * (W + 1)) false <;> simp_all
                    · left; omega
                  · left; omega
              · have hcondF :
                    (nUnary.all (· == true) && wUnary.all (· == true) &&
                      hUnary.all (· == true) && pUnary.all (· == true) &&
                      qUnary.all (· == true) && rUnary.all (· == true) &&
                      decide (bodyW.length = R * ((H + P + Q) * (W + 1)))) = false :=
                  Bool.eq_false_iff.mpr hcond
                simp only [hcondF, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
                have hleft :
                    (((nUnary.all (· == true) && wUnary.all (· == true)) &&
                      (hUnary.all (· == true) && pUnary.all (· == true))) &&
                      ((qUnary.all (· == true) && rUnary.all (· == true)) &&
                        decide (bodyW.length = R * ((H + P + Q) * (W + 1))))) = false := by
                  simpa [Bool.and_assoc] using hcondF
                simp only [hleft, Bool.false_and]

/-- `BoolProg` checking `IsPosDisjModel (disjReduct inst.toDisjProg (wordToFinset N M)) (wordToFinset N S)`
for a valid encoded `DisjProgInst` word `w`, reduct assignment `M_w`, and model assignment `S_w`. -/
def isPosDisjReductModelProg (w M_w S_w : WordProg) : BoolProg :=
  let hU := dpHUnary w; let pU := dpPUnary w; let qU := dpQUnary w
  let rU := dpRUnary w; let wU := dpWUnary w; let bW := dpBodyW w
  let hpU := .append hU pU
  .forAllIdx .inputLen (
    .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) rU))
    (let negOk :=
      .forAllIdx .inputLen (
        .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) qU))
        (let off := dpSlotBitOffProg w (.unaryExpr (.loopVar 1)) hpU (.unaryExpr (.loopVar 0))
         .or (.not (.bitAt bW off)) (.not (.bitAtBin M_w (.slice bW (.cons true off) wU)))))
     let posOk :=
      .forAllIdx .inputLen (
        .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) pU))
        (let off := dpSlotBitOffProg w (.unaryExpr (.loopVar 1)) hU (.unaryExpr (.loopVar 0))
         .or (.not (.bitAt bW off)) (.bitAtBin S_w (.slice bW (.cons true off) wU))))
     let headOk :=
      .existsIdx .inputLen (
        .and (ltLenProg (.unaryExpr (.loopVar 0)) hU)
        (let off := dpSlotBitOffProg w (.unaryExpr (.loopVar 1)) (.const []) (.unaryExpr (.loopVar 0))
         .and (.bitAt bW off) (.bitAtBin S_w (.slice bW (.cons true off) wU))))
     .or (.not negOk) (.or (.not posOk) headOk)))

/-- Exact evaluation theorem for `isPosDisjReductModelProg`: on any valid decoded `DisjProgInst`,
`isPosDisjReductModelProg` decides `IsPosDisjModel (disjReduct inst.toDisjProg M) S`. -/
theorem evalB_isPosDisjReductModelProg (w M_w S_w : WordProg) (z : Word) {inst : DisjProgInst}
    (hwEnv : ∀ env : List ℕ, evalW w z env = evalW w z [])
    (hMEnv : ∀ env : List ℕ, evalW M_w z env = evalW M_w z [])
    (hSEnv : ∀ env : List ℕ, evalW S_w z env = evalW S_w z [])
    (hdec : decodeDisjProg (evalW w z []) = some inst)
    (hlenLe : (evalW w z []).length ≤ z.length) :
    evalB (isPosDisjReductModelProg w M_w S_w) z [] =
      decide (IsPosDisjModel
        (disjReduct inst.toDisjProg (wordToFinset inst.numAtoms (evalW M_w z [])))
        (wordToFinset inst.numAtoms (evalW S_w z []))) := by
  have hwfB := decodeDisjProg_wf_and_bounds hdec
  have hwf := hwfB.1
  obtain ⟨bodyW, hwForm, hbodyEq, hrulesEq, _⟩ := (decodeDisjProg_eq_some_iff _ inst).mp hdec
  set N := inst.numAtoms; set W := inst.atomWidth
  set H := inst.headWidth; set P := inst.posWidth; set Q := inst.negWidth
  set R := inst.rules.length
  set M := wordToFinset N (evalW M_w z [])
  set S := wordToFinset N (evalW S_w z [])
  have hRle : R ≤ z.length := Nat.le_trans hwfB.2.2.2.2.2.2 hlenLe
  have hHle : H ≤ z.length := Nat.le_trans hwfB.2.2.2.1 hlenLe
  have hPle : P ≤ z.length := Nat.le_trans hwfB.2.2.2.2.1 hlenLe
  have hQle : Q ≤ z.length := Nat.le_trans hwfB.2.2.2.2.2.1 hlenLe
  have hruleEval : ∀ ri : ℕ, (hri : ri < R) →
      let rRaw := inst.rules[ri]'hri
      ((∀ j < z.length, ¬(j + 1 ≤ Q) ∨
        (bodyW.getD ((ri * (H + P + Q) + (H + P) + j) * (W + 1)) false = false ∨
          (evalW M_w z []).getD
            (bitsToNat ((bodyW.drop ((ri * (H + P + Q) + (H + P) + j) * (W + 1) + 1)).take W))
            false = false)) ↔ (∀ c ∈ toFinAtoms N rRaw.neg, c ∉ M)) ∧
      ((∀ j < z.length, ¬(j + 1 ≤ P) ∨
        (bodyW.getD ((ri * (H + P + Q) + H + j) * (W + 1)) false = false ∨
          (evalW S_w z []).getD
            (bitsToNat ((bodyW.drop ((ri * (H + P + Q) + H + j) * (W + 1) + 1)).take W))
            false = true)) ↔ (∀ b ∈ toFinAtoms N rRaw.pos, b ∈ S)) ∧
      ((∃ j < z.length, j + 1 ≤ H ∧
        bodyW.getD ((ri * (H + P + Q) + j) * (W + 1)) false = true ∧
        (evalW S_w z []).getD
          (bitsToNat ((bodyW.drop ((ri * (H + P + Q) + j) * (W + 1) + 1)).take W))
          false = true) ↔ (∃ h ∈ toFinAtoms N rRaw.head, h ∈ S)) := by
    intro ri hri
    have hslot := decodeRawRules_slot_getD W H P Q R bodyW ri hbodyEq hri
    have hrEq : (decodeRawRules W H P Q R bodyW).getD ri ⟨[], [], []⟩ = inst.rules[ri]'hri := by
      rw [← hrulesEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri, Option.getD_some]
    rw [hrEq] at hslot
    have hrWf := hwf (inst.rules[ri]'hri) (List.getElem_mem hri)
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hall c hc hcM
        rw [mem_toFinAtoms_iff] at hc
        obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hc
        have hjQ : j < Q := by have := hrWf.2.2.1; omega
        have hs := hslot.2.2 j hjQ
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjEq] at hs
        split_ifs at hs with hpres
        · simp only [Option.some.injEq] at hs
          rcases hall j (by omega) with hbad | (hnp | hM0)
          · exact (hbad (by omega)).elim
          · rw [hpres] at hnp; cases hnp
          · have hcT := (mem_wordToFinset_iff N _ c).mp hcM
            rw [hs] at hcT; rw [hcT] at hM0; cases hM0
      · intro hneg j _
        by_cases hjQ : j < Q
        · right
          by_cases hpres : bodyW.getD ((ri * (H + P + Q) + (H + P) + j) * (W + 1)) false = true
          · right
            have hs := hslot.2.2 j hjQ; rw [hpres] at hs; simp only [↓reduceIte] at hs
            set v := bitsToNat ((bodyW.drop ((ri * (H + P + Q) + (H + P) + j) * (W + 1) + 1)).take W)
            have hjL : j < (inst.rules[ri]'hri).neg.length := by have := hrWf.2.2.1; omega
            have hvMem : some v ∈ (inst.rules[ri]'hri).neg := by
              rw [← hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
              exact List.getElem_mem hjL
            have hvLt : v < N := (hrWf.2.2.2 (some v) (by simp [hvMem]) v rfl).1
            have hnotM := hneg ⟨v, hvLt⟩ ((mem_toFinAtoms_iff N _ ⟨v, hvLt⟩).mpr hvMem)
            rw [mem_wordToFinset_iff] at hnotM
            cases h : (evalW M_w z []).getD v false <;> simp_all
          · left; cases h : bodyW.getD ((ri * (H + P + Q) + (H + P) + j) * (W + 1)) false <;> simp_all
        · left; omega
    · constructor
      · intro hall b hb
        rw [mem_toFinAtoms_iff] at hb
        obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hb
        have hjP : j < P := by have := hrWf.2.1; omega
        have hs := hslot.2.1 j hjP
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjEq] at hs
        split_ifs at hs with hpres
        · simp only [Option.some.injEq] at hs
          rcases hall j (by omega) with hbad | (hnp | hS1)
          · exact (hbad (by omega)).elim
          · rw [hpres] at hnp; cases hnp
          · rw [mem_wordToFinset_iff, hs]; exact hS1
      · intro hpos j _
        by_cases hjP : j < P
        · right
          by_cases hpres : bodyW.getD ((ri * (H + P + Q) + H + j) * (W + 1)) false = true
          · right
            have hs := hslot.2.1 j hjP; rw [hpres] at hs; simp only [↓reduceIte] at hs
            set v := bitsToNat ((bodyW.drop ((ri * (H + P + Q) + H + j) * (W + 1) + 1)).take W)
            have hjL : j < (inst.rules[ri]'hri).pos.length := by have := hrWf.2.1; omega
            have hvMem : some v ∈ (inst.rules[ri]'hri).pos := by
              rw [← hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
              exact List.getElem_mem hjL
            have hvLt : v < N := (hrWf.2.2.2 (some v) (by simp [hvMem]) v rfl).1
            exact (mem_wordToFinset_iff N _ ⟨v, hvLt⟩).mp
              (hpos ⟨v, hvLt⟩ ((mem_toFinAtoms_iff N _ ⟨v, hvLt⟩).mpr hvMem))
          · left; cases h : bodyW.getD ((ri * (H + P + Q) + H + j) * (W + 1)) false <;> simp_all
        · left; omega
    · constructor
      · rintro ⟨j, _, hjH, hpres, hS1⟩
        have hs := hslot.1 j (by omega); rw [hpres] at hs; simp only [↓reduceIte] at hs
        set v := bitsToNat ((bodyW.drop ((ri * (H + P + Q) + j) * (W + 1) + 1)).take W)
        have hjL : j < (inst.rules[ri]'hri).head.length := by have := hrWf.1; omega
        have hvMem : some v ∈ (inst.rules[ri]'hri).head := by
          rw [← hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
          exact List.getElem_mem hjL
        have hvLt : v < N := (hrWf.2.2.2 (some v) (by simp [hvMem]) v rfl).1
        exact ⟨⟨v, hvLt⟩, (mem_toFinAtoms_iff N _ ⟨v, hvLt⟩).mpr hvMem,
          (mem_wordToFinset_iff N _ ⟨v, hvLt⟩).mpr hS1⟩
      · rintro ⟨h, hh, hhS⟩
        rw [mem_toFinAtoms_iff] at hh
        obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hh
        have hjH : j < H := by have := hrWf.1; omega
        have hs := hslot.1 j hjH
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjEq] at hs
        split_ifs at hs with hpres
        · simp only [Option.some.injEq] at hs
          refine ⟨j, by omega, by omega, hpres, ?_⟩
          rw [← hs]; exact (mem_wordToFinset_iff N _ h).mp hhS
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [isPosDisjReductModelProg, dpHUnary, dpPUnary, dpQUnary, dpRUnary, dpWUnary,
    dpBodyW, dpSlotBitOffProg, ltLenProg, evalB, evalB_or, evalB_existsIdx, evalB_bitAt,
    evalW, evalW_cons, hwEnv, hMEnv, hSEnv, hwForm, fstWord_pairWord, sndWord_pairWord,
    PolyNatExpr.eval, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.length_cons, List.length_replicate, List.length_append,
    List.length_nil, Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ, List.all_eq_false]
  constructor
  · intro hall q hq hpos
    rw [mem_disjReduct_iff] at hq
    rcases hq with ⟨rDisj, hrDisj, hheadEq, hposEq, hneg⟩
    unfold DisjProgInst.toDisjProg at hrDisj
    obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hrDisj
    obtain ⟨ri, hri, rfl⟩ := List.mem_iff_getElem.mp hrRaw
    have hre := hruleEval ri hri
    rcases hall ri (by omega) with hbad | (hnegF | (hposF | hheadT))
    · exact (hbad (by omega)).elim
    · exfalso
      obtain ⟨j, hj, hjn⟩ := hnegF
      exact hjn (hre.1.mpr hneg j hj)
    · exfalso
      obtain ⟨j, hj, hjp⟩ := hposF
      exact hjp (hre.2.1.mpr (fun b hb => hpos b (hposEq ▸ hb)) j hj)
    · obtain ⟨j, hj, hjH, hpres, hS1⟩ := hheadT
      obtain ⟨h, hh, hhS⟩ := hre.2.2.mp ⟨j, hj, hjH, hpres, hS1⟩
      exact ⟨h, hheadEq ▸ hh, hhS⟩
  · intro hmod ri _
    by_cases hri : ri < R
    · right
      have hre := hruleEval ri hri
      by_cases hneg : ∀ c ∈ toFinAtoms N (inst.rules[ri]'hri).neg, c ∉ M
      · by_cases hpos : ∀ b ∈ toFinAtoms N (inst.rules[ri]'hri).pos, b ∈ S
        · right; right
          have hrDisj : (⟨toFinAtoms N (inst.rules[ri]'hri).head, toFinAtoms N (inst.rules[ri]'hri).pos,
              toFinAtoms N (inst.rules[ri]'hri).neg⟩ : DisjRule (Fin N)) ∈ inst.toDisjProg :=
            List.mem_map.mpr ⟨inst.rules[ri]'hri, List.getElem_mem hri, rfl⟩
          have hqMem : (⟨toFinAtoms N (inst.rules[ri]'hri).head,
              toFinAtoms N (inst.rules[ri]'hri).pos⟩ : PosDisjRule (Fin N)) ∈
              disjReduct inst.toDisjProg M :=
            (mem_disjReduct_iff _ _ _).mpr ⟨_, hrDisj, rfl, rfl, hneg⟩
          obtain ⟨h, hh, hhS⟩ := hmod _ hqMem hpos
          exact hre.2.2.mpr ⟨h, hh, hhS⟩
        · right; left
          have hnotAll : ¬ (∀ j < z.length, ¬(j + 1 ≤ P) ∨
            (bodyW.getD ((ri * (H + P + Q) + H + j) * (W + 1)) false = false ∨
              (evalW S_w z []).getD
                (bitsToNat ((bodyW.drop ((ri * (H + P + Q) + H + j) * (W + 1) + 1)).take W))
                false = true)) := fun h => hpos (hre.2.1.mp h)
          push Not at hnotAll
          obtain ⟨j, hj, hjp⟩ := hnotAll
          exact ⟨j, hj, fun h => by
            rcases h with h1 | (h2 | h3)
            · exact h1 hjp.1
            · exact hjp.2.1 h2
            · exact hjp.2.2 h3⟩
      · left
        have hnotAll : ¬ (∀ j < z.length, ¬(j + 1 ≤ Q) ∨
          (bodyW.getD ((ri * (H + P + Q) + (H + P) + j) * (W + 1)) false = false ∨
            (evalW M_w z []).getD
              (bitsToNat ((bodyW.drop ((ri * (H + P + Q) + (H + P) + j) * (W + 1) + 1)).take W))
              false = false)) := fun h => hneg (hre.1.mp h)
        push Not at hnotAll
        obtain ⟨j, hj, hjn⟩ := hnotAll
        exact ⟨j, hj, fun h => by
          rcases h with h1 | (h2 | h3)
          · exact h1 hjn.1
          · exact hjn.2.1 h2
          · exact hjn.2.2 h3⟩
    · left; omega

/-! ## Section 4: NP-Completeness of Normal-Program Stable-Model Existence (MT 1991) -/

/-- Executable decision language `NormalStableExistLang`: accepts `w` iff `decodeDisjProg w = some inst`,
`inst.IsNormal`, and `inst.toNormalProg` admits at least one Gelfond–Lifschitz stable model. -/
def NormalStableExistLang : Lang := fun w =>
  match decodeDisjProg w with
  | none => false
  | some inst =>
    if inst.IsNormal then
      (wordsOfLen inst.numAtoms).any fun mw =>
        decide (IsStableModel inst.toNormalProg (wordToFinset inst.numAtoms mw))
    else false

/-- Semantic characterization of `NormalStableExistLang`. -/
theorem normalStableExistLang_iff (w : Word) :
    NormalStableExistLang w = true ↔
      ∃ inst : DisjProgInst, decodeDisjProg w = some inst ∧ inst.IsNormal ∧
        ∃ M : Finset (Fin inst.numAtoms), IsStableModel inst.toNormalProg M := by
  unfold NormalStableExistLang
  cases hdec : decodeDisjProg w with
  | none => simp
  | some inst =>
    simp only [Option.some.injEq]
    by_cases hn : inst.IsNormal
    · simp only [hn, ↓reduceIte, List.any_eq_true, mem_wordsOfLen_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨mw, _, hst⟩; exact ⟨inst, rfl, hn, wordToFinset inst.numAtoms mw, hst⟩
      · rintro ⟨_, rfl, _, M, hst⟩
        exact ⟨finsetToWord inst.numAtoms M, finsetToWord_length inst.numAtoms M, by simpa using hst⟩
    · simp only [hn, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
      rintro _ rfl h' _ _; exact hn h'

/-- `BoolProg` verifying `inst.IsNormal` on a valid encoded `DisjProgInst` word `w`. -/
def isNormalProgHeader (w : WordProg) : BoolProg :=
  let hU := dpHUnary w; let rU := dpRUnary w; let bW := dpBodyW w
  .and (eqLenProg hU (.const [true]))
    (.forAllIdx .inputLen (
      .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) rU))
      (.bitAt bW (dpSlotBitOffProg w (.unaryExpr (.loopVar 0)) (.const []) (.const [])))))

/-- Exact correctness of `isNormalProgHeader`. -/
theorem evalB_isNormalProgHeader (w : WordProg) (z : Word) {inst : DisjProgInst}
    (hwEnv : ∀ env : List ℕ, evalW w z env = evalW w z [])
    (hdec : decodeDisjProg (evalW w z []) = some inst)
    (hlenLe : (evalW w z []).length ≤ z.length) :
    evalB (isNormalProgHeader w) z [] = decide inst.IsNormal := by
  have hwfB := decodeDisjProg_wf_and_bounds hdec
  obtain ⟨bodyW, hwForm, hbodyEq, hrulesEq, _⟩ := (decodeDisjProg_eq_some_iff _ inst).mp hdec
  set W := inst.atomWidth; set H := inst.headWidth
  set P := inst.posWidth; set Q := inst.negWidth; set R := inst.rules.length
  have hRle : R ≤ z.length := Nat.le_trans hwfB.2.2.2.2.2.2 hlenLe
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [isNormalProgHeader, dpHUnary, dpRUnary, dpBodyW, dpSlotBitOffProg,
    dpPUnary, dpQUnary, dpWUnary, eqLenProg, ltLenProg, evalB, evalB_or, evalB_bitAt,
    evalW, evalW_cons, hwEnv, hwForm, fstWord_pairWord, sndWord_pairWord,
    PolyNatExpr.eval, List.length_cons, List.length_nil, List.length_replicate,
    List.length_append, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.getD_cons_zero, DisjProgInst.IsNormal]
  constructor
  · rintro ⟨⟨h1, h2⟩, hall⟩
    have hH1 : H = 1 := by omega
    refine ⟨hH1, fun r hr => ?_⟩
    obtain ⟨ri, hri, rfl⟩ := List.mem_iff_getElem.mp hr
    have hpres : bodyW.getD (ri * (H + P + Q) * (W + 1)) false = true := by
      rcases hall ri (by omega) with hbad | hok
      · exact (hbad (by omega)).elim
      · exact hok
    have hslot := (decodeRawRules_slot_getD W H P Q R bodyW ri hbodyEq hri).1 0 (by omega)
    have hrEq : (decodeRawRules W H P Q R bodyW).getD ri ⟨[], [], []⟩ = inst.rules[ri]'hri := by
      rw [← hrulesEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri, Option.getD_some]
    rw [hrEq, Nat.add_zero, hpres] at hslot; simp only [↓reduceIte] at hslot
    have hhl : (inst.rules[ri]'hri).head.length = 1 := by
      have := (hwfB.1 _ (List.getElem_mem hri)).1; omega
    cases hhL : (inst.rules[ri]'hri).head with
    | nil => simp [hhL] at hhl
    | cons o os =>
      cases os with
      | cons _ _ => simp [hhL] at hhl
      | nil =>
        rw [hhL] at hslot; simp only [List.getD_cons_zero] at hslot
        exact ⟨_, congrArg (fun x => [x]) hslot⟩
  · rintro ⟨hH1, hall⟩
    refine ⟨⟨by omega, by omega⟩, fun ri _ => ?_⟩
    by_cases hri : ri < R
    · right
      obtain ⟨a, ha⟩ := hall _ (List.getElem_mem hri)
      have hslot := (decodeRawRules_slot_getD W H P Q R bodyW ri hbodyEq hri).1 0 (by omega)
      have hrEq : (decodeRawRules W H P Q R bodyW).getD ri ⟨[], [], []⟩ = inst.rules[ri]'hri := by
        rw [← hrulesEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri, Option.getD_some]
      rw [hrEq, ha, List.getD_cons_zero, Nat.add_zero] at hslot
      split_ifs at hslot with hpres
      · exact hpres
    · left; omega

/-- Encodes a level mapping `lvl : Fin N → ℕ` (with `lvl a < N`) as an `N * N`-bit prefix-ones
bar matrix: row `a` has `lvl a` leading `true` bits followed by `N - lvl a` `false` bits. -/
def encodeLevelMatrix (N : ℕ) (lvl : Fin N → ℕ) : Word :=
  (List.finRange N).flatMap fun a =>
    List.replicate (min (lvl a) N) true ++ List.replicate (N - min (lvl a) N) false

/-- Exact length of `encodeLevelMatrix N lvl` is `N * N`. -/
theorem encodeLevelMatrix_length (N : ℕ) (lvl : Fin N → ℕ) :
    (encodeLevelMatrix N lvl).length = N * N := by
  rw [encodeLevelMatrix, List.length_flatMap]
  have hmap : ((List.finRange N).map fun a =>
      (List.replicate (min (lvl a) N) true ++ List.replicate (N - min (lvl a) N) false).length) =
      List.replicate N N := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂; simp
  rw [hmap]
  have hsum : ∀ m v : ℕ, (List.replicate m v).sum = m * v := by
    intro m v; induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
  exact hsum N N

/-- Bit lookup in `encodeLevelMatrix N lvl` at row `a < N`, column `k < N`. -/
theorem encodeLevelMatrix_getD (N : ℕ) (lvl : Fin N → ℕ) (a : Fin N) (k : ℕ) (hk : k < N) :
    (encodeLevelMatrix N lvl).getD (a.val * N + k) false = decide (k < lvl a) := by
  have hrowLen : ∀ x : Fin N,
      (List.replicate (min (lvl x) N) true ++ List.replicate (N - min (lvl x) N) false).length = N := by
    intro x; simp
  have hflat : ∀ (xs : List (Fin N)) (i : ℕ) (hi : i < xs.length),
      (xs.flatMap fun x =>
        List.replicate (min (lvl x) N) true ++ List.replicate (N - min (lvl x) N) false).getD
        (i * N + k) false =
      (List.replicate (min (lvl (xs[i]'hi)) N) true ++
        List.replicate (N - min (lvl (xs[i]'hi)) N) false).getD k false := by
    intro xs; induction xs with
    | nil => intro _ hi; cases hi
    | cons x xs ih =>
      intro i hi; cases i with
      | zero =>
        simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hrowLen]; exact hk),
          ← List.getD_eq_getElem?_getD]
      | succ i =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hge : (List.replicate (min (lvl x) N) true ++
            List.replicate (N - min (lvl x) N) false).length ≤ (i + 1) * N + k := by
          rw [hrowLen, Nat.succ_mul]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hrowLen,
          show (i + 1) * N + k - N = i * N + k by rw [Nat.succ_mul]; omega,
          ← List.getD_eq_getElem?_getD]
        exact ih i (by simpa using hi)
  have h1 := hflat (List.finRange N) a.val (by simp)
  have hfinEq : (List.finRange N)[a.val]'(by simp) = a := by simp
  rw [hfinEq] at h1
  rw [encodeLevelMatrix, h1]
  by_cases hlt : k < lvl a
  · have hmin : k < min (lvl a) N := Nat.lt_min.mpr ⟨hlt, hk⟩
    have hltRep : k < (List.replicate (min (lvl a) N) true).length := by simp [hmin]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltRep, List.getElem?_replicate]
    simp [hmin, hlt]
  · have hge : min (lvl a) N ≤ k := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hge]),
      List.length_replicate, List.getElem?_replicate]
    simp [hlt, show k - min (lvl a) N < N - min (lvl a) N by omega]

/-- Counts `true` entries in row `a` of an `N × N` bit matrix `L`. -/
def rowLevel (N : ℕ) (L : Word) (a : Fin N) : ℕ :=
  ((List.range N).filter fun k => L.getD (a.val * N + k) false).length

/-- Upper bound `rowLevel N L a ≤ N`. -/
theorem rowLevel_le (N : ℕ) (L : Word) (a : Fin N) : rowLevel N L a ≤ N :=
  (List.length_filter_le _ _).trans (by simp)

/-- Prefix-ones monotonicity property for an `N × N` bit matrix `L`: if `L[a*N + k + 1] = true`
then `L[a*N + k] = true`. -/
def IsPrefixOnesMatrix (N : ℕ) (L : Word) : Prop :=
  ∀ a : Fin N, ∀ k : ℕ, k + 1 < N →
    L.getD (a.val * N + (k + 1)) false = true → L.getD (a.val * N + k) false = true

/-- In a prefix-ones matrix `L`, `L[a*N + k] = true` iff `k < rowLevel N L a` (for `k < N`). -/
theorem prefixOnes_getD_iff {N : ℕ} {L : Word} (hpre : IsPrefixOnesMatrix N L)
    (a : Fin N) {k : ℕ} (hk : k < N) :
    L.getD (a.val * N + k) false = true ↔ k < rowLevel N L a := by
  have hdown : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < N →
      L.getD (a.val * N + j₂) false = true → L.getD (a.val * N + j₁) false = true := by
    intro j₁ j₂ hle hj2 h2
    induction hle with
    | refl => exact h2
    | @step m _ ih => exact ih (by omega) (hpre a m (by omega) h2)
  constructor
  · intro hkt
    have hsub : List.range (k + 1) ⊆ (List.range N).filter (fun j => L.getD (a.val * N + j) false) := by
      intro j hj; rw [List.mem_range] at hj
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hdown j k (by omega) hk hkt⟩
    have hle := List.Subperm.length_le (List.subperm_of_subset List.nodup_range hsub)
    simp only [List.length_range] at hle; unfold rowLevel; omega
  · intro hlt
    by_contra hkf
    have hsub : (List.range N).filter (fun j => L.getD (a.val * N + j) false) ⊆ List.range k := by
      intro j hj; rw [List.mem_filter, List.mem_range] at hj; rw [List.mem_range]
      by_contra hge; exact hkf (hdown k j (by omega) hj.1 hj.2)
    have hle := List.Subperm.length_le (List.subperm_of_subset (List.nodup_range.filter _) hsub)
    simp only [List.length_range] at hle; unfold rowLevel at hlt; omega

/-- In a prefix-ones matrix `L`, strict comparison `rowLevel N L b < rowLevel N L a` is equivalent
to `∃ k < N, L[a*N + k] = true ∧ L[b*N + k] = false`. -/
theorem rowLevel_lt_iff {N : ℕ} {L : Word} (hpre : IsPrefixOnesMatrix N L) (a b : Fin N) :
    rowLevel N L b < rowLevel N L a ↔
      ∃ k < N, L.getD (a.val * N + k) false = true ∧ L.getD (b.val * N + k) false = false := by
  constructor
  · intro hlt
    have hblt : rowLevel N L b < N := Nat.lt_of_lt_of_le hlt (rowLevel_le N L a)
    refine ⟨rowLevel N L b, hblt, (prefixOnes_getD_iff hpre a hblt).mpr hlt, ?_⟩
    cases h : L.getD (b.val * N + rowLevel N L b) false with
    | false => rfl
    | true => exact (Nat.lt_irrefl _ ((prefixOnes_getD_iff hpre b hblt).mp h)).elim
  · rintro ⟨k, hk, ha, hb⟩
    have hka : k < rowLevel N L a := (prefixOnes_getD_iff hpre a hk).mp ha
    have hkb : ¬(k < rowLevel N L b) := fun h => by
      have := (prefixOnes_getD_iff hpre b hk).mpr h; rw [hb] at this; cases this
    omega

/-- `BoolProg` verifying a candidate witness `y = pairWord M_w L_w` for normal-program stable-model
existence on `x = fstWord .id` (via `isStableModel_iff_model_and_levelMap`). -/
def normalStableVerifyProg : BoolProg :=
  let w := .fst .id; let y := .snd .id
  let M_w := .fst y; let L_w := .snd y
  let nU := dpNUnary w; let wU := dpWUnary w
  let hU := dpHUnary w; let pU := dpPUnary w; let qU := dpQUnary w
  let rU := dpRUnary w; let bW := dpBodyW w
  let hpU := .append hU pU
  let hdrOk := .and (.and (.and (validDisjProgProg w) (isNormalProgHeader w)) (.isPair y))
    (.and (eqLenProg M_w nU) (eqLenProg L_w (.mulUnary nU nU)))
  let modelOk := isPosDisjReductModelProg w M_w M_w
  let preOk :=
    .forAllIdx .inputLen (
      .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) nU))
      (.forAllIdx .inputLen (
        .or (.not (ltLenProg (.cons true (.unaryExpr (.loopVar 0))) nU))
        (let idx0 := .append (.mulUnary (.unaryExpr (.loopVar 1)) nU) (.unaryExpr (.loopVar 0))
         .or (.not (.bitAt L_w (.cons true idx0))) (.bitAt L_w idx0)))))
  let suppOk :=
    .forAllIdx .inputLen (
      .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) nU))
      (.or (.not (.bitAt M_w (.unaryExpr (.loopVar 0))))
      (.existsIdx .inputLen (
        .and (ltLenProg (.unaryExpr (.loopVar 0)) rU)
        (let aU := .unaryExpr (.loopVar 1)
         let riU := .unaryExpr (.loopVar 0)
         let headOff := dpSlotBitOffProg w riU (.const []) (.const [])
         let headEqA := binEqUnaryProg (.slice bW (.cons true headOff) wU) aU
         let negOk :=
           .forAllIdx .inputLen (
             .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) qU))
             (let off := dpSlotBitOffProg w (.unaryExpr (.loopVar 1)) hpU (.unaryExpr (.loopVar 0))
              .or (.not (.bitAt bW off)) (.not (.bitAtBin M_w (.slice bW (.cons true off) wU)))))
         let posLvlOk :=
           .forAllIdx .inputLen (
             .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) pU))
             (let off := dpSlotBitOffProg w (.unaryExpr (.loopVar 1)) hU (.unaryExpr (.loopVar 0))
              let atomBits := .slice bW (.cons true off) wU
              let offS := dpSlotBitOffProg w (.unaryExpr (.loopVar 2)) hU (.unaryExpr (.loopVar 1))
              .or (.not (.bitAt bW off))
              (.and (.bitAtBin M_w atomBits)
                (.existsIdx .inputLen (
                  .and (ltLenProg (.unaryExpr (.loopVar 0)) nU)
                  (.and (binEqUnaryProg (.slice bW (.cons true offS) wU) (.unaryExpr (.loopVar 0)))
                  (.existsIdx .inputLen (
                    .and (ltLenProg (.unaryExpr (.loopVar 0)) nU)
                    (.and
                      (.bitAt L_w (.append (.mulUnary (.unaryExpr (.loopVar 4)) nU) (.unaryExpr (.loopVar 0))))
                      (.not (.bitAt L_w (.append (.mulUnary (.unaryExpr (.loopVar 1)) nU)
                        (.unaryExpr (.loopVar 0))))))))))))))
         .and (.and headEqA negOk) posLvlOk)))))
  .and (.and hdrOk modelOk) (.and preOk suppOk)

/-- **Marek–Truszczyński (1991) `NP` Membership (`normalStableExist_in_sigma1`):**
Normal-program stable-model existence `NormalStableExistLang` belongs to `Σ₁ᴾ = NP`
(`InQuantSigma 1`). -/
theorem normalStableExist_in_sigma1 : InQuantSigma 1 NormalStableExistLang := by
  let pBound : PolyBound := ⟨3, 2⟩
  refine ⟨pBound, (⟨normalStableVerifyProg⟩ : PolyTimeMachine).run,
    ⟨⟨normalStableVerifyProg⟩, fun _ => rfl⟩, fun x => ?_⟩
  rw [normalStableExistLang_iff]
  change (∃ inst, decodeDisjProg x = some inst ∧ inst.IsNormal ∧
      ∃ M : Finset (Fin inst.numAtoms), IsStableModel inst.toNormalProg M) ↔
    ∃ y : Word, y.length ≤ pBound.eval x.length ∧ evalB normalStableVerifyProg (pairWord x y) [] = true
  have hfst : ∀ (y : Word) (env : List ℕ), evalW (.fst .id) (pairWord x y) env = x := fun _ _ => by
    simp [evalW]
  have hxLe : ∀ y : Word, x.length ≤ (pairWord x y).length := fun y => by
    rw [pairWord_length]; omega
  have hver : ∀ y : Word,
      evalB normalStableVerifyProg (pairWord x y) [] = true ↔
      ∃ (inst : DisjProgInst) (M_w L_w : Word),
        decodeDisjProg x = some inst ∧ inst.IsNormal ∧
        y = pairWord M_w L_w ∧ M_w.length = inst.numAtoms ∧ L_w.length = inst.numAtoms * inst.numAtoms ∧
        IsClassicalModel inst.toNormalProg (wordToFinset inst.numAtoms M_w) ∧
        IsPrefixOnesMatrix inst.numAtoms L_w ∧
        ∀ a ∈ wordToFinset inst.numAtoms M_w,
          ∃ r ∈ inst.toNormalProg, r.head = a ∧
            (∀ c ∈ r.neg, c ∉ wordToFinset inst.numAtoms M_w) ∧
            ∀ b ∈ r.pos, b ∈ wordToFinset inst.numAtoms M_w ∧
              rowLevel inst.numAtoms L_w b < rowLevel inst.numAtoms L_w a := by
    intro y
    set z := pairWord x y
    have hfstZ : ∀ env : List ℕ, evalW (.fst .id) z env = x := hfst y
    have hvalid := evalB_validDisjProgProg (.fst .id) z
      (fun env => by rw [hfstZ env, hfstZ []]) (by rw [hfstZ []]; exact hxLe y)
    rw [hfstZ []] at hvalid
    constructor
    · intro htrue
      unfold normalStableVerifyProg at htrue
      simp only [evalB, Bool.and_eq_true] at htrue
      obtain ⟨⟨⟨⟨⟨hvB, hnB⟩, hyPair⟩, hMLen⟩, hmodB⟩, hpreB, hsuppB⟩ := htrue
      rw [hvalid] at hvB
      obtain ⟨inst, hdec⟩ := Option.isSome_iff_exists.mp hvB
      have hwfB := decodeDisjProg_wf_and_bounds hdec
      obtain ⟨bodyW, hxForm, hbodyEq, hrulesEq, _⟩ := (decodeDisjProg_eq_some_iff x inst).mp hdec
      have hnorm : inst.IsNormal := by
        have hn := evalB_isNormalProgHeader (.fst .id) z
          (fun env => by rw [hfstZ env, hfstZ []]) (by rw [hfstZ []]; exact hdec) (by rw [hfstZ []]; exact hxLe y)
        rw [hn] at hnB; exact of_decide_eq_true hnB
      obtain ⟨⟨M_w, L_w⟩, hyP⟩ := Option.isSome_iff_exists.mp (by simpa [evalW, z] using hyPair)
      have hyEq : y = pairWord M_w L_w := unpairWord_sound hyP
      subst hyEq
      set N := inst.numAtoms; set W := inst.atomWidth
      set H := inst.headWidth; set P := inst.posWidth; set Q := inst.negWidth; set R := inst.rules.length
      have hMlen : M_w.length = N := by
        simp only [eqLenProg, dpNUnary, evalB, evalW, z, fstWord_pairWord, sndWord_pairWord,
          hxForm, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq] at hMLen
        omega
      have hLlen : L_w.length = N * N := by
        simp only [eqLenProg, dpNUnary, evalB, evalW, z, fstWord_pairWord, sndWord_pairWord,
          hxForm, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq] at hMLen
        omega
      have hcl : IsClassicalModel inst.toNormalProg (wordToFinset N M_w) := by
        have hm := evalB_isPosDisjReductModelProg (.fst .id) (.fst (.snd .id)) (.fst (.snd .id)) z
          (fun env => by rw [hfstZ env, hfstZ []]) (fun _ => rfl) (fun _ => rfl)
          (by rw [hfstZ []]; exact hdec) (by rw [hfstZ []]; exact hxLe _)
        simp only [evalW, z, sndWord_pairWord, fstWord_pairWord] at hm
        rw [hm] at hmodB
        have hmd := of_decide_eq_true hmodB
        rw [← DisjProgInst.ofNormal_toNormalProg hwfB.1 hnorm, disjReduct_ofNormal,
          isPosDisjModel_ofPos_iff, isPosModel_iff_posTP_subset,
          ← isClassicalModel_iff_posTP_reduct_subset] at hmd
        exact hmd
      have hNle : N ≤ (pairWord x (pairWord M_w L_w)).length := Nat.le_trans hwfB.2.1 (hxLe _)
      have hRle : R ≤ (pairWord x (pairWord M_w L_w)).length := Nat.le_trans hwfB.2.2.2.2.2.2 (hxLe _)
      have hPle : P ≤ (pairWord x (pairWord M_w L_w)).length := Nat.le_trans hwfB.2.2.2.2.1 (hxLe _)
      have hQle : Q ≤ (pairWord x (pairWord M_w L_w)).length := Nat.le_trans hwfB.2.2.2.2.2.1 (hxLe _)
      rw [hxForm] at hNle hRle hPle hQle
      have hpreMat : IsPrefixOnesMatrix N L_w := by
        simp only [dpNUnary, ltLenProg, evalB, evalB_or, evalB_bitAt, evalW, evalW_cons,
          PolyNatExpr.eval, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, z, fstWord_pairWord, sndWord_pairWord, hxForm,
          List.length_cons, List.length_replicate, List.length_append,
          List.getD_cons_zero, List.getD_cons_succ] at hpreB
        intro a k hk h1
        have haN : a.val < N := a.isLt
        rcases hpreB a.val (by omega) with hbad | hok
        · exact (hbad (by omega)).elim
        · rcases hok k (by omega) with hbad' | (h0 | ht)
          · exact (hbad' (by omega)).elim
          · rw [show a.val * N + (k + 1) = a.val * N + k + 1 by omega] at h1
            rw [h1] at h0; cases h0
          · exact ht
      have hsupp : ∀ a ∈ wordToFinset N M_w,
          ∃ r ∈ inst.toNormalProg, r.head = a ∧
            (∀ c ∈ r.neg, c ∉ wordToFinset N M_w) ∧
            ∀ b ∈ r.pos, b ∈ wordToFinset N M_w ∧ rowLevel N L_w b < rowLevel N L_w a := by
        simp only [dpNUnary, dpRUnary, dpHUnary, dpPUnary, dpQUnary, dpWUnary, dpBodyW,
          dpSlotBitOffProg, ltLenProg, binEqUnaryProg, evalB, evalB_or, evalB_existsIdx, evalB_bitAt,
          evalW, evalW_cons, PolyNatExpr.eval, List.all_eq_true, List.any_eq_true, List.mem_range,
          Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq, z, fstWord_pairWord, sndWord_pairWord, hxForm, List.length_cons,
          List.length_replicate, List.length_append, List.length_nil, Nat.add_zero,
          List.getD_cons_zero, List.getD_cons_succ] at hsuppB
        intro a haM
        have haN : a.val < N := a.isLt
        rcases hsuppB a.val (by omega) with hbad | (hna | hexR)
        · exact (hbad (by omega)).elim
        · rw [(mem_wordToFinset_iff N M_w a).mp haM] at hna; cases hna
        · obtain ⟨ri, _, hriLt, ⟨⟨hbe1, hbe2⟩, hnegOk⟩, hposLvl⟩ := hexR
          have hri : ri < R := by omega
          set rRaw := inst.rules[ri]'hri
          have hslot := decodeRawRules_slot_getD W H P Q R bodyW ri hbodyEq hri
          have hrEq : (decodeRawRules W H P Q R bodyW).getD ri ⟨[], [], []⟩ = rRaw := by
            rw [← hrulesEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri, Option.getD_some]
          rw [hrEq] at hslot
          have hrWf := hwfB.1 rRaw (List.getElem_mem hri)
          obtain ⟨hv, hheadForm⟩ := hnorm.2 rRaw (List.getElem_mem hri)
          have hvLt : hv < N := (hrWf.2.2.2 (some hv) (by simp [hheadForm]) hv rfl).1
          have hrNormMem : (⟨⟨hv, hvLt⟩, toFinAtoms N rRaw.pos, toFinAtoms N rRaw.neg⟩ :
              NormalRule (Fin N)) ∈ inst.toNormalProg := by
            unfold DisjProgInst.toNormalProg
            exact List.mem_filterMap.mpr ⟨rRaw, List.getElem_mem hri, by
              simp only [hheadForm, show hv < inst.numAtoms from hvLt, ↓reduceDIte]; rfl⟩
          have hH1 : H = 1 := hnorm.1
          have hhead0 := hslot.1 0 (by omega)
          rw [hheadForm, List.getD_cons_zero, Nat.add_zero] at hhead0
          have hvEqA : hv = a.val := by
            split_ifs at hhead0 with hpres
            · simp only [Option.some.injEq] at hhead0
              rw [getD_replicate_true, decide_eq_false_iff_not] at hbe1
              rw [show true :: List.replicate a.val true = List.replicate (a.val + 1) true from rfl,
                getD_replicate_true, decide_eq_true_eq] at hbe2
              omega
          refine ⟨⟨⟨hv, hvLt⟩, toFinAtoms N rRaw.pos, toFinAtoms N rRaw.neg⟩, hrNormMem,
            Fin.ext hvEqA, ?_, ?_⟩
          · intro c hc hcM
            rw [mem_toFinAtoms_iff] at hc
            obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hc
            have hjQ : j < Q := by have := hrWf.2.2.1; omega
            have hs := hslot.2.2 j hjQ
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjEq] at hs
            split_ifs at hs with hpres
            · simp only [Option.some.injEq] at hs
              rcases hnegOk j (by omega) with hbad | (hnp | hM0)
              · exact (hbad (by omega)).elim
              · rw [hpres] at hnp; cases hnp
              · have hcT := (mem_wordToFinset_iff N M_w c).mp hcM
                rw [hs] at hcT; rw [hcT] at hM0; cases hM0
          · intro b hb
            rw [mem_toFinAtoms_iff] at hb
            obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hb
            have hjP : j < P := by have := hrWf.2.1; omega
            have hs := hslot.2.1 j hjP
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjEq] at hs
            split_ifs at hs with hpres
            · simp only [Option.some.injEq] at hs
              rcases hposLvl j (by omega) with hbad | (hnp | ⟨hMb, hexB⟩)
              · exact (hbad (by omega)).elim
              · rw [hpres] at hnp; cases hnp
              · refine ⟨(mem_wordToFinset_iff N M_w b).mpr (by rw [hs]; exact hMb), ?_⟩
                obtain ⟨bv, _, hbvLt, ⟨hbb1, hbb2⟩, k, _, hkLt, hLa, hLb⟩ := hexB
                rw [getD_replicate_true, decide_eq_false_iff_not] at hbb1
                rw [show true :: List.replicate bv true = List.replicate (bv + 1) true from rfl,
                  getD_replicate_true, decide_eq_true_eq] at hbb2
                have hbvEq : b.val = bv := by omega
                rw [rowLevel_lt_iff hpreMat a b]
                exact ⟨k, by omega, hLa, hbvEq ▸ hLb⟩
      exact ⟨inst, M_w, L_w, hdec, hnorm, rfl, hMlen, hLlen, hcl, hpreMat, hsupp⟩
    · rintro ⟨inst, M_w, L_w, hdec, hnorm, rfl, hMlen, hLlen, hcl, hpreMat, hsupp⟩
      have hwfB := decodeDisjProg_wf_and_bounds hdec
      obtain ⟨bodyW, hxForm, hbodyEq, hrulesEq, _⟩ := (decodeDisjProg_eq_some_iff x inst).mp hdec
      set N := inst.numAtoms; set W := inst.atomWidth
      set H := inst.headWidth; set P := inst.posWidth; set Q := inst.negWidth; set R := inst.rules.length
      have hNle : N ≤ (pairWord x (pairWord M_w L_w)).length := Nat.le_trans hwfB.2.1 (hxLe _)
      have hRle : R ≤ (pairWord x (pairWord M_w L_w)).length := Nat.le_trans hwfB.2.2.2.2.2.2 (hxLe _)
      rw [hxForm] at hNle hRle
      have hvalT : evalB (validDisjProgProg (.fst .id)) z [] = true := by rw [hvalid, hdec]; rfl
      have hnormT : evalB (isNormalProgHeader (.fst .id)) z [] = true := by
        rw [evalB_isNormalProgHeader (.fst .id) z (fun env => by rw [hfstZ env, hfstZ []])
          (by rw [hfstZ []]; exact hdec) (by rw [hfstZ []]; exact hxLe _)]
        exact decide_eq_true hnorm
      have hmodT : evalB (isPosDisjReductModelProg (.fst .id) (.fst (.snd .id)) (.fst (.snd .id)))
          z [] = true := by
        rw [evalB_isPosDisjReductModelProg (.fst .id) (.fst (.snd .id)) (.fst (.snd .id)) z
          (fun env => by rw [hfstZ env, hfstZ []]) (fun _ => rfl) (fun _ => rfl)
          (by rw [hfstZ []]; exact hdec) (by rw [hfstZ []]; exact hxLe _)]
        simp only [evalW, z, sndWord_pairWord, fstWord_pairWord, decide_eq_true_eq]
        rw [← DisjProgInst.ofNormal_toNormalProg hwfB.1 hnorm, disjReduct_ofNormal,
          isPosDisjModel_ofPos_iff, isPosModel_iff_posTP_subset,
          ← isClassicalModel_iff_posTP_reduct_subset]
        exact hcl
      unfold normalStableVerifyProg
      simp only [evalB, Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨hvalT, hnormT⟩, by simp [evalW, z]⟩,
        by simp [eqLenProg, dpNUnary, evalB, evalW, z, hxForm, hMlen, hLlen]⟩, hmodT⟩, ?_, ?_⟩
      · simp only [dpNUnary, ltLenProg, evalB, evalB_or, evalB_bitAt, evalW, evalW_cons,
          PolyNatExpr.eval, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, z, fstWord_pairWord, sndWord_pairWord, hxForm,
          List.length_cons, List.length_replicate, List.length_append,
          List.getD_cons_zero, List.getD_cons_succ]
        intro a _; by_cases ha : a < N
        · right; intro k _; by_cases hk : k + 1 < N
          · right; by_cases h1 : L_w.getD (a * N + k + 1) false = true
            · right; exact hpreMat ⟨a, ha⟩ k hk (by simpa [show a * N + (k + 1) = a * N + k + 1 by omega] using h1)
            · left; cases h : L_w.getD (a * N + k + 1) false <;> simp_all
          · left; omega
        · left; omega
      · simp only [dpNUnary, dpRUnary, dpHUnary, dpPUnary, dpQUnary, dpWUnary, dpBodyW,
          dpSlotBitOffProg, ltLenProg, binEqUnaryProg, evalB, evalB_or, evalB_existsIdx, evalB_bitAt,
          evalW, evalW_cons, PolyNatExpr.eval, List.all_eq_true, List.any_eq_true, List.mem_range,
          Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq, z, fstWord_pairWord, sndWord_pairWord, hxForm, List.length_cons,
          List.length_replicate, List.length_append, List.length_nil, Nat.add_zero,
          List.getD_cons_zero, List.getD_cons_succ]
        intro a _; by_cases ha : a < N
        · right; by_cases haM : M_w.getD a false = true
          · right
            obtain ⟨rNorm, hrNorm, hheadEq, hnegOk, hposOk⟩ :=
              hsupp ⟨a, ha⟩ ((mem_wordToFinset_iff N M_w ⟨a, ha⟩).mpr haM)
            unfold DisjProgInst.toNormalProg at hrNorm
            obtain ⟨rRaw, hrRaw, hrSome⟩ := List.mem_filterMap.mp hrNorm
            obtain ⟨ri, hri, rfl⟩ := List.mem_iff_getElem.mp hrRaw
            have hrWf := hwfB.1 _ (List.getElem_mem hri)
            obtain ⟨hv, hheadForm⟩ := hnorm.2 _ (List.getElem_mem hri)
            have hvLt : hv < N := (hrWf.2.2.2 (some hv) (by simp [hheadForm]) hv rfl).1
            simp only [hheadForm, show hv < inst.numAtoms from hvLt, ↓reduceDIte, Option.some.injEq] at hrSome
            rw [← hrSome] at hheadEq hnegOk hposOk; simp only [Fin.ext_iff] at hheadEq
            have hslot := decodeRawRules_slot_getD W H P Q R bodyW ri hbodyEq hri
            have hrEq : (decodeRawRules W H P Q R bodyW).getD ri ⟨[], [], []⟩ = inst.rules[ri]'hri := by
              rw [← hrulesEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri, Option.getD_some]
            rw [hrEq] at hslot
            have hH1 : H = 1 := hnorm.1
            have hhead0 := hslot.1 0 (by omega)
            rw [hheadForm, List.getD_cons_zero, Nat.add_zero] at hhead0
            have hheadBits : bitsToNat ((bodyW.drop (ri * (H + P + Q) * (W + 1) + 1)).take W) = a := by
              split_ifs at hhead0 with hpres
              · simp only [Option.some.injEq] at hhead0; omega
            refine ⟨ri, by omega, by omega, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
            · rw [hheadBits, getD_replicate_true]; simp
            · rw [hheadBits, show true :: List.replicate a true = List.replicate (a + 1) true from rfl,
                getD_replicate_true]; simp
            · intro j _; by_cases hjQ : j < Q
              · right
                by_cases hpres : bodyW.getD ((ri * (H + P + Q) + (H + P) + j) * (W + 1)) false = true
                · right
                  have hs := hslot.2.2 j hjQ; rw [hpres] at hs; simp only [↓reduceIte] at hs
                  set v := bitsToNat ((bodyW.drop ((ri * (H + P + Q) + (H + P) + j) * (W + 1) + 1)).take W)
                  have hjL : j < (inst.rules[ri]'hri).neg.length := by have := hrWf.2.2.1; omega
                  have hvMem : some v ∈ (inst.rules[ri]'hri).neg := by
                    rw [← hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
                    exact List.getElem_mem hjL
                  have hvLt' : v < N := (hrWf.2.2.2 (some v) (by simp [hvMem]) v rfl).1
                  have hnotM := hnegOk ⟨v, hvLt'⟩ ((mem_toFinAtoms_iff N _ ⟨v, hvLt'⟩).mpr hvMem)
                  rw [mem_wordToFinset_iff] at hnotM
                  cases h : M_w.getD v false <;> simp_all
                · left; cases h : bodyW.getD ((ri * (H + P + Q) + (H + P) + j) * (W + 1)) false <;> simp_all
              · left; omega
            · intro j _; by_cases hjP : j < P
              · right
                by_cases hpres : bodyW.getD ((ri * (H + P + Q) + H + j) * (W + 1)) false = true
                · right
                  have hs := hslot.2.1 j hjP; rw [hpres] at hs; simp only [↓reduceIte] at hs
                  set v := bitsToNat ((bodyW.drop ((ri * (H + P + Q) + H + j) * (W + 1) + 1)).take W)
                  have hjL : j < (inst.rules[ri]'hri).pos.length := by have := hrWf.2.1; omega
                  have hvMem : some v ∈ (inst.rules[ri]'hri).pos := by
                    rw [← hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
                    exact List.getElem_mem hjL
                  have hvLt' : v < N := (hrWf.2.2.2 (some v) (by simp [hvMem]) v rfl).1
                  obtain ⟨hbM, hblt⟩ := hposOk ⟨v, hvLt'⟩ ((mem_toFinAtoms_iff N _ ⟨v, hvLt'⟩).mpr hvMem)
                  obtain ⟨k, hkN, hLa, hLb⟩ := (rowLevel_lt_iff hpreMat ⟨a, ha⟩ ⟨v, hvLt'⟩).mp hblt
                  refine ⟨(mem_wordToFinset_iff N M_w ⟨v, hvLt'⟩).mp hbM, v, by omega, by omega,
                    ⟨by rw [getD_replicate_true]; simp,
                     by rw [show true :: List.replicate v true = List.replicate (v + 1) true from rfl,
                       getD_replicate_true]; simp⟩,
                    k, by omega, by omega, hLa, hLb⟩
                · left; cases h : bodyW.getD ((ri * (H + P + Q) + H + j) * (W + 1)) false <;> simp_all
              · left; omega
          · left; cases h : M_w.getD a false <;> simp_all
        · left; omega
  constructor
  · rintro ⟨inst, hdec, hnorm, M, hst⟩
    have hwfB := decodeDisjProg_wf_and_bounds hdec
    obtain ⟨hcl, lvl, hlvlLt, hsupp⟩ := (isStableModel_iff_model_and_levelMap inst.toNormalProg M).mp hst
    set M_w := finsetToWord inst.numAtoms M
    set L_w := encodeLevelMatrix inst.numAtoms lvl
    refine ⟨pairWord M_w L_w, ?_, (hver (pairWord M_w L_w)).mpr ?_⟩
    · rw [pairWord_length, finsetToWord_length, encodeLevelMatrix_length]
      have hNle : inst.numAtoms ≤ x.length := hwfB.2.1
      simp only [pBound, PolyBound.eval]; nlinarith
    · have hpre : IsPrefixOnesMatrix inst.numAtoms L_w := by
        intro a k hk h1
        rw [encodeLevelMatrix_getD inst.numAtoms lvl a (k + 1) hk] at h1
        rw [encodeLevelMatrix_getD inst.numAtoms lvl a k (by omega)]
        exact decide_eq_true (by have := of_decide_eq_true h1; omega)
      have hrowEq : ∀ a : Fin inst.numAtoms, rowLevel inst.numAtoms L_w a = lvl a := by
        intro a; unfold rowLevel
        have hflt : (List.range inst.numAtoms).filter (fun k => L_w.getD (a.val * inst.numAtoms + k) false) =
            List.range (lvl a) := by
          have haLt : lvl a < inst.numAtoms := by simpa using hlvlLt a
          have haux : ∀ m : ℕ, m ≤ inst.numAtoms →
              (List.range m).filter (fun k => L_w.getD (a.val * inst.numAtoms + k) false) =
              List.range (min m (lvl a)) := by
            intro m hm; induction m with
            | zero => simp
            | succ m ih =>
              rw [List.range_succ, List.filter_append, ih (by omega), List.filter_cons, List.filter_nil,
                encodeLevelMatrix_getD inst.numAtoms lvl a m (by omega)]
              by_cases hml : m < lvl a
              · simp [hml, show min (m + 1) (lvl a) = m + 1 by omega, show min m (lvl a) = m by omega,
                  List.range_succ]
              · simp [hml, show min (m + 1) (lvl a) = lvl a by omega, show min m (lvl a) = lvl a by omega]
          simpa [Nat.min_eq_right (Nat.le_of_lt haLt)] using haux inst.numAtoms le_rfl
        rw [hflt, List.length_range]
      refine ⟨inst, M_w, L_w, hdec, hnorm, rfl, finsetToWord_length _ _, encodeLevelMatrix_length _ _,
        by simpa [M_w] using hcl, hpre, ?_⟩
      intro a ha
      rw [show wordToFinset inst.numAtoms M_w = M from wordToFinset_finsetToWord _ _] at ha ⊢
      obtain ⟨r, hr, hhead, hneg, hpos⟩ := hsupp a ha
      exact ⟨r, hr, hhead, hneg, fun b hb =>
        ⟨(hpos b hb).1, by rw [hrowEq b, hrowEq a]; exact (hpos b hb).2⟩⟩
  · rintro ⟨y, _, htrue⟩
    obtain ⟨inst, M_w, L_w, hdec, hnorm, _, _, _, hcl, _, hsupp⟩ := (hver y).mp htrue
    exact ⟨inst, hdec, hnorm, wordToFinset inst.numAtoms M_w,
      isStableModel_of_model_and_levelMap hcl (fun a => rowLevel inst.numAtoms L_w a) hsupp⟩

/-! ### Constructive Polynomial-Time Reduction `QBF_1 (3-SAT) ≤_m^p NormalStableExistLang` -/

/-- Canonical 1-atom unsatisfiable normal program instance `{ 0 ← ¬0 }` (`w ← ¬w`). -/
def unsatNormInst : DisjProgInst where
  numAtoms := 1
  atomWidth := 1
  headWidth := 1
  posWidth := 0
  negWidth := 1
  rules := [⟨[some 0], [], [some 0]⟩]

/-- `unsatNormInst` is well-formed, normal, and admits zero stable models. -/
theorem unsatNormInst_spec :
    unsatNormInst.WellFormed ∧ unsatNormInst.IsNormal ∧
    NormalStableExistLang (encodeDisjProg unsatNormInst) = false := by
  have hwf : unsatNormInst.WellFormed := by
    intro r hr
    simp only [unsatNormInst, List.mem_singleton] at hr; subst hr
    refine ⟨rfl, rfl, rfl, fun o ho v hv => ?_⟩
    simp only [List.append_nil, List.mem_append, List.mem_singleton] at ho
    rcases ho with rfl | rfl <;> (simp only [Option.some.injEq] at hv; subst hv; decide)
  have hnorm : unsatNormInst.IsNormal := ⟨rfl, fun r hr => by
    simp only [unsatNormInst, List.mem_singleton] at hr; subst hr; exact ⟨0, rfl⟩⟩
  refine ⟨hwf, hnorm, ?_⟩
  rw [Bool.eq_false_iff]; intro htrue
  obtain ⟨inst, hdec, _, M, hst⟩ := (normalStableExistLang_iff _).mp htrue
  rw [decodeDisjProg_encodeDisjProg hwf] at hdec
  simp only [Option.some.injEq] at hdec; subst hdec
  have hsupp := isStableModel_supported hst ⟨0, by decide⟩
  simp [unsatNormInst, DisjProgInst.toNormalProg, toFinAtoms] at hsupp
  tauto

/-- Arithmetic helper: `2 * m + 1 < 2 ^ (m + 2)` for every `m : ℕ`. -/
theorem two_mul_add_one_lt_pow_add_two (m : ℕ) : 2 * m + 1 < 2 ^ (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
    omega

/-- Structural unpacking law for `decodeQBFk 1 x = some φ`. -/
theorem decodeQBFk1_eq_some_iff (x : Word) (φ : QBFkInst 1) :
    decodeQBFk 1 x = some φ ↔
      ∃ bodyW : Word,
        x = pairWord
              (pairWord (pairWord (List.replicate (φ.blockLens 0) true) []) (List.replicate φ.litWidth true))
              (pairWord (List.replicate φ.matrix.length true) bodyW) ∧
        bodyW.length = φ.matrix.length * (3 * (φ.litWidth + 1)) ∧
        φ.matrix = decodeMatrix φ.litWidth φ.matrix.length bodyW := by
  have hmatLen : ∀ W C bw, (decodeMatrix W C bw).length = C := by
    intro W C; induction C with
    | zero => intro _; rfl
    | succ C ih => intro bw; simp [decodeMatrix, ih]
  constructor
  · intro hdec
    unfold decodeQBFk at hdec
    cases hu : unpairWord x with
    | none => simp [hu] at hdec
    | some p =>
      rcases p with ⟨hdr, bp⟩; simp only [hu] at hdec
      cases hu1 : unpairWord hdr with
      | none => simp [hu1] at hdec
      | some p1 =>
        rcases p1 with ⟨bW0, wU⟩
        cases hu2 : unpairWord bp with
        | none => simp [hu1, hu2] at hdec
        | some p2 =>
          rcases p2 with ⟨cU, bW⟩; simp only [hu1, hu2] at hdec
          split_ifs at hdec with hcond
          cases hdb : decodeBlockLens 1 bW0 with
          | none => simp [hdb] at hdec
          | some lens =>
            simp only [hdb, Option.some.injEq] at hdec; subst hdec
            simp only [decodeBlockLens] at hdb
            cases hu3 : unpairWord bW0 with
            | none => simp [hu3] at hdb
            | some p3 =>
              rcases p3 with ⟨nU, rest0⟩; simp only [hu3] at hdb
              split_ifs at hdb with hnAll
              cases rest0 with
              | cons _ _ => simp [decodeBlockLens] at hdb
              | nil =>
                simp only [decodeBlockLens, Option.some.injEq] at hdb; subst hdb
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                have hxEq := unpairWord_sound hu
                rw [unpairWord_sound hu1, unpairWord_sound hu2, unpairWord_sound hu3,
                  eq_replicate_true_of_all hnAll, eq_replicate_true_of_all hcond.1.1,
                  eq_replicate_true_of_all hcond.1.2] at hxEq
                refine ⟨bW, ?_, ?_, ?_⟩
                · simpa [hmatLen] using hxEq
                · simpa [hmatLen] using hcond.2
                · simp [hmatLen]
  · rintro ⟨bodyW, rfl, hlen, hmat⟩
    have hrep : ∀ k : ℕ, (List.replicate k true).all (· == true) = true := fun k => by simp
    unfold decodeQBFk
    simp only [unpairWord_pairWord, hrep, List.length_replicate, hlen, decide_true, Bool.and_self,
      ↓reduceIte, decodeBlockLens, ← hmat, Option.some.injEq]
    cases φ with
    | mk lens W mat =>
      simp only [QBFkInst.mk.injEq, and_true]
      funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl

/-- Exact clause-literal decoding lemma for `decodeMatrix`. -/
theorem decodeMatrix_clause_getElem (W : ℕ) :
    ∀ (C : ℕ) (bw : Word) (c : ℕ),
      bw.length = C * (3 * (W + 1)) → c < C →
      let cl := (decodeMatrix W C bw).getD c (mkUnit3 ⟨0, false⟩)
      let cw := 3 * (W + 1)
      (cl.l₁.pos = bw.getD (c * cw) false ∧
       cl.l₁.varIdx = bitsToNat ((bw.drop (c * cw + 1)).take W) ∧
       ((bw.drop (c * cw + 1)).take W).length = W) ∧
      (cl.l₂.pos = bw.getD (c * cw + (W + 1)) false ∧
       cl.l₂.varIdx = bitsToNat ((bw.drop (c * cw + (W + 1) + 1)).take W) ∧
       ((bw.drop (c * cw + (W + 1) + 1)).take W).length = W) ∧
      (cl.l₃.pos = bw.getD (c * cw + 2 * (W + 1)) false ∧
       cl.l₃.varIdx = bitsToNat ((bw.drop (c * cw + 2 * (W + 1) + 1)).take W) ∧
       ((bw.drop (c * cw + 2 * (W + 1) + 1)).take W).length = W)
  | 0, _, _, _, hc => by cases hc
  | C + 1, bw, 0, hlen, _ => by
    have hcw : 3 * (W + 1) ≤ bw.length := by rw [hlen]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos C)
    have hlit1 : ∀ off, off + (W + 1) ≤ 3 * (W + 1) →
        let l := decodeLit W (((bw.take (3 * (W + 1))).drop off).take (W + 1))
        l.pos = bw.getD off false ∧
        l.varIdx = bitsToNat ((bw.drop (off + 1)).take W) ∧
        ((bw.drop (off + 1)).take W).length = W := by
      intro off hoff
      have hlt : off < bw.length := by omega
      have hdrop : ((bw.take (3 * (W + 1))).drop off).take (W + 1) = (bw.drop off).take (W + 1) := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      dsimp only
      rw [hdrop, list_drop_eq_cons_getElem_gl bw hlt, List.take_succ_cons, decodeLit]
      simp only [List.take_take, Nat.min_self, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some, List.length_take, List.length_drop, true_and]
      exact Nat.min_eq_left (by omega)
    simp only [decodeMatrix, List.getD_cons_zero, decodeClause3, Nat.zero_mul, Nat.zero_add]
    exact ⟨hlit1 0 (by omega), hlit1 (W + 1) (by omega), hlit1 (2 * (W + 1)) (by omega)⟩
  | C + 1, bw, c + 1, hlen, hc => by
    have hdlen : (bw.drop (3 * (W + 1))).length = C * (3 * (W + 1)) := by
      rw [List.length_drop, hlen, Nat.succ_mul]; omega
    have hrec := decodeMatrix_clause_getElem W C (bw.drop (3 * (W + 1))) c hdlen (by omega)
    simp only [decodeMatrix, List.drop_drop, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_drop] at hrec ⊢
    rw [show 3 * (W + 1) + c * (3 * (W + 1)) = (c + 1) * (3 * (W + 1)) by ring,
      show 3 * (W + 1) + (c * (3 * (W + 1)) + 1) = (c + 1) * (3 * (W + 1)) + 1 by ring,
      show 3 * (W + 1) + (c * (3 * (W + 1)) + (W + 1)) = (c + 1) * (3 * (W + 1)) + (W + 1) by ring,
      show 3 * (W + 1) + (c * (3 * (W + 1)) + (W + 1) + 1) = (c + 1) * (3 * (W + 1)) + (W + 1) + 1 by ring,
      show 3 * (W + 1) + (c * (3 * (W + 1)) + 2 * (W + 1)) = (c + 1) * (3 * (W + 1)) + 2 * (W + 1) by ring,
      show 3 * (W + 1) + (c * (3 * (W + 1)) + 2 * (W + 1) + 1) =
        (c + 1) * (3 * (W + 1)) + 2 * (W + 1) + 1 by ring] at hrec
    exact hrec

/-- Semantic `DisjProgInst` produced by the Marek–Truszczyński (1991) `3-SAT → NormalStableExist`
reduction on a `QBFkInst 1` instance `φ` encoded in a word of length `xLen`. -/
def qbf1ToNormInst (xLen : ℕ) (φ : QBFkInst 1) : DisjProgInst :=
  let n := φ.blockLens 0
  let wAtom := 2 * xLen
  let inert : RawDisjRule := ⟨[some wAtom], [some wAtom, none, none], [none]⟩
  let choiceRules : List RawDisjRule :=
    (List.range xLen).flatMap fun i =>
      if i < n then
        [⟨[some (2 * i)], [none, none, none], [some (2 * i + 1)]⟩,
         ⟨[some (2 * i + 1)], [none, none, none], [some (2 * i)]⟩]
      else [inert, inert]
  let oppSlot (l : Literal) : Option ℕ :=
    if l.varIdx < n then some (2 * l.varIdx + if l.pos then 1 else 0) else none
  let trivLit (l : Literal) : Bool := !(decide (l.varIdx < n)) && !l.pos
  let clauseRules : List RawDisjRule :=
    (List.range xLen).map fun c =>
      match φ.matrix[c]? with
      | none => inert
      | some cl =>
        if trivLit cl.l₁ || trivLit cl.l₂ || trivLit cl.l₃ then inert
        else ⟨[some wAtom], [oppSlot cl.l₁, oppSlot cl.l₂, oppSlot cl.l₃], [some wAtom]⟩
  ⟨2 * xLen + 1, xLen + 2, 1, 3, 1, choiceRules ++ clauseRules⟩

/-- `qbf1ToNormInst xLen φ` is well-formed and normal whenever `φ.blockLens 0 ≤ xLen`. -/
theorem qbf1ToNormInst_wf_normal {xLen : ℕ} {φ : QBFkInst 1} (hn : φ.blockLens 0 ≤ xLen) :
    (qbf1ToNormInst xLen φ).WellFormed ∧ (qbf1ToNormInst xLen φ).IsNormal := by
  have hpow : 2 * xLen + 1 < 2 ^ (xLen + 2) := two_mul_add_one_lt_pow_add_two xLen
  have hinert : ∀ o ∈ [some (2 * xLen)] ++ [some (2 * xLen), none, none] ++ [none],
      ∀ v, o = some v → v < 2 * xLen + 1 ∧ v < 2 ^ (xLen + 2) := by
    intro o ho v hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ((rfl | (rfl | rfl | rfl)) | rfl) <;> cases hv
    all_goals exact ⟨by omega, by omega⟩
  refine ⟨fun r hr => ?_, ⟨rfl, fun r hr => ?_⟩⟩
  · dsimp only [qbf1ToNormInst] at hr ⊢
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hr
    rcases hr with ⟨i, hi, hrC⟩ | ⟨c, hc, rfl⟩
    · split_ifs at hrC with hin
      · rcases List.mem_cons.mp hrC with rfl | hrC2
        · refine ⟨rfl, rfl, rfl, fun o ho v hv => ?_⟩
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with ((rfl | (rfl | rfl | rfl)) | rfl) <;> cases hv
          all_goals exact ⟨by omega, by omega⟩
        · rcases List.mem_singleton.mp hrC2 with rfl
          refine ⟨rfl, rfl, rfl, fun o ho v hv => ?_⟩
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with ((rfl | (rfl | rfl | rfl)) | rfl) <;> cases hv
          all_goals exact ⟨by omega, by omega⟩
      · rcases List.mem_cons.mp hrC with rfl | hrC2
        · exact ⟨rfl, rfl, rfl, hinert⟩
        · rcases List.mem_singleton.mp hrC2 with rfl; exact ⟨rfl, rfl, rfl, hinert⟩
    · cases hcl : φ.matrix[c]? with
      | none => exact ⟨rfl, rfl, rfl, hinert⟩
      | some cl =>
        dsimp only
        by_cases htriv :
            ((!(decide (cl.l₁.varIdx < φ.blockLens 0)) && !cl.l₁.pos) ||
             (!(decide (cl.l₂.varIdx < φ.blockLens 0)) && !cl.l₂.pos) ||
             (!(decide (cl.l₃.varIdx < φ.blockLens 0)) && !cl.l₃.pos)) = true
        · simp only [htriv, ↓reduceIte]; exact ⟨rfl, rfl, rfl, hinert⟩
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, rfl, rfl, fun o ho v hv => ?_⟩
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
          have hopp : ∀ (l : Literal),
              (if l.varIdx < φ.blockLens 0 then some (2 * l.varIdx + if l.pos then 1 else 0) else none) = some v →
              v < 2 * xLen + 1 ∧ v < 2 ^ (xLen + 2) := by
            intro l hl
            by_cases hlt : l.varIdx < φ.blockLens 0
            · simp only [hlt, ↓reduceIte] at hl; cases hl
              cases l.pos <;> simp <;> exact ⟨by omega, by omega⟩
            · simp only [hlt, ↓reduceIte] at hl; cases hl
          rcases ho with ((rfl | (rfl | rfl | rfl)) | rfl)
          · cases hv; exact ⟨by omega, by omega⟩
          · exact hopp cl.l₁ hv
          · exact hopp cl.l₂ hv
          · exact hopp cl.l₃ hv
          · cases hv; exact ⟨by omega, by omega⟩
  · dsimp only [qbf1ToNormInst] at hr ⊢
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hr
    rcases hr with ⟨i, _, hrC⟩ | ⟨c, _, rfl⟩
    · split_ifs at hrC
      · rcases List.mem_cons.mp hrC with rfl | hrC2
        · exact ⟨_, rfl⟩
        · rcases List.mem_singleton.mp hrC2 with rfl; exact ⟨_, rfl⟩
      · rcases List.mem_cons.mp hrC with rfl | hrC2
        · exact ⟨_, rfl⟩
        · rcases List.mem_singleton.mp hrC2 with rfl; exact ⟨_, rfl⟩
    · cases hcl : φ.matrix[c]? with
      | none => exact ⟨_, rfl⟩
      | some cl => dsimp only; split_ifs <;> exact ⟨_, rfl⟩

/-- **Exact Semantic Equivalence of Marek–Truszczyński's `3-SAT → NormalStableExist` Reduction:**
`evalQBFk 1 φ = true` iff `(qbf1ToNormInst xLen φ).toNormalProg` admits a stable model. -/
theorem evalQBFk1_iff_exists_stableModel {xLen : ℕ} {φ : QBFkInst 1}
    (hn : φ.blockLens 0 ≤ xLen) (hC : φ.matrix.length ≤ xLen) :
    evalQBFk 1 φ = true ↔
      ∃ M : Finset (Fin (qbf1ToNormInst xLen φ).numAtoms),
        IsStableModel (qbf1ToNormInst xLen φ).toNormalProg M := by
  let P : NormalProg (Fin (2 * xLen + 1)) := (qbf1ToNormInst xLen φ).toNormalProg
  change evalQBFk 1 φ = true ↔ ∃ M : Finset (Fin (2 * xLen + 1)), IsStableModel P M
  set n := φ.blockLens 0
  set wAtom : Fin (2 * xLen + 1) := ⟨2 * xLen, by omega⟩
  have hQBF : evalQBFk 1 φ = true ↔ ∃ a : Word, a.length = n ∧ evalCNF3 a φ.matrix = true := by
    unfold evalQBFk; rw [evalQBFBlocksBool_eq_true_iff]
    simp [evalQBFBlocksProp, qbfkMatrixEval, n]
  rw [hQBF]
  have hmemChoice : ∀ i : ℕ, (hi : i < n) →
      let xi : Fin (2 * xLen + 1) := ⟨2 * i, by omega⟩
      let nxi : Fin (2 * xLen + 1) := ⟨2 * i + 1, by omega⟩
      (⟨xi, [], [nxi]⟩ : NormalRule (Fin (2 * xLen + 1))) ∈ P ∧
      (⟨nxi, [], [xi]⟩ : NormalRule (Fin (2 * xLen + 1))) ∈ P := by
    intro i hi
    have hr1 : (⟨[some (2 * i)], [none, none, none], [some (2 * i + 1)]⟩ : RawDisjRule) ∈
        (qbf1ToNormInst xLen φ).rules := by
      simp only [qbf1ToNormInst, List.mem_append, List.mem_flatMap, List.mem_range]
      left; exact ⟨i, by omega, by simp [show i < φ.blockLens 0 from hi]⟩
    have hr2 : (⟨[some (2 * i + 1)], [none, none, none], [some (2 * i)]⟩ : RawDisjRule) ∈
        (qbf1ToNormInst xLen φ).rules := by
      simp only [qbf1ToNormInst, List.mem_append, List.mem_flatMap, List.mem_range]
      left; exact ⟨i, by omega, by simp [show i < φ.blockLens 0 from hi]⟩
    constructor
    · exact List.mem_filterMap.mpr ⟨_, hr1, by
        dsimp only [qbf1ToNormInst]
        simp [toFinAtoms, show 2 * i < 2 * xLen + 1 by omega, show 2 * i + 1 < 2 * xLen + 1 by omega]⟩
    · exact List.mem_filterMap.mpr ⟨_, hr2, by
        dsimp only [qbf1ToNormInst]
        simp [toFinAtoms, show 2 * i < 2 * xLen + 1 by omega, show 2 * i + 1 < 2 * xLen + 1 by omega]⟩
  constructor
  · rintro ⟨a, haLen, haSat⟩
    let M : Finset (Fin (2 * xLen + 1)) :=
      Finset.univ.filter fun u =>
        u.val < 2 * n ∧ (if u.val % 2 = 0 then a.getD (u.val / 2) false = true
          else a.getD (u.val / 2) false = false)
    refine ⟨M, ?_⟩
    have hxiM : ∀ i : ℕ, (hi : i < n) →
        ((⟨2 * i, by omega⟩ : Fin (2 * xLen + 1)) ∈ M ↔ a.getD i false = true) ∧
        ((⟨2 * i + 1, by omega⟩ : Fin (2 * xLen + 1)) ∈ M ↔ a.getD i false = false) := by
      intro i hi
      simp [M, show 2 * i < 2 * n by omega, show 2 * i + 1 < 2 * n by omega,
        show (2 * i) % 2 = 0 by omega, show (2 * i + 1) % 2 = 1 by omega,
        show (2 * i) / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]
    have hcl : IsClassicalModel P M := by
      intro r hr hpos hneg
      obtain ⟨rRaw, hrRaw, hrSome⟩ := List.mem_filterMap.mp hr
      dsimp only [qbf1ToNormInst] at hrRaw hrSome
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hrRaw
      rcases hrRaw with ⟨i, hi, hrC⟩ | ⟨c, hc, rfl⟩
      · split_ifs at hrC with hin
        · rcases List.mem_cons.mp hrC with rfl | hrC2
          · simp only [show 2 * i < 2 * xLen + 1 by omega, ↓reduceDIte, Option.some.injEq] at hrSome
            subst hrSome
            have hnxNot : (⟨2 * i + 1, by omega⟩ : Fin (2 * xLen + 1)) ∉ M :=
              hneg _ ((mem_toFinAtoms_iff (2 * xLen + 1) _ _).mpr (by simp))
            have haT : a.getD i false = true := by
              cases hb : a.getD i false with
              | true => rfl
              | false => exact (hnxNot ((hxiM i hin).2.mpr hb)).elim
            exact (hxiM i hin).1.mpr haT
          · rcases List.mem_singleton.mp hrC2 with rfl
            simp only [show 2 * i + 1 < 2 * xLen + 1 by omega, ↓reduceDIte, Option.some.injEq] at hrSome
            subst hrSome
            have hxNot : (⟨2 * i, by omega⟩ : Fin (2 * xLen + 1)) ∉ M :=
              hneg _ ((mem_toFinAtoms_iff (2 * xLen + 1) _ _).mpr (by simp))
            have haF : a.getD i false = false := by
              cases hb : a.getD i false with
              | false => rfl
              | true => exact (hxNot ((hxiM i hin).1.mpr hb)).elim
            exact (hxiM i hin).2.mpr haF
        · rcases List.mem_cons.mp hrC with rfl | hrC2 <;>
            (try rcases List.mem_singleton.mp hrC2 with rfl) <;>
            (simp only [show 2 * xLen < 2 * xLen + 1 by omega, ↓reduceDIte, Option.some.injEq] at hrSome;
             subst hrSome; exact hpos wAtom ((mem_toFinAtoms_iff (2 * xLen + 1) _ wAtom).mpr (by simp [wAtom])))
      · cases hclm : φ.matrix[c]? with
        | none =>
          simp only [hclm, show 2 * xLen < 2 * xLen + 1 by omega, ↓reduceDIte, Option.some.injEq] at hrSome
          subst hrSome; exact hpos wAtom ((mem_toFinAtoms_iff (2 * xLen + 1) _ wAtom).mpr (by simp [wAtom]))
        | some cl =>
          simp only [hclm] at hrSome
          by_cases htriv :
              ((!(decide (cl.l₁.varIdx < φ.blockLens 0)) && !cl.l₁.pos) ||
               (!(decide (cl.l₂.varIdx < φ.blockLens 0)) && !cl.l₂.pos) ||
               (!(decide (cl.l₃.varIdx < φ.blockLens 0)) && !cl.l₃.pos)) = true
          · simp only [htriv, ↓reduceIte, show 2 * xLen < 2 * xLen + 1 by omega, ↓reduceDIte,
              Option.some.injEq] at hrSome
            subst hrSome; exact hpos wAtom ((mem_toFinAtoms_iff (2 * xLen + 1) _ wAtom).mpr (by simp [wAtom]))
          · simp only [htriv, Bool.false_eq_true, ↓reduceIte, show 2 * xLen < 2 * xLen + 1 by omega, ↓reduceDIte,
              Option.some.injEq] at hrSome
            subst hrSome; exfalso
            have hclSat : evalClause3 a cl = true := (List.all_eq_true.mp haSat) cl (List.mem_of_getElem? hclm)
            have hlitBad : ∀ l : Literal,
                (if l.varIdx < n then some (2 * l.varIdx + if l.pos then 1 else 0) else none) ∈
                  [if cl.l₁.varIdx < n then some (2 * cl.l₁.varIdx + if cl.l₁.pos then 1 else 0) else none,
                   if cl.l₂.varIdx < n then some (2 * cl.l₂.varIdx + if cl.l₂.pos then 1 else 0) else none,
                   if cl.l₃.varIdx < n then some (2 * cl.l₃.varIdx + if cl.l₃.pos then 1 else 0) else none] →
                (!(decide (l.varIdx < n)) && !l.pos) = false → evalLit a l = false := by
              intro l hmemL hnt
              by_cases hlv : l.varIdx < n
              · simp only [hlv, ↓reduceIte] at hmemL
                have hInM : (⟨2 * l.varIdx + if l.pos then 1 else 0,
                    by cases l.pos <;> simp <;> omega⟩ : Fin (2 * xLen + 1)) ∈ M :=
                  hpos _ ((mem_toFinAtoms_iff (2 * xLen + 1) _ _).mpr hmemL)
                unfold evalLit
                cases hp : l.pos with
                | true =>
                  simp only [hp, ↓reduceIte] at hInM
                  rw [(hxiM l.varIdx hlv).2.mp hInM]; rfl
                | false =>
                  simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hInM
                  rw [(hxiM l.varIdx hlv).1.mp hInM]; rfl
              · have hlp : l.pos = true := by cases hp : l.pos <;> simp [hlv, hp] at hnt ⊢
                unfold evalLit
                rw [hlp, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : a.length ≤ l.varIdx)]
                rfl
            have htrivF :
                ((!(decide (cl.l₁.varIdx < n)) && !cl.l₁.pos) ||
                 (!(decide (cl.l₂.varIdx < n)) && !cl.l₂.pos) ||
                 (!(decide (cl.l₃.varIdx < n)) && !cl.l₃.pos)) = false :=
              Bool.eq_false_iff.mpr htriv
            simp only [Bool.or_eq_false_iff] at htrivF
            simp [evalClause3, hlitBad cl.l₁ (by simp) htrivF.1.1,
              hlitBad cl.l₂ (by simp) htrivF.1.2, hlitBad cl.l₃ (by simp) htrivF.2] at hclSat
    refine isStableModel_of_model_and_levelMap hcl (fun _ => 0) fun u huM => ?_
    have huProp : u.val < 2 * n ∧
        (if u.val % 2 = 0 then a.getD (u.val / 2) false = true
          else a.getD (u.val / 2) false = false) := by
      simpa [M] using huM
    have huLt : u.val < 2 * n := huProp.1
    have hi : u.val / 2 < n := by omega
    by_cases hev : u.val % 2 = 0
    · have huEq : u = ⟨2 * (u.val / 2), by omega⟩ := Fin.ext (show u.val = 2 * (u.val / 2) by omega)
      have haT : a.getD (u.val / 2) false = true := by simpa [hev] using huProp.2
      refine ⟨⟨u, [], [⟨2 * (u.val / 2) + 1, by omega⟩]⟩, ?_, rfl, ?_,
        fun _ hb => (List.not_mem_nil hb).elim⟩
      · have hmc := (hmemChoice (u.val / 2) hi).1
        rwa [← huEq] at hmc
      · intro c hc hcM; rw [List.mem_singleton.mp hc] at hcM
        have haF := (hxiM (u.val / 2) hi).2.mp hcM; rw [haT] at haF; cases haF
    · have huEq : u = ⟨2 * (u.val / 2) + 1, by omega⟩ :=
        Fin.ext (show u.val = 2 * (u.val / 2) + 1 by omega)
      have haF : a.getD (u.val / 2) false = false := by simpa [hev] using huProp.2
      refine ⟨⟨u, [], [⟨2 * (u.val / 2), by omega⟩]⟩, ?_, rfl, ?_,
        fun _ hb => (List.not_mem_nil hb).elim⟩
      · have hmc := (hmemChoice (u.val / 2) hi).2
        rwa [← huEq] at hmc
      · intro c hc hcM; rw [List.mem_singleton.mp hc] at hcM
        have haT := (hxiM (u.val / 2) hi).1.mp hcM; rw [haF] at haT; cases haT
  · rintro ⟨M, hst⟩
    have hcl := isStableModel_isClassicalModel hst
    have hwNotM : wAtom ∉ M := by
      intro hwM
      obtain ⟨_, lvl, _, hsupp⟩ := (isStableModel_iff_model_and_levelMap P M).mp hst
      obtain ⟨r, hr, hhead, hneg, hpos⟩ := hsupp wAtom hwM
      obtain ⟨rRaw, hrRaw, hrSome⟩ := List.mem_filterMap.mp hr
      dsimp only [qbf1ToNormInst] at hrRaw hrSome
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hrRaw
      rcases hrRaw with ⟨i, hi, hrC⟩ | ⟨c, hc, rfl⟩
      · split_ifs at hrC with hin
        · rcases List.mem_cons.mp hrC with rfl | hrC2
          · simp only [show 2 * i < 2 * xLen + 1 by omega, ↓reduceDIte, Option.some.injEq] at hrSome
            rw [← hrSome] at hhead; simp only [Fin.ext_iff, wAtom] at hhead; omega
          · rcases List.mem_singleton.mp hrC2 with rfl
            simp only [show 2 * i + 1 < 2 * xLen + 1 by omega, ↓reduceDIte, Option.some.injEq] at hrSome
            rw [← hrSome] at hhead; simp only [Fin.ext_iff, wAtom] at hhead; omega
        · rcases List.mem_cons.mp hrC with rfl | hrC2 <;>
            (try rcases List.mem_singleton.mp hrC2 with rfl) <;>
            (simp only [show 2 * xLen < 2 * xLen + 1 by omega, ↓reduceDIte, Option.some.injEq] at hrSome;
             rw [← hrSome] at hpos;
             exact Nat.lt_irrefl _
               (hpos wAtom ((mem_toFinAtoms_iff (2 * xLen + 1) _ wAtom).mpr (by simp [wAtom]))).2)
      · cases hclm : φ.matrix[c]? with
        | none =>
          simp only [hclm, show 2 * xLen < 2 * xLen + 1 by omega, ↓reduceDIte, Option.some.injEq] at hrSome
          rw [← hrSome] at hpos
          exact Nat.lt_irrefl _
            (hpos wAtom ((mem_toFinAtoms_iff (2 * xLen + 1) _ wAtom).mpr (by simp [wAtom]))).2
        | some cl =>
          simp only [hclm] at hrSome
          by_cases htriv :
              ((!(decide (cl.l₁.varIdx < φ.blockLens 0)) && !cl.l₁.pos) ||
               (!(decide (cl.l₂.varIdx < φ.blockLens 0)) && !cl.l₂.pos) ||
               (!(decide (cl.l₃.varIdx < φ.blockLens 0)) && !cl.l₃.pos)) = true
          · simp only [htriv, ↓reduceIte, show 2 * xLen < 2 * xLen + 1 by omega, ↓reduceDIte,
              Option.some.injEq] at hrSome
            rw [← hrSome] at hpos
            exact Nat.lt_irrefl _
              (hpos wAtom ((mem_toFinAtoms_iff (2 * xLen + 1) _ wAtom).mpr (by simp [wAtom]))).2
          · simp only [htriv, Bool.false_eq_true, ↓reduceIte, show 2 * xLen < 2 * xLen + 1 by omega, ↓reduceDIte,
              Option.some.injEq] at hrSome
            rw [← hrSome] at hneg
            exact hneg wAtom ((mem_toFinAtoms_iff (2 * xLen + 1) _ wAtom).mpr (by simp [wAtom])) hwM
    have hxor : ∀ i : ℕ, (hi : i < n) →
        ((⟨2 * i, by omega⟩ : Fin (2 * xLen + 1)) ∈ M ↔ (⟨2 * i + 1, by omega⟩ : Fin (2 * xLen + 1)) ∉ M) := by
      intro i hi; constructor
      · intro hx hnx
        obtain ⟨r, hr, hhead, hneg, _⟩ := (isStableModel_supported hst ⟨2 * i, by omega⟩).mp hx
        obtain ⟨rRaw, hrRaw, hrSome⟩ := List.mem_filterMap.mp hr
        dsimp only [qbf1ToNormInst] at hrRaw hrSome
        simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hrRaw
        rcases hrRaw with ⟨j, hj, hrC⟩ | ⟨c, hc, rfl⟩
        · split_ifs at hrC with hjn
          · rcases List.mem_cons.mp hrC with rfl | hrC2
            · simp only [show 2 * j < 2 * xLen + 1 by omega, ↓reduceDIte, Option.some.injEq] at hrSome
              rw [← hrSome] at hhead hneg; simp only [Fin.ext_iff] at hhead
              have hjeq : j = i := by omega
              subst hjeq
              exact hneg ⟨2 * j + 1, by omega⟩ ((mem_toFinAtoms_iff (2 * xLen + 1) _ _).mpr (by simp)) hnx
            · rcases List.mem_singleton.mp hrC2 with rfl
              simp only [show 2 * j + 1 < 2 * xLen + 1 by omega, ↓reduceDIte, Option.some.injEq] at hrSome
              rw [← hrSome] at hhead; simp only [Fin.ext_iff] at hhead; omega
          · rcases List.mem_cons.mp hrC with rfl | hrC2 <;>
              (try rcases List.mem_singleton.mp hrC2 with rfl) <;>
              (simp only [show 2 * xLen < 2 * xLen + 1 by omega, ↓reduceDIte, Option.some.injEq] at hrSome;
               rw [← hrSome] at hhead; simp only [Fin.ext_iff] at hhead; omega)
        · cases hclm : φ.matrix[c]? with
          | none =>
            simp only [hclm, show 2 * xLen < 2 * xLen + 1 by omega, ↓reduceDIte, Option.some.injEq] at hrSome
            rw [← hrSome] at hhead; simp only [Fin.ext_iff] at hhead; omega
          | some cl =>
            simp only [hclm] at hrSome
            by_cases htriv :
                ((!(decide (cl.l₁.varIdx < φ.blockLens 0)) && !cl.l₁.pos) ||
                 (!(decide (cl.l₂.varIdx < φ.blockLens 0)) && !cl.l₂.pos) ||
                 (!(decide (cl.l₃.varIdx < φ.blockLens 0)) && !cl.l₃.pos)) = true
            · simp only [htriv, ↓reduceIte, show 2 * xLen < 2 * xLen + 1 by omega, ↓reduceDIte,
                Option.some.injEq] at hrSome
              rw [← hrSome] at hhead; simp only [Fin.ext_iff] at hhead; omega
            · simp only [htriv, Bool.false_eq_true, ↓reduceIte, show 2 * xLen < 2 * xLen + 1 by omega, ↓reduceDIte,
                Option.some.injEq] at hrSome
              rw [← hrSome] at hhead; simp only [Fin.ext_iff] at hhead; omega
      · intro hnx
        exact hcl _ (hmemChoice i hi).1 (fun _ hb => (List.not_mem_nil hb).elim)
          (fun c hc => by rw [List.mem_singleton.mp hc]; exact hnx)
    let a : Word := (List.range n).map fun i =>
      if h : i < n then decide ((⟨2 * i, by omega⟩ : Fin (2 * xLen + 1)) ∈ M) else false
    have haLen : a.length = n := by simp [a]
    have haGet : ∀ i : ℕ, (hi : i < n) → a.getD i false = decide ((⟨2 * i, by omega⟩ : Fin (2 * xLen + 1)) ∈ M) := by
      intro i hi; simp [a, List.getD_eq_getElem?_getD, hi]
    refine ⟨a, haLen, List.all_eq_true.mpr fun cl hclMem => ?_⟩
    obtain ⟨c, hcLen, rfl⟩ := List.mem_iff_getElem.mp hclMem
    by_cases htriv : ((!(decide (φ.matrix[c].l₁.varIdx < n)) && !φ.matrix[c].l₁.pos) ||
        (!(decide (φ.matrix[c].l₂.varIdx < n)) && !φ.matrix[c].l₂.pos) ||
        (!(decide (φ.matrix[c].l₃.varIdx < n)) && !φ.matrix[c].l₃.pos)) = true
    · have hlitT : ∀ l : Literal, (!(decide (l.varIdx < n)) && !l.pos) = true → evalLit a l = true := by
        intro l hl
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hl
        have hlp : l.pos = false := by cases h : l.pos <;> simp_all
        unfold evalLit
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : a.length ≤ l.varIdx), hlp]; rfl
      simp only [Bool.or_eq_true] at htriv; unfold evalClause3
      rcases htriv with (h1 | h2) | h3
      · simp [hlitT _ h1]
      · simp [hlitT _ h2]
      · simp [hlitT _ h3]
    · by_contra hclF
      have hclF' : evalClause3 a φ.matrix[c] = false := by cases h : evalClause3 a φ.matrix[c] <;> simp_all
      simp only [evalClause3, Bool.or_eq_false_iff] at hclF'
      have hoppInM : ∀ l : Literal, evalLit a l = false →
          ∀ u : Fin (2 * xLen + 1),
            some u.val = (if l.varIdx < n then some (2 * l.varIdx + if l.pos then 1 else 0) else none) →
            u ∈ M := by
        intro l hlF u huEq
        by_cases hlv : l.varIdx < n
        · simp only [hlv, ↓reduceIte, Option.some.injEq] at huEq
          unfold evalLit at hlF; rw [haGet l.varIdx hlv] at hlF
          cases hp : l.pos with
          | true =>
            have hnotX : (⟨2 * l.varIdx, by omega⟩ : Fin (2 * xLen + 1)) ∉ M := fun hx => by
              rw [decide_eq_true hx, hp] at hlF; cases hlF
            have hnx : (⟨2 * l.varIdx + 1, by omega⟩ : Fin (2 * xLen + 1)) ∈ M := by
              by_contra hnnx; exact hnotX ((hxor l.varIdx hlv).mpr hnnx)
            have huFin : u = ⟨2 * l.varIdx + 1, by omega⟩ := Fin.ext (by simpa [hp] using huEq)
            rwa [huFin]
          | false =>
            have hx : (⟨2 * l.varIdx, by omega⟩ : Fin (2 * xLen + 1)) ∈ M := by
              by_contra hnx; rw [decide_eq_false hnx, hp] at hlF; cases hlF
            have huFin : u = ⟨2 * l.varIdx, by omega⟩ := Fin.ext (by simpa [hp] using huEq)
            rwa [huFin]
        · simp only [hlv, ↓reduceIte] at huEq; cases huEq
      have htrivF' : ((!(decide (φ.matrix[c].l₁.varIdx < φ.blockLens 0)) && !φ.matrix[c].l₁.pos) ||
          (!(decide (φ.matrix[c].l₂.varIdx < φ.blockLens 0)) && !φ.matrix[c].l₂.pos) ||
          (!(decide (φ.matrix[c].l₃.varIdx < φ.blockLens 0)) && !φ.matrix[c].l₃.pos)) = false :=
        Bool.eq_false_iff.mpr htriv
      have hrRawMem : (⟨[some (2 * xLen)],
          [if φ.matrix[c].l₁.varIdx < n then
              some (2 * φ.matrix[c].l₁.varIdx + if φ.matrix[c].l₁.pos then 1 else 0) else none,
           if φ.matrix[c].l₂.varIdx < n then
              some (2 * φ.matrix[c].l₂.varIdx + if φ.matrix[c].l₂.pos then 1 else 0) else none,
           if φ.matrix[c].l₃.varIdx < n then
              some (2 * φ.matrix[c].l₃.varIdx + if φ.matrix[c].l₃.pos then 1 else 0) else none],
          [some (2 * xLen)]⟩ : RawDisjRule) ∈ (qbf1ToNormInst xLen φ).rules := by
        simp only [qbf1ToNormInst, List.mem_append, List.mem_map, List.mem_range]
        right; refine ⟨c, by omega, ?_⟩; simp [List.getElem?_eq_getElem hcLen, htrivF', n]
      have hrNormMem : (⟨wAtom,
          toFinAtoms (2 * xLen + 1) [if φ.matrix[c].l₁.varIdx < n then
              some (2 * φ.matrix[c].l₁.varIdx + if φ.matrix[c].l₁.pos then 1 else 0) else none,
           if φ.matrix[c].l₂.varIdx < n then
              some (2 * φ.matrix[c].l₂.varIdx + if φ.matrix[c].l₂.pos then 1 else 0) else none,
           if φ.matrix[c].l₃.varIdx < n then
              some (2 * φ.matrix[c].l₃.varIdx + if φ.matrix[c].l₃.pos then 1 else 0) else none],
          [wAtom]⟩ : NormalRule (Fin (2 * xLen + 1))) ∈ P :=
        List.mem_filterMap.mpr ⟨_, hrRawMem, by
          dsimp only [qbf1ToNormInst]
          simp [wAtom, toFinAtoms, show 2 * xLen < 2 * xLen + 1 by omega]⟩
      have hwIn : wAtom ∈ M := hcl _ hrNormMem (fun b hb => by
        rw [mem_toFinAtoms_iff] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hb | hb | hb
        · exact hoppInM φ.matrix[c].l₁ hclF'.1.1 b hb
        · exact hoppInM φ.matrix[c].l₂ hclF'.1.2 b hb
        · exact hoppInM φ.matrix[c].l₃ hclF'.2 b hb)
        (fun u hu => by rw [List.mem_singleton.mp hu]; exact hwNotM)
      exact hwNotM hwIn

/-- Helper `WordProg` emitting a `none` slot of width `|x| + 3` (`false :: 0^{|x|+2}`). -/
def noneSlotProg : WordProg :=
  .cons false (.natBits (.add .inputLen (.const 2)) (.const 0))

/-- Helper `WordProg` emitting a `some (e)` slot of width `|x| + 3` (`true :: natToBits (|x|+2) e`). -/
def someSlotProg (e : PolyNatExpr) : WordProg :=
  .cons true (.natBits (.add .inputLen (.const 2)) e)

/-- Helper `WordProg` emitting the inert rule `w ← w` (`head=[some w], pos=[some w, none, none], neg=[none]`). -/
def inertNormRuleProg : WordProg :=
  let wSlot := someSlotProg (.mul (.const 2) .inputLen)
  .append (.append (.append (.append wSlot wSlot) noneSlotProg) noneSlotProg) noneSlotProg

/-- Helper `WordProg` emitting the opposite-atom slot for literal `litOff ∈ {0, 1, 2}` of clause
`loopVar 0` in `QBFkInst 1`. -/
def qbf1ClauseOppSlotProg (litOff : ℕ) : WordProg :=
  let nU := .fst (.fst (.fst .id)); let wU := .snd (.fst .id); let bW := .snd (.snd .id)
  let litStart := .mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 0)) (.const litOff))) (.cons true wU)
  let varBits := .slice bW (.cons true litStart) wU
  let inRange := .bitAtBin nU varBits
  let litStartS := .mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const litOff))) (.cons true wU)
  let polS := .bitAt bW litStartS
  let varBitsS := .slice bW (.cons true litStartS) wU
  let padded := .flatMapFixed (.const 1) (.add .inputLen (.const 2))
    (.ite polS (.cons true varBitsS) (.cons false varBitsS))
  .ite inRange (.cons true padded) noneSlotProg

/-- Helper `BoolProg` testing whether literal `litOff ∈ {0, 1, 2}` of clause `loopVar 0` is
trivially true (`varIdx ≥ n ∧ pos = false`). -/
def qbf1ClauseTrivLitProg (litOff : ℕ) : BoolProg :=
  let nU := .fst (.fst (.fst .id)); let wU := .snd (.fst .id); let bW := .snd (.snd .id)
  let litStart := .mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 0)) (.const litOff))) (.cons true wU)
  let pol := .bitAt bW litStart
  let varBits := .slice bW (.cons true litStart) wU
  .and (.not (.bitAtBin nU varBits)) (.not pol)

/-- Concrete `WordProg` implementing the Marek–Truszczyński (1991) `QBF_1 → NormalStableExist`
polynomial-time many-one reduction. -/
def qbf1ToNormProg : WordProg :=
  let nU := .fst (.fst (.fst .id)); let cU := .fst (.snd .id)
  let nOut := .unaryExpr (.add (.mul (.const 2) .inputLen) (.const 1))
  let wOut := .unaryExpr (.add .inputLen (.const 2))
  let rOut := .unaryExpr (.mul (.const 3) .inputLen)
  let hdr1 := WordProg.pair nOut wOut
  let hdr2 := WordProg.pair (.const [true]) (WordProg.pair (.const [true, true, true]) (.const [true]))
  let hdr := WordProg.pair hdr1 hdr2
  let ruleWid : PolyNatExpr := .mul (.const 5) (.add .inputLen (.const 3))
  let choicePairWid : PolyNatExpr := .mul (.const 10) (.add .inputLen (.const 3))
  let xSlot := someSlotProg (.mul (.const 2) (.loopVar 0))
  let nxSlot := someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1))
  let rChoice1 := .append (.append (.append (.append xSlot noneSlotProg) noneSlotProg) noneSlotProg) nxSlot
  let rChoice2 := .append (.append (.append (.append nxSlot noneSlotProg) noneSlotProg) noneSlotProg) xSlot
  let choiceBody := .flatMapFixed .inputLen choicePairWid
    (.ite (ltLenProg (.unaryExpr (.loopVar 0)) nU) (.append rChoice1 rChoice2)
      (.append inertNormRuleProg inertNormRuleProg))
  let wSlot := someSlotProg (.mul (.const 2) .inputLen)
  let trivAny := .or (.or (qbf1ClauseTrivLitProg 0) (qbf1ClauseTrivLitProg 1)) (qbf1ClauseTrivLitProg 2)
  let clRule := .append (.append (.append (.append wSlot (qbf1ClauseOppSlotProg 0))
    (qbf1ClauseOppSlotProg 1)) (qbf1ClauseOppSlotProg 2)) wSlot
  let clauseBody := .flatMapFixed .inputLen ruleWid
    (.ite (ltLenProg (.unaryExpr (.loopVar 0)) cU)
      (.ite trivAny inertNormRuleProg clRule) inertNormRuleProg)
  let bodyPair := WordProg.pair rOut (.append choiceBody clauseBody)
  .ite (validQBFkHeaderProg 1 .id) (WordProg.pair hdr bodyPair) (.const (encodeDisjProg unsatNormInst))

/-- Bit-level helper: `natToBits (xLen + 2) (2 * v + b) = fixWidth (xLen + 2) (b :: bs)` whenever
`bs.length = W`, `W + 1 ≤ xLen + 2`, and `v = bitsToNat bs`. -/
theorem natToBits_two_mul_add_eq_fixWidth {W xLen : ℕ} {bs : Word} {b : Bool}
    (hbl : bs.length = W) (hW : W + 1 ≤ xLen + 2) :
    natToBits (xLen + 2) (2 * bitsToNat bs + if b then 1 else 0) = fixWidth (xLen + 2) (b :: bs) := by
  have hbitsEq : natToBits W (bitsToNat bs) = bs := by
    clear hW
    induction bs generalizing W with
    | nil => subst hbl; rfl
    | cons c cs ih =>
      cases W with
      | zero => simp at hbl
      | succ W' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hbl
        have hstep : natToBits (W' + 1) (bitsToNat (c :: cs)) =
            ((bitsToNat (c :: cs)).testBit 0) :: natToBits W' (bitsToNat (c :: cs) / 2) := by
          unfold natToBits; rw [List.range_succ_eq_map, List.map_cons, List.map_map]; congr 1
          refine List.map_congr_left fun i _ => ?_
          simp only [Function.comp_apply, Nat.testBit_div_two]
        rw [hstep, Nat.testBit_zero]
        have hmod : bitsToNat (c :: cs) % 2 = if c then 1 else 0 := by cases c <;> simp [bitsToNat]
        have hdiv : bitsToNat (c :: cs) / 2 = bitsToNat cs := by
          cases c
          · simp [bitsToNat]
          · simp [bitsToNat]; omega
        rw [hmod, hdiv, ih hbl]
        cases c <;> rfl
  have hfw : fixWidth (xLen + 2) (b :: bs) =
      b :: bs ++ List.replicate (xLen + 2 - (b :: bs).length) false := by
    unfold fixWidth
    rw [List.take_of_length_le (by simp [hbl]; omega)]
  rw [hfw]
  apply List.ext_getElem
  · simp [hbl]; omega
  · intro i hi₁ hi₂
    have hiLen : i < xLen + 2 := by simpa using hi₁
    simp only [natToBits, List.getElem_map, List.getElem_range]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, List.cons_append, List.getElem_cons_zero]
      cases b <;> simp [Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ]
      have hdiv : (2 * bitsToNat bs + if b then 1 else 0) / 2 = bitsToNat bs := by
        cases b
        · simp
        · simp; omega
      rw [hdiv]
      by_cases hjW : j < W
      · have hjBs : j < bs.length := by omega
        have hget : (b :: bs ++ List.replicate (xLen + 2 - (b :: bs).length) false)[j + 1] = bs[j] := by
          simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append_left hjBs]
        rw [hget]
        have hnat := congrArg (fun l => l[j]?) hbitsEq
        simp only [natToBits, List.getElem?_map, List.getElem?_range hjW, Option.map_some,
          List.getElem?_eq_getElem hjBs, Option.some.injEq] at hnat
        exact hnat
      · have hjGe : bs.length ≤ j := by omega
        have hget : (b :: bs ++ List.replicate (xLen + 2 - (b :: bs).length) false)[j + 1] = false := by
          simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append_right hjGe,
            List.getElem_replicate]
        rw [hget]
        have hltBs : bitsToNat bs < 2 ^ j :=
          Nat.lt_of_lt_of_le (bitsToNat_lt_two_pow bs)
            (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.testBit_eq_false_of_lt hltBs

/-- Syntactic codec alignment: on any valid `QBFkInst 1` word `x`, `qbf1ToNormProg` emits
verbatim `encodeDisjProg (qbf1ToNormInst x.length φ)`. -/
theorem evalW_qbf1ToNormProg_of_some {x : Word} {φ : QBFkInst 1} (hdec : decodeQBFk 1 x = some φ) :
    evalW qbf1ToNormProg x [] = encodeDisjProg (qbf1ToNormInst x.length φ) := by
  obtain ⟨bW, hxForm, hbodyEq, hmatEq⟩ := (decodeQBFk1_eq_some_iff x φ).mp hdec
  set n := φ.blockLens 0; set W := φ.litWidth; set C := φ.matrix.length
  have hxLen : x.length ≥ n + W + C := by
    rw [hxForm]; simp only [pairWord_length, List.length_replicate, List.length_nil]; omega
  have hWle : W + 1 ≤ x.length + 2 := by omega
  have hvalid : evalB (validQBFkHeaderProg 1 .id) x [] = true := by
    have hrep : ∀ k : ℕ, (List.replicate k true).all (· == true) = true := fun k => by simp
    unfold validQBFkHeaderProg validBlocksProg
    simp only [validBlocksProg, evalB, evalB_allTrueProg_eq, evalW, evalW_cons, hxForm,
      fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some, hrep,
      List.length_replicate, List.length_cons, List.length_nil, hbodyEq, Nat.le_refl,
      decide_true, Bool.and_self]
  have hnoneEq : ∀ env : List ℕ,
      evalW noneSlotProg x env = encodeSlot (x.length + 2) none := fun _ => by
    have h0 : natToBits (x.length + 2) 0 = List.replicate (x.length + 2) false := by
      apply List.ext_getElem <;> simp [natToBits]
    simp [noneSlotProg, encodeSlot, evalW, evalW_cons, PolyNatExpr.eval, h0]
  have hsomeEq : ∀ (e : PolyNatExpr) (env : List ℕ),
      evalW (someSlotProg e) x env = encodeSlot (x.length + 2) (some (e.eval x.length env)) :=
    fun _ _ => by simp [someSlotProg, encodeSlot, evalW, evalW_cons, PolyNatExpr.eval]
  have hinertEq : ∀ env : List ℕ,
      evalW inertNormRuleProg x env =
        encodeRawRule (x.length + 2) ⟨[some (2 * x.length)], [some (2 * x.length), none, none], [none]⟩ :=
    fun _ => by
      simp only [inertNormRuleProg, encodeRawRule, evalW, hsomeEq, hnoneEq, PolyNatExpr.eval,
        List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
  have hchoiceEq :
      evalW (.flatMapFixed .inputLen (.mul (.const 10) (.add .inputLen (.const 3)))
        (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.fst (.fst .id))))
          (.append
            (.append (.append (.append (.append (someSlotProg (.mul (.const 2) (.loopVar 0)))
              noneSlotProg) noneSlotProg) noneSlotProg)
              (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1))))
            (.append (.append (.append (.append (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1)))
              noneSlotProg) noneSlotProg) noneSlotProg)
              (someSlotProg (.mul (.const 2) (.loopVar 0)))))
          (.append inertNormRuleProg inertNormRuleProg))) x [] =
      ((List.range x.length).flatMap fun i =>
        if i < n then
          [⟨[some (2 * i)], [none, none, none], [some (2 * i + 1)]⟩,
           ⟨[some (2 * i + 1)], [none, none, none], [some (2 * i)]⟩]
        else [⟨[some (2 * x.length)], [some (2 * x.length), none, none], [none]⟩,
              ⟨[some (2 * x.length)], [some (2 * x.length), none, none], [none]⟩]).flatMap
        (encodeRawRule (x.length + 2)) := by
    rw [List.flatMap_assoc]
    simp only [evalW, PolyNatExpr.eval]
    refine List.flatMap_congr fun i _ => ?_
    have hcondC : evalB (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.fst (.fst .id)))) x [i] =
        decide (i + 1 ≤ n) := by
      simp only [ltLenProg, evalB, evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero,
        hxForm, fstWord_pairWord, List.length_cons, List.length_replicate]
    rw [hcondC]
    by_cases hin : i < n
    · have hdecT : decide (i + 1 ≤ n) = true := decide_eq_true (by omega)
      have hlen10 :
          ((encodeSlot (x.length + 2) (some (2 * i)) ++ encodeSlot (x.length + 2) none ++
              encodeSlot (x.length + 2) none ++ encodeSlot (x.length + 2) none ++
              encodeSlot (x.length + 2) (some (2 * i + 1))) ++
            (encodeSlot (x.length + 2) (some (2 * i + 1)) ++ encodeSlot (x.length + 2) none ++
              encodeSlot (x.length + 2) none ++ encodeSlot (x.length + 2) none ++
              encodeSlot (x.length + 2) (some (2 * i)))).length = 10 * (x.length + 3) := by
        simp only [List.length_append, encodeSlot_length]; ring
      simp only [hdecT, hin, ↓reduceIte, hsomeEq, hnoneEq, PolyNatExpr.eval,
        List.getD_cons_zero]
      rw [fixWidth_eq_of_length hlen10]
      simp only [encodeRawRule, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.append_assoc]
    · have hdecF : decide (i + 1 ≤ n) = false := decide_eq_false (by omega)
      simp only [hdecF, hin, Bool.false_eq_true, ↓reduceIte, hinertEq,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact fixWidth_eq_of_length (by
        simp only [List.length_append, encodeRawRule_length, List.length_cons, List.length_nil]; ring)
  have hclauseEq :
      evalW (.flatMapFixed .inputLen (.mul (.const 5) (.add .inputLen (.const 3)))
        (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.snd .id)))
          (.ite (.or (.or (qbf1ClauseTrivLitProg 0) (qbf1ClauseTrivLitProg 1)) (qbf1ClauseTrivLitProg 2))
            inertNormRuleProg
            (.append (.append (.append (.append (someSlotProg (.mul (.const 2) .inputLen))
              (qbf1ClauseOppSlotProg 0)) (qbf1ClauseOppSlotProg 1)) (qbf1ClauseOppSlotProg 2))
              (someSlotProg (.mul (.const 2) .inputLen))))
          inertNormRuleProg)) x [] =
      ((List.range x.length).map fun c =>
        match φ.matrix[c]? with
        | none => ⟨[some (2 * x.length)], [some (2 * x.length), none, none], [none]⟩
        | some cl =>
          if (!(decide (cl.l₁.varIdx < n)) && !cl.l₁.pos) ||
             (!(decide (cl.l₂.varIdx < n)) && !cl.l₂.pos) ||
             (!(decide (cl.l₃.varIdx < n)) && !cl.l₃.pos) then
            ⟨[some (2 * x.length)], [some (2 * x.length), none, none], [none]⟩
          else
            ⟨[some (2 * x.length)],
             [if cl.l₁.varIdx < n then some (2 * cl.l₁.varIdx + if cl.l₁.pos then 1 else 0) else none,
              if cl.l₂.varIdx < n then some (2 * cl.l₂.varIdx + if cl.l₂.pos then 1 else 0) else none,
              if cl.l₃.varIdx < n then some (2 * cl.l₃.varIdx + if cl.l₃.pos then 1 else 0) else none],
             [some (2 * x.length)]⟩).flatMap (encodeRawRule (x.length + 2)) := by
    rw [List.flatMap_map]
    simp only [evalW, PolyNatExpr.eval]
    refine List.flatMap_congr fun c _ => ?_
    have hcondCl : evalB (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.snd .id))) x [c] =
        decide (c + 1 ≤ C) := by
      simp only [ltLenProg, evalB, evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero,
        hxForm, fstWord_pairWord, sndWord_pairWord, List.length_cons, List.length_replicate]
    rw [hcondCl]
    by_cases hc : c < C
    · have hdecT : decide (c + 1 ≤ C) = true := decide_eq_true (by omega)
      rw [List.getElem?_eq_getElem hc]
      set cl := φ.matrix[c]'hc
      have hld := decodeMatrix_clause_getElem W C bW c hbodyEq hc
      rw [← hmatEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at hld
      have htrivEq : ∀ (k : ℕ) (l : Literal),
          (l.pos = bW.getD ((3 * c + k) * (W + 1)) false ∧
           l.varIdx = bitsToNat ((bW.drop ((3 * c + k) * (W + 1) + 1)).take W)) →
          evalB (qbf1ClauseTrivLitProg k) x [c] = (!(decide (l.varIdx < n)) && !l.pos) := by
        intro k l ⟨hposE, hvarE⟩
        simp only [qbf1ClauseTrivLitProg, evalB, evalB_bitAt, evalW, evalW_cons, PolyNatExpr.eval,
          List.getD_cons_zero, hxForm, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
          List.length_cons, getD_replicate_true, ← hvarE, ← hposE]
      have hoppEq : ∀ (k : ℕ) (l : Literal),
          (l.pos = bW.getD ((3 * c + k) * (W + 1)) false ∧
           l.varIdx = bitsToNat ((bW.drop ((3 * c + k) * (W + 1) + 1)).take W) ∧
           ((bW.drop ((3 * c + k) * (W + 1) + 1)).take W).length = W) →
          evalW (qbf1ClauseOppSlotProg k) x [c] =
            encodeSlot (x.length + 2)
              (if l.varIdx < n then some (2 * l.varIdx + if l.pos then 1 else 0) else none) := by
        intro k l ⟨hposE, hvarE, hlenE⟩
        have hcondIn :
            evalB (.bitAtBin (.fst (.fst (.fst .id)))
              (.slice (.snd (.snd .id))
                (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 0)) (.const k)))
                  (.cons true (.snd (.fst .id)))))
                (.snd (.fst .id)))) x [c] = decide (l.varIdx < n) := by
          simp only [evalB, evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero, hxForm,
            fstWord_pairWord, sndWord_pairWord, List.length_replicate, List.length_cons,
            getD_replicate_true, ← hvarE]
        have hbodyS :
            evalW (.ite (.bitAt (.snd (.snd .id))
                (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const k)))
                  (.cons true (.snd (.fst .id)))))
              (.cons true (.slice (.snd (.snd .id))
                (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const k)))
                  (.cons true (.snd (.fst .id)))))
                (.snd (.fst .id))))
              (.cons false (.slice (.snd (.snd .id))
                (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const k)))
                  (.cons true (.snd (.fst .id)))))
                (.snd (.fst .id))))) x [0, c] =
            l.pos :: (bW.drop ((3 * c + k) * (W + 1) + 1)).take W := by
          simp only [evalB_bitAt, evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero,
            List.getD_cons_succ, hxForm, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
            List.length_cons, ← hposE]
          cases l.pos <;> rfl
        have hstepOpp : evalW (qbf1ClauseOppSlotProg k) x [c] =
            if evalB (.bitAtBin (.fst (.fst (.fst .id)))
                (.slice (.snd (.snd .id))
                  (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 0)) (.const k)))
                    (.cons true (.snd (.fst .id)))))
                  (.snd (.fst .id)))) x [c] = true then
              true :: fixWidth (x.length + 2)
                (evalW (.ite (.bitAt (.snd (.snd .id))
                    (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const k)))
                      (.cons true (.snd (.fst .id)))))
                  (.cons true (.slice (.snd (.snd .id))
                    (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const k)))
                      (.cons true (.snd (.fst .id)))))
                    (.snd (.fst .id))))
                  (.cons false (.slice (.snd (.snd .id))
                    (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const k)))
                      (.cons true (.snd (.fst .id)))))
                    (.snd (.fst .id))))) x [0, c])
            else evalW noneSlotProg x [c] := by
          unfold qbf1ClauseOppSlotProg
          simp only [evalW_cons, evalW, PolyNatExpr.eval, List.range_one, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
        rw [hstepOpp, hcondIn]
        by_cases hlv : l.varIdx < n
        · simp only [hlv, decide_true, ↓reduceIte, encodeSlot]
          rw [hbodyS, ← natToBits_two_mul_add_eq_fixWidth hlenE hWle, ← hvarE]
        · simp only [hlv, decide_false, Bool.false_eq_true, ↓reduceIte, hnoneEq]
      have h0eq : (3 * c + 0) * (W + 1) = c * (3 * (W + 1)) := by ring
      have h1eq : (3 * c + 1) * (W + 1) = c * (3 * (W + 1)) + (W + 1) := by ring
      have h2eq : (3 * c + 2) * (W + 1) = c * (3 * (W + 1)) + 2 * (W + 1) := by ring
      have ht0 := htrivEq 0 cl.l₁ (by rw [h0eq]; exact ⟨hld.1.1, hld.1.2.1⟩)
      have ht1 := htrivEq 1 cl.l₂ (by rw [h1eq]; exact ⟨hld.2.1.1, hld.2.1.2.1⟩)
      have ht2 := htrivEq 2 cl.l₃ (by rw [h2eq]; exact ⟨hld.2.2.1, hld.2.2.2.1⟩)
      have ho0 := hoppEq 0 cl.l₁ (by rw [h0eq]; exact hld.1)
      have ho1 := hoppEq 1 cl.l₂ (by rw [h1eq]; exact hld.2.1)
      have ho2 := hoppEq 2 cl.l₃ (by rw [h2eq]; exact hld.2.2)
      simp only [hdecT, ↓reduceIte, evalB_or, ht0, ht1, ht2]
      by_cases htriv :
          ((!(decide (cl.l₁.varIdx < n)) && !cl.l₁.pos) ||
           (!(decide (cl.l₂.varIdx < n)) && !cl.l₂.pos) ||
           (!(decide (cl.l₃.varIdx < n)) && !cl.l₃.pos)) = true
      · simp only [htriv, ↓reduceIte, hinertEq]
        exact fixWidth_eq_of_length (by
          simp only [encodeRawRule_length, List.length_cons, List.length_nil])
      · simp only [htriv, Bool.false_eq_true, ↓reduceIte, hsomeEq, ho0, ho1, ho2, PolyNatExpr.eval]
        have hlen5 :
            (encodeSlot (x.length + 2) (some (2 * x.length)) ++
              encodeSlot (x.length + 2)
                (if cl.l₁.varIdx < n then some (2 * cl.l₁.varIdx + if cl.l₁.pos = true then 1 else 0) else none) ++
              encodeSlot (x.length + 2)
                (if cl.l₂.varIdx < n then some (2 * cl.l₂.varIdx + if cl.l₂.pos = true then 1 else 0) else none) ++
              encodeSlot (x.length + 2)
                (if cl.l₃.varIdx < n then some (2 * cl.l₃.varIdx + if cl.l₃.pos = true then 1 else 0) else none) ++
              encodeSlot (x.length + 2) (some (2 * x.length))).length = 5 * (x.length + 3) := by
          simp only [List.length_append, encodeSlot_length]; ring
        rw [fixWidth_eq_of_length hlen5]
        simp only [encodeRawRule, List.cons_append, List.nil_append, List.append_assoc,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
    · have hdecF : decide (c + 1 ≤ C) = false := decide_eq_false (by omega)
      rw [List.getElem?_eq_none (by omega)]
      simp only [hdecF, Bool.false_eq_true, ↓reduceIte, hinertEq]
      exact fixWidth_eq_of_length (by
        simp only [encodeRawRule_length, List.length_cons, List.length_nil])
  have hrulesLen : (qbf1ToNormInst x.length φ).rules.length = 3 * x.length := by
    simp only [qbf1ToNormInst, List.length_append, List.length_flatMap, List.length_map, List.length_range]
    have hmap2 : ((List.range x.length).map fun i =>
        (if i < n then
          ([⟨[some (2 * i)], [none, none, none], [some (2 * i + 1)]⟩,
            ⟨[some (2 * i + 1)], [none, none, none], [some (2 * i)]⟩] : List RawDisjRule)
         else [⟨[some (2 * x.length)], [some (2 * x.length), none, none], [none]⟩,
               ⟨[some (2 * x.length)], [some (2 * x.length), none, none], [none]⟩]).length) =
        List.replicate x.length 2 := by
      apply List.ext_getElem
      · simp
      · intro i _ _; simp; split_ifs <;> rfl
    have hsum2 : (List.replicate x.length 2).sum = 2 * x.length := by
      induction x.length with
      | zero => simp
      | succ m ih => simp [List.replicate_succ, ih]; omega
    rw [hmap2, hsum2]; omega
  have hite : ∀ (c : BoolProg) (t e : WordProg),
      evalW (.ite c t e) x [] = if evalB c x [] = true then evalW t x [] else evalW e x [] :=
    fun _ _ _ => rfl
  have happ : ∀ (a b : WordProg), evalW (.append a b) x [] = evalW a x [] ++ evalW b x [] :=
    fun _ _ => rfl
  have hun : ∀ (e : PolyNatExpr), evalW (.unaryExpr e) x [] = List.replicate (e.eval x.length []) true :=
    fun _ => rfl
  have hcon : ∀ (w : Word), evalW (.const w) x [] = w := fun _ => rfl
  have houter : evalW qbf1ToNormProg x [] =
      pairWord
        (pairWord
          (pairWord (List.replicate (2 * x.length + 1) true) (List.replicate (x.length + 2) true))
          (pairWord (List.replicate 1 true) (pairWord (List.replicate 3 true) (List.replicate 1 true))))
        (pairWord (List.replicate (3 * x.length) true)
          (evalW (.flatMapFixed .inputLen (.mul (.const 10) (.add .inputLen (.const 3)))
            (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.fst (.fst .id))))
              (.append
                (.append (.append (.append (.append (someSlotProg (.mul (.const 2) (.loopVar 0)))
                  noneSlotProg) noneSlotProg) noneSlotProg)
                  (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1))))
                (.append (.append (.append (.append (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1)))
                  noneSlotProg) noneSlotProg) noneSlotProg)
                  (someSlotProg (.mul (.const 2) (.loopVar 0)))))
              (.append inertNormRuleProg inertNormRuleProg))) x [] ++
           evalW (.flatMapFixed .inputLen (.mul (.const 5) (.add .inputLen (.const 3)))
            (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.snd .id)))
              (.ite (.or (.or (qbf1ClauseTrivLitProg 0) (qbf1ClauseTrivLitProg 1)) (qbf1ClauseTrivLitProg 2))
                inertNormRuleProg
                (.append (.append (.append (.append (someSlotProg (.mul (.const 2) .inputLen))
                  (qbf1ClauseOppSlotProg 0)) (qbf1ClauseOppSlotProg 1)) (qbf1ClauseOppSlotProg 2))
                  (someSlotProg (.mul (.const 2) .inputLen))))
              inertNormRuleProg)) x [])) := by
    unfold qbf1ToNormProg
    rw [hite, hvalid]
    simp only [↓reduceIte, evalW_pair, happ, hun, hcon, PolyNatExpr.eval]
    rfl
  rw [houter, hchoiceEq, hclauseEq]
  unfold encodeDisjProg
  rw [hrulesLen]
  simp only [qbf1ToNormInst, List.flatMap_append]
  rfl

/-- **Marek–Truszczyński (1991) `NP`-Hardness (`qbf1_reduces_to_normalStableExist`):**
`QBF_1` (`3-SAT`) polynomial-time many-one reduces to `NormalStableExistLang`. -/
theorem qbf1_reduces_to_normalStableExist :
    PolyTimeReducible (QBFkLang 1) NormalStableExistLang := by
  refine ⟨⟨qbf1ToNormProg⟩, fun x => ?_⟩
  simp only [PolyTimeTransducer.run]
  cases hdec : decodeQBFk 1 x with
  | none =>
    have hvalidF : evalB (validQBFkHeaderProg 1 .id) x [] = false := by
      rw [Bool.eq_false_iff]; intro htrue
      unfold validQBFkHeaderProg at htrue
      simp only [evalB, evalB_allTrueProg_eq, evalW, evalW_cons, Bool.and_eq_true,
        List.length_replicate, List.length_cons, List.length_nil, decide_eq_true_eq] at htrue
      obtain ⟨⟨⟨⟨⟨⟨huP, hu1P⟩, hu2P⟩, hwAll⟩, hcAll⟩, hle1, hle2⟩, hblk⟩ := htrue
      obtain ⟨⟨hdr, bp⟩, hu⟩ := Option.isSome_iff_exists.mp huP
      simp only [fstWord, sndWord, hu] at hu1P hu2P hwAll hcAll hle1 hle2 hblk
      obtain ⟨⟨bW0, wU⟩, hu1⟩ := Option.isSome_iff_exists.mp hu1P
      obtain ⟨⟨cU, bW⟩, hu2⟩ := Option.isSome_iff_exists.mp hu2P
      simp only [hu1, hu2] at hwAll hcAll hle1 hle2 hblk
      simp only [validBlocksProg, evalB, evalB_allTrueProg_eq, evalW, fstWord, sndWord, hu, hu1,
        Bool.and_eq_true, decide_eq_true_eq] at hblk
      obtain ⟨⟨hu3P, hnAll⟩, hrestNil⟩ := hblk
      obtain ⟨⟨nU, rest0⟩, hu3⟩ := Option.isSome_iff_exists.mp hu3P
      simp only [hu3] at hnAll hrestNil
      subst hrestNil
      have hlenEq : bW.length = cU.length * (3 * (wU.length + 1)) := by
        have h3 : (0 + 1 + 1 + 1) = 3 := rfl
        rw [h3] at hle1 hle2; exact Nat.le_antisymm hle1 hle2
      unfold decodeQBFk at hdec
      simp only [hu, hu1, hu2, hwAll, hcAll, decide_eq_true hlenEq, Bool.and_self, ↓reduceIte,
        decodeBlockLens, hu3, hnAll] at hdec
      cases hdec
    have hev : evalW qbf1ToNormProg x [] = encodeDisjProg unsatNormInst := by
      unfold qbf1ToNormProg; simp [evalW, hvalidF]
    rw [hev, unsatNormInst_spec.2.2]
    simp [QBFkLang, hdec]
  | some φ =>
    rw [evalW_qbf1ToNormProg_of_some hdec]
    obtain ⟨_, hxForm, _, _⟩ := (decodeQBFk1_eq_some_iff x φ).mp hdec
    have hbounds : φ.blockLens 0 ≤ x.length ∧ φ.matrix.length ≤ x.length := by
      rw [hxForm]; simp only [pairWord_length, List.length_replicate, List.length_nil]; omega
    have hwfN := qbf1ToNormInst_wf_normal hbounds.1
    rw [Bool.eq_iff_iff, normalStableExistLang_iff]
    simp only [QBFkLang, hdec, decodeDisjProg_encodeDisjProg hwfN.1, Option.some.injEq]
    constructor
    · intro hsat
      exact ⟨qbf1ToNormInst x.length φ, rfl, hwfN.2,
        (evalQBFk1_iff_exists_stableModel hbounds.1 hbounds.2).mp hsat⟩
    · rintro ⟨_, rfl, _, hexM⟩
      exact (evalQBFk1_iff_exists_stableModel hbounds.1 hbounds.2).mpr hexM

/-- **Flagship Theorem 1 (Marek–Truszczyński 1991, *J. ACM* **38**(3):587–618):**
Normal-program stable-model existence `NormalStableExistLang` is `≤_m^p`-complete for
`NP = Σ₁ᴾ` (`InQuantSigma 1`), anchored on live
`PNP.Wrathall76QBFkCompletenessCore.wrathall76_level1_3sat_and_3dnf_taut_complete`. -/
theorem mt91_normal_stable_exist_np_complete :
    InQuantSigma 1 NormalStableExistLang ∧
    ∀ L : Lang, InQuantSigma 1 L → PolyTimeReducible L NormalStableExistLang :=
  ⟨normalStableExist_in_sigma1, fun _ hL =>
    polyTimeReducible_trans (wrathall76_level1_3sat_and_3dnf_taut_complete.1.2 _ hL)
      qbf1_reduces_to_normalStableExist⟩

end PNP.GL91DisjunctiveStableModelCore
