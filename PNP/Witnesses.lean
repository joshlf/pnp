import PNP.ClassicalEmbedding
import PNP.Incompleteness
import PNP.HAClassicalEmbedding

/-!
# Witness Extraction Rules from Standard-Root Kripke Models (`PNP.Witnesses`)

This module derives standard numeral witness rules for intuitionistic arithmetic
theories `T : Theoryᵢ ℒₒᵣ` using two-level Kripke models (`PNP.StandardRoot`)
whose root is the standard natural numbers `Nat` and whose terminal leaves are
a countable family of classical models of `Peano` obtained via completeness
(`exists_countermodel`).

Main results:
- **Generic witness rules (parameterized by `RootValid T`):**
  - `standard_witness`: if `T ⊢ ∃¹ A`, then there exists a standard numeral
    `n : Nat` such that `Peano ⊢ classicalReading (numeralInstance A n)`.
  - `negative_premise_witness`: if `T ⊢ ∼∼H 🡒 ∃¹ A`, then there exists a
    standard numeral `n : Nat` such that
    `Peano ⊢ classicalReading H 🡒 classicalReading (numeralInstance A n)`.
- **Concrete `Heyting` rules:** `heyting_root_valid` discharges `RootValid
  Heyting` via `StandardRoot.forces_heyting`, yielding
  `heyting_standard_witness` and `heyting_negative_premise_witness`.
- **Incompleteness separation:** `heyting_counterexample_unprovable` and
  `pa_existence_without_heyting_existence` combine `heyting_standard_witness`
  with `Incompleteness.no_provable_instance` to show that under
  `Consistent Peano`, `Peano` proves `Incompleteness.existential` whereas
  `Heyting` does not prove its faithful intuitionistic reading.

**Scope boundary:** These witness rules extract *classical* `Peano`
provability of a standard numeral instance (not intuitionistic provability in
`Heyting`, and not a computable witness-extraction algorithm).
-/

namespace PNP.Witnesses
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot

/-- Bundled classical model of `Peano` in universe `Type 0`. -/
structure PAModel where
  -- Underlying carrier set of the model.
  Domain : Type
  -- Ordered-ring arithmetic structure on `Domain`.
  ring : ORingStructure Domain
  -- Satisfaction of all axioms of `Peano` in `Domain`.
  models : letI := ring; Domain↓[ℒₒᵣ] ⊧* Peano

attribute [instance] PAModel.ring PAModel.models

/-- By completeness of first-order logic, any sentence `A` unprovable in
`Peano` has a concrete countermodel `M : PAModel` with `¬(M.Domain↓[ℒₒᵣ] ⊧ A)`. -/
theorem exists_countermodel (A : ArithmeticSentence) (h : Peano ⊬ A) :
    ∃ M : PAModel, ¬M.Domain↓[ℒₒᵣ] ⊧ A := by
  classical
  by_contra hn
  apply h
  apply complete.{0} Peano A
  intro V s hV
  have ht := not_exists.mp hn (PAModel.mk V s hV)
  exact Classical.not_not.mp ht

/-- Extracts the indexed family of carrier types `(M n).Domain` from a sequence
of `PAModel`s. -/
abbrev familyTypes (M : Nat → PAModel) : Nat → Type := fun n => (M n).Domain

/-- Root-validity condition for an intuitionistic arithmetic theory `T`: every
axiom `A ∈ T` is forced at the standard root `Nat` for every countable family
`M : Nat → PAModel` of terminal classical PA leaves. -/
def RootValid (T : Theoryᵢ ℒₒᵣ) : Prop :=
  ∀ M : Nat → PAModel, ∀ A ∈ T,
    Forces (arithmeticLeaves (familyTypes M)) (arithmeticEmbeddings (familyTypes M))
      ![] Empty.elim A

/-- Substitutes the standard numeral `↑n` into a one-variable intuitionistic
arithmetic semisentence `A`. -/
def numeralInstance (A : Semisentenceᵢ ℒₒᵣ 1) (n : Nat) : Sentenceᵢ ℒₒᵣ :=
  A/[(↑n : ClosedTerm ℒₒᵣ)]

/-- Leaf forcing of `A` at standard numeral `n` on leaf `i` agrees with
classical satisfaction of `classicalReading (numeralInstance A n)` in `M i`. -/
lemma leaf_instance (M : Nat → PAModel) (A : Semisentenceᵢ ℒₒᵣ 1) (n i : Nat) :
    leaf (arithmeticLeaves (familyTypes M)) (arithmeticEmbeddings (familyTypes M))
      i ![n] Empty.elim A ↔
    (M i).Domain↓[ℒₒᵣ] ⊧ classicalReading (numeralInstance A n) := by
  simp [leaf, numeralInstance, classicalReading_rew, models_iff, familyTypes,
    arithmeticEmbeddings, arithmeticLeaves, Semiformula.eval_rew, Function.comp_def,
    Matrix.constant_eq_singleton, numeral_eq_natCast,
    Tarski.Structure.numeral_eq_numeral, Empty.eq_elim, Matrix.empty_eq,
    natCastEmbedding]
  rfl

/-- Classical witness extraction for any root-valid intuitionistic theory `T`:
if `T ⊢ ∃¹ A`, then some standard numeral `n : Nat` satisfies
`Peano ⊢ classicalReading (numeralInstance A n)`. Proved by assembling PA
countermodels for all numerals into one standard-root Kripke model. -/
theorem standard_witness {T : Theoryᵢ ℒₒᵣ} (hT : RootValid T)
    (A : Semisentenceᵢ ℒₒᵣ 1) (h : T ⊢ ∃¹ A) :
    ∃ n, Peano ⊢ classicalReading (numeralInstance A n) := by
  classical
  by_contra hn
  have hnone : ∀ n, Peano ⊬ classicalReading (numeralInstance A n) := by
    simpa only [not_exists] using hn
  choose M hM using fun n => exists_countermodel _ (hnone n)
  obtain ⟨d⟩ := h
  have hroot := theory_sound (arithmeticLeaves (familyTypes M))
    (arithmeticEmbeddings (familyTypes M)) (hT M) d
  apply no_exists_of_counterleaves (arithmeticLeaves (familyTypes M))
    (arithmeticEmbeddings (familyTypes M)) A Empty.elim id ?_ hroot
  intro n hl
  exact hM n ((leaf_instance M A n n).mp hl)

/-- Leaf forcing of a closed intuitionistic sentence `H` on leaf `i` agrees
with classical satisfaction of `classicalReading H` in `M i`. -/
lemma leaf_sentence (M : Nat → PAModel) (H : Sentenceᵢ ℒₒᵣ) (i : Nat) :
    leaf (arithmeticLeaves (familyTypes M)) (arithmeticEmbeddings (familyTypes M))
      i ![] Empty.elim H ↔ (M i).Domain↓[ℒₒᵣ] ⊧ classicalReading H := by
  simp [leaf, models_iff, arithmeticLeaves, familyTypes, Matrix.empty_eq, Empty.eq_elim]

/-- Conditional witness extraction under a double-negated premise: if `T` is
root-valid and `T ⊢ ∼∼H 🡒 ∃¹ A`, then some standard numeral `n : Nat`
satisfies `Peano ⊢ classicalReading H 🡒 classicalReading (numeralInstance A n)`.
Terminal classical leaves make `∼∼H` forced at the root whenever every leaf
satisfies `classicalReading H`. -/
theorem negative_premise_witness {T : Theoryᵢ ℒₒᵣ} (hT : RootValid T)
    (H : Sentenceᵢ ℒₒᵣ) (A : Semisentenceᵢ ℒₒᵣ 1)
    (h : T ⊢ (∼∼H 🡒 ∃¹ A)) :
    ∃ n, Peano ⊢ (classicalReading H 🡒 classicalReading (numeralInstance A n)) := by
  classical
  by_contra hn
  have hnone : ∀ n, Peano ⊬
      (classicalReading H 🡒 classicalReading (numeralInstance A n)) := by
    simpa only [not_exists] using hn
  choose M hM using fun n => exists_countermodel _ (hnone n)
  have hparts : ∀ n, ((M n).Domain↓[ℒₒᵣ] ⊧ classicalReading H) ∧
      ¬((M n).Domain↓[ℒₒᵣ] ⊧ classicalReading (numeralInstance A n)) := by
    intro n
    have hh := hM n
    simpa [models_iff, not_imp] using hh
  obtain ⟨d⟩ := h
  have hp := theory_sound (arithmeticLeaves (familyTypes M))
    (arithmeticEmbeddings (familyTypes M)) (hT M) d
  have hnn := doubleNegation_of_all_leaves (arithmeticLeaves (familyTypes M))
    (arithmeticEmbeddings (familyTypes M)) H ![] Empty.elim
    (fun i => (leaf_sentence M H i).mpr (hparts i).1)
  have hex := hp.1 hnn
  apply no_exists_of_counterleaves (arithmeticLeaves (familyTypes M))
    (arithmeticEmbeddings (familyTypes M)) A Empty.elim id ?_ hex
  intro n hl
  exact (hparts n).2 ((leaf_instance M A n n).mp hl)

/-- Discharges `RootValid` for the full Heyting arithmetic presentation
`StandardRoot.Heyting`. -/
theorem heyting_root_valid : RootValid Heyting := by
  intro M A hA
  exact forces_heyting (familyTypes M) hA

/-- Specialization of `standard_witness` to `Heyting`: if `Heyting ⊢ ∃¹ A`,
then `Peano` proves `classicalReading (numeralInstance A n)` for some standard
`n : Nat`. -/
theorem heyting_standard_witness (A : Semisentenceᵢ ℒₒᵣ 1)
    (h : Heyting ⊢ ∃¹ A) :
    ∃ n, Peano ⊢ classicalReading (numeralInstance A n) :=
  standard_witness heyting_root_valid A h

/-- Specialization of `negative_premise_witness` to `Heyting`: if
`Heyting ⊢ ∼∼H 🡒 ∃¹ A`, then `Peano` proves
`classicalReading H 🡒 classicalReading (numeralInstance A n)` for some
standard `n : Nat`. -/
theorem heyting_negative_premise_witness (H : Sentenceᵢ ℒₒᵣ)
    (A : Semisentenceᵢ ℒₒᵣ 1) (h : Heyting ⊢ (∼∼H 🡒 ∃¹ A)) :
    ∃ n, Peano ⊢ (classicalReading H 🡒 classicalReading (numeralInstance A n)) :=
  negative_premise_witness heyting_root_valid H A h

/-- Provability compatibility in `Peano` between numeral substitution before
and after `classicalReading ∘ intuitionisticReading`. -/
theorem reading_instance_provable_iff (A : ArithmeticSemisentence 1) (n : Nat) :
    (Peano ⊢ classicalReading (numeralInstance (intuitionisticReading A) n)) ↔
      (Peano ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)]) := by
  have he : Peano ⊢ classicalReading (numeralInstance (intuitionisticReading A) n) 🡘
      A/[(↑n : ClosedTerm ℒₒᵣ)] := by
    apply complete.{0} Peano _
    intro V _ _
    have ht := reading_truth (V := V) A ![ORingStructure.numeral n] Empty.elim
    simpa [models_iff, numeralInstance, classicalReading_rew, Semiformula.eval_rew,
      Function.comp_def, Matrix.empty_eq, Matrix.constant_eq_singleton, Truth] using ht
  exact Entailment.iff_of_E he

/-- Assuming `Peano` is consistent, `Heyting` cannot prove the faithful
intuitionistic existential `∃¹ intuitionisticReading Incompleteness.counterexample.val`,
since `heyting_standard_witness` would yield a provable numeral instance in
`Peano`, contradicting `Incompleteness.no_provable_instance`. -/
theorem heyting_counterexample_unprovable [Entailment.Consistent Peano] :
    Heyting ⊬ ∃¹ intuitionisticReading Incompleteness.counterexample.val := by
  intro h
  obtain ⟨n, hn⟩ := heyting_standard_witness
    (intuitionisticReading Incompleteness.counterexample.val) h
  exact Incompleteness.no_provable_instance n
    ((reading_instance_provable_iff Incompleteness.counterexample.val n).mp hn)

/-- Combined classical-versus-intuitionistic existence separation under
`Consistent Peano`: `Peano` proves `Incompleteness.existential`, while
`Heyting` does not prove `intuitionisticReading Incompleteness.existential`. -/
theorem pa_existence_without_heyting_existence [Entailment.Consistent Peano] :
    (Peano ⊢ Incompleteness.existential) ∧
    (Heyting ⊬ intuitionisticReading Incompleteness.existential) := by
  exact ⟨Incompleteness.existential_provable, heyting_counterexample_unprovable⟩

end PNP.Witnesses
