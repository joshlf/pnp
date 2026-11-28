import PNP.ClassicalEmbedding
import PNP.Incompleteness
import PNP.HAClassicalEmbedding

/-!
# Witness rules from standard-root arithmetic models

The model existence and witness arguments below use actual PA completeness and
actual LJ soundness. The generic rules expose `RootValid T` as an axiom-validity
obligation. The concrete Heyting rules below discharge it using the full
base-axiom and closed-induction proofs in StandardRoot.
-/

namespace PNP.Witnesses
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot

structure PAModel where
  Domain : Type
  ring : ORingStructure Domain
  models : letI := ring; Domain↓[ℒₒᵣ] ⊧* Peano

attribute [instance] PAModel.ring PAModel.models

/-- Classical completeness supplies a genuine arithmetic countermodel. -/
theorem exists_countermodel (A : ArithmeticSentence) (h : Peano ⊬ A) :
    ∃ M : PAModel, ¬M.Domain↓[ℒₒᵣ] ⊧ A := by
  classical
  by_contra hn
  apply h
  apply complete.{0} Peano A
  intro V s hV
  have ht := not_exists.mp hn (PAModel.mk V s hV)
  exact Classical.not_not.mp ht

abbrev familyTypes (M : Nat → PAModel) : Nat → Type := fun n => (M n).Domain

/-- Concrete root validity of every axiom, for every countable PA leaf family.
This obligation can be proved by examining the chosen arithmetic axiom scheme. -/
def RootValid (T : Theoryᵢ ℒₒᵣ) : Prop :=
  ∀ M : Nat → PAModel, ∀ A ∈ T,
    Forces (arithmeticLeaves (familyTypes M)) (arithmeticEmbeddings (familyTypes M))
      ![] Empty.elim A

def numeralInstance (A : Semisentenceᵢ ℒₒᵣ 1) (n : Nat) : Sentenceᵢ ℒₒᵣ :=
  A/[(↑n : ClosedTerm ℒₒᵣ)]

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

/-- The weaker witness consequence needed by the thread, derived from a family
of actual PA countermodels rather than from a postulated existence property. -/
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

lemma leaf_sentence (M : Nat → PAModel) (H : Sentenceᵢ ℒₒᵣ) (i : Nat) :
    leaf (arithmeticLeaves (familyTypes M)) (arithmeticEmbeddings (familyTypes M))
      i ![] Empty.elim H ↔ (M i).Domain↓[ℒₒᵣ] ⊧ classicalReading H := by
  simp [leaf, models_iff, arithmeticLeaves, familyTypes, Matrix.empty_eq, Empty.eq_elim]

/-- A double-negated premise admits a single standard conditional PA witness.
The premise H is arbitrary; terminal classical leaves make its double negation
available at the root. -/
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

/-- Every root-validity obligation is discharged for the explicit full
intuitionistic arithmetic presentation in StandardRoot. -/
theorem heyting_root_valid : RootValid Heyting := by
  intro M A hA
  exact forces_heyting (familyTypes M) hA

theorem heyting_standard_witness (A : Semisentenceᵢ ℒₒᵣ 1)
    (h : Heyting ⊢ ∃¹ A) :
    ∃ n, Peano ⊢ classicalReading (numeralInstance A n) :=
  standard_witness heyting_root_valid A h

theorem heyting_negative_premise_witness (H : Sentenceᵢ ℒₒᵣ)
    (A : Semisentenceᵢ ℒₒᵣ 1) (h : Heyting ⊢ (∼∼H 🡒 ∃¹ A)) :
    ∃ n, Peano ⊢ (classicalReading H 🡒 classicalReading (numeralInstance A n)) :=
  negative_premise_witness heyting_root_valid H A h

/-- The faithful arithmetic reading and numeral substitution commute at the
level of actual PA provability. -/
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

/-- I.6's missing intuitionistic half, now for a concrete full arithmetic
axiom presentation and obtained through proved root-model soundness. -/
theorem heyting_counterexample_unprovable [Entailment.Consistent Peano] :
    Heyting ⊬ ∃¹ intuitionisticReading Incompleteness.counterexample.val := by
  intro h
  obtain ⟨n, hn⟩ := heyting_standard_witness
    (intuitionisticReading Incompleteness.counterexample.val) h
  exact Incompleteness.no_provable_instance n
    ((reading_instance_provable_iff Incompleteness.counterexample.val n).mp hn)

/-- The PA existential theorem and the unprovability of its faithful
intuitionistic reading hold together, under the stated consistency assumption. -/
theorem pa_existence_without_heyting_existence [Entailment.Consistent Peano] :
    (Peano ⊢ Incompleteness.existential) ∧
    (Heyting ⊬ intuitionisticReading Incompleteness.existential) := by
  exact ⟨Incompleteness.existential_provable, heyting_counterexample_unprovable⟩

end PNP.Witnesses
