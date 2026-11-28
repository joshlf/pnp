import PNP.ArithmeticSquareExecution

/-! Concrete constructive consequences of the closed arithmetic switch. The
positive double-negation and stability claims retain the syntactic negative
translation. The weaker faithful-reading nonexistence claim follows directly
from the already proved root-model witness rule, without an erasure premise. -/
namespace PNP.ArithmeticSquareConsequences
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.Witnesses

noncomputable def matrix : ArithmeticSemisentence 1 :=
  PNP.LanguageTransport.certificate PNP.ArithmeticEvaluator.relation
    (PNP.LanguageTransport.boundedSwitched
      (PNP.DiagonalReduction.diagonalFamily PNP.ArithmeticEvaluator.relation))

theorem classical_result [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ matrix) ∧
      ∀ w : Nat, Peano ⊬ matrix/[(↑w : ClosedTerm ℒₒᵣ)] :=
  PNP.ArithmeticSquareExecution.ordinary_switch

/-- No supported-syntax assumption is needed for these translated statements. -/
theorem translated_consequences [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ matrix) ∧
    (Heyting ⊢ ∼∼(∃¹ matrixᴺ)) ∧
    (Heyting ⊬ ∃¹ matrixᴺ) ∧
    (Heyting ⊬ (∼∼(∃¹ matrixᴺ) 🡒 ∃¹ matrixᴺ)) := by
  obtain ⟨hpa,hnamed⟩ := classical_result
  have hnn := (PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation matrix).mp hpa
  have hnot : Heyting ⊬ ∃¹ matrixᴺ := by
    intro h
    obtain ⟨e,he⟩ := (PNP.NegativeCertificates.negative_existential_iff_pa_certificate matrix).mp h
    exact hnamed e he
  exact ⟨hpa,hnn,hnot,PNP.ObjectLogic.not_stable hnn hnot⟩

/-- The faithful-reading existential is also unprovable, directly by the
root-model witness rule. This does not erase the negative translation in the
positive double-negation theorem or prove an unwrapped stability equivalence. -/
theorem faithful_existential_unprovable [Entailment.Consistent Peano] :
    Heyting ⊬ ∃¹ intuitionisticReading matrix := by
  intro h
  obtain ⟨e,he⟩ := heyting_standard_witness (intuitionisticReading matrix) h
  exact classical_result.2 e ((reading_instance_provable_iff matrix e).mp he)

end PNP.ArithmeticSquareConsequences
