import PNP.ArithmeticSquareConsequences

/-! Faithful-reading nonstability follows from the conditional standard-root
witness rule. It does not require a proof of the faithful existential's double
negation or an erasure/normal-form theorem. -/
namespace PNP.ArithmeticFaithfulStability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.Witnesses

/-- PA identifies a sentence with the classical reading of its faithful NNF
intuitionistic reading. This is a classical compatibility result only. -/
theorem pa_reading_equiv (A : ArithmeticSentence) :
    Peano ⊢ classicalReading (intuitionisticReading A) 🡘 A := by
  apply complete.{0} Peano _
  intro V _ _
  simpa [models_iff,Truth] using (reading_truth (V := V) A ![] Empty.elim)

theorem pa_reading_provable_iff (A : ArithmeticSentence) :
    (Peano ⊢ classicalReading (intuitionisticReading A)) ↔ (Peano ⊢ A) :=
  Entailment.iff_of_E (pa_reading_equiv A)

/-- A faithful-reading stability proof and a classical existential proof
supply an actual PA numeral certificate, for any arithmetic matrix. -/
theorem faithful_stability_has_certificate (A : ArithmeticSemisentence 1)
    (hpa : Peano ⊢ ∃¹ A)
    (hs : Heyting ⊢ (∼∼(∃¹ intuitionisticReading A) 🡒 ∃¹ intuitionisticReading A)) :
    ∃ n : Nat, Peano ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)] := by
  obtain ⟨n,hn⟩ := heyting_negative_premise_witness
    (∃¹ intuitionisticReading A) (intuitionisticReading A) hs
  have he : Peano ⊢ classicalReading (∃¹ intuitionisticReading A) :=
    (pa_reading_provable_iff (∃¹ A)).mpr hpa
  exact ⟨n,(reading_instance_provable_iff A n).mp (Entailment.mdp hn he)⟩

/-- The old faithful-reading existential is nonstable under PA consistency.
No claim of positive faithful double negation is made. -/
theorem faithful_stability_unprovable [Entailment.Consistent Peano] :
    Heyting ⊬ (∼∼(∃¹ intuitionisticReading PNP.ArithmeticSquareConsequences.matrix) 🡒
      ∃¹ intuitionisticReading PNP.ArithmeticSquareConsequences.matrix) := by
  intro hs
  obtain ⟨n,hn⟩ := faithful_stability_has_certificate _
    PNP.ArithmeticSquareConsequences.classical_result.1 hs
  exact PNP.ArithmeticSquareConsequences.classical_result.2 n hn

end PNP.ArithmeticFaithfulStability
