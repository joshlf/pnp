import PNP.ArithmeticSquareConsequences

/-!
# Nonstability of the Faithful Intuitionistic Reading (`PNP.ArithmeticFaithfulStability`)

This module proves (`faithful_stability_unprovable`) that under the consistency
of PA, Heyting arithmetic (`Heyting`) cannot prove double-negation stability
`∼∼(∃¹ intuitionisticReading matrix) 🡒 ∃¹ intuitionisticReading matrix` for the
concrete diagonal matrix from `PNP.ArithmeticSquareConsequences`.

The argument goes directly through `StandardRoot.heyting_negative_premise_witness`
and the classical equivalence `Peano ⊢ classicalReading (intuitionisticReading A) 🡘 A`:
if `Heyting` proved stability for the faithful reading and `Peano` proved the
classical existential `∃¹ A`, then `Peano` would prove a numeral instance
`A/[↑n]`, contradicting `ArithmeticSquareConsequences.classical_result`.

**Scope boundary:** This result does not claim or require a Heyting proof of
`∼∼(∃¹ intuitionisticReading matrix)` itself, nor does it depend on an erasure
or normal-form theorem.
-/
namespace PNP.ArithmeticFaithfulStability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.Witnesses

/-- PA proves that the classical reading of the faithful NNF intuitionistic
translation of any sentence `A` is equivalent to `A` itself. This is a
classical compatibility theorem in `Peano`, not an intuitionistic equivalence. -/
theorem pa_reading_equiv (A : ArithmeticSentence) :
    Peano ⊢ classicalReading (intuitionisticReading A) 🡘 A := by
  apply complete.{0} Peano _
  intro V _ _
  simpa [models_iff,Truth] using (reading_truth (V := V) A ![] Empty.elim)

/-- Provability equivalence in PA between `A` and
`classicalReading (intuitionisticReading A)`. -/
theorem pa_reading_provable_iff (A : ArithmeticSentence) :
    (Peano ⊢ classicalReading (intuitionisticReading A)) ↔ (Peano ⊢ A) :=
  Entailment.iff_of_E (pa_reading_equiv A)

/-- For any single-variable arithmetic matrix `A`, combining a classical PA
proof of `∃¹ A` with a Heyting proof of double-negation stability for the
faithful existential `∃¹ intuitionisticReading A` extracts a concrete standard
numeral `n` such that `Peano ⊢ A/[↑n]`. -/
theorem faithful_stability_has_certificate (A : ArithmeticSemisentence 1)
    (hpa : Peano ⊢ ∃¹ A)
    (hs : Heyting ⊢ (∼∼(∃¹ intuitionisticReading A) 🡒 ∃¹ intuitionisticReading A)) :
    ∃ n : Nat, Peano ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)] := by
  obtain ⟨n,hn⟩ := heyting_negative_premise_witness
    (∃¹ intuitionisticReading A) (intuitionisticReading A) hs
  have he : Peano ⊢ classicalReading (∃¹ intuitionisticReading A) :=
    (pa_reading_provable_iff (∃¹ A)).mpr hpa
  exact ⟨n,(reading_instance_provable_iff A n).mp (Entailment.mdp hn he)⟩

/-- Assuming `Peano` is consistent, `Heyting` cannot prove double-negation
stability for the faithful intuitionistic reading of
`ArithmeticSquareConsequences.matrix`. No claim is made about whether `Heyting`
proves the double-negated existential itself. -/
theorem faithful_stability_unprovable [Entailment.Consistent Peano] :
    Heyting ⊬ (∼∼(∃¹ intuitionisticReading PNP.ArithmeticSquareConsequences.matrix) 🡒
      ∃¹ intuitionisticReading PNP.ArithmeticSquareConsequences.matrix) := by
  intro hs
  obtain ⟨n,hn⟩ := faithful_stability_has_certificate _
    PNP.ArithmeticSquareConsequences.classical_result.1 hs
  exact PNP.ArithmeticSquareConsequences.classical_result.2 n hn

end PNP.ArithmeticFaithfulStability
