import PNP.ArithmeticSquareExecution

/-!
# Constructive Consequences of the Square-Compiler Consistency Switch (`PNP.ArithmeticSquareConsequences`)

This module derives concrete Heyting arithmetic (`Heyting`) obstructions from
the closed classical separation `ArithmeticSquareExecution.ordinary_switch`
under PA consistency:

- `matrix` is the single-variable certificate formula for the length-bounded
  switched language built from `DiagonalReduction.diagonalFamily relation`.
- `translated_consequences` packages the classical separation alongside its
  negative-translation consequences in `Heyting` (`Heyting ⊢ ∼∼(∃¹ matrixᴺ)`,
  `Heyting ⊬ ∃¹ matrixᴺ`, and unprovability of double-negation stability for
  `∃¹ matrixᴺ`), requiring no supported-syntax or erasure assumption.
- `faithful_existential_unprovable` proves `Heyting ⊬ ∃¹ intuitionisticReading
  matrix` directly via the standard-root witness rule
  (`StandardRoot.heyting_standard_witness`).

**Scope boundary:** This module does not erase the negative translation `·ᴺ`
from the positive double-negation or stability statements; the `Π₁` normal form
with Heyting erasure lives in `ArithmeticCertificateNormalForm`, and the direct
faithful-stability nonprovability lives in `ArithmeticFaithfulStability`.
-/
namespace PNP.ArithmeticSquareConsequences
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.Witnesses

/-- The single-variable arithmetic certificate formula for the concrete
length-bounded consistency-switched language built from
`ArithmeticEvaluator.relation`. -/
noncomputable def matrix : ArithmeticSemisentence 1 :=
  PNP.LanguageTransport.certificate PNP.ArithmeticEvaluator.relation
    (PNP.LanguageTransport.boundedSwitched
      (PNP.DiagonalReduction.diagonalFamily PNP.ArithmeticEvaluator.relation))

/-- Classical PA separation for `matrix` under PA consistency (re-exported from
`ArithmeticSquareExecution.ordinary_switch`): PA proves `∃¹ matrix` yet proves
no standard numeral instance `matrix/[↑w]`. -/
theorem classical_result [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ matrix) ∧
      ∀ w : Nat, Peano ⊬ matrix/[(↑w : ClosedTerm ℒₒᵣ)] :=
  PNP.ArithmeticSquareExecution.ordinary_switch

/-- Combined classical and negative-translation Heyting consequences under PA
consistency: `Peano ⊢ ∃¹ matrix`, `Heyting ⊢ ∼∼(∃¹ matrixᴺ)`,
`Heyting ⊬ ∃¹ matrixᴺ`, and `Heyting ⊬ ∼∼(∃¹ matrixᴺ) 🡒 ∃¹ matrixᴺ`. No
erasure or supported-syntax premise is required. -/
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

/-- Under PA consistency, `Heyting` cannot prove the faithful-reading
existential `∃¹ intuitionisticReading matrix`, proved directly from
`heyting_standard_witness`. This does not erase `·ᴺ` in
`translated_consequences` or establish an unwrapped stability equivalence. -/
theorem faithful_existential_unprovable [Entailment.Consistent Peano] :
    Heyting ⊬ ∃¹ intuitionisticReading matrix := by
  intro h
  obtain ⟨e,he⟩ := heyting_standard_witness (intuitionisticReading matrix) h
  exact classical_result.2 e ((reading_instance_provable_iff matrix e).mp he)

end PNP.ArithmeticSquareConsequences
