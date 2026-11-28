import PNP.BoundedTranslation
import PNP.AnnotatedHeytingChecker

/-! The actual PA proof-code search interface after erasure for a literal
universal prefix over a bounded NNF matrix. These statements do not assert a
numeric encoding or a computability theorem for the typed source checker. -/
namespace PNP.BoundedWitnessSearch
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot

/-- Actual search termination characterizes the faithful, unwrapped
existential throughout the newly verified universal/bounded syntax. -/
theorem search_domain_iff_unwrapped (A : ArithmeticSemisentence 1)
    (hA : BoundedTranslation.PrenexBounded A) :
    (EffectiveWitnessSearch.search (⌜A⌝ : Nat)).Dom ↔
      Heyting ⊢ ∃¹ intuitionisticReading A :=
  (EffectiveWitnessSearch.search_domain_iff_heyting A).trans
    (BoundedTranslation.existential_provability_erasure A hA)

/-- The same actual PA search, with its conditional target matrix, terminates
exactly when the faithful existential is stable in the fixed Heyting theory. -/
theorem conditional_search_domain_iff_unwrapped_stability
    (A : ArithmeticSemisentence 1) (hA : BoundedTranslation.PrenexBounded A) :
    (EffectiveWitnessSearch.search (⌜EffectiveWitnessSearch.conditionalMatrix A⌝ : Nat)).Dom ↔
      Heyting ⊢ (∼∼(∃¹ intuitionisticReading A) 🡒 ∃¹ intuitionisticReading A) :=
  (EffectiveWitnessSearch.conditional_search_domain_iff_stability A).trans
    (BoundedTranslation.stability_provability_erasure A hA)

/-- The faithful conclusion computed from an existing typed certificate's
matrix and mode. The checker itself still checks the translated conclusion. -/
def unwrappedConclusion (c : AnnotatedHeytingChecker.Certificate) : Sentenceᵢ ℒₒᵣ :=
  match c.mode with
  | .existential => ∃¹ intuitionisticReading c.matrix
  | .stability => ∼∼(∃¹ intuitionisticReading c.matrix) 🡒 ∃¹ intuitionisticReading c.matrix

/-- Every accepted typed certificate has the corresponding unwrapped Heyting
consequence when its matrix belongs to the literal supported grammar. -/
theorem accepted_unwrapped (c : AnnotatedHeytingChecker.Certificate)
    (hA : BoundedTranslation.PrenexBounded c.matrix)
    (hv : AnnotatedHeytingChecker.valid c = true) : Heyting ⊢ unwrappedConclusion c := by
  have hs := AnnotatedHeytingChecker.sound c hv
  cases hm : c.mode with
  | existential =>
      simp only [unwrappedConclusion, hm]
      apply (BoundedTranslation.existential_provability_erasure c.matrix hA).mp
      simpa [AnnotatedHeytingChecker.conclusion, hm] using hs
  | stability =>
      simp only [unwrappedConclusion, hm]
      apply (BoundedTranslation.stability_provability_erasure c.matrix hA).mp
      simpa [AnnotatedHeytingChecker.conclusion, hm] using hs

/-- Header-directed termination equivalence, independent of whether the
certificate is accepted. This combines the two actual proof-code searches. -/
theorem search_domain_iff_unwrapped_conclusion (c : AnnotatedHeytingChecker.Certificate)
    (hA : BoundedTranslation.PrenexBounded c.matrix) :
    (EffectiveWitnessSearch.search (⌜AnnotatedHeytingChecker.searchMatrix c⌝ : Nat)).Dom ↔
      Heyting ⊢ unwrappedConclusion c := by
  cases hm : c.mode with
  | existential =>
      simpa [AnnotatedHeytingChecker.searchMatrix, unwrappedConclusion, hm] using
        search_domain_iff_unwrapped c.matrix hA
  | stability =>
      simpa [AnnotatedHeytingChecker.searchMatrix, unwrappedConclusion, hm] using
        conditional_search_domain_iff_unwrapped_stability c.matrix hA

end PNP.BoundedWitnessSearch
