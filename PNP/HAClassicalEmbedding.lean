import PNP.ClassicalEmbedding
import Foundation.FirstOrder.Arithmetic.Basic.Model

/-! Classical PA proofs of the faithful readings of the explicit intuitionistic
arithmetic axioms. The embedding is a proof-existence theorem, not a coded,
computable proof transformer. -/

namespace PNP.HAClassicalEmbedding

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.ClassicalEmbedding

variable {L : Language} {ξ : Type*} {n : Nat}

/-- Every translated PA-minus axiom has an actual PA proof. -/
theorem pa_proves_base_reading {A : ArithmeticSentence} (hA : A ∈ PeanoMinus) :
    Peano ⊢ classicalReading (intuitionisticReading A) := by
  apply complete.{0} Peano _
  intro V _ _
  have ha := Theory.models (T := PeanoMinus) V hA
  have ht : A.Eval (M := V) ![] Empty.elim := by simpa [models_iff] using ha
  simpa [models_iff, Truth] using (reading_truth A ![] Empty.elim).mpr ht

/-- PA proves the classical reading of every induction instance, including
all bounded parameters of its arbitrary intuitionistic matrix. -/
theorem pa_proves_closed_induction (A : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    Peano ⊢ classicalReading (∀¹* boundedSuccInd A) := by
  apply complete.{0} Peano _
  intro V _ _
  simpa [models_iff, classicalReading_allClosure, Truth] using
    (truth_boundedSuccInd (V := V) A)

/-- Every axiom of the explicit intuitionistic arithmetic presentation has a
PA proof of its classical reading. No axiom-validity hypothesis remains. -/
theorem pa_proves_heyting_axiom {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ Heyting) :
    Peano ⊢ classicalReading A := by
  obtain ⟨B, hB, rfl⟩ | ⟨n, B, rfl⟩ := hA
  · exact pa_proves_base_reading hB
  · exact pa_proves_closed_induction B

/-- Actual derivability in this explicit HA presentation embeds in actual PA. -/
theorem heyting_to_pa {A : Sentenceᵢ ℒₒᵣ} (h : Heyting ⊢ A) :
    Peano ⊢ classicalReading A :=
  embed_into_theory (fun _ hA => pa_proves_heyting_axiom hA) h

/-- Faithful reading of a classical arithmetic sentence preserves PA
provability in both directions. -/
theorem reading_provable_iff (A : ArithmeticSentence) :
    (Peano ⊢ classicalReading (intuitionisticReading A)) ↔ (Peano ⊢ A) := by
  constructor
  · intro h
    apply complete.{0} Peano _
    intro V _ _
    have ht := consequence_iff.mp (Theory.Proof.sound h) V inferInstance
    have hr : Truth (V := V) ![] Empty.elim (intuitionisticReading A) := by
      simpa [models_iff, Truth] using ht
    simpa [models_iff] using (reading_truth A ![] Empty.elim).mp hr
  · intro h
    apply complete.{0} Peano _
    intro V _ _
    have ht := consequence_iff.mp (Theory.Proof.sound h) V inferInstance
    have hr : A.Eval (M := V) ![] Empty.elim := by
      simpa [models_iff] using ht
    simpa [models_iff, Truth] using (reading_truth A ![] Empty.elim).mpr hr

/-- A PA-unprovable arithmetic sentence is also unprovable in the faithful
intuitionistic reading in this HA presentation. -/
theorem heyting_unprovable_of_pa_unprovable {A : ArithmeticSentence}
    (h : Peano ⊬ A) : Heyting ⊬ intuitionisticReading A := by
  intro hA
  exact h ((reading_provable_iff A).mp (heyting_to_pa hA))

end PNP.HAClassicalEmbedding
