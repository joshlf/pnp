import PNP.ArithmeticSquareConsequences
import PNP.BoundedTranslation
import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex

/-! A literal supported Π₁ certificate for the unchanged arithmetic switch.
The bounded matrix comes from Foundation's proved witness-collection normalizer;
its syntactic closure is checked against the exact erasure grammar below. -/
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace PNP.ArithmeticCertificateNormalForm
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator
open PNP.BoundedTranslation PNP.StandardRoot PNP.LJPropositional PNP.TranslationErasure

/-- Foundation's bounded closure uses exactly supported bounded NNF syntax.
Positivity of a bounding term removes the newly bound variable from that term. -/
theorem bounded_of_closure {ξ : Type*} {n : Nat} {A : ArithmeticSemiformula ξ n}
    (h : ℬ[<, ℒₒᵣ].Closure A) : Bounded A := by
  induction h with
  | verum => exact .matrix (by simp)
  | falsum => exact .matrix (by simp)
  | rel => exact .matrix (by simp)
  | nrel => exact .matrix (by simp)
  | and _ _ ihA ihB => exact .and ihA ihB
  | or _ _ ihA ihB => exact .or ihA ihB
  | ball hR ht _ ih =>
      have hR' : _ = Semiformula.Operator.LT.lt := hR
      subst hR'
      obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
      exact Bounded.ball (t := t) ih
  | bexs hR ht _ ih =>
      have hR' : _ = Semiformula.Operator.LT.lt := hR
      subst hR'
      obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
      exact Bounded.bex (t := t) ih

/-- Complement of successful Boolean output, represented positively by the
same total evaluator. Tag zero remains failure, including for requested false. -/
def failureDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w x b. ∃ e t z, !programDef.val e w ∧ !clockDef.val t w x ∧
    !evaluateDef.val z e x t ∧ (¬b<2 ∨ ¬z=b+1)”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[simp] theorem failureDef_eval (w x b : V) :
    failureDef.val.Evalb ![w,x,b] ↔ ¬relation.Evalb ![w,x,b] := by
  simp [failureDef, relation_eval, not_and_or, ← not_lt, or_iff_not_imp_left]

@[simp] theorem successDef_eval (w x b : V) :
    relationDef.val.Evalb ![w,x,b] ↔
      b < 2 ∧ evaluate (program w) x (clock w x) = b+1 :=
  relation_eval w x b

/-- Positive Σ₁ membership of the existing diagonal family. -/
def familyPositive : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p x. ∃ i < p, !testWordDef.val x i p ∧ !failureDef.val i x 1”

/-- Negative Σ₁ membership. Bounded universal witness collection is performed
by the imported, proved prenex normalizer when this body is normalized. -/
def familyNegative : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p x. ∀ i < p, ∃ t, !testWordDef.val t i p ∧ (¬x=t ∨ !relationDef.val i t 1)”

@[simp] theorem familyPositive_eval (p x : V) :
    familyPositive.val.Evalb ![p,x] ↔
      (PNP.DiagonalReduction.diagonalFamily relation).Evalb ![p,x] := by
  simp [familyPositive, PNP.DiagonalReduction.diagonalFamily,
    PNP.PatternLanguage.family, PNP.DiagonalReduction.diagonalBit,
    Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
    Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three]
  constructor
  · rintro ⟨i, hi, rfl, h⟩
    exact ⟨i, hi, rfl, h⟩
  · rintro ⟨i, hi, rfl, h⟩
    exact ⟨i, hi, rfl, h⟩

@[simp] theorem familyNegative_eval (p x : V) :
    familyNegative.val.Evalb ![p,x] ↔
      ¬(PNP.DiagonalReduction.diagonalFamily relation).Evalb ![p,x] := by
  rw [← familyPositive_eval]
  simp [familyNegative, familyPositive, not_exists, not_and, or_iff_not_imp_left]
  constructor <;> intro h i hi he <;> simpa [he] using h i hi he

noncomputable def languagePositive : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∃ p <⁺ n,
    !PNP.FiniteObstruction.leastProof.sigma p ∧ !familyPositive.val p x”

noncomputable def languageNegative : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∀ p <⁺ n,
    (¬!PNP.FiniteObstruction.leastProof.pi p ∨ !familyNegative.val p x)”

@[simp] theorem languagePositive_eval (x : V) :
    languagePositive.val.Evalb ![x] ↔
      (PNP.LanguageTransport.boundedSwitched
        (PNP.DiagonalReduction.diagonalFamily relation)).Evalb ![x] := by
  simp [languagePositive, PNP.LanguageTransport.boundedSwitched,
    Semiformula.eval_substs, Matrix.fun_eq_vec_two]

@[simp] theorem languageNegative_eval (x : V) :
    languageNegative.val.Evalb ![x] ↔
      ¬(PNP.LanguageTransport.boundedSwitched
        (PNP.DiagonalReduction.diagonalFamily relation)).Evalb ![x] := by
  rw [← languagePositive_eval]
  simp [languageNegative, languagePositive, PNP.FiniteObstruction.leastProof,
    not_exists, not_and, or_iff_not_imp_left, Semiformula.eval_substs,
    Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_two]

/-- All unbounded quantifiers are universal after complementing the positive
failure witnesses and the two positive membership sides. -/
noncomputable def certificatePi : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “w. ∀ x, (¬!languagePositive.val x ∨ ¬!failureDef.val w x 1) ∧
    (¬!languageNegative.val x ∨ ¬!failureDef.val w x 0)”

/-- The candidate parameter is preserved verbatim. -/
theorem pa_certificatePi_equivalence : Peano ⊢
    ∀¹ (PNP.ArithmeticSquareConsequences.matrix 🡘 certificatePi.val) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, certificatePi, PNP.ArithmeticSquareConsequences.matrix,
    PNP.LanguageTransport.certificate, Semiformula.eval_substs,
    Matrix.constant_eq_singleton, Matrix.fun_eq_vec_three]
  simp [Semiformula.Evalb, or_iff_not_imp_left, not_not]

/-- An actual bounded NNF terminal matrix, with a PA proof of uniform
same-parameter equivalence. Foundation's collection proof is used, not an
assumed representation interface. -/
theorem exists_bounded_matrix : ∃ A : ArithmeticSemisentence 2,
    Bounded A ∧ Peano ⊢ ∀¹ (PNP.ArithmeticSquareConsequences.matrix 🡘 ∀¹ A) := by
  obtain ⟨A, hA⟩ := ISigma1.exists_matrix_provable_pi certificatePi.pi_prop
  refine ⟨A.val, bounded_of_closure A.bounded, ?_⟩
  have hp : Peano ⊢ ∀¹ (certificatePi.val 🡘 ∀¹ A.val) :=
    Entailment.WeakerThan.pbl hA
  apply complete.{0} Peano _
  intro M _ _
  have h₁ := Theory.Proof.sound pa_certificatePi_equivalence
    (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  have h₂ := Theory.Proof.sound hp (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at h₁ h₂ ⊢
  intro w
  exact (h₁ w).trans (h₂ w)

/-- Choose the bounded output of the proved normalizer. The sole original
parameter remains candidate w; the other parameter is the universal witness. -/
noncomputable def boundedMatrix : ArithmeticSemisentence 2 :=
  Classical.choose exists_bounded_matrix

/-- Literal Π₁ presentation of the unchanged ordinary-language certificate. -/
noncomputable def matrix : ArithmeticSemisentence 1 := ∀¹ boundedMatrix

theorem boundedMatrix_supported : Bounded boundedMatrix :=
  (Classical.choose_spec exists_bounded_matrix).1

theorem matrix_supported : PrenexBounded matrix :=
  .universal (.matrix boundedMatrix_supported)

theorem pa_matrix_equivalence : Peano ⊢
    ∀¹ (PNP.ArithmeticSquareConsequences.matrix 🡘 matrix) :=
  (Classical.choose_spec exists_bounded_matrix).2

theorem pa_existential_equivalence : Peano ⊢
    (∃¹ PNP.ArithmeticSquareConsequences.matrix) 🡘 ∃¹ matrix := by
  apply complete.{0} Peano _
  intro M _ _
  have he := Theory.Proof.sound pa_matrix_equivalence
    (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at he ⊢
  exact exists_congr he

theorem pa_instance_equivalence (w : Nat) : Peano ⊢
    PNP.ArithmeticSquareConsequences.matrix/[(↑w : ClosedTerm ℒₒᵣ)] 🡘
      matrix/[(↑w : ClosedTerm ℒₒᵣ)] := by
  apply complete.{0} Peano _
  intro M _ _
  have he := Theory.Proof.sound pa_matrix_equivalence
    (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at he
  simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using
    he (ORingStructure.numeral w)

/-- Classical separation transfers to the supported certificate, with exactly
the same numeral w on each side of the uniform PA equivalence. -/
theorem classical_result [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ matrix) ∧
      ∀ w : Nat, Peano ⊬ matrix/[(↑w : ClosedTerm ℒₒᵣ)] := by
  refine ⟨(Entailment.iff_of_E pa_existential_equivalence).mp
    PNP.ArithmeticSquareConsequences.classical_result.1, ?_⟩
  intro w h
  exact PNP.ArithmeticSquareConsequences.classical_result.2 w
    ((Entailment.iff_of_E (pa_instance_equivalence w)).mpr h)

/-- The previously proved bounded-erasure theorem now has its concrete
supported-syntax hypothesis discharged for this certificate. -/
theorem heyting_matrix_erasure : PNP.StandardRoot.Heyting ⊢
    ∀¹ (matrixᴺ 🡘 intuitionisticReading matrix) :=
  heyting_universal_erasure matrix matrix_supported

theorem heyting_existential_erasure : PNP.StandardRoot.Heyting ⊢
    (∃¹ matrixᴺ) 🡘 ∃¹ intuitionisticReading matrix :=
  PNP.BoundedTranslation.heyting_existential_erasure matrix matrix_supported

/-- Positive double negation for the faithful reading of the new supported
presentation. This is a statement about `matrix`, not an erasure claim for the
original raw formula. -/
theorem faithful_double_negation [Entailment.Consistent Peano] :
    Heyting ⊢ ∼∼(∃¹ intuitionisticReading matrix) := by
  have hn := (PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation matrix).mp
    classical_result.1
  have he : H ⊢ ((∃¹ matrixᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∃¹ intuitionisticReading matrix : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_iff] using
      OpenTheory.ofTheory (T := H) heyting_existential_erasure
  have hn' : H ⊢ ∼∼((∃¹ matrixᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_neg] using
      OpenTheory.ofTheory (T := H) hn
  apply OpenTheory.toTheory (T := H)
  simpa only [LogicalConnective.HomClass.map_neg] using
    Entailment.mdp (Entailment.CNNNN_of_C (Entailment.C_of_E_mp he)) hn'

theorem faithful_existential_unprovable [Entailment.Consistent Peano] :
    Heyting ⊬ ∃¹ intuitionisticReading matrix := by
  intro h
  obtain ⟨w, hw⟩ := (existential_iff_pa_certificate matrix matrix_supported).mp h
  exact classical_result.2 w hw

theorem faithful_stability_unprovable [Entailment.Consistent Peano] :
    Heyting ⊬ (∼∼(∃¹ intuitionisticReading matrix) 🡒
      ∃¹ intuitionisticReading matrix) :=
  PNP.ObjectLogic.not_stable faithful_double_negation faithful_existential_unprovable

/-- Unwrapped stability/certificate characterization with no syntactic premise. -/
theorem stability_iff_conditional_certificate :
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading matrix) 🡒
      ∃¹ intuitionisticReading matrix)) ↔
      ∃ w : Nat, Peano ⊢ ((∃¹ matrix) 🡒 matrix/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  stability_iff_conditional_pa_certificate matrix matrix_supported

/-- The concrete supported certificate satisfies all three faithful-reading
consequences under the same PA consistency assumption as the raw separation. -/
theorem faithful_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ intuitionisticReading matrix)) ∧
    (Heyting ⊬ ∃¹ intuitionisticReading matrix) ∧
    (Heyting ⊬ (∼∼(∃¹ intuitionisticReading matrix) 🡒
      ∃¹ intuitionisticReading matrix)) :=
  ⟨faithful_double_negation, faithful_existential_unprovable,
    faithful_stability_unprovable⟩

end PNP.ArithmeticCertificateNormalForm
