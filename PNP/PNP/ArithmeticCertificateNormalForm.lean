import PNP.ArithmeticSquareConsequences
import PNP.BoundedTranslation
import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex

/-!
# Supported `Π₁` Normal Form and Faithful-Reading Obstructions (`PNP.ArithmeticCertificateNormalForm`)

This module constructs a PA-equivalent `Π₁` presentation (`matrix = ∀¹
boundedMatrix`) of the concrete consistency-switch certificate
`PNP.ArithmeticSquareConsequences.matrix` whose body `boundedMatrix` falls
strictly inside the bounded NNF grammar (`BoundedTranslation.Bounded`) required
for double-negation erasure in Heyting arithmetic:

1. Positive and negative `Σ₁` encodings of evaluator failure (`failureDef`),
   diagonal family membership (`familyPositive`, `familyNegative`), and the
   switched language (`languagePositive`, `languageNegative`) assemble a `𝚷ᴬ₁`
   formula `certificatePi` provably equivalent in PA to
   `ArithmeticSquareConsequences.matrix` (`pa_certificatePi_equivalence`).
2. Foundation's `ISigma1.exists_matrix_provable_pi` normalizes `certificatePi`
   into `∀¹ boundedMatrix` with `Bounded boundedMatrix` (`exists_bounded_matrix`,
   `matrix_supported`), preserving the candidate parameter `w` verbatim.
3. Because `matrix` is `PrenexBounded`, `BoundedTranslation` yields Heyting
   erasure (`heyting_matrix_erasure`, `heyting_existential_erasure`), which
   transfers all three faithful-reading consequences (`faithful_consequences`:
   `Heyting ⊢ ∼∼∃¹ matrix`, `Heyting ⊬ ∃¹ matrix`, and unprovability of
   double-negation stability) under PA consistency, plus the exact
   conditional-certificate equivalence `stability_iff_conditional_certificate`.

**Scope boundary:** The erasure and positive double-negation results apply to
the normalized `Π₁` presentation `matrix`, not to the unnormalized syntactic
formula `ArithmeticSquareConsequences.matrix`.
-/
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace PNP.ArithmeticCertificateNormalForm
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator
open PNP.BoundedTranslation PNP.StandardRoot PNP.LJPropositional PNP.TranslationErasure

/-- Converts Foundation's bounded-formula closure `ℬ[<, ℒₒᵣ].Closure A` into
the syntactic `BoundedTranslation.Bounded A` predicate used by erasure.
Positivity of each bounding term guarantees the newly bound variable does not
occur in the bound. -/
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

/-- Positive `𝚺ᴬ₁` encoding of `¬relation(w, x, b)`, obtained by evaluating the
total `evaluateDef` graph and testing `¬(b < 2) ∨ z ≠ b + 1`. Timeout/failure
tag `z = 0` satisfies this formula for both `b = 0` and `b = 1`. -/
def failureDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w x b. ∃ e t z, !programDef.val e w ∧ !clockDef.val t w x ∧
    !evaluateDef.val z e x t ∧ (¬b<2 ∨ ¬z=b+1)”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Semantic evaluation of `failureDef`: holds iff `relation` does not hold at
`(w, x, b)`. -/
@[simp] theorem failureDef_eval (w x b : V) :
    failureDef.val.Evalb ![w,x,b] ↔ ¬relation.Evalb ![w,x,b] := by
  simp [failureDef, relation_eval, not_and_or, ← not_lt, or_iff_not_imp_left]

/-- Semantic evaluation of `relationDef` restated in this module's simp set. -/
@[simp] theorem successDef_eval (w x b : V) :
    relationDef.val.Evalb ![w,x,b] ↔
      b < 2 ∧ evaluate (program w) x (clock w x) = b+1 :=
  relation_eval w x b

/-- Positive `𝚺ᴬ₁` definition of membership in `DiagonalReduction.diagonalFamily
relation` at channel bound `p`. -/
def familyPositive : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p x. ∃ i < p, !testWordDef.val x i p ∧ !failureDef.val i x 1”

/-- Positive `𝚺ᴬ₁` definition of non-membership in `diagonalFamily relation`
at channel bound `p` (using a bounded universal quantifier over `i < p`, which
the prenex normalizer handles via `IΣ₁` collection). -/
def familyNegative : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p x. ∀ i < p, ∃ t, !testWordDef.val t i p ∧ (¬x=t ∨ !relationDef.val i t 1)”

/-- `familyPositive` agrees semantically with `DiagonalReduction.diagonalFamily
relation` in every `IΣ₁` model. -/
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

/-- `familyNegative` agrees semantically with the negation of
`DiagonalReduction.diagonalFamily relation` in every `IΣ₁` model. -/
@[simp] theorem familyNegative_eval (p x : V) :
    familyNegative.val.Evalb ![p,x] ↔
      ¬(PNP.DiagonalReduction.diagonalFamily relation).Evalb ![p,x] := by
  rw [← familyPositive_eval]
  simp [familyNegative, familyPositive, not_exists, not_and, or_iff_not_imp_left]
  constructor <;> intro h i hi he <;> simpa [he] using h i hi he

/-- Positive `𝚺ᴬ₁` definition of membership in the length-bounded switched
language `boundedSwitched (diagonalFamily relation)`. -/
noncomputable def languagePositive : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∃ p <⁺ n,
    !PNP.FiniteObstruction.leastProof.sigma p ∧ !familyPositive.val p x”

/-- Positive `𝚺ᴬ₁` definition of non-membership in the length-bounded switched
language `boundedSwitched (diagonalFamily relation)`. -/
noncomputable def languageNegative : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∀ p <⁺ n,
    (¬!PNP.FiniteObstruction.leastProof.pi p ∨ !familyNegative.val p x)”

/-- `languagePositive` agrees semantically with `boundedSwitched (diagonalFamily
relation)` in every `IΣ₁` model. -/
@[simp] theorem languagePositive_eval (x : V) :
    languagePositive.val.Evalb ![x] ↔
      (PNP.LanguageTransport.boundedSwitched
        (PNP.DiagonalReduction.diagonalFamily relation)).Evalb ![x] := by
  simp [languagePositive, PNP.LanguageTransport.boundedSwitched,
    Semiformula.eval_substs, Matrix.fun_eq_vec_two]

/-- `languageNegative` agrees semantically with the negation of
`boundedSwitched (diagonalFamily relation)` in every `IΣ₁` model. -/
@[simp] theorem languageNegative_eval (x : V) :
    languageNegative.val.Evalb ![x] ↔
      ¬(PNP.LanguageTransport.boundedSwitched
        (PNP.DiagonalReduction.diagonalFamily relation)).Evalb ![x] := by
  rw [← languagePositive_eval]
  simp [languageNegative, languagePositive, PNP.FiniteObstruction.leastProof,
    not_exists, not_and, or_iff_not_imp_left, Semiformula.eval_substs,
    Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_two]

/-- `𝚷ᴬ₁` presentation of the candidate certificate predicate, obtained by
writing both sides of the decision equivalence as disjunctions of negated `Σ₁`
formulas (`languagePositive`, `languageNegative`, `failureDef`). -/
noncomputable def certificatePi : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “w. ∀ x, (¬!languagePositive.val x ∨ ¬!failureDef.val w x 1) ∧
    (¬!languageNegative.val x ∨ ¬!failureDef.val w x 0)”

/-- PA proves uniform equivalence between `ArithmeticSquareConsequences.matrix`
and `certificatePi`, preserving the candidate parameter `w` verbatim. -/
theorem pa_certificatePi_equivalence : Peano ⊢
    ∀¹ (PNP.ArithmeticSquareConsequences.matrix 🡘 certificatePi.val) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, certificatePi, PNP.ArithmeticSquareConsequences.matrix,
    PNP.LanguageTransport.certificate, Semiformula.eval_substs,
    Matrix.constant_eq_singleton, Matrix.fun_eq_vec_three]
  simp [Semiformula.Evalb, or_iff_not_imp_left, not_not]

/-- Existence of a syntactically `Bounded` two-variable matrix `A` whose
universal closure `∀¹ A` is provably equivalent in PA to
`ArithmeticSquareConsequences.matrix`, constructed via Foundation's `IΣ₁`
witness-collection prenex normalizer `exists_matrix_provable_pi`. -/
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

/-- The chosen bounded two-variable matrix from `exists_bounded_matrix` (first
parameter: universal witness; second parameter: candidate `w`). -/
noncomputable def boundedMatrix : ArithmeticSemisentence 2 :=
  Classical.choose exists_bounded_matrix

/-- The normalized `Π₁` certificate formula `∀¹ boundedMatrix` on candidate
parameter `w`. -/
noncomputable def matrix : ArithmeticSemisentence 1 := ∀¹ boundedMatrix

/-- `boundedMatrix` satisfies the syntactic `Bounded` grammar. -/
theorem boundedMatrix_supported : Bounded boundedMatrix :=
  (Classical.choose_spec exists_bounded_matrix).1

/-- `matrix` lies in the `PrenexBounded` fragment supported by
`BoundedTranslation`. -/
theorem matrix_supported : PrenexBounded matrix :=
  .universal (.matrix boundedMatrix_supported)

/-- PA proves uniform equivalence between the original certificate
`ArithmeticSquareConsequences.matrix` and its normalized `Π₁` presentation
`matrix`. -/
theorem pa_matrix_equivalence : Peano ⊢
    ∀¹ (PNP.ArithmeticSquareConsequences.matrix 🡘 matrix) :=
  (Classical.choose_spec exists_bounded_matrix).2

/-- PA proves equivalence of the existentially quantified certificates. -/
theorem pa_existential_equivalence : Peano ⊢
    (∃¹ PNP.ArithmeticSquareConsequences.matrix) 🡘 ∃¹ matrix := by
  apply complete.{0} Peano _
  intro M _ _
  have he := Theory.Proof.sound pa_matrix_equivalence
    (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at he ⊢
  exact exists_congr he

/-- PA proves equivalence at every standard numeral candidate `w : Nat`. -/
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

/-- Classical separation transferred to the normalized `Π₁` certificate
`matrix` under PA consistency: PA proves `∃¹ matrix` yet proves no standard
numeral instance `matrix/[↑w]`. -/
theorem classical_result [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ matrix) ∧
      ∀ w : Nat, Peano ⊬ matrix/[(↑w : ClosedTerm ℒₒᵣ)] := by
  refine ⟨(Entailment.iff_of_E pa_existential_equivalence).mp
    PNP.ArithmeticSquareConsequences.classical_result.1, ?_⟩
  intro w h
  exact PNP.ArithmeticSquareConsequences.classical_result.2 w
    ((Entailment.iff_of_E (pa_instance_equivalence w)).mpr h)

/-- Heyting arithmetic proves universal equivalence between the negative
translation `matrixᴺ` and the faithful intuitionistic reading
`intuitionisticReading matrix`, discharging the `PrenexBounded` hypothesis of
`BoundedTranslation`. -/
theorem heyting_matrix_erasure : PNP.StandardRoot.Heyting ⊢
    ∀¹ (matrixᴺ 🡘 intuitionisticReading matrix) :=
  heyting_universal_erasure matrix matrix_supported

/-- Heyting arithmetic proves equivalence of the existential negative
translation `∃¹ matrixᴺ` and the faithful existential
`∃¹ intuitionisticReading matrix`. -/
theorem heyting_existential_erasure : PNP.StandardRoot.Heyting ⊢
    (∃¹ matrixᴺ) 🡘 ∃¹ intuitionisticReading matrix :=
  PNP.BoundedTranslation.heyting_existential_erasure matrix matrix_supported

/-- Under PA consistency, Heyting arithmetic proves the double-negated
faithful existential `∼∼(∃¹ intuitionisticReading matrix)`. This holds for the
normalized `Π₁` presentation `matrix`, not as an erasure claim for the raw
unnormalized formula. -/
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

/-- Under PA consistency, Heyting arithmetic cannot prove the faithful
existential `∃¹ intuitionisticReading matrix`. -/
theorem faithful_existential_unprovable [Entailment.Consistent Peano] :
    Heyting ⊬ ∃¹ intuitionisticReading matrix := by
  intro h
  obtain ⟨w, hw⟩ := (existential_iff_pa_certificate matrix matrix_supported).mp h
  exact classical_result.2 w hw

/-- Under PA consistency, Heyting arithmetic cannot prove double-negation
stability for `∃¹ intuitionisticReading matrix`. -/
theorem faithful_stability_unprovable [Entailment.Consistent Peano] :
    Heyting ⊬ (∼∼(∃¹ intuitionisticReading matrix) 🡒
      ∃¹ intuitionisticReading matrix) :=
  PNP.ObjectLogic.not_stable faithful_double_negation faithful_existential_unprovable

/-- Exact characterization of Heyting stability for `matrix` in terms of a
conditional PA numeral certificate, with the `PrenexBounded` side condition
already discharged. -/
theorem stability_iff_conditional_certificate :
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading matrix) 🡒
      ∃¹ intuitionisticReading matrix)) ↔
      ∃ w : Nat, Peano ⊢ ((∃¹ matrix) 🡒 matrix/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  stability_iff_conditional_pa_certificate matrix matrix_supported

/-- Bundled statement of all three faithful-reading Heyting consequences for
the normalized `Π₁` certificate `matrix` under PA consistency. -/
theorem faithful_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ intuitionisticReading matrix)) ∧
    (Heyting ⊬ ∃¹ intuitionisticReading matrix) ∧
    (Heyting ⊬ (∼∼(∃¹ intuitionisticReading matrix) 🡒
      ∃¹ intuitionisticReading matrix)) :=
  ⟨faithful_double_negation, faithful_existential_unprovable,
    faithful_stability_unprovable⟩

end PNP.ArithmeticCertificateNormalForm
