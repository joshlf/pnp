import PNP.PatternLanguage

/-! The ordinary diagonal argument in Peano Arithmetic uses only mutually
exclusive successful answers (`exclusive R`) and uniform test-word
totality/functionality/injectivity. No internal diagonal-vector algorithm or
evaluator totality is assumed. -/
set_option maxHeartbeats 1200000
namespace PNP.DiagonalReduction
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.LanguageTransport PNP.PatternLanguage

/-- Exclusivity of successful outputs: candidate `w` cannot return both `0`
(false) and `1` (true) on the same input `x`. -/
def exclusive (R : ArithmeticSemisentence 3) : ArithmeticSentence :=
  “∀ w, ∀ x, ¬(!R w x 0 ∧ !R w x 1)”

/-- The diagonal bit for index `i` at parameter `p` is true unless candidate `i`
successfully outputs `1` on the test word for `(i, p)`. A timeout or missing
answer therefore falls on the true side. -/
def diagonalBit (R : ArithmeticSemisentence 3) : ArithmeticSemisentence 2 :=
  “p i. ∀ x, !testWordDef.val x i p → ¬!R i x 1”

/-- The coded-pattern family determined by `diagonalBit R`, pairing each
parameter `p` with the finite language of test words below `p` whose diagonal
bit holds. -/
def diagonalFamily (R : ArithmeticSemisentence 3) : ArithmeticSemisentence 2 :=
  family (diagonalBit R)

/-- Exact membership at the distinguished test word `t` for `(i, p)` with
`i < p`, proved uniformly across all parameters of every PA model. -/
theorem test_membership (R : ArithmeticSemisentence 3) :
    Peano ⊢ (“∀ p, ∀ i, ∀ t, i < p → !testWordDef.val t i p →
      (!(diagonalFamily R) p t ↔ ¬!R i t 1)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, diagonalFamily, family, diagonalBit, Semiformula.eval_substs,
    Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two]
  intro p i hi
  constructor
  · rintro ⟨j, _, he, hn⟩
    have hij : i = j := testWord_injective p he
    simpa [hij] using hn
  · intro hn
    exact ⟨i, hi, rfl, hn⟩

/-- Every parameter `p` of `diagonalFamily R` defeats each candidate `i < p`,
using only the PA theorem `hexclusive` that `R` never outputs both `0` and `1`. -/
theorem family_defeat (R : ArithmeticSemisentence 3)
    (hexclusive : Peano ⊢ exclusive R) :
    Peano ⊢ PNP.ConsistencySwitch.familyDefeat
      (familyCertificate R (diagonalFamily R)) := by
  apply complete.{0} Peano _
  intro V _ _
  have hx := Theory.Proof.sound hexclusive (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  have hm := Theory.Proof.sound (test_membership R) (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, exclusive, PNP.ConsistencySwitch.familyDefeat,
    familyCertificate, Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
    Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two] at hx hm ⊢
  intro p i hip
  let t : V := testWord i p
  have he : (diagonalFamily R).Evalb ![p,t] ↔ ¬R.Evalb ![i,t,1] := hm p i hip
  refine ⟨t, ?_⟩
  by_cases h : R.Evalb ![i,t,1]
  · refine Or.inr ⟨fun hg => he.mp hg h, ?_⟩
    intro hf
    rcases hx i t with hn | hn
    · exact hn hf
    · exact hn h
  · exact Or.inl ⟨he.mpr h, h⟩

/-- At parameter `0`, the pattern family `family B` is uniformly empty for every
bit formula `B`. -/
theorem family_zero (B : ArithmeticSemisentence 2) :
    Peano ⊢ (“∀ x, ¬!(family B) 0 x” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, family, Semiformula.eval_substs,
    Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two]

/-- Baseline solvability of `emptyLanguage` follows from family solvability at
parameter `0` (via `family_zero`), requiring no additional computational premise. -/
theorem baseline_from_family (R : ArithmeticSemisentence 3) (B : ArithmeticSemisentence 2)
    (hfamily : Peano ⊢ PNP.ConsistencySwitch.familySolvable (familyCertificate R (family B))) :
    Peano ⊢ ∃¹ certificate R emptyLanguage := by
  apply complete.{0} Peano _
  intro V _ _
  have hf := Theory.Proof.sound hfamily (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  have hz := Theory.Proof.sound (family_zero B) (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, PNP.ConsistencySwitch.familySolvable, familyCertificate,
    certificate, emptyLanguage, Semiformula.eval_substs, Rew.q_subst,
    Function.comp_def, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two] at hf hz ⊢
  obtain ⟨w, hw⟩ := hf 0
  exact ⟨w, fun x => (hw x).2 (hz x)⟩

/-- The coded-pattern consistency switch reduces to two PA provability premises:
uniform solvability of `diagonalFamily R` (`hfamily`) and output exclusivity
(`hexclusive`). Given both and consistency of `Peano`, PA proves existence of a
solver for `boundedSwitched (diagonalFamily R)` while proving no concrete numeral
`w` certifies it. -/
theorem ordinary_switch [Entailment.Consistent Peano]
    (R : ArithmeticSemisentence 3)
    (hfamily : Peano ⊢ PNP.ConsistencySwitch.familySolvable
      (familyCertificate R (diagonalFamily R)))
    (hexclusive : Peano ⊢ exclusive R) :
    (Peano ⊢ ∃¹ certificate R (boundedSwitched (diagonalFamily R))) ∧
      ∀ w : Nat, Peano ⊬ (certificate R (boundedSwitched (diagonalFamily R)))/[(↑w : ClosedTerm ℒₒᵣ)] :=
  PatternLanguage.ordinary_switch R (diagonalBit R)
    (baseline_from_family R (diagonalBit R) hfamily) hfamily (family_defeat R hexclusive)

end PNP.DiagonalReduction
