import PNP.DiagonalReduction
import PNP.FiniteComprehension

/-! Full PA finite comprehension supplies a suitable vector for every fixed
bit formula. The external diagonal-vector algorithm is not a proof premise.
The uniform internal machine-table solver remains an explicit obligation. -/
namespace PNP.ComprehensionReduction
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.LanguageTransport PNP.PatternLanguage
open PNP.FiniteComprehension

/-- The arithmetic pattern language selected by an internal bit vector. -/
def vectorLanguage : ArithmeticSemisentence 3 :=
  “p v x. ∃ i < p, !testWordDef.val x i p ∧ !znthDef.val 1 v i”

/-- Required uniform table-machine contract, with an explicitly packed linear
clock. This is not assumed to follow from the external standard compiler. -/
def uniformTables (R : ArithmeticSemisentence 3) : ArithmeticSentence :=
  “∀ p v, !bitVectorDef.val v p → ∃ e w, !packDef.val w e 1 1 ∧
    ∀ x, ((!vectorLanguage p v x → !R w x 1) ∧
      (¬!vectorLanguage p v x → !R w x 0))”

/-- PA constructs the required acceptance vector without evaluating the
particular external diagonal-vector algorithm. -/
theorem family_from_tables (R : ArithmeticSemisentence 3) (B : ArithmeticSemisentence 2)
    (htables : Peano ⊢ uniformTables R) :
    Peano ⊢ PNP.ConsistencySwitch.familySolvable (familyCertificate R (family B)) := by
  apply complete.{0} Peano _
  intro V _ _
  have ht := Theory.Proof.sound htables (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, uniformTables, vectorLanguage, Semiformula.eval_substs,
    Function.comp_def, Matrix.fun_eq_vec_four,
    Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two] at ht
  simp [models_iff, PNP.ConsistencySwitch.familySolvable, familyCertificate, family,
    Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
    Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two]
  intro p
  obtain ⟨v, hv, hbits⟩ := finite_comprehension (V := V) B p p
  obtain ⟨e, hw⟩ := ht p v hv
  refine ⟨pack e 1 1, ?_⟩
  intro x
  constructor
  · intro i hi hx hb
    exact (hw x).1 i hi hx ((hbits i hi).mpr hb).symm
  · intro hn
    apply (hw x).2
    intro i hi hx hb
    exact hn i hi hx ((hbits i hi).mp hb.symm)

/-- For the selected diagonal predicate, only successful-output exclusivity
and the uniform coded-vector solver contract remain. -/
theorem ordinary_switch [Entailment.Consistent Peano]
    (R : ArithmeticSemisentence 3)
    (htables : Peano ⊢ uniformTables R)
    (hexclusive : Peano ⊢ PNP.DiagonalReduction.exclusive R) :
    (Peano ⊢ ∃¹ certificate R (boundedSwitched (PNP.DiagonalReduction.diagonalFamily R))) ∧
      ∀ w : Nat, Peano ⊬
        (certificate R (boundedSwitched (PNP.DiagonalReduction.diagonalFamily R)))/[(↑w : ClosedTerm ℒₒᵣ)] :=
  PNP.DiagonalReduction.ordinary_switch R
    (family_from_tables R (PNP.DiagonalReduction.diagonalBit R) htables) hexclusive

end PNP.ComprehensionReduction
