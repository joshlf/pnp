import PNP.ArithmeticCoding
import PNP.LanguageTransport

/-! Uniform PA prefix correctness for the actual coded test-word family.
The acceptance-bit predicate remains a formula parameter; no evaluator or
compiler correctness is assumed or inferred from this length argument. -/
namespace PNP.PatternLanguage
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.LanguageTransport

/-- A bit-selected family of words 1^i0^(p+1), expressed using the actual
uniform arithmetic test-word graph. -/
def family (B : ArithmeticSemisentence 2) : ArithmeticSemisentence 2 :=
  “p x. ∃ i < p, !testWordDef.val x i p ∧ !B p i”

/-- No standardness assumption is used: every internally accepted word has
length at least its family parameter in every PA model. -/
theorem family_prefix (B : ArithmeticSemisentence 2) :
    Peano ⊢ prefixCondition (family B) := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, prefixCondition, family, Semiformula.eval_substs,
    Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two]
  intro p x i _ hx _
  subst x
  simpa [testWord_length, add_assoc] using
    (show p ≤ i + p + 1 from by
      have h : p ≤ i + p := le_add_self
      exact h.trans (le_self_add))

/-- For the coded pattern family, both transport premises and the prefix
condition are discharged. Only the three computational PA contracts remain. -/
theorem ordinary_switch [Entailment.Consistent Peano]
    (R : ArithmeticSemisentence 3) (B : ArithmeticSemisentence 2)
    (hbase : Peano ⊢ ∃¹ certificate R emptyLanguage)
    (hfamily : Peano ⊢ PNP.ConsistencySwitch.familySolvable (familyCertificate R (family B)))
    (hdefeat : Peano ⊢ PNP.ConsistencySwitch.familyDefeat (familyCertificate R (family B))) :
    (Peano ⊢ ∃¹ certificate R (boundedSwitched (family B))) ∧
      ∀ w : Nat, Peano ⊬ (certificate R (boundedSwitched (family B)))/[(↑w : ClosedTerm ℒₒᵣ)] :=
  bounded_ordinary_switch R (family B) hbase hfamily hdefeat (family_prefix B)

end PNP.PatternLanguage
