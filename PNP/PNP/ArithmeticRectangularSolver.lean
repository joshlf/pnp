import PNP.ArithmeticRectangularExecution
import PNP.ArithmeticRectangularSupport

/-! The internally collected support and actual rectangular compiler discharge
uniform solver existence for the distinct raw-program diagonal family. -/
namespace PNP.ArithmeticRectangularSolver
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticRectangularRows
open PNP.ArithmeticRectangularResidual PNP.ArithmeticRectangularExecution
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- PA's internally selected finite support feeds the actual compiler; no
external support choice and no machine-existence premise remain. -/
theorem raw_solver_exists [V↓[ℒₒᵣ] ⊧* Peano] (p : V) :
    ∃ e, PNP.ArithmeticRawProgramDiagonal.Certificate p e 1 1 := by
  obtain ⟨H,v,_,_,hequiv⟩ := PNP.ArithmeticRectangularSupport.support_exists p
  refine ⟨compile ⟪p,H⟫ v,?_⟩
  intro x
  have h := evaluate_rectangular ⟪p,H⟫ v x
  have he := hequiv x
  simp only [channels,pi₁_pair] at he
  simpa only [vectorLanguage_eval,←he,PNP.ArithmeticEvaluator.power_one,one_mul] using h

/-- The raw-program family has a linear-clock solver uniformly inside PA. -/
theorem pa_raw_solver_exists : Peano ⊢
    (“∀ p, ∃ e, !PNP.ArithmeticRawProgramDiagonal.certificateDef p e 1 1” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_four] using
    (raw_solver_exists (V := M))

/-- The exact family-solvability contract consumed by the stronger ordinary
language switch, for the distinct raw-program family. -/
theorem pa_raw_family_solvable : Peano ⊢ PNP.ConsistencySwitch.familySolvable
    (PNP.LanguageTransport.familyCertificate PNP.ArithmeticEvaluator.relation
      PNP.ArithmeticRawProgramDiagonal.familyDef) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff,PNP.ConsistencySwitch.familySolvable,
    PNP.LanguageTransport.familyCertificate,Semiformula.eval_substs,Rew.q_subst,
    Function.comp_def,Matrix.fun_eq_vec_two,Matrix.fun_eq_vec_three,one_add_one_eq_two]
  intro p
  obtain ⟨e,he⟩ := raw_solver_exists (V := M) p
  refine ⟨pack e 1 1,?_⟩
  simpa [PNP.ArithmeticRawProgramDiagonal.Certificate] using he

end PNP.ArithmeticRectangularSolver
