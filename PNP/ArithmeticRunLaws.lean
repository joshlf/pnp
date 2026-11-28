import PNP.ArithmeticExecution

/-! Internal laws for the already represented absorbing target-step iterator.
These identities hold at arbitrary arithmetic-model iteration counts. -/
namespace PNP.ArithmeticRunLaws
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticExecution
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance run_definable : 𝚺ᴬ₁-Function₃[V] (fun t e s => run e s t) := run_defined.to_definable

def runOrderedDef : 𝚺ᴬ₁.Semisentence 4 := runDef.rew (Rew.subst ![#0,#3,#1,#2])
instance run_ordered_defined : 𝚺ᴬ₁-Function₃[V] run via runOrderedDef :=
  .mk fun _ => by simp [runOrderedDef]
instance run_ordered_definable : 𝚺ᴬ₁-Function₃[V] run := run_ordered_defined.to_definable

/-- Consume the first step instead of the last. -/
theorem run_succ_front (e s t : V) : run e s (t+1) = run e (next e s) t := by
  induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using run_succ e s 0
  case succ t ih => simp only [run_succ] at ih ⊢; rw [ih]

/-- Split a bounded execution at an arbitrary internal iteration count. -/
theorem run_add (e s n t : V) : run e s (n+t) = run e (run e s n) t := by
  induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ t ih => simp [← add_assoc, ih]

/-- Fixed configurations stay fixed at every model fuel. -/
theorem run_fixed (e s t : V) (hs : next e s = s) : run e s t = s := by
  induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ t ih => simp [ih,hs]

/-- Both useful iteration orientations are available as actual PA equations. -/
theorem pa_run_succ_front : Peano ⊢
    (“∀ e s t u v, !nextDef u e s → !runDef v t e u → !runDef v (t+1) e s” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_three,
    Matrix.fun_eq_vec_four]
  intro e s t
  exact (run_succ_front e s t).symm.trans (run_succ e s t)

end PNP.ArithmeticRunLaws
