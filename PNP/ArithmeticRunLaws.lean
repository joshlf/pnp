import PNP.ArithmeticExecution

/-!
# Iteration Laws for the Arithmetized Step Iterator (`PNP.ArithmeticRunLaws`)

This module proves basic algebraic laws for `ArithmeticExecution.run` in any
`IΣ₁` model `V` (at arbitrary, possibly nonstandard iteration counts):
peeling a step from the front (`run_succ_front`), splitting an execution into
two consecutive phases (`run_add`), and invariance of fixed points (`run_fixed`),
along with the PA internalization `pa_run_succ_front`.
-/
namespace PNP.ArithmeticRunLaws
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticExecution
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance run_definable : 𝚺ᴬ₁-Function₃[V] (fun t e s => run e s t) := run_defined.to_definable

/-- `𝚺ᴬ₁` graph formula for `run` in its natural argument order `(e, s, t)`
(reordering `runDef`'s `(t, e, s)` parameter order). -/
def runOrderedDef : 𝚺ᴬ₁.Semisentence 4 := runDef.rew (Rew.subst ![#0,#3,#1,#2])
instance run_ordered_defined : 𝚺ᴬ₁-Function₃[V] run via runOrderedDef :=
  .mk fun _ => by simp [runOrderedDef]
instance run_ordered_definable : 𝚺ᴬ₁-Function₃[V] run := run_ordered_defined.to_definable

/-- Peels the first transition from `run e s (t + 1)`, equating it with
`run e (next e s) t` at arbitrary `IΣ₁` model fuel `t`. -/
theorem run_succ_front (e s t : V) : run e s (t+1) = run e (next e s) t := by
  induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using run_succ e s 0
  case succ t ih => simp only [run_succ] at ih ⊢; rw [ih]

/-- Additive splitting of bounded execution: running `n + t` steps equals
running `n` steps and then `t` more steps from the intermediate configuration. -/
theorem run_add (e s n t : V) : run e s (n+t) = run e (run e s n) t := by
  induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ t ih => simp [← add_assoc, ih]

/-- Any fixed point of `next e` remains fixed after arbitrarily many steps `t`. -/
theorem run_fixed (e s t : V) (hs : next e s = s) : run e s t = s := by
  induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ t ih => simp [ih,hs]

/-- PA internalization of `run_succ_front`, complementing `pa_run_equations`
so both front-step and back-step unfoldings are provable in PA. -/
theorem pa_run_succ_front : Peano ⊢
    (“∀ e s t u v, !nextDef u e s → !runDef v t e u → !runDef v (t+1) e s” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_three,
    Matrix.fun_eq_vec_four]
  intro e s t
  exact (run_succ_front e s t).symm.trans (run_succ e s t)

end PNP.ArithmeticRunLaws
