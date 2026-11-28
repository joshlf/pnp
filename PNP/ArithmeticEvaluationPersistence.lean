import PNP.ArithmeticEvaluator
import PNP.ArithmeticRunLaws

/-!
# Successful-Evaluation Persistence and Output Uniqueness (`PNP.ArithmeticEvaluationPersistence`)

This module proves that once `evaluate e x s` observes a successful Boolean
halting tag (`1` or `2`, i.e., `≠ 0`), the configuration is a fixed point of
`next e`, so the same output persists for every larger budget `t ≥ s` across
arbitrary `IΣ₁` models (including nonstandard programs, inputs, and fuel). As a
corollary, any two successful evaluations of the same program and input at
unrelated budgets agree on their output bit, both semantically and as uniform
PA theorems (`pa_evaluate_persistence`, `pa_successful_output_unique`).

**Scope boundary:** Persistence holds only for successful tags (`1` and `2`);
timeout/failure tag `0` need not persist as the step budget increases.
-/
namespace PNP.ArithmeticEvaluationPersistence
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticExecution PNP.ArithmeticEvaluator PNP.ArithmeticRunLaws
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Any configuration with a non-zero observation (`observe e s ≠ 0`) sits at
an explicit halt instruction (`op = 0`) and is therefore a fixed point of
`next e`, even if its ignored next-label field is out of range. -/
theorem next_of_observe_ne_zero (e s : V) (h : observe e s ≠ 0) : next e s = s := by
  have hs : PNP.ArithmeticMachine.instruction e (label s) (head s) ≠ 0 ∧
      sndIdx (PNP.ArithmeticMachine.instruction e (label s) (head s)) = 0 ∧
      (head s = 1 ∨ head s = 2) := by
    by_contra hn
    exact h (by simp [observe,hn])
  have hop : π₂ (PNP.ArithmeticMachine.instruction e (label s) (head s)-1) = 0 := by
    simpa [sndIdx] using hs.2.1
  simp [next,hs.1,hop,action]

/-- A successful observation at budget `s` persists unchanged after any
additional internal step count `u`. -/
theorem evaluate_add (e x s u : V) (h : evaluate e x s ≠ 0) :
    evaluate e x (s+u) = evaluate e x s := by
  unfold evaluate at *
  rw [run_add,run_fixed _ _ _ (next_of_observe_ne_zero _ _ h)]

/-- Budget monotonicity for successful evaluations: if `s ≤ t` and
`evaluate e x s ≠ 0`, then `evaluate e x t = evaluate e x s`. Timeout tag `0`
is excluded because extra fuel can allow a running computation to halt. -/
theorem evaluate_mono {e x s t : V} (hst : s≤t) (h : evaluate e x s ≠ 0) :
    evaluate e x t = evaluate e x s := by
  obtain ⟨u,rfl⟩ := le_iff_exists_add.mp hst
  exact evaluate_add e x s u h

/-- Any two successful evaluations of the same program `e` on input `x` at
arbitrary budgets `s` and `t` return the same output tag. -/
theorem output_unique {e x s t : V} (hs : evaluate e x s ≠ 0)
    (ht : evaluate e x t ≠ 0) : evaluate e x s = evaluate e x t := by
  rcases le_total s t with h | h
  · exact (evaluate_mono h hs).symm
  · exact evaluate_mono h ht

/-- Bit-level corollary of `output_unique`: if `evaluate e x s = a + 1` and
`evaluate e x t = b + 1`, then `a = b`. -/
theorem successful_bits_unique {e x s t a b : V}
    (ha : evaluate e x s=a+1) (hb : evaluate e x t=b+1) : a=b := by
  have hs : evaluate e x s ≠ 0 := by rw [ha]; simp
  have ht : evaluate e x t ≠ 0 := by rw [hb]; simp
  exact add_right_cancel (ha.symm.trans ((output_unique hs ht).trans hb))

/-- Uniform PA theorem stating budget persistence for successful tags
(`1 ≤ z < 3`): all five variables range over arbitrary model elements. -/
theorem pa_evaluate_persistence : Peano ⊢
    (“∀ e x s t z, s≤t → !evaluateDef z e x s → 1≤z → z<3 →
      !evaluateDef z e x t” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_four]
  intro e x s t hst hpos _
  have hn : evaluate e x s ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) hpos)
  exact (evaluate_mono hst hn).symm

/-- Uniform PA theorem stating that successful Boolean answer bits (`a, b < 2`)
for the same program and input are unique across arbitrary budgets `s` and `t`. -/
theorem pa_successful_output_unique : Peano ⊢
    (“∀ e x s t a b, !evaluateDef (a+1) e x s →
      !evaluateDef (b+1) e x t → a<2 → b<2 → a=b” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_four]
  intro e x s t a b ha hb _ _
  exact successful_bits_unique ha.symm hb.symm

end PNP.ArithmeticEvaluationPersistence
