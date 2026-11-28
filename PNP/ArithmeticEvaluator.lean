import PNP.ArithmeticInput
import PNP.ArithmeticExecution
import PNP.ArithmeticPower
import PNP.DiagonalReduction

/-!
# Arithmetized Bounded Evaluator and Diagonal Answer Relation (`PNP.ArithmeticEvaluator`)

This module assembles the `IΣ₁`-definable bounded evaluator (`evaluate`) and
successful-answer relation (`relation`, denoting `R(w, x, b)`) for the
unchanged numerical candidate enumeration of clocked binary machines:

- `init x` constructs the starting machine configuration (state `0`, empty left
  tape, first tape symbol of `input x` under the head, remaining symbols on the
  right tape).
- `evaluate e x t` runs program code `e` from `init x` for `t` absorbing steps
  and reads the resulting output tag via `observe`: `0` for non-halting /
  timeout / failure, `1` for halting with `false`, and `2` for halting with
  `true`.
- `relation` (`R(w, x, b)`) holds iff `b < 2` and `evaluate (program w) x
  (clock w x) = b + 1`. Because `evaluate` is single-valued in every `IΣ₁`
  model, `pa_exclusive` proves `DiagonalReduction.exclusive relation` in PA,
  immediately yielding `pa_family_defeat`.

**Scope boundary:** This module establishes evaluator contracts, normalization
idempotence, and exclusivity for the abstract diagonal reduction. No uniform
square-program or rectangular-program execution theorem is assumed or proved
here.
-/
namespace PNP.ArithmeticEvaluator
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticInput PNP.ArithmeticExecution

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Initial machine configuration for input code `x`: state label `0`, empty
left tape `0`, head symbol `fstIdx (input x)` (`0` when empty), and right tape
`sndIdx (input x)`. -/
noncomputable def init (x : V) : V := state 0 0 (fstIdx (input x)) (sndIdx (input x))

/-- `𝚺ᴬ₁` graph formula defining `s = init x`. -/
def initDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “s x. ∃ v h r, !inputDef v x ∧ !fstIdxDef h v ∧ !sndIdxDef r v ∧ !stateDef s 0 0 h r”

/-- Semantic evaluation of `initDef` in any `IΣ₁` model. -/
@[simp] theorem initDef_eval (s x : V) : initDef.val.Evalb ![s,x] ↔ s = init x := by
  simp [initDef, init]

instance init_defined : 𝚺ᴬ₁-Function₁[V] init via initDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_two v]
  exact initDef_eval _ _
instance init_definable : 𝚺ᴬ₁-Function₁[V] init := init_defined.to_definable

/-- The initial state label is `0`. -/
@[simp] theorem init_label (x : V) : label (init x) = 0 := by simp [init]

/-- The initial left tape is empty (`0`). -/
@[simp] theorem init_left (x : V) : leftTape (init x) = 0 := by simp [init]

/-- The initial head symbol is the first entry of `input x` (or `0` if empty). -/
@[simp] theorem init_head (x : V) : head (init x) = fstIdx (input x) := by simp [init]

/-- The initial right tape is the tail of `input x`. -/
@[simp] theorem init_right (x : V) : rightTape (init x) = sndIdx (input x) := by simp [init]

/-- Evaluates program code `e` on input code `x` for `t` absorbing steps and
returns the observed output tag (`0`, `1`, or `2`). An explicit halt instruction
is recognized directly by `observe` without requiring an extra active step. -/
noncomputable def evaluate (e x t : V) : V := observe e (run e (init x) t)

/-- `𝚺ᴬ₁` graph formula defining `z = evaluate e x t`. -/
def evaluateDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z e x t. ∃ s u, !initDef s x ∧ !runDef u t e s ∧ !observeDef z e u”

/-- Semantic evaluation of `evaluateDef` in any `IΣ₁` model. -/
@[simp] theorem evaluateDef_eval (z e x t : V) :
    evaluateDef.val.Evalb ![z,e,x,t] ↔ z = evaluate e x t := by
  simp [evaluateDef, evaluate]

instance evaluate_defined : 𝚺ᴬ₁-Function₃[V] evaluate via evaluateDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_four v]
  exact evaluateDef_eval _ _ _ _
instance evaluate_definable : 𝚺ᴬ₁-Function₃[V] evaluate := evaluate_defined.to_definable

/-- Zero-fuel evaluation observes the initial configuration directly. -/
@[simp] theorem evaluate_zero (e x : V) : evaluate e x 0 = observe e (init x) := by
  simp [evaluate]

/-- Evaluation at fuel `t + 1` observes one additional `next` transition after
`t` steps from `init x`. -/
theorem evaluate_succ (e x t : V) :
    evaluate e x (t+1) = observe e (next e (run e (init x) t)) := by simp [evaluate]

/-- Every output of `evaluate e x t` is one of the three tags `0`, `1`, `2`. -/
theorem evaluate_range (e x t : V) :
    evaluate e x t = 0 ∨ evaluate e x t = 1 ∨ evaluate e x t = 2 :=
  observe_range _ _

/-- Every output of `evaluate e x t` is strictly less than `3`. -/
theorem evaluate_lt_three (e x t : V) : evaluate e x t < 3 := by
  rcases evaluate_range e x t with h | h | h <;> rw [h] <;> norm_num

/-- PA proves that `initDef` is total and single-valued on all model inputs,
not only standard numerals. -/
theorem pa_init_total_functional : Peano ⊢ (“∀ x, ∃ s, !initDef.val s x ∧
    ∀ u, !initDef.val u x → u=s” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_two]

/-- PA proves that `evaluateDef` is total, single-valued, and bounded by `< 3`
for all model programs, inputs, and fuel bounds. -/
theorem pa_evaluate_contract : Peano ⊢ (“∀ e x t, ∃ z, !evaluateDef.val z e x t ∧
    z<3 ∧ ∀ u, !evaluateDef.val u e x t → u=z” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_four,
    numeral_eq_natCast] using (evaluate_lt_three (V := M))

/-- PA proves the zero-fuel and successor equations for `evaluateDef` in terms
of the concrete configuration and step graphs (`initDef`, `runDef`, `nextDef`,
`observeDef`). The successor clause passes through the full intermediate
configuration `u`, not merely the observed output tag. -/
theorem pa_evaluate_recurrence : Peano ⊢ (“
    (∀ e x s z, !initDef.val s x → !observeDef.val z e s → !evaluateDef.val z e x 0) ∧
    (∀ e x t s u v z, !initDef.val s x → !runDef.val u t e s →
      !nextDef.val v e u → !observeDef.val z e v → !evaluateDef.val z e x (t+1))” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, Semiformula.eval_substs, Function.comp_def,
    Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four, evaluate]
  rintro e x t s u v z rfl rfl rfl rfl
  rfl

/-- `𝚺ᴬ₁` formula for the clocked successful-answer relation `R(w, x, b)`:
`b < 2` and running `program w` on `x` for `clock w x` steps produces tag
`b + 1`. Failure/timeout tag `0` satisfies neither `b = 0` nor `b = 1`. -/
def relationDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w x b. b<2 ∧ ∃ e t, !programDef.val e w ∧ !clockDef.val t w x ∧
    !evaluateDef.val (b+1) e x t”

/-- Underlying first-order `ArithmeticSemisentence 3` of `relationDef`. -/
def relation : ArithmeticSemisentence 3 := relationDef.val

/-- Semantic evaluation of `relation` in any `IΣ₁` model. -/
@[simp] theorem relation_eval (w x b : V) : relation.Evalb ![w,x,b] ↔
    b < 2 ∧ evaluate (program w) x (clock w x) = b+1 := by
  simp [relation, relationDef, eq_comm]

/-- Single-valuedness of `evaluate` makes the answers `0` (`false`) and `1`
(`true`) mutually exclusive in every `IΣ₁` model, including for nonstandard
candidates, inputs, and clock exponents. -/
theorem relation_exclusive (w x : V) :
    ¬(relation.Evalb ![w,x,0] ∧ relation.Evalb ![w,x,1]) := by
  rintro ⟨hzero, hone⟩
  have h0 := (relation_eval w x 0).mp hzero |>.2
  have h1 := (relation_eval w x 1).mp hone |>.2
  have he : (0 : V) = 1 := add_right_cancel (h0.symm.trans h1)
  exact zero_ne_one he

/-- PA proves `DiagonalReduction.exclusive relation`: no candidate `w` and
input `x` can simultaneously satisfy both Boolean answers `0` and `1`. -/
theorem pa_exclusive : Peano ⊢ PNP.DiagonalReduction.exclusive relation := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, PNP.DiagonalReduction.exclusive, Semiformula.eval_substs,
    Matrix.fun_eq_vec_three]
  intro w x
  have h := relation_exclusive (V := M) w x
  simp only [relation_eval] at h
  norm_num at *
  tauto

/-- Normalization is idempotent on `input`: normalizing `x` again leaves the
converted tape vector unchanged (asserting no preprocessing cost). -/
@[simp] theorem input_norm (x : V) : input (WordNormalization.norm x) = input x := by
  simp [input, WordNormalization.length]

/-- Normalization is idempotent on `init`. -/
@[simp] theorem init_norm (x : V) : init (WordNormalization.norm x) = init x := by
  simp [init]

/-- Normalization is idempotent on `evaluate`. -/
@[simp] theorem evaluate_norm (e x t : V) :
    evaluate e (WordNormalization.norm x) t = evaluate e x t := by simp [evaluate]

/-- Normalization is idempotent on `clock`. -/
@[simp] theorem clock_norm (w x : V) : clock w (WordNormalization.norm x) = clock w x := by
  simp [clock, WordNormalization.length]

/-- The clocked answer relation `relation` is invariant under word
normalization in its input argument. -/
theorem relation_norm (w x b : V) :
    relation.Evalb ![w,WordNormalization.norm x,b] ↔ relation.Evalb ![w,x,b] := by simp

/-- Instantiates the abstract `DiagonalReduction.family_defeat` theorem for the
concrete arithmetized machine evaluator `relation`, discharging its exclusivity
hypothesis via `pa_exclusive`. -/
theorem pa_family_defeat : Peano ⊢ PNP.ConsistencySwitch.familyDefeat
    (PNP.LanguageTransport.familyCertificate relation (PNP.DiagonalReduction.diagonalFamily relation)) :=
  PNP.DiagonalReduction.family_defeat relation pa_exclusive

end PNP.ArithmeticEvaluator
