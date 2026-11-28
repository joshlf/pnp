import PNP.ArithmeticInput
import PNP.ArithmeticExecution
import PNP.ArithmeticPower
import PNP.DiagonalReduction

/-! The concrete represented evaluator and successful-answer relation for the
unchanged numerical candidate enumeration. Tags distinguish failure (0) from
successful false (1) and successful true (2). No uniform square-program
execution theorem is assumed or claimed here. -/
namespace PNP.ArithmeticEvaluator
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticInput PNP.ArithmeticExecution

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- State zero, empty left tape, first input symbol, and remaining input tape. -/
noncomputable def init (x : V) : V := state 0 0 (fstIdx (input x)) (sndIdx (input x))

def initDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “s x. ∃ v h r, !inputDef v x ∧ !fstIdxDef h v ∧ !sndIdxDef r v ∧ !stateDef s 0 0 h r”

@[simp] theorem initDef_eval (s x : V) : initDef.val.Evalb ![s,x] ↔ s = init x := by
  simp [initDef, init]

instance init_defined : 𝚺ᴬ₁-Function₁[V] init via initDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_two v]
  exact initDef_eval _ _
instance init_definable : 𝚺ᴬ₁-Function₁[V] init := init_defined.to_definable

@[simp] theorem init_label (x : V) : label (init x) = 0 := by simp [init]
@[simp] theorem init_left (x : V) : leftTape (init x) = 0 := by simp [init]
@[simp] theorem init_head (x : V) : head (init x) = fstIdx (input x) := by simp [init]
@[simp] theorem init_right (x : V) : rightTape (init x) = sndIdx (input x) := by simp [init]

/-- Observe after exactly the supplied number of absorbing target steps.
An explicit halt instruction is recognized without an extra active step. -/
noncomputable def evaluate (e x t : V) : V := observe e (run e (init x) t)

def evaluateDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z e x t. ∃ s u, !initDef s x ∧ !runDef u t e s ∧ !observeDef z e u”

@[simp] theorem evaluateDef_eval (z e x t : V) :
    evaluateDef.val.Evalb ![z,e,x,t] ↔ z = evaluate e x t := by
  simp [evaluateDef, evaluate]

instance evaluate_defined : 𝚺ᴬ₁-Function₃[V] evaluate via evaluateDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_four v]
  exact evaluateDef_eval _ _ _ _
instance evaluate_definable : 𝚺ᴬ₁-Function₃[V] evaluate := evaluate_defined.to_definable

@[simp] theorem evaluate_zero (e x : V) : evaluate e x 0 = observe e (init x) := by
  simp [evaluate]
theorem evaluate_succ (e x t : V) :
    evaluate e x (t+1) = observe e (next e (run e (init x) t)) := by simp [evaluate]

theorem evaluate_range (e x t : V) :
    evaluate e x t = 0 ∨ evaluate e x t = 1 ∨ evaluate e x t = 2 :=
  observe_range _ _

theorem evaluate_lt_three (e x t : V) : evaluate e x t < 3 := by
  rcases evaluate_range e x t with h | h | h <;> rw [h] <;> norm_num

/-- Initialization and bounded evaluation are total, single-valued arithmetic
functions for all model inputs and fuel, not just their standard instances. -/
theorem pa_init_total_functional : Peano ⊢ (“∀ x, ∃ s, !initDef.val s x ∧
    ∀ u, !initDef.val u x → u=s” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_two]

theorem pa_evaluate_contract : Peano ⊢ (“∀ e x t, ∃ z, !evaluateDef.val z e x t ∧
    z<3 ∧ ∀ u, !evaluateDef.val u e x t → u=z” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_four,
    numeral_eq_natCast] using (evaluate_lt_three (V := M))

/-- The exact zero-fuel and successor equations expressed through the concrete
state and step graphs. The successor does not claim that the observed output
alone contains enough information to continue a computation. -/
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

/-- R(w,x,b): b is Boolean and the actual supplied-clock computation succeeds
with that bit. Failure/timeout tag zero satisfies neither answer. -/
def relationDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w x b. b<2 ∧ ∃ e t, !programDef.val e w ∧ !clockDef.val t w x ∧
    !evaluateDef.val (b+1) e x t”

def relation : ArithmeticSemisentence 3 := relationDef.val

@[simp] theorem relation_eval (w x b : V) : relation.Evalb ![w,x,b] ↔
    b < 2 ∧ evaluate (program w) x (clock w x) = b+1 := by
  simp [relation, relationDef, eq_comm]

/-- Deterministic successful answers are mutually exclusive even for
nonstandard candidates, inputs and supplied exponents. -/
theorem relation_exclusive (w x : V) :
    ¬(relation.Evalb ![w,x,0] ∧ relation.Evalb ![w,x,1]) := by
  rintro ⟨hzero, hone⟩
  have h0 := (relation_eval w x 0).mp hzero |>.2
  have h1 := (relation_eval w x 1).mp hone |>.2
  have he : (0 : V) = 1 := add_right_cancel (h0.symm.trans h1)
  exact zero_ne_one he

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

/-- Representation normalization is idempotent throughout initialization,
evaluation and the supplied clock. These equations assert no preprocessing cost. -/
@[simp] theorem input_norm (x : V) : input (WordNormalization.norm x) = input x := by
  simp [input, WordNormalization.length]
@[simp] theorem init_norm (x : V) : init (WordNormalization.norm x) = init x := by
  simp [init]
@[simp] theorem evaluate_norm (e x t : V) :
    evaluate e (WordNormalization.norm x) t = evaluate e x t := by simp [evaluate]
@[simp] theorem clock_norm (w x : V) : clock w (WordNormalization.norm x) = clock w x := by
  simp [clock, WordNormalization.length]

theorem relation_norm (w x b : V) :
    relation.Evalb ![w,WordNormalization.norm x,b] ↔ relation.Evalb ![w,x,b] := by simp

/-- The previously proved abstract diagonal defeat now has its exclusivity
hypothesis discharged for this concrete arithmetic machine evaluator. -/
theorem pa_family_defeat : Peano ⊢ PNP.ConsistencySwitch.familyDefeat
    (PNP.LanguageTransport.familyCertificate relation (PNP.DiagonalReduction.diagonalFamily relation)) :=
  PNP.DiagonalReduction.family_defeat relation pa_exclusive

end PNP.ArithmeticEvaluator
