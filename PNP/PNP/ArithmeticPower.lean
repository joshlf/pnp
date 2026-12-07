import PNP.WordNormalization

/-!
# Arithmetized Exponentiation and Clocked Step Budget (`PNP.ArithmeticPower`)

This module defines `IΣ₁` primitive-recursive exponentiation `power a n` and
the candidate polynomial clock `clock w x = coefficient w * power (length x + 1)
(exponent w)` inside `namespace PNP.ArithmeticEvaluator`.

Crucially, the exponent `n` (and hence `exponent w`) is an element of an
arbitrary `IΣ₁` model `V`, not a meta-level Lean `Nat` parameter, so internal
PA theorems (`pa_power_contract`, `pa_clock_total_functional`,
`pa_linear_clock`) range uniformly over nonstandard exponents as well as
standard numerals. On `Nat`, `power` and `clock` coincide with `Nat.pow` and
`c * (xs.length + 1) ^ k` (`power_nat`, `clock_index_encodeWord`).
-/
namespace PNP.ArithmeticEvaluator
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.WordNormalization

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Primitive-recursive blueprint for exponentiation `(n, a) ↦ a^n`. -/
def powerBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z a. z=1”
  succ := .mkSigma “u z n a. u=z*a”

/-- Model-level primitive-recursive realization of `powerBlueprint` in an `IΣ₁`
model `V`. -/
noncomputable def powerConstruction : PR.Construction V powerBlueprint where
  zero := fun _ => 1
  succ := fun v _ z => z * v 0
  zero_defined := .mk fun _ => by simp [powerBlueprint]
  succ_defined := .mk fun _ => by simp [powerBlueprint]

/-- Arithmetized exponentiation `a^n` for arbitrary base `a` and exponent `n`
in an `IΣ₁` model `V`. -/
noncomputable def power (a n : V) : V := powerConstruction.result ![a] n

/-- Any base raised to exponent `0` equals `1`. -/
@[simp] theorem power_zero (a : V) : power a 0 = 1 := by
  simp [power, powerConstruction]

/-- Successor recurrence `power a (n + 1) = power a n * a`. -/
@[simp] theorem power_succ (a n : V) : power a (n+1) = power a n * a := by
  simp [power, powerConstruction]

/-- `𝚺ᴬ₁` graph formula for exponentiation. Argument order is
`(result, exponent, base)`, matching `powerBlueprint.resultDef`. -/
def powerDef : 𝚺ᴬ₁.Semisentence 3 := powerBlueprint.resultDef
instance power_defined : 𝚺ᴬ₁-Function₂[V] (fun n a => power a n) via powerDef :=
  .mk fun v => by simp [powerDef, powerConstruction.result_defined_iff]; rfl
instance power_definable : 𝚺ᴬ₁-Function₂[V] (fun n a => power a n) := power_defined.to_definable

/-- `𝚺ᴬ₁` graph formula for `power` in its natural argument order
`(result, base, exponent)`. -/
def powerOrderedDef : 𝚺ᴬ₁.Semisentence 3 := powerDef.rew (Rew.subst ![#0,#2,#1])
instance power_ordered_defined : 𝚺ᴬ₁-Function₂[V] power via powerOrderedDef :=
  .mk fun _ => by simp [powerOrderedDef]
instance power_ordered_definable : 𝚺ᴬ₁-Function₂[V] power := power_ordered_defined.to_definable

/-- Raising `a` to exponent `1` yields `a`. -/
@[simp] theorem power_one (a : V) : power a 1 = a := by
  simpa using power_succ a 0

/-- Raising `1` to any (possibly nonstandard) exponent `n` yields `1`. -/
@[simp] theorem one_power (n : V) : power 1 n = 1 := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [ih]

/-- On standard `Nat`, `power a n` coincides with `a ^ n`. -/
@[simp] theorem power_nat (a n : Nat) : power a n = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.pow_succ, ih]

/-- Polynomial step budget `c * (|x| + 1)^k` determined by the packed candidate
code `w = pack e c k` and the normalized HFS input length `length x`. -/
noncomputable def clock (w x : V) : V :=
  coefficient w * power (WordNormalization.length x + 1) (exponent w)

/-- `𝚺ᴬ₁` graph formula defining `t = clock w x`. -/
def clockDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “t w x. ∃ c k l z, !coefficientDef c w ∧ !exponentDef k w ∧
    !WordNormalization.lengthDef l x ∧ !powerDef z k (l+1) ∧ t=c*z”

/-- Semantic evaluation of `clockDef` in any `IΣ₁` model. -/
@[simp] theorem clockDef_eval (t w x : V) : clockDef.val.Evalb ![t,w,x] ↔ t = clock w x := by
  simp [clockDef, clock]

instance clock_defined : 𝚺ᴬ₁-Function₂[V] clock via clockDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_three v]
  exact clockDef_eval _ _ _
instance clock_definable : 𝚺ᴬ₁-Function₂[V] clock := clock_defined.to_definable

/-- Evaluation of `clock` on an explicitly packed triple `pack e c k`. -/
@[simp] theorem clock_pack (e c k x : V) :
    clock (pack e c k) x = c * power (WordNormalization.length x + 1) k := by simp [clock]

/-- The linear clock `(c = 1, k = 1)` evaluates to `length x + 1`. -/
@[simp] theorem clock_linear (e x : V) :
    clock (pack e 1 1) x = WordNormalization.length x + 1 := by simp

/-- On standard `Nat` inputs and candidate indices, `clock` equals
`c * (xs.length + 1) ^ k`. -/
theorem clock_index_encodeWord (e c k : Nat) (xs : List Bool) :
    clock (PNP.CodedClockedFamily.index e c k) (encodeWord xs : Nat) =
      c * (xs.length + 1) ^ k := by
  rw [← pack_nat]
  simp

/-- PA proves totality, functionality, and the zero/successor recurrence laws
for `powerDef` uniformly over all model bases and exponents. -/
theorem pa_power_contract : Peano ⊢ (“(∀ a n, ∃ z, !powerDef.val z n a ∧
    ∀ u, !powerDef.val u n a → u=z) ∧
    (∀ a, !powerDef.val 1 0 a) ∧
    (∀ a n z, !powerDef.val z n a → !powerDef.val (z*a) (n+1) a)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, Semiformula.eval_substs, Function.comp_def,
    Matrix.fun_eq_vec_three]
  intro a n
  rfl

/-- PA proves that `clockDef` is total and single-valued for all candidate
codes and input codes. -/
theorem pa_clock_total_functional : Peano ⊢ (“∀ w x, ∃ t, !clockDef.val t w x ∧
    ∀ u, !clockDef.val u w x → u=t” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, Semiformula.eval_substs, Function.comp_def,
    Matrix.fun_eq_vec_three]

/-- PA proves that any candidate packed with `(c = 1, k = 1)` has clock value
`length x + 1`. -/
theorem pa_linear_clock : Peano ⊢ (“∀ e w x l, !packDef.val w e 1 1 →
    !WordNormalization.lengthDef.val l x → !clockDef.val (l+1) w x” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, Semiformula.eval_substs, Function.comp_def,
    Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four]
  rintro e w x rfl
  simp

end PNP.ArithmeticEvaluator
