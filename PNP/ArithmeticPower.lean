import PNP.WordNormalization

/-! Arbitrary-base, arbitrary-model-exponent power and the actual represented
candidate clock. The exponent is an arithmetic-model value, not a Lean Nat
parameter secretly restricting the internal theorem to standard exponents. -/
namespace PNP.ArithmeticEvaluator
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.WordNormalization

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def powerBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z a. z=1”
  succ := .mkSigma “u z n a. u=z*a”

noncomputable def powerConstruction : PR.Construction V powerBlueprint where
  zero := fun _ => 1
  succ := fun v _ z => z * v 0
  zero_defined := .mk fun _ => by simp [powerBlueprint]
  succ_defined := .mk fun _ => by simp [powerBlueprint]

noncomputable def power (a n : V) : V := powerConstruction.result ![a] n

@[simp] theorem power_zero (a : V) : power a 0 = 1 := by
  simp [power, powerConstruction]
@[simp] theorem power_succ (a n : V) : power a (n+1) = power a n * a := by
  simp [power, powerConstruction]

/-- Graph argument order is (result, exponent, base), matching the blueprint. -/
def powerDef : 𝚺ᴬ₁.Semisentence 3 := powerBlueprint.resultDef
instance power_defined : 𝚺ᴬ₁-Function₂[V] (fun n a => power a n) via powerDef :=
  .mk fun v => by simp [powerDef, powerConstruction.result_defined_iff]; rfl
instance power_definable : 𝚺ᴬ₁-Function₂[V] (fun n a => power a n) := power_defined.to_definable

def powerOrderedDef : 𝚺ᴬ₁.Semisentence 3 := powerDef.rew (Rew.subst ![#0,#2,#1])
instance power_ordered_defined : 𝚺ᴬ₁-Function₂[V] power via powerOrderedDef :=
  .mk fun _ => by simp [powerOrderedDef]
instance power_ordered_definable : 𝚺ᴬ₁-Function₂[V] power := power_ordered_defined.to_definable

@[simp] theorem power_one (a : V) : power a 1 = a := by
  simpa using power_succ a 0

@[simp] theorem one_power (n : V) : power 1 n = 1 := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [ih]

/-- The internally represented power agrees with ordinary natural power. -/
@[simp] theorem power_nat (a n : Nat) : power a n = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.pow_succ, ih]

/-- The existing projections and normalized HFS input length determine fuel. -/
noncomputable def clock (w x : V) : V :=
  coefficient w * power (WordNormalization.length x + 1) (exponent w)

def clockDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “t w x. ∃ c k l z, !coefficientDef c w ∧ !exponentDef k w ∧
    !WordNormalization.lengthDef l x ∧ !powerDef z k (l+1) ∧ t=c*z”

@[simp] theorem clockDef_eval (t w x : V) : clockDef.val.Evalb ![t,w,x] ↔ t = clock w x := by
  simp [clockDef, clock]

instance clock_defined : 𝚺ᴬ₁-Function₂[V] clock via clockDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_three v]
  exact clockDef_eval _ _ _
instance clock_definable : 𝚺ᴬ₁-Function₂[V] clock := clock_defined.to_definable

@[simp] theorem clock_pack (e c k x : V) :
    clock (pack e c k) x = c * power (WordNormalization.length x + 1) k := by simp [clock]
@[simp] theorem clock_linear (e x : V) :
    clock (pack e 1 1) x = WordNormalization.length x + 1 := by simp

/-- Standard input and candidate numbering agree with the external clock. -/
theorem clock_index_encodeWord (e c k : Nat) (xs : List Bool) :
    clock (PNP.CodedClockedFamily.index e c k) (encodeWord xs : Nat) =
      c * (xs.length + 1) ^ k := by
  rw [← pack_nat]
  simp

/-- These are uniform PA totality, functionality, and defining recurrence
contracts for every arithmetic-model exponent. -/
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

theorem pa_clock_total_functional : Peano ⊢ (“∀ w x, ∃ t, !clockDef.val t w x ∧
    ∀ u, !clockDef.val u w x → u=t” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, Semiformula.eval_substs, Function.comp_def,
    Matrix.fun_eq_vec_three]

/-- The specific (1,1) clock is internally exactly one plus normalized length. -/
theorem pa_linear_clock : Peano ⊢ (“∀ e w x l, !packDef.val w e 1 1 →
    !WordNormalization.lengthDef.val l x → !clockDef.val (l+1) w x” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, Semiformula.eval_substs, Function.comp_def,
    Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four]
  rintro e w x rfl
  simp

end PNP.ArithmeticEvaluator
