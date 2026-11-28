import PNP.ArithmeticMachine
import PNP.WordNormalization

/-! Concrete model-level tape actions, absorbing iteration, and observation.
Program and tape vectors use the existing cons/pair numerical layout; input
words use the separately proved HFS normalization convention. -/
set_option maxHeartbeats 300000
namespace PNP.ArithmeticExecution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticMachine
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def state (q l h r : V) : V := ⟪q,⟪l,⟪h,r⟫⟫⟫
noncomputable def label (s : V) : V := π₁ s
noncomputable def leftTape (s : V) : V := π₁ (π₂ s)
noncomputable def head (s : V) : V := π₁ (π₂ (π₂ s))
noncomputable def rightTape (s : V) : V := π₂ (π₂ (π₂ s))

@[simp] theorem state_label (q l h r : V) : label (state q l h r) = q := by simp [label,state]
@[simp] theorem state_left (q l h r : V) : leftTape (state q l h r) = l := by simp [leftTape,state]
@[simp] theorem state_head (q l h r : V) : head (state q l h r) = h := by simp [head,state]
@[simp] theorem state_right (q l h r : V) : rightTape (state q l h r) = r := by simp [rightTape,state]
@[simp] theorem state_eta (s : V) : state (label s) (leftTape s) (head s) (rightTape s) = s := by
  simp [state,label,leftTape,head,rightTape]

def stateDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “s q l h r. ∃ hr, !pairDef hr h r ∧ ∃ lhr, !pairDef lhr l hr ∧ !pairDef s q lhr”
@[simp] theorem stateDef_eval (s q l h r : V) :
    stateDef.val.Evalb ![s,q,l,h,r] ↔ s = state q l h r := by simp [stateDef,state]

instance state_defined : 𝚺ᴬ₁.DefinedFunction
    (fun v : Fin 4 → V => state (v 0) (v 1) (v 2) (v 3)) stateDef := .mk fun v => by
  simp [stateDef,state]

def leftDef : 𝚺ᴬ₀.Semisentence 2 := coefficientDef
instance left_defined : 𝚺ᴬ₀-Function₁[V] leftTape via leftDef := coefficient_defined

def headDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “h s. ∃ t <⁺ s, !exponentDef.val t s ∧ !pi₁Def h t”
instance head_defined : 𝚺ᴬ₀-Function₁[V] head via headDef := .mk fun v => by
  simp [headDef, head, exponentDef]
  intro _
  exact (pi₂_le_self _).trans (pi₂_le_self _)

def rightDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “r s. ∃ t <⁺ s, !exponentDef.val t s ∧ !pi₂Def r t”
instance right_defined : 𝚺ᴬ₀-Function₁[V] rightTape via rightDef := .mk fun v => by
  simp [rightDef, rightTape, exponentDef]
  intro _
  exact (pi₂_le_self _).trans (pi₂_le_self _)

/-- Exactly one tape move or write; non-active opcodes leave the state fixed. -/
noncomputable def action (q op s : V) : V :=
  if op = 1 then state q (sndIdx (leftTape s)) (fstIdx (leftTape s)) (head s ∷ rightTape s)
  else if op = 2 then state q (head s ∷ leftTape s) (fstIdx (rightTape s)) (sndIdx (rightTape s))
  else if op = 3 then state q (leftTape s) 0 (rightTape s)
  else if op = 4 then state q (leftTape s) 1 (rightTape s)
  else if op = 5 then state q (leftTape s) 2 (rightTape s)
  else s

def actionDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “u q op s. ∃ l, !leftDef l s ∧ ∃ h, !headDef h s ∧ ∃ r, !rightDef r s ∧
    ((op = 1 ∧ ∃ tl, !sndIdxDef tl l ∧ ∃ hd, !fstIdxDef hd l ∧
      ∃ rt, !adjoinDef rt h r ∧ !stateDef u q tl hd rt) ∨
    (op = 2 ∧ ∃ lt, !adjoinDef lt h l ∧ ∃ hd, !fstIdxDef hd r ∧
      ∃ rt, !sndIdxDef rt r ∧ !stateDef u q lt hd rt) ∨
    (op = 3 ∧ !stateDef u q l 0 r) ∨ (op = 4 ∧ !stateDef u q l 1 r) ∨
    (op = 5 ∧ !stateDef u q l 2 r) ∨
    (¬(op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5) ∧ u = s))”
instance action_defined : 𝚺ᴬ₁-Function₃[V] action via actionDef := .mk fun v => by
  by_cases h1 : v 2 = 1
  · simp_all [actionDef,action,numeral_eq_natCast]
  by_cases h2 : v 2 = 2
  · simp_all [actionDef,action,numeral_eq_natCast]
  by_cases h3 : v 2 = 3
  · simp_all [actionDef,action,numeral_eq_natCast]
  by_cases h4 : v 2 = 4
  · simp_all [actionDef,action,numeral_eq_natCast]
  by_cases h5 : v 2 = 5
  · simp_all [actionDef,action,numeral_eq_natCast]
  · simp_all [actionDef,action,numeral_eq_natCast]

/-- One existing target-machine step, with missing, invalid, and terminal
instructions absorbing. The next-label range check matches BinaryMachine. -/
noncomputable def next (e s : V) : V :=
  if instruction e (label s) (head s) = 0 then s else
    if π₁ (instruction e (label s) (head s)-1) < len e then
      action (π₁ (instruction e (label s) (head s)-1))
        (π₂ (instruction e (label s) (head s)-1)) s else s

def nextDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “u e s. ∃ q, !pi₁Def q s ∧ ∃ h, !headDef h s ∧
    ∃ ins, !instructionDef ins e q h ∧ ∃ l, !lenDef l e ∧
    ((ins = 0 ∧ u = s) ∨ (ins ≠ 0 ∧ ∃ q', !fstIdxDef q' ins ∧
      ∃ op, !sndIdxDef op ins ∧ ((q' < l ∧ !actionDef u q' op s) ∨ (¬q' < l ∧ u = s))))”
instance next_defined : 𝚺ᴬ₁-Function₂[V] next via nextDef := .mk fun v => by
  by_cases h0 : instruction (v 1) (π₁ (v 2)) (head (v 2)) = 0
  · simp [nextDef,next,label,fstIdx,sndIdx,h0]
  by_cases h1 : π₁ (instruction (v 1) (π₁ (v 2)) (head (v 2))-1) < len (v 1)
  · simp [nextDef,next,label,fstIdx,sndIdx,h0,h1]
  · simp [nextDef,next,label,fstIdx,sndIdx,h0,h1, le_of_not_gt h1]
instance next_definable : 𝚺ᴬ₁-Function₂[V] next := next_defined.to_definable

/-- Only an explicit halt instruction with a Boolean head is successful.
An active, invalid, missing, or halted-blank output has tag zero. -/
noncomputable def observe (e s : V) : V :=
  if instruction e (label s) (head s) ≠ 0 ∧
    sndIdx (instruction e (label s) (head s)) = 0 ∧
    (head s = 1 ∨ head s = 2) then head s else 0

def observeDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z e s. ∃ q, !pi₁Def q s ∧ ∃ h, !headDef h s ∧
    ∃ ins, !instructionDef ins e q h ∧ ∃ op, !sndIdxDef op ins ∧
    ((ins ≠ 0 ∧ op = 0 ∧ (h = 1 ∨ h = 2) ∧ z = h) ∨
      (¬(ins ≠ 0 ∧ op = 0 ∧ (h = 1 ∨ h = 2)) ∧ z = 0))”
instance observe_defined : 𝚺ᴬ₁-Function₂[V] observe via observeDef := .mk fun v => by
  by_cases h0 : instruction (v 1) (π₁ (v 2)) (head (v 2)) = 0
  · simp_all [observeDef,observe,label]
  by_cases hop : sndIdx (instruction (v 1) (π₁ (v 2)) (head (v 2))) = 0
  · by_cases h1 : head (v 2) = 1
    · simp_all [observeDef,observe,label]
    · by_cases h2 : head (v 2) = 2
      · simp_all [observeDef,observe,label]
      · simp_all [observeDef,observe,label]
  · simp_all [observeDef,observe,label]
instance observe_definable : 𝚺ᴬ₁-Function₂[V] observe := observe_defined.to_definable

theorem observe_range (e s : V) : observe e s = 0 ∨ observe e s = 1 ∨ observe e s = 2 := by
  unfold observe
  split_ifs with h
  · exact Or.inr h.2.2
  · exact Or.inl rfl

/-- Iteration is actual arithmetized primitive recursion, including arbitrary
nonstandard model fuel. It iterates target steps, not Code.evaln reductions. -/
def runBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z e s. z = s”
  succ := nextDef.rew (Rew.subst ![#0,#3,#1])
noncomputable def runConstruction : PR.Construction V runBlueprint where
  zero := fun v => v 1
  succ := fun v _ z => next (v 0) z
  zero_defined := .mk fun _ => by simp [runBlueprint]
  succ_defined := .mk fun _ => by simp [runBlueprint]
noncomputable def run (e s t : V) : V := runConstruction.result ![e,s] t
@[simp] theorem run_zero (e s : V) : run e s 0 = s := by simp [run,runConstruction]
@[simp] theorem run_succ (e s t : V) : run e s (t+1) = next e (run e s t) := by simp [run,runConstruction]
def runDef : 𝚺ᴬ₁.Semisentence 4 := runBlueprint.resultDef
instance run_defined : 𝚺ᴬ₁-Function₃[V] (fun t e s => run e s t) via runDef :=
  .mk fun v => by simp [runDef,runConstruction.result_defined_iff]; rfl

/-- Actual PA existence and uniqueness for every starting configuration and
fuel. Initialization and correspondence are separate obligations below. -/
theorem pa_run_total_functional : Peano ⊢
    (“∀ e, ∀ s, ∀ t, ∃ z, !runDef z t e s ∧
      ∀ z', !runDef z' t e s → z' = z” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro W _ _
  simp [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_four]

/-- The defining equations hold as a single PA theorem for all model fuel. -/
theorem pa_run_equations : Peano ⊢
    (“(∀ e s, !runDef s 0 e s) ∧
      (∀ e s t z u, !runDef z t e s → !nextDef u e z → !runDef u (t+1) e s)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro W _ _
  simp [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_three,
    Matrix.fun_eq_vec_four]

end PNP.ArithmeticExecution
