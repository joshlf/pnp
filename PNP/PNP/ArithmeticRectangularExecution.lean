import PNP.ArithmeticRectangularRows
import PNP.ArithmeticRectangularResidual
import PNP.ArithmeticRunLaws
import PNP.ArithmeticApplication

/-!
# Uniform PA Execution Correctness for Rectangular Programs (`PNP.ArithmeticRectangularExecution`)

This module proves inside Peano Arithmetic that the compiled rectangular
program `compile p v` (from `ArithmeticRectangularRows`) decides
`ArithmeticRectangularResidual.vectorLanguage p v` in exact linear time
`length x + 1`, uniformly over all (including nonstandard) model parameters
`p`, payload vectors `v`, and raw input codes `x`:

- `next_cons` and `next_nil` establish single-step simulation of the
  rectangular DFA transition (`advance`) and blank-end write-and-halt step.
- `executes` proves the full residual-language execution invariant by a single
  PA induction on the remaining input length `n` (`two_parameter_induction`),
  holding `(p, v)` fixed while universally quantifying over the unused left
  tape `l`.
- `evaluate_rectangular`, `pa_rectangular_execution`, `pa_uniformTables`, and
  `pa_rectangular_compiler` export the resulting decision contract with explicit
  packed linear clock `pack (compile d v) 1 1`.

**Scope boundary:** Because `VectorLanguage` explicitly clips channel lengths
to `≤ height d`, `pa_uniformTables` holds unconditionally even for malformed
payload codes `v`, without claiming runtime minimality or imposing validity
conditions on the unused left tape.
-/
namespace PNP.ArithmeticRectangularExecution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticExecution PNP.ArithmeticRunLaws PNP.ArithmeticInput
open PNP.ArithmeticRectangularRows PNP.ArithmeticRectangularResidual PNP.ArithmeticTapeWords
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Packs a machine configuration positioned at the front of remaining input
vector `s`, with control label `q` and left tape `l`. -/
noncomputable def cfg (q l s : V) : V := state q l (fstIdx s) (sndIdx s)

/-- `𝚺ᴬ₁` graph formula defining `z = cfg q l s`. -/
def cfgDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z q l s. ∃ h, !fstIdxDef h s ∧ ∃ r, !sndIdxDef r s ∧ !stateDef z q l h r”
instance cfg_defined : 𝚺ᴬ₁-Function₃[V] cfg via cfgDef := .mk fun _ => by simp [cfgDef,cfg]
instance cfg_definable : 𝚺ᴬ₁-Function₃[V] cfg := cfg_defined.to_definable

/-- On empty remaining input `0`, `cfg q l 0` has blank head `0` and empty
right tape `0`. -/
@[simp] theorem cfg_nil (q l : V) : cfg q l 0=state q l 0 0 := by simp [cfg,fstIdx,sndIdx,pi₁_zero,pi₂_zero]

/-- On non-empty remaining input `b ∷ s`, `cfg q l (b ∷ s)` has head `b` and
right tape `s`. -/
@[simp] theorem cfg_cons (q l b s : V) : cfg q l (b∷s)=state q l b s := by simp [cfg]

/-- Reading one input bit `b < 2` (tape symbol `b + 1`): one step of
`compile p v` moves the head right onto `s`, pushes `b + 1` onto `l`, and
updates control label `q` to `advance p q b`. -/
theorem next_cons (p v q l s b : V) (hq : q<count p) (hb : b<2) :
    next (compile p v) (cfg q l ((b+1)∷s)) =
      cfg (advance p q b) ((b+1)∷l) s := by
  have ha : advance p q b<count p+1 := lt_trans (advance_lt p q b) (by simp)
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb) with rfl | rfl
  · simp [cfg, next, instruction_false p v q hq, ha, action]
  · simp [cfg, next, instruction_true p v q hq, ha, action, one_add_one_eq_two]

/-- At the trailing blank (`s = 0`): one step of `compile p v` writes the
acceptance tag (`2` if `output p v q = 1`, else `1`) under the head and jumps
to the halt state `count p`. -/
theorem next_nil (p v q l : V) (hq : q<count p) :
    next (compile p v) (cfg q l 0) =
      state (count p) l (if output p v q=1 then 2 else 1) 0 := by
  by_cases h : output p v q=1
  · simp [cfg, fstIdx, sndIdx, pi₁_zero, pi₂_zero, next,
      instruction_blank p v q hq, h, action]
  · simp [cfg, fstIdx, sndIdx, pi₁_zero, pi₂_zero, next,
      instruction_blank p v q hq, h, action]

/-- Observing the halt row `count p` with a Boolean head symbol `b ∈ {1, 2}`
returns `b`. -/
theorem observe_halt (p v l b r : V) (hb : b=1 ∨ b=2) :
    observe (compile p v) (state (count p) l b r)=b := by
  have hb3 : b<3 := by rcases hb with rfl | rfl <;> norm_num
  simp [observe, instruction_halt p v b hb3, hb, sndIdx, pi₂_zero]

/-- Inductive execution invariant at remaining input length `n`: from any active
state `q < count p`, any left tape `l`, and any length-`n` binary tape suffix
`s`, running `compile p v` for `n + 1` steps observes `2` if `Residual p v q s`
and `1` otherwise. -/
def Executes (p v n : V) : Prop := ∀ q l s, q<count p → BinarySymbols s n →
  (Residual p v q s → observe (compile p v) (run (compile p v) (cfg q l s) (n+1))=2) ∧
  (¬Residual p v q s → observe (compile p v) (run (compile p v) (cfg q l s) (n+1))=1)

/-- Arithmetic formula expressing `Executes p v n` with induction variable `n`
in slot 0. -/
def executionDef : ArithmeticSemisentence 3 :=
  “n p v. ∀ q l s, (∃ c, !countDef c p ∧ q<c) → !binarySymbolsDef s n →
    ∃ e c z, !compileDef e p v ∧ !cfgDef c q l s ∧ !runOrderedDef z e c (n+1) ∧
      ((!residualDef p v q s → !observeDef 2 e z) ∧
       (¬!residualDef p v q s → !observeDef 1 e z))”

/-- Semantic evaluation of `executionDef` in any `IΣ₁` model. -/
@[simp] theorem executionDef_eval (n p v : V) :
    executionDef.Evalb ![n,p,v] ↔ Executes p v n := by
  simp [executionDef,Executes,Semiformula.eval_substs,Matrix.fun_eq_vec_three,
    Matrix.fun_eq_vec_four,eq_comm]

private theorem two_parameter_induction [V↓[ℒₒᵣ] ⊧* Peano]
    (F : ArithmeticSemisentence 3) (p v : V)
    (hz : F.Evalb ![0,p,v])
    (hs : ∀ n : V, F.Evalb ![n,p,v] → F.Evalb ![n+1,p,v]) :
    ∀ n : V, F.Evalb ![n,p,v] := by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ :=
    models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  let φ : ArithmeticSemiformula Nat 1 := Rew.bind ![#0,&0,&1] Empty.elim ▹ F
  apply InductionScheme.succ_induction (C := Set.univ)
    (P := fun n : V => F.Evalb ![n,p,v]) _ hz hs
  refine ⟨fun i => if i=0 then p else v, φ, by trivial, ?_⟩
  intro n
  simp [φ,Semiformula.eval_rew,Matrix.fun_eq_vec_three,Empty.eq_elim]

/-- Main model-level execution theorem in PA: `Executes p v n` holds for all
parameters `p, v` and all (possibly nonstandard) lengths `n`, proved by a
single PA induction on `n` with `q, l, s` universally quantified inside the
inductive predicate. -/
theorem executes [V↓[ℒₒᵣ] ⊧* Peano] (p v n : V) : Executes p v n := by
  apply (executionDef_eval n p v).mp
  apply two_parameter_induction executionDef p v _ _ n
  · apply (executionDef_eval 0 p v).mpr
    intro q l s hq hs
    have hs0 := binarySymbols_zero s |>.mp hs
    subst s
    simp only [run_succ,run_zero,next_nil p v q l hq]
    constructor
    · intro h
      have ho := (residual_nil p v q hq).mp h
      simp only [ho,ite_true]
      exact observe_halt p v l 2 0 (Or.inr rfl)
    · intro h
      have ho : ¬output p v q=1 := fun he => h ((residual_nil p v q hq).mpr he)
      simp only [ho,ite_false]
      exact observe_halt p v l 1 0 (Or.inl rfl)
  · intro n hn
    have ih := (executionDef_eval n p v).mp hn
    apply (executionDef_eval (n+1) p v).mpr
    intro q l s hq hs
    obtain ⟨b,hb,t,rfl,ht⟩ := (binarySymbols_succ s n).mp hs
    rw [run_succ_front,next_cons p v q l t b hq hb]
    have hi := ih (advance p q b) ((b+1)∷l) t (advance_lt p q b) ht
    exact ⟨fun h => hi.1 ((residual_cons p v q t b hq hb).mp h),
      fun h => hi.2 (fun h' => h ((residual_cons p v q t b hq hb).mpr h'))⟩

/-- Specializes `executes` to the initial configuration `init x` (`q = 0`,
`l = 0`, `s = input x`): `compile p v` decides `vectorLanguage p v` in exact
linear budget `length x + 1` on every raw input `x`. No runtime-minimality or
left-tape validity condition is claimed or needed. -/
theorem evaluate_rectangular [V↓[ℒₒᵣ] ⊧* Peano] (p v x : V) :
    (PNP.ArithmeticRectangularResidual.vectorLanguage.Evalb ![p,v,x] →
      PNP.ArithmeticEvaluator.evaluate (compile p v) x (PNP.WordNormalization.length x+1)=2) ∧
    (¬PNP.ArithmeticRectangularResidual.vectorLanguage.Evalb ![p,v,x] →
      PNP.ArithmeticEvaluator.evaluate (compile p v) x (PNP.WordNormalization.length x+1)=1) := by
  have h := executes p v (PNP.WordNormalization.length x) 0 0 (input x)
    (by simp [count]) (input_binarySymbols x)
  simpa only [residual_initial,PNP.ArithmeticEvaluator.evaluate,PNP.ArithmeticEvaluator.init,cfg] using h

/-- PA proves that `compileDef` is total and single-valued on all `(p, v)`. -/
theorem pa_compile_total_functional : Peano ⊢
    (“∀ p v, ∃ e, !compileDef e p v ∧ ∀ f, !compileDef f p v → f=e” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_three]

/-- PA execution theorem for `compileDef`: every compiled program decides
`vectorLanguage p v` at budget `length x + 1`. -/
theorem pa_rectangular_execution : Peano ⊢
    (“∀ p v x e, !compileDef e p v → ∃ n, !PNP.WordNormalization.lengthDef n x ∧
      ((!PNP.ArithmeticRectangularResidual.vectorLanguage p v x →
        !PNP.ArithmeticEvaluator.evaluateDef 2 e x (n+1)) ∧
       (¬!PNP.ArithmeticRectangularResidual.vectorLanguage p v x →
        !PNP.ArithmeticEvaluator.evaluateDef 1 e x (n+1)))” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_three,
    Matrix.fun_eq_vec_four,eq_comm] using (evaluate_rectangular (V := M))

/-- Certificate contract asserting that packed candidate `w` decides
`vectorLanguage d v` under the clocked evaluator `ArithmeticEvaluator.relation`. -/
def tableCertificate : ArithmeticSemisentence 3 :=
  “d v w. ∀ x, ((!PNP.ArithmeticRectangularResidual.vectorLanguage d v x →
    !PNP.ArithmeticEvaluator.relation w x 1) ∧
    (¬!PNP.ArithmeticRectangularResidual.vectorLanguage d v x →
    !PNP.ArithmeticEvaluator.relation w x 0))”

/-- The compiled program paired with linear clock `(c = 1, k = 1)` satisfies
`tableCertificate d v` in every model of PA, even for malformed payload codes
`v`. -/
theorem table_certificate [V↓[ℒₒᵣ] ⊧* Peano] (d v : V) :
    tableCertificate.Evalb ![d,v,pack (compile d v) 1 1] := by
  simp [tableCertificate,Semiformula.eval_substs,Matrix.fun_eq_vec_three,
    one_add_one_eq_two]
  simpa only [vectorLanguage_eval] using evaluate_rectangular d v

/-- Uniform PA compiler theorem: for every dimension code `d` and payload code
`v` (without requiring `TableData`), `pack (compile d v) 1 1` certifies the
clipped `vectorLanguage d v`. -/
theorem pa_uniformTables : Peano ⊢
    (“∀ d v, ∃ e w, !compileDef e d v ∧ !packDef w e 1 1 ∧
      !tableCertificate d v w” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_three] using
    (table_certificate (V := M))

/-- Four-parameter form of the PA rectangular compiler theorem taking explicit
`(p, H, a, n)` packed into `d = ⟪p, H⟫` and `v = ⟪a, n⟫` under `tableDataDef`. -/
theorem pa_rectangular_compiler : Peano ⊢
    (“∀ p H a n d v, !pairDef d p H → !pairDef v a n → !tableDataDef d v →
      ∃ e w, !compileDef e d v ∧ !packDef w e 1 1 ∧
        !tableCertificate d v w” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_two,Matrix.fun_eq_vec_three]
  intro p H a n _
  exact table_certificate ⟪p,H⟫ ⟪a,n⟫

end PNP.ArithmeticRectangularExecution
