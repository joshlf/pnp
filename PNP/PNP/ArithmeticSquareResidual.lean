import PNP.ArithmeticTapeWords
import PNP.ArithmeticSquareArithmetic
import PNP.ComprehensionReduction

/-!
# Residual Languages for Square Automaton States (`PNP.ArithmeticSquareResidual`)

This module defines the `IΣ₁`-definable residual (remaining-input) language
`Residual p v q s` for each control state `q` of the `(p + 1)^2`-state square
DFA and proves its Brzozowski-derivative contract uniformly across arbitrary
`IΣ₁` models (including nonstandard parameters and labels):

- `Residual p v q s` characterizes the cons-coded binary tape suffixes `s`
  accepted from control state `q` (prefix states `q < p` accept `2^r 1^(p+1)`
  when `q + r < p` and `znth v (q + r) = 1`; zero-run states `zeroState p i j`
  accept `1^(p - j)` when `znth v i = 1`; `sink p` accepts nothing).
- `residual_initial` identifies `Residual p v 0 (input x)` with
  `ComprehensionReduction.vectorLanguage p v x` on all raw inputs `x`.
- `residual_nil` and `residual_cons` prove the end-of-input (`output`) and
  single-symbol derivative (`advance`) laws, exported to PA as
  `pa_residual_contract` and `pa_residual_initial`.
-/
namespace PNP.ArithmeticSquareResidual
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.WordNormalization PNP.ArithmeticInput
open PNP.ArithmeticTapeWords PNP.ArithmeticSquareRows

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Remaining cons-coded tape suffix `s` accepted from control label `q` under
channel count `p` and HFS activity vector `v`. Zero-run coordinates are
recovered by quotient and remainder so the definition works uniformly on
nonstandard labels. -/
def Residual (p v q s : V) : Prop :=
  (q<p ∧ ∃ r, q+r<p ∧ znth v (q+r)=1 ∧ s=repeatCons 2 r (repeatCons 1 (p+1) 0)) ∨
  (p≤q ∧ q<sink p ∧ znth v ((q-p)/(p+1))=1 ∧ s=repeatCons 1 (p-(q-p)%(p+1)) 0)

/-- `𝚺ᴬ₁` formula defining `Residual p v q s`. -/
def residualDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “p v q s. (q<p ∧ ∃ r, q+r<p ∧ !znthDef 1 v (q+r) ∧
      ∃ t, !repeatConsDef t 1 (p+1) 0 ∧ !repeatConsDef s 2 r t) ∨
    (p≤q ∧ q<p*(p+2) ∧ ∃ d, !subDef d q p ∧ ∃ i, !divDef i d (p+1) ∧
      ∃ j, !remDef j d (p+1) ∧ !znthDef 1 v i ∧
      ∃ n, !subDef n p j ∧ !repeatConsDef s 1 n 0)”
instance residual_defined : 𝚺ᴬ₁-Relation₄[V] Residual via residualDef := .mk fun _ => by
  simp [residualDef, Residual, sink, eq_comm]
instance residual_definable : 𝚺ᴬ₁-Relation₄[V] Residual := residual_defined.to_definable

/-- Unfolding `Residual` at a prefix state `q < p`. -/
@[simp] theorem residual_prefix (p v q s : V) (hq : q<p) : Residual p v q s ↔
    ∃ r, q+r<p ∧ znth v (q+r)=1 ∧ s=repeatCons 2 r (repeatCons 1 (p+1) 0) := by
  simp [Residual, hq, not_le.mpr hq]

/-- Unfolding `Residual` at a zero-run state `zeroState p i j`. -/
@[simp] theorem residual_zero (p v i j s : V) (hi : i<p) (hj : j≤p) :
    Residual p v (zeroState p i j) s ↔ znth v i=1 ∧ s=repeatCons 1 (p-j) 0 := by
  have hp : p≤zeroState p i j := by simp [zeroState, add_assoc]
  simp [Residual, not_lt.mpr hp, hp, zeroState_lt p i j hi hj,
    zeroState_div p i j hj, zeroState_mod p i j hj]

/-- The sink state accepts no remaining suffix. -/
@[simp] theorem residual_sink (p v s : V) : ¬Residual p v (sink p) s := by
  simp [Residual, not_lt.mpr (p_le_sink p)]

private theorem zero_ne_pattern (p r : V) :
    (0 : V) ≠ repeatCons 2 r (repeatCons 1 (p+1) 0) := by
  intro h
  have hh := (repeatCons_eq_zero 2 r _).mp h.symm
  simp at hh

private theorem cons_one_pattern (p r s : V) :
    (1 : V) ∷ s = repeatCons 2 r (repeatCons 1 (p+1) 0) ↔
      r=0 ∧ s=repeatCons 1 p 0 := by
  rcases zero_or_succ r with rfl | ⟨r,rfl⟩ <;> simp

private theorem cons_two_pattern (p r s : V) :
    (2 : V) ∷ s = repeatCons 2 r (repeatCons 1 (p+1) 0) ↔
      ∃ k, r=k+1 ∧ s=repeatCons 2 k (repeatCons 1 (p+1) 0) := by
  rcases zero_or_succ r with rfl | ⟨r,rfl⟩ <;> simp

private theorem cons_one_repeat (p j s : V) (hj : j<p) :
    (1 : V) ∷ s=repeatCons 1 (p-j) 0 ↔ s=repeatCons 1 (p-(j+1)) 0 := by
  have he : p-(j+1)+1=p-j := by simpa using sub_succ_add_succ hj 0
  rw [←he, repeatCons_succ]
  simp

private theorem cons_two_repeat (n s : V) : (2 : V) ∷ s ≠ repeatCons 1 n 0 := by
  rcases zero_or_succ n with rfl | ⟨n,rfl⟩ <;> simp

/-- Derivative at a prefix state `q < p` on input bit `0` (tape symbol `1`):
transitions to `zeroState p q 0`. -/
theorem residual_prefix_one (p v q s : V) (hq : q<p) :
    Residual p v q (1 ∷ s) ↔ Residual p v (zeroState p q 0) s := by
  rw [residual_prefix p v q _ hq, residual_zero p v q 0 s hq (by simp)]
  simp only [cons_one_pattern]
  simp [hq]

/-- Derivative at a prefix state `q < p` on input bit `1` (tape symbol `2`):
matches `advance p q 1` (`q + 1` or `sink p`). -/
theorem residual_prefix_two (p v q s : V) (hq : q<p) :
    Residual p v q (2 ∷ s) ↔ Residual p v (advance p q 1) s := by
  rw [advance_prefix p q 1 hq]
  simp only [ite_true]
  rw [residual_prefix p v q _ hq]
  by_cases hnext : q+1<p
  · rw [ite_eq_left hnext, residual_prefix p v (q+1) s hnext]
    constructor
    · rintro ⟨r,hr,hv,hs⟩
      obtain ⟨k,hkr,htail⟩ := (cons_two_pattern p r s).mp hs
      subst r
      exact ⟨k, by simpa [add_assoc, add_comm, add_left_comm] using hr,
        by simpa [add_assoc, add_comm, add_left_comm] using hv, htail⟩
    · rintro ⟨r,hr,hv,hs⟩
      exact ⟨r+1, by simpa [add_assoc, add_comm, add_left_comm] using hr,
        by simpa [add_assoc, add_comm, add_left_comm] using hv,
        (cons_two_pattern p (r+1) s).mpr ⟨r,rfl,hs⟩⟩
  · rw [ite_eq_right hnext]
    simp only [residual_sink, iff_false]
    rintro ⟨r,hr,_,hs⟩
    obtain ⟨k,rfl,_⟩ := (cons_two_pattern p r s).mp hs
    apply hnext
    exact lt_of_le_of_lt (by simp) hr

/-- Derivative at a zero-run state `zeroState p i j` on input bit `0` (tape
symbol `1`): matches `advance p (zeroState p i j) 0`. -/
theorem residual_zero_one (p v i j s : V) (hi : i<p) (hj : j≤p) :
    Residual p v (zeroState p i j) (1 ∷ s) ↔
      Residual p v (advance p (zeroState p i j) 0) s := by
  rw [advance_zero p i j 0 hi hj]
  simp only [zero_ne_one, ite_false]
  rw [residual_zero p v i j _ hi hj]
  by_cases hnext : j<p
  · rw [ite_eq_left hnext, residual_zero p v i (j+1) s hi (succ_le_iff_lt.mpr hnext)]
    simp [cons_one_repeat p j s hnext]
  · have he : j=p := le_antisymm hj (le_of_not_gt hnext)
    subst j
    simp

/-- Derivative at a zero-run state `zeroState p i j` on input bit `1` (tape
symbol `2`): rejects on both sides since `1` cannot occur in the trailing `0`
run. -/
theorem residual_zero_two (p v i j s : V) (hi : i<p) (hj : j≤p) :
    Residual p v (zeroState p i j) (2 ∷ s) ↔
      Residual p v (advance p (zeroState p i j) 1) s := by
  rw [advance_zero p i j 1 hi hj]
  simp [residual_zero p v i j _ hi hj, cons_two_repeat]

/-- At the initial label `0`, `Residual p v 0 (input x)` agrees with
`ComprehensionReduction.vectorLanguage p v x` on all raw inputs `x` (including
malformed codes). -/
theorem residual_initial (p v x : V) : Residual p v 0 (input x) ↔
    PNP.ComprehensionReduction.vectorLanguage.Evalb ![p,v,x] := by
  by_cases hp : 0<p
  · rw [residual_prefix p v 0 _ hp]
    simp only [zero_add, input_testWord_iff]
    simp [PNP.ComprehensionReduction.vectorLanguage, eq_comm, and_comm]
  · have hp0 : p=0 := le_antisymm (le_of_not_gt hp) (by simp)
    subst p
    simp [Residual, sink, PNP.ComprehensionReduction.vectorLanguage]

/-- Semantic evaluation of `residualDef` in any `IΣ₁` model. -/
@[simp] theorem residualDef_eval (p v q s : V) :
    residualDef.val.Evalb ![p,v,q,s] ↔ Residual p v q s := by simp

/-- Base case (empty remaining suffix `0`): `Residual p v q 0` holds iff
`output p v q = 1` for every in-range control label `q < count p`. -/
theorem residual_nil (p v q : V) (hq : q<count p) :
    Residual p v q 0 ↔ output p v q=1 := by
  rcases state_cases p q hq with hp | ⟨i,hi,j,hj,rfl⟩ | rfl
  · rw [residual_prefix p v q 0 hp, output_prefix p v q hp]
    simp only [zero_ne_pattern, and_false, exists_const, zero_ne_one]
  · rw [residual_zero p v i j 0 hi hj, output_zero p v i j hi hj]
    have he : (0 : V)=repeatCons 1 (p-j) 0 ↔ j=p := by
      rw [eq_comm, repeatCons_eq_zero]
      simp only [and_true, tsub_eq_zero_iff_le]
      exact ⟨fun h => le_antisymm hj h, fun h => h ▸ le_refl p⟩
    rw [he]
    by_cases hjp : j=p <;> simp [hjp]
  · simp

/-- Single-symbol Brzozowski derivative for `Residual`: consuming binary tape
symbol `b + 1` (`b < 2`) from any state `q < count p` advances control to
`advance p q b`, proved internally in `IΣ₁` without external word induction. -/
theorem residual_cons (p v q s b : V) (hq : q<count p) (hb : b<2) :
    Residual p v q ((b+1) ∷ s) ↔ Residual p v (advance p q b) s := by
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb) with rfl | rfl
  · simp only [zero_add]
    rcases state_cases p q hq with hp | ⟨i,hi,j,hj,rfl⟩ | rfl
    · simpa only [advance_prefix p q 0 hp, zero_ne_one, ite_false] using
        residual_prefix_one p v q s hp
    · exact residual_zero_one p v i j s hi hj
    · simp
  · simp only [one_add_one_eq_two]
    rcases state_cases p q hq with hp | ⟨i,hi,j,hj,rfl⟩ | rfl
    · exact residual_prefix_two p v q s hp
    · exact residual_zero_two p v i j s hi hj
    · simp

/-- PA internalization of `residual_nil` and `residual_cons` uniformly across
all model parameters and states `q < count p`. -/
theorem pa_residual_contract : Peano ⊢ (“∀ p v q Q,
    !countDef.val Q p → q<Q →
    ((!residualDef.val p v q 0 ↔ !outputDef.val 1 p v q) ∧
      ∀ b s z d, b<2 → !adjoinDef.val z (b+1) s → !advanceDef.val d p q b →
        (!residualDef.val p v q z ↔ !residualDef.val p v d s))” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  suffices h : ∀ p v q Q : M, Q=count p → q<Q →
      ((Residual p v q 0 ↔ output p v q=1) ∧
        ∀ b s z d, b<2 → z=(b+1) ∷ s → d=advance p q b →
          (Residual p v q z ↔ Residual p v d s)) by
    simpa [models_iff, Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
      Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_four, eq_comm] using h
  rintro p v q Q rfl hq
  refine ⟨residual_nil p v q hq, ?_⟩
  rintro b s z d hb rfl rfl
  exact residual_cons p v q s b hq hb

/-- PA internalization of `residual_initial`: at state `0`, `residualDef` on
`input x` is equivalent to `ComprehensionReduction.vectorLanguage p v x` on
every raw input `x`. -/
theorem pa_residual_initial : Peano ⊢ (“∀ p v x s,
    !inputDef.val s x →
    (!residualDef.val p v 0 s ↔ !PNP.ComprehensionReduction.vectorLanguage p v x)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  suffices h : ∀ p v x s : M, s=input x →
      (Residual p v 0 s ↔ PNP.ComprehensionReduction.vectorLanguage.Evalb ![p,v,x]) by
    simpa [models_iff, Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
      Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three] using h
  rintro p v x s rfl
  exact residual_initial p v x

end PNP.ArithmeticSquareResidual
