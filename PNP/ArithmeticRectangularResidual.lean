import PNP.ArithmeticTapeWords
import PNP.ArithmeticRectangularArithmetic
import PNP.ComprehensionReduction

/-!
# Residual Languages for Rectangular Automaton States (`PNP.ArithmeticRectangularResidual`)

This module defines the `IΣ₁`-definable residual (remaining-input) language
`Residual p v q s` for each control state `q` of the rectangular DFA and proves
its exact Brzozowski-derivative equations uniformly inside any `IΣ₁` model `V`
(without external word induction or standard-model transfer):

- `TableData d v` specifies a well-formed activity bit vector and bounded
  length vector of length `channels d` with entries `≤ height d`.
- `VectorLanguage d v x` is the union of `testWord i (znth (lengths v) i)` over
  active channels `i < channels d` whose length entry is `≤ height d` (explicit
  clipping makes compiler correctness unconditional even on malformed data).
- `residual_initial` identifies `Residual p v 0 (input x)` with
  `vectorLanguage p v x` on all raw inputs `x`.
- `residual_nil` and `residual_cons` prove the end-of-input (`output`) and
  single-symbol derivative (`advance`) contracts, exported to PA via
  `pa_residual_contract` and `pa_residual_initial`.
-/
namespace PNP.ArithmeticRectangularResidual
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.WordNormalization PNP.ArithmeticInput
open PNP.ArithmeticTapeWords PNP.ArithmeticRectangularRows

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Well-formedness predicate for a rectangular table payload `v = ⟪a, n⟫`
against dimensions `d = ⟪p, H⟫`: `a` is a binary HFS word of length `p`, `n` is
an HFS sequence of length `p`, and every entry `znth n i` (`i < p`) is at most
`H`. -/
def TableData (d v : V) : Prop :=
  Word (activity v) ∧ lh (activity v)=channels d ∧ Seq (lengths v) ∧
  lh (lengths v)=channels d ∧ ∀ i<channels d, znth (lengths v) i≤height d

/-- Arithmetic formula defining `TableData d v`. -/
def tableDataDef : ArithmeticSemisentence 2 :=
  “d v. ∃ p H a n, !channelsDef p d ∧ !heightDef H d ∧
    !channelsDef a v ∧ !heightDef n v ∧ !wordDef a ∧ !lhDef p a ∧
    :Seq n ∧ !lhDef p n ∧ ∀ i<p, ∃ k, k≤H ∧ !znthDef k n i”

/-- Semantic evaluation of `tableDataDef` in any `IΣ₁` model. -/
@[simp] theorem tableDataDef_eval (d v : V) :
    tableDataDef.Evalb ![d,v] ↔ TableData d v := by
  simp [tableDataDef,TableData,Semiformula.eval_substs,eq_comm]

/-- Model-level language recognized by rectangular table `(d, v)`: the set of
`testWord i (znth (lengths v) i)` for active channels `i < channels d` with
`znth (lengths v) i ≤ height d`. The explicit height bound keeps compiler
correctness unconditional even on malformed `v` (and is automatic under
`TableData`). -/
def VectorLanguage (d v x : V) : Prop := ∃ i<channels d,
  znth (activity v) i=1 ∧ znth (lengths v) i≤height d ∧
    x=testWord i (znth (lengths v) i)

/-- Arithmetic formula defining `VectorLanguage d v x`. -/
def vectorLanguage : ArithmeticSemisentence 3 :=
  “d v x. ∃ p H a n, !channelsDef p d ∧ !heightDef H d ∧
    !channelsDef a v ∧ !heightDef n v ∧ ∃ i<p, !znthDef 1 a i ∧
      ∃ k, k≤H ∧ !znthDef k n i ∧ !testWordDef x i k”

/-- Semantic evaluation of `vectorLanguage` in any `IΣ₁` model. -/
@[simp] theorem vectorLanguage_eval (d v x : V) :
    vectorLanguage.Evalb ![d,v,x] ↔ VectorLanguage d v x := by
  simp [vectorLanguage,VectorLanguage,Semiformula.eval_substs,eq_comm]

/-- Remaining cons-coded tape suffix `s` accepted from control state `q`:
from a prefix state `q < channels p`, `s` must be `2^r 1^(n_{q+r} + 1)` for an
active bounded channel `q + r < channels p`; from `zeroState p i j`, `s` must
be `1^(n_i - j)` with `j ≤ n_i ≤ height p` and channel `i` active; from `sink p`
or above, no suffix is accepted. -/
def Residual (p v q s : V) : Prop :=
  (q<channels p ∧ ∃ r, q+r<channels p ∧ znth (activity v) (q+r)=1 ∧
    znth (lengths v) (q+r)≤height p ∧
    s=repeatCons 2 r (repeatCons 1 (znth (lengths v) (q+r)+1) 0)) ∨
  (channels p≤q ∧ q<sink p ∧ znth (activity v) ((q-channels p)/(height p+1))=1 ∧
    (q-channels p)%(height p+1)≤znth (lengths v) ((q-channels p)/(height p+1)) ∧
    znth (lengths v) ((q-channels p)/(height p+1))≤height p ∧
    s=repeatCons 1 (znth (lengths v) ((q-channels p)/(height p+1))-(q-channels p)%(height p+1)) 0)

/-- `𝚺ᴬ₁` formula defining `Residual d v q s`. -/
def residualDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “d v q s. ∃ p H a n S, !channelsDef p d ∧ !heightDef H d ∧
    !channelsDef a v ∧ !heightDef n v ∧ !sinkDef S d ∧
    ((q<p ∧ ∃ r, q+r<p ∧ !znthDef 1 a (q+r) ∧
      ∃ k, k≤H ∧ !znthDef k n (q+r) ∧
      ∃ t, !repeatConsDef t 1 (k+1) 0 ∧ !repeatConsDef s 2 r t) ∨
    (p≤q ∧ q<S ∧ ∃ u, !subDef u q p ∧ ∃ i, !divDef i u (H+1) ∧
      ∃ j, !remDef j u (H+1) ∧ !znthDef 1 a i ∧
      ∃ k, !znthDef k n i ∧ j≤k ∧ k≤H ∧
      ∃ m, !subDef m k j ∧ !repeatConsDef s 1 m 0))”
instance residual_defined : 𝚺ᴬ₁-Relation₄[V] Residual via residualDef := .mk fun _ => by
  simp [residualDef,Residual,eq_comm]
instance residual_definable : 𝚺ᴬ₁-Relation₄[V] Residual := residual_defined.to_definable

/-- Unfolding `Residual` at a prefix state `q < channels p`. -/
@[simp] theorem residual_prefix (p v q s : V) (hq : q<channels p) : Residual p v q s ↔
    ∃ r, q+r<channels p ∧ znth (activity v) (q+r)=1 ∧
      znth (lengths v) (q+r)≤height p ∧
      s=repeatCons 2 r (repeatCons 1 (znth (lengths v) (q+r)+1) 0) := by
  simp [Residual,hq,not_le.mpr hq]

/-- Unfolding `Residual` at a zero-run state `zeroState p i j`. -/
@[simp] theorem residual_zero (p v i j s : V) (hi : i<channels p) (hj : j≤height p) :
    Residual p v (zeroState p i j) s ↔ znth (activity v) i=1 ∧
      j≤znth (lengths v) i ∧ znth (lengths v) i≤height p ∧
      s=repeatCons 1 (znth (lengths v) i-j) 0 := by
  have hp : channels p≤zeroState p i j := by simp [zeroState,add_assoc]
  simp [Residual,not_lt.mpr hp,hp,zeroState_lt p i j hi hj,
    zeroState_div p i j hj,zeroState_mod p i j hj]

/-- The sink state accepts no remaining suffix. -/
@[simp] theorem residual_sink (p v s : V) : ¬Residual p v (sink p) s := by
  simp [Residual,not_lt.mpr (p_le_sink p)]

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

/-- Derivative at a prefix state `q < channels p` on input bit `0` (tape symbol
`1`): transitions to `zeroState p q 0`. -/
theorem residual_prefix_one (p v q s : V) (hq : q<channels p) :
    Residual p v q (1 ∷ s) ↔ Residual p v (zeroState p q 0) s := by
  rw [residual_prefix p v q _ hq, residual_zero p v q 0 s hq (by simp)]
  simp only [cons_one_pattern]
  simp [hq]

/-- Derivative at a prefix state `q < channels p` on input bit `1` (tape symbol
`2`): matches `advance p q 1` (either `q + 1` or `sink p`). -/
theorem residual_prefix_two (p v q s : V) (hq : q<channels p) :
    Residual p v q (2 ∷ s) ↔ Residual p v (advance p q 1) s := by
  rw [advance_prefix p q 1 hq]
  simp only [ite_true]
  rw [residual_prefix p v q _ hq]
  by_cases hnext : q+1<channels p
  · rw [ite_eq_left hnext,residual_prefix p v (q+1) s hnext]
    constructor
    · rintro ⟨r,hr,hv,hn,hs⟩
      obtain ⟨k,hkr,htail⟩ := (cons_two_pattern (znth (lengths v) (q+r)) r s).mp hs
      subst r
      exact ⟨k,by simpa [add_assoc,add_comm,add_left_comm] using hr,
        by simpa [add_assoc,add_comm,add_left_comm] using hv,
        by simpa [add_assoc,add_comm,add_left_comm] using hn,
        by simpa [add_assoc,add_comm,add_left_comm] using htail⟩
    · rintro ⟨r,hr,hv,hn,hs⟩
      refine ⟨r+1,by simpa [add_assoc,add_comm,add_left_comm] using hr,
        by simpa [add_assoc,add_comm,add_left_comm] using hv,
        by simpa [add_assoc,add_comm,add_left_comm] using hn,?_⟩
      apply (cons_two_pattern _ (r+1) s).mpr
      exact ⟨r,rfl,by simpa [add_assoc,add_comm,add_left_comm] using hs⟩
  · rw [ite_eq_right hnext]
    simp only [residual_sink,iff_false]
    rintro ⟨r,hr,_,_,hs⟩
    obtain ⟨k,rfl,_⟩ := (cons_two_pattern _ r s).mp hs
    apply hnext
    exact lt_of_le_of_lt (by simp) hr

/-- Derivative at a zero-run state `zeroState p i j` on input bit `0` (tape
symbol `1`): matches `advance p (zeroState p i j) 0`. -/
theorem residual_zero_one (p v i j s : V) (hi : i<channels p) (hj : j≤height p) :
    Residual p v (zeroState p i j) (1 ∷ s) ↔
      Residual p v (advance p (zeroState p i j) 0) s := by
  rw [advance_zero p i j 0 hi hj]
  simp only [zero_ne_one,ite_false]
  rw [residual_zero p v i j _ hi hj]
  by_cases hnext : j<height p
  · rw [ite_eq_left hnext,residual_zero p v i (j+1) s hi (succ_le_iff_lt.mpr hnext)]
    by_cases hjn : j<znth (lengths v) i
    · have hle := le_of_lt hjn
      have hsle := succ_le_iff_lt.mpr hjn
      simp [hle,hsle,cons_one_repeat _ j s hjn]
    · have hnl : znth (lengths v) i≤j := not_lt.mp hjn
      have hns : ¬j+1≤znth (lengths v) i := not_le.mpr (lt_succ_iff_le.mpr hnl)
      simp [hns,tsub_eq_zero_iff_le.mpr hnl]
  · rw [ite_eq_right hnext]
    simp only [residual_sink,iff_false]
    rintro ⟨_,hjn,hnh,hs⟩
    have hnj : znth (lengths v) i≤j := le_trans hnh (not_lt.mp hnext)
    simp [tsub_eq_zero_iff_le.mpr hnj] at hs

/-- Derivative at a zero-run state `zeroState p i j` on input bit `1` (tape
symbol `2`): rejects on both sides since no `1` may appear inside the trailing
`0`-run. -/
theorem residual_zero_two (p v i j s : V) (hi : i<channels p) (hj : j≤height p) :
    Residual p v (zeroState p i j) (2 ∷ s) ↔
      Residual p v (advance p (zeroState p i j) 1) s := by
  rw [advance_zero p i j 1 hi hj]
  simp [residual_zero p v i j _ hi hj, cons_two_repeat]

/-- At the initial state `0`, `Residual p v 0 (input x)` agrees with
`vectorLanguage p v x` on every raw input code `x` (including malformed codes). -/
theorem residual_initial (p v x : V) : Residual p v 0 (input x) ↔
    vectorLanguage.Evalb ![p,v,x] := by
  by_cases hp : 0<channels p
  · rw [residual_prefix p v 0 _ hp,vectorLanguage_eval]
    simp only [zero_add,input_testWord_iff,VectorLanguage]
  · have hp0 : channels p=0 := le_antisymm (le_of_not_gt hp) (by simp)
    simp [Residual,sink,vectorLanguage_eval,VectorLanguage,hp0]

/-- Semantic evaluation of `residualDef` in any `IΣ₁` model. -/
@[simp] theorem residualDef_eval (p v q s : V) :
    residualDef.val.Evalb ![p,v,q,s] ↔ Residual p v q s := by simp

/-- Base case (empty remaining suffix `0`): `Residual p v q 0` holds iff
`output p v q = 1` for every in-range state `q < count p`. -/
theorem residual_nil (p v q : V) (hq : q<count p) :
    Residual p v q 0 ↔ output p v q=1 := by
  rcases state_cases p q hq with hp | ⟨i,hi,j,hj,rfl⟩ | rfl
  · rw [residual_prefix p v q 0 hp,output_prefix p v q hp]
    simp only [zero_ne_pattern,and_false,exists_const,zero_ne_one]
  · rw [residual_zero p v i j 0 hi hj,output_zero p v i j hi hj]
    have he : (0 : V)=repeatCons 1 (znth (lengths v) i-j) 0 ↔ znth (lengths v) i≤j := by
      rw [eq_comm,repeatCons_eq_zero]
      simp only [and_true,tsub_eq_zero_iff_le]
    rw [he]
    constructor
    · rintro ⟨ha,hjn,_,hnj⟩
      have heq := le_antisymm hjn hnj
      simp [heq,ha]
    · intro ho
      have hh : j=znth (lengths v) i ∧ znth (activity v) i=1 := by
        by_contra hn
        simp [hn] at ho
      rcases hh with ⟨rfl,ha⟩
      exact ⟨ha,le_refl _,hj,le_refl _⟩
  · simp

/-- Single-symbol Brzozowski derivative for `Residual`: consuming binary tape
symbol `b + 1` (`b < 2`) from any state `q < count p` advances control to
`advance p q b`, proved uniformly in `IΣ₁` without external word induction. -/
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

/-- PA internalization of both `residual_nil` and `residual_cons` uniformly
over all model parameters and states `q < count p`. -/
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
`input x` is equivalent to `vectorLanguage p v x` for every raw input `x`. -/
theorem pa_residual_initial : Peano ⊢ (“∀ p v x s,
    !inputDef.val s x →
    (!residualDef.val p v 0 s ↔ !vectorLanguage p v x)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  suffices h : ∀ p v x s : M, s=input x →
      (Residual p v 0 s ↔ vectorLanguage.Evalb ![p,v,x]) by
    simpa [models_iff, Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
      Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three] using h
  rintro p v x s rfl
  exact residual_initial p v x

end PNP.ArithmeticRectangularResidual
