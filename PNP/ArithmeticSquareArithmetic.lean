import PNP.ArithmeticInput
import PNP.SquareCompiler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetized Square Automaton Transitions and Outputs (`PNP.ArithmeticSquareArithmetic`)

This module defines the `IΣ₁`-definable state space, transition function
`advance`, and acceptance bit `output` of the square DFA compiler for finite
unions of fixed-height diagonal test words `testWord i p = 1^i 0^(p+1)`
(`i < p`, indexed by a single HFS activity bit vector `v`):

- There are `count p = sink p + 1 = (p + 1)^2` active control states
  (`count_square`, where `sink p = p * (p + 2)`), partitioning cleanly
  (`state_cases`) into:
  1. `p` prefix states `q < p` counting leading `1`s,
  2. `p * (p + 1)` zero-run states `zeroState p i j = p + i * (p + 1) + j`
     (`i < p`, `j ≤ p`) counting `j + 1` trailing `0`s after `i` leading `1`s,
  3. the absorbing rejecting state `sink p`.
- At end of input, `output p v (zeroState p i j)` accepts (`1`) iff `j = p`
  (so exactly `p + 1` zeros were read) and `znth v i = 1`.

**Scope boundary:** This module defines the automaton arithmetic and its
`𝚺ᴬ₀`/`𝚺ᴬ₁` graphs. Program row compilation lives in `ArithmeticSquareRows`,
residual languages in `ArithmeticSquareResidual`, standard correspondence in
`ArithmeticSquareCorrespondence`, and PA execution in `ArithmeticSquareExecution`.
-/
namespace PNP.ArithmeticSquareRows
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticMachine

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Index of the absorbing sink state `p * (p + 2) = p + p * (p + 1)`. -/
noncomputable def sink (p : V) : V := p * (p + 2)

/-- Total number of non-halting control states `sink p + 1 = (p + 1)^2` (also
the index of the dedicated halt row). -/
noncomputable def count (p : V) : V := sink p + 1

/-- Control state label `p + i * (p + 1) + j` representing `i` leading `1`s
followed by `j + 1` trailing `0`s (`i < p`, `j ≤ p`). -/
noncomputable def zeroState (p i j : V) : V := p + i * (p + 1) + j

/-- Deterministic transition function on input bit `b ∈ {0, 1}` for the square
DFA: counts leading `1`s up to `p - 1`, enters `zeroState p q 0` on the first
`0`, counts up to `p + 1` zeros along `zeroState p i j`, and routes all other
transitions to `sink p`. -/
noncomputable def advance (p q b : V) : V :=
  if q < p then
    if b = 1 then (if q + 1 < p then q + 1 else sink p) else zeroState p q 0
  else if q < sink p then
    if b = 1 then sink p else if (q - p) % (p + 1) < p then q + 1 else sink p
  else sink p

/-- Acceptance bit (`1` = accept, `0` = reject) of state `q` at end of input:
accepts iff `q = zeroState p i p` (so `p + 1` trailing zeros were seen) and
channel `i` is marked active (`znth v i = 1`). -/
noncomputable def output (p v q : V) : V :=
  if p ≤ q ∧ q < sink p ∧ (q-p) % (p+1) = p ∧ znth v ((q-p)/(p+1)) = 1
  then 1 else 0

/-- `𝚺ᴬ₀` graph formula defining `z = sink p`. -/
def sinkDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma “z p. z=p*(p+2)”

/-- `𝚺ᴬ₀` graph formula defining `z = count p`. -/
def countDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma “z p. z=p*(p+2)+1”

/-- `𝚺ᴬ₀` graph formula defining `z = zeroState p i j`. -/
def zeroStateDef : 𝚺ᴬ₀.Semisentence 4 := .mkSigma “z p i j. z=p+i*(p+1)+j”
instance sink_defined : 𝚺ᴬ₀-Function₁[V] sink via sinkDef := .mk fun _ => by simp [sinkDef, sink]
instance count_defined : 𝚺ᴬ₀-Function₁[V] count via countDef := .mk fun _ => by simp [countDef, count, sink]
instance zeroState_defined : 𝚺ᴬ₀-Function₃[V] zeroState via zeroStateDef := .mk fun _ => by simp [zeroStateDef, zeroState]
instance sink_definable : 𝚺ᴬ₀-Function₁[V] sink := sink_defined.to_definable
instance count_definable : 𝚺ᴬ₀-Function₁[V] count := count_defined.to_definable
instance zeroState_definable : 𝚺ᴬ₀-Function₃[V] zeroState := zeroState_defined.to_definable

/-- `𝚺ᴬ₁` graph formula defining `z = advance p q b`. -/
def advanceDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z p q b. ∃ r, !subDef r q p ∧ ∃ m, !remDef m r (p+1) ∧
    ((q<p ∧ ((b=1 ∧ ((q+1<p ∧ z=q+1) ∨ (¬q+1<p ∧ z=p*(p+2)))) ∨
      (b≠1 ∧ z=p+q*(p+1)))) ∨
    (¬q<p ∧ q<p*(p+2) ∧ ((b=1 ∧ z=p*(p+2)) ∨
      (b≠1 ∧ ((m<p ∧ z=q+1) ∨ (¬m<p ∧ z=p*(p+2)))))) ∨
    (¬q<p ∧ ¬q<p*(p+2) ∧ z=p*(p+2)))”
instance advance_defined : 𝚺ᴬ₁-Function₃[V] advance via advanceDef := .mk fun w => by
  by_cases hq : w 2 < w 1 <;> by_cases hb : w 3=1 <;>
    by_cases hs : w 2+1<w 1 <;> by_cases ht : w 2<w 1*(w 1+2) <;>
    by_cases hm : (w 2-w 1)%(w 1+1)<w 1 <;>
    simp [advanceDef, advance, sink, zeroState, hq, hb, hs, ht, hm, -not_lt]
instance advance_definable : 𝚺ᴬ₁-Function₃[V] advance := advance_defined.to_definable

/-- `𝚺ᴬ₁` graph formula defining `z = output p v q`. -/
def outputDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z p v q. ∃ r, !subDef r q p ∧ ∃ m, !remDef m r (p+1) ∧
    ∃ i, !divDef i r (p+1) ∧ ∃ b, !znthDef b v i ∧
    (((p≤q ∧ q<p*(p+2) ∧ m=p ∧ b=1) ∧ z=1) ∨
      (¬(p≤q ∧ q<p*(p+2) ∧ m=p ∧ b=1) ∧ z=0))”
instance output_defined : 𝚺ᴬ₁-Function₃[V] output via outputDef := .mk fun _ => by
  simp [outputDef, output, sink]
  simp only [← not_lt]
  split_ifs <;> tauto
instance output_definable : 𝚺ᴬ₁-Function₃[V] output := output_defined.to_definable

/-- `p ≤ sink p` for all `p` in `V`. -/
theorem p_le_sink (p : V) : p ≤ sink p := by
  have h : (1 : V) ≤ p+2 := by simp [← one_add_one_eq_two, ← add_assoc]
  simpa [sink] using Arithmetic.mul_le_mul_left (a := p) h

/-- The active control-state count equals `(p + 1)^2` (hence "square"). -/
theorem count_square (p : V) : count p = (p+1)^2 := by unfold count sink; ring

/-- Every square automaton has at least one control state (`0 < count p`). -/
@[simp] theorem count_pos (p : V) : 0 < count p := by simp [count]

/-- Every valid zero-run state `zeroState p i j` (`i < p`, `j ≤ p`) lies
strictly below `sink p`. -/
theorem zeroState_lt (p i j : V) (hi : i<p) (hj : j≤p) : zeroState p i j < sink p := by
  have hm := Arithmetic.mul_le_mul_right (a := p+1) (succ_le_iff_lt.mpr hi)
  calc
    zeroState p i j = p+i*(p+1)+j := rfl
    _ < p+i*(p+1)+(p+1) := add_lt_add_of_le_of_lt (by rfl) (lt_succ_iff_le.mpr hj)
    _ = p+(i+1)*(p+1) := by ring
    _ ≤ p+p*(p+1) := add_le_add (by rfl) hm
    _ = sink p := by unfold sink; ring

/-- Integer division by `p + 1` recovers the channel index `i` from
`zeroState p i j - p`. -/
@[simp] theorem zeroState_div (p i j : V) (hj : j≤p) :
    (zeroState p i j-p)/(p+1)=i := by
  simp only [zeroState, add_assoc, add_sub_self']
  exact div_mul_add i (p+1) (lt_succ_iff_le.mpr hj)

/-- Remainder modulo `p + 1` recovers the zero count `j` from
`zeroState p i j - p`. -/
@[simp] theorem zeroState_mod (p i j : V) (hj : j≤p) :
    (zeroState p i j-p)%(p+1)=j := by
  simp only [zeroState, add_assoc, add_sub_self']
  exact mod_mul_add_of_lt i (p+1) (lt_succ_iff_le.mpr hj)

/-- `sink p` is absorbing under `advance`. -/
@[simp] theorem advance_sink (p b : V) : advance p (sink p) b = sink p := by
  simp [advance, not_lt.mpr (p_le_sink p)]

/-- `sink p` always rejects (`output = 0`). -/
@[simp] theorem output_sink (p v : V) : output p v (sink p) = 0 := by simp [output]

/-- Transition rule from a prefix state `i < p`. -/
@[simp] theorem advance_prefix (p i b : V) (hi : i<p) :
    advance p i b = if b=1 then (if i+1<p then i+1 else sink p) else zeroState p i 0 := by
  simp [advance, hi]

/-- Prefix states always reject at end of input (`output = 0`). -/
@[simp] theorem output_prefix (p v i : V) (hi : i<p) : output p v i=0 := by
  simp [output, not_le.mpr hi]

/-- Transition rule from a zero-run state `zeroState p i j` (`i < p`, `j ≤ p`). -/
@[simp] theorem advance_zero (p i j b : V) (hi : i<p) (hj : j≤p) :
    advance p (zeroState p i j) b =
      if b=1 then sink p else if j<p then zeroState p i (j+1) else sink p := by
  have hp : p ≤ zeroState p i j := by simp [zeroState, add_assoc]
  simp only [advance, not_lt.mpr hp, ite_false, zeroState_lt p i j hi hj, ite_true,
    zeroState_mod p i j hj]
  simp [zeroState, add_assoc]

/-- Acceptance bit at `zeroState p i j`: `1` iff `j = p` and `znth v i = 1`. -/
@[simp] theorem output_zero (p v i j : V) (hi : i<p) (hj : j≤p) :
    output p v (zeroState p i j) = if j=p ∧ znth v i=1 then 1 else 0 := by
  have hp : p ≤ zeroState p i j := by simp [zeroState, add_assoc]
  simp [output, hp, zeroState_lt p i j hi hj, zeroState_mod p i j hj, zeroState_div p i j hj]

/-- `advance p q b` always remains within `< count p`. -/
theorem advance_lt (p q b : V) : advance p q b < count p := by
  have hp := p_le_sink p
  have hs : sink p < count p := by simp [count]
  unfold advance
  split
  next hq =>
    split
    · split
      · exact lt_trans (by assumption) (lt_of_le_of_lt hp hs)
      · exact hs
    · exact lt_trans (zeroState_lt p q 0 hq (by simp)) hs
  next =>
    split
    · split
      · exact hs
      · split
        · exact lt_succ_iff_le.mpr (succ_le_iff_lt.mpr (by assumption))
        · exact hs
    · exact hs

/-- Exhaustive trichotomy for in-range control labels `q < count p`: a prefix
state `q < p`, a zero-run state `zeroState p i j` (`i < p`, `j ≤ p`), or
`sink p`. -/
theorem state_cases (p q : V) (hq : q<count p) :
    q<p ∨ (∃ i<p, ∃ j≤p, q=zeroState p i j) ∨ q=sink p := by
  by_cases hp : q<p
  · exact Or.inl hp
  right
  have hps : p≤q := not_lt.mp hp
  have hqs : q≤sink p := lt_succ_iff_le.mp hq
  rcases lt_or_eq_of_le hqs with hlt | he
  · left
    have hsub : q-p<p*(p+1) := by
      apply (Arithmetic.tsub_lt_iff_left hps).mpr
      simpa only [sink, show p*(p+1)+p=p*(p+2) by ring] using hlt
    refine ⟨(q-p)/(p+1), div_lt_of_lt_mul hsub, (q-p)%(p+1),
      lt_succ_iff_le.mp (mod_lt _ (by simp)), ?_⟩
    unfold zeroState
    rw [add_assoc, mul_comm ((q-p)/(p+1)), div_add_mod]
    simpa [add_comm] using (sub_add_self_of_le hps).symm
  · exact Or.inr he

/-- `output p v q` is always Boolean (`< 2`). -/
theorem output_lt (p v q : V) : output p v q < 2 := by unfold output; split_ifs <;> simp


end PNP.ArithmeticSquareRows
