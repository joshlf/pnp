import PNP.ArithmeticInput
import PNP.SquareCompiler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetized Rectangular Automaton Transitions and Outputs (`PNP.ArithmeticRectangularArithmetic`)

This module defines the `IΣ₁`-definable state space, transition function
`advance`, and acceptance bit `output` of the rectangular DFA compiler for
finite unions of diagonal test words `1^i 0^(n_i + 1)` with `i < p` and
`n_i ≤ H`:

- The dimension pair `d = ⟪p, H⟫` supplies `channels d = p` and `height d = H`;
  the payload pair `v = ⟪a, n⟫` supplies the HFS activity vector `activity v = a`
  and per-channel length vector `lengths v = n`.
- The `count d = sink d + 1` active control states (where `sink d = p + p * (H + 1)`)
  partition cleanly (`state_cases`) into:
  1. prefix states `q < p` counting leading `1`s,
  2. zero-run states `zeroState d i j = p + i * (H + 1) + j` (`i < p`, `j ≤ H`)
     recording `i` leading `1`s followed by `j + 1` trailing `0`s, and
  3. an absorbing rejecting state `sink d`.
- On blank (end of input), `output d v (zeroState d i j)` accepts (`1`) iff
  `j = znth (lengths v) i` and `znth (activity v) i = 1`.

**Scope boundary:** This module defines the automaton arithmetic and its
`𝚺ᴬ₀`/`𝚺ᴬ₁` graphs. Compilation into cons-coded `BinaryMachine` rows lives in
`ArithmeticRectangularRows`, residual languages in `ArithmeticRectangularResidual`,
and PA execution correctness in `ArithmeticRectangularExecution`.
-/
set_option maxHeartbeats 600000
namespace PNP.ArithmeticRectangularRows
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticMachine

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Number of channels `p = π₁ d` packed into a dimension pair `d = ⟪p, H⟫`. -/
noncomputable def channels (d : V) : V := π₁ d

/-- Maximum per-channel zero-run height `H = π₂ d` packed into `d = ⟪p, H⟫`. -/
noncomputable def height (d : V) : V := π₂ d

/-- HFS activity bit vector `a = π₁ v` packed into a table payload `v = ⟪a, n⟫`. -/
noncomputable abbrev activity (v : V) : V := channels v

/-- HFS per-channel length vector `n = π₂ v` packed into a table payload
`v = ⟪a, n⟫`. -/
noncomputable abbrev lengths (v : V) : V := height v

/-- Index of the absorbing sink state `p + p * (H + 1)`, immediately after the
`p` prefix states and `p * (H + 1)` zero-run states. -/
noncomputable def sink (p : V) : V := channels p + channels p * (height p + 1)

/-- Total number of non-halting control states `sink p + 1` (also the label of
the dedicated halt row in the compiled program). -/
noncomputable def count (p : V) : V := sink p + 1

/-- Control state label `p + i * (H + 1) + j` representing `i` leading `1`s
followed by `j + 1` trailing `0`s (for `i < channels p`, `j ≤ height p`). -/
noncomputable def zeroState (p i j : V) : V := channels p + i * (height p + 1) + j

/-- Deterministic transition function on input bit `b ∈ {0, 1}` for the
rectangular DFA: increments the prefix counter on `1`, enters `zeroState p q 0`
on the first `0`, increments `j` inside `zeroState` up to `height p` on `0`,
and routes all out-of-pattern transitions to `sink p`. -/
noncomputable def advance (p q b : V) : V :=
  if q < channels p then
    if b = 1 then (if q + 1 < channels p then q + 1 else sink p) else zeroState p q 0
  else if q < sink p then
    if b = 1 then sink p else if (q - channels p) % (height p + 1) < height p then q + 1 else sink p
  else sink p

/-- Acceptance bit (`1` = accept, `0` = reject) of control state `q` at end of
input: accepts iff `q = zeroState p i j` with `j = znth (lengths v) i` and
`znth (activity v) i = 1`. -/
noncomputable def output (p v q : V) : V :=
  if channels p ≤ q ∧ q < sink p ∧ (q-channels p) % (height p+1) = znth (lengths v) ((q-channels p)/(height p+1)) ∧ znth (activity v) ((q-channels p)/(height p+1)) = 1
  then 1 else 0

/-- `𝚺ᴬ₀` graph formula for `channels` (first pairing projection). -/
def channelsDef : 𝚺ᴬ₀.Semisentence 2 := pi₁Def

/-- `𝚺ᴬ₀` graph formula for `height` (second pairing projection). -/
def heightDef : 𝚺ᴬ₀.Semisentence 2 := pi₂Def
instance channels_defined : 𝚺ᴬ₀-Function₁[V] channels via channelsDef := pi₁_defined
instance height_defined : 𝚺ᴬ₀-Function₁[V] height via heightDef := pi₂_defined
instance channels_definable : 𝚺ᴬ₀-Function₁[V] channels := channels_defined.to_definable
instance height_definable : 𝚺ᴬ₀-Function₁[V] height := height_defined.to_definable

/-- `𝚺ᴬ₁` graph formula defining `z = sink d`. -/
def sinkDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “z d. ∃ p H, !channelsDef p d ∧ !heightDef H d ∧ z=p+p*(H+1)”

/-- `𝚺ᴬ₁` graph formula defining `z = count d`. -/
def countDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “z d. ∃ s, !sinkDef s d ∧ z=s+1”

/-- `𝚺ᴬ₁` graph formula defining `z = zeroState d i j`. -/
def zeroStateDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z d i j. ∃ p H, !channelsDef p d ∧ !heightDef H d ∧ z=p+i*(H+1)+j”
instance sink_defined : 𝚺ᴬ₁-Function₁[V] sink via sinkDef := .mk fun _ => by simp [sinkDef,sink]
instance count_defined : 𝚺ᴬ₁-Function₁[V] count via countDef := .mk fun _ => by simp [countDef,count]
instance zeroState_defined : 𝚺ᴬ₁-Function₃[V] zeroState via zeroStateDef := .mk fun _ => by simp [zeroStateDef,zeroState]
instance sink_definable : 𝚺ᴬ₁-Function₁[V] sink := sink_defined.to_definable
instance count_definable : 𝚺ᴬ₁-Function₁[V] count := count_defined.to_definable
instance zeroState_definable : 𝚺ᴬ₁-Function₃[V] zeroState := zeroState_defined.to_definable

/-- `𝚺ᴬ₁` graph formula defining `z = advance d q b`. -/
def advanceDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z d q b. ∃ p H S, !channelsDef p d ∧ !heightDef H d ∧ !sinkDef S d ∧
    ∃ r, !subDef r q p ∧ ∃ m, !remDef m r (H+1) ∧
    ((q<p ∧ ((b=1 ∧ ((q+1<p ∧ z=q+1) ∨ (¬q+1<p ∧ z=S))) ∨
      (b≠1 ∧ z=p+q*(H+1)))) ∨
    (¬q<p ∧ q<S ∧ ((b=1 ∧ z=S) ∨
      (b≠1 ∧ ((m<H ∧ z=q+1) ∨ (¬m<H ∧ z=S))))) ∨
    (¬q<p ∧ ¬q<S ∧ z=S))”
instance advance_defined : 𝚺ᴬ₁-Function₃[V] advance via advanceDef := .mk fun w => by
  by_cases hq : w 2 < channels (w 1) <;> by_cases hb : w 3=1 <;>
    by_cases hs : w 2+1<channels (w 1) <;> by_cases ht : w 2<sink (w 1) <;>
    by_cases hm : (w 2-channels (w 1))%(height (w 1)+1)<height (w 1) <;>
    simp [advanceDef, advance, zeroState, hq, hb, hs, ht, hm, -not_lt]
instance advance_definable : 𝚺ᴬ₁-Function₃[V] advance := advance_defined.to_definable

/-- `𝚺ᴬ₁` graph formula defining `z = output d v q`. -/
def outputDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z d v q. ∃ p H S a n, !channelsDef p d ∧ !heightDef H d ∧ !sinkDef S d ∧
    !channelsDef a v ∧ !heightDef n v ∧
    ∃ r, !subDef r q p ∧ ∃ m, !remDef m r (H+1) ∧
    ∃ i, !divDef i r (H+1) ∧ ∃ b k, !znthDef b a i ∧ !znthDef k n i ∧
    (((p≤q ∧ q<S ∧ m=k ∧ b=1) ∧ z=1) ∨
      (¬(p≤q ∧ q<S ∧ m=k ∧ b=1) ∧ z=0))”
instance output_defined : 𝚺ᴬ₁-Function₃[V] output via outputDef := .mk fun _ => by
  simp [outputDef, output, activity, lengths, channels, height]
  simp only [← not_lt]
  split_ifs <;> tauto
instance output_definable : 𝚺ᴬ₁-Function₃[V] output := output_defined.to_definable

/-- The channel count never exceeds the sink index (`channels p ≤ sink p`). -/
theorem p_le_sink (p : V) : channels p ≤ sink p := by simp [sink]

/-- Every rectangular automaton has at least one control state (`0 < count p`). -/
@[simp] theorem count_pos (p : V) : 0 < count p := by simp [count]

/-- Every valid zero-run state `zeroState p i j` (`i < channels p`,
`j ≤ height p`) lies strictly below `sink p`. -/
theorem zeroState_lt (p i j : V) (hi : i<channels p) (hj : j≤height p) : zeroState p i j < sink p := by
  have hm := Arithmetic.mul_le_mul_right (a := height p+1) (succ_le_iff_lt.mpr hi)
  calc
    zeroState p i j = channels p+i*(height p+1)+j := rfl
    _ < channels p+i*(height p+1)+(height p+1) := add_lt_add_of_le_of_lt (by rfl) (lt_succ_iff_le.mpr hj)
    _ = channels p+(i+1)*(height p+1) := by ring
    _ ≤ channels p+channels p*(height p+1) := add_le_add (by rfl) hm
    _ = sink p := by unfold sink; ring

/-- Integer division by `height p + 1` recovers the channel coordinate `i` from
`zeroState p i j - channels p`. -/
@[simp] theorem zeroState_div (p i j : V) (hj : j≤height p) :
    (zeroState p i j-channels p)/(height p+1)=i := by
  simp only [zeroState, add_assoc, add_sub_self']
  exact div_mul_add i (height p+1) (lt_succ_iff_le.mpr hj)

/-- Remainder modulo `height p + 1` recovers the zero-count coordinate `j` from
`zeroState p i j - channels p`. -/
@[simp] theorem zeroState_mod (p i j : V) (hj : j≤height p) :
    (zeroState p i j-channels p)%(height p+1)=j := by
  simp only [zeroState, add_assoc, add_sub_self']
  exact mod_mul_add_of_lt i (height p+1) (lt_succ_iff_le.mpr hj)

/-- `sink p` is absorbing under `advance`. -/
@[simp] theorem advance_sink (p b : V) : advance p (sink p) b = sink p := by
  simp [advance, not_lt.mpr (p_le_sink p)]

/-- `sink p` always rejects (`output = 0`). -/
@[simp] theorem output_sink (p v : V) : output p v (sink p) = 0 := by simp [output]

/-- Transition rule from a prefix state `i < channels p`. -/
@[simp] theorem advance_prefix (p i b : V) (hi : i<channels p) :
    advance p i b = if b=1 then (if i+1<channels p then i+1 else sink p) else zeroState p i 0 := by
  simp [advance, hi]

/-- Prefix states always reject at end of input (`output = 0`), since every
accepted test word contains at least one trailing `0`. -/
@[simp] theorem output_prefix (p v i : V) (hi : i<channels p) : output p v i=0 := by
  simp [output, not_le.mpr hi]

/-- Transition rule from a zero-run state `zeroState p i j` (`i < channels p`,
`j ≤ height p`): `1` sends to `sink p`; `0` advances to `zeroState p i (j + 1)`
if `j < height p` and to `sink p` otherwise. -/
@[simp] theorem advance_zero (p i j b : V) (hi : i<channels p) (hj : j≤height p) :
    advance p (zeroState p i j) b =
      if b=1 then sink p else if j<height p then zeroState p i (j+1) else sink p := by
  have hp : channels p ≤ zeroState p i j := by simp [zeroState, add_assoc]
  simp only [advance, not_lt.mpr hp, ite_false, zeroState_lt p i j hi hj, ite_true,
    zeroState_mod p i j hj]
  simp [zeroState, add_assoc]

/-- Acceptance bit at `zeroState p i j`: `1` iff `j = znth (lengths v) i` and
`znth (activity v) i = 1`. -/
@[simp] theorem output_zero (p v i j : V) (hi : i<channels p) (hj : j≤height p) :
    output p v (zeroState p i j) = if j=znth (lengths v) i ∧ znth (activity v) i=1 then 1 else 0 := by
  have hp : channels p ≤ zeroState p i j := by simp [zeroState, add_assoc]
  simp [output, hp, zeroState_lt p i j hi hj, zeroState_mod p i j hj, zeroState_div p i j hj]

/-- `advance p q b` always lands in the valid control-state range `< count p`. -/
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

/-- Exhaustive trichotomy for in-range control labels `q < count p`: either a
prefix state `q < channels p`, a zero-run state `zeroState p i j` (`i < channels p`,
`j ≤ height p`), or `sink p`. -/
theorem state_cases (p q : V) (hq : q<count p) :
    q<channels p ∨ (∃ i<channels p, ∃ j≤height p, q=zeroState p i j) ∨ q=sink p := by
  by_cases hp : q<channels p
  · exact Or.inl hp
  right
  have hps : channels p≤q := not_lt.mp hp
  have hqs : q≤sink p := lt_succ_iff_le.mp hq
  rcases lt_or_eq_of_le hqs with hlt | he
  · left
    have hsub : q-channels p<channels p*(height p+1) := by
      apply (Arithmetic.tsub_lt_iff_left hps).mpr
      simpa only [sink, show channels p*(height p+1)+channels p=channels p+channels p*(height p+1) by ring] using hlt
    refine ⟨(q-channels p)/(height p+1), div_lt_of_lt_mul hsub, (q-channels p)%(height p+1),
      lt_succ_iff_le.mp (mod_lt _ (by simp)), ?_⟩
    unfold zeroState
    rw [add_assoc, mul_comm ((q-channels p)/(height p+1)), div_add_mod]
    simpa [add_comm] using (sub_add_self_of_le hps).symm
  · exact Or.inr he

/-- `output p v q` is always Boolean (`< 2`). -/
theorem output_lt (p v q : V) : output p v q < 2 := by unfold output; split_ifs <;> simp


end PNP.ArithmeticRectangularRows
