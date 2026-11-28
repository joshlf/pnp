import PNP.ArithmeticEvaluator
import PNP.ArithmeticRunLaws

/-!
# Tape-Symbol Alphabet Invariant (`PNP.ArithmeticTapeValidity`)

This module proves that every configuration reachable from `init x` under
`ArithmeticExecution.run` keeps all tape symbols—the head cell and every entry
of the left and right tape vectors—within the 3-symbol alphabet `{0, 1, 2}`
(`TapeValid` / `ConfigValid`), uniformly for arbitrary `IΣ₁` programs, inputs,
and possibly nonstandard fuel (`initialized_run_valid`,
`pa_initialized_run_valid`).

**Scope boundary:** `ConfigValid` intentionally places no restriction on the
control state label `label s`, because an empty or short program may validly
start at state `0` and immediately absorb on a missing lookup. This module
does not assert typed decoding or rejection of arbitrary uninitialized raw
states.
-/
namespace PNP.ArithmeticTapeValidity
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticExecution PNP.ArithmeticInput PNP.ArithmeticEvaluator
open PNP.ArithmeticRunLaws

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A cons-coded tape vector `s` is valid iff every entry lies in the 3-symbol
alphabet `{0, 1, 2}` (blank, `false`, `true`). -/
def TapeValid (s : V) : Prop := ∀ i < len s, s.[i] < 3

/-- `𝚺ᴬ₁` formula defining `TapeValid s`. -/
def tapeValidDef : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “s. ∃ l, !lenDef l s ∧ ∀ i < l, ∃ b, !nthDef b s i ∧ b<3”
instance tapeValid_defined : 𝚺ᴬ₁-Predicate[V] TapeValid via tapeValidDef :=
  .mk fun _ => by simp [tapeValidDef,TapeValid]
instance tapeValid_definable : 𝚺ᴬ₁-Predicate[V] TapeValid := tapeValid_defined.to_definable

/-- A packed configuration `s` has valid tape contents iff `head s < 3` and
both `leftTape s` and `rightTape s` satisfy `TapeValid`. The control label is
deliberately unconstrained. -/
def ConfigValid (s : V) : Prop :=
  head s < 3 ∧ TapeValid (leftTape s) ∧ TapeValid (rightTape s)

/-- `𝚺ᴬ₁` formula defining `ConfigValid s`. -/
def configValidDef : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “s. ∃ h l r, !headDef h s ∧ !leftDef l s ∧ !rightDef r s ∧
    h<3 ∧ !tapeValidDef l ∧ !tapeValidDef r”
instance configValid_defined : 𝚺ᴬ₁-Predicate[V] ConfigValid via configValidDef :=
  .mk fun _ => by simp [configValidDef,ConfigValid]
instance configValid_definable : 𝚺ᴬ₁-Predicate[V] ConfigValid := configValid_defined.to_definable

/-- The empty tape vector `0` is vacuously `TapeValid`. -/
@[simp] theorem tapeValid_nil : TapeValid (0 : V) := by simp [TapeValid]

/-- Consing a symbol `a` onto tape `s` is `TapeValid` iff `a < 3` and
`TapeValid s`. -/
@[simp] theorem tapeValid_cons (a s : V) : TapeValid (a ∷ s) ↔ a<3 ∧ TapeValid s := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h 0 (by simp)
    · intro i hi
      simpa using h (i+1) (by simpa using hi)
  · rintro ⟨ha,hs⟩ i hi
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · simpa using ha
    · simpa using hs i (by simpa using hi)

/-- Popping the head symbol (`fstIdx s`, defaulting to blank `0` on empty tape)
from a valid tape produces a valid symbol `< 3`. -/
theorem tapeValid_head (s : V) (hs : TapeValid s) : fstIdx s<3 := by
  rcases nil_or_adjoin s with rfl | ⟨a,s,rfl⟩
  · simp [fstIdx,pi₁_zero]
  · simpa using (tapeValid_cons a s).mp hs |>.1

/-- Dropping the head symbol (`sndIdx s`, staying `0` on empty tape) from a
valid tape yields a valid tape. -/
theorem tapeValid_tail (s : V) (hs : TapeValid s) : TapeValid (sndIdx s) := by
  rcases nil_or_adjoin s with rfl | ⟨a,s,rfl⟩
  · simp [sndIdx,pi₂_zero]
  · simpa using (tapeValid_cons a s).mp hs |>.2

/-- Unfolding `ConfigValid` on an explicit packed `state q l h r`. -/
@[simp] theorem configValid_state (q l h r : V) :
    ConfigValid (state q l h r) ↔ h<3 ∧ TapeValid l ∧ TapeValid r := by
  simp [ConfigValid]

/-- Every tape action preserves `ConfigValid`: moves shift valid cells between
head and tape halves, writes install tags `0`, `1`, or `2`, and non-active
opcodes leave the configuration unchanged. -/
theorem action_valid (q op s : V) (hs : ConfigValid s) : ConfigValid (action q op s) := by
  obtain ⟨hh,hl,hr⟩ := hs
  unfold action
  split_ifs
  · exact (configValid_state _ _ _ _).mpr
      ⟨tapeValid_head _ hl, tapeValid_tail _ hl, (tapeValid_cons _ _).mpr ⟨hh,hr⟩⟩
  · exact (configValid_state _ _ _ _).mpr
      ⟨tapeValid_head _ hr, (tapeValid_cons _ _).mpr ⟨hh,hl⟩, tapeValid_tail _ hr⟩
  · exact (configValid_state _ _ _ _).mpr ⟨by norm_num,hl,hr⟩
  · exact (configValid_state _ _ _ _).mpr ⟨by norm_num,hl,hr⟩
  · exact (configValid_state _ _ _ _).mpr ⟨by norm_num,hl,hr⟩
  · exact ⟨hh,hl,hr⟩

/-- Single-step preservation of `ConfigValid` under `next e`, including
missing rows, out-of-range labels, invalid opcodes, and halt instructions,
with no assumption on the control label. -/
theorem next_valid (e s : V) (hs : ConfigValid s) : ConfigValid (next e s) := by
  unfold next
  split
  · exact hs
  · split
    · exact action_valid _ _ s hs
    · exact hs

/-- Every converted input tape `input x` satisfies `TapeValid` (in fact all its
entries are `1` or `2`). -/
theorem input_valid (x : V) : TapeValid (input x) := by
  intro i hi
  have h := input_symbol x i (by simpa using hi)
  rcases h with h | h <;> rw [h] <;> norm_num

/-- Every initialized machine configuration `init x` satisfies `ConfigValid`. -/
theorem init_valid (x : V) : ConfigValid (init x) := by
  exact (configValid_state _ _ _ _).mpr
    ⟨tapeValid_head _ (input_valid x), tapeValid_nil, tapeValid_tail _ (input_valid x)⟩

/-- `IΣ₁` induction lifts `next_valid` to `run e s t` for every valid starting
configuration `s` and every (possibly nonstandard) fuel `t`. -/
theorem run_valid (e s t : V) (hs : ConfigValid s) : ConfigValid (run e s t) := by
  induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using hs
  case succ t ih => simpa only [run_succ] using next_valid e _ ih

/-- Every configuration reachable by running program `e` from `init x` for any
fuel `t` has valid tape symbols. -/
theorem initialized_run_valid (e x t : V) : ConfigValid (run e (init x) t) :=
  run_valid e (init x) t (init_valid x)

/-- PA theorem internalizing `initialized_run_valid`: every state reached from
`initDef` via `runDef` satisfies `configValidDef`. Does not claim typed
decoding of arbitrary uninitialized states. -/
theorem pa_initialized_run_valid : Peano ⊢
    (“∀ e x t s u, !initDef.val s x → !runDef.val u t e s →
      !configValidDef.val u” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  suffices h : ∀ e x t s u : M, s=init x → u=run e s t → ConfigValid u by
    simpa [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_two,
      Matrix.fun_eq_vec_four] using h
  rintro e x t s u rfl rfl
  exact initialized_run_valid e x t

end PNP.ArithmeticTapeValidity
