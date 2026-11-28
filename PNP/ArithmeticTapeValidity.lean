import PNP.ArithmeticEvaluator
import PNP.ArithmeticRunLaws

/-! Tape-symbol validity for arbitrary initialized programs and arbitrary
arithmetic-model fuel. Missing/invalid instructions and terminal states remain
absorbing under the existing semantics. Control labels are intentionally not
restricted: an empty program may fail at its initial lookup. -/
namespace PNP.ArithmeticTapeValidity
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticExecution PNP.ArithmeticInput PNP.ArithmeticEvaluator
open PNP.ArithmeticRunLaws

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Both Boolean symbols and blank are permitted inside a tape vector. -/
def TapeValid (s : V) : Prop := ∀ i < len s, s.[i] < 3

def tapeValidDef : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “s. ∃ l, !lenDef l s ∧ ∀ i < l, ∃ b, !nthDef b s i ∧ b<3”
instance tapeValid_defined : 𝚺ᴬ₁-Predicate[V] TapeValid via tapeValidDef :=
  .mk fun _ => by simp [tapeValidDef,TapeValid]
instance tapeValid_definable : 𝚺ᴬ₁-Predicate[V] TapeValid := tapeValid_defined.to_definable

/-- No restriction on the control label is part of tape validity. -/
def ConfigValid (s : V) : Prop :=
  head s < 3 ∧ TapeValid (leftTape s) ∧ TapeValid (rightTape s)

def configValidDef : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “s. ∃ h l r, !headDef h s ∧ !leftDef l s ∧ !rightDef r s ∧
    h<3 ∧ !tapeValidDef l ∧ !tapeValidDef r”
instance configValid_defined : 𝚺ᴬ₁-Predicate[V] ConfigValid via configValidDef :=
  .mk fun _ => by simp [configValidDef,ConfigValid]
instance configValid_definable : 𝚺ᴬ₁-Predicate[V] ConfigValid := configValid_defined.to_definable

@[simp] theorem tapeValid_nil : TapeValid (0 : V) := by simp [TapeValid]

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

theorem tapeValid_head (s : V) (hs : TapeValid s) : fstIdx s<3 := by
  rcases nil_or_adjoin s with rfl | ⟨a,s,rfl⟩
  · simp [fstIdx,pi₁_zero]
  · simpa using (tapeValid_cons a s).mp hs |>.1

theorem tapeValid_tail (s : V) (hs : TapeValid s) : TapeValid (sndIdx s) := by
  rcases nil_or_adjoin s with rfl | ⟨a,s,rfl⟩
  · simp [sndIdx,pi₂_zero]
  · simpa using (tapeValid_cons a s).mp hs |>.2

@[simp] theorem configValid_state (q l h r : V) :
    ConfigValid (state q l h r) ↔ h<3 ∧ TapeValid l ∧ TapeValid r := by
  simp [ConfigValid]

/-- Every ordinary tape action preserves the alphabet. Invalid opcodes leave
all fields fixed; writes use exactly the existing tags 0,1,2. -/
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

/-- This includes missing rows, invalid successors/opcodes, and halt cases;
no hypothesis about the current control label is imposed. -/
theorem next_valid (e s : V) (hs : ConfigValid s) : ConfigValid (next e s) := by
  unfold next
  split
  · exact hs
  · split
    · exact action_valid _ _ s hs
    · exact hs

theorem input_valid (x : V) : TapeValid (input x) := by
  intro i hi
  have h := input_symbol x i (by simpa using hi)
  rcases h with h | h <;> rw [h] <;> norm_num

theorem init_valid (x : V) : ConfigValid (init x) := by
  exact (configValid_state _ _ _ _).mpr
    ⟨tapeValid_head _ (input_valid x), tapeValid_nil, tapeValid_tail _ (input_valid x)⟩

/-- Internal arithmetic induction applies to all model fuel, not merely to
standard iteration counts. Arbitrary valid initial tapes are allowed. -/
theorem run_valid (e s t : V) (hs : ConfigValid s) : ConfigValid (run e s t) := by
  induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using hs
  case succ t ih => simpa only [run_succ] using next_valid e _ ih

theorem initialized_run_valid (e x t : V) : ConfigValid (run e (init x) t) :=
  run_valid e (init x) t (init_valid x)

/-- Actual PA assurance sentence for the existing initialized evaluator.
It does not assert rejection/typed decoding of every arbitrary raw state. -/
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
