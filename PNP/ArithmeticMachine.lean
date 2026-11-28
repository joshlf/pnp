import PNP.ArithmeticCoding
import Foundation.FirstOrder.Arithmetic.HFS.Vec

/-! Model-level numerical instruction lookup for the unchanged program code.
Foundation's cons-coded vectors use the very same pairing layout as Encodable
lists. HFS input sequences remain a separate representation. -/
namespace PNP.ArithmeticMachine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Zero is a missing instruction; code+1 is a present (next-label,opcode)
instruction. Tape symbols are the three tags 0,1,2. -/
noncomputable def instruction (e q a : V) : V :=
  if q < len e ∧ a < 3 ∧ a < len (nth e q) then nth (nth e q) a + 1 else 0

def instructionDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z e q a. ∃ l, !lenDef l e ∧ ∃ r, !nthDef r e q ∧
    ∃ m, !lenDef m r ∧ ∃ j, !nthDef j r a ∧
    ((q < l ∧ a < 3 ∧ a < m ∧ z = j + 1) ∨
      (¬(q < l ∧ a < 3 ∧ a < m) ∧ z = 0))”

instance instruction_defined : 𝚺ᴬ₁-Function₃[V] instruction via instructionDef := .mk fun v => by
  simp [instructionDef, instruction]
  split_ifs <;> simp_all only [← not_lt] <;> tauto

instance instruction_definable : 𝚺ᴬ₁-Function₃[V] instruction := instruction_defined.to_definable

/-- Uniform instruction graph totality and functionality, not only standard
numeral instances. No decoding of a different program numbering is inserted. -/
theorem pa_instruction_total_functional : Peano ⊢
    (“∀ e, ∀ q, ∀ a, ∃ z, !instructionDef.val z e q a ∧
      ∀ z', !instructionDef.val z' e q a → z' = z” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro W _ _
  simp [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_four]

/-- Literal correspondence between the arithmetic cons layout and the
existing natural-number list encoding. -/
theorem encode_list_cons {α : Type*} [Encodable α] (a : α) (xs : List α) :
    (Encodable.encode (a :: xs) : Nat) = (Encodable.encode a ∷ Encodable.encode xs : Nat) := by
  simp [Encodable.encode, Encodable.encodeList, adjoin_def, nat_pair_eq]

@[simp] theorem encode_list_nil {α : Type*} [Encodable α] :
    Encodable.encode ([] : List α) = 0 := rfl

@[simp] theorem len_encode_list {α : Type*} [Encodable α] (xs : List α) :
    len (Encodable.encode xs : Nat) = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [encode_list_cons, len_adjoin, ih]; rfl

theorem nth_encode_list {α : Type*} [Encodable α] (xs : List α) (i : Nat)
    (h : i < xs.length) :
    nth (Encodable.encode xs : Nat) i = Encodable.encode xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
      cases i with
      | zero => rw [encode_list_cons, nth_adjoin_zero]; rfl
      | succ i =>
          rw [encode_list_cons, nth_adjoin_succ]
          exact ih i (by simpa using h)

/-- Standard correspondence for every actual finite numerical program, with
failure/success preserved rather than treating missing rows as zero rows. -/
theorem instruction_encode (p : PNP.BinaryMachine.Program) (q : Nat)
    (a : PNP.BinaryMachine.Symbol) :
    instruction (Encodable.encode p) q (Encodable.encode a) =
      Encodable.encode (PNP.BinaryMachine.lookup p q a) := by
  have ha : Encodable.encode a < 3 := by cases a with
    | none => decide
    | some b => cases b <;> decide
  by_cases hq : q < p.length
  · have hr := nth_encode_list p q hq
    by_cases hi : Encodable.encode a < (p[q]).length
    · have hn := nth_encode_list (p[q]) (Encodable.encode a) hi
      simp [instruction, len_encode_list, hq, hr, hi, hn, PNP.BinaryMachine.lookup]
      exact ha
    · simp [instruction, len_encode_list, hq, hr, hi, PNP.BinaryMachine.lookup]
  · simp [instruction, len_encode_list, hq, PNP.BinaryMachine.lookup]

end PNP.ArithmeticMachine
