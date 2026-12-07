import PNP.ArithmeticCoding
import Foundation.FirstOrder.Arithmetic.HFS.Vec

/-!
# Arithmetized Instruction Lookup for Binary Machines (`PNP.ArithmeticMachine`)

This module defines the `Σ₁` model-level instruction table lookup
`instruction e q a` directly on the unchanged `Encodable` natural-number
representation of `PNP.BinaryMachine.Program`.

Because Foundation's cons-coded arithmetic vectors (`∷`, `len`, `nth`) share the
exact pairing layout of Mathlib's `Encodable` instance for `List`, a two-level
program table `List (List (Nat × Nat))` can be queried directly inside any `IΣ₁`
model `V` without re-encoding programs. Missing rows or out-of-range symbols
yield `0` (`none`), while valid entries yield `code + 1` (`some code`).

**Scope boundary:** This module covers only static instruction lookup and its
agreement with `BinaryMachine.lookup` on standard programs. Input tape
conversion (`ArithmeticInput`), state transitions (`ArithmeticExecution`), and
bounded evaluation (`ArithmeticEvaluator`) are defined separately.
-/
namespace PNP.ArithmeticMachine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Looks up the encoded instruction for program code `e`, state label `q`, and
tape symbol tag `a ∈ {0, 1, 2}` in any `IΣ₁` model `V`. Returns `0` when the
state row or symbol entry is out of range (`none`), and `code + 1` when present
(`some code`, where `code` packs `(nextLabel, opcode)`). -/
noncomputable def instruction (e q a : V) : V :=
  if q < len e ∧ a < 3 ∧ a < len (nth e q) then nth (nth e q) a + 1 else 0

/-- `𝚺ᴬ₁` graph formula defining `z = instruction e q a`. -/
def instructionDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z e q a. ∃ l, !lenDef l e ∧ ∃ r, !nthDef r e q ∧
    ∃ m, !lenDef m r ∧ ∃ j, !nthDef j r a ∧
    ((q < l ∧ a < 3 ∧ a < m ∧ z = j + 1) ∨
      (¬(q < l ∧ a < 3 ∧ a < m) ∧ z = 0))”

instance instruction_defined : 𝚺ᴬ₁-Function₃[V] instruction via instructionDef := .mk fun v => by
  simp [instructionDef, instruction]
  split_ifs <;> simp_all only [← not_lt] <;> tauto

instance instruction_definable : 𝚺ᴬ₁-Function₃[V] instruction := instruction_defined.to_definable

/-- PA proves that `instructionDef` is total and single-valued across all
(including nonstandard) program codes, state labels, and symbol tags, directly
over the existing program numbering. -/
theorem pa_instruction_total_functional : Peano ⊢
    (“∀ e, ∀ q, ∀ a, ∃ z, !instructionDef.val z e q a ∧
      ∀ z', !instructionDef.val z' e q a → z' = z” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro W _ _
  simp [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_four]

/-- Literal agreement between Mathlib's `Encodable.encode (a :: xs)` and
Foundation's arithmetic cons operation `∷` on `Nat`. -/
theorem encode_list_cons {α : Type*} [Encodable α] (a : α) (xs : List α) :
    (Encodable.encode (a :: xs) : Nat) = (Encodable.encode a ∷ Encodable.encode xs : Nat) := by
  simp [Encodable.encode, Encodable.encodeList, adjoin_def, nat_pair_eq]

/-- `Encodable.encode` maps the empty list to `0`. -/
@[simp] theorem encode_list_nil {α : Type*} [Encodable α] :
    Encodable.encode ([] : List α) = 0 := rfl

/-- Foundation's arithmetic vector length `len` recovers `xs.length` on any
`Encodable`-encoded list. -/
@[simp] theorem len_encode_list {α : Type*} [Encodable α] (xs : List α) :
    len (Encodable.encode xs : Nat) = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [encode_list_cons, len_adjoin, ih]; rfl

/-- Foundation's arithmetic indexing `nth` recovers `Encodable.encode xs[i]` for
every in-bounds index `i < xs.length`. -/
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

/-- Standard correspondence on `Nat`: `instruction` on `Encodable.encode p`
exactly reproduces `Encodable.encode (BinaryMachine.lookup p q a)`, preserving
missing-row / out-of-range failures (`0`) rather than conflating them with zero
instructions. -/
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
