import PNP.ArithmeticEvaluator
import Mathlib.Logic.Equiv.List

/-!
# Standard-Model Correspondence with `BinaryMachine` (`PNP.ArithmeticCorrespondence`)

This module proves that on the standard natural numbers `Nat`, the arithmetized
machine layer (`ArithmeticExecution`, `ArithmeticEvaluator`) agrees verbatim
with the external `BinaryMachine` and `CodedClockedFamily` semantics under the
existing `Encodable` numbering—with no renumbering of programs or clocks and no
conflation of timeout/failure with a Boolean answer:

- Configuration packing and projections (`state_encode`, `label_encode`,
  `leftTape_encode`, `head_encode`, `rightTape_encode`).
- Single-step action, transition, observation, and bounded iteration
  (`action_encode`, `next_encode`, `observe_encode`, `run_encode`,
  `observe_run_encode`, `run_decodeProgram`).
- Input initialization, full bounded evaluation, and the clocked candidate
  relation (`init_encodeWord`, `evaluate_encodeWord`,
  `evaluate_code_encodeWord`, `relation_index_encodeWord`, `relation_run`),
  plus recovery of actual `Turing.TM0.step` transitions
  (`evaluate_actual_transitions`).

**Scope boundary:** All theorems here establish agreement in the standard model
`Nat`; this module does not assert an internalized PA proof of compiler
correctness.
-/
namespace PNP.ArithmeticCorrespondence
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticMachine PNP.BinaryMachine

/-- On `Nat`, `fstIdx` on an `Encodable`-encoded tape list recovers the encoded
head symbol (defaulting to `none` = `0` on the empty list). -/
@[simp] theorem fstIdx_encode_list (xs : List Symbol) :
    fstIdx (encode xs : Nat) = encode (xs.head?.getD none) := by
  cases xs with
  | nil => simp [fstIdx, pi_one_nat]
  | cons a xs => rw [ArithmeticMachine.encode_list_cons]; simp

/-- On `Nat`, `sndIdx` on an `Encodable`-encoded list recovers the encoded tail. -/
@[simp] theorem sndIdx_encode_list {α : Type*} [Encodable α] (xs : List α) :
    sndIdx (encode xs : Nat) = encode xs.tail := by
  cases xs with
  | nil => simp [sndIdx, pi_two_nat]
  | cons a xs => rw [ArithmeticMachine.encode_list_cons]; simp

/-- `decodeProgram` is a right inverse to `Encodable.encode`: every natural
number `e` is a valid code in the existing `List`/`Prod` program numbering. -/
theorem encode_decodeProgram (e : Nat) : encode (decodeProgram e) = e := by
  simp [decodeProgram, Denumerable.decode_eq_ofNat]

/-- Arithmetic `state` packing agrees with `Encodable.encode` on a
`BinaryMachine.Config` tuple `(q, l, h, r)`. -/
@[simp] theorem state_encode (q : Nat) (l : List Symbol) (h : Symbol) (r : List Symbol) :
    ArithmeticExecution.state q (encode l) (encode h) (encode r) = encode (q,l,h,r) := by
  simp [ArithmeticExecution.state, nat_pair_eq, Encodable.encode_prod_val]

/-- `ArithmeticExecution.label` extracts `c.1` from `encode c`. -/
@[simp] theorem label_encode (c : Config) : ArithmeticExecution.label (encode c) = c.1 := by
  rcases c with ⟨q,l,h,r⟩
  rw [←state_encode]
  exact ArithmeticExecution.state_label _ _ _ _

/-- `ArithmeticExecution.leftTape` extracts `encode c.2.1` from `encode c`. -/
@[simp] theorem leftTape_encode (c : Config) :
    ArithmeticExecution.leftTape (encode c) = encode c.2.1 := by
  rcases c with ⟨q,l,h,r⟩
  rw [←state_encode]
  exact ArithmeticExecution.state_left _ _ _ _

/-- `ArithmeticExecution.head` extracts `encode c.2.2.1` from `encode c`. -/
@[simp] theorem head_encode (c : Config) :
    ArithmeticExecution.head (encode c) = encode c.2.2.1 := by
  rcases c with ⟨q,l,h,r⟩
  rw [←state_encode]
  exact ArithmeticExecution.state_head _ _ _ _

/-- `ArithmeticExecution.rightTape` extracts `encode c.2.2.2` from `encode c`. -/
@[simp] theorem rightTape_encode (c : Config) :
    ArithmeticExecution.rightTape (encode c) = encode c.2.2.2 := by
  rcases c with ⟨q,l,h,r⟩
  rw [←state_encode]
  exact ArithmeticExecution.state_right _ _ _ _

/-- Standard-model agreement for a single tape action: `ArithmeticExecution.action`
on `encode c` matches `BinaryMachine.action` (with non-active opcodes absorbing
into `c`). -/
theorem action_encode (q op : Nat) (c : Config) :
    ArithmeticExecution.action q op (encode c) =
      encode (((BinaryMachine.action op c.2).map (q, ·)).getD c) := by
  simp only [ArithmeticExecution.action, leftTape_encode, head_encode, rightTape_encode,
    fstIdx_encode_list, sndIdx_encode_list]
  by_cases h1 : op = 1
  · simp only [h1, ↓reduceIte, BinaryMachine.action, Option.map_some, Option.getD_some]
    rw [←ArithmeticMachine.encode_list_cons, state_encode]
    rfl
  by_cases h2 : op = 2
  · norm_num [h2, BinaryMachine.action]
    rw [←ArithmeticMachine.encode_list_cons, state_encode]
    rfl
  by_cases h3 : op = 3
  · norm_num [h3, BinaryMachine.action]
    exact state_encode q c.2.1 none c.2.2.2
  by_cases h4 : op = 4
  · norm_num [h4, BinaryMachine.action]
    exact state_encode q c.2.1 (some false) c.2.2.2
  by_cases h5 : op = 5
  · norm_num [h5, BinaryMachine.action]
    exact state_encode q c.2.1 (some true) c.2.2.2
  · norm_num [h1, h2, h3, h4, h5, BinaryMachine.action]
    simp only [OfNat.ofNat, natCast_nat]
    simp_all only [ite_false]

/-- Standard-model agreement for one machine step: `ArithmeticExecution.next`
matches `BinaryMachine.step`, with missing, terminal, and invalid instructions
represented by absorption (`Option.getD c`). -/
theorem next_encode (p : Program) (c : Config) :
    ArithmeticExecution.next (encode p) (encode c) = encode ((step p c).getD c) := by
  simp only [ArithmeticExecution.next, label_encode, head_encode, instruction_encode]
  cases hl : lookup p c.1 c.2.2.1 with
  | none => simp [step, hl]
  | some ins =>
    rcases ins with ⟨q,op⟩
    simp only [encode_some, Encodable.encode_prod_val, encode_nat,
      pi_one_nat, pi_two_nat, len_encode_list, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases hq : q < p.length
    · simpa [hq, step, hl] using action_encode q op c
    · simp [hq, step, hl]

/-- Standard-model agreement for output observation: `ArithmeticExecution.observe`
matches `encode (haltOutput p c)` across all halting, active, blank, and
missing-row cases. -/
theorem observe_encode (p : Program) (c : Config) :
    ArithmeticExecution.observe (encode p) (encode c) = encode (haltOutput p c) := by
  simp only [ArithmeticExecution.observe, label_encode, head_encode, instruction_encode]
  cases hl : lookup p c.1 c.2.2.1 with
  | none => simp [haltOutput, hl]
  | some ins =>
    rcases ins with ⟨q,op⟩
    simp only [encode_some, Encodable.encode_prod_val, encode_nat]
    have hs : sndIdx (Nat.pair q op + 1) = op := by
      simp [sndIdx, pi_two_nat]
    simp only [hs]
    simp only [haltOutput, hl, Option.bind_some]
    by_cases ho : op = 0
    · cases hc : c.2.2.1 with
      | none => simp [ho]
      | some b => cases b <;> norm_num [ho, hc]
    · simp [ho]

/-- Standard-model agreement for `t`-step iteration: `ArithmeticExecution.run`
reaches the exact configuration of `BinaryMachine.boundedRun p t c`, including
absorption after any early halt or invalid transition. -/
theorem run_encode (p : Program) (c : Config) (t : Nat) :
    ArithmeticExecution.run (encode p) (encode c) t = encode (boundedRun p t c).1 := by
  induction t with
  | zero => simp [ArithmeticExecution.run_zero, boundedRun]
  | succ t ih =>
    rw [ArithmeticExecution.run_succ, ih, next_encode, boundedRun_succ]
    cases hs : step p (boundedRun p t c).1 <;> simp [tick, hs]

/-- Combining `run_encode` and `observe_encode`: observing after `t` arithmetic
steps matches `encode (haltOutput p (boundedRun p t c).1)`. -/
theorem observe_run_encode (p : Program) (c : Config) (t : Nat) :
    ArithmeticExecution.observe (encode p) (ArithmeticExecution.run (encode p) (encode c) t) =
      encode (haltOutput p (boundedRun p t c).1) := by
  rw [run_encode, observe_encode]

/-- Code-indexed form of `run_encode` via `decodeProgram`, matching every
natural program code `e`. -/
theorem run_decodeProgram (e : Nat) (c : Config) (t : Nat) :
    ArithmeticExecution.run e (encode c) t = encode (boundedRun (decodeProgram e) t c).1 := by
  simpa only [encode_decodeProgram] using run_encode (decodeProgram e) c t

/-- Standard-model agreement for initialization: `ArithmeticEvaluator.init` on
`encodeWord xs` equals `encode (BinaryMachine.initial xs)`, including `xs = []`. -/
theorem init_encodeWord (xs : Word) :
    ArithmeticEvaluator.init (encodeWord xs : Nat) = encode (initial xs) := by
  simp only [ArithmeticEvaluator.init, ArithmeticInput.input_encodeWord,
    fstIdx_encode_list, sndIdx_encode_list]
  exact state_encode 0 [] ((xs.map some).head?.getD none) (xs.map some).tail

/-- Complete standard-model evaluator agreement between
`ArithmeticEvaluator.evaluate` and `BinaryMachine.evaluate`, including all
timeout and failure cases. -/
theorem evaluate_encodeWord (p : Program) (xs : Word) (t : Nat) :
    ArithmeticEvaluator.evaluate (encode p) (encodeWord xs : Nat) t =
      encode (BinaryMachine.evaluate p xs t) := by
  rw [ArithmeticEvaluator.evaluate, init_encodeWord, observe_run_encode]
  rfl

/-- Code-indexed form of `evaluate_encodeWord`, showing that
`ArithmeticEvaluator.evaluate` preserves `BinaryMachine.evalCode` verbatim. -/
theorem evaluate_code_encodeWord (e : Nat) (xs : Word) (t : Nat) :
    ArithmeticEvaluator.evaluate e (encodeWord xs : Nat) t = encode (evalCode e xs t) := by
  simpa only [encode_decodeProgram, evalCode] using evaluate_encodeWord (decodeProgram e) xs t

/-- On `Nat`, `ArithmeticEvaluator.relation` at packed index `(e, c, k)` and
`encodeWord xs` holds for bit `b` iff `evalCode e xs (c * (xs.length + 1)^k) =
some b`. -/
theorem relation_index_encodeWord (e c k : Nat) (xs : Word) (b : Bool) :
    ArithmeticEvaluator.relation.Evalb ![CodedClockedFamily.index e c k, encodeWord xs, encode b] ↔
      evalCode e xs (c * (xs.length+1)^k) = some b := by
  rw [ArithmeticEvaluator.relation_eval, ArithmeticEvaluator.clock_index_encodeWord,
    ←pack_nat, program_pack, evaluate_code_encodeWord]
  have hb : (encode b : Nat) < 2 := by cases b <;> decide
  simp only [OfNat.ofNat, natCast_nat]
  simp only [hb, true_and]
  change encode (evalCode e xs (c*(xs.length+1)^k)) = encode (some b) ↔ _
  exact Encodable.encode_injective.eq_iff

/-- Unpacked candidate-index correspondence: `ArithmeticEvaluator.relation` at
`w : Nat` matches `CodedClockedFamily.run w xs = some b` with no renumbering
or timeout-as-success fallback. -/
theorem relation_run (w : Nat) (xs : Word) (b : Bool) :
    ArithmeticEvaluator.relation.Evalb ![w, encodeWord xs, encode b] ↔
      CodedClockedFamily.run w xs = some b := by
  have hw : CodedClockedFamily.index w.unpair.1 w.unpair.2.unpair.1 w.unpair.2.unpair.2 = w := by
    simp [CodedClockedFamily.index]
  rw [←hw]
  rw [relation_index_encodeWord, CodedClockedFamily.run_index]

/-- A successful arithmetic evaluation `evaluate e (encodeWord xs) fuel =
encode (some b)` certifies an actual halting `Turing.TM0.step` execution of
`machine (decodeProgram e)` in at most `fuel` machine transitions, ending with
`some b` under the tape head. Interpreter overhead is not counted as target
steps. -/
theorem evaluate_actual_transitions (e : Nat) (xs : Word) (fuel : Nat) (b : Bool)
    (h : ArithmeticEvaluator.evaluate e (encodeWord xs : Nat) fuel = encode (some b)) :
    ∃ t ≤ fuel, ∃ final,
      ClockedSearch.Executes (Turing.TM0.step (machine (decodeProgram e)))
        (Turing.TM0.init (xs.map some)) t final ∧
      Turing.TM0.step (machine (decodeProgram e)) final = none ∧ final.Tape.head = some b := by
  rw [evaluate_code_encodeWord] at h
  exact BinaryMachine.evaluate_actual_transitions (decodeProgram e) xs fuel
    (Encodable.encode_injective h)

end PNP.ArithmeticCorrespondence
