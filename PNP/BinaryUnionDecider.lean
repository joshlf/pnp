import PNP.FramedCallCandidate
import PNP.BinaryUnionRelocation
import PNP.BinaryUnionBounds

/-!
# Prefix-dispatched union decider for the baseline plus a fixed finite table

This module verifies `PNP.FramedCallCandidate.unionProgram S`, which places a
single prefix-dispatch state in front of two relocated `PNP.BinaryMachine`
programs:

- `baseProgram`, which decides `PNP.BoundedAcceptance.baseline` on inputs whose
  leading symbol is not `some true`;
- `finiteProgram S`, which decides membership in a fixed finite list `S` of
  `true`-prefixed words.

Because `PNP.CodedTableMachine.tableCode` enumerates finite-automaton states
classically, `finiteProgram` and `code` are `noncomputable`: these theorems
establish fixed-table existence and concrete runtime bounds under clock
`2^(5 * x.length + 19)`, not an effective uniform table compiler.
-/
namespace PNP.BinaryUnionDecider
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinarySubroutineComposition
open PNP.FramedCallCandidate (unionProgram)
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

/-- Shorthand for the concrete baseline decider program from
`PNP.ExternalInitializerCandidate`. -/
abbrev baseProgram := PNP.ExternalInitializerCandidate.baselineProgram
/-- Decoded finite-table program recognizing the fixed finite word list `S`.
Noncomputable because `PNP.CodedTableMachine.tableCode` uses classical state
enumeration. -/
noncomputable def finiteProgram (S : List Word) : Program :=
  decodeProgram (PNP.CodedTableMachine.tableCode S)
/-- Entry dispatch row at state `0`: rewrites the head symbol unchanged
(opcodes `3`/`4`/`5` for `none`/`some false`/`some true`) while branching to
state `1` (the relocated `baseProgram`) on blank or `false` and to
`1 + baseProgram.length` (the relocated `finiteProgram S`) on `true`. -/
def dispatchRow : List Instruction := [(1,3),(1,4),(1+baseProgram.length,5)]

/-- The baseline decider table is nonempty, so state `1` is in bounds inside
`unionProgram S`. -/
theorem baseline_positive : 0<baseProgram.length := by
  rw [PNP.ExternalInitializerTableFacts.baseline_program_length]
  decide

/-- The decoded finite-table program for any list `S` is nonempty, so its
relocated entry state `1 + baseProgram.length` is in bounds inside `unionProgram S`. -/
theorem finite_positive (S : List Word) : 0<(finiteProgram S).length := by
  simp only [finiteProgram,PNP.CodedTableMachine.tableCode,PNP.CodedTableMachine.code,
    decodeProgram_encode,PNP.CodedTableMachine.program_length]
  omega

/-- Exact state count of `unionProgram S`: one dispatch row plus the lengths
of `baseProgram` and `finiteProgram S`. -/
theorem program_length (S : List Word) :
    (unionProgram S).length=1+baseProgram.length+(finiteProgram S).length := by
  simp only [unionProgram,finiteProgram,List.length_append,List.length_cons,List.length_nil,
    relocate_length]

/-- Expresses `unionProgram S` as `baseProgram` linked after `[dispatchRow]`
and before the relocated `finiteProgram S`, matching the relocation lemma
interface in `PNP.BinaryUnionRelocation`. -/
theorem baseline_linked (S : List Word) : unionProgram S=
    linked [dispatchRow] baseProgram (relocate (1+baseProgram.length) (finiteProgram S)) := by
  simp only [unionProgram,linked,dispatchRow,finiteProgram,List.length_cons,List.length_nil,List.append_assoc]

/-- Expresses `unionProgram S` as `finiteProgram S` linked after
`[dispatchRow] ++ relocate 1 baseProgram`, matching `PNP.BinaryUnionRelocation`. -/
theorem finite_linked (S : List Word) : unionProgram S=
    linked ([dispatchRow]++relocate 1 baseProgram) (finiteProgram S) [] := by
  simp only [unionProgram,linked,dispatchRow,finiteProgram,List.length_append,List.length_cons,
    List.length_nil,relocate_length,List.append_nil]

/-- Lookup at dispatch state `0` routes `some true` to `1 + baseProgram.length`
and every other symbol to `1`, with write opcode `Encodable.encode a + 3`
preserving symbol `a`. -/
theorem dispatch_lookup (S : List Word) (a : Symbol) : lookup (unionProgram S) 0 a=
    some (if a=some true then 1+baseProgram.length else 1,Encodable.encode a+3) := by
  cases a with
  | none => rfl
  | some a => cases a <;> rfl

/-- The single dispatcher transition leaves the tape `t` unchanged while
switching control from state `0` to `1 + baseProgram.length` on `some true`
and to `1` otherwise. -/
theorem dispatch_step (S : List Word) (t : TapeData) : step (unionProgram S) (0,t)=
    some (if t.2.1=some true then 1+baseProgram.length else 1,t) := by
  have hb : 1<(unionProgram S).length := by
    rw [program_length]; have := baseline_positive; omega
  have hf : 1+baseProgram.length<(unionProgram S).length := by
    rw [program_length]; have := finite_positive S; omega
  rcases t with ⟨L,a,R⟩
  cases a with
  | none =>
    simp only [step,dispatch_lookup]
    change (if 1<(unionProgram S).length then some (1,L,none,R) else none)=some (1,L,none,R)
    simp only [hb,↓reduceIte]
  | some a =>
    cases a with
    | false =>
      simp only [step,dispatch_lookup]
      change (if 1<(unionProgram S).length then some (1,L,some false,R) else none)=some (1,L,some false,R)
      simp only [hb,↓reduceIte]
    | true =>
      simp only [step,dispatch_lookup]
      change (if 1+baseProgram.length<(unionProgram S).length then
        some (1+baseProgram.length,L,some true,R) else none)=some (1+baseProgram.length,L,some true,R)
      simp only [hf,↓reduceIte]

/-- On any input whose first symbol is not `some true`, `unionProgram S`
dispatches into the relocated baseline decider and halts with
`some (PNP.BoundedAcceptance.baseline x)` within `2^(5*x.length + 19)` steps. -/
theorem baseline_branch (S : List Word) (x : Word)
    (hx : (initial x).2.2.1≠some true) :
    evaluate (unionProgram S) x (2^(5*x.length+19))=
      some (PNP.BoundedAcceptance.baseline x) := by
  obtain ⟨t,ht,c,hc,ho⟩ := PNP.BinaryUnionRelocation.successful_trace [dispatchRow]
    baseProgram (relocate (1+baseProgram.length) (finiteProgram S)) x _ _
    (PNP.BinaryExternalDecider.evaluates x)
  rw [←baseline_linked] at hc ho
  have hd : step (unionProgram S) (initial x)=some (shiftConfig 1 (initial x)) := by
    have h := dispatch_step S (initial x).2
    simp only [hx,↓reduceIte] at h
    exact h
  apply (evaluate_spec _ _ _ _).mpr
  refine ⟨t+1,?_,c,Executes.next hd hc,ho⟩
  have hb := PNP.BinaryUnionBounds.baseline_clock x.length
  omega

/-- On any input starting with `some true`, `unionProgram S` dispatches into
the relocated finite-table decider and halts with `some (decide (x ∈ S))`
within `2^(5*x.length + 19)` steps. -/
theorem finite_branch (S : List Word) (x : Word)
    (hx : (initial x).2.2.1=some true) :
    evaluate (unionProgram S) x (2^(5*x.length+19))=some (decide (x∈S)) := by
  have he : evaluate (finiteProgram S) x (x.length+1)=some (decide (x∈S)) :=
    PNP.CodedTableMachine.tableCode_correct S x _ le_rfl
  obtain ⟨t,ht,c,hc,ho⟩ := PNP.BinaryUnionRelocation.successful_trace
    ([dispatchRow]++relocate 1 baseProgram) (finiteProgram S) [] x _ _ he
  rw [←finite_linked] at hc ho
  simp only [List.length_append,List.length_cons,List.length_nil,relocate_length] at hc
  have hd : step (unionProgram S) (initial x)=
      some (shiftConfig (1+baseProgram.length) (initial x)) := by
    have h := dispatch_step S (initial x).2
    simp only [hx,↓reduceIte] at h
    exact h
  apply (evaluate_spec _ _ _ _).mpr
  refine ⟨t+1,?_,c,Executes.next hd hc,ho⟩
  have hb := PNP.BinaryUnionBounds.table_clock x.length
  omega

/-- Correctness of `unionProgram S` as a clocked Boolean decider for
`finiteOracle baseline S`: the disjointness hypothesis
`hS : ∀ q ∈ S, ∃ z, q = true :: z` ensures `S` only modifies the `true`-prefixed
domain where `baseline` is identically `false`, so the two branches agree with
the bitwise union on every word `x` within `2^(5*x.length + 19)` transitions. -/
theorem evaluates (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z) (x : Word) :
    evaluate (unionProgram S) x (2^(5*x.length+19))=
      some (PNP.OracleTapeMachine.finiteOracle PNP.BoundedAcceptance.baseline S x) := by
  cases x with
  | nil =>
    have hn : ([]:Word)∉S := by
      intro h; obtain ⟨z,hz⟩ := hS [] h; cases hz
    simpa only [PNP.OracleTapeMachine.finiteOracle,List.contains_eq_mem,hn,decide_false,Bool.or_false] using
      baseline_branch S [] (by decide)
  | cons b x =>
    cases b with
    | false =>
      have hn : false::x∉S := by
        intro h; obtain ⟨z,hz⟩ := hS (false::x) h; cases hz
      simpa only [PNP.OracleTapeMachine.finiteOracle,List.contains_eq_mem,hn,decide_false,Bool.or_false] using
        baseline_branch S (false::x) (by simp [initial])
    | true =>
      simpa only [PNP.OracleTapeMachine.finiteOracle,List.contains_eq_mem,PNP.BoundedAcceptance.baseline_prefix_one,
        Bool.false_or] using finite_branch S (true::x) rfl

/-- Natural-number program code for `unionProgram S` (noncomputable via
`finiteProgram S`). -/
noncomputable def code (S : List Word) : Nat := Encodable.encode (unionProgram S)

/-- Clocked evaluation through the coded interpreter `evalCode (code S)` decides
`finiteOracle baseline S` within `2^(5*x.length + 19)` steps whenever every word
in `S` begins with `true`. -/
theorem code_evaluates (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z) (x : Word) :
    evalCode (code S) x (2^(5*x.length+19))=
      some (PNP.OracleTapeMachine.finiteOracle PNP.BoundedAcceptance.baseline S x) := by
  simpa only [code,evalCode_encode] using evaluates S hS x

/-- Direct Mathlib `Turing.TM0` transition theorem: on any input `x`, the
compiled `unionProgram S` machine halts in at most `2^(5*x.length + 19)` actual
`TM0` transitions with the oracle bit `finiteOracle baseline S x` under the head. -/
theorem actual_moves (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z) (x : Word) :
    ∃ t≤2^(5*x.length+19), ∃ final,
      Executes (Turing.TM0.step (machine (unionProgram S))) (Turing.TM0.init (x.map some)) t final ∧
      Turing.TM0.step (machine (unionProgram S)) final=none ∧
      final.Tape.head=some (PNP.OracleTapeMachine.finiteOracle PNP.BoundedAcceptance.baseline S x) :=
  evaluate_actual_transitions _ x _ (evaluates S hS x)

end PNP.BinaryUnionDecider
