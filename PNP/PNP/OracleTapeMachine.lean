import PNP.BinaryMachine
import PNP.OracleCircuitFresh

/-!
# Concrete Two-Tape Charged Oracle Turing Machines (`PNP.OracleTapeMachine`)

This module defines a numerically encoded two-tape oracle Turing machine with a
work tape and a dedicated query tape, and proves its resource and soundness
properties:

1. **Charged two-tape instruction semantics:** Opcodes `1..5` perform one move
   or write on the work tape, opcodes `6..10` perform one move or write on the
   query tape, opcode `0` halts and reads the Boolean work-tape head, and
   opcode `11` queries the oracle on the contiguous nonblank word starting at
   the query-tape head without modifying either tape.
2. **Exact equivalence with `OracleFuel`:** Direct fueled execution (`run`,
   `evaluate`, `transcript`) agrees identically with `ClockedSearch.run` and
   `OracleFuel.transcript` (`run_corresponds`, `transcript_corresponds`,
   `evalCode_corresponds`).
3. **Charged query-length bound (`transcriptCode_word_length_lt`):** Because
   the query tape starts blank and each ordinary step adds at most one nonblank
   cell (`weight`), every query issued within `fuel` transitions has length
   strictly less than `fuel` (no machine can forge an exponentially long query
   in a single step).
4. **Finite-stage defeat (`coded_stage_defeats`):** Instantiates
   `OracleCircuitFresh.stage_defeats` for concrete encoded programs `e`.

**Scope boundary.** The transition counter counts target-machine steps, not the
Lean interpreter's lookup or arithmetic cost. This module makes no Peano
Arithmetic internalization or oracle-collapse claim (those are proved in
downstream modules).
-/
namespace PNP.OracleTapeMachine
open PNP.OracleCircuit

/-! ## Tape, Machine, and Opcode Semantics -/

/-- Three-symbol tape alphabet shared with `PNP.BinaryMachine` (`none` = blank,
`some false` / `some true` = binary bits). -/
abbrev Symbol := BinaryMachine.Symbol

/-- Finite two-way tape representation shared with `PNP.BinaryMachine`. -/
abbrev Tape := BinaryMachine.TapeData

/-- Pair of `(workTape, queryTape)` carried by a two-tape oracle machine. -/
abbrev Tapes := Tape × Tape

/-- Machine configuration pairing a numeric control state with `(workTape, queryTape)`. -/
abbrev Config := Nat × Tapes

/-- Transition entry `(nextFalseOrOrdinary, nextTrue, opcode)`. For ordinary
opcodes `1..10`, `nextFalseOrOrdinary` is the next state; for query opcode `11`,
the machine branches to `nextTrue` on oracle answer `true` and
`nextFalseOrOrdinary` on `false`. -/
abbrev Instruction := Nat × Nat × Nat

/-- Finite transition table with one row per control state. Each row is indexed
by `3 * encode(workHead) + encode(queryHead)` (9 entries per state). -/
abbrev Program := List (List Instruction)

/-- Empty tape containing only blanks (`none`). -/
def blank : Tape := ([], none, [])

/-- Initial two-tape configuration for `xs`: state `0`, `xs` placed on the work
tape as in `BinaryMachine.initial`, and a completely blank query tape. -/
def initial (xs : Word) : Config := (0, (BinaryMachine.initial xs).2, blank)

/-- Extract the contiguous prefix of nonblank Boolean symbols from a symbol list,
stopping at the first blank (`none`) or end of list. -/
def readQuery : List Symbol → Word
  | [] => []
  | none :: _ => []
  | some b :: xs => b :: readQuery xs

/-- Read the current oracle query word starting at the query tape's head and
continuing rightward until the first blank cell. -/
def queryWord (t : Tape) : Word := readQuery (t.2.1 :: t.2.2)

/-- Look up the instruction for configuration `s` using the 9-entry product
index `3 * encode(workHead) + encode(queryHead)`. -/
def lookup (p : Program) (s : Config) : Option Instruction :=
  (p[s.1]?).bind fun row =>
    row[3 * Encodable.encode s.2.1.2.1 + Encodable.encode s.2.2.2.1]?

/-- Apply an ordinary single-tape opcode: `1..5` act on the work tape and
`6..10` act on the query tape, each reusing one `BinaryMachine.action`
(move left/right or write blank/`false`/`true`). -/
def ordinary (op : Nat) (t : Tapes) : Option Tapes :=
  if op ≤ 5 then (BinaryMachine.action op t.1).map (fun w => (w,t.2))
  else (BinaryMachine.action (op-5) t.2).map (fun q => (t.1,q))

/-- Decode one step of `p` at configuration `s` as an `OracleFuel.Instruction`.
Opcode `0` halts with the work-tape head symbol; opcode `11` queries the oracle
on `queryWord` of the query tape without modifying either tape; opcodes `1..10`
execute one ordinary move/write; missing rows, invalid opcodes, or out-of-range
successors halt with failure (`none`). -/
def machine (p : Program) (s : Config) : OracleFuel.Instruction Config Word :=
  match lookup p s with
  | none => .halt none
  | some ins =>
      if ins.2.2 = 0 then .halt s.2.1.2.1
      else if ins.2.2 = 11 then
        if ins.1 < p.length ∧ ins.2.1 < p.length then
          .query (queryWord s.2.2) (fun b => (if b then ins.2.1 else ins.1, s.2))
        else .halt none
      else if ins.1 < p.length then
        match ordinary ins.2.2 s.2 with
        | none => .halt none
        | some t => .step (ins.1,t)
      else .halt none

/-- Total numeric enumeration of two-tape oracle programs; malformed natural
codes decode to the empty program `[]`. -/
def decodeProgram (e : Nat) : Program :=
  (Encodable.decode (α := Program) e).getD []

/-- Round-trip law: `decodeProgram` recovers `p` from `Encodable.encode p`. -/
@[simp] theorem decodeProgram_encode (p : Program) : decodeProgram (Encodable.encode p) = p := by
  simp [decodeProgram]

/-! ## Direct Fueled Execution and `OracleFuel` Correspondence -/

/-- Direct fueled execution of `p` relative to oracle `A` for at most `t` steps,
stopping immediately on `.halt` without materializing a query tree. -/
def run (p : Program) (A : Word → Bool) : Nat → Config → Config
  | 0, s => s
  | t+1, s => match machine p s with
      | .halt _ => s
      | .step d => run p A t d
      | .query q next => run p A t (next (A q))

/-- Record the exact chronological list of oracle queries issued by `p` on
oracle `A` within `t` steps from configuration `s`. -/
def transcript (p : Program) (A : Word → Bool) : Nat → Config → List Word
  | 0, _ => []
  | t+1, s => match machine p s with
      | .halt _ => []
      | .step d => transcript p A t d
      | .query q next => q :: transcript p A t (next (A q))

/-- Evaluate program `p` on input `xs` with oracle `A` and step budget `fuel`,
returning `some b` iff `p` reaches an explicit halt with `some b` on the work
tape head within `fuel` transitions. -/
def evaluate (p : Program) (A : Word → Bool) (xs : Word) (fuel : Nat) : Option Bool :=
  OracleFuel.output (machine p) (run p A fuel (initial xs))

/-- Evaluate the numerically coded oracle program `e` on `xs` with oracle `A`
and step budget `fuel`. -/
def evalCode (e : Nat) (A : Word → Bool) (xs : Word) (fuel : Nat) : Option Bool :=
  evaluate (decodeProgram e) A xs fuel

/-- Record the oracle query transcript of numerically coded program `e` on `xs`
with oracle `A` and step budget `fuel`. -/
def transcriptCode (e : Nat) (A : Word → Bool) (xs : Word) (fuel : Nat) : List Word :=
  transcript (decodeProgram e) A fuel (initial xs)

/-- `run` returns the exact same final configuration as `ClockedSearch.run`
stepping `OracleFuel.transition (machine p) A`. -/
theorem run_corresponds (p : Program) (A : Word → Bool) (t : Nat) (s : Config) :
    run p A t s = (ClockedSearch.run (OracleFuel.transition (machine p) A) t s).1 := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => cases hm : machine p s <;>
      simp [run, ClockedSearch.run, OracleFuel.transition, hm, ih]

/-- `transcript` agrees identically with `OracleFuel.transcript (machine p)`. -/
theorem transcript_corresponds (p : Program) (A : Word → Bool) (t : Nat) (s : Config) :
    transcript p A t s = OracleFuel.transcript (machine p) A t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => cases hm : machine p s <;>
      simp [transcript, OracleFuel.transcript, hm, ih]

/-- `evalCode` agrees identically with `OracleFuel.evalOracle` on `decodeProgram e`. -/
theorem evalCode_corresponds (e : Nat) (A : Word → Bool) (xs : Word) (fuel : Nat) :
    evalCode e A xs fuel =
      OracleFuel.evalOracle (machine (decodeProgram e)) A (initial xs) fuel := by
  simp [evalCode, evaluate, OracleFuel.evalOracle, run_corresponds]

/-- `transcriptCode` agrees identically with `OracleFuel.transcript` on
`decodeProgram e`. -/
theorem transcriptCode_corresponds (e : Nat) (A : Word → Bool) (xs : Word) (fuel : Nat) :
    transcriptCode e A xs fuel =
      OracleFuel.transcript (machine (decodeProgram e)) A fuel (initial xs) :=
  transcript_corresponds _ _ _ _

/-- A machine given `fuel` steps issues at most `fuel` oracle queries. -/
theorem transcriptCode_length_le (e : Nat) (A : Word → Bool) (xs : Word) (fuel : Nat) :
    (transcriptCode e A xs fuel).length ≤ fuel := by
  rw [transcriptCode_corresponds]
  exact OracleFuel.transcript_length_le _ _ _ _

/-! ## Physical Query-Tape Weight and Charged Query-Length Bounds -/

/-- Count physical nonblank (`some _`) cells in a symbol list, ignoring any
explicit blank padding cells. -/
def cells : List Symbol → Nat
  | [] => 0
  | none :: xs => cells xs
  | some _ :: xs => cells xs + 1

/-- Total number of nonblank cells currently written anywhere on tape `t`. -/
def weight (t : Tape) : Nat := cells t.1 + cells (t.2.1 :: t.2.2)

/-- The contiguous nonblank prefix read by `readQuery` is no longer than the
total number of nonblank cells in the list. -/
theorem readQuery_length_le (xs : List Symbol) : (readQuery xs).length ≤ cells xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases a with
      | none => simp [readQuery, cells]
      | some b => simpa [readQuery, cells] using ih

/-- Any query word read from `t` has length bounded by the tape's nonblank
cell count `weight t`. -/
theorem queryWord_length_le (t : Tape) : (queryWord t).length ≤ weight t :=
  (readQuery_length_le _).trans (Nat.le_add_left _ _)

/-- Moving the head left preserves the total number of nonblank cells on `t`. -/
theorem weight_left (t : Tape) : weight (BinaryMachine.left t) = weight t := by
  obtain ⟨xs,h,ys⟩ := t
  cases xs with
  | nil => cases h <;> simp [weight, BinaryMachine.left, cells]
  | cons a xs => cases a <;> cases h <;>
      simp [weight, BinaryMachine.left, cells] <;> omega

/-- Moving the head right preserves the total number of nonblank cells on `t`. -/
theorem weight_right (t : Tape) : weight (BinaryMachine.right t) = weight t := by
  obtain ⟨xs,h,ys⟩ := t
  cases ys with
  | nil => cases h <;> simp [weight, BinaryMachine.right, cells]
  | cons a ys => cases a <;> cases h <;>
      simp [weight, BinaryMachine.right, cells] <;> omega

/-- Writing a single symbol increases the nonblank cell count by at most `1`. -/
theorem weight_write (b : Symbol) (t : Tape) : weight (BinaryMachine.write b t) ≤ weight t + 1 := by
  obtain ⟨xs,h,ys⟩ := t
  cases b <;> cases h <;> simp [weight, BinaryMachine.write, cells] <;> omega

/-- Any single `BinaryMachine.action` increases a tape's nonblank weight by at
most `1`. -/
theorem action_weight (op : Nat) (t u : Tape) (h : BinaryMachine.action op t = some u) :
    weight u ≤ weight t + 1 := by
  unfold BinaryMachine.action at h
  split at h
  · cases Option.some.inj h; rw [weight_left]; omega
  · split at h
    · cases Option.some.inj h; rw [weight_right]; omega
    · split at h
      · cases Option.some.inj h; exact weight_write _ _
      · split at h
        · cases Option.some.inj h; exact weight_write _ _
        · split at h
          · cases Option.some.inj h; exact weight_write _ _
          · simp at h

/-- Any ordinary two-tape opcode increases the query tape's nonblank weight by
at most `1` (work-tape opcodes leave the query tape unchanged). -/
theorem ordinary_weight (op : Nat) (s t : Tapes) (h : ordinary op s = some t) :
    weight t.2 ≤ weight s.2 + 1 := by
  unfold ordinary at h
  split at h
  · obtain ⟨u, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    change weight s.2 ≤ weight s.2 + 1
    omega
  · obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact action_weight _ _ _ hu

/-- Single-step resource invariant: ordinary steps add at most one nonblank
cell to the query tape, while query instructions inspect only existing query
cells (`q.length ≤ weight s.2.2`) without altering the query tape's weight. -/
theorem machine_resources (p : Program) (s : Config) :
    match machine p s with
    | .halt _ => True
    | .step d => weight d.2.2 ≤ weight s.2.2 + 1
    | .query q next => q.length ≤ weight s.2.2 ∧ ∀ b, weight (next b).2.2 = weight s.2.2 := by
  unfold machine
  cases hl : lookup p s with
  | none => trivial
  | some ins =>
      dsimp only
      by_cases hz : ins.2.2 = 0
      · simp [hz]
      · simp only [hz, ite_false]
        by_cases hq : ins.2.2 = 11
        · simp only [hq, ite_true]
          by_cases hv : ins.1 < p.length ∧ ins.2.1 < p.length
          · simp only [hv]
            exact ⟨queryWord_length_le _, fun _ => rfl⟩
          · simp [hv]
        · simp only [hq, ite_false]
          by_cases hv : ins.1 < p.length
          · simp only [hv, ite_true]
            cases ho : ordinary ins.2.2 s.2 with
            | none => trivial
            | some t => exact ordinary_weight _ _ _ ho
          · simp [hv]

/-- Every query appearing in a `t`-step transcript has length strictly less than
`weight s.2.2 + t`, because the query step itself consumes one unit of fuel and
preceding steps can each add at most one nonblank cell to the query tape. -/
theorem transcript_word_length_le (p : Program) (A : Word → Bool) (t : Nat) (s : Config)
    (q : Word) (hq : q ∈ transcript p A t s) : q.length < weight s.2.2 + t := by
  induction t generalizing s with
  | zero => simp [transcript] at hq
  | succ t ih =>
      have hr := machine_resources p s
      cases hm : machine p s with
      | halt b => simp [transcript, hm] at hq
      | step d =>
          simp only [transcript, hm] at hq
          simp only [hm] at hr
          have := ih d hq
          omega
      | query x next =>
          simp only [transcript, hm, List.mem_cons] at hq
          simp only [hm] at hr
          rcases hq with rfl | hq
          · omega
          · have := ih (next (A x)) hq
            rw [hr.2] at this
            omega

/-- Starting from a blank query tape (`initial xs`), every query issued by
program `e` within `fuel` transitions has length strictly less than `fuel`. -/
theorem transcriptCode_word_length_lt (e : Nat) (A : Word → Bool) (xs : Word) (fuel : Nat)
    (q : Word) (hq : q ∈ transcriptCode e A xs fuel) : q.length < fuel := by
  have h := transcript_word_length_le (decodeProgram e) A fuel (initial xs) q hq
  simpa [initial, blank, weight, cells] using h

/-- Every non-halting successor state produced by `machine p` remains strictly
within the finite control table `{0, ..., p.length - 1}`. -/
theorem machine_finite_control (p : Program) (s : Config) :
    match machine p s with
    | .halt _ => True
    | .step d => d.1 < p.length
    | .query _ next => ∀ b, (next b).1 < p.length := by
  unfold machine
  cases hl : lookup p s with
  | none => trivial
  | some ins =>
      dsimp only
      by_cases hz : ins.2.2 = 0
      · simp [hz]
      · simp only [hz, ite_false]
        by_cases hq : ins.2.2 = 11
        · simp only [hq, ite_true]
          by_cases hv : ins.1 < p.length ∧ ins.2.1 < p.length
          · simp only [hv]
            intro b
            cases b with
            | false => simpa using hv.1
            | true => simpa using hv.2
          · simp [hv]
        · simp only [hq, ite_false]
          by_cases hv : ins.1 < p.length
          · simp only [hv, ite_true]
            cases ho : ordinary ins.2.2 s.2 <;> simp [hv]
          · simp [hv]

/-! ## Concrete Finite-Stage Diagonal Defeat -/

/-- Finite-stage diagonalization theorem instantiated for concrete coded
two-tape oracle machines: given a state `s` whose frozen queries have length
`≤ L` and whose `true :: z` block at length `n = freshLength c k p L` is empty,
advancing `s` by one `OracleFuel.stage` yields an extended oracle `B` on which
program `e` fails to decide `OracleCircuit.Sat B` on `encode (testCircuit n)`
within polynomial fuel `c * (|xs| + 1)^k`. -/
theorem coded_stage_defeats (e c k p L : Nat) (s : ClockedOracle.State (α := Word))
    (hold : ∀ q ∈ s.frozen, q.length ≤ L)
    (hempty : ∀ z : Word, z.length = OracleCircuitFresh.freshLength c k p L →
      s.oracle (true :: z) = false) :
    let n := OracleCircuitFresh.freshLength c k p L
    let t := OracleCircuitFresh.fuel c k n
    let xs := OracleCircuitFresh.input n
    let r := OracleFuel.stage (machine (decodeProgram e)) t (initial xs)
      (FreshBlock.candidates n t)
    let B := (ClockedOracle.advance s r).oracle
    p ≤ n ∧
      (∃ q, FreshBlock.choose n t (transcriptCode e s.oracle xs t) = some q) ∧
      ¬∃ b : Bool, evalCode e B xs t = some b ∧ (b = true ↔ Sat B xs) := by
  simpa only [transcriptCode_corresponds, evalCode_corresponds] using
    OracleCircuitFresh.stage_defeats (machine (decodeProgram e)) initial c k p L s hold hempty

end PNP.OracleTapeMachine
