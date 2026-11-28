import PNP.BinaryMachine
import PNP.OracleCircuitFresh

/-! A concrete numerically encoded two-tape oracle machine. Ordinary opcodes
perform one move or one write on exactly one tape. A query reads the contiguous
nonblank word starting at the current query-tape head and branches without
changing either tape. Building that word requires charged tape writes.

The transition budget counts target-machine actions, not the Lean interpreter's
table lookup/arithmetic costs. This module makes no PA-internal or baseline
collapse claim. -/
namespace PNP.OracleTapeMachine
open PNP.OracleCircuit

abbrev Symbol := BinaryMachine.Symbol
abbrev Tape := BinaryMachine.TapeData
abbrev Tapes := Tape × Tape
abbrev Config := Nat × Tapes
/-- False/ordinary successor, true successor, and opcode. -/
abbrev Instruction := Nat × Nat × Nat
abbrev Program := List (List Instruction)

def blank : Tape := ([], none, [])

def initial (xs : Word) : Config := (0, (BinaryMachine.initial xs).2, blank)

def readQuery : List Symbol → Word
  | [] => []
  | none :: _ => []
  | some b :: xs => b :: readQuery xs

def queryWord (t : Tape) : Word := readQuery (t.2.1 :: t.2.2)

def lookup (p : Program) (s : Config) : Option Instruction :=
  (p[s.1]?).bind fun row =>
    row[3 * Encodable.encode s.2.1.2.1 + Encodable.encode s.2.2.2.1]?

/-- Opcodes 1..5 act on work tape, 6..10 act on query tape. Each uses one
existing move-left/move-right/write-blank/write-false/write-true action. -/
def ordinary (op : Nat) (t : Tapes) : Option Tapes :=
  if op ≤ 5 then (BinaryMachine.action op t.1).map (fun w => (w,t.2))
  else (BinaryMachine.action (op-5) t.2).map (fun q => (t.1,q))

/-- Opcode 0 is explicit successful/invalid halt; 11 is oracle query. All
other invalid opcodes, rows or successors stop with failure. -/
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

def decodeProgram (e : Nat) : Program :=
  (Encodable.decode (α := Program) e).getD []

@[simp] theorem decodeProgram_encode (p : Program) : decodeProgram (Encodable.encode p) = p := by
  simp [decodeProgram]

/-- Direct fueled interpretation; no query-tree is materialized. -/
def run (p : Program) (A : Word → Bool) : Nat → Config → Config
  | 0, s => s
  | t+1, s => match machine p s with
      | .halt _ => s
      | .step d => run p A t d
      | .query q next => run p A t (next (A q))

def transcript (p : Program) (A : Word → Bool) : Nat → Config → List Word
  | 0, _ => []
  | t+1, s => match machine p s with
      | .halt _ => []
      | .step d => transcript p A t d
      | .query q next => q :: transcript p A t (next (A q))

def evaluate (p : Program) (A : Word → Bool) (xs : Word) (fuel : Nat) : Option Bool :=
  OracleFuel.output (machine p) (run p A fuel (initial xs))

def evalCode (e : Nat) (A : Word → Bool) (xs : Word) (fuel : Nat) : Option Bool :=
  evaluate (decodeProgram e) A xs fuel

def transcriptCode (e : Nat) (A : Word → Bool) (xs : Word) (fuel : Nat) : List Word :=
  transcript (decodeProgram e) A fuel (initial xs)

theorem run_corresponds (p : Program) (A : Word → Bool) (t : Nat) (s : Config) :
    run p A t s = (ClockedSearch.run (OracleFuel.transition (machine p) A) t s).1 := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => cases hm : machine p s <;>
      simp [run, ClockedSearch.run, OracleFuel.transition, hm, ih]

theorem transcript_corresponds (p : Program) (A : Word → Bool) (t : Nat) (s : Config) :
    transcript p A t s = OracleFuel.transcript (machine p) A t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => cases hm : machine p s <;>
      simp [transcript, OracleFuel.transcript, hm, ih]

theorem evalCode_corresponds (e : Nat) (A : Word → Bool) (xs : Word) (fuel : Nat) :
    evalCode e A xs fuel =
      OracleFuel.evalOracle (machine (decodeProgram e)) A (initial xs) fuel := by
  simp [evalCode, evaluate, OracleFuel.evalOracle, run_corresponds]

theorem transcriptCode_corresponds (e : Nat) (A : Word → Bool) (xs : Word) (fuel : Nat) :
    transcriptCode e A xs fuel =
      OracleFuel.transcript (machine (decodeProgram e)) A fuel (initial xs) :=
  transcript_corresponds _ _ _ _

theorem transcriptCode_length_le (e : Nat) (A : Word → Bool) (xs : Word) (fuel : Nat) :
    (transcriptCode e A xs fuel).length ≤ fuel := by
  rw [transcriptCode_corresponds]
  exact OracleFuel.transcript_length_le _ _ _ _

/-- Count physical nonblank cells, not the potentially padded zipper span. -/
def cells : List Symbol → Nat
  | [] => 0
  | none :: xs => cells xs
  | some _ :: xs => cells xs + 1

def weight (t : Tape) : Nat := cells t.1 + cells (t.2.1 :: t.2.2)

theorem readQuery_length_le (xs : List Symbol) : (readQuery xs).length ≤ cells xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases a with
      | none => simp [readQuery, cells]
      | some b => simpa [readQuery, cells] using ih

theorem queryWord_length_le (t : Tape) : (queryWord t).length ≤ weight t :=
  (readQuery_length_le _).trans (Nat.le_add_left _ _)

theorem weight_left (t : Tape) : weight (BinaryMachine.left t) = weight t := by
  obtain ⟨xs,h,ys⟩ := t
  cases xs with
  | nil => cases h <;> simp [weight, BinaryMachine.left, cells]
  | cons a xs => cases a <;> cases h <;>
      simp [weight, BinaryMachine.left, cells] <;> omega

theorem weight_right (t : Tape) : weight (BinaryMachine.right t) = weight t := by
  obtain ⟨xs,h,ys⟩ := t
  cases ys with
  | nil => cases h <;> simp [weight, BinaryMachine.right, cells]
  | cons a ys => cases a <;> cases h <;>
      simp [weight, BinaryMachine.right, cells] <;> omega

theorem weight_write (b : Symbol) (t : Tape) : weight (BinaryMachine.write b t) ≤ weight t + 1 := by
  obtain ⟨xs,h,ys⟩ := t
  cases b <;> cases h <;> simp [weight, BinaryMachine.write, cells] <;> omega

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

/-- Query instructions only inspect existing tape cells. Ordinary instructions
increase the written query-cell count by at most one. -/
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

/-- Every query appearing in a fueled transcript uses at most the initial
written cells plus the preceding available steps. Thus the query primitive
does not construct an arbitrarily long word in a single step. -/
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

theorem transcriptCode_word_length_lt (e : Nat) (A : Word → Bool) (xs : Word) (fuel : Nat)
    (q : Word) (hq : q ∈ transcriptCode e A xs fuel) : q.length < fuel := by
  have h := transcript_word_length_le (decodeProgram e) A fuel (initial xs) q hq
  simpa [initial, blank, weight, cells] using h

/-- Every active successor stays in the represented finite control table. -/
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

/-- The new concrete numerical machine supplies the formerly abstract machine
and initialization in the actual encoded-circuit finite-stage defeat theorem. -/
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
