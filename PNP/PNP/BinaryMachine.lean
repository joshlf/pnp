import PNP.ClockedSearch
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.Basic

/-!
# Concrete Coded Three-Symbol Turing Machines (`PNP.BinaryMachine`)

This module defines the repository's concrete one-tape, three-symbol Turing
machine model (`Symbol := Option Bool`, with `none` as blank and `some false` /
`some true` as the binary alphabet) and proves two core properties:

1. **Exact `TM0` step correspondence:** Every single transition of `step`
   corresponds to exactly one Mathlib `Turing.TM0.step` transition (`step_corresponds`,
   `executes_toTM0`), and every reachable control label stays within the finite
   set `{0, ..., p.length}` (`finite_control`).
2. **Primitive-recursive bounded execution:** Tape operations, single steps,
   step-counted execution (`boundedRun`), and numeric-code evaluation (`evalCode`)
   are all proved primitive recursive (`Primrec`).

**Halting convention.** A configuration produces a Boolean answer (`haltOutput`)
only when the transition table selects the explicit halt opcode (`0`) and the
current tape head holds a non-blank Boolean symbol (`some b`). Missing rows,
invalid opcodes, out-of-range next states, or halting on a blank cell produce
`none` rather than defaulting to `false`.

**Scope boundary.** The step counter counts target-machine tape moves and writes
one-for-one; table lookup and interpreter arithmetic are not charged as target
steps. This module establishes neither polynomial simulation overhead for the
interpreter nor Peano Arithmetic internalization (those are handled in separate
downstream modules).
-/

namespace PNP.BinaryMachine

open PNP.ClockedSearch

/-! ## Tape, Machine, and Transition Semantics -/

/-- Three-symbol tape alphabet: `none` is the blank symbol, while `some false`
and `some true` represent the binary bits `0` and `1`. -/
abbrev Symbol := Option Bool

/-- Binary input word over `{false, true}`. -/
abbrev Word := List Bool

/-- Finite representation of a two-way tape: reversed cells strictly to the left
of the head, the symbol currently under the head, and forward cells strictly to
the right. Cells beyond either finite list are implicitly blank (`none`). -/
abbrev TapeData := List Symbol × Symbol × List Symbol

/-- Machine configuration pairing a numeric control state with a finite tape. -/
abbrev Config := Nat × TapeData

/-- A transition table entry pairing the next control-state label with a numeric
opcode (`0`..`5`, decoded by `action`). -/
abbrev Instruction := Nat × Nat

/-- Transition table with one row per control state, where each row is indexed
by `Encodable.encode : Symbol → Nat` (`0` = blank, `1` = `false`, `2` = `true`). -/
abbrev Program := List (List Instruction)

/-- Move the tape head one cell to the left, exposing a blank cell if the left
history list is empty. -/
def left (t : TapeData) : TapeData :=
  (t.1.tail, t.1.head?.getD none, t.2.1 :: t.2.2)

/-- Move the tape head one cell to the right, exposing a blank cell if the right
list is empty. -/
def right (t : TapeData) : TapeData :=
  (t.2.1 :: t.1, t.2.2.head?.getD none, t.2.2.tail)

/-- Overwrite the symbol currently under the tape head without moving the head. -/
def write (s : Symbol) (t : TapeData) : TapeData := (t.1, s, t.2.2)

/-- Apply a numeric opcode to a tape: `1`/`2` move left/right and `3`/`4`/`5`
write blank/`false`/`true`. Opcode `0` (halt) and all other opcodes return
`none`, signaling that no active transition is taken. -/
def action (op : Nat) (t : TapeData) : Option TapeData :=
  if op = 1 then some (left t) else
  if op = 2 then some (right t) else
  if op = 3 then some (write none t) else
  if op = 4 then some (write (some false) t) else
  if op = 5 then some (write (some true) t) else none

/-- Look up the instruction for control state `q` and scanned symbol `a`,
returning `none` if either `q` or `Encodable.encode a` is out of bounds. -/
def lookup (p : Program) (q : Nat) (a : Symbol) : Option Instruction :=
  (p[q]?).bind (fun row => row[Encodable.encode a]?)

/-- Execute a single active transition of `p` from configuration `c`. Returns
`none` when the lookup fails, the target state is out of range (`≥ p.length`),
or the opcode is `0` (halt) or invalid. -/
def step (p : Program) (c : Config) : Option Config :=
  (lookup p c.1 c.2.2.1).bind fun ins =>
    if ins.1 < p.length then (action ins.2 c.2).map (ins.1, ·) else none

/-- Read the Boolean decision of a halted configuration. Only an explicit halt
opcode (`0`) with a non-blank Boolean symbol under the head yields `some b`;
missing rows, invalid opcodes, and blank heads return `none`. -/
def haltOutput (p : Program) (c : Config) : Option Bool :=
  (lookup p c.1 c.2.2.1).bind fun ins => if ins.2 = 0 then c.2.2.1 else none

/-- Any configuration producing a valid `haltOutput` has no outgoing `step`
transition, so outputs are read only at terminal configurations. -/
theorem haltOutput_halts (p : Program) (c : Config) {b : Bool}
    (h : haltOutput p c = some b) : step p c = none := by
  unfold haltOutput at h
  cases hl : lookup p c.1 c.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      have ho : ins.2 = 0 := by
        by_contra hn
        simp [hl, hn] at h
      simp [step, hl, ho, action]

/-- Initial configuration for `input`: state `0`, empty left tape, and `input`
written starting at the tape head (or a blank head when `input = []`). -/
def initial (input : Word) : Config :=
  (0, [], (input.map some).head?.getD none, (input.map some).tail)

/-! ## Exact Correspondence with Mathlib `Turing.TM0` -/

/-- Embed a finite `TapeData` into Mathlib's infinite `Turing.Tape Symbol` by
padding both ends with blanks via `Turing.ListBlank.mk`. -/
def toTape (t : TapeData) : Turing.Tape Symbol :=
  ⟨t.2.1, Turing.ListBlank.mk t.1, Turing.ListBlank.mk t.2.2⟩

/-- The head symbol of `toTape t` is identically the middle component of `t`. -/
@[simp] theorem toTape_head (t : TapeData) : (toTape t).head = t.2.1 := rfl

/-- Embed a `BinaryMachine.Config` into a Mathlib `Turing.TM0.Cfg Symbol Nat`. -/
def toConfig (c : Config) : Turing.TM0.Cfg Symbol Nat := ⟨c.1, toTape c.2⟩

/-- Translate numeric active opcodes `1`..`5` into Mathlib `Turing.TM0.Stmt`
moves and writes; opcode `0` (halt) and invalid opcodes map to `none`. -/
def decodeAction (op : Nat) : Option (Turing.TM0.Stmt Symbol) :=
  if op = 1 then some (.move .left) else
  if op = 2 then some (.move .right) else
  if op = 3 then some (.write none) else
  if op = 4 then some (.write (some false)) else
  if op = 5 then some (.write (some true)) else none

/-- View a coded `Program` table directly as a Mathlib `Turing.TM0.Machine`
over `Symbol` and `Nat` states. -/
def machine (p : Program) : Turing.TM0.Machine Symbol Nat :=
  fun q a => (lookup p q a).bind fun ins =>
    if ins.1 < p.length then (decodeAction ins.2).map (ins.1, ·) else none

/-- Moving `TapeData` left commutes with `toTape` and `Turing.Tape.move .left`. -/
theorem toTape_left (t : TapeData) : toTape (left t) = (toTape t).move .left := by
  obtain ⟨l, a, r⟩ := t
  cases l <;> rfl

/-- Moving `TapeData` right commutes with `toTape` and `Turing.Tape.move .right`. -/
theorem toTape_right (t : TapeData) : toTape (right t) = (toTape t).move .right := by
  obtain ⟨l, a, r⟩ := t
  cases r <;> rfl

/-- Writing a symbol on `TapeData` commutes with `toTape` and `Turing.Tape.write`. -/
theorem toTape_write (s : Symbol) (t : TapeData) :
    toTape (write s t) = (toTape t).write s := rfl

/-- Executing a numeric opcode on `TapeData` and embedding via `toTape` agrees
with decoding the opcode into a `Turing.TM0.Stmt` and applying it on `Turing.Tape`. -/
theorem action_corresponds (op : Nat) (t : TapeData) :
    (action op t).map toTape = (decodeAction op).map (fun a => match a with
      | .move d => (toTape t).move d
      | .write s => (toTape t).write s) := by
  simp only [action, decodeAction]
  split
  · simp only [Option.map_some, toTape_left]
  · split
    · simp only [Option.map_some, toTape_right]
    · split
      · rfl
      · split
        · rfl
        · split <;> rfl

/-- Every represented `step` is exactly one ordinary `Turing.TM0.step`
transition on `machine p`. -/
theorem step_corresponds (p : Program) (c : Config) :
    (step p c).map toConfig = Turing.TM0.step (machine p) (toConfig c) := by
  obtain ⟨q, t⟩ := c
  simp only [step, Turing.TM0.step, machine, toConfig, toTape_head]
  cases hl : lookup p q t.2.1 with
  | none => simp
  | some ins =>
      simp only [Option.bind_some]
      split
      · have h := congrArg (Option.map (fun tape => (⟨ins.1, tape⟩ : Turing.TM0.Cfg Symbol Nat)))
          (action_corresponds ins.2 t)
        simp only [Option.map_map, Function.comp_def, toConfig] at h ⊢
        refine h.trans ?_
        congr 1
        funext a
        cases a <;> rfl
      · rfl

/-- A `t`-step transition derivation under `step p` maps to a `t`-step derivation
under `Turing.TM0.step (machine p)` with the exact same transition count. -/
theorem executes_toTM0 (p : Program) {start final : Config} {t : Nat}
    (h : Executes (step p) start t final) :
    Executes (Turing.TM0.step (machine p)) (toConfig start) t (toConfig final) := by
  induction h with
  | refl c => exact Executes.refl _
  | next hs _ ih =>
      apply Executes.next (c' := _) (t := _) ?_ ih
      rw [← step_corresponds, hs]
      rfl

/-- `initial input` embeds to the standard Mathlib `Turing.TM0.init`
configuration for `input.map some`. -/
theorem initial_corresponds (input : Word) :
    toConfig (initial input) = Turing.TM0.init (input.map some) := by
  cases input <;> rfl

/-- Although states are typed as `Nat`, every reachable transition of `machine p`
stays inside `{q | q < p.length + 1}`. The `+ 1` accommodates the start state `0`
even when `p` is the empty program. -/
theorem finite_control (p : Program) :
    Turing.TM0.Supports (machine p) {q | q < p.length + 1} := by
  refine ⟨by simp, ?_⟩
  intro q a q' s hs _
  unfold machine at hs
  cases hl : lookup p q a with
  | none => simp [hl] at hs
  | some ins =>
      simp only [hl, Option.bind_some] at hs
      split at hs
      next hb =>
        obtain ⟨op, _, he⟩ := Option.map_eq_some_iff.mp hs
        have hn : ins.1 = q' := congrArg Prod.fst he
        change q' < p.length + 1
        omega
      next => simp at hs

/-- The supported control-state set `{q | q < p.length + 1}` of `machine p` is
finite. -/
theorem finite_control_set (p : Program) : Set.Finite {q : Nat | q < p.length + 1} :=
  Set.finite_lt_nat _

/-- The tape alphabet `Symbol = Option Bool` has cardinality `3`. -/
theorem alphabet_size : Fintype.card Symbol = 3 := by decide

/-! ## Step-Counted Bounded Execution and Evaluation -/

/-- Single step of the absorbing bounded-run iterator. Once `step p` returns
`none`, `tick` leaves both configuration and counter unchanged, so the counter
records only actual moves or writes performed. -/
def tick (p : Program) (s : Config × Nat) : Config × Nat :=
  match step p s.1 with
  | none => s
  | some c => (c, s.2 + 1)

/-- Run `p` from configuration `c` for at most `fuel` active transitions,
returning `(finalConfig, stepsTaken)`. Defined via `Nat.rec` directly so
`boundedRun_primrec` follows immediately from `Primrec.nat_rec`. -/
def boundedRun (p : Program) (fuel : Nat) (c : Config) : Config × Nat :=
  Nat.rec (c, 0) (fun _ state => tick p state) fuel

/-- Unfolding equation for `boundedRun` at successor fuel. -/
@[simp] theorem boundedRun_succ (p : Program) (n : Nat) (c : Config) :
    boundedRun p (n + 1) c = tick p (boundedRun p n c) := rfl

/-- Every bounded run either consumes its entire transition budget `fuel` or
reaches a configuration where `step p` halts (`none`). -/
theorem boundedRun_full_or_halt (p : Program) (fuel : Nat) (c : Config) :
    (boundedRun p fuel c).2 = fuel ∨ step p (boundedRun p fuel c).1 = none := by
  induction fuel with
  | zero => exact Or.inl rfl
  | succ n ih =>
      rw [boundedRun_succ]
      cases hs : step p (boundedRun p n c).1 with
      | none => simpa only [tick, hs] using Or.inr hs
      | some d =>
          rcases ih with hc | hh
          · exact Or.inl (by simp only [tick, hs, hc])
          · simp [hs] at hh

/-- Right-unfolding recurrence for `PNP.ClockedSearch.run`, matching the order
in which `boundedRun` applies `tick` at the end of the run. -/
theorem run_succ_right {C : Type} (next : C → Option C) (n : Nat) (c : C) :
    PNP.ClockedSearch.run next (n + 1) c =
      match next (PNP.ClockedSearch.run next n c).1 with
      | none => PNP.ClockedSearch.run next n c
      | some d => (d, (PNP.ClockedSearch.run next n c).2 + 1) := by
  induction n generalizing c with
  | zero => cases h : next c <;> simp [PNP.ClockedSearch.run, h]
  | succ n ih =>
      cases h : next c with
      | none => simp [PNP.ClockedSearch.run, h]
      | some d =>
          have he (k : Nat) : PNP.ClockedSearch.run next (k + 1) c =
              ((PNP.ClockedSearch.run next k d).1, (PNP.ClockedSearch.run next k d).2 + 1) := by
            simp only [PNP.ClockedSearch.run, h]
          rw [he (n + 1), he n, ih d]
          cases hs : next (PNP.ClockedSearch.run next n d).1 <;> simp

/-- `boundedRun` agrees with `PNP.ClockedSearch.run (step p)` in both final
configuration and exact number of transitions performed. -/
theorem boundedRun_eq (p : Program) (fuel : Nat) (c : Config) :
    boundedRun p fuel c = PNP.ClockedSearch.run (step p) fuel c := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
      rw [run_succ_right]
      change tick p (boundedRun p n c) = _
      rw [ih]
      cases hs : step p (PNP.ClockedSearch.run (step p) n c).1 <;> simp [tick, hs]

/-- The final configuration and count returned by `boundedRun p fuel c` witness
an actual `Executes (step p)` derivation from `c`. -/
theorem boundedRun_executes (p : Program) (fuel : Nat) (c : Config) :
    Executes (step p) c (boundedRun p fuel c).2 (boundedRun p fuel c).1 := by
  rw [boundedRun_eq]
  exact run_executes _ _ _

/-- The transition count returned by `boundedRun p fuel c` never exceeds `fuel`. -/
theorem boundedRun_count_le (p : Program) (fuel : Nat) (c : Config) :
    (boundedRun p fuel c).2 ≤ fuel := by
  rw [boundedRun_eq]
  exact run_count_le _ _ _

/-- Evaluate `p` on `input` with transition budget `fuel`, returning `some b`
iff `p` halts within `fuel` steps via the explicit halt opcode with `some b`
under the tape head. -/
def evaluate (p : Program) (input : Word) (fuel : Nat) : Option Bool :=
  haltOutput p (boundedRun p fuel (initial input)).1

/-- Complete characterization of `evaluate`: it returns `some b` iff there is a
derivation of length `t ≤ fuel` from `initial input` to a configuration whose
`haltOutput` is `some b`. -/
theorem evaluate_spec (p : Program) (input : Word) (fuel : Nat) (b : Bool) :
    evaluate p input fuel = some b ↔ ∃ t ≤ fuel, ∃ final,
      Executes (step p) (initial input) t final ∧ haltOutput p final = some b := by
  constructor
  · intro h
    exact ⟨_, boundedRun_count_le p fuel _, _, boundedRun_executes p fuel _, h⟩
  · rintro ⟨t, ht, final, he, ho⟩
    unfold evaluate
    rw [boundedRun_eq, run_of_executes_to_halt _ he (haltOutput_halts p final ho) fuel ht]
    exact ho

/-- Whenever `haltOutput p c = some b`, the embedded `TM0` configuration has
`some b` under its tape head. -/
theorem haltOutput_head (p : Program) (c : Config) {b : Bool}
    (h : haltOutput p c = some b) : (toConfig c).Tape.head = some b := by
  unfold haltOutput at h
  cases hl : lookup p c.1 c.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      by_cases ho : ins.2 = 0
      · simpa [hl, ho, toConfig, toTape] using h
      · simp [hl, ho] at h

/-- A successful `evaluate` answer certifies an actual `Turing.TM0` halting
derivation of length `t ≤ fuel` from `Turing.TM0.init (input.map some)` to a
halted configuration with `some b` on the tape head. -/
theorem evaluate_actual_transitions (p : Program) (input : Word) (fuel : Nat) {b : Bool}
    (h : evaluate p input fuel = some b) : ∃ t ≤ fuel, ∃ final,
      Executes (Turing.TM0.step (machine p)) (Turing.TM0.init (input.map some)) t final ∧
      Turing.TM0.step (machine p) final = none ∧ final.Tape.head = some b := by
  obtain ⟨t, ht, final, he, ho⟩ := (evaluate_spec p input fuel b).mp h
  refine ⟨t, ht, toConfig final, ?_, ?_, haltOutput_head p final ho⟩
  · simpa only [initial_corresponds] using executes_toTM0 p he
  · rw [← step_corresponds, haltOutput_halts p final ho]
    rfl

/-- If `p` does not halt within `fuel` steps on `input`, then `evaluate` returns
`none` (time-outs never silently become `false`). -/
theorem timeout (p : Program) (input : Word) (fuel : Nat)
    (h : ∀ t ≤ fuel, ¬ HaltsIn (step p) (initial input) t) : evaluate p input fuel = none := by
  cases he : evaluate p input fuel with
  | none => rfl
  | some b =>
      obtain ⟨t, ht, final, hx, ho⟩ := (evaluate_spec p input fuel b).mp he
      exact False.elim (h t ht ⟨final, hx, haltOutput_halts p final ho⟩)

/-! ## Primitive-Recursive Execution and Numeric Program Codes -/

/-- Left head movement on `TapeData` is primitive recursive. -/
theorem left_primrec : Primrec left :=
  (Primrec.list_tail.comp Primrec.fst).pair
    ((Primrec.option_getD.comp (Primrec.list_head?.comp Primrec.fst) (Primrec.const none)).pair
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

/-- Right head movement on `TapeData` is primitive recursive. -/
theorem right_primrec : Primrec right :=
  (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).pair
    ((Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const none)).pair (Primrec.list_tail.comp (Primrec.snd.comp Primrec.snd)))

/-- Writing a fixed symbol `s` under the head is primitive recursive. -/
theorem write_primrec (s : Symbol) : Primrec (write s) :=
  Primrec.fst.pair ((Primrec.const s).pair (Primrec.snd.comp Primrec.snd))

/-- Opcode dispatch (`action`) is jointly primitive recursive in `(op, tape)`. -/
theorem action_primrec : Primrec₂ action := by
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1))
    (Primrec.option_some.comp (left_primrec.comp Primrec.snd))
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 2))
      (Primrec.option_some.comp (right_primrec.comp Primrec.snd))
      (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 3))
        (Primrec.option_some.comp ((write_primrec none).comp Primrec.snd))
        (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 4))
          (Primrec.option_some.comp ((write_primrec (some false)).comp Primrec.snd))
          (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 5))
            (Primrec.option_some.comp ((write_primrec (some true)).comp Primrec.snd))
            (Primrec.const none)))))

/-- Table lookup is primitive recursive in `(program, state, symbol)`. -/
theorem lookup_primrec :
    Primrec (fun a : Program × Nat × Symbol => lookup a.1 a.2.1 a.2.2) := by
  exact Primrec.option_bind
    (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.list_getElem?.comp Primrec.snd
      (Primrec.encode.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂

private theorem lookup_config_primrec :
    Primrec (fun a : Program × Config => lookup a.1 a.2.1 a.2.2.2.1) :=
  lookup_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))

/-- Single-step execution (`step`) is jointly primitive recursive in
`(program, config)`. -/
theorem step_primrec : Primrec₂ step := by
  have ha : Primrec (fun a : (Program × Config) × Instruction => action a.2.2 a.1.2.2) :=
    action_primrec.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hm : Primrec (fun a : (Program × Config) × Instruction =>
      (action a.2.2 a.1.2.2).map (a.2.1, ·)) :=
    Primrec.option_map ha
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd).to₂
  exact Primrec.option_bind lookup_config_primrec
    (Primrec.ite
      (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))) hm (Primrec.const none)).to₂

/-- Reading `haltOutput` is jointly primitive recursive in `(program, config)`. -/
theorem haltOutput_primrec : Primrec₂ haltOutput :=
  Primrec.option_bind lookup_config_primrec
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.const none)).to₂

/-- Constructing the initial configuration from a binary word is primitive
recursive. -/
theorem initial_primrec : Primrec initial := by
  have hm : Primrec (fun input : Word => input.map some) :=
    Primrec.list_map Primrec.id (Primrec.option_some.comp Primrec.snd).to₂
  exact (Primrec.const 0).pair ((Primrec.const []).pair
    ((Primrec.option_getD.comp (Primrec.list_head?.comp hm) (Primrec.const none)).pair
      (Primrec.list_tail.comp hm)))

/-- One absorbing iterator step (`tick`) is jointly primitive recursive in
`(program, (config, count))`. -/
theorem tick_primrec : Primrec₂ tick := by
  apply (Primrec.option_casesOn (step_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    Primrec.snd
    (Primrec.snd.pair (Primrec.succ.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂).of_eq
  intro a
  cases hs : step a.1 a.2.1 <;> simp [tick, hs]

/-- Uniform primitive-recursive bounded execution over transition tables,
configurations, and step budgets. -/
theorem boundedRun_primrec :
    Primrec₂ (fun pc : Program × Config => fun fuel => boundedRun pc.1 fuel pc.2) :=
  Primrec.nat_rec (Primrec.snd.pair (Primrec.const 0))
    (tick_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to₂

/-- Joint primitive-recursive evaluation in `(program, input, fuel)`. -/
theorem evaluate_primrec :
    Primrec (fun a : Program × Word × Nat => evaluate a.1 a.2.1 a.2.2) := by
  have hr := boundedRun_primrec.comp
    (Primrec.fst.pair (initial_primrec.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp Primrec.snd)
  exact haltOutput_primrec.comp Primrec.fst (Primrec.fst.comp hr)

/-- Total numeric enumeration of transition tables; natural numbers that do not
decode to a valid `Program` under Mathlib's `Encodable` instance denote the
empty table `[]` (which always returns `none`). -/
def decodeProgram (code : Nat) : Program := (Encodable.decode (α := Program) code).getD []

/-- Evaluate the program encoded by natural number `code` on `input` with
transition budget `fuel`. -/
def evalCode (code : Nat) (input : Word) (fuel : Nat) : Option Bool :=
  evaluate (decodeProgram code) input fuel

/-- Decoding natural-number program codes is primitive recursive. -/
theorem decodeProgram_primrec : Primrec decodeProgram :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

/-- Evaluating a numeric program code is jointly primitive recursive in
`(code, input, fuel)`. -/
theorem evalCode_primrec :
    Primrec (fun a : Nat × Word × Nat => evalCode a.1 a.2.1 a.2.2) :=
  evaluate_primrec.comp ((decodeProgram_primrec.comp Primrec.fst).pair Primrec.snd)

/-- Round-trip law: `decodeProgram` recovers `p` from `Encodable.encode p`. -/
@[simp] theorem decodeProgram_encode (p : Program) :
    decodeProgram (Encodable.encode p) = p := by simp [decodeProgram]

/-- Evaluating an encoded program agrees identically with `evaluate`. -/
@[simp] theorem evalCode_encode (p : Program) (input : Word) (fuel : Nat) :
    evalCode (Encodable.encode p) input fuel = evaluate p input fuel := by
  simp [evalCode]

/-- Minimal sanity-check program: state `0` writes `true` and moves to state
`1`, and state `1` halts on every symbol. -/
def writeTrueProgram : Program :=
  [[(1, 5), (1, 5), (1, 5)], [(0, 0), (0, 0), (0, 0)]]

example : evaluate writeTrueProgram [] 0 = none := by decide
example : evaluate writeTrueProgram [] 1 = some true := by decide
example : evaluate writeTrueProgram [false, false] 10 = some true := by decide
example : evaluate [] [true] 10 = none := by decide

end PNP.BinaryMachine
