import PNP.ClockedSearch
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.Basic

/-!
A coded finite-control, three-symbol ordinary Turing machine. Program tables,
finite tape representations and bounded execution are primitive recursive.
Each simulated transition is exactly one Mathlib TM0 move or write; table
lookup and interpreter arithmetic are not charged as target-machine steps.
There is no polynomial overhead claim for this interpreter or PA internalization.
-/

namespace PNP.BinaryMachine

open PNP.ClockedSearch

abbrev Symbol := Option Bool
abbrev Word := List Bool
/-- Reversed left tape, current symbol, and forward right tape. -/
abbrev TapeData := List Symbol × Symbol × List Symbol
abbrev Config := Nat × TapeData
/-- A transition stores the next label and its numeric opcode. -/
abbrev Instruction := Nat × Nat
/-- One finite row per state, indexed by blank/false/true (codes 0/1/2). -/
abbrev Program := List (List Instruction)

def left (t : TapeData) : TapeData :=
  (t.1.tail, t.1.head?.getD none, t.2.1 :: t.2.2)

def right (t : TapeData) : TapeData :=
  (t.2.1 :: t.1, t.2.2.head?.getD none, t.2.2.tail)

def write (s : Symbol) (t : TapeData) : TapeData := (t.1, s, t.2.2)

/-- 0 = halt; 1/2 = move left/right; 3/4/5 = write blank/false/true.
All other opcodes are invalid and have no transition. -/
def action (op : Nat) (t : TapeData) : Option TapeData :=
  if op = 1 then some (left t) else
  if op = 2 then some (right t) else
  if op = 3 then some (write none t) else
  if op = 4 then some (write (some false) t) else
  if op = 5 then some (write (some true) t) else none

def lookup (p : Program) (q : Nat) (a : Symbol) : Option Instruction :=
  (p[q]?).bind (fun row => row[Encodable.encode a]?)

def step (p : Program) (c : Config) : Option Config :=
  (lookup p c.1 c.2.2.1).bind fun ins =>
    if ins.1 < p.length then (action ins.2 c.2).map (ins.1, ·) else none

/-- Only an explicit halt opcode with a Boolean tape head yields an answer.
Missing rows, invalid instructions and a blank output are invalid outputs. -/
def haltOutput (p : Program) (c : Config) : Option Bool :=
  (lookup p c.1 c.2.2.1).bind fun ins => if ins.2 = 0 then c.2.2.1 else none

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

def initial (input : Word) : Config :=
  (0, [], (input.map some).head?.getD none, (input.map some).tail)

def toTape (t : TapeData) : Turing.Tape Symbol :=
  ⟨t.2.1, Turing.ListBlank.mk t.1, Turing.ListBlank.mk t.2.2⟩

@[simp] theorem toTape_head (t : TapeData) : (toTape t).head = t.2.1 := rfl

def toConfig (c : Config) : Turing.TM0.Cfg Symbol Nat := ⟨c.1, toTape c.2⟩

def decodeAction (op : Nat) : Option (Turing.TM0.Stmt Symbol) :=
  if op = 1 then some (.move .left) else
  if op = 2 then some (.move .right) else
  if op = 3 then some (.write none) else
  if op = 4 then some (.write (some false)) else
  if op = 5 then some (.write (some true)) else none

def machine (p : Program) : Turing.TM0.Machine Symbol Nat :=
  fun q a => (lookup p q a).bind fun ins =>
    if ins.1 < p.length then (decodeAction ins.2).map (ins.1, ·) else none

theorem toTape_left (t : TapeData) : toTape (left t) = (toTape t).move .left := by
  obtain ⟨l, a, r⟩ := t
  cases l <;> rfl

theorem toTape_right (t : TapeData) : toTape (right t) = (toTape t).move .right := by
  obtain ⟨l, a, r⟩ := t
  cases r <;> rfl

theorem toTape_write (s : Symbol) (t : TapeData) :
    toTape (write s t) = (toTape t).write s := rfl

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

/-- Every represented step is exactly one ordinary TM0 transition. -/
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

/-- A finite transition derivation maps to a derivation with exactly the same
number of ordinary TM0 transitions. -/
theorem executes_toTM0 (p : Program) {start final : Config} {t : Nat}
    (h : Executes (step p) start t final) :
    Executes (Turing.TM0.step (machine p)) (toConfig start) t (toConfig final) := by
  induction h with
  | refl c => exact Executes.refl _
  | next hs _ ih =>
      apply Executes.next (c' := _) (t := _) ?_ ih
      rw [← step_corresponds, hs]
      rfl

theorem initial_corresponds (input : Word) :
    toConfig (initial input) = Turing.TM0.init (input.map some) := by
  cases input <;> rfl

/-- Despite Nat labels, every reachable transition stays in the finite control
set {0,...,program.length}. The extra state includes the empty program's start. -/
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

theorem finite_control_set (p : Program) : Set.Finite {q : Nat | q < p.length + 1} :=
  Set.finite_lt_nat _

theorem alphabet_size : Fintype.card Symbol = 3 := by decide

/-- A final halt is absorbing, so the iterator spends no additional simulated
transitions after halting. Its Nat counter counts only actual moves or writes. -/
def tick (p : Program) (s : Config × Nat) : Config × Nat :=
  match step p s.1 with
  | none => s
  | some c => (c, s.2 + 1)

def boundedRun (p : Program) (fuel : Nat) (c : Config) : Config × Nat :=
  Nat.rec (c, 0) (fun _ state => tick p state) fuel

@[simp] theorem boundedRun_succ (p : Program) (n : Nat) (c : Config) :
    boundedRun p (n + 1) c = tick p (boundedRun p n c) := rfl

/-- Every bounded run either performs every allowed transition or reaches a
halted configuration early; it never silently stops an active machine. -/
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

/-- The primitive iterator agrees with the already verified exact-transition
bounded runner, including its count of transitions actually performed. -/
theorem boundedRun_eq (p : Program) (fuel : Nat) (c : Config) :
    boundedRun p fuel c = PNP.ClockedSearch.run (step p) fuel c := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
      rw [run_succ_right]
      change tick p (boundedRun p n c) = _
      rw [ih]
      cases hs : step p (PNP.ClockedSearch.run (step p) n c).1 <;> simp [tick, hs]

theorem boundedRun_executes (p : Program) (fuel : Nat) (c : Config) :
    Executes (step p) c (boundedRun p fuel c).2 (boundedRun p fuel c).1 := by
  rw [boundedRun_eq]
  exact run_executes _ _ _

theorem boundedRun_count_le (p : Program) (fuel : Nat) (c : Config) :
    (boundedRun p fuel c).2 ≤ fuel := by
  rw [boundedRun_eq]
  exact run_count_le _ _ _

def evaluate (p : Program) (input : Word) (fuel : Nat) : Option Bool :=
  haltOutput p (boundedRun p fuel (initial input)).1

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

theorem haltOutput_head (p : Program) (c : Config) {b : Bool}
    (h : haltOutput p c = some b) : (toConfig c).Tape.head = some b := by
  unfold haltOutput at h
  cases hl : lookup p c.1 c.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      by_cases ho : ins.2 = 0
      · simpa [hl, ho, toConfig, toTape] using h
      · simp [hl, ho] at h

/-- A successful evaluator answer certifies actual TM0 halting and the physical
Boolean output on the tape, after no more than the supplied transition budget. -/
theorem evaluate_actual_transitions (p : Program) (input : Word) (fuel : Nat) {b : Bool}
    (h : evaluate p input fuel = some b) : ∃ t ≤ fuel, ∃ final,
      Executes (Turing.TM0.step (machine p)) (Turing.TM0.init (input.map some)) t final ∧
      Turing.TM0.step (machine p) final = none ∧ final.Tape.head = some b := by
  obtain ⟨t, ht, final, he, ho⟩ := (evaluate_spec p input fuel b).mp h
  refine ⟨t, ht, toConfig final, ?_, ?_, haltOutput_head p final ho⟩
  · simpa only [initial_corresponds] using executes_toTM0 p he
  · rw [← step_corresponds, haltOutput_halts p final ho]
    rfl

theorem timeout (p : Program) (input : Word) (fuel : Nat)
    (h : ∀ t ≤ fuel, ¬ HaltsIn (step p) (initial input) t) : evaluate p input fuel = none := by
  cases he : evaluate p input fuel with
  | none => rfl
  | some b =>
      obtain ⟨t, ht, final, hx, ho⟩ := (evaluate_spec p input fuel b).mp he
      exact False.elim (h t ht ⟨final, hx, haltOutput_halts p final ho⟩)

theorem left_primrec : Primrec left :=
  (Primrec.list_tail.comp Primrec.fst).pair
    ((Primrec.option_getD.comp (Primrec.list_head?.comp Primrec.fst) (Primrec.const none)).pair
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem right_primrec : Primrec right :=
  (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).pair
    ((Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const none)).pair (Primrec.list_tail.comp (Primrec.snd.comp Primrec.snd)))

theorem write_primrec (s : Symbol) : Primrec (write s) :=
  Primrec.fst.pair ((Primrec.const s).pair (Primrec.snd.comp Primrec.snd))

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

theorem haltOutput_primrec : Primrec₂ haltOutput :=
  Primrec.option_bind lookup_config_primrec
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.const none)).to₂

theorem initial_primrec : Primrec initial := by
  have hm : Primrec (fun input : Word => input.map some) :=
    Primrec.list_map Primrec.id (Primrec.option_some.comp Primrec.snd).to₂
  exact (Primrec.const 0).pair ((Primrec.const []).pair
    ((Primrec.option_getD.comp (Primrec.list_head?.comp hm) (Primrec.const none)).pair
      (Primrec.list_tail.comp hm)))

theorem tick_primrec : Primrec₂ tick := by
  apply (Primrec.option_casesOn (step_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    Primrec.snd
    (Primrec.snd.pair (Primrec.succ.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂).of_eq
  intro a
  cases hs : step a.1 a.2.1 <;> simp [tick, hs]

/-- Uniform PR bounded execution over actual transition tables and tape
configurations. The clock is the number of target-machine moves/writes. -/
theorem boundedRun_primrec :
    Primrec₂ (fun pc : Program × Config => fun fuel => boundedRun pc.1 fuel pc.2) :=
  Primrec.nat_rec (Primrec.snd.pair (Primrec.const 0))
    (tick_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to₂

/-- Joint PR evaluation in program table, Boolean input and actual step bound. -/
theorem evaluate_primrec :
    Primrec (fun a : Program × Word × Nat => evaluate a.1 a.2.1 a.2.2) := by
  have hr := boundedRun_primrec.comp
    (Primrec.fst.pair (initial_primrec.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp Primrec.snd)
  exact haltOutput_primrec.comp Primrec.fst (Primrec.fst.comp hr)

/-- Numeric program enumeration; malformed natural codes denote the empty table. -/
def decodeProgram (code : Nat) : Program := (Encodable.decode (α := Program) code).getD []

def evalCode (code : Nat) (input : Word) (fuel : Nat) : Option Bool :=
  evaluate (decodeProgram code) input fuel

theorem decodeProgram_primrec : Primrec decodeProgram :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

theorem evalCode_primrec :
    Primrec (fun a : Nat × Word × Nat => evalCode a.1 a.2.1 a.2.2) :=
  evaluate_primrec.comp ((decodeProgram_primrec.comp Primrec.fst).pair Primrec.snd)

@[simp] theorem decodeProgram_encode (p : Program) :
    decodeProgram (Encodable.encode p) = p := by simp [decodeProgram]

@[simp] theorem evalCode_encode (p : Program) (input : Word) (fuel : Nat) :
    evalCode (Encodable.encode p) input fuel = evaluate p input fuel := by
  simp [evalCode]

/-- The simplest nonempty output program writes true and then halts. -/
def writeTrueProgram : Program :=
  [[(1, 5), (1, 5), (1, 5)], [(0, 0), (0, 0), (0, 0)]]

example : evaluate writeTrueProgram [] 0 = none := by decide
example : evaluate writeTrueProgram [] 1 = some true := by decide
example : evaluate writeTrueProgram [false, false] 10 = some true := by decide
example : evaluate [] [true] 10 = none := by decide

end PNP.BinaryMachine
