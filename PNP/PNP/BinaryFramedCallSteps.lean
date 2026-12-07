import PNP.FramedCallTableFacts

/-!
# Primitive Compiled-Step Lemmas for Framed Calls (`PNP.BinaryFramedCallSteps`)

This module verifies the four primitive transition gadgets produced by the
paired-cell compiler `FramedCallCandidate.compile p fr tr`:

- **Writes (`writes`)**: source opcodes `3`, `4`, `5` execute in `1` step,
  modifying only the data cell while leaving markers and exterior frames intact.
- **Left moves (`move_left`)**: source opcode `1` executes in `3` steps via
  `helper p next 0..1`, stepping onto the preceding marker (`m ≠ some true`),
  marking it `some false`, and stepping left onto the destination data cell `d`.
- **Right moves (`move_right`)**: source opcode `2` executes in `5` steps via
  `helper p next 2, 3, 0, 1`, crossing the current marker and destination data
  cell, marking the destination marker `some false` (`m' ≠ some true`), and
  stepping back onto `d`.
- **Terminal transitions (`compile_terminal`, `terminal`)**: any halting source
  configuration (`step p c = none`) moves right onto the current marker in `1`
  step, entering `cleanup p (decide (haltOutput p c = some true))`.
-/
namespace PNP.BinaryFramedCallSteps
open PNP.BinaryMachine PNP.ClockedSearch PNP.FramedCallCandidate
open PNP.FramedCallTableFacts
set_option maxHeartbeats 3000000

/-- Generic single-step execution from an explicit in-bounds `lookup` result
and succeeding `action`. -/
theorem step_of_lookup (p : Program) (q next op : Nat) (t t' : TapeData)
    (hl : lookup p q t.2.1=some (next,op)) (hn : next<p.length)
    (ha : action op t=some t') : step p (q,t)=some (next,t') := by
  simp only [step,hl,Option.bind_some,hn,↓reduceIte,ha,Option.map_some]

/-- Compilation of an active source instruction (`next < p.length`, `1 ≤ op ≤ 5`):
left moves route to `helper p next 0`, right moves to `helper p next 2`, and
writes directly to `source next`. -/
theorem compile_active (p : Program) (q next op : Nat) (a : Symbol)
    (hl : lookup p q a=some (next,op)) (hn : next<p.length) (hop : 1≤op ∧ op≤5) :
    compileInstruction p q a=
      if op=1 then (helper p next 0,1)
      else if op=2 then (helper p next 2,2) else (source next,op) := by
  simp only [compileInstruction,hl,show op≠0 by omega,↓reduceIte,hn,hop.1,hop.2,and_self]

/-- Compilation of an explicit halt instruction (`op = 0`): enters the
corresponding `cleanup` branch regardless of the stored successor `next`. -/
theorem compile_halt (p : Program) (q next : Nat) (a : Symbol)
    (hl : lookup p q a=some (next,0)) :
    compileInstruction p q a=(cleanup p (decide (a=some true)),2) := by
  simp only [compileInstruction,hl,↓reduceIte]

/-- Compilation of any terminal source configuration (`step p c = none`):
routes to `cleanup p (decide (haltOutput p c = some true))` with a rightward
move (`2`) onto the current marker. -/
theorem compile_terminal (p : Program) (c : Config) (hs : step p c=none) :
    compileInstruction p c.1 c.2.2.1=
      (cleanup p (decide (haltOutput p c=some true)),2) := by
  cases hl : lookup p c.1 c.2.2.1 with
  | none => simp [compileInstruction,hl,haltOutput]
  | some ins =>
    rcases ins with ⟨q,op⟩
    by_cases hz : op=0
    · simp [compileInstruction,hl,hz,haltOutput]
    · have hn : ¬(q<p.length ∧ 1≤op ∧ op≤5) := by
        rintro ⟨hq,hop⟩
        have ha := (PNP.BinaryObservation.action_success_iff op c.2).mpr hop
        cases he : action op c.2 with
        | none => simp [he] at ha
        | some t => simp [step,hl,hq,he] at hs
      simp [compileInstruction,hl,hz,hn,haltOutput]

/-- Single compiled transition from any halting source state `q < p.length`:
moves right onto the current marker cell in the appropriate `cleanup` branch. -/
theorem terminal (p : Program) (fr tr : Row) (q : Nat) (t : TapeData)
    (hq : q<p.length) (hs : step p (q,t)=none) :
    step (compile p fr tr) (source q,t)=
      some (cleanup p (decide (haltOutput p (q,t)=some true)),right t) := by
  apply step_of_lookup
  · rw [lookup_source p fr tr q t.2.1 hq]
    exact congrArg some (compile_terminal p (q,t) hs)
  · simpa only [Nat.add_zero] using cleanup_lt p fr tr
      (decide (haltOutput p (q,t)=some true)) 0 (by decide)
  · rfl

/-- Helper substate `0` writes `some false` (`4`) on any non-anchor marker
(`a ≠ some true`) and transitions to `helper p q 1`. -/
theorem helper_zero_lookup (p : Program) (fr tr : Row) (q : Nat) (a : Symbol)
    (hq : q<p.length) (ha : a≠some true) :
    lookup (compile p fr tr) (helper p q 0) a=some (helper p q 1,4) := by
  rw [lookup_helper p fr tr q 0 a hq (by decide)]
  cases a with
  | none => rfl
  | some b => cases b with
    | false => rfl
    | true => exact (ha rfl).elim

/-- Helper substate `1` steps left (`1`) from the freshly written marker onto
its data cell in state `source q`. -/
theorem helper_one_lookup (p : Program) (fr tr : Row) (q : Nat) (a : Symbol)
    (hq : q<p.length) :
    lookup (compile p fr tr) (helper p q 1) a=some (source q,1) := by
  rw [lookup_helper p fr tr q 1 a hq (by decide)]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Helper substate `2` steps right (`2`) off the current marker onto the next
data cell in `helper p q 3`. -/
theorem helper_two_lookup (p : Program) (fr tr : Row) (q : Nat) (a : Symbol)
    (hq : q<p.length) :
    lookup (compile p fr tr) (helper p q 2) a=some (helper p q 3,2) := by
  rw [lookup_helper p fr tr q 2 a hq (by decide)]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Helper substate `3` steps right (`2`) off the destination data cell onto
its marker in `helper p q 0`. -/
theorem helper_three_lookup (p : Program) (fr tr : Row) (q : Nat) (a : Symbol)
    (hq : q<p.length) :
    lookup (compile p fr tr) (helper p q 3) a=some (helper p q 0,2) := by
  rw [lookup_helper p fr tr q 3 a hq (by decide)]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Compiled execution of a source write (`3 ≤ op ≤ 5`): takes `1` step,
updating only the data cell. -/
theorem writes (p : Program) (fr tr : Row) (q next op : Nat) (t t' : TapeData)
    (hq : q<p.length) (hl : lookup p q t.2.1=some (next,op)) (hn : next<p.length)
    (hop : 3≤op ∧ op≤5) (ha : action op t=some t') :
    step (compile p fr tr) (source q,t)=some (source next,t') := by
  apply step_of_lookup (compile p fr tr) (source q) (source next) op t t' 
  · rw [lookup_source p fr tr q t.2.1 hq,compile_active p q next op t.2.1 hl hn (by omega)]
    simp only [show op≠1 by omega,show op≠2 by omega,↓reduceIte]
  · exact source_lt p fr tr next hn
  · exact ha

/-- Compiled execution of a source left move (`op = 1`): marks destination
marker `m ≠ some true` as `some false` and lands on destination data cell `d`
in exact cost `3`. -/
theorem move_left (p : Program) (fr tr : Row) (q next : Nat)
    (L R : List Symbol) (a d m : Symbol) (hq : q<p.length)
    (hl : lookup p q a=some (next,1)) (hn : next<p.length) (hm : m≠some true) :
    Executes (step (compile p fr tr)) (source q,m::d::L,a,R) 3
      (source next,L,d,some false::a::R) := by
  have h1 : step (compile p fr tr) (source q,m::d::L,a,R)=
      some (helper p next 0,d::L,m,a::R) := by
    apply step_of_lookup
    · rw [lookup_source p fr tr q a hq,compile_active p q next 1 a hl hn (by decide)]
      rfl
    · exact helper_lt p fr tr next 0 hn (by decide)
    · rfl
  have h2 : step (compile p fr tr) (helper p next 0,d::L,m,a::R)=
      some (helper p next 1,d::L,some false,a::R) :=
    step_of_lookup _ _ _ _ _ _ (helper_zero_lookup p fr tr next m hn hm)
      (helper_lt p fr tr next 1 hn (by decide)) rfl
  have h3 : step (compile p fr tr) (helper p next 1,d::L,some false,a::R)=
      some (source next,L,d,some false::a::R) :=
    step_of_lookup _ _ _ _ _ _ (helper_one_lookup p fr tr next (some false) hn)
      (source_lt p fr tr next hn) rfl
  exact Executes.next h1 (Executes.next h2 (Executes.next h3 (Executes.refl _)))

/-- Compiled execution of a source right move (`op = 2`): crosses the current
marker `m` and destination data cell `d`, marks destination marker
`m' ≠ some true` as `some false`, and returns to `d` in exact cost `5`. -/
theorem move_right (p : Program) (fr tr : Row) (q next : Nat)
    (L R : List Symbol) (a m d m' : Symbol) (hq : q<p.length)
    (hl : lookup p q a=some (next,2)) (hn : next<p.length) (hm : m'≠some true) :
    Executes (step (compile p fr tr)) (source q,L,a,m::d::m'::R) 5
      (source next,m::a::L,d,some false::R) := by
  have h1 : step (compile p fr tr) (source q,L,a,m::d::m'::R)=
      some (helper p next 2,a::L,m,d::m'::R) := by
    apply step_of_lookup
    · rw [lookup_source p fr tr q a hq,compile_active p q next 2 a hl hn (by decide)]
      rfl
    · exact helper_lt p fr tr next 2 hn (by decide)
    · rfl
  have h2 : step (compile p fr tr) (helper p next 2,a::L,m,d::m'::R)=
      some (helper p next 3,m::a::L,d,m'::R) :=
    step_of_lookup _ _ _ _ _ _ (helper_two_lookup p fr tr next m hn)
      (helper_lt p fr tr next 3 hn (by decide)) rfl
  have h3 : step (compile p fr tr) (helper p next 3,m::a::L,d,m'::R)=
      some (helper p next 0,d::m::a::L,m',R) :=
    step_of_lookup _ _ _ _ _ _ (helper_three_lookup p fr tr next d hn)
      (helper_lt p fr tr next 0 hn (by decide)) rfl
  have h4 : step (compile p fr tr) (helper p next 0,d::m::a::L,m',R)=
      some (helper p next 1,d::m::a::L,some false,R) :=
    step_of_lookup _ _ _ _ _ _ (helper_zero_lookup p fr tr next m' hn hm)
      (helper_lt p fr tr next 1 hn (by decide)) rfl
  have h5 : step (compile p fr tr) (helper p next 1,d::m::a::L,some false,R)=
      some (source next,m::a::L,d,some false::R) :=
    step_of_lookup _ _ _ _ _ _ (helper_one_lookup p fr tr next (some false) hn)
      (source_lt p fr tr next hn) rfl
  exact Executes.next h1 (Executes.next h2 (Executes.next h3
    (Executes.next h4 (Executes.next h5 (Executes.refl _)))))

end PNP.BinaryFramedCallSteps
