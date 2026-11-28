import PNP.BinarySubroutineComposition
import PNP.BinaryCounter

/-!
Assembly of counted finite-table subroutines with global continuation rows.

A subroutine is split into working rows (`core`) and `exits` trailing exit slots.
In `source core exits`, exit slots are empty rows `[]` that cannot step. In
`assemble pre core exits post`, only `core` is relocated by `pre.length`, while
caller-supplied `exits` rows are installed verbatim so they can hold arbitrary
global targets—including backward jumps into `pre`. Because empty source exits
cannot produce a transition, every successful source trace transports with its
exact original step count and no extra trace invariant. No preservation of failed
or halted transitions is claimed. The bottom of the file illustrates the pattern
on `PNP.BinaryCounter`, including a verified backward jump to global state `0`.
-/
namespace PNP.BinaryTableAssembly

open PNP.BinaryMachine PNP.ClockedSearch
open PNP.BinarySubroutineComposition

/-- A source subroutine consisting of `core` working rows followed by `exits`
empty exit rows. Execution may arrive at an exit state but cannot step from it. -/
def source (core : Program) (exits : Nat) : Program :=
  core ++ List.replicate exits []

/-- Splice a subroutine into a larger table: `core` is relocated by `pre.length`,
while `exits` rows already carry global target labels and are installed verbatim. -/
def assemble (pre core exits post : Program) : Program :=
  pre ++ (relocate pre.length core ++ (exits ++ post))

/-- Row count of `source core exits` is `core.length + exits`. -/
@[simp] theorem source_length (core : Program) (exits : Nat) :
    (source core exits).length = core.length + exits := by simp [source]

/-- Row count of `assemble pre core exits post` is the sum of its four blocks. -/
@[simp] theorem assemble_length (pre core exits post : Program) :
    (assemble pre core exits post).length =
      pre.length + core.length + exits.length + post.length := by
  simp [assemble, Nat.add_assoc]

/-- Every successful lookup in `source core exits` comes from a working row
(`q < core.length`); the empty exit rows never produce instructions. -/
theorem lookup_source_lt {core : Program} {exits q : Nat} {a : Symbol}
    {ins : BinaryMachine.Instruction}
    (h : lookup (source core exits) q a = some ins) : q < core.length := by
  by_contra hn
  have hq : core.length ≤ q := Nat.le_of_not_gt hn
  unfold lookup source at h
  rw [List.getElem?_append_right hq] at h
  by_cases hi : q - core.length < exits
  · simp [hi] at h
  · simp [hi] at h

/-- At any working label `q < core.length`, lookup in `source core exits`
agrees with `lookup core q a`. -/
theorem lookup_source (core : Program) (exits q : Nat) (a : Symbol)
    (hq : q < core.length) :
    lookup (source core exits) q a = lookup core q a := by
  simp only [lookup, source, List.getElem?_append_left hq]

/-- At relocated working labels `pre.length + q` (`q < core.length`), assembly
relocates the selected successor label without changing its opcode or presence. -/
theorem lookup_assemble (pre core exits post : Program) (q : Nat) (a : Symbol)
    (hq : q < core.length) :
    lookup (assemble pre core exits post) (pre.length + q) a =
      (lookup core q a).map (relocateInstruction pre.length) := by
  exact lookup_linked pre core (exits ++ post) q a hq

/-- Lookup at installed exit slot `j < exits.length` returns the global
instruction from `exits` verbatim, without relocation. -/
theorem lookup_exit (pre core exits post : Program) (j : Nat) (a : Symbol)
    (hj : j < exits.length) :
    lookup (assemble pre core exits post) (pre.length + core.length + j) a =
      lookup exits j a := by
  unfold lookup assemble
  rw [List.getElem?_append_right (by omega)]
  have he : pre.length + core.length + j - pre.length = core.length + j := by omega
  rw [he, List.getElem?_append_right (by simp)]
  have hf : core.length + j - (relocate pre.length core).length = j := by simp
  rw [hf, List.getElem?_append_left hj]

/-- Execute an installed global exit row `j` as one ordinary step of the
assembled table. Its target label `ins.1` is global and may precede `pre.length`. -/
theorem step_exit (pre core exits post : Program) (j : Nat) (t t' : TapeData)
    (ins : BinaryMachine.Instruction) (hj : j < exits.length)
    (hl : lookup exits j t.2.1 = some ins)
    (hn : ins.1 < (assemble pre core exits post).length)
    (ha : action ins.2 t = some t') :
    step (assemble pre core exits post) (pre.length + core.length + j, t) =
      some (ins.1, t') := by
  simp only [step, lookup_exit pre core exits post j t.2.1 hj,
    hl, Option.bind_some, hn, ↓reduceIte, ha, Option.map_some]

/-- A blank-preserving exit transfer (`opcode 3` on a blank head) costs one
write step and leaves head position and both tape frames unchanged; `next` may
be a backward continuation. -/
theorem exit_transfer (pre core exits post : Program) (j next : Nat)
    (l r : List Symbol) (hj : j < exits.length)
    (hl : lookup exits j none = some (next,3))
    (hn : next < (assemble pre core exits post).length) :
    step (assemble pre core exits post) (pre.length + core.length + j,l,none,r) =
      some (next,l,none,r) :=
  step_exit pre core exits post j (l,none,r) (l,none,r) (next,3) hj hl hn rfl

/-- Any successful move or write in `source core exits.length` transports to one
step of `assemble pre core exits post`. Because source exits are empty, this
never relates any action of an installed continuation row. -/
theorem step_assembled (pre core exits post : Program) {c d : Config}
    (h : step (source core exits.length) c = some d) :
    step (assemble pre core exits post) (shiftConfig pre.length c) =
      some (shiftConfig pre.length d) := by
  unfold step at h
  obtain ⟨ins, hl, hs⟩ := Option.bind_eq_some_iff.mp h
  have hq := lookup_source_lt hl
  have hi : ins.1 < (source core exits.length).length := by
    by_contra hn
    simp only [hn, ↓reduceIte] at hs
    cases hs
  simp only [hi, ↓reduceIte] at hs
  obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp hs
  cases he
  rw [lookup_source core exits.length c.1 c.2.2.1 hq] at hl
  have hn : pre.length + ins.1 < (assemble pre core exits post).length := by
    rw [assemble_length]
    rw [source_length] at hi
    omega
  simp only [step, shiftConfig, lookup_assemble pre core exits post c.1 c.2.2.1 hq,
    hl, Option.map_some, Option.bind_some, relocateInstruction, hn, ↓reduceIte, ht]

/-- Every successful source trace transports with zero linking overhead and no
intermediate-state invariant: empty source exits automatically prevent executing
a patched exit row, while allowing the final state to land on one. -/
theorem executes_assembled (pre core exits post : Program) {c d : Config} {t : Nat}
    (h : Executes (step (source core exits.length)) c t d) :
    Executes (step (assemble pre core exits post))
      (shiftConfig pre.length c) t (shiftConfig pre.length d) := by
  induction h with
  | refl c => exact Executes.refl _
  | next hs _ ih => exact Executes.next (step_assembled pre core exits post hs) ih

/-- Convenience form of `executes_assembled` for a caller-parametric table `p`
proved equal to `source core exits.length`. -/
theorem executes_assembled_of_eq (pre core exits post p : Program)
    (hp : p = source core exits.length) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) :
    Executes (step (assemble pre core exits post))
      (shiftConfig pre.length c) t (shiftConfig pre.length d) := by
  subst p
  exact executes_assembled pre core exits post h

/-- Lift `executes_assembled` to Mathlib's ordinary three-symbol `TM0` machine,
preserving the exact number of physical transitions `t`. -/
theorem actual_executes_assembled (pre core exits post : Program)
    {c d : Config} {t : Nat}
    (h : Executes (step (source core exits.length)) c t d) :
    Executes (Turing.TM0.step (machine (assemble pre core exits post)))
      (toConfig (shiftConfig pre.length c)) t (toConfig (shiftConfig pre.length d)) :=
  executes_toTM0 _ (executes_assembled pre core exits post h)

/-- The assembled table defines an ordinary finite-control `TM0` machine whose
states lie below `pre.length + core.length + exits.length + post.length + 1`. -/
theorem assemble_finite_control (pre core exits post : Program) :
    Turing.TM0.Supports (machine (assemble pre core exits post))
      {q | q < pre.length + core.length + exits.length + post.length + 1} := by
  simpa only [assemble_length] using finite_control (assemble pre core exits post)

/-- The six working rows of `PNP.BinaryCounter`, used below as a concrete
integration example for `assemble`. -/
def counterCore : Program := (PNP.BinaryCounter.programWithExits [] []).take 6

/-- Definitional identification of `source counterCore 2` with the empty-exit
binary counter table. -/
theorem counter_source : source counterCore 2 = PNP.BinaryCounter.programWithExits [] [] := rfl

/-- Assembled positive-decrement trace of `counterCore`: arrives at the
relocated `positive` exit in `3 * j + 4` steps without executing `positiveRow`,
allowing arbitrary global (including backward) continuation targets. -/
theorem counter_positive (pre post : Program) (positiveRow zeroRow : List BinaryMachine.Instruction)
    (j : Nat) (u : Word) (l r : List Symbol) :
    Executes (step (assemble pre counterCore [positiveRow, zeroRow] post))
      (shiftConfig pre.length (PNP.BinaryCounter.field PNP.BinaryCounter.enter l
        (List.replicate j false ++ true :: u) r)) (3 * j + 4)
      (shiftConfig pre.length (PNP.BinaryCounter.field PNP.BinaryCounter.positive l
        (List.replicate j true ++ false :: u) r)) := by
  apply executes_assembled pre counterCore [positiveRow, zeroRow] post
  simpa only [List.length_cons, List.length_nil, Nat.reduceAdd, counter_source] using
    PNP.BinaryCounter.positive_executes [] [] j u l r

/-- Assembled zero-detection trace of `counterCore`: on an `n`-bit all-zero
counter, arrives at the relocated `zero` exit in `4 * n + 3` steps without
executing `zeroRow`. -/
theorem counter_zero (pre post : Program) (positiveRow zeroRow : List BinaryMachine.Instruction)
    (n : Nat) (l r : List Symbol) :
    Executes (step (assemble pre counterCore [positiveRow, zeroRow] post))
      (shiftConfig pre.length (PNP.BinaryCounter.field PNP.BinaryCounter.enter l
        (List.replicate n false) r)) (4 * n + 3)
      (shiftConfig pre.length (PNP.BinaryCounter.field PNP.BinaryCounter.zero l
        (List.replicate n false) r)) := by
  apply executes_assembled pre counterCore [positiveRow, zeroRow] post
  simpa only [List.length_cons, List.length_nil, Nat.reduceAdd, counter_source] using
    PNP.BinaryCounter.zero_executes [] [] n l r

/-- Concrete assembled example whose positive exit performs a backward jump to
global state `0` via `(0, 3)`. Because `counterCore` begins at offset `1`,
relative relocation alone could not express this target. -/
def backwardCounter : Program :=
  assemble [[]] counterCore [[(0,3)], []] []

/-- End-to-end 5-step execution of `backwardCounter` on a single `true` bit:
4 counter steps reach exit state `7`, and 1 blank-preserving exit write jumps
backward to global state `0`. -/
theorem counter_backward_exit (l r : List Symbol) :
    Executes (step backwardCounter)
      (1,l,none,[some true,none] ++ r) 5 (0,l,none,[some false,none] ++ r) := by
  have h := counter_positive [[]] [] [(0,3)] [] 0 [] l r
  have hs : step backwardCounter (7,l,none,[some false,none] ++ r) =
      some (0,l,none,[some false,none] ++ r) := by rfl
  have ht := PNP.BinaryCounter.executes_trans h (Executes.next hs (Executes.refl _))
  simpa [backwardCounter, shiftConfig, PNP.BinaryCounter.field] using ht

end PNP.BinaryTableAssembly
