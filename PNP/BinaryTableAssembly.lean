import PNP.BinarySubroutineComposition
import PNP.BinaryCounter

/-!
Assembly of counted finite-table subroutines with global continuation rows.
Working rows are relocated; caller-owned exits are inserted verbatim, so they
can jump backwards to earlier blocks. Source exits are empty rows and cannot
perform a successful transition. Consequently every successful source trace
transports with exactly the original physical transition count, without an
additional trace invariant. No unsuccessful-step or halt preservation is claimed.
-/
namespace PNP.BinaryTableAssembly

open PNP.BinaryMachine PNP.ClockedSearch
open PNP.BinarySubroutineComposition

/-- A source subroutine has working rows followed by unreachable-as-actions
empty exit rows. The execution may arrive at an exit but cannot execute it. -/
def source (core : Program) (exits : Nat) : Program :=
  core ++ List.replicate exits []

/-- Relocate only working rows. Exit rows already contain global target labels
and are installed without modification. All listed rows occupy real states. -/
def assemble (pre core exits post : Program) : Program :=
  pre ++ (relocate pre.length core ++ (exits ++ post))

@[simp] theorem source_length (core : Program) (exits : Nat) :
    (source core exits).length = core.length + exits := by simp [source]

@[simp] theorem assemble_length (pre core exits post : Program) :
    (assemble pre core exits post).length =
      pre.length + core.length + exits.length + post.length := by
  simp [assemble, Nat.add_assoc]

/-- Every successfully selected source instruction comes from a working row;
empty exit rows cannot produce instructions, even for malformed symbol indices. -/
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

/-- At working labels, the source lookup is exactly the core lookup. -/
theorem lookup_source (core : Program) (exits q : Nat) (a : Symbol)
    (hq : q < core.length) :
    lookup (source core exits) q a = lookup core q a := by
  simp only [lookup, source, List.getElem?_append_left hq]

/-- At relocated working labels, assembly relocates the selected successor
without changing its action or its optional-lookup status. -/
theorem lookup_assemble (pre core exits post : Program) (q : Nat) (a : Symbol)
    (hq : q < core.length) :
    lookup (assemble pre core exits post) (pre.length + q) a =
      (lookup core q a).map (relocateInstruction pre.length) := by
  exact lookup_linked pre core (exits ++ post) q a hq

/-- Installed exit lookup returns the global instruction verbatim. -/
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

/-- The caller may then execute an installed exit as one ordinary action.
Its successor is already a global label and may precede this block. -/
theorem step_exit (pre core exits post : Program) (j : Nat) (t t' : TapeData)
    (ins : BinaryMachine.Instruction) (hj : j < exits.length)
    (hl : lookup exits j t.2.1 = some ins)
    (hn : ins.1 < (assemble pre core exits post).length)
    (ha : action ins.2 t = some t') :
    step (assemble pre core exits post) (pre.length + core.length + j, t) =
      some (ins.1, t') := by
  simp only [step, lookup_exit pre core exits post j t.2.1 hj,
    hl, Option.bind_some, hn, ↓reduceIte, ha, Option.map_some]

/-- A blank-preserving exit transfer costs one write. Head position and both
frames are unchanged; the global target may be a backward continuation. -/
theorem exit_transfer (pre core exits post : Program) (j next : Nat)
    (l r : List Symbol) (hj : j < exits.length)
    (hl : lookup exits j none = some (next,3))
    (hn : next < (assemble pre core exits post).length) :
    step (assemble pre core exits post) (pre.length + core.length + j,l,none,r) =
      some (next,l,none,r) :=
  step_exit pre core exits post j (l,none,r) (l,none,r) (next,3) hj hl hn rfl

/-- A source move/write is preserved exactly. Since source exits are empty,
this theorem never relates any action of an installed continuation row. -/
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

/-- Every successful source trace transports with zero linking overhead.
No intermediate-state invariant is required: empty source exits rule out
executing a patched row automatically. The final state may be such an exit. -/
theorem executes_assembled (pre core exits post : Program) {c d : Config} {t : Nat}
    (h : Executes (step (source core exits.length)) c t d) :
    Executes (step (assemble pre core exits post))
      (shiftConfig pre.length c) t (shiftConfig pre.length d) := by
  induction h with
  | refl c => exact Executes.refl _
  | next hs _ ih => exact Executes.next (step_assembled pre core exits post hs) ih

/-- Convenience form for a caller-parametric table instantiated with empty
exit rows. Its existing proof is reused after a single table identity. -/
theorem executes_assembled_of_eq (pre core exits post p : Program)
    (hp : p = source core exits.length) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) :
    Executes (step (assemble pre core exits post))
      (shiftConfig pre.length c) t (shiftConfig pre.length d) := by
  subst p
  exact executes_assembled pre core exits post h

/-- The assembled trace is an actual three-symbol ordinary TM0 trace, with
exactly the source number of moves and writes. -/
theorem actual_executes_assembled (pre core exits post : Program)
    {c d : Config} {t : Nat}
    (h : Executes (step (source core exits.length)) c t d) :
    Executes (Turing.TM0.step (machine (assemble pre core exits post)))
      (toConfig (shiftConfig pre.length c)) t (toConfig (shiftConfig pre.length d)) :=
  executes_toTM0 _ (executes_assembled pre core exits post h)

/-- Assembly still gives an ordinary finite-control target machine. -/
theorem assemble_finite_control (pre core exits post : Program) :
    Turing.TM0.Supports (machine (assemble pre core exits post))
      {q | q < pre.length + core.length + exits.length + post.length + 1} := by
  simpa only [assemble_length] using finite_control (assemble pre core exits post)

/-- The verified counter supplies a concrete integration example. -/
def counterCore : Program := (PNP.BinaryCounter.programWithExits [] []).take 6

theorem counter_source : source counterCore 2 = PNP.BinaryCounter.programWithExits [] [] := rfl

/-- A positive counter call arrives at any caller-owned global continuation
without executing that row. Backward targets in either exit are allowed. -/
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

/-- This continuation makes a genuine backward jump to global state zero.
The source counter starts at global state one, so ordinary relative relocation
of every instruction could not express this continuation. -/
def backwardCounter : Program :=
  assemble [[]] counterCore [[(0,3)], []] []

theorem counter_backward_exit (l r : List Symbol) :
    Executes (step backwardCounter)
      (1,l,none,[some true,none] ++ r) 5 (0,l,none,[some false,none] ++ r) := by
  have h := counter_positive [[]] [] [(0,3)] [] 0 [] l r
  have hs : step backwardCounter (7,l,none,[some false,none] ++ r) =
      some (0,l,none,[some false,none] ++ r) := by rfl
  have ht := PNP.BinaryCounter.executes_trans h (Executes.next hs (Executes.refl _))
  simpa [backwardCounter, shiftConfig, PNP.BinaryCounter.field] using ht

end PNP.BinaryTableAssembly
