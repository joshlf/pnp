import PNP.BinaryCounter

/-!
# Binary Fuel Countdown Loop

Builds a concrete 8-state three-symbol `TM0` machine (`program`) by wiring the
positive exit of `PNP.BinaryCounter` back to `enter` (`restartRow`) and halting
at the zero exit (`haltRow`). Repeatedly decrements an arbitrary little-endian
bit field `bits` to `0^(bits.length)` and establishes the exact amortized
physical step count `cost bits = 8 * value bits + 4 * bits.length + 3 - 3 * ones bits`.

## Scope and modeling boundaries
- Every transition in `cost` is a physical `TM0` move or write, including each
  blank-preserving restart transition at `positive` and the final restoring
  zero-detection pass.
- Both blank delimiters and all cells outside the fixed-width bit field remain
  unchanged (`countdown_frame`).
-/
namespace PNP.BinaryFuelLoop
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryCounter
set_option maxHeartbeats 1000000

/-- Exit row installed at `positive`: resumes at `enter` in one physical,
delimiter-preserving blank write. -/
def restartRow : List BinaryMachine.Instruction := [(enter, 3), (enter, 0), (enter, 0)]
/-- Concrete 8-state countdown machine formed by installing `restartRow` at
`positive` and `haltRow` at `zero` in `BinaryCounter.programWithExits`. -/
def program : BinaryMachine.Program := programWithExits restartRow haltRow

/-- On any delimited field at `positive`, `program` steps in one transition back
to `enter` without altering the tape. -/
@[simp] theorem restarts (l r : List Symbol) (bits : Word) :
    step program (field positive l bits r) = some (field enter l bits r) := rfl

/-- On any delimited field at `zero`, `program` halts. -/
@[simp] theorem halts (l r : List Symbol) (bits : Word) :
    step program (field zero l bits r) = none := rfl

/-- An all-`false` bit word has zero `true` bits. -/
@[simp] theorem ones_replicate_false (n : Nat) : ones (List.replicate n false) = 0 := by
  induction n <;> simp_all [List.replicate_succ, ones]

private theorem countdown_aux (v : Nat) (l r : List Symbol) :
    ∀ bits : Word, value bits = v →
      ∃ t, Executes (step program) (field enter l bits r) t
        (field zero l (List.replicate bits.length false) r) ∧
        t + 3 * ones bits = 8 * value bits + 4 * bits.length + 3 := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro bits hv
      by_cases hz : value bits = 0
      · have he := (value_eq_zero_iff bits).mp hz
        refine ⟨4 * bits.length + 3, ?_, ?_⟩
        · simpa only [program, ← he] using zero_executes restartRow haltRow bits.length l r
        · rw [hz, he, ones_replicate_false]
          simp
      · have hp : 0 < value bits := by omega
        obtain ⟨j, u, rfl⟩ := positive_shape bits hp
        let out := List.replicate j true ++ false :: u
        have hd : value out + 1 = value (List.replicate j false ++ true :: u) :=
          positive_value j u
        have hw : out.length = (List.replicate j false ++ true :: u).length :=
          positive_width j u
        obtain ⟨t, ht, hc⟩ := ih (value out) (by omega) out rfl
        have he := executes_trans (positive_executes restartRow haltRow j u l r)
          (Executes.next (restarts l r out) ht)
        rw [hw] at he
        refine ⟨(3 * j + 4) + (t + 1), he, ?_⟩
        have hpot := positive_potential_identity j u
        change (3 * j + 4) + 3 * ones (List.replicate j false ++ true :: u) =
          7 + 3 * ones out at hpot
        omega

/-- Exact potential identity for complete countdown execution: counting all
positive decrements, head returns, restart steps, and the final restoring zero
detection yields `t + 3 * ones bits = 8 * value bits + 4 * bits.length + 3`. -/
theorem countdown_executes (bits : Word) (l r : List Symbol) :
    ∃ t, Executes (step program) (field enter l bits r) t
      (field zero l (List.replicate bits.length false) r) ∧
      t + 3 * ones bits = 8 * value bits + 4 * bits.length + 3 :=
  countdown_aux (value bits) l r bits rfl

/-- Amortized upper bound `t ≤ 8 * value bits + 4 * bits.length + 3` on actual
machine execution of `program`, rather than a recurrence over an abstract
decrement function. -/
theorem countdown_bound (bits : Word) (l r : List Symbol) :
    ∃ t, Executes (step program) (field enter l bits r) t
      (field zero l (List.replicate bits.length false) r) ∧
      t ≤ 8 * value bits + 4 * bits.length + 3 := by
  obtain ⟨t, he, hc⟩ := countdown_executes bits l r
  exact ⟨t, he, by omega⟩

/-- Exact physical step count for counting `bits` down to zero, written in
natural-number arithmetic. -/
def cost (bits : Word) : Nat := 8 * value bits + 4 * bits.length + 3 - 3 * ones bits

/-- `program` executes from `field enter l bits r` to the zeroed field at `zero`
in exactly `cost bits` physical steps. -/
theorem countdown_exact (bits : Word) (l r : List Symbol) :
    Executes (step program) (field enter l bits r) (cost bits)
      (field zero l (List.replicate bits.length false) r) := by
  obtain ⟨t, he, hc⟩ := countdown_executes bits l r
  have ht : cost bits = t := by unfold cost; omega
  rw [ht]
  exact he

/-- Any `boundedRun` of `program` with fuel at least `cost bits` halts at `zero`
with the zeroed bit field and exact step count `cost bits`. -/
theorem exact_runtime (bits : Word) (l r : List Symbol) (fuel : Nat)
    (hf : cost bits ≤ fuel) :
    boundedRun program fuel (field enter l bits r) =
      (field zero l (List.replicate bits.length false) r, cost bits) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (countdown_exact bits l r) (halts l r _) fuel hf

/-- The same exact step count `cost bits` holds in Mathlib's ordinary
three-symbol `Turing.TM0` semantics. -/
theorem actual_moves (bits : Word) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program)) (toConfig (field enter l bits r))
      (cost bits) (toConfig (field zero l (List.replicate bits.length false) r)) :=
  executes_toTM0 _ (countdown_exact bits l r)

/-- Natural-number upper bound `cost bits ≤ 8 * value bits + 4 * bits.length + 3`. -/
theorem cost_le (bits : Word) : cost bits ≤ 8 * value bits + 4 * bits.length + 3 :=
  Nat.sub_le _ _

/-- Both blank delimiters and every tape cell outside the original bit field
are unchanged by the complete countdown. -/
theorem countdown_frame (bits : Word) (l r : List Symbol) (i : Int)
    (hi : i ≤ 0 ∨ (bits.length : Int) < i) :
    cell (field enter l bits r).2 i =
      cell (field zero l (List.replicate bits.length false) r).2 i :=
  field_frame enter zero l r bits _ (by simp) i hi

end PNP.BinaryFuelLoop
