import PNP.BinaryCounter

/-! A concrete repeatedly decrementing finite-state machine. Returning from a
positive call costs one additional blank-preserving write; the final zero call
restores the field and halts. The aggregate theorem counts those physical steps. -/
namespace PNP.BinaryFuelLoop
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryCounter
set_option maxHeartbeats 1000000

/-- The positive exit resumes at entry in one physical, delimiter-preserving write. -/
def restartRow : List BinaryMachine.Instruction := [(enter, 3), (enter, 0), (enter, 0)]
def program : BinaryMachine.Program := programWithExits restartRow haltRow

@[simp] theorem restarts (l r : List Symbol) (bits : Word) :
    step program (field positive l bits r) = some (field enter l bits r) := rfl

@[simp] theorem halts (l r : List Symbol) (bits : Word) :
    step program (field zero l bits r) = none := rfl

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

/-- All positive decrements, all head returns, each restart, and the final
restoring zero detection are counted in this exact potential identity. -/
theorem countdown_executes (bits : Word) (l r : List Symbol) :
    ∃ t, Executes (step program) (field enter l bits r) t
      (field zero l (List.replicate bits.length false) r) ∧
      t + 3 * ones bits = 8 * value bits + 4 * bits.length + 3 :=
  countdown_aux (value bits) l r bits rfl

/-- The amortized bound is on actual machine execution, rather than a numeric
recurrence merely assigned to a high-level decrement function. -/
theorem countdown_bound (bits : Word) (l r : List Symbol) :
    ∃ t, Executes (step program) (field enter l bits r) t
      (field zero l (List.replicate bits.length false) r) ∧
      t ≤ 8 * value bits + 4 * bits.length + 3 := by
  obtain ⟨t, he, hc⟩ := countdown_executes bits l r
  exact ⟨t, he, by omega⟩

/-- Exact count, expressed without potentially negative integer arithmetic. -/
def cost (bits : Word) : Nat := 8 * value bits + 4 * bits.length + 3 - 3 * ones bits

theorem countdown_exact (bits : Word) (l r : List Symbol) :
    Executes (step program) (field enter l bits r) (cost bits)
      (field zero l (List.replicate bits.length false) r) := by
  obtain ⟨t, he, hc⟩ := countdown_executes bits l r
  have ht : cost bits = t := by unfold cost; omega
  rw [ht]
  exact he

theorem exact_runtime (bits : Word) (l r : List Symbol) (fuel : Nat)
    (hf : cost bits ≤ fuel) :
    boundedRun program fuel (field enter l bits r) =
      (field zero l (List.replicate bits.length false) r, cost bits) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (countdown_exact bits l r) (halts l r _) fuel hf

/-- The same aggregate count in Mathlib's ordinary three-symbol TM0 semantics. -/
theorem actual_moves (bits : Word) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program)) (toConfig (field enter l bits r))
      (cost bits) (toConfig (field zero l (List.replicate bits.length false) r)) :=
  executes_toTM0 _ (countdown_exact bits l r)

theorem cost_le (bits : Word) : cost bits ≤ 8 * value bits + 4 * bits.length + 3 :=
  Nat.sub_le _ _

/-- Both delimiters and every cell outside the original bit field are unchanged. -/
theorem countdown_frame (bits : Word) (l r : List Symbol) (i : Int)
    (hi : i ≤ 0 ∨ (bits.length : Int) < i) :
    cell (field enter l bits r).2 i =
      cell (field zero l (List.replicate bits.length false) r).2 i :=
  field_frame enter zero l r bits _ (by simp) i hi

end PNP.BinaryFuelLoop
