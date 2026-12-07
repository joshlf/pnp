import PNP.BinaryFuelLoop

/-! The concrete countdown physically visits every fixed-width assignment.
These are executions of the existing three-symbol program, without an assumed
circuit callback, tape-preservation callback, or high-level enumeration cost. -/
namespace PNP.BinaryAssignmentEnumeration
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryCounter
set_option maxHeartbeats 1000000

/-- Little-endian binary values uniquely determine words of a fixed width;
high-order zero padding is harmless once the width is fixed. -/
theorem value_injective_of_length_eq {xs ys : Word}
    (hlen : xs.length=ys.length) (hvalue : value xs=value ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
      have hy : ys=[] := List.length_eq_zero_iff.mp hlen.symm
      exact hy.symm
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have htail : xs.length=ys.length := by simpa using hlen
          cases x <;> cases y <;> simp only [value, Bool.false_eq_true, ↓reduceIte,
            Nat.zero_add] at hvalue
          · exact congrArg (false :: ·) (ih htail (by omega))
          · omega
          · omega
          · exact congrArg (true :: ·) (ih htail (by omega))

/-- The all-ones assignment is maximal among words of the same width. -/
theorem value_le_all_ones (bits : Word) :
    value bits ≤ value (List.replicate bits.length true) := by
  induction bits with
  | nil => exact le_rfl
  | cons b bits ih =>
      cases b <;> simp only [List.length_cons,List.replicate_succ,value,
        Bool.false_eq_true,↓reduceIte,Nat.zero_add] <;> omega

private theorem reaches_entry_aux (v : Nat) (l r : List Symbol) :
    ∀ bits target : Word, value bits=v → target.length=bits.length →
      value target≤value bits → ∃ t,
        Executes (step BinaryFuelLoop.program) (field enter l bits r) t
          (field enter l target r) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro bits target hv hwidth hle
      by_cases he : value target=value bits
      · have hsame := value_injective_of_length_eq hwidth he
        subst target
        exact ⟨0,Executes.refl _⟩
      · have hlt : value target<value bits := by omega
        obtain ⟨j,u,rfl⟩ := positive_shape bits (by omega)
        let out := List.replicate j true ++ false :: u
        have hd : value out+1=value (List.replicate j false ++ true :: u) :=
          positive_value j u
        have hw : out.length=(List.replicate j false ++ true :: u).length :=
          positive_width j u
        obtain ⟨t,ht⟩ := ih (value out) (by omega) out target rfl
          (hwidth.trans hw.symm) (by omega)
        refine ⟨(3*j+4)+(t+1),?_⟩
        exact executes_trans
          (positive_executes BinaryFuelLoop.restartRow haltRow j u l r)
          (Executes.next (BinaryFuelLoop.restarts l r out) ht)

/-- Any lower same-width assignment is reached at the actual entry label after
finitely many complete decrement calls and their counted restart transitions. -/
theorem reaches_entry {bits target : Word} (hwidth : target.length=bits.length)
    (hle : value target≤value bits) (l r : List Symbol) :
    ∃ t, Executes (step BinaryFuelLoop.program) (field enter l bits r) t
      (field enter l target r) :=
  reaches_entry_aux (value bits) l r bits target rfl hwidth hle

/-- The prefix cost and the remaining actual countdown cost partition the exact
whole execution. In particular the visited entry precedes final halting. -/
theorem reaches_entry_with_balance {bits target : Word}
    (hwidth : target.length=bits.length) (hle : value target≤value bits)
    (l r : List Symbol) : ∃ t,
      Executes (step BinaryFuelLoop.program) (field enter l bits r) t
        (field enter l target r) ∧
      t+BinaryFuelLoop.cost target=BinaryFuelLoop.cost bits := by
  obtain ⟨t,ht⟩ := reaches_entry hwidth hle l r
  refine ⟨t,ht,?_⟩
  apply haltsIn_unique (step BinaryFuelLoop.program) (field enter l bits r)
  · exact ⟨_,executes_trans ht (BinaryFuelLoop.countdown_exact target l r),
      BinaryFuelLoop.halts l r _⟩
  · exact ⟨_,BinaryFuelLoop.countdown_exact bits l r,BinaryFuelLoop.halts l r _⟩

/-- Even an empty zero field takes three physical transitions to its exit,
so every countdown suffix has positive cost. -/
theorem countdown_cost_pos (bits : Word) : 0<BinaryFuelLoop.cost bits := by
  by_contra hn
  have hz : BinaryFuelLoop.cost bits=0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hn)
  have h := BinaryFuelLoop.countdown_exact bits [] []
  rw [hz] at h
  cases h

/-- Exhaustive physical assignment enumeration, including the all-zero word
and the unique empty assignment at width zero. -/
theorem enumerates_every_assignment (width : Nat) (target : Word)
    (hwidth : target.length=width) (l r : List Symbol) : ∃ t,
      Executes (step BinaryFuelLoop.program)
        (field enter l (List.replicate width true) r) t (field enter l target r) ∧
      t+BinaryFuelLoop.cost target=BinaryFuelLoop.cost (List.replicate width true) := by
  apply reaches_entry_with_balance
  · simpa using hwidth
  · simpa only [←hwidth] using value_le_all_ones target

/-- Each represented assignment is visited strictly before the final halt,
including zero: its restoring zero-test still remains to be executed. -/
theorem enumerates_before_halt (width : Nat) (target : Word)
    (hwidth : target.length=width) (l r : List Symbol) : ∃ t,
      Executes (step BinaryFuelLoop.program)
        (field enter l (List.replicate width true) r) t (field enter l target r) ∧
      t<BinaryFuelLoop.cost (List.replicate width true) := by
  obtain ⟨t,ht,hbalance⟩ := enumerates_every_assignment width target hwidth l r
  have hp := countdown_cost_pos target
  exact ⟨t,ht,by omega⟩

/-- The same assignment visits are ordinary TM0 transitions with unchanged
prefix cost, not transitions of a numerical evaluator or a surrogate loop. -/
theorem enumerates_every_assignment_TM0 (width : Nat) (target : Word)
    (hwidth : target.length=width) (l r : List Symbol) : ∃ t,
      Executes (Turing.TM0.step (machine BinaryFuelLoop.program))
        (toConfig (field enter l (List.replicate width true) r)) t
        (toConfig (field enter l target r)) ∧
      t+BinaryFuelLoop.cost target=BinaryFuelLoop.cost (List.replicate width true) := by
  obtain ⟨t,ht,hbalance⟩ := enumerates_every_assignment width target hwidth l r
  exact ⟨t,executes_toTM0 _ ht,hbalance⟩

end PNP.BinaryAssignmentEnumeration
