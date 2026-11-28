import PNP.ClockedOracle
import PNP.ClockedSearch

/-! A fueled operational interface for deterministic oracle interaction.
An ordinary transition and an oracle query each consume exactly one step.
This is a generic operational machine, not yet a coded oracle Turing machine.
Unrolling is used only as a proof connection to the existing finite adversary;
the direct transcript follows only the answers of the supplied oracle. -/

namespace PNP.OracleFuel

inductive Instruction (C α : Type) where
  | halt : Option Bool → Instruction C α
  | step : C → Instruction C α
  | query : α → (Bool → C) → Instruction C α

abbrev Machine (C α : Type) := C → Instruction C α

variable {C α : Type}

def transition (M : Machine C α) (A : α → Bool) (c : C) : Option C :=
  match M c with
  | .halt _ => none
  | .step d => some d
  | .query q next => some (next (A q))

def output (M : Machine C α) (c : C) : Option Bool :=
  match M c with
  | .halt b => b
  | _ => none

/-- Output after at most the supplied number of operational transitions.
A successful terminal configuration is recognized even with zero fuel. -/
def evalOracle (M : Machine C α) (A : α → Bool) (c : C) (fuel : Nat) : Option Bool :=
  output M (ClockedSearch.run (transition M A) fuel c).1

def transcript (M : Machine C α) (A : α → Bool) : Nat → C → List α
  | 0, _ => []
  | fuel + 1, c => match M c with
    | .halt _ => []
    | .step d => transcript M A fuel d
    | .query q next => q :: transcript M A fuel (next (A q))

def unroll (M : Machine C α) : Nat → C → ClockedOracle.QueryTree α
  | 0, c => .halt (output M c)
  | fuel + 1, c => match M c with
    | .halt b => .halt b
    | .step d => unroll M fuel d
    | .query q next => .query q (fun b => unroll M fuel (next b))

/-- The proof-level tree has exactly the actual bounded operational answer,
including already-halted zero-fuel runs, invalid outputs and timeouts. -/
theorem unroll_outcome (M : Machine C α) (A : α → Bool) (fuel : Nat) (c : C) :
    ClockedOracle.outcome (unroll M fuel c) A = evalOracle M A c fuel := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
      cases h : M c <;>
        simp [unroll, ClockedOracle.outcome, evalOracle, ClockedSearch.run,
          transition, output, h, ih]

theorem unroll_queries (M : Machine C α) (A : α → Bool) (fuel : Nat) (c : C) :
    ClockedOracle.queries (unroll M fuel c) A = transcript M A fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
      cases h : M c <;> simp [unroll, ClockedOracle.queries, transcript, h, ih]

/-- Every query is charged against an actual consumed operational step. -/
theorem transcript_le_steps (M : Machine C α) (A : α → Bool) (fuel : Nat) (c : C) :
    (transcript M A fuel c).length ≤ (ClockedSearch.run (transition M A) fuel c).2 := by
  induction fuel generalizing c with
  | zero => simp [transcript, ClockedSearch.run]
  | succ fuel ih =>
      cases h : M c with
      | halt b => simp [transcript, ClockedSearch.run, transition, h]
      | step d =>
          simpa [transcript, ClockedSearch.run, transition, h] using
            Nat.le_succ_of_le (ih d)
      | query q next =>
          simpa [transcript, ClockedSearch.run, transition, h] using
            Nat.succ_le_succ (ih (next (A q)))

theorem transcript_length_le (M : Machine C α) (A : α → Bool) (fuel : Nat) (c : C) :
    (transcript M A fuel c).length ≤ fuel :=
  Nat.le_trans (transcript_le_steps M A fuel c) (ClockedSearch.run_count_le _ _ _)

theorem unroll_queries_length_le (M : Machine C α) (A : α → Bool) (fuel : Nat) (c : C) :
    (ClockedOracle.queries (unroll M fuel c) A).length ≤ fuel := by
  rw [unroll_queries]
  exact transcript_length_le M A fuel c

/-- Agreement on the actually visited queries preserves the bounded outcome;
it also preserves a timeout, without exploring unused branches. -/
theorem eval_eq_of_transcript_agreement (M : Machine C α) (A B : α → Bool)
    (fuel : Nat) (c : C)
    (h : ∀ q ∈ transcript M A fuel c, B q = A q) :
    evalOracle M B c fuel = evalOracle M A c fuel := by
  rw [←unroll_outcome, ←unroll_outcome]
  exact ClockedOracle.outcome_eq_of_agree _ _ _ (by simpa [unroll_queries] using h)

variable [DecidableEq α]

def stage (M : Machine C α) (fuel : Nat) (c : C) (block : List α) :
    ClockedOracle.Stage (α := α) := ⟨unroll M fuel c, block⟩

omit [DecidableEq α] in
theorem stage_freshReady (M : Machine C α) (fuel : Nat) (c : C)
    (s : ClockedOracle.State (α := α)) (block : List α)
    (hd : block.Nodup) (he : ∀ q ∈ block, s.oracle q = false)
    (hf : ∀ q ∈ block, q ∉ s.frozen) (hsize : fuel < block.length) :
    ClockedOracle.FreshReady s (stage M fuel c block) := by
  exact ⟨hd, he, hf, Nat.lt_of_le_of_lt (unroll_queries_length_le M s.oracle fuel c) hsize⟩

theorem advance_preserves_transcript (M : Machine C α) (fuel : Nat) (c : C)
    (s : ClockedOracle.State (α := α)) (block : List α) :
    transcript M (ClockedOracle.advance s (stage M fuel c block)).oracle fuel c =
      transcript M s.oracle fuel c := by
  rw [←unroll_queries, ←unroll_queries]
  exact ClockedOracle.advance_preserves_queries s (stage M fuel c block)

/-- The existing finite adversary now defeats a fueled operational run, with
its query-count premise discharged by the transition semantics above. -/
theorem advance_defeats (M : Machine C α) (fuel : Nat) (c : C)
    (s : ClockedOracle.State (α := α)) (block : List α)
    (hd : block.Nodup) (he : ∀ q ∈ block, s.oracle q = false)
    (hf : ∀ q ∈ block, q ∉ s.frozen) (hsize : fuel < block.length) :
    evalOracle M (ClockedOracle.advance s (stage M fuel c block)).oracle c fuel ≠
      some (block.any (ClockedOracle.advance s (stage M fuel c block)).oracle) := by
  have h := ClockedOracle.defeat_of_projection _ (stage M fuel c block)
    (ClockedOracle.advance_project_defeats_fresh s (stage M fuel c block)
      (stage_freshReady M fuel c s block hd he hf hsize))
  simpa only [ClockedOracle.Defeated, stage, unroll_outcome] using h

end PNP.OracleFuel
