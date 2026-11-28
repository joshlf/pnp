import PNP.ClockedOracle
import PNP.ClockedSearch

/-!
# Fueled Operational Interface for Oracle Machines (`PNP.OracleFuel`)

This module defines a generic, fueled operational interface for deterministic
machines that interact with a Boolean oracle `A : α → Bool`. Each ordinary step
and each oracle query consumes exactly one unit of fuel, so the number of
queries issued during a run is bounded by the supplied fuel (`transcript_length_le`).

To connect operational execution to the finite-stage query-tree adversary in
`PNP.ClockedOracle`, `unroll` expands a fueled operational machine into a
`ClockedOracle.QueryTree` whose outcome and visited query path match
`evalOracle` and `transcript` (`unroll_outcome`, `unroll_queries`). This yields
the operational defeat theorem `advance_defeats` directly from the step bound,
without requiring a separate query-count hypothesis.

**Scope boundary:** `Machine C α` is an abstract transition function over an
arbitrary configuration type `C`; it does not fix a concrete machine coding or
tape layout. Unrolling is used only as a proof bridge, while `transcript`
follows only the actual answers of the supplied oracle.
-/

namespace PNP.OracleFuel

/-- Single-step operational action of a deterministic oracle machine with
configuration type `C` and query type `α`. -/
inductive Instruction (C α : Type) where
  -- Halt immediately with optional Boolean answer (`none` represents an invalid or missing output).
  | halt : Option Bool → Instruction C α
  -- Perform one non-query computation step to the next configuration.
  | step : C → Instruction C α
  -- Query the oracle at `q : α` and branch to the next configuration based on the Boolean answer.
  | query : α → (Bool → C) → Instruction C α

/-- A deterministic operational oracle machine maps each configuration `C` to
its next `Instruction`. -/
abbrev Machine (C α : Type) := C → Instruction C α

variable {C α : Type}

/-- Single-step state transition of `M` relative to oracle `A`: returns `none`
on a halting configuration and `some next` otherwise. -/
def transition (M : Machine C α) (A : α → Bool) (c : C) : Option C :=
  match M c with
  | .halt _ => none
  | .step d => some d
  | .query q next => some (next (A q))

/-- Immediate terminal output at configuration `c`, returning `none` for
non-halting configurations or halting configurations carrying `none`. -/
def output (M : Machine C α) (c : C) : Option Bool :=
  match M c with
  | .halt b => b
  | _ => none

/-- Output of `M` under oracle `A` after at most `fuel` operational transitions
starting from `c`. An already-halted configuration is observed even at `fuel = 0`. -/
def evalOracle (M : Machine C α) (A : α → Bool) (c : C) (fuel : Nat) : Option Bool :=
  output M (ClockedSearch.run (transition M A) fuel c).1

/-- Sequence of oracle queries issued by `M` under oracle `A` from `c` within
`fuel` steps, following only the branch selected by `A`. -/
def transcript (M : Machine C α) (A : α → Bool) : Nat → C → List α
  | 0, _ => []
  | fuel + 1, c => match M c with
    | .halt _ => []
    | .step d => transcript M A fuel d
    | .query q next => q :: transcript M A fuel (next (A q))

/-- Proof-level unrolling of `M` for `fuel` steps from `c` into a
`ClockedOracle.QueryTree` branching on every possible oracle reply. -/
def unroll (M : Machine C α) : Nat → C → ClockedOracle.QueryTree α
  | 0, c => .halt (output M c)
  | fuel + 1, c => match M c with
    | .halt b => .halt b
    | .step d => unroll M fuel d
    | .query q next => .query q (fun b => unroll M fuel (next b))

/-- Evaluating the unrolled query tree on oracle `A` produces the exact same
`Option Bool` result as `evalOracle M A c fuel`, including zero-fuel halts,
invalid outputs, and timeouts. -/
theorem unroll_outcome (M : Machine C α) (A : α → Bool) (fuel : Nat) (c : C) :
    ClockedOracle.outcome (unroll M fuel c) A = evalOracle M A c fuel := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
      cases h : M c <;>
        simp [unroll, ClockedOracle.outcome, evalOracle, ClockedSearch.run,
          transition, output, h, ih]

/-- The query path traced through `unroll M fuel c` on oracle `A` equals the
direct operational `transcript M A fuel c`. -/
theorem unroll_queries (M : Machine C α) (A : α → Bool) (fuel : Nat) (c : C) :
    ClockedOracle.queries (unroll M fuel c) A = transcript M A fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
      cases h : M c <;> simp [unroll, ClockedOracle.queries, transcript, h, ih]

/-- Every oracle query consumes one operational transition, so the transcript
length never exceeds the actual number of steps taken by `ClockedSearch.run`. -/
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

/-- The number of oracle queries asked within `fuel` steps is at most `fuel`. -/
theorem transcript_length_le (M : Machine C α) (A : α → Bool) (fuel : Nat) (c : C) :
    (transcript M A fuel c).length ≤ fuel :=
  Nat.le_trans (transcript_le_steps M A fuel c) (ClockedSearch.run_count_le _ _ _)

/-- The unrolled query tree makes at most `fuel` queries along any oracle `A`. -/
theorem unroll_queries_length_le (M : Machine C α) (A : α → Bool) (fuel : Nat) (c : C) :
    (ClockedOracle.queries (unroll M fuel c) A).length ≤ fuel := by
  rw [unroll_queries]
  exact transcript_length_le M A fuel c

/-- If oracles `A` and `B` agree on every query in `transcript M A fuel c`, then
`evalOracle` returns the same result (including `none` on timeout) under `B` and
`A`, without inspecting unvisited branches. -/
theorem eval_eq_of_transcript_agreement (M : Machine C α) (A B : α → Bool)
    (fuel : Nat) (c : C)
    (h : ∀ q ∈ transcript M A fuel c, B q = A q) :
    evalOracle M B c fuel = evalOracle M A c fuel := by
  rw [←unroll_outcome, ←unroll_outcome]
  exact ClockedOracle.outcome_eq_of_agree _ _ _ (by simpa [unroll_queries] using h)

variable [DecidableEq α]

/-- Packages a fueled operational run `(M, fuel, c)` together with a candidate
block `block` as a `ClockedOracle.Stage` via `unroll`. -/
def stage (M : Machine C α) (fuel : Nat) (c : C) (block : List α) :
    ClockedOracle.Stage (α := α) := ⟨unroll M fuel c, block⟩

omit [DecidableEq α] in
/-- Discharges `ClockedOracle.FreshReady` for `stage M fuel c block` whenever
`block` is duplicate-free, initially false, unfrozen, and strictly larger than
`fuel`. -/
theorem stage_freshReady (M : Machine C α) (fuel : Nat) (c : C)
    (s : ClockedOracle.State (α := α)) (block : List α)
    (hd : block.Nodup) (he : ∀ q ∈ block, s.oracle q = false)
    (hf : ∀ q ∈ block, q ∉ s.frozen) (hsize : fuel < block.length) :
    ClockedOracle.FreshReady s (stage M fuel c block) := by
  exact ⟨hd, he, hf, Nat.lt_of_le_of_lt (unroll_queries_length_le M s.oracle fuel c) hsize⟩

/-- Advancing `ClockedOracle.State` on `stage M fuel c block` does not alter the
operational transcript of `M` within `fuel` steps. -/
theorem advance_preserves_transcript (M : Machine C α) (fuel : Nat) (c : C)
    (s : ClockedOracle.State (α := α)) (block : List α) :
    transcript M (ClockedOracle.advance s (stage M fuel c block)).oracle fuel c =
      transcript M s.oracle fuel c := by
  rw [←unroll_queries, ←unroll_queries]
  exact ClockedOracle.advance_preserves_queries s (stage M fuel c block)

/-- Operational defeat theorem: under a duplicate-free, initially false, unfrozen
`block` with `fuel < block.length`, advancing `s` produces an oracle on which
`evalOracle M _ c fuel` disagrees with `some (block.any _)`. -/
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
