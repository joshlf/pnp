import PNP.OneQueryCandidate
import PNP.BoundedAcceptance

/-!
# Linear-Clock One-Query Reduction (`PNP.OracleOneQueryReduction`)

This module derives a linear-time (`coefficient e a b * (|x| + 1)`) one-query
oracle reduction from the abstract trace specification
`PNP.OneQueryCandidate.IntendedQuery`.

Given a single-tape ordinary machine code `e` running in exponential time
`2^(a * |x| + b)`, the coded oracle program `code e a b` issues the single
query `BoundedAcceptance.encode e x (a * |x| + b)` and halts with the oracle's
answer (`query_with_clock`). Relative to any finite extension
`finiteOracle BoundedAcceptance.baseline S` whose insertions `S` all begin with
`true` (so they do not collide with the `false`-prefixed reserved query
channel), the oracle returns the exact bounded evaluation of `e` (`reserved_answer`),
yielding:
- `reduces_language`: linear-clock oracle decision of any language `J` decided
  by `e` in time `2^(a * |x| + b)`.
- `reduces_sat`: linear-clock oracle decision of `OracleCircuit.Sat` from an
  ordinary exponential-time SAT decider `e`.

**Scope boundary:** Both the trace property `IntendedQuery` and the ordinary
exponential-time decider `e` are explicit hypotheses here; `IntendedQuery` is
discharged in `PNP.OracleOneQueryApplication`, while any exponential-time
circuit solver remains an external premise.
-/
namespace PNP.OracleOneQueryReduction
open PNP.BinaryMachine (Word)
open PNP.OracleTapeMachine
open PNP.ClockedSearch (Executes run_of_executes_to_halt)

/-- Linear clock multiplier `3*a + 3*e + 3*b + 31` dominating the exact step
count `OneQueryCandidate.cost e a b n` via `coefficient e a b * (n + 1)`. -/
 def coefficient (e a b : Nat) : Nat := 3*a+3*e+3*b+31
/-- Natural-number encoding of `OneQueryCandidate.program e a b` under
`Encodable.encode`. -/
 def code (e a b : Nat) : Nat := Encodable.encode (PNP.OneQueryCandidate.program e a b)

/-- The exact one-query step count `cost e a b n` is bounded above by the linear
clock `coefficient e a b * (n + 1)`. -/
 theorem cost_bound (e a b n : Nat) :
    PNP.OneQueryCandidate.cost e a b n≤coefficient e a b*(n+1) := by
  unfold PNP.OneQueryCandidate.cost coefficient
  nlinarith [Nat.zero_le (e*n),Nat.zero_le (b*n)]

/-- The linear clock coefficient `coefficient e a b` is always strictly positive. -/
 theorem coefficient_positive (e a b : Nat) : 0<coefficient e a b := by unfold coefficient; omega

/-- If `machine p` executes from `c` to a halting configuration `d` in `t` steps,
then `run p A fuel c = d` for every `fuel ≥ t`. -/
 theorem run_of_trace (p : Program) (A : Word→Bool) {c d : Config} {t fuel : Nat}
    (he : Executes (PNP.OracleFuel.transition (machine p) A) c t d)
    (b : Option Bool) (hh : machine p d=.halt b) (ht : t≤fuel) : run p A fuel c=d := by
  rw [run_corresponds,run_of_executes_to_halt _ he
    (by simp only [PNP.OracleFuel.transition,hh]) fuel ht]

/-- A halting configuration emits an empty query transcript for any step budget. -/
 theorem transcript_halt (p : Program) (A : Word→Bool) (c : Config) (b : Option Bool)
    (hh : machine p c=.halt b) (t : Nat) : transcript p A t c=[] := by
  cases t <;> simp [transcript,hh]

/-- Additivity of `transcript`: running for `t + u` steps concatenates the
first `t` steps' transcript with the next `u` steps' transcript starting from
`run p A t c`. -/
 theorem transcript_add (p : Program) (A : Word→Bool) (t u : Nat) (c : Config) :
    transcript p A (t+u) c=transcript p A t c++transcript p A u (run p A t c) := by
  induction t generalizing c with
  | zero => simp [transcript,run]
  | succ t ih =>
    cases hm : machine p c with
    | halt b => simp [transcript,run,hm,transcript_halt p A c b hm]
    | step d => simpa only [Nat.succ_add,transcript,run,hm] using ih d
    | query q next =>
      simpa only [Nat.succ_add,transcript,run,hm,List.cons_append] using
        (congrArg (fun xs => q::xs) (ih (next (A q))))

/-- Under `IntendedQuery`, supplying any fuel `≥ cost e a b x.length` evaluates
`code e a b` on oracle `A` to `some (A (encode e x (a*|x|+b)))` with that
packet as the sole entry of `transcriptCode`. -/
theorem query_with_clock (hquery : PNP.OneQueryCandidate.IntendedQuery)
    (e a b : Nat) (A : Word→Bool) (x : Word) (fuel : Nat)
    (hf : PNP.OneQueryCandidate.cost e a b x.length≤fuel) :
    evalCode (code e a b) A x fuel=some (A (PNP.BoundedAcceptance.encode e x (a*x.length+b))) ∧
    transcriptCode (code e a b) A x fuel=[PNP.BoundedAcceptance.encode e x (a*x.length+b)] := by
  obtain ⟨c,he,hh,htr⟩ := hquery e a b A x
  have hr := run_of_trace _ A he _ hh hf
  constructor
  · simp only [evalCode,code,decodeProgram_encode,evaluate,hr,PNP.OracleFuel.output,hh]
  · simp only [transcriptCode,code,decodeProgram_encode]
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hf
    rw [hu,transcript_add,htr,run_of_trace _ A he _ hh le_rfl,
      transcript_halt _ A c _ hh u,List.append_nil]

/-- On the reserved `false`-prefixed query channel, any finite extension `S` of
`BoundedAcceptance.baseline` containing only `true`-prefixed strings still
returns the exact bounded evaluation value `v` of ordinary machine `e`. -/
 theorem reserved_answer (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z)
    (e a b : Nat) (x : Word) (v : Bool)
    (hv : PNP.BinaryMachine.evalCode e x (2^(a*x.length+b))=some v) :
    finiteOracle PNP.BoundedAcceptance.baseline S
      (PNP.BoundedAcceptance.encode e x (a*x.length+b))=v := by
  rw [PNP.BoundedAcceptance.reserved_extension_encode S hS,hv]
  cases v <;> rfl

/-- Conditional language reduction: if ordinary machine `e` decides `J` in time
`2^(a*|x|+b)`, then oracle program `code e a b` decides `J` in linear time
`coefficient e a b * (|x|+1)` relative to `finiteOracle baseline S`. -/
theorem reduces_language (hquery : PNP.OneQueryCandidate.IntendedQuery)
    (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z) (e a b : Nat) (J : Word→Bool)
    (hv : ∀ x,PNP.BinaryMachine.evalCode e x (2^(a*x.length+b))=some (J x)) (x : Word) :
    evalCode (code e a b) (finiteOracle PNP.BoundedAcceptance.baseline S) x
      (coefficient e a b*(x.length+1))=some (J x) := by
  have h := (query_with_clock hquery e a b (finiteOracle PNP.BoundedAcceptance.baseline S) x
    _ (cost_bound e a b x.length)).1
  rwa [reserved_answer S hS e a b x (J x) (hv x)] at h

/-- Conditional finite-table SAT reduction: if ordinary machine `e` decides
`OracleCircuit.Sat (finiteOracle baseline S)` on every word `x` (including
malformed encodings) within `2^(a*|x|+b)` steps, then `code e a b` decides the
same language in linear oracle clock `coefficient e a b * (|x|+1)^1`. -/
theorem reduces_sat (hquery : PNP.OneQueryCandidate.IntendedQuery)
    (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z) (e a b : Nat)
    (hv : ∀ x : Word,∃ v : Bool,
      PNP.BinaryMachine.evalCode e x (2^(a*x.length+b))=some v ∧
      (v=true ↔ PNP.OracleCircuit.Sat (finiteOracle PNP.BoundedAcceptance.baseline S) x)) :
    ∀ x : Word,∃ v : Bool,
      evalCode (code e a b) (finiteOracle PNP.BoundedAcceptance.baseline S) x
        (coefficient e a b*(x.length+1)^1)=some v ∧
      (v=true ↔ PNP.OracleCircuit.Sat (finiteOracle PNP.BoundedAcceptance.baseline S) x) := by
  intro x
  obtain ⟨v,he,hv⟩ := hv x
  refine ⟨v,?_,hv⟩
  have h := (query_with_clock hquery e a b (finiteOracle PNP.BoundedAcceptance.baseline S) x
    _ (cost_bound e a b x.length)).1
  simpa only [Nat.pow_one,reserved_answer S hS e a b x v he] using h

end PNP.OracleOneQueryReduction
