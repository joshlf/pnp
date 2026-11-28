import PNP.OneQueryCandidate
import PNP.BoundedAcceptance

/-! Physical one-query traces imply a linear-clock reduction. The genuine
ordinary exponential-time circuit solver remains an explicit premise. -/
namespace PNP.OracleOneQueryReduction
open PNP.BinaryMachine (Word)
open PNP.OracleTapeMachine
open PNP.ClockedSearch (Executes run_of_executes_to_halt)

 def coefficient (e a b : Nat) : Nat := 3*a+3*e+3*b+31
 def code (e a b : Nat) : Nat := Encodable.encode (PNP.OneQueryCandidate.program e a b)

 theorem cost_bound (e a b n : Nat) :
    PNP.OneQueryCandidate.cost e a b n≤coefficient e a b*(n+1) := by
  unfold PNP.OneQueryCandidate.cost coefficient
  nlinarith [Nat.zero_le (e*n),Nat.zero_le (b*n)]

 theorem coefficient_positive (e a b : Nat) : 0<coefficient e a b := by unfold coefficient; omega

 theorem run_of_trace (p : Program) (A : Word→Bool) {c d : Config} {t fuel : Nat}
    (he : Executes (PNP.OracleFuel.transition (machine p) A) c t d)
    (b : Option Bool) (hh : machine p d=.halt b) (ht : t≤fuel) : run p A fuel c=d := by
  rw [run_corresponds,run_of_executes_to_halt _ he
    (by simp only [PNP.OracleFuel.transition,hh]) fuel ht]

 theorem transcript_halt (p : Program) (A : Word→Bool) (c : Config) (b : Option Bool)
    (hh : machine p c=.halt b) (t : Nat) : transcript p A t c=[] := by
  cases t <;> simp [transcript,hh]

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

/-- The exact constructed query remains the sole query at any larger clock. -/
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

 theorem reserved_answer (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z)
    (e a b : Nat) (x : Word) (v : Bool)
    (hv : PNP.BinaryMachine.evalCode e x (2^(a*x.length+b))=some v) :
    finiteOracle PNP.BoundedAcceptance.baseline S
      (PNP.BoundedAcceptance.encode e x (a*x.length+b))=v := by
  rw [PNP.BoundedAcceptance.reserved_extension_encode S hS,hv]
  cases v <;> rfl

/-- General Boolean-language version, with the actual ordinary machine premise. -/
theorem reduces_language (hquery : PNP.OneQueryCandidate.IntendedQuery)
    (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z) (e a b : Nat) (J : Word→Bool)
    (hv : ∀ x,PNP.BinaryMachine.evalCode e x (2^(a*x.length+b))=some (J x)) (x : Word) :
    evalCode (code e a b) (finiteOracle PNP.BoundedAcceptance.baseline S) x
      (coefficient e a b*(x.length+1))=some (J x) := by
  have h := (query_with_clock hquery e a b (finiteOracle PNP.BoundedAcceptance.baseline S) x
    _ (cost_bound e a b x.length)).1
  rwa [reserved_answer S hS e a b x (J x) (hv x)] at h

/-- Exact conditional finite-table SAT reduction, including malformed circuit
inputs in its universally quantified ordinary-solver premise. -/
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
