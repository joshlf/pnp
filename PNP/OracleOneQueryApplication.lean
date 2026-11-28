import PNP.OracleOneQuery
import PNP.OracleOneQueryReduction

/-! The literal physical query constructor instantiates the reduction. The only
remaining collapse premise is the actual ordinary exponential-time SAT decider. -/
namespace PNP.OracleOneQueryApplication
open PNP.BinaryMachine (Word)
open PNP.OracleTapeMachine
open PNP.OracleOneQueryReduction (code coefficient)

/-- Every oracle gets exactly one physically built packet and its actual answer,
with the fixed program number charged in the explicit linear coefficient. -/
theorem arbitrary_oracle (e a b : Nat) (A : Word→Bool) (x : Word) :
    evalCode (code e a b) A x (coefficient e a b*(x.length+1))=
      some (A (PNP.BoundedAcceptance.encode e x (a*x.length+b))) ∧
    transcriptCode (code e a b) A x (coefficient e a b*(x.length+1))=
      [PNP.BoundedAcceptance.encode e x (a*x.length+b)] :=
  PNP.OracleOneQueryReduction.query_with_clock PNP.OracleOneQuery.intended_query
    e a b A x _ (PNP.OracleOneQueryReduction.cost_bound e a b x.length)

 theorem language_reduction (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z)
    (e a b : Nat) (J : Word→Bool)
    (hv : ∀ x,PNP.BinaryMachine.evalCode e x (2^(a*x.length+b))=some (J x)) (x : Word) :
    evalCode (code e a b) (finiteOracle PNP.BoundedAcceptance.baseline S) x
      (coefficient e a b*(x.length+1))=some (J x) :=
  PNP.OracleOneQueryReduction.reduces_language PNP.OracleOneQuery.intended_query S hS e a b J hv x

/-- The precise conditional finite-table collapse target. All work/query
writes, head restoration, query, and answer-write costs of the reduction are proved. -/
theorem sat_reduction (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z) (e a b : Nat)
    (hv : ∀ x : Word,∃ v : Bool,
      PNP.BinaryMachine.evalCode e x (2^(a*x.length+b))=some v ∧
      (v=true ↔ PNP.OracleCircuit.Sat (finiteOracle PNP.BoundedAcceptance.baseline S) x)) :
    ∀ x : Word,∃ v : Bool,
      evalCode (code e a b) (finiteOracle PNP.BoundedAcceptance.baseline S) x
        (coefficient e a b*(x.length+1)^1)=some v ∧
      (v=true ↔ PNP.OracleCircuit.Sat (finiteOracle PNP.BoundedAcceptance.baseline S) x) :=
  PNP.OracleOneQueryReduction.reduces_sat PNP.OracleOneQuery.intended_query S hS e a b hv

end PNP.OracleOneQueryApplication
