import PNP.OracleOneQuery
import PNP.OracleOneQueryReduction

/-!
# Instantiated One-Query Oracle Reduction (`PNP.OracleOneQueryApplication`)

This module discharges the `IntendedQuery` hypothesis of
`PNP.OracleOneQueryReduction` using the concrete verified machine trace
`PNP.OracleOneQuery.intended_query`.

It exposes three ready-to-use theorems for `code e a b` under the explicit
linear clock `coefficient e a b * (|x| + 1)`:
- `arbitrary_oracle`: for any oracle `A`, `code e a b` issues the single query
  `BoundedAcceptance.encode e x (a * |x| + b)` and returns its bit.
- `language_reduction`: reduces any language decided by ordinary machine `e` in
  `2^(a * |x| + b)` steps to a linear-time one-query oracle run over any
  `true`-prefixed finite extension of `BoundedAcceptance.baseline`.
- `sat_reduction`: the corresponding conditional collapse from an ordinary
  exponential-time SAT decider to a linear-clock oracle SAT decider.

**Scope boundary:** All packet-construction, head-restoration, oracle-query,
and answer-write steps are discharged here; the ordinary exponential-time SAT
decider `e` remains an explicit hypothesis.
-/
namespace PNP.OracleOneQueryApplication
open PNP.BinaryMachine (Word)
open PNP.OracleTapeMachine
open PNP.OracleOneQueryReduction (code coefficient)

/-- Under any oracle `A`, `code e a b` runs in `coefficient e a b * (|x| + 1)`
steps, issues the single query `BoundedAcceptance.encode e x (a * |x| + b)`,
and halts with `some (A (BoundedAcceptance.encode e x (a * |x| + b)))`. -/
theorem arbitrary_oracle (e a b : Nat) (A : Word→Bool) (x : Word) :
    evalCode (code e a b) A x (coefficient e a b*(x.length+1))=
      some (A (PNP.BoundedAcceptance.encode e x (a*x.length+b))) ∧
    transcriptCode (code e a b) A x (coefficient e a b*(x.length+1))=
      [PNP.BoundedAcceptance.encode e x (a*x.length+b)] :=
  PNP.OracleOneQueryReduction.query_with_clock PNP.OracleOneQuery.intended_query
    e a b A x _ (PNP.OracleOneQueryReduction.cost_bound e a b x.length)

/-- Instantiated language reduction: any language `J` decided by ordinary
machine `e` in `2^(a * |x| + b)` steps is decided by `code e a b` in
`coefficient e a b * (|x| + 1)` steps relative to
`finiteOracle BoundedAcceptance.baseline S` for any `true`-prefixed `S`. -/
 theorem language_reduction (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z)
    (e a b : Nat) (J : Word→Bool)
    (hv : ∀ x,PNP.BinaryMachine.evalCode e x (2^(a*x.length+b))=some (J x)) (x : Word) :
    evalCode (code e a b) (finiteOracle PNP.BoundedAcceptance.baseline S) x
      (coefficient e a b*(x.length+1))=some (J x) :=
  PNP.OracleOneQueryReduction.reduces_language PNP.OracleOneQuery.intended_query S hS e a b J hv x

/-- Instantiated conditional SAT reduction: any ordinary machine `e` deciding
`OracleCircuit.Sat (finiteOracle BoundedAcceptance.baseline S)` in time
`2^(a * |x| + b)` yields a linear-clock (`coefficient e a b * (|x| + 1)^1`)
oracle SAT decider `code e a b` over the same finite-extension oracle. -/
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
