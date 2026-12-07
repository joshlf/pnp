import PNP.BinaryFramedCall
import PNP.BinaryUnionDecider

/-!
# Framed Returning Calls to the Baseline and Finite-Union Deciders (`PNP.BinaryFramedUnion`)

This module instantiates the scratch-clearing framed-call theorem
(`BinaryFramedCall.intended_return`) for:

- any positive-length decider `p` with `evaluate p x H = some b`
  (`returns_of_evaluates`),
- the exponential-clock baseline decider `ExternalInitializerCandidate.baselineProgram`
  (`baseline_returns`, whose compiled table has exact length `17040` in
  `baseline_rows`), and
- the finite-override union decider `unionProgram S` (`union_returns` and
  `common_guard`, showing a single guard `2^(5 * n + 19)` suffices for all
  queries `x` with `x.length ≤ n`).

**Scope boundary:** All theorems assume the framed-call workspace `prepared`
is already laid out on the tape; physical layout preparation is separate.
-/
namespace PNP.BinaryFramedUnion
open PNP.BinaryMachine PNP.ClockedSearch PNP.FramedCallCandidate

/-- Boolean decision normalization: `decide (some b = some true) = b`. -/
 theorem answer_eq (b : Bool) : decide ((some b:Option Bool)=some true)=b := by
  cases b <;> rfl

/-- Generic framed-call wrapper for any positive-length program `p` that
evaluates to `some b` on `x` within budget `H`. -/
 theorem returns_of_evaluates (p : Program) (fr tr : Row) (x : Word) (H : Nat)
    (b : Bool) (old : Symbol) (L R : List Symbol) (hp : 0<p.length)
    (h : evaluate p x H=some b) :
    ∃ k≤20*(H+x.length+2), Executes (step (compile p fr tr))
      (prepared H x old L R) k (finished p H x b L R) := by
  obtain ⟨t,ht,c,he,ho⟩ := (evaluate_spec p x H b).mp h
  have hs := haltOutput_halts p c ho
  simpa only [ho,answer_eq] using
    PNP.BinaryFramedCall.intended_return p fr tr x H t c old L R hp ht he hs

/-- Framed returning call to `ExternalInitializerCandidate.baselineProgram` on
query `x` with guard `2^(5 * x.length + 18)`. -/
 theorem baseline_returns (fr tr : Row) (x : Word) (old : Symbol) (L R : List Symbol) :
    ∃ k≤20*(2^(5*x.length+18)+x.length+2),
      Executes (step (compile PNP.ExternalInitializerCandidate.baselineProgram fr tr))
        (prepared (2^(5*x.length+18)) x old L R) k
        (finished PNP.ExternalInitializerCandidate.baselineProgram (2^(5*x.length+18)) x
          (PNP.BoundedAcceptance.baseline x) L R) :=
  returns_of_evaluates _ fr tr x _ _ old L R PNP.BinaryUnionDecider.baseline_positive
    (PNP.BinaryExternalDecider.evaluates x)

/-- Framed returning call to `unionProgram S` on query `x` with guard
`2^(5 * x.length + 19)`. -/
 theorem union_returns (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z)
    (fr tr : Row) (x : Word) (old : Symbol) (L R : List Symbol) :
    ∃ k≤20*(2^(5*x.length+19)+x.length+2),
      Executes (step (compile (unionProgram S) fr tr))
        (prepared (2^(5*x.length+19)) x old L R) k
        (finished (unionProgram S) (2^(5*x.length+19)) x
          (PNP.OracleTapeMachine.finiteOracle PNP.BoundedAcceptance.baseline S x) L R) := by
  apply returns_of_evaluates _ fr tr x _ _ old L R
  · rw [PNP.BinaryUnionDecider.program_length]; omega
  · exact PNP.BinaryUnionDecider.evaluates S hS x

/-- Common-guard framed call for `unionProgram S`: a single guard
`2^(5 * n + 19)` handles every query `x` with `x.length ≤ n` within
`20 * (2^(5 * n + 19) + x.length + 2)` steps. -/
theorem common_guard (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z)
    (fr tr : Row) (n : Nat) (x : Word) (hx : x.length≤n)
    (old : Symbol) (L R : List Symbol) :
    ∃ k≤20*(2^(5*n+19)+x.length+2),
      Executes (step (compile (unionProgram S) fr tr))
        (prepared (2^(5*n+19)) x old L R) k
        (finished (unionProgram S) (2^(5*n+19)) x
          (PNP.OracleTapeMachine.finiteOracle PNP.BoundedAcceptance.baseline S x) L R) := by
  obtain ⟨t,ht,c,he,ho⟩ := (evaluate_spec _ x _ _).mp (PNP.BinaryUnionDecider.evaluates S hS x)
  have hc : 2^(5*x.length+19)≤2^(5*n+19) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0<(unionProgram S).length := by rw [PNP.BinaryUnionDecider.program_length]; omega
  have h := PNP.BinaryFramedCall.intended_return (unionProgram S) fr tr x (2^(5*n+19))
    t c old L R hp (ht.trans hc) he (haltOutput_halts _ c ho)
  simpa only [ho,answer_eq] using h

/-- Concrete row count of the compiled baseline decider (`17040` rows). -/
 theorem baseline_rows (fr tr : Row) :
    (compile PNP.ExternalInitializerCandidate.baselineProgram fr tr).length=17040 := by
  rw [PNP.FramedCallTableFacts.compile_length,PNP.ExternalInitializerTableFacts.baseline_program_length]

end PNP.BinaryFramedUnion
