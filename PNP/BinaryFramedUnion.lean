import PNP.BinaryFramedCall
import PNP.BinaryUnionDecider

/-! Concrete scratch-clearing calls to the proved baseline and fixed-table union.
All work-region preparation remains explicit in the prepared input layout. -/
namespace PNP.BinaryFramedUnion
open PNP.BinaryMachine PNP.ClockedSearch PNP.FramedCallCandidate

 theorem answer_eq (b : Bool) : decide ((some b:Option Bool)=some true)=b := by
  cases b <;> rfl

 theorem returns_of_evaluates (p : Program) (fr tr : Row) (x : Word) (H : Nat)
    (b : Bool) (old : Symbol) (L R : List Symbol) (hp : 0<p.length)
    (h : evaluate p x H=some b) :
    ∃ k≤20*(H+x.length+2), Executes (step (compile p fr tr))
      (prepared H x old L R) k (finished p H x b L R) := by
  obtain ⟨t,ht,c,he,ho⟩ := (evaluate_spec p x H b).mp h
  have hs := haltOutput_halts p c ho
  simpa only [ho,answer_eq] using
    PNP.BinaryFramedCall.intended_return p fr tr x H t c old L R hp ht he hs

 theorem baseline_returns (fr tr : Row) (x : Word) (old : Symbol) (L R : List Symbol) :
    ∃ k≤20*(2^(5*x.length+18)+x.length+2),
      Executes (step (compile PNP.ExternalInitializerCandidate.baselineProgram fr tr))
        (prepared (2^(5*x.length+18)) x old L R) k
        (finished PNP.ExternalInitializerCandidate.baselineProgram (2^(5*x.length+18)) x
          (PNP.BoundedAcceptance.baseline x) L R) :=
  returns_of_evaluates _ fr tr x _ _ old L R PNP.BinaryUnionDecider.baseline_positive
    (PNP.BinaryExternalDecider.evaluates x)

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

/-- One common guard suffices for every query no longer than the circuit input.
This establishes the call bound; physical preparation of the layout is separate. -/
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

 theorem baseline_rows (fr tr : Row) :
    (compile PNP.ExternalInitializerCandidate.baselineProgram fr tr).length=17040 := by
  rw [PNP.FramedCallTableFacts.compile_length,PNP.ExternalInitializerTableFacts.baseline_program_length]

end PNP.BinaryFramedUnion
