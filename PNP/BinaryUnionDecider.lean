import PNP.FramedCallCandidate
import PNP.BinaryUnionRelocation
import PNP.BinaryUnionBounds

/-! Prefix dispatch decides the baseline plus any fixed reserved finite table.
The table compiler chooses a finite-state enumeration classically: these are
fixed-table existence and runtime results, not an effective uniform compiler. -/
namespace PNP.BinaryUnionDecider
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinarySubroutineComposition
open PNP.FramedCallCandidate (unionProgram)
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

abbrev baseProgram := PNP.ExternalInitializerCandidate.baselineProgram
noncomputable def finiteProgram (S : List Word) : Program :=
  decodeProgram (PNP.CodedTableMachine.tableCode S)
def dispatchRow : List Instruction := [(1,3),(1,4),(1+baseProgram.length,5)]

theorem baseline_positive : 0<baseProgram.length := by
  rw [PNP.ExternalInitializerTableFacts.baseline_program_length]
  decide

theorem finite_positive (S : List Word) : 0<(finiteProgram S).length := by
  simp only [finiteProgram,PNP.CodedTableMachine.tableCode,PNP.CodedTableMachine.code,
    decodeProgram_encode,PNP.CodedTableMachine.program_length]
  omega

theorem program_length (S : List Word) :
    (unionProgram S).length=1+baseProgram.length+(finiteProgram S).length := by
  simp only [unionProgram,finiteProgram,List.length_append,List.length_cons,List.length_nil,
    relocate_length]

theorem baseline_linked (S : List Word) : unionProgram S=
    linked [dispatchRow] baseProgram (relocate (1+baseProgram.length) (finiteProgram S)) := by
  simp only [unionProgram,linked,dispatchRow,finiteProgram,List.length_cons,List.length_nil,List.append_assoc]

theorem finite_linked (S : List Word) : unionProgram S=
    linked ([dispatchRow]++relocate 1 baseProgram) (finiteProgram S) [] := by
  simp only [unionProgram,linked,dispatchRow,finiteProgram,List.length_append,List.length_cons,
    List.length_nil,relocate_length,List.append_nil]

theorem dispatch_lookup (S : List Word) (a : Symbol) : lookup (unionProgram S) 0 a=
    some (if a=some true then 1+baseProgram.length else 1,Encodable.encode a+3) := by
  cases a with
  | none => rfl
  | some a => cases a <;> rfl

/-- The only dispatcher transition writes back the original head symbol. -/
theorem dispatch_step (S : List Word) (t : TapeData) : step (unionProgram S) (0,t)=
    some (if t.2.1=some true then 1+baseProgram.length else 1,t) := by
  have hb : 1<(unionProgram S).length := by
    rw [program_length]; have := baseline_positive; omega
  have hf : 1+baseProgram.length<(unionProgram S).length := by
    rw [program_length]; have := finite_positive S; omega
  rcases t with ⟨L,a,R⟩
  cases a with
  | none =>
    simp only [step,dispatch_lookup]
    change (if 1<(unionProgram S).length then some (1,L,none,R) else none)=some (1,L,none,R)
    simp only [hb,↓reduceIte]
  | some a =>
    cases a with
    | false =>
      simp only [step,dispatch_lookup]
      change (if 1<(unionProgram S).length then some (1,L,some false,R) else none)=some (1,L,some false,R)
      simp only [hb,↓reduceIte]
    | true =>
      simp only [step,dispatch_lookup]
      change (if 1+baseProgram.length<(unionProgram S).length then
        some (1+baseProgram.length,L,some true,R) else none)=some (1+baseProgram.length,L,some true,R)
      simp only [hf,↓reduceIte]

/-- The baseline branch retains the input, exact source count, and actual
successful opcode-zero halt after linking into the larger table. -/
theorem baseline_branch (S : List Word) (x : Word)
    (hx : (initial x).2.2.1≠some true) :
    evaluate (unionProgram S) x (2^(5*x.length+19))=
      some (PNP.BoundedAcceptance.baseline x) := by
  obtain ⟨t,ht,c,hc,ho⟩ := PNP.BinaryUnionRelocation.successful_trace [dispatchRow]
    baseProgram (relocate (1+baseProgram.length) (finiteProgram S)) x _ _
    (PNP.BinaryExternalDecider.evaluates x)
  rw [←baseline_linked] at hc ho
  have hd : step (unionProgram S) (initial x)=some (shiftConfig 1 (initial x)) := by
    have h := dispatch_step S (initial x).2
    simp only [hx,↓reduceIte] at h
    exact h
  apply (evaluate_spec _ _ _ _).mpr
  refine ⟨t+1,?_,c,Executes.next hd hc,ho⟩
  have hb := PNP.BinaryUnionBounds.baseline_clock x.length
  omega

/-- The finite-language branch also preserves its successful terminal output. -/
theorem finite_branch (S : List Word) (x : Word)
    (hx : (initial x).2.2.1=some true) :
    evaluate (unionProgram S) x (2^(5*x.length+19))=some (decide (x∈S)) := by
  have he : evaluate (finiteProgram S) x (x.length+1)=some (decide (x∈S)) :=
    PNP.CodedTableMachine.tableCode_correct S x _ le_rfl
  obtain ⟨t,ht,c,hc,ho⟩ := PNP.BinaryUnionRelocation.successful_trace
    ([dispatchRow]++relocate 1 baseProgram) (finiteProgram S) [] x _ _ he
  rw [←finite_linked] at hc ho
  simp only [List.length_append,List.length_cons,List.length_nil,relocate_length] at hc
  have hd : step (unionProgram S) (initial x)=
      some (shiftConfig (1+baseProgram.length) (initial x)) := by
    have h := dispatch_step S (initial x).2
    simp only [hx,↓reduceIte] at h
    exact h
  apply (evaluate_spec _ _ _ _).mpr
  refine ⟨t+1,?_,c,Executes.next hd hc,ho⟩
  have hb := PNP.BinaryUnionBounds.table_clock x.length
  omega

/-- Every fixed prefix-true insertion table yields an ordinary Boolean decider
under the proposed external-word clock. -/
theorem evaluates (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z) (x : Word) :
    evaluate (unionProgram S) x (2^(5*x.length+19))=
      some (PNP.OracleTapeMachine.finiteOracle PNP.BoundedAcceptance.baseline S x) := by
  cases x with
  | nil =>
    have hn : ([]:Word)∉S := by
      intro h; obtain ⟨z,hz⟩ := hS [] h; cases hz
    simpa only [PNP.OracleTapeMachine.finiteOracle,List.contains_eq_mem,hn,decide_false,Bool.or_false] using
      baseline_branch S [] (by decide)
  | cons b x =>
    cases b with
    | false =>
      have hn : false::x∉S := by
        intro h; obtain ⟨z,hz⟩ := hS (false::x) h; cases hz
      simpa only [PNP.OracleTapeMachine.finiteOracle,List.contains_eq_mem,hn,decide_false,Bool.or_false] using
        baseline_branch S (false::x) (by simp [initial])
    | true =>
      simpa only [PNP.OracleTapeMachine.finiteOracle,List.contains_eq_mem,PNP.BoundedAcceptance.baseline_prefix_one,
        Bool.false_or] using finite_branch S (true::x) rfl

noncomputable def code (S : List Word) : Nat := Encodable.encode (unionProgram S)

theorem code_evaluates (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z) (x : Word) :
    evalCode (code S) x (2^(5*x.length+19))=
      some (PNP.OracleTapeMachine.finiteOracle PNP.BoundedAcceptance.baseline S x) := by
  simpa only [code,evalCode_encode] using evaluates S hS x

theorem actual_moves (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z) (x : Word) :
    ∃ t≤2^(5*x.length+19), ∃ final,
      Executes (Turing.TM0.step (machine (unionProgram S))) (Turing.TM0.init (x.map some)) t final ∧
      Turing.TM0.step (machine (unionProgram S)) final=none ∧
      final.Tape.head=some (PNP.OracleTapeMachine.finiteOracle PNP.BoundedAcceptance.baseline S x) :=
  evaluate_actual_transitions _ x _ (evaluates S hS x)

end PNP.BinaryUnionDecider
