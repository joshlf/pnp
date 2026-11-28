import PNP.SelectedListDecoder

/-! Numerical resource bounds for the concrete selected decoder. These bounds
justify specializing a physical selector's index-dependent cost only when the
caller has supplied the stated successful-lookup or reachable-label premise. -/
namespace PNP.DecoderResources
open PNP.BinaryMachine PNP.ClockedSearch PNP.SelectedListDecoder

/-- List length is at most its original numerical encoding. -/
theorem length_le_encode {α : Type*} [Encodable α] (xs : List α) :
    xs.length≤Encodable.encode xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := Nat.right_le_pair (Encodable.encode x) (Encodable.encode xs)
    simp only [List.length_cons,PNP.SelectedListDecoder.encode_cons]
    omega

theorem program_length_le_code (e : Nat) : (decodeProgram e).length≤e := by
  simpa only [encode_decodeProgram] using length_le_encode (decodeProgram e)

/-- A present payload is strictly below its containing list code. -/
theorem selected_payload_lt (e i payload : Nat) (h : select e i=payload+1) : payload<e := by
  have hs := select_le e i
  omega

/-- Splitting a selected instruction preserves the existing numbering's bounds;
this also applies to halt instructions with a successor outside program length. -/
theorem instruction_fields_lt (e q a : Nat) (ins : Instruction)
    (h : lookupCode e q a=some ins) : ins.1<e ∧ ins.2<e ∧ ins.1+ins.2<e := by
  have hb := instructionCode_le e q a
  unfold lookupCode at h
  cases he : instructionCode e q a with
  | zero => simp [he] at h
  | succ n =>
    simp only [he] at h
    cases Option.some.inj h
    have hs := PNP.SquareShell.coordinate_sum_le n
    omega

/-- Every successful active step validates its destination against table length. -/
theorem step_label_lt (p : Program) (c d : Config) (h : step p c=some d) : d.1<p.length := by
  unfold step at h
  obtain ⟨ins,_,hs⟩ := Option.bind_eq_some_iff.mp h
  split at hs
  next hi =>
    obtain ⟨t,_,he⟩ := Option.map_eq_some_iff.mp hs
    cases he
    exact hi
  next => simp at hs

/-- A reachable current label stays bounded by the numeric program code. The
initial-label premise matters for arbitrary externally supplied configurations. -/
theorem label_executes (e : Nat) {c d : Config} {t : Nat}
    (h : Executes (step (decodeProgram e)) c t d) (hc : c.1≤e) : d.1≤e := by
  induction h with
  | refl c => exact hc
  | @next c c' d t hs _ ih =>
    have hl := step_label_lt (decodeProgram e) c c' hs
    have hp := program_length_le_code e
    exact ih (by omega)

/-- The original initializer's label is zero, so the bound holds for all fuel,
including unsuccessful or zero-fuel runs and the empty program. -/
theorem initialized_label_bound (e fuel : Nat) (input : Word) :
    (boundedRun (decodeProgram e) fuel (initial input)).1.1≤e := by
  exact label_executes e (boundedRun_executes (decodeProgram e) fuel (initial input))
    (by simp [initial])

/-- The three tape symbols require at most two unary index cells. -/
theorem symbol_index_le_two (a : Symbol) : Encodable.encode a≤2 := by
  cases a with
  | none => decide
  | some b => cases b <;> decide

end PNP.DecoderResources
