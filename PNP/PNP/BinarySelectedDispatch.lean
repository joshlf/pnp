import PNP.BinarySelectedDispatchStages
import PNP.BinarySelectedDispatchExits
import PNP.DispatchTableMetadata
import PNP.DispatchCostBounds
import PNP.DispatchSemantics

/-!
# Selected-Instruction Dispatcher Execution

Establishes complete counted execution of the 2,610-state selected-instruction
dispatcher (`PNP.SelectedDispatchCandidate.programWithExits`) on every prepared
unary packet with scratch capacity `C ≥ 3 * e + 2`.

## Scope and modeling boundaries
- Given an encoded program `e`, current state index `q`, and target head symbol
  `s`, the dispatcher looks up the `(q, s)` entry, classifies its opcode (`0`,
  `1..5`, or invalid/missing), verifies successor-row existence for active
  opcodes, cleans its scratch region while preserving the packet footprint
  (`footprint`), and routes control to the matching caller exit port
  (`dispatches`).
- Target tape actions, fuel consumption, and initial packet preparation are
  separate caller operations; caller exit rows are reached but not executed.
- Every transition—including all inter-block linking jumps—is counted in
  `PNP.DispatchCost.cost e q s` and bounded by `256 * (e + q + 4)^4`
  (`intended_execution`, `bounded_runtime`).
-/
namespace PNP.BinarySelectedDispatch
open PNP.BinaryMachine PNP.ClockedSearch PNP.SelectedDispatchCandidate
open PNP.BinarySelectedDispatchLayout
set_option maxHeartbeats 8000000

/-- Rewrites `SelectedDispatchCandidate.initial` into the fixed-width `atSymbol`
layout with total budget `C + q`. -/
theorem initial_layout (e q C : Nat) (s : Symbol) (l R : List Symbol) :
    PNP.SelectedDispatchCandidate.initial e q C s l R=
      atSymbol 0 e q (C+q) s l R := by
  simp [PNP.SelectedDispatchCandidate.initial,atSymbol]

/-- Identifies `SelectedDispatchCandidate.final` with the cleaned fixed-width
`atSymbol` layout at the exit address determined by `result e q s`. -/
theorem final_layout (exits : Fin 8 → Row) (e q C : Nat) (s : Symbol)
    (l R : List Symbol) :
    final exits e q C s l R=
      atSymbol (address (blocks exits) (exitName (result e q s).1))
        e (result e q s).2 (C+q) s l R := rfl

/-- Exact length of the right-of-head packet store `store e I C R`: accounts
explicitly for every unary cell, delimiter, and reserved scratch cell. -/
theorem store_length (e I C : Nat) (R : List Symbol) :
    (store e I C R).length=e+I+C+6+R.length := by
  simp [store]
  omega

/-- The cleaned final packet preserves the exact represented right-tape length
of the initial packet, even when the returned successor state is wider than `q`. -/
theorem footprint (exits : Fin 8 → Row) (e q C : Nat) (s : Symbol)
    (l R : List Symbol) (hC : 3*e+2≤C) :
    (final exits e q C s l R).2.2.2.length=
      (PNP.SelectedDispatchCandidate.initial e q C s l R).2.2.2.length := by
  have hd := PNP.DispatchResult.label_zero_or_lt e q s
  change (store e (result e q s).2 (C+q-(result e q s).2) R).length=
    (store e q C R).length
  rw [store_length,store_length]
  omega


open PNP.BinarySelectedDispatchBlocks (addr)
open PNP.BinaryCounter (executes_trans)
open PNP.SelectedListDecoder (select)

/-- Exact execution of the literal 2,610-state dispatcher table on every
prepared packet (`3 * e + 2 ≤ C`), with no upper bound assumed on `q`. All
linking transitions are charged, and arbitrary caller exit rows `exits` are
reached without being executed. -/
theorem dispatches (exits : Fin 8 → Row) (e q C : Nat) (s : Symbol)
    (l R : List Symbol) (hC : 3*e+2≤C) :
    Executes (step (programWithExits exits))
      (PNP.SelectedDispatchCandidate.initial e q C s l R)
      (PNP.DispatchCost.cost e q s) (final exits e q C s l R) := by
  have ho := PNP.BinarySelectedDispatchStages.outer exits e q C s l R (by omega)
  cases hout : select e q with
  | zero =>
    simp only [hout,ite_true,Nat.zero_sub] at ho
    have hf := PNP.BinarySelectedDispatchExits.clear_fail exits e q (C+q) s l R (by omega)
    have h := executes_trans ho hf
    have hresult := PNP.DispatchResult.outer_absent e q s hout
    simpa only [PNP.DispatchCost.cost,hout,PNP.DispatchCost.firstClear,final_layout,hresult,
      Prod.fst,Prod.snd,exitName,ite_true,addr,Nat.add_assoc] using h
  | succ r =>
    have hr := PNP.DecoderResources.selected_payload_lt e q r hout
    simp only [hout,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at ho
    have hi := PNP.BinarySelectedDispatchStages.inner exits e q C r s l R hC hr
    have hp := executes_trans ho hi
    cases hin : select r (Encodable.encode s) with
    | zero =>
      simp only [hin,ite_true,Nat.zero_sub] at hp
      have ha := PNP.DecoderResources.symbol_index_le_two s
      have hf := PNP.BinarySelectedDispatchExits.clear_fail exits e (Encodable.encode s)
        (C+q) s l R (by omega)
      have h := executes_trans hp hf
      have hresult := PNP.DispatchResult.inner_absent e q r s hout hin
      simpa only [PNP.DispatchCost.cost,hout,hin,PNP.DispatchCost.firstClear,
        PNP.DispatchCost.inner,final_layout,hresult,Prod.fst,Prod.snd,exitName,ite_true,
        addr,Nat.add_assoc] using h
    | succ j =>
      simp only [hin,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at hp
      let a := Encodable.encode s
      let d := (Nat.unpair j).1
      let o := (Nat.unpair j).2
      have ha : a≤2 := PNP.DecoderResources.symbol_index_le_two s
      have hs := PNP.DispatchResources.instruction_capacity e q C a r j d o hC hout hin ha rfl
      have hc := PNP.BinarySelectedDispatchStages.cleanup exits a j (C+q) (saved e s l) R
        (by omega) hs.raw_unpair
      have hp' := executes_trans hp hc
      by_cases hzero : o=0
      · have hp0 := hp'
        simp only [show (Nat.unpair j).2=0 from hzero,Nat.zero_min,
          PNP.BinarySelectedDispatchStages.cleanupTarget,ite_true] at hp0
        have hf := PNP.BinarySelectedDispatchExits.clear_halt exits e d (C+q) s l R hs.successor_field
        have h := executes_trans hp0 hf
        have hpair : Nat.unpair j=(d,0) := by exact Prod.ext rfl hzero
        have hresult := PNP.DispatchResult.halt_result e q r j d s hout hin hpair
        simpa only [PNP.DispatchCost.cost,hout,hin,show (Nat.unpair j).2=0 from hzero,
          ite_true,PNP.DispatchCost.cleanup,PNP.DispatchCost.inner,PNP.DispatchCost.firstClear,
          final_layout,hresult,Prod.fst,Prod.snd,addr,Nat.add_assoc,a,d,o] using h
      · by_cases hfive : o≤5
        · have hk : 1≤o ∧ o≤5 := ⟨by omega,hfive⟩
          have hp1 := hp'
          simp only [show min (Nat.unpair j).2 6=o from Nat.min_eq_left (by omega),
            PNP.BinarySelectedDispatchStages.cleanupTarget,hzero,show ¬o=6 by omega,ite_false] at hp1
          have hx := PNP.BinarySelectedDispatchStages.active exits o e d (C+q) s l R hk
            hs.successor_field hs.successor_selector
          have hz := executes_trans hp1 hx
          cases hnext : select e d with
          | zero =>
            simp only [hnext,ite_true,Nat.zero_sub] at hz
            have hf := PNP.BinarySelectedDispatchExits.clear_fail exits e d (C+q) s l R hs.successor_field
            have h := executes_trans hz hf
            have hresult := PNP.DispatchResult.active_absent e q r j d o s hout hin rfl hk.1 hnext
            simpa only [PNP.DispatchCost.cost,hout,hin,hzero,hfive,ite_false,ite_true,hnext,
              PNP.DispatchCost.active,PNP.DispatchCost.cleanup,PNP.DispatchCost.inner,
              PNP.DispatchCost.firstClear,final_layout,hresult,Prod.fst,Prod.snd,exitName,
              addr,Nat.add_assoc,a,d,o] using h
          | succ u =>
            simp only [hnext,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at hz
            have hu := PNP.DispatchResources.successor_result_capacity e C q d u hC hs.successor_lt hnext
            have hf := PNP.BinarySelectedDispatchExits.clear_result_tag exits o e d u (C+q) s l R hk.1 hk.2 hu.2.1
            have h := executes_trans hz hf
            have hresult := PNP.DispatchResult.active_present e q r j d o u s hout hin rfl hk.1 hk.2 hnext
            simpa only [PNP.DispatchCost.cost,hout,hin,hzero,hfive,ite_false,ite_true,hnext,
              PNP.DispatchCost.active,PNP.DispatchCost.cleanup,PNP.DispatchCost.inner,
              PNP.DispatchCost.secondClear,final_layout,hresult,Prod.fst,Prod.snd,
              addr,Nat.add_assoc,a,d,o] using h
        · have hbad : 5<o := by omega
          have hp6 := hp'
          simp only [show min (Nat.unpair j).2 6=6 from Nat.min_eq_right (by omega),
            PNP.BinarySelectedDispatchStages.cleanupTarget,show ¬(6:Nat)=0 by decide,
            ite_false,ite_true] at hp6
          have hf := PNP.BinarySelectedDispatchExits.clear_fail exits e d (C+q) s l R hs.successor_field
          have h := executes_trans hp6 hf
          have hresult := PNP.DispatchResult.invalid_opcode e q r j d o s hout hin rfl hbad
          simpa only [PNP.DispatchCost.cost,hout,hin,hzero,hfive,ite_false,
            PNP.DispatchCost.cleanup,PNP.DispatchCost.inner,PNP.DispatchCost.firstClear,
            final_layout,hresult,Prod.fst,Prod.snd,exitName,ite_true,addr,Nat.add_assoc,a,d,o] using h

/-- Discharges `SelectedDispatchCandidate.IntendedExecution` for the literal
dispatcher table using `dispatches` and the quartic bound
`PNP.DispatchCostBounds.quartic_bound`. -/
theorem intended_execution : IntendedExecution := by
  intro exits e q C s l R hC
  exact ⟨PNP.DispatchCost.cost e q s,PNP.DispatchCostBounds.quartic_bound e q s,
    dispatches exits e q C s l R hC⟩

/-- Every counted dispatch transition executes in Mathlib's ordinary
three-symbol `Turing.TM0` semantics. -/
theorem actual_moves (exits : Fin 8 → Row) (e q C : Nat) (s : Symbol)
    (l R : List Symbol) (hC : 3*e+2≤C) :
    Executes (Turing.TM0.step (machine (programWithExits exits)))
      (toConfig (PNP.SelectedDispatchCandidate.initial e q C s l R))
      (PNP.DispatchCost.cost e q s) (toConfig (final exits e q C s l R)) :=
  executes_toTM0 _ (dispatches exits e q C s l R hC)

/-- Decoding `SelectedDispatchCandidate.code` recovers the standalone
dispatcher `program` identically. -/
@[simp] theorem decode_dispatch_code : decodeProgram code=program := by simp [code]

/-- The decoded standalone dispatcher executes in `PNP.DispatchCost.cost e q s`
Mathlib `Turing.TM0` moves under the unchanged numerical program enumeration. -/
theorem code_actual_moves (e q C : Nat) (s : Symbol) (l R : List Symbol)
    (hC : 3*e+2≤C) :
    Executes (Turing.TM0.step (machine (decodeProgram code)))
      (toConfig (PNP.SelectedDispatchCandidate.initial e q C s l R))
      (PNP.DispatchCost.cost e q s) (toConfig (final (fun _ => []) e q C s l R)) := by
  simpa only [decode_dispatch_code,program] using actual_moves (fun _ => []) e q C s l R hC


/-- Empty standalone exit rows halt execution on arrival regardless of which
symbol `s` the restored head currently holds. -/
@[simp] theorem final_halts (e q C : Nat) (s : Symbol) (l R : List Symbol) :
    step program (final (fun _ => []) e q C s l R)=none := by
  have hl := PNP.DispatchTableMetadata.standalone_exit_lookup
    ⟨(result e q s).1,PNP.DispatchResult.tag_lt_eight e q s⟩ s
  change (lookup program (address (blocks (fun _=>[])) (exitName (result e q s).1)) s).bind _=none
  rw [hl]
  rfl

/-- Dispatch exit ports signal control tags rather than standalone Boolean
machine answers, so `haltOutput` is `none` for the standalone dispatcher. -/
@[simp] theorem final_output (e q C : Nat) (s : Symbol) (l R : List Symbol) :
    haltOutput program (final (fun _ => []) e q C s l R)=none := by
  have hl := PNP.DispatchTableMetadata.standalone_exit_lookup
    ⟨(result e q s).1,PNP.DispatchResult.tag_lt_eight e q s⟩ s
  change (lookup program (address (blocks (fun _=>[])) (exitName (result e q s).1)) s).bind _=none
  rw [hl]
  rfl

/-- Any `boundedRun` of the standalone dispatcher with fuel at least
`PNP.DispatchCost.cost e q s` halts at the cleaned final packet with exact step
count `PNP.DispatchCost.cost e q s`. -/
theorem exact_runtime (e q C fuel : Nat) (s : Symbol) (l R : List Symbol)
    (hC : 3*e+2≤C) (hf : PNP.DispatchCost.cost e q s≤fuel) :
    boundedRun program fuel (PNP.SelectedDispatchCandidate.initial e q C s l R)=
      (final (fun _ => []) e q C s l R,PNP.DispatchCost.cost e q s) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (dispatches (fun _=>[]) e q C s l R hC)
    (final_halts e q C s l R) fuel hf

/-- The explicit quartic budget `256 * (e + q + 4)^4` suffices for the
standalone dispatcher on every prepared packet. -/
theorem bounded_runtime (e q C : Nat) (s : Symbol) (l R : List Symbol)
    (hC : 3*e+2≤C) :
    boundedRun program (256*(e+q+4)^4) (PNP.SelectedDispatchCandidate.initial e q C s l R)=
      (final (fun _ => []) e q C s l R,PNP.DispatchCost.cost e q s) :=
  exact_runtime e q C _ s l R hC (PNP.DispatchCostBounds.quartic_bound e q s)

end PNP.BinarySelectedDispatch
