import PNP.MovingPacketReferences

/-!
# Embedded Selected-Instruction Dispatcher in the Moving-Packet Simulator

Embeds the 2,610-state standalone `SelectedDispatchCandidate.program` at
address `0` (`"dispatch"`) of `MovingPacketCandidate.program`, verifies the
eight symbol-preserving patch rows installed at its empty public exit ports
(`2602..2609`), and proves `dispatch_call` with exact step count
`PNP.DispatchCost.cost e q s + 1`.
-/
namespace PNP.MovingPacketDispatch
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryFinitePortAssembly
open PNP.SelectedDispatchCandidate (Block Ref address render)
open PNP.MovingPacketCandidate PNP.MovingPacketBlocks
open PNP.BinarySubroutineComposition (shiftConfig relocate)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Target block name wired to dispatcher exit tag `tag ∈ {0..7}`: `"fail"`,
`"false"`, `"true"`, or `"F1.enter"`..`"F5.enter"`. -/
def tagTarget (tag : Nat) : String :=
  if tag=0 then "fail" else if tag=1 then "false" else if tag=2 then "true"
  else "F"++toString (tag-2)++".enter"

/-- Literal `"dispatch"` block installed at index `0` of `MovingPacketCandidate.blocks`,
patching the eight empty public ports `2602..2609` with symbol-preserving jumps. -/
def dispatchBlock : Block := PNP.SelectedDispatchCandidate.block "dispatch"
  PNP.SelectedDispatchCandidate.program
  ([(2602,preserve "fail"),(2603,preserve "false"),(2604,preserve "true")] ++
   (List.range 5).map (fun i => (2605+i,preserve ("F"++toString (i+1)++".enter"))))

/-- `dispatchBlock` is literally element `0` of `MovingPacketCandidate.blocks`. -/
theorem dispatch_mem : dispatchBlock∈blocks :=
  List.mem_of_getElem? (show blocks[0]?=some dispatchBlock from rfl)

/-- Each of the eight public exit rows `2602 + i` (`i < 8`) is empty (`[]`) in
the unpatched `SelectedDispatchCandidate.program`. -/
theorem source_port (i : Nat) (hi : i<8) :
    PNP.SelectedDispatchCandidate.program[2602+i]?=some [] := by
  have h := PNP.DispatchTableMetadata.standalone_exit_row ⟨i,hi⟩
  rw [PNP.DispatchTableFacts.exit_addresses] at h
  exact h

/-- All eight patched ports of `dispatchBlock` overwrite empty source rows
(`EmptyPorts dispatchBlock`), authorizing safe subroutine lifting. -/
theorem dispatch_empty : EmptyPorts dispatchBlock := by
  have hb : ∀ c∈dispatchBlock.patches,2602≤c.1 ∧ c.1<2610 := by decide
  intro c hc
  have hr := hb c hc
  have h := source_port (c.1-2602) (by omega)
  change PNP.SelectedDispatchCandidate.program[c.1]?=some []
  simpa only [show 2602+(c.1-2602)=c.1 by omega] using h

/-- Evaluates only the eight patched exit rows (`2602 + i`, `i < 8`) of
`render bs dispatchBlock` without unfolding the 2,610-row source table. -/
theorem patched_row (bs : List Block) (i : Nat) (hi : i<8) :
    (render bs dispatchBlock)[2602+i]?=some (renderRow bs (preserve (tagTarget i))) := by
  have he : dispatchBlock.patches=
      dispatchBlock.patches.take i++(2602+i,preserve (tagTarget i))::
        dispatchBlock.patches.drop (i+1) := by
    interval_cases i <;> rfl
  have hn : ∀ c∈dispatchBlock.patches.drop (i+1),2602+i≠c.1 := by
    interval_cases i <;> decide
  change (patchAll bs dispatchBlock.patches (relocate (address bs "dispatch")
    PNP.SelectedDispatchCandidate.program))[2602+i]?=_
  rw [he]
  apply patchAll_get_at bs _ _ _ _ _ _ hn
  simp only [PNP.BinarySubroutineComposition.relocate_length,PNP.SelectedDispatchCandidate.program,
    PNP.DispatchTableFacts.program_length]
  omega

/-- Local lookup at patched exit row `2602 + i` (`i < 8`) returns the
symbol-preserving jump to `address bs (tagTarget i)`. -/
theorem patched_lookup (bs : List Block) (i : Nat) (hi : i<8) (a : Symbol) :
    lookup (render bs dispatchBlock) (2602+i) a=
      some (address bs (tagTarget i),Encodable.encode a+3) := by
  unfold lookup
  rw [patched_row bs i hi]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Global lookup at `2602 + i` (`i < 8`) inside `MovingPacketCandidate.program`. -/
theorem port_lookup (i : Nat) (hi : i<8) (a : Symbol) :
    lookup program (2602+i) a=some (addr (tagTarget i),Encodable.encode a+3) := by
  have h := named_lookup dispatchBlock dispatch_mem (2602+i) a (by
    change 2602+i<PNP.SelectedDispatchCandidate.program.length
    simp only [PNP.SelectedDispatchCandidate.program,PNP.DispatchTableFacts.program_length]
    omega)
  simpa only [dispatchBlock,PNP.SelectedDispatchCandidate.block,dispatch_address,Nat.zero_add] using
    h.trans (patched_lookup blocks i hi a)

/-- All eight dispatcher port destinations `addr (tagTarget i)` lie strictly
within `program.length`. -/
theorem target_range (i : Nat) (hi : i<8) : addr (tagTarget i)<program.length := by
  rw [PNP.MovingPacketTableFacts.program_length]
  unfold addr
  rw [PNP.DispatchTableFacts.address_layout,PNP.MovingPacketTableMetadata.layout_eq]
  interval_cases i <;> decide

/-- Executing port row `2602 + i` (`i < 8`) transitions to `addr (tagTarget i)`
in one step while leaving the tape and head symbol `a` unchanged. -/
theorem port_step (i : Nat) (hi : i<8) (l r : List Symbol) (a : Symbol) :
    step program (2602+i,l,a,r)=some (addr (tagTarget i),l,a,r) := by
  have hl := port_lookup i hi a
  have ht := target_range i hi
  simp only [step,hl,Option.bind_some,ht,↓reduceIte]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Runs the embedded 2,610-state dispatcher and then executes its installed
symbol-preserving port transfer in `PNP.DispatchCost.cost e q s + 1` steps. -/
theorem dispatch_call (e q C : Nat) (s : Symbol) (l R : List Symbol) (hC : 3*e+2≤C) :
    Executes (step program) (PNP.SelectedDispatchCandidate.initial e q C s l R)
      (PNP.DispatchCost.cost e q s+1)
      (addr (tagTarget (PNP.SelectedDispatchCandidate.result e q s).1),l,s,
        PNP.SelectedDispatchCandidate.store e (PNP.SelectedDispatchCandidate.result e q s).2
          (C+q-(PNP.SelectedDispatchCandidate.result e q s).2) R) := by
  have hs := PNP.BinarySelectedDispatch.dispatches (fun _=>[]) e q C s l R hC
  have h := runs dispatchBlock dispatch_mem dispatch_empty hs
  have hi := PNP.DispatchResult.tag_lt_eight e q s
  have hp := port_step (PNP.SelectedDispatchCandidate.result e q s).1 hi l
    (PNP.SelectedDispatchCandidate.store e (PNP.SelectedDispatchCandidate.result e q s).2
      (C+q-(PNP.SelectedDispatchCandidate.result e q s).2) R) s
  have hf : PNP.SelectedDispatchCandidate.final (fun _=>[]) e q C s l R=
      (2602+(PNP.SelectedDispatchCandidate.result e q s).1,l,s,
        PNP.SelectedDispatchCandidate.store e (PNP.SelectedDispatchCandidate.result e q s).2
          (C+q-(PNP.SelectedDispatchCandidate.result e q s).2) R) := by
    dsimp only [PNP.SelectedDispatchCandidate.final]
    rw [PNP.DispatchTableFacts.exit_addresses (fun _=>[]) ⟨_,hi⟩]
  simp only [dispatchBlock,PNP.SelectedDispatchCandidate.block,dispatch_address,shiftConfig,
    Nat.zero_add,hf] at h
  exact executes_trans h (Executes.next hp (Executes.refl _))

end PNP.MovingPacketDispatch
