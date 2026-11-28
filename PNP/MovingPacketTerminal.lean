import PNP.MovingPacketReferences

/-! The caller's three terminal rows and three single-cell write actions. -/
namespace PNP.MovingPacketTerminal
open PNP.BinaryMachine
open PNP.SelectedDispatchCandidate (Block address render)
open PNP.MovingPacketCandidate PNP.MovingPacketBlocks PNP.MovingPacketReferences
set_option maxHeartbeats 3000000

theorem fail_lookup (a : Symbol) : lookup program (addr "fail") a=none := by
  have hb : PNP.SelectedDispatchCandidate.block "fail" [[]]∈blocks :=
    List.mem_of_getElem? (show blocks[269]?=some _ from rfl)
  have h := named_lookup _ hb 0 a (by decide)
  have hz : lookup (render blocks (PNP.SelectedDispatchCandidate.block "fail" [[]])) 0 a=none := by
    simp [lookup,render,PNP.SelectedDispatchCandidate.block,PNP.BinarySubroutineComposition.relocate]
  simpa only [PNP.SelectedDispatchCandidate.block,Nat.add_zero] using h.trans hz

private theorem halt_local (bs : List Block) (n : String) (a : Symbol) :
    lookup (render bs (PNP.SelectedDispatchCandidate.block n [[(0,0),(0,0),(0,0)]])) 0 a=
      some (address bs n,0) := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

theorem false_lookup (a : Symbol) : lookup program (addr "false") a=some (addr "false",0) := by
  have hb : PNP.SelectedDispatchCandidate.block "false" [[(0,0),(0,0),(0,0)]]∈blocks :=
    List.mem_of_getElem? (show blocks[270]?=some _ from rfl)
  have h := named_lookup _ hb 0 a (by decide)
  simpa only [PNP.SelectedDispatchCandidate.block,Nat.add_zero] using h.trans (halt_local blocks "false" a)

theorem true_lookup (a : Symbol) : lookup program (addr "true") a=some (addr "true",0) := by
  have hb : PNP.SelectedDispatchCandidate.block "true" [[(0,0),(0,0),(0,0)]]∈blocks :=
    List.mem_of_getElem? (show blocks[271]?=some _ from rfl)
  have h := named_lookup _ hb 0 a (by decide)
  simpa only [PNP.SelectedDispatchCandidate.block,Nat.add_zero] using h.trans (halt_local blocks "true" a)

@[simp] theorem fail_step (t : TapeData) : step program (addr "fail",t)=none := by
  simp [step,fail_lookup]

@[simp] theorem fail_output (t : TapeData) : haltOutput program (addr "fail",t)=none := by
  simp [haltOutput,fail_lookup]

@[simp] theorem false_step (t : TapeData) : step program (addr "false",t)=none := by
  simp [step,false_lookup,action]

@[simp] theorem true_step (t : TapeData) : step program (addr "true",t)=none := by
  simp [step,true_lookup,action]

@[simp] theorem false_output (t : TapeData) : haltOutput program (addr "false",t)=t.2.1 := by
  simp [haltOutput,false_lookup]

@[simp] theorem true_output (t : TapeData) : haltOutput program (addr "true",t)=t.2.1 := by
  simp [haltOutput,true_lookup]

theorem write_mem (a : Symbol) :
    jump ("write"++toString (Encodable.encode a)) "dispatch" (Encodable.encode a+3)∈blocks := by
  apply List.mem_of_getElem? (i:=266+Encodable.encode a)
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- A chosen write action takes exactly one physical transition. -/
theorem write_step (a : Symbol) (t : TapeData) :
    step program (addr ("write"++toString (Encodable.encode a)),t)=some (0,write a t) := by
  have h := jump_step_auto ("write"++toString (Encodable.encode a)) "dispatch"
    (Encodable.encode a+3) (write_mem a) (t:=t) (t':=write a t) (by
      cases a with
      | none => rfl
      | some b => cases b <;> rfl)
  simpa only [dispatch_address] using h

/-- Each active write opcode executes its target action in one caller step. -/
theorem write_action_step (op : Nat) (hlo : 3≤op) (hhi : op≤5)
    {t t' : TapeData} (ha : action op t=some t') :
    step program (addr (actionEntry op),t)=some (0,t') := by
  have hb : jump (actionEntry op) "dispatch" op∈blocks := by
    interval_cases op
    · exact List.mem_of_getElem? (show blocks[266]?=some _ from rfl)
    · exact List.mem_of_getElem? (show blocks[267]?=some _ from rfl)
    · exact List.mem_of_getElem? (show blocks[268]?=some _ from rfl)
  simpa only [dispatch_address] using jump_step_auto (actionEntry op) "dispatch" op hb ha

end PNP.MovingPacketTerminal
