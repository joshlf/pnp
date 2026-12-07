import PNP.BinarySelectedDispatchBlocks
import PNP.DispatchResult
import Mathlib.Tactic.IntervalCases

/-! Actual cleanup and terminal paths in the literal dispatcher table. Failure
and halt clear the working label; successful validation clears only its row
payload. Every path restores the original supplied symbol and exterior frames. -/
namespace PNP.BinarySelectedDispatchExits
open PNP.BinaryMachine PNP.ClockedSearch PNP.SelectedDispatchCandidate
open PNP.BinarySelectedDispatchLayout
open PNP.BinarySelectedDispatchBlocks
open PNP.BinarySubroutineComposition (shiftConfig)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

variable (exits : Fin 8 → Row)

private theorem exit_range (i : Fin 8) :
    addr exits (exitName i.val)<(programWithExits exits).length := by
  rw [PNP.DispatchTableFacts.program_length]
  change address (blocks exits) (exitName i.val)<2610
  rw [PNP.DispatchTableFacts.exit_addresses]
  omega

private theorem clear_fail_mem :
    call "clearFail" (PNP.BinaryUnaryClear.First.programWithExit []) [(17,"returnFail")]∈blocks exits :=
  List.mem_of_getElem? (show (blocks exits)[75]?=some _ from rfl)

private theorem return_fail_mem : toSymbol "returnFail" "fail"∈blocks exits :=
  List.mem_of_getElem? (show (blocks exits)[76]?=some _ from rfl)

private theorem clear_halt_mem :
    call "clearHalt" (PNP.BinaryUnaryClear.First.programWithExit []) [(17,"returnHalt")]∈blocks exits :=
  List.mem_of_getElem? (show (blocks exits)[77]?=some _ from rfl)

private theorem return_halt_mem : toSymbol "returnHalt" "haltRead"∈blocks exits :=
  List.mem_of_getElem? (show (blocks exits)[78]?=some _ from rfl)

private theorem halt_read_mem : block "haltRead" [[]]
    [(0,[("fail",0,3),("false",0,4),("true",0,5)])]∈blocks exits :=
  List.mem_of_getElem? (show (blocks exits)[79]?=some _ from rfl)

/-- A return bridge starts at the working index anchor and preserves the clean
packet while moving back onto the actual saved symbol cell. -/
theorem return_to_symbol (name target : String) (hb : toSymbol name target∈blocks exits)
    (ht : addr exits target<(programWithExits exits).length)
    (e I M : Nat) (s : Symbol) (l R : List Symbol) :
    Executes (step (programWithExits exits)) (work (addr exits name) I 0 M (saved e s l) R)
      (e+2) (atSymbol (addr exits target) e I M s l R) := by
  have h := to_symbol exits name target hb ht e s l (ones I++none::PNP.BinarySelectorDriver.region (M-I) 0 R)
  simpa only [work,saved,atSymbol_layout] using h

/-- Failure clears its working index and leaves the entire workspace blank. -/
theorem clear_fail (e I M : Nat) (s : Symbol) (l R : List Symbol) (hI : I≤M) :
    Executes (step (programWithExits exits))
      (work (addr exits "clearFail") I 0 M (saved e s l) R)
      (PNP.BinaryUnaryClear.First.cost I 0+e+3)
      (atSymbol (addr exits "fail") e 0 M s l R) := by
  have hr : addr exits "returnFail"<(programWithExits exits).length := by
    simpa only [toSymbol,block,Nat.add_zero] using named_range exits _ (return_fail_mem exits) 0 (by decide)
  have h := call_run exits "clearFail" "returnFail" (PNP.BinaryUnaryClear.First.programWithExit []) 17
    (clear_fail_mem exits) rfl hr (clears_first I M (saved e s l) R hI)
  have hc : Executes (step (programWithExits exits))
      (work (addr exits "clearFail") I 0 M (saved e s l) R)
      (PNP.BinaryUnaryClear.First.cost I 0+1)
      (work (addr exits "returnFail") 0 0 M (saved e s l) R) := by
    simpa only [shiftConfig,work,Nat.add_zero] using h
  have hf := exit_range exits ⟨0,by decide⟩
  rw [show exitName 0="fail" from rfl] at hf
  have ht := return_to_symbol exits "returnFail" "fail" (return_fail_mem exits) hf e 0 M s l R
  have hh := executes_trans hc ht
  convert hh using 1
  omega

private theorem halt_lookup (bs : List Block) (s : Symbol) :
    lookup (render bs (block "haltRead" [[]]
      [(0,[("fail",0,3),("false",0,4),("true",0,5)])])) 0 s=
      match s with
      | none => some (address bs "fail",3)
      | some false => some (address bs "false",4)
      | some true => some (address bs "true",5) := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

/-- Opcode-zero observation writes back exactly the already present symbol.
It has no successor-validation action and does not read a decoder delimiter. -/
theorem halt_read (e I M : Nat) (s : Symbol) (l R : List Symbol) :
    step (programWithExits exits) (atSymbol (addr exits "haltRead") e I M s l R)=
      some (atSymbol (addr exits (exitName (PNP.DispatchResult.haltTag s))) e I M s l R) := by
  have hl := named_lookup exits _ (halt_read_mem exits) 0 s (by decide)
  rw [halt_lookup] at hl
  simp only [block,Nat.add_zero] at hl
  have h0 := exit_range exits ⟨0,by decide⟩
  have h1 := exit_range exits ⟨1,by decide⟩
  have h2 := exit_range exits ⟨2,by decide⟩
  rw [show exitName 0="fail" from rfl] at h0
  rw [show exitName 1="false" from rfl] at h1
  rw [show exitName 2="true" from rfl] at h2
  cases s with
  | none =>
    have he : lookup (programWithExits exits) (addr exits "haltRead") none=
        some (addr exits "fail",3) := hl
    simp only [PNP.DispatchResult.haltTag]
    rw [show exitName 0="fail" from rfl]
    simp only [atSymbol,step,he,Option.bind_some,h0,↓reduceIte]
    rfl
  | some b =>
    cases b
    · have he : lookup (programWithExits exits) (addr exits "haltRead") (some false)=
          some (addr exits "false",4) := hl
      simp only [PNP.DispatchResult.haltTag]
      rw [show exitName 1="false" from rfl]
      simp only [atSymbol,step,he,Option.bind_some,h1,↓reduceIte]
      rfl
    · have he : lookup (programWithExits exits) (addr exits "haltRead") (some true)=
          some (addr exits "true",5) := hl
      simp only [PNP.DispatchResult.haltTag]
      rw [show exitName 2="true" from rfl]
      simp only [atSymbol,step,he,Option.bind_some,h2,↓reduceIte]
      rfl

/-- Explicit halt cleans the workspace before observing the saved target symbol. -/
theorem clear_halt (e I M : Nat) (s : Symbol) (l R : List Symbol) (hI : I≤M) :
    Executes (step (programWithExits exits))
      (work (addr exits "clearHalt") I 0 M (saved e s l) R)
      (PNP.BinaryUnaryClear.First.cost I 0+e+4)
      (atSymbol (addr exits (exitName (PNP.DispatchResult.haltTag s))) e 0 M s l R) := by
  have hr : addr exits "returnHalt"<(programWithExits exits).length := by
    simpa only [toSymbol,block,Nat.add_zero] using named_range exits _ (return_halt_mem exits) 0 (by decide)
  have hs : addr exits "haltRead"<(programWithExits exits).length := by
    simpa only [block,Nat.add_zero] using named_range exits _ (halt_read_mem exits) 0 (by decide)
  have h := call_run exits "clearHalt" "returnHalt" (PNP.BinaryUnaryClear.First.programWithExit []) 17
    (clear_halt_mem exits) rfl hr (clears_first I M (saved e s l) R hI)
  have hc : Executes (step (programWithExits exits))
      (work (addr exits "clearHalt") I 0 M (saved e s l) R)
      (PNP.BinaryUnaryClear.First.cost I 0+1)
      (work (addr exits "returnHalt") 0 0 M (saved e s l) R) := by
    simpa only [shiftConfig,work,Nat.add_zero] using h
  have ht := return_to_symbol exits "returnHalt" "haltRead" (return_halt_mem exits) hs e 0 M s l R
  have hh := executes_trans hc (executes_trans ht (Executes.next (halt_read exits e 0 M s l R) (Executes.refl _)))
  convert hh using 1
  omega

private theorem clear_result_mem (k : Nat) (hk : 1≤k) (hfive : k≤5) :
    call ("clearResult"++toString k) (PNP.BinaryUnaryClear.Second.programWithExit [])
      [(7,"returnAct"++toString k)]∈blocks exits := by
  interval_cases k <;> first
    | exact List.mem_of_getElem? (show (blocks exits)[29]?=some _ from rfl)
    | exact List.mem_of_getElem? (show (blocks exits)[39]?=some _ from rfl)
    | exact List.mem_of_getElem? (show (blocks exits)[49]?=some _ from rfl)
    | exact List.mem_of_getElem? (show (blocks exits)[59]?=some _ from rfl)
    | exact List.mem_of_getElem? (show (blocks exits)[69]?=some _ from rfl)

private theorem return_act_mem (k : Nat) (hk : 1≤k) (hfive : k≤5) :
    toSymbol ("returnAct"++toString k) ("act"++toString k)∈blocks exits := by
  interval_cases k <;> first
    | exact List.mem_of_getElem? (show (blocks exits)[30]?=some _ from rfl)
    | exact List.mem_of_getElem? (show (blocks exits)[40]?=some _ from rfl)
    | exact List.mem_of_getElem? (show (blocks exits)[50]?=some _ from rfl)
    | exact List.mem_of_getElem? (show (blocks exits)[60]?=some _ from rfl)
    | exact List.mem_of_getElem? (show (blocks exits)[70]?=some _ from rfl)

/-- Successful successor-row validation discards even a zero row payload and
returns the chosen action port with the successor and all saved data intact. -/
theorem clear_result (k e d u M : Nat) (s : Symbol) (l R : List Symbol)
    (hk : 1≤k) (hfive : k≤5) (hspace : d+u≤M) :
    Executes (step (programWithExits exits))
      (work (addr exits ("clearResult"++toString k)) d u M (saved e s l) R)
      (2*d+4*u+5+e+3)
      (atSymbol (addr exits ("act"++toString k)) e d M s l R) := by
  have hr : addr exits ("returnAct"++toString k)<(programWithExits exits).length := by
    simpa only [toSymbol,block,Nat.add_zero] using named_range exits _ (return_act_mem exits k hk hfive) 0 (by change 0<2; decide)
  have hs : addr exits ("act"++toString k)<(programWithExits exits).length := by
    have h := exit_range exits ⟨k+2,by omega⟩
    have hn : exitName (k+2)="act"++toString k := by
      simp only [exitName,show k+2≠0 by omega,show k+2≠1 by omega,show k+2≠2 by omega,↓reduceIte,Nat.add_sub_cancel]
    rw [hn] at h
    exact h
  have h := call_run exits ("clearResult"++toString k) ("returnAct"++toString k)
    (PNP.BinaryUnaryClear.Second.programWithExit []) 7 (clear_result_mem exits k hk hfive) rfl hr
    (clears_second d u M (saved e s l) R hspace)
  have hc : Executes (step (programWithExits exits))
      (work (addr exits ("clearResult"++toString k)) d u M (saved e s l) R)
      (2*d+4*u+5+1) (work (addr exits ("returnAct"++toString k)) d 0 M (saved e s l) R) := by
    simpa only [shiftConfig,work,Nat.add_zero] using h
  have ht := return_to_symbol exits ("returnAct"++toString k) ("act"++toString k)
    (return_act_mem exits k hk hfive) hs e d M s l R
  have hh := executes_trans hc ht
  convert hh using 1
  omega

/-- Action cleanup expressed with the public eight-exit naming function. -/
theorem clear_result_tag (k e d u M : Nat) (s : Symbol) (l R : List Symbol)
    (hk : 1≤k) (hfive : k≤5) (hspace : d+u≤M) :
    Executes (step (programWithExits exits))
      (work (addr exits ("clearResult"++toString k)) d u M (saved e s l) R)
      (2*d+4*u+5+e+3)
      (atSymbol (addr exits (exitName (k+2))) e d M s l R) := by
  have hn : exitName (k+2)="act"++toString k := by
    simp only [exitName,show k+2≠0 by omega,show k+2≠1 by omega,show k+2≠2 by omega,↓reduceIte,Nat.add_sub_cancel]
  rw [hn]
  exact clear_result exits k e d u M s l R hk hfive hspace

end PNP.BinarySelectedDispatchExits
