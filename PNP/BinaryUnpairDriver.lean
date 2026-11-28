import PNP.BinaryTableAssembly
import PNP.BinaryUnaryRecord
import Mathlib.Tactic.NormNum

/-! A physical unary iteration driver with charged travel to an adjacent body.
The body is linked as a finite table with one caller-owned exit. This module
proves the driver paths for any supplied successful body trace; the concrete
square-shell body is instantiated separately. -/
namespace PNP.BinaryUnpairDriver
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)
open PNP.BinarySubroutineComposition (shiftConfig)
open PNP.BinaryTableAssembly
set_option maxHeartbeats 4000000

abbrev enter : Nat := 0
abbrev scan : Nat := 1
abbrev advance : Nat := 2
abbrev outward : Nat := 3
abbrev returning : Nat := 5
abbrev restore : Nat := 6
abbrev restoreBack : Nat := 7
abbrev done : Nat := 8
abbrev bodyStart : Nat := 9

def driver (exitRow : List BinaryMachine.Instruction) : Program :=
  [[(scan,2),(enter,0),(enter,0)],
   [(restore,1),(scan,2),(advance,4)],
   [(outward,2),(outward,2),(outward,2)],
   [(bodyStart,3),(enter,0),(outward,2)],
   [(enter,0),(enter,0),(enter,0)],
   [(scan,2),(returning,1),(returning,1)],
   [(done,3),(restoreBack,5),(enter,0)],
   [(restore,1),(restore,1),(restore,1)],exitRow]

def bodyExit : Program := [[(returning,1),(returning,1),(returning,1)]]

def programWithExit (core : Program) (exitRow : List BinaryMachine.Instruction) : Program :=
  assemble (driver exitRow) core bodyExit []

@[simp] theorem driver_length (exitRow : List BinaryMachine.Instruction) :
    (driver exitRow).length=9 := rfl

@[simp] theorem program_length (core : Program) (exitRow : List BinaryMachine.Instruction) :
    (programWithExit core exitRow).length=core.length+10 := by
  simp [programWithExit,assemble_length,bodyExit]
  omega

private theorem lookup_driver (core : Program) (exitRow : List BinaryMachine.Instruction)
    (q : Nat) (a : Symbol) (hq : q<9) :
    lookup (programWithExit core exitRow) q a=lookup (driver exitRow) q a := by
  unfold programWithExit assemble lookup
  rw [List.getElem?_append_left (by simpa using hq)]

/-- The body payload starts immediately after its anchor blank. -/
def loop (i j : Nat) (l payload : List Symbol) : Config :=
  cursor scan (none::l)
    (List.replicate i (some false)++List.replicate j (some true)++none::payload)

def initial (n : Nat) (l payload : List Symbol) : Config :=
  (enter,l,none,List.replicate n (some true)++none::payload)

def final (n : Nat) (l payload : List Symbol) : Config :=
  (done,l,none,List.replicate n (some true)++none::payload)

variable (core : Program) (exitRow : List BinaryMachine.Instruction)

private theorem driver_step (q : Nat) (t : TapeData) (ins : BinaryMachine.Instruction)
    (t' : TapeData) (hq : q<9) (hl : lookup (driver exitRow) q t.2.1=some ins)
    (hn : ins.1<(programWithExit core exitRow).length)
    (ha : action ins.2 t=some t') :
    step (programWithExit core exitRow) (q,t)=some (ins.1,t') := by
  simp only [step,lookup_driver core exitRow q t.2.1 hq,hl,Option.bind_some,
    hn,↓reduceIte,ha,Option.map_some]

private theorem restore_markers (n : Nat) (l r : List Symbol) :
    Executes (step (programWithExit core exitRow))
      (leftAt restore l (List.replicate n false) r) (2*n+1)
      (done,l,none,List.replicate n (some true)++r) := by
  induction n generalizing r with
  | zero =>
    apply Executes.next (c' := (done,l,none,r)) _ (Executes.refl _)
    apply driver_step core exitRow restore _ (done,3) _ (by decide) rfl (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart])
    rfl
  | succ n ih =>
    have hw : step (programWithExit core exitRow)
        (leftAt restore l (List.replicate (n+1) false) r)=
        some (restoreBack,List.replicate n (some false)++none::l,some true,r) := by
      simp only [List.replicate_succ,leftAt,List.map_replicate]
      apply driver_step core exitRow restore _ (restoreBack,5) _ (by decide) rfl (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart])
      rfl
    have hm : step (programWithExit core exitRow)
        (restoreBack,List.replicate n (some false)++none::l,some true,r)=
        some (leftAt restore l (List.replicate n false) (some true::r)) := by
      cases n <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate]
      all_goals
        apply driver_step core exitRow restoreBack _ (restore,1) _ (by decide) rfl
          (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart])
        rfl
    have h := Executes.next hw (Executes.next hm (ih (some true::r)))
    have hh : List.replicate n (some true)++(some true::r)=
        List.replicate (n+1) (some true)++r := by
      simp [List.replicate_succ',List.append_assoc]
    rw [hh] at h
    convert h using 1

/-- Once every input marker is consumed, restore all source ones and return
its original anchor. The adjacent result payload is preserved literally. -/
theorem finish (n : Nat) (l payload : List Symbol) :
    Executes (step (programWithExit core exitRow)) (loop n 0 l payload) (3*n+2)
      (final n l payload) := by
  have hs := right_replicate (programWithExit core exitRow) scan (some false) n
    (none::l) (none::payload) (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart])
    (by rw [lookup_driver core exitRow scan (some false) (by decide)]; rfl)
  have hm : step (programWithExit core exitRow)
      (cursor scan (List.replicate n (some false)++none::l) (none::payload))=
      some (leftAt restore l (List.replicate n false) (none::payload)) := by
    cases n <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate]
    all_goals
      apply driver_step core exitRow scan _ (restore,1) _ (by decide) rfl
        (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart])
      rfl
  have h := executes_trans hs (Executes.next hm (restore_markers core exitRow n l (none::payload)))
  convert h using 1
  · simp [loop]
  · omega
  · rfl

/-- One source marker, the complete supplied body execution, and all outward
and return travel. The source length is i+j+1 throughout this transition. -/
theorem shuttle (i j t : Nat) (l payload result : List Symbol)
    (hbody : Executes (step (source core 1))
      (0,List.replicate j (some true)++List.replicate (i+1) (some false)++none::l,none,payload) t
      (core.length,List.replicate j (some true)++List.replicate (i+1) (some false)++none::l,none,result)) :
    Executes (step (programWithExit core exitRow)) (loop i (j+1) l payload)
      (2*(i+j+1)+4+t) (loop (i+1) j l result) := by
  let revsrc := List.replicate j true++List.replicate (i+1) false
  let sl := revsrc.map some++none::l
  have hb := executes_assembled (driver exitRow) core bodyExit [] hbody
  have hb' : Executes (step (programWithExit core exitRow)) (bodyStart,sl,none,payload) t
      (9+core.length,sl,none,result) := by
    simpa [programWithExit,shiftConfig,sl,revsrc,List.map_append,List.append_assoc] using hb
  have hc : step (programWithExit core exitRow) (9+core.length,sl,none,result)=
      some (leftAt returning l revsrc (none::result)) := by
    have h := step_exit (driver exitRow) core bodyExit [] 0 (sl,none,result)
      (left (sl,none,result)) (returning,1) (by decide) rfl (by simp only [assemble_length,driver_length]; simp [bodyExit,returning]; omega) rfl
    have he : (returning,left (sl,none,result))=leftAt returning l revsrc (none::result) := by
      dsimp [sl]
      cases revsrc <;> rfl
    simpa only [programWithExit,driver_length,Nat.add_zero,he] using h
  have hback := left_scan (programWithExit core exitRow) returning revsrc l (none::result)
    (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart]) (by
      intro b _
      rw [lookup_driver core exitRow returning (some b) (by decide)]
      cases b <;> rfl)
  have hreturn : step (programWithExit core exitRow)
      (returning,l,none,revsrc.reverse.map some++none::result)=
      some (loop (i+1) j l result) := by
    have he : revsrc.reverse.map some=List.replicate (i+1) (some false)++List.replicate j (some true) := by
      simp [revsrc,List.reverse_append]
    rw [he]
    apply driver_step core exitRow returning _ (scan,2) _ (by decide) rfl (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart])
    rfl
  have htail := executes_trans hb' (Executes.next hc
    (executes_trans hback (Executes.next hreturn (Executes.refl _))))
  have henter : step (programWithExit core exitRow) (cursor outward sl (none::payload))=
      some (bodyStart,sl,none,payload) := by
    apply driver_step core exitRow outward _ (bodyStart,3) _ (by decide) rfl (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart])
    rfl
  have hout := right_replicate (programWithExit core exitRow) outward (some true) j
    (some false::(List.replicate i (some false)++none::l)) (none::payload) (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart])
    (by rw [lookup_driver core exitRow outward (some true) (by decide)]; rfl)
  have hsl : List.replicate j (some true)++(some false::(List.replicate i (some false)++none::l))=sl := by
    simp [sl,revsrc,List.map_append,List.replicate_succ,List.append_assoc]
  rw [hsl] at hout
  have ha : step (programWithExit core exitRow)
      (cursor advance (List.replicate i (some false)++none::l)
        (some false::(List.replicate j (some true)++none::payload)))=
      some (cursor outward (some false::(List.replicate i (some false)++none::l))
        (List.replicate j (some true)++none::payload)) := by
    apply driver_step core exitRow advance _ (outward,2) _ (by decide) rfl (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart])
    cases j <;> rfl
  have hm : step (programWithExit core exitRow)
      (cursor scan (List.replicate i (some false)++none::l)
        (some true::(List.replicate j (some true)++none::payload)))=
      some (cursor advance (List.replicate i (some false)++none::l)
        (some false::(List.replicate j (some true)++none::payload))) := by
    apply driver_step core exitRow scan _ (advance,4) _ (by decide) rfl (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart])
    rfl
  have hs := right_replicate (programWithExit core exitRow) scan (some false) i
    (none::l) (some true::(List.replicate j (some true)++none::payload)) (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart])
    (by rw [lookup_driver core exitRow scan (some false) (by decide)]; rfl)
  have h := executes_trans hs (Executes.next hm (Executes.next ha
    (executes_trans hout (Executes.next henter htail))))
  convert h using 1
  · simp [loop,List.replicate_succ,List.append_assoc]
  · simp only [revsrc,List.length_append,List.length_replicate]
    omega

theorem entry (n : Nat) (l payload : List Symbol) :
    step (programWithExit core exitRow) (initial n l payload)=some (loop 0 n l payload) := by
  apply driver_step core exitRow enter _ (scan,2) _ (by decide) rfl (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart])
  cases n <;> rfl

/-- Exact accumulated runtime of the actual driver, including final restoration. -/
def remainingCost (n : Nat) (bodyCost : Nat → Nat) : Nat → Nat → Nat
  | _,0 => 3*n+2
  | i,j+1 => 2*n+4+bodyCost i+remainingCost n bodyCost (i+1) j

/-- Iteration with an indexed body invariant. All head travel, marker writes,
body-entry transfers, and body-return actions are included in the trace. -/
theorem iterates_from (n : Nat) (payload : Nat → List Symbol) (bodyCost : Nat → Nat)
    (hbody : ∀ i<n, ∀ sl : List Symbol,
      Executes (step (source core 1)) (0,sl,none,payload i) (bodyCost i)
        (core.length,sl,none,payload (i+1)))
    (j i : Nat) (hij : i+j=n) (l : List Symbol) :
    Executes (step (programWithExit core exitRow)) (loop i j l (payload i))
      (remainingCost n bodyCost i j) (final n l (payload n)) := by
  induction j generalizing i with
  | zero =>
    have hi : i=n := by omega
    subst i
    exact finish core exitRow n l (payload n)
  | succ j ih =>
    have hs := shuttle core exitRow i j (bodyCost i) l (payload i) (payload (i+1))
      (hbody i (by omega) _)
    have ht := executes_trans hs (ih (i+1) (by omega))
    convert ht using 1
    simp only [remainingCost]
    omega

/-- Full physical iteration starts and ends at the original source anchor. -/
theorem iterates (n : Nat) (payload : Nat → List Symbol) (bodyCost : Nat → Nat)
    (hbody : ∀ i<n, ∀ sl : List Symbol,
      Executes (step (source core 1)) (0,sl,none,payload i) (bodyCost i)
        (core.length,sl,none,payload (i+1))) (l : List Symbol) :
    Executes (step (programWithExit core exitRow)) (initial n l (payload 0))
      (remainingCost n bodyCost 0 n+1) (final n l (payload n)) :=
  Executes.next (entry core exitRow n l (payload 0))
    (iterates_from core exitRow n payload bodyCost hbody n 0 (by omega) l)

/-- A uniform bound on supplied body costs gives a counted driver bound. -/
theorem remainingCost_le (n : Nat) (bodyCost : Nat → Nat) (B : Nat)
    (hB : ∀ i<n, bodyCost i≤B) (j i : Nat) (hij : i+j≤n) :
    remainingCost n bodyCost i j≤j*(2*n+4+B)+3*n+2 := by
  induction j generalizing i with
  | zero => simp [remainingCost]
  | succ j ih =>
    have hb := hB i (by omega)
    have ht := ih (i+1) (by omega)
    simp only [remainingCost,Nat.add_mul,Nat.one_mul]
    omega

/-- The complete driver's overhead is 2n²+7n+3, in addition to n body calls. -/
theorem totalCost_le (n : Nat) (bodyCost : Nat → Nat) (B : Nat)
    (hB : ∀ i<n, bodyCost i≤B) :
    remainingCost n bodyCost 0 n+1≤n*(2*n+4+B)+3*n+3 := by
  have h := remainingCost_le n bodyCost B hB n 0 (by omega)
  omega

end PNP.BinaryUnpairDriver
