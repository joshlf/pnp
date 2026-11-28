import PNP.BinaryTableAssembly
import PNP.BinaryUnaryRecord
import Mathlib.Tactic.NormNum

/-!
# Physical unary iteration driver with charged travel

This module constructs a nine-state finite-control driver (`driver`) that
iterates any caller-supplied subroutine table `core` exactly `n` times while
preserving a unary loop counter `1^n` on the left of the body payload.

In each iteration, the driver marks the next unmarked `1` of the unary source
as `0` (`some false`), walks across the remaining source bits to the adjacent
payload anchor, enters the relocated `core` at `bodyStart = 9`, catches its
exit via the one-state `bodyExit` bridge, and returns across the full source
back to the scan start. After all `n` iterations, `finish` restores every
marked `0` back to `1` and returns the head to the original anchor blank.

This file proves the driver's exact step counts (`remainingCost`) and upper
bounds (`totalCost_le`) parametrically over any supplied body trace; the
concrete square-shell body is instantiated separately in `PNP.BinaryUnaryUnpair`.
-/
namespace PNP.BinaryUnpairDriver
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)
open PNP.BinarySubroutineComposition (shiftConfig)
open PNP.BinaryTableAssembly
set_option maxHeartbeats 4000000

/-- Entry state: expects the head on the source's leading anchor blank and steps right into `scan`. -/
abbrev enter : Nat := 0
/-- Scan rightward across already-consumed `0` marks until the next `1` (to mark) or separator blank (done). -/
abbrev scan : Nat := 1
/-- Step right off the newly written `0` mark into the outward travel phase. -/
abbrev advance : Nat := 2
/-- Walk rightward across the remaining unmarked `1`s up to the payload anchor blank, then enter `bodyStart`. -/
abbrev outward : Nat := 3
/-- Leftward return scan across all `n` source cells back to the leading anchor blank. -/
abbrev returning : Nat := 5
/-- Restoration loop: rewrite each marked `0` back to `1` moving leftward, finishing at `done` on the anchor blank. -/
abbrev restore : Nat := 6
/-- Step left after rewriting a marked `0` back to `1` during final restoration. -/
abbrev restoreBack : Nat := 7
/-- Caller-owned exit state reached back at the original leading anchor blank. -/
abbrev done : Nat := 8
/-- First state index of the relocated body table `core` inside `programWithExit` (immediately after the 9 driver rows). -/
abbrev bodyStart : Nat := 9

/-- Nine-state driver table (slot `4` is an unused halting placeholder) with a
caller-supplied `exitRow` at state `done = 8`. -/
def driver (exitRow : List BinaryMachine.Instruction) : Program :=
  [[(scan,2),(enter,0),(enter,0)],
   [(restore,1),(scan,2),(advance,4)],
   [(outward,2),(outward,2),(outward,2)],
   [(bodyStart,3),(enter,0),(outward,2)],
   [(enter,0),(enter,0),(enter,0)],
   [(scan,2),(returning,1),(returning,1)],
   [(done,3),(restoreBack,5),(enter,0)],
   [(restore,1),(restore,1),(restore,1)],exitRow]

/-- One-state bridge appended immediately after `core`: catches `core`'s exit
and steps left onto the source field in state `returning`. -/
def bodyExit : Program := [[(returning,1),(returning,1),(returning,1)]]

/-- Complete assembled program linking `driver exitRow`, the relocated body
`core`, and the `bodyExit` return bridge. -/
def programWithExit (core : Program) (exitRow : List BinaryMachine.Instruction) : Program :=
  assemble (driver exitRow) core bodyExit []

/-- The driver prefix always has exactly 9 states. -/
@[simp] theorem driver_length (exitRow : List BinaryMachine.Instruction) :
    (driver exitRow).length=9 := rfl

/-- Total state count of `programWithExit core exitRow` is `core.length + 10`
(9 driver states, `core.length` body states, and 1 `bodyExit` state). -/
@[simp] theorem program_length (core : Program) (exitRow : List BinaryMachine.Instruction) :
    (programWithExit core exitRow).length=core.length+10 := by
  simp [programWithExit,assemble_length,bodyExit]
  omega

private theorem lookup_driver (core : Program) (exitRow : List BinaryMachine.Instruction)
    (q : Nat) (a : Symbol) (hq : q<9) :
    lookup (programWithExit core exitRow) q a=lookup (driver exitRow) q a := by
  unfold programWithExit assemble lookup
  rw [List.getElem?_append_left (by simpa using hq)]

/-- Loop-boundary configuration in state `scan`: `i` source ones have been
marked as `some false`, `j` source ones remain unmarked as `some true`, and the
body payload begins immediately after the separating anchor blank. -/
def loop (i j : Nat) (l payload : List Symbol) : Config :=
  cursor scan (none::l)
    (List.replicate i (some false)++List.replicate j (some true)++none::payload)

/-- Initial driver configuration at state `enter` on the leading anchor blank,
with unary counter `1^n`, separating blank, and initial `payload` to the right. -/
def initial (n : Nat) (l payload : List Symbol) : Config :=
  (enter,l,none,List.replicate n (some true)++none::payload)

/-- Final driver configuration at caller-owned state `done` on the leading
anchor blank, with the source `1^n` fully restored and final `payload` intact. -/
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

/-- Finalization phase once all `n` input ones are marked (`j = 0`): scans
across the `n` marks, rewrites all `n` back to `some true`, and returns to the
original anchor in `3*n + 2` steps while preserving `payload` literally. -/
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

/-- Single iteration step: marks one remaining source `1`, travels outward to
the payload anchor, executes the supplied `t`-step body trace `hbody` (which
must leave the reversed left tape unchanged), and returns to the scan anchor.
With source length `i + j + 1`, the total step count is `2*(i + j + 1) + 4 + t`. -/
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

/-- Initial entry transition stepping right off the leading anchor blank from
`initial n l payload` into `loop 0 n l payload`. -/
theorem entry (n : Nat) (l payload : List Symbol) :
    step (programWithExit core exitRow) (initial n l payload)=some (loop 0 n l payload) := by
  apply driver_step core exitRow enter _ (scan,2) _ (by decide) rfl (by norm_num [program_length,enter,scan,advance,outward,returning,restore,restoreBack,done,bodyStart])
  cases n <;> rfl

/-- Exact accumulated runtime from loop boundary `(i, j)` through the remaining
`j` iterations and final source restoration (`3*n + 2`), given per-iteration
body cost `bodyCost`. -/
def remainingCost (n : Nat) (bodyCost : Nat → Nat) : Nat → Nat → Nat
  | _,0 => 3*n+2
  | i,j+1 => 2*n+4+bodyCost i+remainingCost n bodyCost (i+1) j

/-- Inductive execution from loop boundary `(i, j)` (with `i + j = n`) to
`final n l (payload n)`. Every head movement, marker write, body entry, body
trace `hbody`, and return transfer is accounted for in `remainingCost`. -/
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

/-- Full physical iteration from `initial n l (payload 0)` to
`final n l (payload n)` in `remainingCost n bodyCost 0 n + 1` steps, starting
and ending at the original source anchor blank. -/
theorem iterates (n : Nat) (payload : Nat → List Symbol) (bodyCost : Nat → Nat)
    (hbody : ∀ i<n, ∀ sl : List Symbol,
      Executes (step (source core 1)) (0,sl,none,payload i) (bodyCost i)
        (core.length,sl,none,payload (i+1))) (l : List Symbol) :
    Executes (step (programWithExit core exitRow)) (initial n l (payload 0))
      (remainingCost n bodyCost 0 n+1) (final n l (payload n)) :=
  Executes.next (entry core exitRow n l (payload 0))
    (iterates_from core exitRow n payload bodyCost hbody n 0 (by omega) l)

/-- Uniform per-iteration upper bound `bodyCost i ≤ B` yields the closed-form
bound `remainingCost n bodyCost i j ≤ j * (2*n + 4 + B) + 3*n + 2` for `i + j ≤ n`. -/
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

/-- Total driver bound: `n` body calls of cost at most `B` plus `2*n^2 + 7*n + 3`
steps of driver travel, marking, entry, and restoration overhead. -/
theorem totalCost_le (n : Nat) (bodyCost : Nat → Nat) (B : Nat)
    (hB : ∀ i<n, bodyCost i≤B) :
    remainingCost n bodyCost 0 n+1≤n*(2*n+4+B)+3*n+3 := by
  have h := remainingCost_le n bodyCost B hB n 0 (by omega)
  omega

end PNP.BinaryUnpairDriver
