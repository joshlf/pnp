import PNP.BinaryCounter
import Mathlib.Tactic.Ring

/-!
A restoring unary copy implemented by a single eleven-row three-symbol finite table.

Starting from `B 1^n B B^(n+1)` (source of `n` ones, separating blank, `n`
explicitly reserved blank destination cells, and final blank delimiter) with the
head on the leading blank `B`, the machine shuttles one source `1` at a time into
the destination—marking copied source cells with `0` (`some false`)—and then
restores all source markers back to `1` (`some true`). The exact transition count
is `3*n*n + 8*n + 3` (`≤ 4*(n+1)^2`), and the source, delimiters, head position,
and both arbitrary exterior frames are preserved. No decoder or universal-simulator
bound is asserted.
-/
namespace PNP.BinaryUnaryCopy
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 2000000

/-- Entry state: head sits on the leading blank anchor before the source field. -/
abbrev enter : Nat := 0
/-- Scan rightward past already-marked `false` source cells to find the next `true` (or separator). -/
abbrev scan : Nat := 1
/-- Unconditional right step after marking the next source `true` with `false`. -/
abbrev outAdvance : Nat := 2
/-- Scan rightward across the remaining unmarked `true` cells in the source field. -/
abbrev outSource : Nat := 3
/-- Scan rightward across already-copied `true` cells in the destination to reach the first blank. -/
abbrev outDest : Nat := 4
/-- Unconditional left step after writing `true` into the destination blank. -/
abbrev backAdvance : Nat := 5
/-- Scan leftward across the destination `true` cells back to the middle separator. -/
abbrev backDest : Nat := 6
/-- Scan leftward across the entire source field (`false` and `true`) back to the leading anchor. -/
abbrev backSource : Nat := 7
/-- Leftward restoration pass rewriting each `false` marker in the source back to `true`. -/
abbrev restore : Nat := 8
/-- Unconditional left step after restoring a source cell to `true`. -/
abbrev restoreBack : Nat := 9
/-- Caller-owned exit state reached with source restored and head on the leading anchor. -/
abbrev done : Nat := 10

/-- Eleven-row finite table for restoring unary copy. Row order is
`(none, some false, some true)`. Each shuttle marks one source `true` with
`false`, appends one `true` to the destination, and returns; a final pass
restores every source marker. `exitRow` is caller-owned and not executed here. -/
def programWithExit (exitRow : List BinaryMachine.Instruction) : Program :=
  [[(scan,2),(enter,0),(enter,0)],
   [(restore,1),(scan,2),(outAdvance,4)],
   [(outSource,2),(outSource,2),(outSource,2)],
   [(outDest,2),(enter,0),(outSource,2)],
   [(backAdvance,5),(enter,0),(outDest,2)],
   [(backDest,1),(backDest,1),(backDest,1)],
   [(backSource,1),(enter,0),(backDest,1)],
   [(scan,2),(backSource,1),(backSource,1)],
   [(done,3),(restoreBack,5),(enter,0)],
   [(restore,1),(restore,1),(restore,1)],
   exitRow]

/-- Standard three-symbol halting row (opcode `0` on blank, `false`, and `true`). -/
def haltRow : List BinaryMachine.Instruction := [(0,0),(0,0),(0,0)]

/-- Standalone restoring unary copy program with `haltRow` at state `done`. -/
def program : Program := programWithExit haltRow

/-- Configuration in state `q` with reversed left tape `l` and right-hand symbol
stream `suffix` (whose head sits under the tape head, or `none` if empty). -/
def cursor (q : Nat) (l suffix : List Symbol) : Config :=
  (q,l,suffix.head?.getD none,suffix.tail)

/-- Configuration for a leftward scan over `bits` (stored head-first in reverse
order from the right end of the scanned field), ending on the blank delimiter
separating `bits` from `l`. -/
def leftAt (q : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) : Config :=
  match bits with
  | [] => (q,l,none,r)
  | b::bs => (q,bs.map some++none::l,some b,r)

/-- Partially copied source word: `i` already-copied cells marked `false`
followed by `j` uncopied `true` cells. -/
def source (i j : Nat) : Word := List.replicate i false++List.replicate j true

/-- Partially filled destination region: `i` copied `true` cells followed by
`j + 1` remaining blank cells (`j` reserved cells plus the final delimiter) and `r`. -/
def destination (i j : Nat) (r : List Symbol) : List Symbol :=
  List.replicate i (some true)++List.replicate (j+1) none++r

/-- Loop-invariant configuration at the start of shuttle `i` (with `j` source
ones remaining): state `scan`, head on the first source cell (or the middle
separator if `i + j = 0`). -/
def loop (i j : Nat) (l r : List Symbol) : Config :=
  cursor scan (none::l) ((source i j).map some++none::destination i j r)

/-- Initial configuration: head on the leading blank before `n` source ones,
a middle separator blank, `n` reserved destination blanks, a final delimiter, and `r`. -/
def initial (n : Nat) (l r : List Symbol) : Config :=
  (enter,l,none,List.replicate n (some true)++none::(List.replicate (n+1) none++r))

/-- Final configuration in state `done`: head on the leading blank before two
identical `n`-one fields separated and terminated by blanks, with `l` and `r` intact. -/
def final (n : Nat) (l r : List Symbol) : Config :=
  (done,l,none,List.replicate n (some true)++none::(List.replicate n (some true)++none::r))

variable (exitRow : List BinaryMachine.Instruction)

private theorem right_step (q : Nat) (a : Symbol) (l r : List Symbol)
    (hq : q<(programWithExit exitRow).length)
    (ha : lookup (programWithExit exitRow) q a=some (q,2)) :
    step (programWithExit exitRow) (cursor q l (a::r))=some (cursor q (a::l) r) := by
  cases r <;> simp [step,cursor,ha,hq,action,right]

private theorem right_replicate (q : Nat) (a : Symbol) (n : Nat) (l r : List Symbol)
    (hq : q<(programWithExit exitRow).length)
    (ha : lookup (programWithExit exitRow) q a=some (q,2)) :
    Executes (step (programWithExit exitRow))
      (cursor q l (List.replicate n a++r)) n
      (cursor q (List.replicate n a++l) r) := by
  induction n generalizing l with
  | zero => simpa using (Executes.refl (step := step (programWithExit exitRow)) (cursor q l r))
  | succ n ih =>
    have h := Executes.next (right_step exitRow q a l (List.replicate n a++r) hq ha)
      (ih (a::l))
    have hh : List.replicate n a++(a::l)=List.replicate (n+1) a++l := by
      simp [List.replicate_succ',List.append_assoc]
    rw [hh] at h
    simpa [List.replicate_succ] using h

private theorem left_scan (q : Nat) (bits : Word) (l r : List Symbol)
    (hq : q<(programWithExit exitRow).length)
    (hrows : ∀ b∈bits, lookup (programWithExit exitRow) q (some b)=some (q,1)) :
    Executes (step (programWithExit exitRow)) (leftAt q l bits r) bits.length
      (q,l,none,bits.reverse.map some++r) := by
  induction bits generalizing r with
  | nil => exact Executes.refl _
  | cons b bits ih =>
    have hm : step (programWithExit exitRow) (leftAt q l (b::bits) r)=
        some (leftAt q l bits (some b::r)) := by
      have hr := hrows b (by simp)
      cases bits <;> simp [step,leftAt,hr,hq,action,left]
    have h := Executes.next hm (ih (some b::r) (fun a ha => hrows a (by simp [ha])))
    simpa [List.reverse_cons,List.map_append,List.append_assoc] using h

/-- Final restoration sweep: rewrites `n` `false` markers back to `true` at two
transitions per cell, then uses one blank-preserving write to enter state `done`. -/
theorem restore_scan (n : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow))
      (leftAt restore l (List.replicate n false) r) (2*n+1)
      (done,l,none,List.replicate n (some true)++r) := by
  induction n generalizing r with
  | zero =>
    exact Executes.next (show step (programWithExit exitRow) (restore,l,none,r)=
      some (done,l,none,r) from rfl) (Executes.refl _)
  | succ n ih =>
    have hw : step (programWithExit exitRow)
        (leftAt restore l (List.replicate (n+1) false) r)=
        some (restoreBack,List.replicate n (some false)++none::l,some true,r) := by
      simp only [List.replicate_succ,leftAt,List.map_replicate]
      rfl
    have hm : step (programWithExit exitRow)
        (restoreBack,List.replicate n (some false)++none::l,some true,r)=
        some (leftAt restore l (List.replicate n false) (some true::r)) := by
      cases n <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate] <;> rfl
    have h := Executes.next hw (Executes.next hm (ih (some true::r)))
    have hh : List.replicate n (some true)++(some true::r)=
        List.replicate (n+1) (some true)++r := by
      simp [List.replicate_succ',List.append_assoc]
    rw [hh] at h
    convert h using 1

/-- Base case (`j = 0`): when all `i` source cells are marked, the rightward
scan across markers and the leftward restoring pass complete in `3*i + 2` steps. -/
theorem finish (i : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (loop i 0 l r) (3*i+2)
      (final i l r) := by
  let tail := destination i 0 r
  have hs := right_replicate exitRow scan (some false) i (none::l) (none::tail)
    (by norm_num [programWithExit]) rfl
  have hm : step (programWithExit exitRow)
      (cursor scan (List.replicate i (some false)++none::l) (none::tail))=
      some (leftAt restore l (List.replicate i false) (none::tail)) := by
    cases i <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate] <;> rfl
  have h := executes_trans hs (Executes.next hm (restore_scan exitRow i l (none::tail)))
  simp only [loop,source,List.replicate_zero,List.append_nil,List.map_replicate] at ⊢
  convert h using 1
  · omega
  · simp [final,tail,destination]

/-- One complete shuttle from `loop i (j + 1)` to `loop (i + 1) j`: marks one
source `true`, fills one reserved destination blank, and returns to the loop
head position in exactly `4*i + 2*j + 8` physical transitions. -/
theorem shuttle (i j : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (loop i (j+1) l r) (4*i+2*j+8)
      (loop (i+1) j l r) := by
  let revsrc := List.replicate j true++List.replicate (i+1) false
  let sl := revsrc.map some++none::l
  let reserved := List.replicate (j+1) none++r
  let target := destination (i+1) j r
  have hrestoreHead : step (programWithExit exitRow)
      (backSource,l,none,revsrc.reverse.map some++none::target)=
      some (loop (i+1) j l r) := by
    have hh : revsrc.reverse=source (i+1) j := by
      simp [revsrc,source,List.reverse_append]
    rw [hh]
    change step (programWithExit exitRow)
      (backSource,l,none,(source (i+1) j).map some++none::target)=
      some (cursor scan (none::l) ((source (i+1) j).map some++none::target))
    cases source (i+1) j <;> rfl
  have hsrc := left_scan exitRow backSource revsrc l (none::target)
    (by norm_num [programWithExit]) (by intro b _; cases b <;> rfl)
  have hcrossLeft : step (programWithExit exitRow) (backDest,sl,none,target)=
      some (leftAt backSource l revsrc (none::target)) := by
    dsimp [sl]
    cases revsrc <;> rfl
  have hreturn := Executes.next hcrossLeft
    (executes_trans hsrc (Executes.next hrestoreHead (Executes.refl _)))
  have hdest := left_scan exitRow backDest (List.replicate i true) sl (some true::reserved)
    (by norm_num [programWithExit]) (by
      intro b hb
      have hb' : b=true := (List.mem_replicate.mp hb).2
      subst b
      rfl)
  have hdestEq : (List.replicate i true).reverse.map some++(some true::reserved)=target := by
    simp [target,destination,reserved,List.replicate_succ',List.append_assoc]
  rw [hdestEq] at hdest
  have hback : step (programWithExit exitRow)
      (cursor backAdvance (List.replicate i (some true)++none::sl) (some true::reserved))=
      some (leftAt backDest sl (List.replicate i true) (some true::reserved)) := by
    cases i <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate] <;> rfl
  have hwrite : step (programWithExit exitRow)
      (cursor outDest (List.replicate i (some true)++none::sl) (none::reserved))=
      some (cursor backAdvance (List.replicate i (some true)++none::sl) (some true::reserved)) := rfl
  have htarget := right_replicate exitRow outDest (some true) i (none::sl) (none::reserved)
    (by norm_num [programWithExit]) rfl
  have ht := executes_trans htarget (Executes.next hwrite (Executes.next hback
    (executes_trans hdest hreturn)))
  have hcrossRight : step (programWithExit exitRow)
      (cursor outSource sl (none::(List.replicate i (some true)++none::reserved)))=
      some (cursor outDest (none::sl) (List.replicate i (some true)++none::reserved)) := by
    cases i <;> rfl
  have hout := right_replicate exitRow outSource (some true) j
    (some false::(List.replicate i (some false)++none::l))
    (none::(List.replicate i (some true)++none::reserved))
    (by norm_num [programWithExit]) rfl
  have hsl : List.replicate j (some true)++(some false::(List.replicate i (some false)++none::l))=sl := by
    simp [sl,revsrc,List.map_append,List.replicate_succ,List.append_assoc]
  rw [hsl] at hout
  have ho := executes_trans hout (Executes.next hcrossRight ht)
  have hadvance : step (programWithExit exitRow)
      (cursor outAdvance (List.replicate i (some false)++none::l)
        (some false::(List.replicate j (some true)++none::(List.replicate i (some true)++none::reserved))))=
      some (cursor outSource (some false::(List.replicate i (some false)++none::l))
        (List.replicate j (some true)++none::(List.replicate i (some true)++none::reserved))) := by
    cases j <;> rfl
  have hmark : step (programWithExit exitRow)
      (cursor scan (List.replicate i (some false)++none::l)
        (some true::(List.replicate j (some true)++none::(List.replicate i (some true)++none::reserved))))=
      some (cursor outAdvance (List.replicate i (some false)++none::l)
        (some false::(List.replicate j (some true)++none::(List.replicate i (some true)++none::reserved)))) := rfl
  have hscan := right_replicate exitRow scan (some false) i (none::l)
    (some true::(List.replicate j (some true)++none::(List.replicate i (some true)++none::reserved)))
    (by norm_num [programWithExit]) rfl
  have h := executes_trans hscan (Executes.next hmark (Executes.next hadvance ho))
  convert h using 1
  · simp [loop,source,destination,reserved,List.replicate_succ,List.map_append,List.append_assoc]
  · simp only [revsrc,List.length_append,List.length_replicate]
    omega

/-- Remaining transition count from loop boundary `loop i j` through final
restoration and entry into state `done`. -/
def remainingCost (i j : Nat) : Nat := 4*i*j+3*j*j+8*j+3*i+2

/-- Inductive loop theorem over the `j` remaining uncopied source ones: source
width remains `i + j` and reserved destination capacity is conserved at each
shuttle, finishing at `final (i + j)` in `remainingCost i j` steps. -/
theorem copies_from_loop (j i : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (loop i j l r) (remainingCost i j)
      (final (i+j) l r) := by
  induction j generalizing i with
  | zero => simpa [remainingCost] using finish exitRow i l r
  | succ j ih =>
    have h := executes_trans (shuttle exitRow i j l r) (ih (i+1))
    convert h using 1
    · dsimp [remainingCost]
      ring
    · congr 1
      omega

/-- End-to-end execution of `programWithExit`: copies `n` unary ones into the
`n` explicitly reserved destination blanks and restores all markers in exactly
`3*n*n + 8*n + 3` steps, leaving all other cells unchanged. -/
theorem copies (n : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (initial n l r) (3*n*n+8*n+3)
      (final n l r) := by
  have he : step (programWithExit exitRow) (initial n l r)=some (loop 0 n l r) := by
    simp only [initial,loop,source,destination,List.replicate_zero,List.nil_append,List.map_replicate]
    cases n <;> rfl
  have h := Executes.next he (copies_from_loop exitRow n 0 l r)
  simpa [remainingCost,Nat.add_assoc] using h

/-- The standalone unary copy program halts upon reaching `final n l r`. -/
@[simp] theorem final_halts (n : Nat) (l r : List Symbol) : step program (final n l r)=none := rfl

/-- Exact `boundedRun` configuration and transition count `3*n*n + 8*n + 3` for
the standalone copier whenever sufficient `fuel` is supplied. -/
theorem exact_runtime (n fuel : Nat) (l r : List Symbol) (hf : 3*n*n+8*n+3≤fuel) :
    boundedRun program fuel (initial n l r)=(final n l r,3*n*n+8*n+3) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (copies haltRow n l r) (final_halts n l r) fuel hf

/-- Count-preserving bridge from `copies` to Mathlib's ordinary `TM0` machine. -/
theorem actual_moves (n : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program)) (toConfig (initial n l r))
      (3*n*n+8*n+3) (toConfig (final n l r)) :=
  executes_toTM0 program (copies haltRow n l r)

/-- Uniform quadratic upper bound `3*n*n + 8*n + 3 ≤ 4*(n + 1)^2`. -/
theorem quadratic_bound (n : Nat) : 3*n*n+8*n+3≤4*(n+1)^2 := by
  calc
    3*n*n+8*n+3 ≤ (3*n*n+8*n+3)+(n*n+1) := Nat.le_add_right _ _
    _ = 4*(n+1)^2 := by ring

/-- Natural-number code of `program` in the `BinaryMachine` enumeration. -/
def code : Nat := Encodable.encode program

/-- Decoding `code` recovers `program` identically. -/
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

/-- Exact Mathlib `TM0` execution theorem for the decoded program `decodeProgram code`. -/
theorem code_actual_moves (n : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code))) (toConfig (initial n l r))
      (3*n*n+8*n+3) (toConfig (final n l r)) := by
  simpa using actual_moves n l r

end PNP.BinaryUnaryCopy
