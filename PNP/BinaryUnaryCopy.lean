import PNP.BinaryCounter
import Mathlib.Tactic.Ring

/-! A restoring unary copy implemented by one three-symbol finite table.
The destination consists of explicitly reserved blank cells. Source, separating
blank, final blank, head position, and both arbitrary exterior frames are
preserved. No decoder or universal-simulator bound is asserted. -/
namespace PNP.BinaryUnaryCopy
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 2000000

abbrev enter : Nat := 0
abbrev scan : Nat := 1
abbrev outAdvance : Nat := 2
abbrev outSource : Nat := 3
abbrev outDest : Nat := 4
abbrev backAdvance : Nat := 5
abbrev backDest : Nat := 6
abbrev backSource : Nat := 7
abbrev restore : Nat := 8
abbrev restoreBack : Nat := 9
abbrev done : Nat := 10

/-- Row order is blank/zero/one. Mark a source one with zero, append a target
one, return, and finally restore every source marker. The exit row is supplied
by the caller and is not executed by the routine. -/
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

def haltRow : List BinaryMachine.Instruction := [(0,0),(0,0),(0,0)]
def program : Program := programWithExit haltRow

/-- The suffix includes every reserved cell and an explicit final delimiter. -/
def cursor (q : Nat) (l suffix : List Symbol) : Config :=
  (q,l,suffix.head?.getD none,suffix.tail)

/-- A cursor reading bits from right to left, ending at a blank delimiter. -/
def leftAt (q : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) : Config :=
  match bits with
  | [] => (q,l,none,r)
  | b::bs => (q,bs.map some++none::l,some b,r)

def source (i j : Nat) : Word := List.replicate i false++List.replicate j true

def destination (i j : Nat) (r : List Symbol) : List Symbol :=
  List.replicate i (some true)++List.replicate (j+1) none++r

/-- The head is on the first source cell, or the separating blank if empty. -/
def loop (i j : Nat) (l r : List Symbol) : Config :=
  cursor scan (none::l) ((source i j).map some++none::destination i j r)

/-- A source of n ones, separator, n reserved target blanks, final delimiter. -/
def initial (n : Nat) (l r : List Symbol) : Config :=
  (enter,l,none,List.replicate n (some true)++none::(List.replicate (n+1) none++r))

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

/-- The final return changes each marker back to one, at two transitions per
cell, then uses one delimiter-preserving write to transfer to the exit. -/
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

/-- With no unprocessed source bits, the read-only scan and restoring return
have their exact combined cost. -/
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

/-- One complete shuttle marks one source cell and fills exactly one reserved
target blank, restoring the loop head position. Every move and write is counted. -/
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

/-- Remaining execution cost at a partially copied loop boundary. -/
def remainingCost (i j : Nat) : Nat := 4*i*j+3*j*j+8*j+3*i+2

/-- Induction follows the number of unprocessed source cells. The source
width remains i+j and the target capacity is conserved at each shuttle. -/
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

/-- Exact runtime of this concrete table, including initial entry and final
restoration. Only the n explicitly reserved target cells change. -/
theorem copies (n : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (initial n l r) (3*n*n+8*n+3)
      (final n l r) := by
  have he : step (programWithExit exitRow) (initial n l r)=some (loop 0 n l r) := by
    simp only [initial,loop,source,destination,List.replicate_zero,List.nil_append,List.map_replicate]
    cases n <;> rfl
  have h := Executes.next he (copies_from_loop exitRow n 0 l r)
  simpa [remainingCost,Nat.add_assoc] using h

@[simp] theorem final_halts (n : Nat) (l r : List Symbol) : step program (final n l r)=none := rfl

/-- The exact transition count is also the bounded evaluator's actual count. -/
theorem exact_runtime (n fuel : Nat) (l r : List Symbol) (hf : 3*n*n+8*n+3≤fuel) :
    boundedRun program fuel (initial n l r)=(final n l r,3*n*n+8*n+3) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (copies haltRow n l r) (final_halts n l r) fuel hf

/-- Count-preserving bridge to Mathlib's ordinary three-symbol TM0 machine. -/
theorem actual_moves (n : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program)) (toConfig (initial n l r))
      (3*n*n+8*n+3) (toConfig (final n l r)) :=
  executes_toTM0 program (copies haltRow n l r)

/-- A convenient quadratic bound on the proved transition count. -/
theorem quadratic_bound (n : Nat) : 3*n*n+8*n+3≤4*(n+1)^2 := by
  calc
    3*n*n+8*n+3 ≤ (3*n*n+8*n+3)+(n*n+1) := Nat.le_add_right _ _
    _ = 4*(n+1)^2 := by ring

/-- This is a particular program in the original numerical enumeration. -/
def code : Nat := Encodable.encode program

@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

/-- Numerical enumeration preserves the exact physical execution theorem. -/
theorem code_actual_moves (n : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code))) (toConfig (initial n l r))
      (3*n*n+8*n+3) (toConfig (final n l r)) := by
  simpa using actual_moves n l r

end PNP.BinaryUnaryCopy
