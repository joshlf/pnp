import PNP.SelectedDispatchCandidate
import PNP.BinaryUnaryRecord
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Unary Copy-Across Subroutine Verification (`PNP.BinaryCopyAcross`)

This module verifies the 13-state `BinaryMachine` subroutine
`SelectedDispatchCandidate.copyAcross exitRow`, which copies a unary field of
`n` ones across a preserved intervening unary field of `m` ones into `n`
explicitly reserved blank destination cells:

- **Initial tape layout** (`initial n m l r`): head on left anchor `none`
  (with arbitrary left frame `l`), followed rightward by source `1^n`, `none`,
  middle field `1^m`, `none`, reserved destination blanks `none^(n+1)`, and
  arbitrary right frame `r`.
- **Operation**: each `shuttle` marks the next unmarked source `1` as `0`,
  crosses the remaining source, the middle field `1^m`, and the already-copied
  destination prefix `1^i`, writes `1` into the next reserved blank, and
  returns to the anchor (exact cost `4i + 2j + 2m + 10`). Once all `n` source
  ones are marked, `finish` / `restore_scan` restores every marked `0` back to
  `1` and exits to state `done` (whose row `exitRow` is caller-owned).
- **Exact runtime and TM0 soundness**: `copies` and `actual_moves` prove the
  exact physical `TM0` transition count `copyCost n m ≤ 4(n + m + 3)^2`
  (`quadratic_bound`), restoring the source, middle field, anchor, and both
  arbitrary frames `l, r`.
-/
namespace PNP.BinaryCopyAcross
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.BinaryCounter (executes_trans)
open PNP.SelectedDispatchCandidate (copyAcross copyCost)
set_option maxHeartbeats 4000000

/-- Entry state: steps right off the left anchor `none` into `scan`. -/
abbrev enter : Nat := 0

/-- Scans past already-marked `0`s in the source field to find the next `1` to
copy (or the terminating `none` when copying is complete). -/
abbrev scan : Nat := 1

/-- Steps right off a freshly marked `0` into `outSource`. -/
abbrev outAdvance : Nat := 2

/-- Crosses the remaining unmarked `1`s of the source field rightward. -/
abbrev outSource : Nat := 3

/-- Crosses the already-written `1`s of the destination field rightward and
writes `1` into the first reserved blank. -/
abbrev outDest : Nat := 4

/-- Steps left off the newly written destination `1` into `backDest`. -/
abbrev backAdvance : Nat := 5

/-- Scans leftward across the already-written destination `1`s to the middle
delimiter. -/
abbrev backDest : Nat := 6

/-- Scans leftward across the source field back to the left anchor `none`. -/
abbrev backSource : Nat := 7

/-- Restores marked `0`s in the source field back to `1`s during the final
return pass, then transitions to `done` on the left anchor `none`. -/
abbrev restore : Nat := 8

/-- Steps left after writing `1` during `restore` to continue restoring the
source field. -/
abbrev restoreBack : Nat := 9

/-- Crosses the preserved middle unary field `1^m` rightward. -/
abbrev outMiddle : Nat := 10

/-- Crosses the preserved middle unary field `1^m` leftward. -/
abbrev backMiddle : Nat := 11

/-- Caller-owned exit state (`12`) reached with the head back on the left
anchor `none` and all three fields intact. -/
abbrev done : Nat := 12

/-- Standalone halting row `[(0, 0), (0, 0), (0, 0)]` used when instantiating
`copyAcross` as a standalone program. -/
def haltRow : List BinaryMachine.Instruction := [(0,0),(0,0),(0,0)]

/-- Standalone halting instance `copyAcross haltRow`. -/
def program : Program := copyAcross haltRow

/-- Configuration in state `q` with left tape `l` whose head and right tape
are split from the symbol list `suffix` (defaulting to blank head on `[]`). -/
def cursor (q : Nat) (l suffix : List Symbol) : Config :=
  (q,l,suffix.head?.getD none,suffix.tail)

/-- Leftward-scanning configuration in state `q` positioned at the rightmost
symbol of `bits` (with `none :: l` to its left) and `r` to its right; when
`bits = []`, the head rests on the anchor `none` with left frame `l`. -/
def leftAt (q : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) : Config :=
  match bits with
  | [] => (q,l,none,r)
  | b::bs => (q,bs.map some++none::l,some b,r)

/-- Partially marked source field: `i` already-copied cells marked `false`
followed by `j` uncopied `true` cells. -/
def source (i j : Nat) : Word := List.replicate i false++List.replicate j true

/-- Partially filled destination field: `i` copied `some true` cells followed
by `j + 1` remaining `none` cells (the last being the right delimiter) and
right frame `r`. -/
def destination (i j : Nat) (r : List Symbol) : List Symbol :=
  List.replicate i (some true)++List.replicate (j+1) none++r

/-- Outer-loop invariant configuration at the start of `scan` after `i` of
`i + j` source ones have been copied across the length-`m` middle field. -/
def loop (i j m : Nat) (l r : List Symbol) : Config :=
  cursor scan (none::l) ((source i j).map some++none::
    (List.replicate m (some true)++none::destination i j r))

/-- Initial configuration of `copyAcross`: state `enter`, head on the left
anchor `none`, source `1^n`, middle field `1^m`, and `n + 1` reserved blanks
before right frame `r`. -/
def initial (n m : Nat) (l r : List Symbol) : Config :=
  (enter,l,none,List.replicate n (some true)++none::
    (List.replicate m (some true)++none::(List.replicate (n+1) none++r)))

/-- Target exit configuration of `copyAcross`: state `done`, head restored to
the left anchor `none`, source `1^n`, middle `1^m`, and copied destination `1^n`
followed by its delimiter `none` and right frame `r`. -/
def final (n m : Nat) (l r : List Symbol) : Config :=
  (done,l,none,List.replicate n (some true)++none::
    (List.replicate m (some true)++none::(List.replicate n (some true)++none::r)))

variable (exitRow : List BinaryMachine.Instruction)

private theorem right_step (q : Nat) (a : Symbol) (l r : List Symbol)
    (hq : q<(copyAcross exitRow).length)
    (ha : lookup (copyAcross exitRow) q a=some (q,2)) :
    step (copyAcross exitRow) (cursor q l (a::r))=some (cursor q (a::l) r) := by
  cases r <;> simp [step,cursor,ha,hq,action,right]

private theorem right_replicate (q : Nat) (a : Symbol) (n : Nat) (l r : List Symbol)
    (hq : q<(copyAcross exitRow).length)
    (ha : lookup (copyAcross exitRow) q a=some (q,2)) :
    Executes (step (copyAcross exitRow))
      (cursor q l (List.replicate n a++r)) n
      (cursor q (List.replicate n a++l) r) := by
  induction n generalizing l with
  | zero => simpa using (Executes.refl (step := step (copyAcross exitRow)) (cursor q l r))
  | succ n ih =>
    have h := Executes.next (right_step exitRow q a l (List.replicate n a++r) hq ha)
      (ih (a::l))
    have hh : List.replicate n a++(a::l)=List.replicate (n+1) a++l := by
      simp [List.replicate_succ',List.append_assoc]
    rw [hh] at h
    simpa [List.replicate_succ] using h

private theorem left_scan (q : Nat) (bits : Word) (l r : List Symbol)
    (hq : q<(copyAcross exitRow).length)
    (hrows : ∀ b∈bits, lookup (copyAcross exitRow) q (some b)=some (q,1)) :
    Executes (step (copyAcross exitRow)) (leftAt q l bits r) bits.length
      (q,l,none,bits.reverse.map some++r) := by
  induction bits generalizing r with
  | nil => exact Executes.refl _
  | cons b bits ih =>
    have hm : step (copyAcross exitRow) (leftAt q l (b::bits) r)=
        some (leftAt q l bits (some b::r)) := by
      have hr := hrows b (by simp)
      cases bits <;> simp [step,leftAt,hr,hq,action,left]
    have h := Executes.next hm (ih (some b::r) (fun a ha => hrows a (by simp [ha])))
    simpa [List.reverse_cons,List.map_append,List.append_assoc] using h

/-- Final restoring pass: rewrites each of the `n` marked `false` cells back
to `true` (two steps per cell: write + move left), then takes one
delimiter-preserving transition on the left anchor `none` into `done`, for a
total of `2n + 1` steps. -/
theorem restore_scan (n : Nat) (l r : List Symbol) :
    Executes (step (copyAcross exitRow))
      (leftAt restore l (List.replicate n false) r) (2*n+1)
      (done,l,none,List.replicate n (some true)++r) := by
  induction n generalizing r with
  | zero =>
    exact Executes.next (show step (copyAcross exitRow) (restore,l,none,r)=
      some (done,l,none,r) from rfl) (Executes.refl _)
  | succ n ih =>
    have hw : step (copyAcross exitRow)
        (leftAt restore l (List.replicate (n+1) false) r)=
        some (restoreBack,List.replicate n (some false)++none::l,some true,r) := by
      simp only [List.replicate_succ,leftAt,List.map_replicate]
      rfl
    have hm : step (copyAcross exitRow)
        (restoreBack,List.replicate n (some false)++none::l,some true,r)=
        some (leftAt restore l (List.replicate n false) (some true::r)) := by
      cases n <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate] <;> rfl
    have h := Executes.next hw (Executes.next hm (ih (some true::r)))
    have hh : List.replicate n (some true)++(some true::r)=
        List.replicate (n+1) (some true)++r := by
      simp [List.replicate_succ',List.append_assoc]
    rw [hh] at h
    convert h using 1

/-- Termination phase (`j = 0`): scans across all `i` marked `0`s (`i` steps),
steps left into `restore` (`1` step), and restores them via `restore_scan`
(`2i + 1` steps), reaching `final i m l r` in exactly `3i + 2` transitions. -/
theorem finish (i m : Nat) (l r : List Symbol) :
    Executes (step (copyAcross exitRow)) (loop i 0 m l r) (3*i+2)
      (final i m l r) := by
  let tail := List.replicate m (some true)++none::destination i 0 r
  have hs := right_replicate exitRow scan (some false) i (none::l) (none::tail)
    (by norm_num [copyAcross]) rfl
  have hm : step (copyAcross exitRow)
      (cursor scan (List.replicate i (some false)++none::l) (none::tail))=
      some (leftAt restore l (List.replicate i false) (none::tail)) := by
    cases i <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate] <;> rfl
  have h := executes_trans hs (Executes.next hm (restore_scan exitRow i l (none::tail)))
  simp only [loop,source,List.replicate_zero,List.append_nil,List.map_replicate] at ⊢
  convert h using 1
  · omega
  · simp [final,tail,destination]


/-- One complete copying shuttle (`loop i (j + 1) m ↦ loop (i + 1) j m`):
marks one source `1` as `0`, traverses the remaining source, middle field `1^m`,
and destination prefix rightward, writes `1` into the next reserved blank, and
returns across all three fields back to `scan` in exactly `4i + 2j + 2m + 10`
unit-cost transitions. -/
theorem shuttle (i j m : Nat) (l r : List Symbol) :
    Executes (step (copyAcross exitRow)) (loop i (j+1) m l r) (4*i+2*j+2*m+10)
      (loop (i+1) j m l r) := by
  let revsrc := List.replicate j true++List.replicate (i+1) false
  let sl := revsrc.map some++none::l
  let ml := List.replicate m (some true)++none::sl
  let reserved := List.replicate (j+1) none++r
  let target := destination (i+1) j r
  let middle := List.replicate m (some true)++none::target
  have hrestoreHead : step (copyAcross exitRow)
      (backSource,l,none,revsrc.reverse.map some++none::middle)=
      some (loop (i+1) j m l r) := by
    have hh : revsrc.reverse=source (i+1) j := by
      simp [revsrc,source,List.reverse_append]
    rw [hh]
    change step (copyAcross exitRow)
      (backSource,l,none,(source (i+1) j).map some++none::middle)=
      some (cursor scan (none::l) ((source (i+1) j).map some++none::middle))
    cases source (i+1) j <;> rfl
  have hsrc := left_scan exitRow backSource revsrc l (none::middle)
    (by norm_num [copyAcross]) (by intro b _; cases b <;> rfl)
  have hcrossSource : step (copyAcross exitRow) (backMiddle,sl,none,middle)=
      some (leftAt backSource l revsrc (none::middle)) := by
    dsimp [sl]
    cases revsrc <;> rfl
  have hreturn := Executes.next hcrossSource
    (executes_trans hsrc (Executes.next hrestoreHead (Executes.refl _)))
  have hmid := left_scan exitRow backMiddle (List.replicate m true) sl (none::target)
    (by norm_num [copyAcross]) (by
      intro b hb
      have hb' : b=true := (List.mem_replicate.mp hb).2
      subst b
      rfl)
  have hmidEq : (List.replicate m true).reverse.map some++none::target=middle := by
    simp [middle]
  rw [hmidEq] at hmid
  have hcrossMiddle : step (copyAcross exitRow) (backDest,ml,none,target)=
      some (leftAt backMiddle sl (List.replicate m true) (none::target)) := by
    cases m <;> simp only [ml,List.replicate_succ,List.cons_append,leftAt,List.map_replicate] <;> rfl
  have hmiddleReturn := Executes.next hcrossMiddle (executes_trans hmid hreturn)
  have hdest := left_scan exitRow backDest (List.replicate i true) ml (some true::reserved)
    (by norm_num [copyAcross]) (by
      intro b hb
      have hb' : b=true := (List.mem_replicate.mp hb).2
      subst b
      rfl)
  have hdestEq : (List.replicate i true).reverse.map some++(some true::reserved)=target := by
    simp [target,destination,reserved,List.replicate_succ',List.append_assoc]
  rw [hdestEq] at hdest
  have hback : step (copyAcross exitRow)
      (cursor backAdvance (List.replicate i (some true)++none::ml) (some true::reserved))=
      some (leftAt backDest ml (List.replicate i true) (some true::reserved)) := by
    cases i <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate] <;> rfl
  have hwrite : step (copyAcross exitRow)
      (cursor outDest (List.replicate i (some true)++none::ml) (none::reserved))=
      some (cursor backAdvance (List.replicate i (some true)++none::ml) (some true::reserved)) := rfl
  have htarget := right_replicate exitRow outDest (some true) i (none::ml) (none::reserved)
    (by norm_num [copyAcross]) rfl
  have ht := executes_trans htarget (Executes.next hwrite (Executes.next hback
    (executes_trans hdest hmiddleReturn)))
  have hcrossDest : step (copyAcross exitRow)
      (cursor outMiddle ml (none::(List.replicate i (some true)++none::reserved)))=
      some (cursor outDest (none::ml) (List.replicate i (some true)++none::reserved)) := by
    cases i <;> rfl
  have houtMid := right_replicate exitRow outMiddle (some true) m (none::sl)
    (none::(List.replicate i (some true)++none::reserved))
    (by norm_num [copyAcross]) rfl
  have hm := executes_trans houtMid (Executes.next hcrossDest ht)
  have hcrossRight : step (copyAcross exitRow)
      (cursor outSource sl (none::(List.replicate m (some true)++none::
        (List.replicate i (some true)++none::reserved))))=
      some (cursor outMiddle (none::sl) (List.replicate m (some true)++none::
        (List.replicate i (some true)++none::reserved))) := by
    cases m <;> rfl
  let tail := none::(List.replicate m (some true)++none::(List.replicate i (some true)++none::reserved))
  have hout := right_replicate exitRow outSource (some true) j
    (some false::(List.replicate i (some false)++none::l)) tail
    (by norm_num [copyAcross]) rfl
  have hsl : List.replicate j (some true)++(some false::(List.replicate i (some false)++none::l))=sl := by
    simp [sl,revsrc,List.map_append,List.replicate_succ,List.append_assoc]
  rw [hsl] at hout
  have ho := executes_trans hout (Executes.next hcrossRight hm)
  have hadvance : step (copyAcross exitRow)
      (cursor outAdvance (List.replicate i (some false)++none::l)
        (some false::(List.replicate j (some true)++tail)))=
      some (cursor outSource (some false::(List.replicate i (some false)++none::l))
        (List.replicate j (some true)++tail)) := by
    cases j <;> rfl
  have hmark : step (copyAcross exitRow)
      (cursor scan (List.replicate i (some false)++none::l)
        (some true::(List.replicate j (some true)++tail)))=
      some (cursor outAdvance (List.replicate i (some false)++none::l)
        (some false::(List.replicate j (some true)++tail))) := rfl
  have hscan := right_replicate exitRow scan (some false) i (none::l)
    (some true::(List.replicate j (some true)++tail))
    (by norm_num [copyAcross]) rfl
  have h := executes_trans hscan (Executes.next hmark (Executes.next hadvance ho))
  convert h using 1
  · simp [loop,source,tail,destination,reserved,List.replicate_succ,List.map_append,List.append_assoc]
  · simp only [revsrc,List.length_append,List.length_replicate]
    omega

/-- Closed-form remaining physical transition count from `loop i j m` to
`final (i + j) m`: `4ij + 3j^2 + (2m + 10)j + 3i + 2`. -/
def remainingCost (i j m : Nat) : Nat := 4*i*j+3*j*j+(2*m+10)*j+3*i+2

/-- Iterated outer loop: from `loop i j m l r`, executes `j` shuttles plus
`finish` in exactly `remainingCost i j m` steps to reach `final (i + j) m l r`. -/
theorem copies_from_loop (j i m : Nat) (l r : List Symbol) :
    Executes (step (copyAcross exitRow)) (loop i j m l r) (remainingCost i j m)
      (final (i+j) m l r) := by
  induction j generalizing i with
  | zero => simpa [remainingCost] using finish exitRow i m l r
  | succ j ih =>
    have h := executes_trans (shuttle exitRow i j m l r) (ih (i+1))
    convert h using 1
    · dsimp [remainingCost]
      ring
    · congr 1
      omega

/-- End-to-end execution of `copyAcross exitRow`: copies unary `1^n` across
preserved middle field `1^m` into the `n` reserved destination cells and
restores source, middle field, anchor, and frames in exact cost `copyCost n m`. -/
theorem copies (n m : Nat) (l r : List Symbol) :
    Executes (step (copyAcross exitRow)) (initial n m l r) (copyCost n m) (final n m l r) := by
  have he : step (copyAcross exitRow) (initial n m l r)=some (loop 0 n m l r) := by
    simp only [initial,loop,source,destination,List.replicate_zero,List.nil_append,List.map_replicate]
    cases n <;> rfl
  have h := Executes.next he (copies_from_loop exitRow n 0 m l r)
  simpa [copyCost,remainingCost,Nat.add_assoc] using h

/-- The standalone instance `program` halts at `final n m l r`. -/
@[simp] theorem final_halts (n m : Nat) (l r : List Symbol) : step program (final n m l r)=none := rfl

/-- Bounded-run runtime of the standalone `program`: stops at
`(final n m l r, copyCost n m)` whenever `fuel ≥ copyCost n m`. -/
theorem exact_runtime (n m fuel : Nat) (l r : List Symbol) (hf : copyCost n m≤fuel) :
    boundedRun program fuel (initial n m l r)=(final n m l r,copyCost n m) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (copies haltRow n m l r) (final_halts n m l r) fuel hf

/-- Lifts `copies` to actual physical transitions of Mathlib's `Turing.TM0.step`. -/
theorem actual_moves (exitRow : List BinaryMachine.Instruction) (n m : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (copyAcross exitRow))) (toConfig (initial n m l r))
      (copyCost n m) (toConfig (final n m l r)) :=
  executes_toTM0 _ (copies exitRow n m l r)

/-- Explicit quadratic upper bound `copyCost n m ≤ 4 * (n + m + 3)^2`. -/
theorem quadratic_bound (n m : Nat) : copyCost n m≤4*(n+m+3)^2 := by
  unfold copyCost
  nlinarith [Nat.zero_le (n*n),Nat.zero_le (m*m),Nat.zero_le (n*m)]

/-- Natural-number program code of the standalone `program`. -/
def code : Nat := Encodable.encode program

/-- Decoding `code` recovers `program`. -/
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

/-- Code-indexed `TM0` execution theorem via `decodeProgram code`. -/
theorem code_actual_moves (n m : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code))) (toConfig (initial n m l r))
      (copyCost n m) (toConfig (final n m l r)) := by
  simpa [program] using actual_moves haltRow n m l r

end PNP.BinaryCopyAcross
