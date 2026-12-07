import PNP.BinaryCounter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
A restoring three-way comparator for adjacent blank-delimited unary fields.

Starting from `B 1^a B 1^b B` with the head on the leading blank `B`, the
24-row finite table matches pairs of `true` cells across the two operands by
marking them with `false` one shuttle at a time until one operand is exhausted.
It then restores all markers back to `true`, returns the head to the leading
blank, and enters one of three caller-owned exit states (`less`, `equal`, or
`greater`). No scratch or destination cells are allocated, the entire tape data
is literally unchanged upon exit (`final_tape`), and the exact physical transition
count is `cost a b ≤ 4*(a+b+2)^2`.
-/
namespace PNP.BinaryUnaryCompare
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 4000000

/-- Entry state: head sits on the leading blank before the left unary operand. -/
abbrev enter : Nat := 0
/-- Scan rightward past `false` markers in the left operand to find the next `true` or separator. -/
abbrev scan : Nat := 1
/-- Unconditional right step after marking one `true` in the left operand with `false`. -/
abbrev advance : Nat := 2
/-- Scan rightward across remaining unmarked `true` cells in the left operand. -/
abbrev outLeft : Nat := 3
/-- Scan rightward past `false` markers in the right operand to match a `true` (or hit blank). -/
abbrev outRight : Nat := 4
/-- Unconditional left step after marking a matched `true` in the right operand. -/
abbrev backAdvance : Nat := 5
/-- Scan leftward across `false` markers in the right operand back to the middle separator. -/
abbrev backRight : Nat := 6
/-- Scan leftward across the entire left operand back to the leading anchor blank. -/
abbrev backLeft : Nat := 7
/-- Left operand exhausted: scan right across matched markers in the right operand to distinguish `<` vs `=`. -/
abbrev leftEnd : Nat := 8
/-- `<` branch: leftward pass restoring `false` markers in the right operand to `true`. -/
abbrev ltRight : Nat := 9
/-- `<` branch: unconditional left step after restoring a right-operand marker. -/
abbrev ltRightBack : Nat := 10
/-- `<` branch: leftward pass restoring `false` markers in the left operand to `true`. -/
abbrev ltLeft : Nat := 11
/-- `<` branch: unconditional left step after restoring a left-operand marker. -/
abbrev ltLeftBack : Nat := 12
/-- `=` branch: leftward pass restoring `false` markers in the right operand to `true`. -/
abbrev eqRight : Nat := 13
/-- `=` branch: unconditional left step after restoring a right-operand marker. -/
abbrev eqRightBack : Nat := 14
/-- `=` branch: leftward pass restoring `false` markers in the left operand to `true`. -/
abbrev eqLeft : Nat := 15
/-- `=` branch: unconditional left step after restoring a left-operand marker. -/
abbrev eqLeftBack : Nat := 16
/-- `>` branch: leftward pass restoring `false` markers in the right operand to `true`. -/
abbrev gtRight : Nat := 17
/-- `>` branch: unconditional left step after restoring a right-operand marker. -/
abbrev gtRightBack : Nat := 18
/-- `>` branch: leftward pass skipping unmarked `true` cells and restoring `false` markers in the left operand. -/
abbrev gtLeft : Nat := 19
/-- `>` branch: unconditional left step after restoring a left-operand marker. -/
abbrev gtLeftBack : Nat := 20
/-- Caller-owned exit state reached when `a < b`. -/
abbrev less : Nat := 21
/-- Caller-owned exit state reached when `a = b`. -/
abbrev equal : Nat := 22
/-- Caller-owned exit state reached when `a > b`. -/
abbrev greater : Nat := 23

/-- Twenty-four-row finite table for restoring three-way unary comparison. Rows
are ordered `(none, some false, some true)`; the three caller-owned exit rows
(`ltRow`, `eqRow`, `gtRow`) at states `21..23` are not executed by `compares`. -/
def programWithExits (ltRow eqRow gtRow : List BinaryMachine.Instruction) : Program :=
  [[(scan,2),(enter,0),(enter,0)],
   [(leftEnd,2),(scan,2),(advance,4)],
   [(outLeft,2),(outLeft,2),(outLeft,2)],
   [(outRight,2),(enter,0),(outLeft,2)],
   [(gtRight,1),(outRight,2),(backAdvance,4)],
   [(backRight,1),(backRight,1),(backRight,1)],
   [(backLeft,1),(backRight,1),(enter,0)],
   [(scan,2),(backLeft,1),(backLeft,1)],
   [(eqRight,1),(leftEnd,2),(ltRight,1)],
   [(ltLeft,1),(ltRightBack,5),(enter,0)],
   [(ltRight,1),(ltRight,1),(ltRight,1)],
   [(less,3),(ltLeftBack,5),(enter,0)],
   [(ltLeft,1),(ltLeft,1),(ltLeft,1)],
   [(eqLeft,1),(eqRightBack,5),(enter,0)],
   [(eqRight,1),(eqRight,1),(eqRight,1)],
   [(equal,3),(eqLeftBack,5),(enter,0)],
   [(eqLeft,1),(eqLeft,1),(eqLeft,1)],
   [(gtLeft,1),(gtRightBack,5),(enter,0)],
   [(gtRight,1),(gtRight,1),(gtRight,1)],
   [(greater,3),(gtLeftBack,5),(gtLeft,1)],
   [(gtLeft,1),(gtLeft,1),(gtLeft,1)],
   ltRow,eqRow,gtRow]

/-- Standard three-symbol halting row (opcode `0` on blank, `false`, and `true`). -/
def haltRow : List BinaryMachine.Instruction := [(0,0),(0,0),(0,0)]

/-- Standalone comparator program with `haltRow` installed at all three exits. -/
def program : Program := programWithExits haltRow haltRow haltRow

/-- Configuration in state `q` with reversed left tape `l` and right-hand symbol
stream `suffix` (whose head sits under the tape head, or `none` if empty). -/
def cursor (q : Nat) (l suffix : List Symbol) : Config :=
  (q,l,suffix.head?.getD none,suffix.tail)

/-- Configuration for a leftward scan across `bits` (stored right-to-left) back
toward the blank delimiter separating `bits` from `l`. -/
def leftAt (q : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) : Config :=
  match bits with
  | [] => (q,l,none,r)
  | b::bs => (q,bs.map some++none::l,some b,r)

/-- Partially matched unary operand: `i` already-matched cells marked `false`
followed by `j` unmatched `true` cells. -/
def operand (i j : Nat) : Word := List.replicate i false++List.replicate j true

/-- Loop-invariant configuration after `i` matched pairs, with `j` left ones and
`k` right ones still unmatched, head on the first cell of the left operand. -/
def loop (i j k : Nat) (l r : List Symbol) : Config :=
  cursor scan (none::l) ((operand i j).map some++none::((operand i k).map some++none::r))

/-- Initial configuration: state `enter`, head on the leading blank before `a`
left ones, a middle separator blank, `b` right ones, a trailing blank, and `r`. -/
def initial (a b : Nat) (l r : List Symbol) : Config :=
  (enter,l,none,List.replicate a (some true)++none::(List.replicate b (some true)++none::r))

/-- Target exit state (`less`, `equal`, or `greater`) determined by comparing `a` and `b`. -/
def exit (a b : Nat) : Nat := if a<b then less else if a=b then equal else greater

/-- Final configuration: exit state `exit a b` paired with the exact initial tape data. -/
def final (a b : Nat) (l r : List Symbol) : Config :=
  (exit a b,(initial a b l r).2)

variable (ltRow eqRow gtRow : List BinaryMachine.Instruction)

private theorem right_step (q : Nat) (a : Symbol) (l r : List Symbol)
    (hq : q<(programWithExits ltRow eqRow gtRow).length)
    (ha : lookup (programWithExits ltRow eqRow gtRow) q a=some (q,2)) :
    step (programWithExits ltRow eqRow gtRow) (cursor q l (a::r))=some (cursor q (a::l) r) := by
  cases r <;> simp [step,cursor,ha,hq,action,right]

private theorem right_replicate (q : Nat) (a : Symbol) (n : Nat) (l r : List Symbol)
    (hq : q<(programWithExits ltRow eqRow gtRow).length)
    (ha : lookup (programWithExits ltRow eqRow gtRow) q a=some (q,2)) :
    Executes (step (programWithExits ltRow eqRow gtRow))
      (cursor q l (List.replicate n a++r)) n
      (cursor q (List.replicate n a++l) r) := by
  induction n generalizing l with
  | zero => simpa using (Executes.refl (step := step (programWithExits ltRow eqRow gtRow)) (cursor q l r))
  | succ n ih =>
    have h := Executes.next (right_step ltRow eqRow gtRow q a l (List.replicate n a++r) hq ha)
      (ih (a::l))
    have hh : List.replicate n a++(a::l)=List.replicate (n+1) a++l := by
      simp [List.replicate_succ',List.append_assoc]
    rw [hh] at h
    simpa [List.replicate_succ] using h

private theorem left_scan (q : Nat) (bits : Word) (l r : List Symbol)
    (hq : q<(programWithExits ltRow eqRow gtRow).length)
    (hrows : ∀ b∈bits, lookup (programWithExits ltRow eqRow gtRow) q (some b)=some (q,1)) :
    Executes (step (programWithExits ltRow eqRow gtRow)) (leftAt q l bits r) bits.length
      (q,l,none,bits.reverse.map some++r) := by
  induction bits generalizing r with
  | nil => exact Executes.refl _
  | cons b bits ih =>
    have hm : step (programWithExits ltRow eqRow gtRow) (leftAt q l (b::bits) r)=
        some (leftAt q l bits (some b::r)) := by
      have hr := hrows b (by simp)
      cases bits <;> simp [step,leftAt,hr,hq,action,left]
    have h := Executes.next hm (ih (some b::r) (fun a ha => hrows a (by simp [ha])))
    simpa [List.reverse_cons,List.map_append,List.append_assoc] using h

/-- Restore a block of zero markers, stopping before executing its left delimiter. -/
private theorem restore_markers (q qb n : Nat) (l r : List Symbol)
    (hq : q<(programWithExits ltRow eqRow gtRow).length)
    (hqb : qb<(programWithExits ltRow eqRow gtRow).length)
    (hw : lookup (programWithExits ltRow eqRow gtRow) q (some false)=some (qb,5))
    (hm : lookup (programWithExits ltRow eqRow gtRow) qb (some true)=some (q,1)) :
    Executes (step (programWithExits ltRow eqRow gtRow))
      (leftAt q l (List.replicate n false) r) (2*n)
      (q,l,none,List.replicate n (some true)++r) := by
  induction n generalizing r with
  | zero => exact Executes.refl _
  | succ n ih =>
    have hs : step (programWithExits ltRow eqRow gtRow)
        (leftAt q l (List.replicate (n+1) false) r)=
        some (qb,List.replicate n (some false)++none::l,some true,r) := by
      simp [List.replicate_succ,leftAt,step,hw,hqb,action,write]
    have ht : step (programWithExits ltRow eqRow gtRow)
        (qb,List.replicate n (some false)++none::l,some true,r)=
        some (leftAt q l (List.replicate n false) (some true::r)) := by
      cases n <;> simp [List.replicate_succ,leftAt,step,hm,hq,action,left]
    have h := Executes.next hs (Executes.next ht (ih (some true::r)))
    have hh : List.replicate n (some true)++(some true::r)=
        List.replicate (n+1) (some true)++r := by
      simp [List.replicate_succ',List.append_assoc]
    rw [hh] at h
    convert h using 1

/-- One complete matching shuttle: marks the `(i + 1)`-st `true` in both
operands and returns to the loop boundary in exactly `4*i + 2*j + 8` steps. -/
theorem shuttle (i j k : Nat) (l r : List Symbol) :
    Executes (step (programWithExits ltRow eqRow gtRow)) (loop i (j+1) (k+1) l r)
      (4*i+2*j+8) (loop (i+1) j k l r) := by
  let revsrc := List.replicate j true++List.replicate (i+1) false
  let sl := revsrc.map some++none::l
  let suffix := List.replicate k (some true)++none::r
  let target := (operand (i+1) k).map some++none::r
  have hrestoreHead : step (programWithExits ltRow eqRow gtRow)
      (backLeft,l,none,revsrc.reverse.map some++none::target)=
      some (loop (i+1) j k l r) := by
    have hh : revsrc.reverse=operand (i+1) j := by
      simp [revsrc,operand,List.reverse_append]
    rw [hh]
    change step (programWithExits ltRow eqRow gtRow)
      (backLeft,l,none,(operand (i+1) j).map some++none::target)=
      some (cursor scan (none::l) ((operand (i+1) j).map some++none::target))
    cases operand (i+1) j <;> rfl
  have hsrc := left_scan ltRow eqRow gtRow backLeft revsrc l (none::target)
    (by norm_num [programWithExits]) (by intro b _; cases b <;> rfl)
  have hcrossLeft : step (programWithExits ltRow eqRow gtRow) (backRight,sl,none,target)=
      some (leftAt backLeft l revsrc (none::target)) := by
    dsimp [sl]
    cases revsrc <;> rfl
  have hreturn := Executes.next hcrossLeft
    (executes_trans hsrc (Executes.next hrestoreHead (Executes.refl _)))
  have hdest := left_scan ltRow eqRow gtRow backRight (List.replicate i false) sl (some false::suffix)
    (by norm_num [programWithExits]) (by
      intro b hb
      have hb' : b=false := (List.mem_replicate.mp hb).2
      subst b
      rfl)
  have hdestEq : (List.replicate i false).reverse.map some++(some false::suffix)=target := by
    simp [target,operand,suffix,List.replicate_succ',List.append_assoc]
  rw [hdestEq] at hdest
  have hback : step (programWithExits ltRow eqRow gtRow)
      (cursor backAdvance (List.replicate i (some false)++none::sl) (some false::suffix))=
      some (leftAt backRight sl (List.replicate i false) (some false::suffix)) := by
    cases i <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate] <;> rfl
  have hwrite : step (programWithExits ltRow eqRow gtRow)
      (cursor outRight (List.replicate i (some false)++none::sl) (some true::suffix))=
      some (cursor backAdvance (List.replicate i (some false)++none::sl) (some false::suffix)) := rfl
  have htarget := right_replicate ltRow eqRow gtRow outRight (some false) i (none::sl) (some true::suffix)
    (by norm_num [programWithExits]) rfl
  have ht := executes_trans htarget (Executes.next hwrite (Executes.next hback
    (executes_trans hdest hreturn)))
  have hcrossRight : step (programWithExits ltRow eqRow gtRow)
      (cursor outLeft sl (none::(List.replicate i (some false)++some true::suffix)))=
      some (cursor outRight (none::sl) (List.replicate i (some false)++some true::suffix)) := by
    cases i <;> rfl
  have hout := right_replicate ltRow eqRow gtRow outLeft (some true) j
    (some false::(List.replicate i (some false)++none::l))
    (none::(List.replicate i (some false)++some true::suffix))
    (by norm_num [programWithExits]) rfl
  have hsl : List.replicate j (some true)++(some false::(List.replicate i (some false)++none::l))=sl := by
    simp [sl,revsrc,List.map_append,List.replicate_succ,List.append_assoc]
  rw [hsl] at hout
  have ho := executes_trans hout (Executes.next hcrossRight ht)
  have hadvance : step (programWithExits ltRow eqRow gtRow)
      (cursor advance (List.replicate i (some false)++none::l)
        (some false::(List.replicate j (some true)++none::(List.replicate i (some false)++some true::suffix))))=
      some (cursor outLeft (some false::(List.replicate i (some false)++none::l))
        (List.replicate j (some true)++none::(List.replicate i (some false)++some true::suffix))) := by
    cases j <;> rfl
  have hmark : step (programWithExits ltRow eqRow gtRow)
      (cursor scan (List.replicate i (some false)++none::l)
        (some true::(List.replicate j (some true)++none::(List.replicate i (some false)++some true::suffix))))=
      some (cursor advance (List.replicate i (some false)++none::l)
        (some false::(List.replicate j (some true)++none::(List.replicate i (some false)++some true::suffix)))) := rfl
  have hscan := right_replicate ltRow eqRow gtRow scan (some false) i (none::l)
    (some true::(List.replicate j (some true)++none::(List.replicate i (some false)++some true::suffix)))
    (by norm_num [programWithExits]) rfl
  have h := executes_trans hscan (Executes.next hmark (Executes.next hadvance ho))
  convert h using 1
  · simp [loop,operand,suffix,List.replicate_succ,List.map_append,List.append_assoc]
  · simp only [revsrc,List.length_append,List.length_replicate]
    omega

/-- Reparameterized `shuttle` expressed in terms of original operand lengths
`a`, `b` and match index `i` (cost `2*a + 2*i + 6`), requiring `i < a` and `i < b`. -/
theorem shuttle_at (a b i : Nat) (l r : List Symbol) (ha : i<a) (hb : i<b) :
    Executes (step (programWithExits ltRow eqRow gtRow)) (loop i (a-i) (b-i) l r)
      (2*a+2*i+6) (loop (i+1) (a-(i+1)) (b-(i+1)) l r) := by
  convert shuttle ltRow eqRow gtRow i (a-i-1) (b-i-1) l r using 1
  · congr 1 <;> omega
  · omega

/-- The initial entry step plus the first `i` matching shuttles reach
`loop i (a - i) (b - i)` in `1 + 2*a*i + i*i + 5*i` transitions whenever `i ≤ a` and `i ≤ b`. -/
theorem arrives (i a b : Nat) (l r : List Symbol) (ha : i≤a) (hb : i≤b) :
    Executes (step (programWithExits ltRow eqRow gtRow)) (initial a b l r)
      (1+2*a*i+i*i+5*i) (loop i (a-i) (b-i) l r) := by
  induction i with
  | zero =>
    have he : step (programWithExits ltRow eqRow gtRow) (initial a b l r)=
        some (loop 0 a b l r) := by
      simp only [initial,loop,operand,List.replicate_zero,List.nil_append,List.map_replicate]
      cases a <;> rfl
    simpa using Executes.next he (Executes.refl _)
  | succ i ih =>
    have h := executes_trans (ih (by omega) (by omega))
      (shuttle_at ltRow eqRow gtRow a b i l r (by omega) (by omega))
    convert h using 1
    ring

/-- Left-operand exhaustion (`j = 0`): inspects the first cell after the `i`
right-operand markers to choose `equal` (`k = 0`) or `less` (`k > 0`), restores
all `2*i` markers, and exits in `6*i + 4` steps without scanning past the first
unmatched right-operand cell. -/
theorem left_ended (i k : Nat) (l r : List Symbol) :
    Executes (step (programWithExits ltRow eqRow gtRow)) (loop i 0 k l r)
      (6*i+4) (final i (i+k) l r) := by
  let qr := if k=0 then eqRight else ltRight
  let qrb := if k=0 then eqRightBack else ltRightBack
  let ql := if k=0 then eqLeft else ltLeft
  let qlb := if k=0 then eqLeftBack else ltLeftBack
  let qe := if k=0 then equal else less
  let sl := List.replicate i (some false)++none::l
  let suffix := List.replicate k (some true)++none::r
  let fullRight := List.replicate (i+k) (some true)++none::r
  have hqr : qr<(programWithExits ltRow eqRow gtRow).length := by
    dsimp [qr]; split <;> norm_num [programWithExits]
  have hqrb : qrb<(programWithExits ltRow eqRow gtRow).length := by
    dsimp [qrb]; split <;> norm_num [programWithExits]
  have hql : ql<(programWithExits ltRow eqRow gtRow).length := by
    dsimp [ql]; split <;> norm_num [programWithExits]
  have hqlb : qlb<(programWithExits ltRow eqRow gtRow).length := by
    dsimp [qlb]; split <;> norm_num [programWithExits]
  have hwqr : lookup (programWithExits ltRow eqRow gtRow) qr (some false)=some (qrb,5) := by
    dsimp [qr,qrb]; split <;> rfl
  have hmqr : lookup (programWithExits ltRow eqRow gtRow) qrb (some true)=some (qr,1) := by
    dsimp [qr,qrb]; split <;> rfl
  have hwql : lookup (programWithExits ltRow eqRow gtRow) ql (some false)=some (qlb,5) := by
    dsimp [ql,qlb]; split <;> rfl
  have hmql : lookup (programWithExits ltRow eqRow gtRow) qlb (some true)=some (ql,1) := by
    dsimp [ql,qlb]; split <;> rfl
  have hr := restore_markers ltRow eqRow gtRow qr qrb i sl suffix hqr hqrb hwqr hmqr
  have heq : List.replicate i (some true)++suffix=fullRight := by
    dsimp [suffix,fullRight]
    rw [List.replicate_add,List.append_assoc]
  rw [heq] at hr
  have hc : step (programWithExits ltRow eqRow gtRow) (qr,sl,none,fullRight)=
      some (leftAt ql l (List.replicate i false) (none::fullRight)) := by
    cases k <;> cases i <;> simp only [List.replicate_succ,leftAt,List.map_replicate] <;> rfl
  have hl := restore_markers ltRow eqRow gtRow ql qlb i l (none::fullRight) hql hqlb hwql hmql
  have hf : step (programWithExits ltRow eqRow gtRow)
      (ql,l,none,List.replicate i (some true)++none::fullRight)=
      some (qe,l,none,List.replicate i (some true)++none::fullRight) := by
    cases k <;> rfl
  have ht := executes_trans hr (Executes.next hc (executes_trans hl (Executes.next hf (Executes.refl _))))
  have hd : step (programWithExits ltRow eqRow gtRow)
      (cursor leftEnd (List.replicate i (some false)++none::sl) suffix)=
      some (leftAt qr sl (List.replicate i false) suffix) := by
    cases k <;> cases i <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate] <;> rfl
  have hs := right_replicate ltRow eqRow gtRow leftEnd (some false) i (none::sl) suffix
    (by norm_num [programWithExits]) rfl
  have hcross : step (programWithExits ltRow eqRow gtRow)
      (cursor scan sl (none::(List.replicate i (some false)++suffix)))=
      some (cursor leftEnd (none::sl) (List.replicate i (some false)++suffix)) := by
    cases i <;> cases k <;> rfl
  have hscan := right_replicate ltRow eqRow gtRow scan (some false) i (none::l)
    (none::(List.replicate i (some false)++suffix))
    (by norm_num [programWithExits]) rfl
  have h := executes_trans hscan (Executes.next hcross
    (executes_trans hs (Executes.next hd ht)))
  convert h using 1
  · simp [loop,operand,suffix,List.map_append,List.append_assoc]
  · omega
  · have he : exit i (i+k)=qe := by
      dsimp [exit,qe]
      split_ifs <;> omega
    simp [final,initial,he,fullRight]

private theorem left_prefix (q : Nat) (b : Bool) (n : Nat) (bits : Word) (l r : List Symbol)
    (hq : q<(programWithExits ltRow eqRow gtRow).length)
    (ha : lookup (programWithExits ltRow eqRow gtRow) q (some b)=some (q,1)) :
    Executes (step (programWithExits ltRow eqRow gtRow))
      (leftAt q l (List.replicate n b++bits) r) n
      (leftAt q l bits (List.replicate n (some b)++r)) := by
  induction n generalizing r with
  | zero => exact Executes.refl _
  | succ n ih =>
    have hs : step (programWithExits ltRow eqRow gtRow)
        (leftAt q l (List.replicate (n+1) b++bits) r)=
        some (leftAt q l (List.replicate n b++bits) (some b::r)) := by
      simp only [List.replicate_succ,List.cons_append]
      cases List.replicate n b++bits <;> simp [leftAt,step,ha,hq,action,left]
    have h := Executes.next hs (ih (some b::r))
    have he : List.replicate n (some b)++some b::r=List.replicate (n+1) (some b)++r := by
      simp [List.replicate_succ',List.append_assoc]
    simpa [he] using h

/-- Right-operand exhaustion (`k = 0`, `j + 1 > 0`): marks one more left cell,
hits the right operand's trailing blank, restores `i` right markers and `i + 1`
left markers while skipping the `j` unmarked left ones, and exits at `greater`
in `6*i + 2*j + 8` steps. -/
theorem right_ended (i j : Nat) (l r : List Symbol) :
    Executes (step (programWithExits ltRow eqRow gtRow)) (loop i (j+1) 0 l r)
      (6*i+2*j+8) (final (i+j+1) i l r) := by
  let revsrc := List.replicate j true++List.replicate (i+1) false
  let sl := revsrc.map some++none::l
  let fullRight := List.replicate i (some true)++none::r
  have hskip := left_prefix ltRow eqRow gtRow gtLeft true j (List.replicate (i+1) false)
    l (none::fullRight) (by norm_num [programWithExits]) rfl
  have hrestore := restore_markers ltRow eqRow gtRow gtLeft gtLeftBack (i+1) l
    (List.replicate j (some true)++none::fullRight)
    (by norm_num [programWithExits]) (by norm_num [programWithExits]) rfl rfl
  have hlf : List.replicate (i+1) (some true)++(List.replicate j (some true)++none::fullRight)=
      List.replicate (i+j+1) (some true)++none::fullRight := by
    rw [←List.append_assoc,←List.replicate_add]
    congr 2
    omega
  rw [hlf] at hrestore
  have hf : step (programWithExits ltRow eqRow gtRow)
      (gtLeft,l,none,List.replicate (i+j+1) (some true)++none::fullRight)=
      some (greater,l,none,List.replicate (i+j+1) (some true)++none::fullRight) := rfl
  have hl := executes_trans hskip (executes_trans hrestore (Executes.next hf (Executes.refl _)))
  have hc : step (programWithExits ltRow eqRow gtRow) (gtRight,sl,none,fullRight)=
      some (leftAt gtLeft l revsrc (none::fullRight)) := by
    cases j <;> rfl
  have hr := restore_markers ltRow eqRow gtRow gtRight gtRightBack i sl (none::r)
    (by norm_num [programWithExits]) (by norm_num [programWithExits]) rfl rfl
  have hd : step (programWithExits ltRow eqRow gtRow)
      (cursor outRight (List.replicate i (some false)++none::sl) (none::r))=
      some (leftAt gtRight sl (List.replicate i false) (none::r)) := by
    cases i <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate] <;> rfl
  have hright := right_replicate ltRow eqRow gtRow outRight (some false) i (none::sl) (none::r)
    (by norm_num [programWithExits]) rfl
  have ht := executes_trans hright (Executes.next hd (executes_trans hr (Executes.next hc hl)))
  have hcross : step (programWithExits ltRow eqRow gtRow)
      (cursor outLeft sl (none::(List.replicate i (some false)++none::r)))=
      some (cursor outRight (none::sl) (List.replicate i (some false)++none::r)) := by
    cases i <;> rfl
  have hout := right_replicate ltRow eqRow gtRow outLeft (some true) j
    (some false::(List.replicate i (some false)++none::l))
    (none::(List.replicate i (some false)++none::r))
    (by norm_num [programWithExits]) rfl
  have hsl : List.replicate j (some true)++(some false::(List.replicate i (some false)++none::l))=sl := by
    simp [sl,revsrc,List.map_append,List.replicate_succ,List.append_assoc]
  rw [hsl] at hout
  have ha : step (programWithExits ltRow eqRow gtRow)
      (cursor advance (List.replicate i (some false)++none::l)
        (some false::(List.replicate j (some true)++none::(List.replicate i (some false)++none::r))))=
      some (cursor outLeft (some false::(List.replicate i (some false)++none::l))
        (List.replicate j (some true)++none::(List.replicate i (some false)++none::r))) := by
    cases j <;> rfl
  have hm : step (programWithExits ltRow eqRow gtRow)
      (cursor scan (List.replicate i (some false)++none::l)
        (some true::(List.replicate j (some true)++none::(List.replicate i (some false)++none::r))))=
      some (cursor advance (List.replicate i (some false)++none::l)
        (some false::(List.replicate j (some true)++none::(List.replicate i (some false)++none::r)))) := rfl
  have hs := right_replicate ltRow eqRow gtRow scan (some false) i (none::l)
    (some true::(List.replicate j (some true)++none::(List.replicate i (some false)++none::r)))
    (by norm_num [programWithExits]) rfl
  have h := executes_trans hs (Executes.next hm (Executes.next ha
    (executes_trans hout (Executes.next hcross ht))))
  convert h using 1
  · simp [loop,operand,List.replicate_succ,List.map_append,List.append_assoc]
  · omega
  · have he : exit (i+j+1) i=greater := by
      simp [exit,show ¬i+j+1<i by omega,show ¬i+j+1=i by omega]
    simp [final,initial,he,fullRight]

/-- Exact remaining transition count from `loop i j k` through restoration and
exit, splitting on whether the left (`j ≤ k`) or right (`j > k`) operand runs out first. -/
def remainingCost (i j k : Nat) : Nat :=
  if j≤k then 4*i*j+3*j*j+11*j+6*i+4
  else 4*i*k+2*j*k+k*k+9*k+6*i+2*j+6

/-- Inductive comparison theorem from the matched-prefix invariant `loop i j k`
to `final (i + j) (i + k)` in `remainingCost i j k` steps. -/
theorem compares_from_loop (j i k : Nat) (l r : List Symbol) :
    Executes (step (programWithExits ltRow eqRow gtRow)) (loop i j k l r)
      (remainingCost i j k) (final (i+j) (i+k) l r) := by
  induction j generalizing i k with
  | zero => simpa [remainingCost] using left_ended ltRow eqRow gtRow i k l r
  | succ j ih =>
    cases k with
    | zero => simpa [remainingCost,Nat.mul_add,Nat.add_assoc] using right_ended ltRow eqRow gtRow i j l r
    | succ k =>
      have h := executes_trans (shuttle ltRow eqRow gtRow i j k l r) (ih (i+1) k)
      convert h using 1
      · dsimp [remainingCost]
        by_cases hj : j≤k
        · simp only [Nat.add_le_add_iff_right,hj,↓reduceIte]
          ring
        · simp only [Nat.add_le_add_iff_right,hj,↓reduceIte]
          ring
      · congr 1 <;> omega

/-- Exact total transition count of the full comparator on operands `a` and `b`. -/
def cost (a b : Nat) : Nat :=
  if a≤b then 3*a*a+11*a+5 else 2*a*b+b*b+2*a+9*b+7

/-- End-to-end restoring comparison: both unary fields, all delimiters,
arbitrary exterior frames `l`, `r`, and head position are restored identically,
and the three-way outcome is encoded solely in the exit state `exit a b`. -/
theorem compares (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExits ltRow eqRow gtRow)) (initial a b l r)
      (cost a b) (final a b l r) := by
  have he : step (programWithExits ltRow eqRow gtRow) (initial a b l r)=
      some (loop 0 a b l r) := by
    simp only [initial,loop,operand,List.replicate_zero,List.nil_append,List.map_replicate]
    cases a <;> rfl
  have h := Executes.next he (compares_from_loop ltRow eqRow gtRow a 0 b l r)
  convert h using 1
  · dsimp [cost,remainingCost]
    split_ifs <;> ring
  · simp

/-- Full tape restoration holds as literal equality of the raw `TapeData`. -/
@[simp] theorem final_tape (a b : Nat) (l r : List Symbol) :
    (final a b l r).2=(initial a b l r).2 := rfl

/-- The standalone comparator halts upon reaching `final a b l r`. -/
@[simp] theorem final_halts (a b : Nat) (l r : List Symbol) :
    step program (final a b l r)=none := by
  unfold final exit
  split_ifs <;> rfl

/-- Because the head rests on the leading blank at exit, `haltOutput` is `none`
(the comparison outcome is communicated by control state, not a Boolean head). -/
@[simp] theorem final_output (a b : Nat) (l r : List Symbol) :
    haltOutput program (final a b l r)=none := by
  unfold final exit
  split_ifs <;> rfl

/-- Exact `boundedRun` configuration and transition count `cost a b` for the
standalone comparator whenever `cost a b ≤ fuel`. -/
theorem exact_runtime (a b fuel : Nat) (l r : List Symbol) (hf : cost a b≤fuel) :
    boundedRun program fuel (initial a b l r)=(final a b l r,cost a b) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (compares haltRow haltRow haltRow a b l r)
    (final_halts a b l r) fuel hf

/-- Count-preserving Mathlib `TM0` execution with arbitrary caller-owned exits;
execution stops on arrival at `exit a b`, before any caller exit instruction runs. -/
theorem actual_moves_with_exits (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (programWithExits ltRow eqRow gtRow)))
      (toConfig (initial a b l r)) (cost a b) (toConfig (final a b l r)) :=
  executes_toTM0 _ (compares ltRow eqRow gtRow a b l r)

/-- Count-preserving bridge to Mathlib's ordinary three-symbol `TM0` machine for
the standalone comparator `program`. -/
theorem actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program)) (toConfig (initial a b l r))
      (cost a b) (toConfig (final a b l r)) :=
  executes_toTM0 program (compares haltRow haltRow haltRow a b l r)

/-- Uniform quadratic upper bound `cost a b ≤ 4*(a + b + 2)^2`. -/
theorem quadratic_bound (a b : Nat) : cost a b≤4*(a+b+2)^2 := by
  unfold cost
  split_ifs <;> nlinarith [Nat.zero_le (a*b),Nat.zero_le (a*a),Nat.zero_le (b*b)]

/-- Natural-number code of `program` in the `BinaryMachine` enumeration. -/
def code : Nat := Encodable.encode program

/-- Decoding `code` recovers `program` identically. -/
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

/-- Exact Mathlib `TM0` execution theorem for the decoded program `decodeProgram code`. -/
theorem code_actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code))) (toConfig (initial a b l r))
      (cost a b) (toConfig (final a b l r)) := by
  simpa using actual_moves a b l r

end PNP.BinaryUnaryCompare
