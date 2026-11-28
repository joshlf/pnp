import PNP.BinaryCounter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A restoring three-way comparison of adjacent blank-delimited unary fields.
The finite table is independently reconstructed from the proposed algorithm and
transition counts; its identity with the inaccessible candidate attachment is
not assumed. No destination or scratch cells are allocated. -/
namespace PNP.BinaryUnaryCompare
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 4000000

abbrev enter : Nat := 0
abbrev scan : Nat := 1
abbrev advance : Nat := 2
abbrev outLeft : Nat := 3
abbrev outRight : Nat := 4
abbrev backAdvance : Nat := 5
abbrev backRight : Nat := 6
abbrev backLeft : Nat := 7
abbrev leftEnd : Nat := 8
abbrev ltRight : Nat := 9
abbrev ltRightBack : Nat := 10
abbrev ltLeft : Nat := 11
abbrev ltLeftBack : Nat := 12
abbrev eqRight : Nat := 13
abbrev eqRightBack : Nat := 14
abbrev eqLeft : Nat := 15
abbrev eqLeftBack : Nat := 16
abbrev gtRight : Nat := 17
abbrev gtRightBack : Nat := 18
abbrev gtLeft : Nat := 19
abbrev gtLeftBack : Nat := 20
abbrev less : Nat := 21
abbrev equal : Nat := 22
abbrev greater : Nat := 23

/-- Rows are ordered blank/zero/one. The caller-owned exit rows are not executed. -/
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

def haltRow : List BinaryMachine.Instruction := [(0,0),(0,0),(0,0)]
def program : Program := programWithExits haltRow haltRow haltRow

def cursor (q : Nat) (l suffix : List Symbol) : Config :=
  (q,l,suffix.head?.getD none,suffix.tail)

def leftAt (q : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) : Config :=
  match bits with
  | [] => (q,l,none,r)
  | b::bs => (q,bs.map some++none::l,some b,r)

def operand (i j : Nat) : Word := List.replicate i false++List.replicate j true

def loop (i j k : Nat) (l r : List Symbol) : Config :=
  cursor scan (none::l) ((operand i j).map some++none::((operand i k).map some++none::r))

def initial (a b : Nat) (l r : List Symbol) : Config :=
  (enter,l,none,List.replicate a (some true)++none::(List.replicate b (some true)++none::r))

def exit (a b : Nat) : Nat := if a<b then less else if a=b then equal else greater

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

/-- One complete successful matching shuttle. -/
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

/-- Successful matching cost in terms of the original left length and match index. -/
theorem shuttle_at (a b i : Nat) (l r : List Symbol) (ha : i<a) (hb : i<b) :
    Executes (step (programWithExits ltRow eqRow gtRow)) (loop i (a-i) (b-i) l r)
      (2*a+2*i+6) (loop (i+1) (a-(i+1)) (b-(i+1)) l r) := by
  convert shuttle ltRow eqRow gtRow i (a-i-1) (b-i-1) l r using 1
  · congr 1 <;> omega
  · omega

/-- The first i successful matches, including the initial entry move, establish
exactly the matched-prefix loop invariant at the stated transition count. -/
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

/-- Left exhaustion restores both operands. The right unmatched suffix is never
changed or scanned beyond its first cell. -/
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

/-- Right exhaustion includes the additional left marker created by this final
attempt, so i+1 left markers and i right markers are restored. -/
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

/-- Exact remaining cost, including restoration but excluding the initial move. -/
def remainingCost (i j k : Nat) : Nat :=
  if j≤k then 4*i*j+3*j*j+11*j+6*i+4
  else 4*i*k+2*j*k+k*k+9*k+6*i+2*j+6

/-- Comparison from the matched-prefix invariant. -/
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

/-- Exact transition count of the full comparator. -/
def cost (a b : Nat) : Nat :=
  if a≤b then 3*a*a+11*a+5 else 2*a*b+b*b+2*a+9*b+7

/-- Both entire unary fields, all delimiters, arbitrary exterior frames, and
head position are restored. The comparison result is solely the exit label. -/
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

/-- Full tape restoration is literal equality of raw finite tape data. -/
@[simp] theorem final_tape (a b : Nat) (l r : List Symbol) :
    (final a b l r).2=(initial a b l r).2 := rfl

@[simp] theorem final_halts (a b : Nat) (l r : List Symbol) :
    step program (final a b l r)=none := by
  unfold final exit
  split_ifs <;> rfl

/-- Exits have a blank head, so no Boolean result is being claimed. -/
@[simp] theorem final_output (a b : Nat) (l r : List Symbol) :
    haltOutput program (final a b l r)=none := by
  unfold final exit
  split_ifs <;> rfl

/-- The bounded evaluator reports the same exact physical transition count. -/
theorem exact_runtime (a b fuel : Nat) (l r : List Symbol) (hf : cost a b≤fuel) :
    boundedRun program fuel (initial a b l r)=(final a b l r,cost a b) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (compares haltRow haltRow haltRow a b l r)
    (final_halts a b l r) fuel hf

/-- The same physical theorem with arbitrary caller-owned exits; execution stops
on arrival at the exit, before any caller instruction can run. -/
theorem actual_moves_with_exits (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (programWithExits ltRow eqRow gtRow)))
      (toConfig (initial a b l r)) (cost a b) (toConfig (final a b l r)) :=
  executes_toTM0 _ (compares ltRow eqRow gtRow a b l r)

/-- Count-preserving bridge to the ordinary three-symbol Mathlib machine. -/
theorem actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program)) (toConfig (initial a b l r))
      (cost a b) (toConfig (final a b l r)) :=
  executes_toTM0 program (compares haltRow haltRow haltRow a b l r)

/-- A uniform quadratic physical runtime bound. -/
theorem quadratic_bound (a b : Nat) : cost a b≤4*(a+b+2)^2 := by
  unfold cost
  split_ifs <;> nlinarith [Nat.zero_le (a*b),Nat.zero_le (a*a),Nat.zero_le (b*b)]

/-- This concrete comparator occurs in the unchanged numerical enumeration. -/
def code : Nat := Encodable.encode program
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

theorem code_actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code))) (toConfig (initial a b l r))
      (cost a b) (toConfig (final a b l r)) := by
  simpa using actual_moves a b l r

end PNP.BinaryUnaryCompare
