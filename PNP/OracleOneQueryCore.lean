import PNP.OneQueryCandidate
import PNP.BinaryMovingPacketFuelCore

/-! Counted ordinary two-tape traces. Quiet traces contain no oracle query,
so they can be prefixed to an arbitrary later transcript without adding entries. -/
namespace PNP.OracleOneQueryCore
open PNP.BinaryMachine (Word)
open PNP.OracleTapeMachine PNP.ClockedSearch
open PNP.BinaryCounter (executes_trans)

def quietStep (p : Program) (c : Config) : Option Config :=
  match machine p c with | .step d => some d | _ => none
abbrev Quiet (p : Program) := Executes (quietStep p)

 theorem quiet_eq {p : Program} {c d : Config} (h : machine p c=.step d) : quietStep p c=some d := by
  simp [quietStep,h]

 theorem quiet_executes (p : Program) (A : Word→Bool) {c d : Config} {t : Nat} (h : Quiet p c t d) :
    Executes (PNP.OracleFuel.transition (machine p) A) c t d := by
  induction h with
  | refl c => exact Executes.refl _
  | @next c c' d t hs h ih =>
    have hm : machine p c=.step c' := by
      unfold quietStep at hs
      cases hm : machine p c <;> simp_all
    exact Executes.next (by simp [PNP.OracleFuel.transition,hm]) ih

 theorem transcript_suffix (p : Program) (A : Word→Bool) {c d : Config} {t : Nat}
    (h : Quiet p c t d) (u : Nat) : transcript p A (t+u) c=transcript p A u d := by
  induction h with
  | refl c => simp only [Nat.zero_add]
  | @next c c' d t hs h ih =>
    have hm : machine p c=.step c' := by
      unfold quietStep at hs
      cases hm : machine p c <;> simp_all
    rw [show t+1+u=(t+u)+1 by omega,transcript,hm]
    exact ih

 theorem ordinary_step (p : Program) (q next op : Nat) (w v w' v' : Tape)
    (hl : lookup p (q,w,v)=some (next,next,op)) (hr : next<p.length)
    (hz : op≠0) (hq : op≠11) (ha : ordinary op (w,v)=some (w',v')) :
    quietStep p (q,w,v)=some (next,w',v') := by
  apply quiet_eq
  simp only [machine,hl,hz,hq,hr,↓reduceIte,ha]

 def wc (q : Nat) (L R : List Symbol) (Q : Tape) : Config :=
  (q,(L,R.head?.getD none,R.tail),Q)
 def qc (q : Nat) (W : Tape) (L R : List Symbol) : Config :=
  (q,W,(L,R.head?.getD none,R.tail))

 theorem scan_work_right (p : Program) (q : Nat) (xs L R : List Symbol) (Q : Tape)
    (hr : q<p.length) (hl : ∀ a∈xs,lookup p (q,(L,a,R),Q)=some (q,q,2))
    (hu : ∀ l a r,lookup p (q,(l,a,r),Q)=lookup p (q,(L,a,R),Q)) :
    Quiet p (wc q L (xs++R) Q) xs.length (wc q (xs.reverse++L) R Q) := by
  induction xs generalizing L with
  | nil => exact Executes.refl _
  | cons a xs ih =>
    have h₁ : quietStep p (wc q L ((a::xs)++R) Q)=some (wc q (a::L) (xs++R) Q) := by
      apply ordinary_step p q q 2 _ _ _ _ _ hr (by decide) (by decide) rfl
      rw [hu]; exact hl a (by simp)
    have h₂ := ih (a::L) (by intro b hb; rw [hu]; exact hl b (by simp [hb])) (by
      intro l b r
      rw [hu l b r,hu (a::L) b R])
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using
      Executes.next h₁ h₂

/-- A fixed charged block processes one work bit and advances one work cell.
Repeating it appends the corresponding physical query words in order. -/
 theorem process_word (p : Program) (q cost : Nat) (f : Bool→Word)
    (xs : Word) (L R QL : List Symbol)
    (body : ∀ b l r v,
      Quiet p (q,(l,some b,r),(v,none,[])) cost
        (q,PNP.BinaryMachine.right (l,some b,r),((f b).map some |>.reverse |>.append v,none,[]))) :
    Quiet p (wc q L (xs.map some++R) (QL,none,[])) (cost*xs.length)
      (wc q ((xs.map some).reverse++L) R (((xs.flatMap f).map some).reverse++QL,none,[])) := by
  induction xs generalizing L QL with
  | nil => exact Executes.refl _
  | cons b xs ih =>
    have h₁ := body b L (xs.map some++R) QL
    have h₂ := ih (some b::L) (((f b).map some).reverse++QL)
    have h := executes_trans h₁ h₂
    simpa only [wc,PNP.BinaryMachine.right,List.map_cons,List.cons_append,List.length_cons,
      List.reverse_cons,List.append_assoc,List.singleton_append,List.flatMap_cons,List.map_append,
      List.reverse_append,List.head?_cons,Option.getD_some,List.tail_cons,List.nil_append,
      Nat.mul_add,Nat.mul_one,Nat.add_comm] using h

 theorem work_left_step (p : Program) (q next : Nat) (L R : List Symbol) (s : Symbol) (Q : Tape)
    (hl : lookup p (q,(L,s,R),Q)=some (next,next,1)) (hr : next<p.length) :
    quietStep p (q,(L,s,R),Q)=some (next,PNP.BinaryMachine.left (L,s,R),Q) :=
  ordinary_step p q next 1 _ _ _ _ hl hr (by decide) (by decide) rfl
 theorem work_right_step (p : Program) (q next : Nat) (L R : List Symbol) (s : Symbol) (Q : Tape)
    (hl : lookup p (q,(L,s,R),Q)=some (next,next,2)) (hr : next<p.length) :
    quietStep p (q,(L,s,R),Q)=some (next,PNP.BinaryMachine.right (L,s,R),Q) :=
  ordinary_step p q next 2 _ _ _ _ hl hr (by decide) (by decide) rfl
 theorem query_left_step (p : Program) (q next : Nat) (W : Tape) (L R : List Symbol) (s : Symbol)
    (hl : lookup p (q,W,(L,s,R))=some (next,next,6)) (hr : next<p.length) :
    quietStep p (q,W,(L,s,R))=some (next,W,PNP.BinaryMachine.left (L,s,R)) :=
  ordinary_step p q next 6 _ _ _ _ hl hr (by decide) (by decide) rfl
 theorem query_right_step (p : Program) (q next : Nat) (W : Tape) (L R : List Symbol) (s : Symbol)
    (hl : lookup p (q,W,(L,s,R))=some (next,next,7)) (hr : next<p.length) :
    quietStep p (q,W,(L,s,R))=some (next,W,PNP.BinaryMachine.right (L,s,R)) :=
  ordinary_step p q next 7 _ _ _ _ hl hr (by decide) (by decide) rfl

 theorem query_write_step (p : Program) (q next : Nat) (b : Bool) (W : Tape) (L R : List Symbol) (s : Symbol)
    (hl : lookup p (q,W,(L,s,R))=some (next,next,if b then 10 else 9)) (hr : next<p.length) :
    quietStep p (q,W,(L,s,R))=some (next,W,(L,some b,R)) := by
  cases b <;> exact ordinary_step p q next _ _ _ _ _ hl hr (by decide) (by decide) rfl

/-- An abstract label chain here is merely a family of actual table lookup
identities. Each output bit requires one physical write and one right move. -/
 theorem emit_word (p : Program) (wr mv : Nat→Nat) (out : Nat) (xs : Word) (W : Tape) (L : List Symbol)
    (hw : ∀ i<xs.length,∀ b r,lookup p (wr i,W,(b,none,r))=
      some (mv i,mv i,if xs[i]?.getD false then 10 else 9))
    (hm : ∀ i<xs.length,∀ l s r,lookup p (mv i,W,(l,s,r))=
      some ((if i+1=xs.length then out else wr (i+1)),(if i+1=xs.length then out else wr (i+1)),7))
    (hrw : ∀ i<xs.length,wr i<p.length) (hrm : ∀ i<xs.length,mv i<p.length) (hro : out<p.length) :
    Quiet p ((if xs=[] then out else wr 0),W,(L,none,[])) (2*xs.length)
      (out,W,((xs.map some).reverse++L,none,[])) := by
  induction xs generalizing wr mv L with
  | nil => exact Executes.refl _
  | cons b xs ih =>
    let next := if xs=[] then out else wr 1
    have hn : next<p.length := by
      dsimp [next]
      split_ifs with h
      · exact hro
      · exact hrw 1 (by cases xs <;> simp_all)
    have h₁ := query_write_step p (wr 0) (mv 0) b W L [] none
      (by simpa using hw 0 (by simp) L []) (hrm 0 (by simp))
    have h₂ := query_right_step p (mv 0) next W L [] (some b) (by
      have h := hm 0 (by simp) L (some b) []
      simpa [next,List.length_eq_zero_iff] using h) hn
    have hi := ih (fun i => wr (i+1)) (fun i => mv (i+1)) (some b::L)
      (by intro i hi l r; simpa using hw (i+1) (by simpa using Nat.succ_lt_succ hi) l r)
      (by intro i hi l s r; simpa [Nat.add_assoc] using hm (i+1) (by simpa using Nat.succ_lt_succ hi) l s r)
      (by intro i hi; exact hrw (i+1) (by simpa using Nat.succ_lt_succ hi))
      (by intro i hi; exact hrm (i+1) (by simpa using Nat.succ_lt_succ hi))
    have h := Executes.next h₁ (Executes.next h₂ hi)
    convert h using 1 <;> simp [List.reverse_cons,List.append_assoc]

end PNP.OracleOneQueryCore
