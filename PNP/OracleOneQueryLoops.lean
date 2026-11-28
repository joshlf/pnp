import PNP.OracleOneQueryScans

namespace PNP.OracleOneQueryLoops
open PNP.BinaryMachine (Word)
open PNP.OracleTapeMachine PNP.ClockedSearch
open PNP.OracleOneQueryCore
open PNP.BinaryCounter (executes_trans)

 theorem write_advance (p : Program) (q qr wr : Nat) (b z : Bool)
    (L R V : List Symbol)
    (h₁ : lookup p (q,(L,some b,R),(V,none,[]))=some (qr,qr,if z then 10 else 9))
    (h₂ : lookup p (qr,(L,some b,R),(V,some z,[]))=some (wr,wr,7))
    (h₃ : lookup p (wr,(L,some b,R),(some z::V,none,[]))=some (q,q,2))
    (hrq : q<p.length) (hrqr : qr<p.length) (hrwr : wr<p.length) :
    Quiet p (q,(L,some b,R),(V,none,[])) 3
      (q,PNP.BinaryMachine.right (L,some b,R),(some z::V,none,[])) := by
  exact Executes.next (query_write_step p q qr z _ _ _ _ h₁ hrqr)
    (Executes.next (query_right_step p qr wr _ _ _ _ h₂ hrwr)
      (Executes.next (work_right_step p wr q _ _ _ _ h₃ hrq) (Executes.refl _)))

 theorem process_one_bit (p : Program) (q qr wr : Nat) (f : Bool→Bool)
    (xs : Word) (L R V : List Symbol)
    (h₁ : ∀ b l r v,lookup p (q,(l,some b,r),(v,none,[]))=
      some (qr,qr,if f b then 10 else 9))
    (h₂ : ∀ b l r v,lookup p (qr,(l,some b,r),(v,some (f b),[]))=some (wr,wr,7))
    (h₃ : ∀ b l r v,lookup p (wr,(l,some b,r),(some (f b)::v,none,[]))=some (q,q,2))
    (hrq : q<p.length) (hrqr : qr<p.length) (hrwr : wr<p.length) :
    Quiet p (wc q L (xs.map some++R) (V,none,[])) (3*xs.length)
      (wc q ((xs.map some).reverse++L) R (((xs.map f).map some).reverse++V,none,[])) := by
  have h := process_word p q 3 (fun b => [f b]) xs L R V (by
    intro b l r v
    simpa using write_advance p q qr wr b (f b) l r v
      (h₁ b l r v) (h₂ b l r v) (h₃ b l r v) hrq hrqr hrwr)
  have hf : xs.flatMap (fun b => [f b])=xs.map f := by
    clear h
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [ih]
  simpa only [hf] using h

 theorem emit_advance (p : Program) (q : Nat) (wr mv : Nat→Nat) (last : Nat)
    (a : Nat) (ha : 0<a) (hwr : wr 0=q) (b : Bool) (L R V : List Symbol)
    (hw : ∀ i<a,∀ l r,lookup p (wr i,(L,some b,R),(l,none,r))=some (mv i,mv i,10))
    (hm : ∀ i<a,∀ l s r,lookup p (mv i,(L,some b,R),(l,s,r))=
      some ((if i+1=a then last else wr (i+1)),(if i+1=a then last else wr (i+1)),7))
    (hrw : ∀ i<a,wr i<p.length) (hrm : ∀ i<a,mv i<p.length) (hrl : last<p.length)
    (hlt : lookup p (last,(L,some b,R),((List.replicate a (some true)).reverse++V,none,[]))=
      some (q,q,2)) :
    Quiet p (q,(L,some b,R),(V,none,[])) (2*a+1)
      (q,PNP.BinaryMachine.right (L,some b,R),((List.replicate a (some true)).reverse++V,none,[])) := by
  have he := emit_word p wr mv last (List.replicate a true) (L,some b,R) V
    (by
      intro i hi l r
      have hi' : i<a := by simpa using hi
      simpa [List.getElem?_replicate_of_lt hi'] using hw i hi' l r)
    (by simpa using hm) (by simpa using hrw) (by simpa using hrm) hrl
  have he' : Quiet p (q,(L,some b,R),(V,none,[])) (2*a)
      (last,(L,some b,R),((List.replicate a (some true)).reverse++V,none,[])) := by
    simpa [List.replicate_eq_nil_iff,show a≠0 by omega,hwr] using he
  have hs := work_right_step p last q L R (some b) _ hlt (by simpa [hwr] using hrw 0 ha)
  simpa using executes_trans he' (Executes.next hs (Executes.refl _))

 theorem end_zero (p : Program) (q mv out : Nat) (W : Tape) (V : List Symbol)
    (hw : lookup p (q,W,(V,none,[]))=some (mv,mv,9))
    (hm : lookup p (mv,W,(V,some false,[]))=some (out,out,7))
    (hrm : mv<p.length) (hro : out<p.length) :
    Quiet p (q,W,(V,none,[])) 2 (out,W,(some false::V,none,[])) :=
  Executes.next (query_write_step p q mv false W V [] none hw hrm)
    (Executes.next (query_right_step p mv out W V [] (some false) hm hro) (Executes.refl _))


 theorem flatMap_replicate (xs : Word) (a : Nat) :
    xs.flatMap (fun _ => List.replicate a true)=List.replicate (a*xs.length) true := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    simp only [List.flatMap_cons,ih,List.length_cons,Nat.mul_add,Nat.mul_one,
      List.replicate_add,Nat.add_comm]

 theorem process_repeated (p : Program) (q a : Nat) (xs : Word) (L R V : List Symbol)
    (body : ∀ b l r v,
      Quiet p (q,(l,some b,r),(v,none,[])) (2*a+1)
        (q,PNP.BinaryMachine.right (l,some b,r),(List.replicate a (some true)++v,none,[]))) :
    Quiet p (wc q L (xs.map some++R) (V,none,[])) ((2*a+1)*xs.length)
      (wc q ((xs.map some).reverse++L) R (List.replicate (a*xs.length) (some true)++V,none,[])) := by
  have h := process_word p q (2*a+1) (fun _ => List.replicate a true) xs L R V (by
    intro b l r v
    simpa using body b l r v)
  simpa only [flatMap_replicate,List.map_replicate,List.reverse_replicate] using h

 theorem skip_word (p : Program) (q : Nat) (xs : Word) (L R V : List Symbol)
    (hl : ∀ b l r v,lookup p (q,(l,some b,r),(v,none,[]))=some (q,q,2))
    (hr : q<p.length) :
    Quiet p (wc q L (xs.map some++R) (V,none,[])) xs.length
      (wc q ((xs.map some).reverse++L) R (V,none,[])) := by
  have h := process_repeated p q 0 xs L R V (by
    intro b l r v
    exact Executes.next (work_right_step p q q l r (some b) _ (hl b l r v) hr) (Executes.refl _))
  simpa using h

end PNP.OracleOneQueryLoops
