import PNP.OracleOneQueryCore

namespace PNP.OracleOneQueryFinish
open PNP.BinaryMachine (Word)
open PNP.OracleTapeMachine PNP.ClockedSearch
open PNP.OracleOneQueryCore

 theorem readQuery_word (xs : Word) : readQuery (xs.map some++[none])=xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simpa only [List.map_cons,List.cons_append,readQuery] using congrArg (List.cons b) ih

 theorem queryWord_cursor (xs : Word) (L : List Symbol) :
    queryWord (L,(xs.map some++[none]).head?.getD none,(xs.map some++[none]).tail)=xs := by
  cases xs with
  | nil => rfl
  | cons b xs => simpa only [List.map_cons,List.cons_append,List.head?_cons,Option.getD_some,
      List.tail_cons,queryWord,readQuery] using congrArg (List.cons b) (readQuery_word xs)

 theorem finish (p : Program) (ask no yes halt : Nat) (A : Word→Bool)
    (packet : Word) (L R : List Symbol) (Q : Tape)
    (hQ : queryWord Q=packet)
    (hq : lookup p (ask,(L,none,R),Q)=some (no,yes,11))
    (hn : no<p.length) (hy : yes<p.length) (hh : halt<p.length)
    (hw : ∀ b : Bool,lookup p ((if b then yes else no),(L,none,R),Q)=
      some (halt,halt,if b then 5 else 4))
    (ht : ∀ b,lookup p (halt,(L,some b,R),Q)=some (halt,halt,0)) :
    let c := (halt,(L,some (A packet),R),Q)
    Executes (PNP.OracleFuel.transition (machine p) A) (ask,(L,none,R),Q) 2 c ∧
      machine p c=.halt (some (A packet)) ∧
      transcript p A 2 (ask,(L,none,R),Q)=[packet] := by
  have hm : machine p (ask,(L,none,R),Q)=
      .query packet (fun b => (if b then yes else no,(L,none,R),Q)) := by
    simp only [machine,hq,show (11:Nat)≠0 by decide,↓reduceIte,hn,hy,and_self,hQ]
  have hs : quietStep p ((if A packet then yes else no),(L,none,R),Q)=
      some (halt,(L,some (A packet),R),Q) := by
    cases A packet with
    | false => exact ordinary_step p no halt 4 _ _ _ _ (hw false) hh (by decide) (by decide) rfl
    | true => exact ordinary_step p yes halt 5 _ _ _ _ (hw true) hh (by decide) (by decide) rfl
  have hwrit : machine p ((if A packet then yes else no),(L,none,R),Q)=
      .step (halt,(L,some (A packet),R),Q) := by
    unfold quietStep at hs
    cases hc : machine p ((if A packet then yes else no),(L,none,R),Q) <;> simp_all
  have hhalt : machine p (halt,(L,some (A packet),R),Q)=.halt (some (A packet)) := by
    simp only [machine,ht,↓reduceIte]
  have h₁ : PNP.OracleFuel.transition (machine p) A (ask,(L,none,R),Q)=
      some ((if A packet then yes else no),(L,none,R),Q) := by
    simp only [PNP.OracleFuel.transition,hm]
  have h₂ : PNP.OracleFuel.transition (machine p) A ((if A packet then yes else no),(L,none,R),Q)=
      some (halt,(L,some (A packet),R),Q) := by
    simp only [PNP.OracleFuel.transition,hwrit]
  exact ⟨Executes.next h₁ (Executes.next h₂ (Executes.refl _)),hhalt,by
    simp only [transcript,hm,hwrit]⟩

end PNP.OracleOneQueryFinish
