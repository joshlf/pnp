import PNP.OracleOneQueryCore

/-!
# Final Oracle-Query and Halt Lemmas (`PNP.OracleOneQueryFinish`)

This module proves the generic 2-step termination lemma (`finish`) for any
two-tape oracle machine that sits in an `"ask"` state with a blank-terminated
`packet` positioned at its query-tape head:

1. Step 1 issues opcode `11` (oracle query), reading `packet` via
   `queryWord_cursor` and branching to `yes` or `no` according to `A packet`.
2. Step 2 writes `some (A packet)` onto the work-tape head (opcode `5` or `4`)
   and enters the explicit `halt` state (opcode `0`), producing the exact
   single-element query transcript `[packet]`.
-/

namespace PNP.OracleOneQueryFinish
open PNP.BinaryMachine (Word)
open PNP.OracleTapeMachine PNP.ClockedSearch
open PNP.OracleOneQueryCore

/-- `readQuery` recovers `xs` verbatim from the blank-terminated symbol list
`xs.map some ++ [none]`. -/
 theorem readQuery_word (xs : Word) : readQuery (xs.map some++[none])=xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simpa only [List.map_cons,List.cons_append,readQuery] using congrArg (List.cons b) ih

/-- When the query tape's head and right half hold `xs.map some ++ [none]`,
`queryWord` reads `xs` verbatim regardless of the left tape `L`. -/
 theorem queryWord_cursor (xs : Word) (L : List Symbol) :
    queryWord (L,(xs.map some++[none]).head?.getD none,(xs.map some++[none]).tail)=xs := by
  cases xs with
  | nil => rfl
  | cons b xs => simpa only [List.map_cons,List.cons_append,List.head?_cons,Option.getD_some,
      List.tail_cons,queryWord,readQuery] using congrArg (List.cons b) (readQuery_word xs)

/-- Generic 2-step query-and-halt execution: from state `ask` with `queryWord Q = packet`,
issues one oracle query (`opcode 11`), writes `A packet` to the work-tape head,
and halts with `.halt (some (A packet))` and transcript `[packet]`. -/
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
