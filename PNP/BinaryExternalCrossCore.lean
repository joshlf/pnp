import PNP.BinaryMovingPacketFuelCore

/-! Physical scans across a nonempty list of blank-delimited Boolean fields. -/
namespace PNP.BinaryExternalCrossCore
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryMovingPacketFuelCore
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryCounter (executes_trans)

def fieldChain (ws : List Word) : List Symbol := ws.flatMap (fun w => w.map some ++ [none])
def passed (ws : List Word) (frame : List Symbol) : List Symbol :=
  ws.foldl (fun acc w => (w.map some).reverse ++ none::acc) frame
def total (ws : List Word) : Nat := (ws.map List.length).sum

 theorem scan_fields_right (p : Program) (qs : Nat → Nat) (out : Nat)
    (ws : List Word) (L R : List Symbol) (hne : ws≠[])
    (hq : ∀ i<ws.length,qs i<p.length) (ho : out<p.length)
    (hb : ∀ i<ws.length,∀ b,lookup p (qs i) (some b)=some (qs i,2))
    (hd : ∀ i<ws.length,lookup p (qs i) none=
      some ((if i+1=ws.length then out else qs (i+1)),(if i+1=ws.length then 3 else 2))) :
    Executes (step p) (cursor (qs 0) (none::L) (fieldChain ws++R))
      (total ws+ws.length) (out,passed ws L,none,R) := by
  induction ws generalizing qs L with
  | nil => exact False.elim (hne rfl)
  | cons w ws ih =>
    have hs := scan_right p (qs 0) (w.map some) (none::L) (none::(fieldChain ws++R))
      (hq 0 (by simp)) (by
        intro a ha; obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
        exact hb 0 (by simp) b)
    cases ws with
    | nil =>
      have ht : step p (qs 0,(w.map some).reverse++none::L,none,R)=
          some (out,(w.map some).reverse++none::L,none,R) :=
        step_instruction p (qs 0) out 3 _ _ (by simpa using hd 0 (by simp)) ho rfl
      have h := executes_trans hs (Executes.next ht (Executes.refl _))
      simpa [fieldChain,passed,total] using h
    | cons v vs =>
      have ht : step p (qs 0,(w.map some).reverse++none::L,none,fieldChain (v::vs)++R)=
          some (cursor (qs 1) (none::((w.map some).reverse++none::L)) (fieldChain (v::vs)++R)) :=
        step_instruction p (qs 0) (qs 1) 2 _ _ (by simpa using hd 0 (by simp))
          (hq 1 (by simp)) rfl
      have hi := ih (fun i => qs (i+1)) ((w.map some).reverse++none::L) (by simp)
        (by intro i hi; exact hq (i+1) (by simpa using Nat.succ_lt_succ hi))
        (by intro i hi b; exact hb (i+1) (by simpa using Nat.succ_lt_succ hi) b)
        (by
          intro i hi
          simpa [Nat.add_assoc] using hd (i+1) (by simpa using Nat.succ_lt_succ hi))
      have h := executes_trans hs (Executes.next ht hi)
      simpa [fieldChain,passed,total,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

 theorem scan_fields_left (p : Program) (qs : Nat → Nat) (out : Nat)
    (ws : List Word) (L R : List Symbol) (hne : ws≠[])
    (hq : ∀ i<ws.length,qs i<p.length) (ho : out<p.length)
    (hb : ∀ i<ws.length,∀ b,lookup p (qs i) (some b)=some (qs i,1))
    (hd : ∀ i<ws.length,lookup p (qs i) none=
      some ((if i+1=ws.length then out else qs (i+1)),(if i+1=ws.length then 3 else 1))) :
    Executes (step p) (reverseCursor (qs 0) (fieldChain ws++L) (none::R))
      (total ws+ws.length) (out,L,none,passed ws R) := by
  induction ws generalizing qs R with
  | nil => exact False.elim (hne rfl)
  | cons w ws ih =>
    have hs := scan_left p (qs 0) (w.map some) (none::(fieldChain ws++L)) (none::R)
      (hq 0 (by simp)) (by
        intro a ha; obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
        exact hb 0 (by simp) b)
    cases ws with
    | nil =>
      have ht : step p (qs 0,L,none,(w.map some).reverse++none::R)=
          some (out,L,none,(w.map some).reverse++none::R) :=
        step_instruction p (qs 0) out 3 _ _ (by simpa using hd 0 (by simp)) ho rfl
      have h := executes_trans hs (Executes.next ht (Executes.refl _))
      simpa [fieldChain,passed,total,reverseCursor] using h
    | cons v vs =>
      have ht : step p (qs 0,fieldChain (v::vs)++L,none,(w.map some).reverse++none::R)=
          some (reverseCursor (qs 1) (fieldChain (v::vs)++L) (none::((w.map some).reverse++none::R))) :=
        step_instruction p (qs 0) (qs 1) 1 _ _ (by simpa using hd 0 (by simp))
          (hq 1 (by simp)) rfl
      have hi := ih (fun i => qs (i+1)) ((w.map some).reverse++none::R) (by simp)
        (by intro i hi; exact hq (i+1) (by simpa using Nat.succ_lt_succ hi))
        (by intro i hi b; exact hb (i+1) (by simpa using Nat.succ_lt_succ hi) b)
        (by
          intro i hi
          simpa [Nat.add_assoc] using hd (i+1) (by simpa using Nat.succ_lt_succ hi))
      have h := executes_trans hs (Executes.next ht hi)
      simpa [fieldChain,passed,total,reverseCursor,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

end PNP.BinaryExternalCrossCore
