import PNP.PromotionSelectorCandidate
import PNP.BinaryUnaryRecord

/-! Physical index scans, marking and restoration for the literal optional
selector table. These paths do not invoke or assume its decoding blocks. -/
namespace PNP.BinarySelectorDriver
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)
open PNP.PromotionSelectorCandidate
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Fixed-footprint working code and two empty decoding fields. -/
def region (C c : Nat) (r : List Symbol) : List Symbol :=
  List.replicate c (some true)++none::none::none::(List.replicate (C-c) none++r)

def indexWord (j k : Nat) : Word := List.replicate j false++List.replicate k true

def loop (j k C c : Nat) (l r : List Symbol) : Config :=
  (0,l,none,(indexWord j k).map some++none::region C c r)

def anchor (q j k C c : Nat) (l r : List Symbol) : Config :=
  (q,(indexWord j k).reverse.map some++none::l,none,region C c r)

def final (q I C c : Nat) (l r : List Symbol) : Config :=
  (q,l,none,List.replicate I (some true)++none::region C c r)

variable (pr ar : Row)

@[simp] theorem selector_length : (selector pr ar).length=265 := rfl

private theorem start (j k C c : Nat) (l r : List Symbol) :
    step (selector pr ar) (loop j k C c l r)=
      some (cursor 1 (none::l) ((indexWord j k).map some++none::region C c r)) := by
  unfold loop
  cases indexWord j k <;> rfl

/-- In head mode the complete index is already marked. -/
theorem head_scan (j C c : Nat) (l r : List Symbol) :
    Executes (step (selector pr ar)) (loop j 0 C c l r) (j+2)
      (cursor 4 (none::(List.replicate j (some false)++none::l)) (region C c r)) := by
  have hs := right_replicate (selector pr ar) 1 (some false) j (none::l)
    (none::region C c r) (by rw [selector_length]; decide) (by rfl)
  have hx : step (selector pr ar)
      (cursor 1 (List.replicate j (some false)++none::l) (none::region C c r))=
      some (cursor 4 (none::(List.replicate j (some false)++none::l)) (region C c r)) := by
    cases c <;> rfl
  have he := start pr ar j 0 C c l r
  simp only [indexWord,List.replicate_zero,List.append_nil,List.map_replicate] at he
  have h := Executes.next he (executes_trans hs (Executes.next hx (Executes.refl _)))
  simpa [indexWord,Nat.add_assoc] using h

/-- Tail mode marks precisely one additional index cell and leaves width fixed. -/
theorem tail_scan (j k C c : Nat) (l r : List Symbol) :
    Executes (step (selector pr ar)) (loop j (k+1) C c l r) (j+k+4)
      (cursor 5 (none::(List.replicate k (some true)++
        List.replicate (j+1) (some false)++none::l)) (region C c r)) := by
  let tail := List.replicate k (some true)++none::region C c r
  have hs := right_replicate (selector pr ar) 1 (some false) j (none::l)
    (some true::tail) (by rw [selector_length]; decide) (by rfl)
  have hm : step (selector pr ar)
      (cursor 1 (List.replicate j (some false)++none::l) (some true::tail))=
      some (cursor 2 (List.replicate j (some false)++none::l) (some false::tail)) := rfl
  have ha : step (selector pr ar)
      (cursor 2 (List.replicate j (some false)++none::l) (some false::tail))=
      some (cursor 3 (List.replicate (j+1) (some false)++none::l) tail) := by
    have hb : step (selector pr ar)
        (cursor 2 (List.replicate j (some false)++none::l) (some false::tail))=
        some (cursor 3 (some false::(List.replicate j (some false)++none::l)) tail) := by
      cases k <;> rfl
    simpa only [List.replicate_succ,List.cons_append] using hb
  have ht := right_replicate (selector pr ar) 3 (some true) k
    (List.replicate (j+1) (some false)++none::l) (none::region C c r)
    (by rw [selector_length]; decide) (by rfl)
  have hx : step (selector pr ar)
      (cursor 3 (List.replicate k (some true)++(List.replicate (j+1) (some false)++none::l))
        (none::region C c r))=
      some (cursor 5 (none::(List.replicate k (some true)++
        (List.replicate (j+1) (some false)++none::l))) (region C c r)) := by
    cases c <;> rfl
  have he := start pr ar j (k+1) C c l r
  simp only [indexWord,List.map_append,List.map_replicate,List.replicate_succ,List.map_cons,List.cons_append,List.append_assoc] at he
  have h := Executes.next he
    (executes_trans hs (Executes.next hm (Executes.next ha
      (executes_trans ht (Executes.next hx (Executes.refl _))))))
  convert h using 1
  simp [List.replicate_succ,List.append_assoc]

/-- The positive head branch moves back to the code anchor before predecessor. -/
theorem enters_head (j C n : Nat) (l r : List Symbol) :
    Executes (step (selector pr ar)) (loop j 0 C (n+1) l r) (j+3)
      (anchor 139 j 0 C (n+1) l r) := by
  have hs := head_scan pr ar j C (n+1) l r
  have hm : step (selector pr ar)
      (cursor 4 (none::(List.replicate j (some false)++none::l)) (region C (n+1) r))=
      some (anchor 139 j 0 C (n+1) l r) := by
    simp only [anchor,indexWord,List.replicate_zero,List.append_nil,List.reverse_replicate,List.map_replicate]
    rfl
  simpa [Nat.add_assoc] using executes_trans hs (Executes.next hm (Executes.refl _))

/-- The positive tail branch has one additional index marker. -/
theorem enters_tail (j k C n : Nat) (l r : List Symbol) :
    Executes (step (selector pr ar)) (loop j (k+1) C (n+1) l r) (j+k+5)
      (anchor 16 (j+1) k C (n+1) l r) := by
  have hs := tail_scan pr ar j k C (n+1) l r
  have hm : step (selector pr ar)
      (cursor 5 (none::(List.replicate k (some true)++List.replicate (j+1) (some false)++none::l))
        (region C (n+1) r))=
      some (anchor 16 (j+1) k C (n+1) l r) := by
    simp only [anchor,indexWord,List.reverse_append,List.reverse_replicate,List.map_append,List.map_replicate,List.append_assoc]
    rfl
  simpa [Nat.add_assoc] using executes_trans hs (Executes.next hm (Executes.refl _))

/-- One physical left move from the fixed code anchor into the reversed index. -/
theorem anchor_left (q next j k C c : Nat) (l r : List Symbol)
    (hl : lookup (selector pr ar) q none=some (next,1)) (hn : next<265) :
    step (selector pr ar) (anchor q j k C c l r)=
      some (leftAt next l (indexWord j k).reverse (none::region C c r)) := by
  unfold anchor
  generalize (indexWord j k).reverse=w
  cases w <;> simp [step,hl,selector_length,hn,action,left,leftAt]

end PNP.BinarySelectorDriver
