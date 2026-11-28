import PNP.PromotionSelectorCandidate
import PNP.BinaryUnaryRecord

/-!
Physical index scans and branch entry for the 265-row optional selector table
(`PNP.PromotionSelectorCandidate.selector`).

The selector scans a unary index word (`indexWord j k = 0^j 1^k`) followed by a
fixed-footprint working code region (`region C c r = 1^c B B B B^(C-c) r`):
- When `k = 0` (`head_scan`, `enters_head`), every index cell is already marked
  `false`, so the driver tests whether `c > 0` in state `4` and enters the
  head-decoding block at state `139` when `c = n + 1`.
- When `k > 0` (`tail_scan`, `enters_tail`), the driver marks the leftmost
  unmarked `true` cell with `false`, scans across the remaining `k` ones to
  state `5`, and enters the tail-decoding block at state `16` when `c = n + 1`.

These lemmas cover only the driver's index traversal and anchor positioning; they
do not invoke or assume the decoding blocks themselves.
-/
namespace PNP.BinarySelectorDriver
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)
open PNP.PromotionSelectorCandidate
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Fixed-footprint working code region: `c` ones, three blank delimiters
(bounding the code and two empty decoding fields), `C - c` reserved blanks,
and exterior right frame `r`. -/
def region (C c : Nat) (r : List Symbol) : List Symbol :=
  List.replicate c (some true)++none::none::none::(List.replicate (C-c) none++r)

/-- Partially consumed unary index of total width `j + k`: `j` already-marked
`false` cells followed by `k` remaining unmarked `true` cells. -/
def indexWord (j k : Nat) : Word := List.replicate j false++List.replicate k true

/-- Loop-anchor configuration in driver state `0`: head on the blank preceding
`indexWord j k`, followed by a separator blank and `region C c r`. -/
def loop (j k C c : Nat) (l r : List Symbol) : Config :=
  (0,l,none,(indexWord j k).map some++none::region C c r)

/-- Code-anchor configuration in state `q`: head on the separator blank between
the reversed `indexWord j k` (on the left tape) and `region C c r` (on the right). -/
def anchor (q j k C c : Nat) (l r : List Symbol) : Config :=
  (q,(indexWord j k).reverse.map some++none::l,none,region C c r)

/-- Exit configuration in state `q`: head restored to the left anchor blank
before an unmarked unary index of `I` ones, a separator blank, and `region C c r`. -/
def final (q I C c : Nat) (l r : List Symbol) : Config :=
  (q,l,none,List.replicate I (some true)++none::region C c r)

variable (pr ar : Row)

/-- The assembled optional selector table has exactly `265` state rows regardless
of the caller-supplied present/absent exit rows. -/
@[simp] theorem selector_length : (selector pr ar).length=265 := rfl

private theorem start (j k C c : Nat) (l r : List Symbol) :
    step (selector pr ar) (loop j k C c l r)=
      some (cursor 1 (none::l) ((indexWord j k).map some++none::region C c r)) := by
  unfold loop
  cases indexWord j k <;> rfl

/-- Head-mode scan (`k = 0`): when all `j` index cells are already marked
`false`, the driver scans rightward across them and crosses the separator into
state `4` (at the first cell of `region C c r`) in `j + 2` steps. -/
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

/-- Tail-mode scan (`k + 1 > 0`): scans past `j` `false` markers, marks one
`true` cell as `false`, scans the remaining `k` ones, and crosses into state `5`
(at the first cell of `region C c r`) in `j + k + 4` steps with width fixed. -/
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

/-- Positive head branch (`c = n + 1`): after `head_scan`, observing `some true`
in state `4` steps left onto the code anchor in state `139` (head predecessor)
in `j + 3` total steps. -/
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

/-- Positive tail branch (`c = n + 1`): after `tail_scan`, observing `some true`
in state `5` steps left onto the code anchor in state `16` (tail predecessor)
with `j + 1` marked index cells in `j + k + 5` total steps. -/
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

/-- One physical left move from a code-anchor state `q` (whose blank transition
is `(next, 1)` with `next < 265`) into a `leftAt` scan over `(indexWord j k).reverse`. -/
theorem anchor_left (q next j k C c : Nat) (l r : List Symbol)
    (hl : lookup (selector pr ar) q none=some (next,1)) (hn : next<265) :
    step (selector pr ar) (anchor q j k C c l r)=
      some (leftAt next l (indexWord j k).reverse (none::region C c r)) := by
  unfold anchor
  generalize (indexWord j k).reverse=w
  cases w <;> simp [step,hl,selector_length,hn,action,left,leftAt]

end PNP.BinarySelectorDriver
