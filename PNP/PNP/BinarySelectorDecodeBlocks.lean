import PNP.BinarySelectorDriver
import PNP.BinaryEmptyPortAssembly
import PNP.BinaryPreparedPredecessor
import PNP.SelectorCost
import PNP.BinaryUnaryPromotion

/-!
Counted predecessor, unpairing, and field-promotion blocks inside the 265-row
optional selector table (`PromotionSelectorCandidate.selector`).

For a nonempty code `n + 1` stored in a fixed-capacity code region (`2*(n+1) ≤ C`),
each decode pass runs three embedded blocks in sequence:
1. `preparedPred`: decrements `n + 1` to `n` and releases one blank into scratch.
2. `unpairBlock`: splits `n` into `(n, (Nat.unpair n).1, (Nat.unpair n).2)` inside
   the explicit blank reserve.
3. `tailPromotion` (tail mode, states `16 -> 138`) or `headPromotion` (head mode,
   states `139 -> 264`): retains `(Nat.unpair n).2` or `(Nat.unpair n).1` and
   returns all discarded cells to the same fixed-width reserve `C`.

These theorems allocate no workspace; the code region is supplied explicitly.
-/
namespace PNP.BinarySelectorDecodeBlocks
open PNP.BinaryMachine PNP.ClockedSearch PNP.PromotionSelectorCandidate
open PNP.BinarySelectorDriver (region)
open PNP.BinarySubroutineComposition (shiftConfig)
open PNP.BinaryEmptyPortAssembly
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

/-- Configuration anchored at the blank immediately preceding `region C c r` in
state `q`. -/
def codeState (q C c : Nat) (l r : List Symbol) : Config := (q,l,none,region C c r)

/-- Three-field decoded layout `B 1^n B 1^h B 1^t B B^z r` in state `q`, used
between `unpairBlock` and `tailPromotion` / `headPromotion`. -/
def triple (q n h t z : Nat) (l r : List Symbol) : Config :=
  (q,l,none,List.replicate n (some true)++none::(List.replicate h (some true)++none::
    (List.replicate t (some true)++none::(List.replicate z none++r))))

/-- Standalone `preparedPred` execution on `codeState`: decrements `n + 1` to
`n` in `predCost (n + 1)` steps, releasing one cell into the code reserve `C`
(requiring `n + 1 ≤ C`). -/
theorem pred_region (n C : Nat) (l r : List Symbol) (hC : n+1≤C) :
    Executes (step (preparedPred [])) (codeState 0 C (n+1) l r)
      (predCost (n+1)) (codeState 5 C n l r) := by
  have h := PNP.BinaryPreparedPredecessor.decrements_succ [] n l
    (none::none::(List.replicate (C-(n+1)) none++r))
  have hc : C-n=C-(n+1)+1 := by omega
  simpa only [codeState,region,PNP.BinaryPreparedPredecessor.field,predCost,hc,
    List.replicate_succ,List.cons_append] using h

/-- Standalone `unpairBlock` execution on `codeState`: expands `n` into the
triple `(n, (Nat.unpair n).1, (Nat.unpair n).2)` in `BinaryUnaryUnpair.cost n`
steps, consuming a prefix of the explicit blank reserve `C` (`2*n + 1 ≤ C`). -/
theorem unpair_region (n C : Nat) (l r : List Symbol) (hC : 2*n+1≤C) :
    Executes (step unpairBlock) (codeState 0 C n l r)
      (PNP.BinaryUnaryUnpair.cost n)
      (triple 8 n (Nat.unpair n).1 (Nat.unpair n).2
        (C-n-(Nat.unpair n).1-(Nat.unpair n).2) l r) := by
  let extra := C-n-(n+1)
  have h := PNP.BinaryUnaryUnpair.unpairs [] n l (List.replicate extra none++r)
  rw [PNP.BinaryUnaryUnpair.initial_layout,PNP.BinaryUnaryUnpair.final_layout] at h
  have hsum := PNP.SelectorCost.unpair_sum_le n
  have hi : (n+1)+extra=C-n := by dsimp [extra]; omega
  have hf : (n+1-(Nat.unpair n).1-(Nat.unpair n).2)+extra=
      C-n-(Nat.unpair n).1-(Nat.unpair n).2 := by dsimp [extra]; omega
  simp only [←List.append_assoc,←List.replicate_add,hi,hf] at h
  exact h

variable (pr ar : Row)

/-- Suffix of `selector` following the tail-mode `preparedPred` block (rows `22..264`). -/
def tailPredPost : Program :=
  plug 22 unpairBlock 8 123 3 ++ plug 123 (tailPromotion []) 15 7 1 ++
    plug 139 (preparedPred []) 5 145 3 ++ plug 145 unpairBlock 8 246 3 ++
      plug 246 (headPromotion []) 18 9 1

/-- Prefix of `selector` preceding the tail-mode `unpairBlock` (rows `0..21`). -/
def tailUnpairPre : Program := selectorDriver pr ar ++ plug 16 (preparedPred []) 5 22 3

/-- Suffix of `selector` following the tail-mode `unpairBlock` (rows `123..264`). -/
def tailUnpairPost : Program :=
  plug 123 (tailPromotion []) 15 7 1 ++ plug 139 (preparedPred []) 5 145 3 ++
    plug 145 unpairBlock 8 246 3 ++ plug 246 (headPromotion []) 18 9 1

/-- Prefix of `selector` preceding the tail-mode `tailPromotion` block (rows `0..122`). -/
def tailPromotionPre : Program := tailUnpairPre pr ar ++ plug 22 unpairBlock 8 123 3

/-- Suffix of `selector` following the tail-mode `tailPromotion` block (rows `139..264`). -/
def tailPromotionPost : Program :=
  plug 139 (preparedPred []) 5 145 3 ++ plug 145 unpairBlock 8 246 3 ++
    plug 246 (headPromotion []) 18 9 1

/-- Prefix of `selector` preceding the head-mode `preparedPred` block (rows `0..138`). -/
def headPredPre : Program := tailPromotionPre pr ar ++ plug 123 (tailPromotion []) 15 7 1

/-- Suffix of `selector` following the head-mode `preparedPred` block (rows `145..264`). -/
def headPredPost : Program := plug 145 unpairBlock 8 246 3 ++ plug 246 (headPromotion []) 18 9 1

/-- Prefix of `selector` preceding the head-mode `unpairBlock` (rows `0..144`). -/
def headUnpairPre : Program := headPredPre pr ar ++ plug 139 (preparedPred []) 5 145 3

/-- Prefix of `selector` preceding the head-mode `headPromotion` block (rows `0..245`). -/
def headPromotionPre : Program := headUnpairPre pr ar ++ plug 145 unpairBlock 8 246 3

/-- Embedded tail-mode predecessor (rows `16..21`) plus its 1-step continuation
write to state `22`. -/
theorem tail_pred (n C : Nat) (l r : List Symbol) (hC : n+1≤C) :
    Executes (step (selector pr ar)) (codeState 16 C (n+1) l r)
      (predCost (n+1)+1) (codeState 22 C n l r) := by
  have h := executes_embedded (selectorDriver pr ar) tailPredPost 5 22 3
    (p:=preparedPred []) (by rfl) (pred_region n C l r hC)
  have hp : embedded (selectorDriver pr ar) (preparedPred []) 5 22 3 tailPredPost=selector pr ar := rfl
  rw [hp] at h
  have hx : step (selector pr ar) (codeState 21 C n l r)=some (codeState 22 C n l r) := rfl
  have hh := executes_trans h (Executes.next hx (Executes.refl _))
  simpa only [shiftConfig,codeState,show (selectorDriver pr ar).length=16 from rfl,Nat.reduceAdd] using hh

/-- Embedded head-mode predecessor (rows `139..144`) plus its 1-step
continuation write to state `145`. -/
theorem head_pred (n C : Nat) (l r : List Symbol) (hC : n+1≤C) :
    Executes (step (selector pr ar)) (codeState 139 C (n+1) l r)
      (predCost (n+1)+1) (codeState 145 C n l r) := by
  have h := executes_embedded (headPredPre pr ar) headPredPost 5 145 3
    (p:=preparedPred []) (by rfl) (pred_region n C l r hC)
  have hp : embedded (headPredPre pr ar) (preparedPred []) 5 145 3 headPredPost=selector pr ar := rfl
  rw [hp] at h
  have hx : step (selector pr ar) (codeState 144 C n l r)=some (codeState 145 C n l r) := rfl
  have hh := executes_trans h (Executes.next hx (Executes.refl _))
  simpa only [shiftConfig,codeState,show (headPredPre pr ar).length=139 from rfl,Nat.reduceAdd] using hh

/-- Embedded tail-mode unpairer (rows `22..122`) plus its internal port's
1-step continuation write from state `30` to state `123`. -/
theorem tail_unpair (n C : Nat) (l r : List Symbol) (hC : 2*n+1≤C) :
    Executes (step (selector pr ar)) (codeState 22 C n l r)
      (PNP.BinaryUnaryUnpair.cost n+1)
      (triple 123 n (Nat.unpair n).1 (Nat.unpair n).2
        (C-n-(Nat.unpair n).1-(Nat.unpair n).2) l r) := by
  have h := executes_embedded (tailUnpairPre pr ar) tailUnpairPost 8 123 3
    unpair_port_empty (unpair_region n C l r hC)
  have hp : embedded (tailUnpairPre pr ar) unpairBlock 8 123 3 tailUnpairPost=selector pr ar := rfl
  rw [hp] at h
  have hx : step (selector pr ar)
      (triple 30 n (Nat.unpair n).1 (Nat.unpair n).2 (C-n-(Nat.unpair n).1-(Nat.unpair n).2) l r)=
      some (triple 123 n (Nat.unpair n).1 (Nat.unpair n).2
        (C-n-(Nat.unpair n).1-(Nat.unpair n).2) l r) := rfl
  have hh := executes_trans h (Executes.next hx (Executes.refl _))
  simpa only [shiftConfig,codeState,triple,show (tailUnpairPre pr ar).length=22 from rfl,Nat.reduceAdd] using hh

/-- Embedded head-mode unpairer (rows `145..245`) plus its internal port's
1-step continuation write from state `153` to state `246`. -/
theorem head_unpair (n C : Nat) (l r : List Symbol) (hC : 2*n+1≤C) :
    Executes (step (selector pr ar)) (codeState 145 C n l r)
      (PNP.BinaryUnaryUnpair.cost n+1)
      (triple 246 n (Nat.unpair n).1 (Nat.unpair n).2
        (C-n-(Nat.unpair n).1-(Nat.unpair n).2) l r) := by
  have h := executes_embedded (headUnpairPre pr ar) (plug 246 (headPromotion []) 18 9 1) 8 246 3
    unpair_port_empty (unpair_region n C l r hC)
  have hp : embedded (headUnpairPre pr ar) unpairBlock 8 246 3
      (plug 246 (headPromotion []) 18 9 1)=selector pr ar := rfl
  rw [hp] at h
  have hx : step (selector pr ar)
      (triple 153 n (Nat.unpair n).1 (Nat.unpair n).2 (C-n-(Nat.unpair n).1-(Nat.unpair n).2) l r)=
      some (triple 246 n (Nat.unpair n).1 (Nat.unpair n).2
        (C-n-(Nat.unpair n).1-(Nat.unpair n).2) l r) := rfl
  have hh := executes_trans h (Executes.next hx (Executes.refl _))
  simpa only [shiftConfig,codeState,triple,show (headUnpairPre pr ar).length=145 from rfl,Nat.reduceAdd] using hh

/-- Standalone `tailPromotion` on a `triple` inside capacity `C` (`n + h + t ≤ C`):
promotes the tail field `t` into the primary slot and returns the `n + h`
discarded cells to the same blank reserve `C`. -/
theorem tail_region (n h t C : Nat) (l r : List Symbol) (hC : n+h+t≤C) :
    Executes (step (tailPromotion [])) (triple 0 n h t (C-n-h-t) l r)
      (tailCost n h t) (codeState 15 C t l r) := by
  have hp := PNP.BinaryUnaryPromotion.tail_promotes [] n h t l (List.replicate (C-n-h-t) none++r)
  have he : n+h+(C-n-h-t)=C-t := by omega
  simpa only [PNP.BinaryUnaryPromotion.initial,PNP.BinaryUnaryPromotion.tailFinal,
    triple,codeState,region,←List.append_assoc,←List.replicate_add,he] using hp

/-- Standalone `headPromotion` on a `triple` inside capacity `C` (`n + h + t ≤ C`):
promotes the head field `h` (including `h = 0` as a valid payload) and returns
the `n + t` discarded cells to the same blank reserve `C`. -/
theorem head_region (n h t C : Nat) (l r : List Symbol) (hC : n+h+t≤C) :
    Executes (step (headPromotion [])) (triple 0 n h t (C-n-h-t) l r)
      (headCost n h t) (codeState 18 C h l r) := by
  have hp := PNP.BinaryUnaryPromotion.head_promotes [] n h t l (List.replicate (C-n-h-t) none++r)
  have he : n+t+(C-n-h-t)=C-h := by omega
  simpa only [PNP.BinaryUnaryPromotion.initial,PNP.BinaryUnaryPromotion.headFinal,
    triple,codeState,region,←List.append_assoc,←List.replicate_add,he] using hp

/-- Embedded tail-mode promotion (rows `123..138`): promotes `(Nat.unpair n).2`
into `codeState 138` in `tailCost n (Nat.unpair n).1 (Nat.unpair n).2` steps
(before executing the exit move at row `138`). -/
theorem tail_promotion (n C : Nat) (l r : List Symbol) (hC : 2*n+1≤C) :
    Executes (step (selector pr ar))
      (triple 123 n (Nat.unpair n).1 (Nat.unpair n).2 (C-n-(Nat.unpair n).1-(Nat.unpair n).2) l r)
      (tailCost n (Nat.unpair n).1 (Nat.unpair n).2)
      (codeState 138 C (Nat.unpair n).2 l r) := by
  have hs := PNP.SelectorCost.unpair_sum_le n
  have h := executes_embedded (tailPromotionPre pr ar) tailPromotionPost 15 7 1
    (p:=tailPromotion []) (by rfl) (tail_region n (Nat.unpair n).1 (Nat.unpair n).2 C l r (by omega))
  have hp : embedded (tailPromotionPre pr ar) (tailPromotion []) 15 7 1 tailPromotionPost=selector pr ar := rfl
  rw [hp] at h
  simpa only [shiftConfig,codeState,triple,show (tailPromotionPre pr ar).length=123 from rfl,Nat.reduceAdd] using h

/-- Embedded head-mode promotion (rows `246..264`): promotes `(Nat.unpair n).1`
into `codeState 264` in `headCost n (Nat.unpair n).1 (Nat.unpair n).2` steps
(before executing the exit move at row `264`). -/
theorem head_promotion (n C : Nat) (l r : List Symbol) (hC : 2*n+1≤C) :
    Executes (step (selector pr ar))
      (triple 246 n (Nat.unpair n).1 (Nat.unpair n).2 (C-n-(Nat.unpair n).1-(Nat.unpair n).2) l r)
      (headCost n (Nat.unpair n).1 (Nat.unpair n).2)
      (codeState 264 C (Nat.unpair n).1 l r) := by
  have hs := PNP.SelectorCost.unpair_sum_le n
  have h := executes_embedded (headPromotionPre pr ar) [] 18 9 1
    (p:=headPromotion []) (by rfl) (head_region n (Nat.unpair n).1 (Nat.unpair n).2 C l r (by omega))
  have hp : embedded (headPromotionPre pr ar) (headPromotion []) 18 9 1 []=selector pr ar := by
    simp only [embedded,List.append_nil]
    rfl
  rw [hp] at h
  simpa only [shiftConfig,codeState,triple,show (headPromotionPre pr ar).length=246 from rfl,Nat.reduceAdd] using h

/-- Full tail-mode decode (`16 -> 138`): composes `tail_pred`, `tail_unpair`,
and `tail_promotion` to replace `n + 1` by `(Nat.unpair n).2` inside capacity
`C` (`2*(n + 1) ≤ C`). -/
theorem tail_decode (n C : Nat) (l r : List Symbol) (hC : 2*(n+1)≤C) :
    Executes (step (selector pr ar)) (codeState 16 C (n+1) l r)
      (2*(n+1)+6+PNP.BinaryUnaryUnpair.cost n+tailCost n (Nat.unpair n).1 (Nat.unpair n).2)
      (codeState 138 C (Nat.unpair n).2 l r) := by
  have h := executes_trans (tail_pred pr ar n C l r (by omega))
    (executes_trans (tail_unpair pr ar n C l r (by omega))
      (tail_promotion pr ar n C l r (by omega)))
  convert h using 1
  simp only [predCost]
  omega

/-- Full head-mode decode (`139 -> 264`): composes `head_pred`, `head_unpair`,
and `head_promotion` to replace `n + 1` by `(Nat.unpair n).1` inside capacity
`C` (`2*(n + 1) ≤ C`). -/
theorem head_decode (n C : Nat) (l r : List Symbol) (hC : 2*(n+1)≤C) :
    Executes (step (selector pr ar)) (codeState 139 C (n+1) l r)
      (2*(n+1)+6+PNP.BinaryUnaryUnpair.cost n+headCost n (Nat.unpair n).1 (Nat.unpair n).2)
      (codeState 264 C (Nat.unpair n).1 l r) := by
  have h := executes_trans (head_pred pr ar n C l r (by omega))
    (executes_trans (head_unpair pr ar n C l r (by omega))
      (head_promotion pr ar n C l r (by omega)))
  convert h using 1
  simp only [predCost]
  omega

end PNP.BinarySelectorDecodeBlocks
