import PNP.BinarySelectorDecodeBlocks
import PNP.BinarySelectorRestoration

/-! Physical optional selection by the literal 265-state candidate table.
Index markers are restored on either exit; present zero and absence use
different caller-owned ports. No preparation or copying of caller input is free. -/
namespace PNP.BinaryOptionalSelector
open PNP.BinaryMachine PNP.ClockedSearch PNP.PromotionSelectorCandidate
open PNP.BinarySelectorDriver PNP.BinarySelectorDecodeBlocks
open PNP.BinaryUnaryRecord (leftAt)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

variable (pr ar : Row)

/-- A promotion's real left-move exit and complete index return retain markers. -/
theorem tail_return (j k C c : Nat) (l r : List Symbol) :
    Executes (step (selector pr ar)) (anchor 138 j k C c l r) (j+k+2)
      (loop j k C c l r) := by
  have hm := anchor_left pr ar 138 7 j k C c l r (by rfl) (by decide)
  simp only [indexWord,List.reverse_append,List.reverse_replicate] at hm
  have h := Executes.next hm
    (PNP.BinarySelectorRestoration.return_loop pr ar j k l (none::region C c r))
  simpa [loop,indexWord,List.append_assoc,Nat.add_assoc] using h

/-- Head-mode promotion's exit move and restoration of the entire marked index. -/
theorem head_return (j C c : Nat) (l r : List Symbol) :
    Executes (step (selector pr ar)) (anchor 264 j 0 C c l r) (2*j+2)
      (final 12 j C c l r) := by
  have hm := anchor_left pr ar 264 9 j 0 C c l r (by rfl) (by decide)
  simp only [indexWord,List.reverse_append,List.reverse_replicate] at hm
  have h := Executes.next hm
    (PNP.BinarySelectorRestoration.restore_present pr ar j 0 l (none::region C c r))
  simpa [final,Nat.add_assoc] using h

/-- One positive tail pass: the code becomes the actual pairing tail, one
additional index marker remains, and the fixed region is ready for another pass. -/
theorem tail_pass (j k C n : Nat) (l r : List Symbol) (hC : 2*(n+1)≤C) :
    Executes (step (selector pr ar)) (loop j (k+1) C (n+1) l r)
      (2*(j+k+1)+2*(n+1)+12+PNP.BinaryUnaryUnpair.cost n+
        tailCost n (Nat.unpair n).1 (Nat.unpair n).2)
      (loop (j+1) k C (Nat.unpair n).2 l r) := by
  let sl := (indexWord (j+1) k).reverse.map some++none::l
  have he := enters_tail pr ar j k C n l r
  have hd := tail_decode pr ar n C sl r hC
  have hr := tail_return pr ar (j+1) k C (Nat.unpair n).2 l r
  have h := executes_trans he (executes_trans hd hr)
  convert h using 1
  omega

/-- Positive head selection restores the index and returns the raw head via
port 12, including when that head is zero. -/
theorem head_pass (j C n : Nat) (l r : List Symbol) (hC : 2*(n+1)≤C) :
    Executes (step (selector pr ar)) (loop j 0 C (n+1) l r)
      (3*j+2*(n+1)+11+PNP.BinaryUnaryUnpair.cost n+
        headCost n (Nat.unpair n).1 (Nat.unpair n).2)
      (final 12 j C (Nat.unpair n).1 l r) := by
  let sl := (indexWord j 0).reverse.map some++none::l
  have he := enters_head pr ar j C n l r
  have hd := head_decode pr ar n C sl r hC
  have hr := head_return pr ar j C (Nat.unpair n).1 l r
  have h := executes_trans he (executes_trans hd hr)
  convert h using 1
  omega

/-- Control and payload are separate: optional zero uses absence port 15,
while a present payload zero uses port 12 with the same empty payload field. -/
def result (I C s : Nat) (l r : List Symbol) : Config :=
  final (if s=0 then 15 else 12) I C (s-1) l r

def initial (I C e : Nat) (l r : List Symbol) : Config := loop 0 I C e l r

/-- The complete physical loop invariant. The width j+k is fixed, current
code c never exceeds the original bound e, and every pass preserves C cells
of code payload and scratch. The exact cost is the proposed recurrence. -/
theorem selects_from (I j k e C c : Nat) (l r : List Symbol)
    (hwidth : j+k=I) (hcode : c≤e) (hspace : 2*e≤C) :
    Executes (step (selector pr ar)) (loop j k C c l r) (PNP.SelectorCost.cost I k c)
      (result I C (PNP.SelectedListDecoder.select c k) l r) := by
  induction k generalizing j c with
  | zero =>
    have hj : j=I := by omega
    subst j
    cases c with
    | zero =>
      simpa [result,PNP.SelectedListDecoder.select,PNP.SelectorCost.cost] using
        PNP.BinarySelectorRestoration.empty_head pr ar I C l r
    | succ n =>
      have h := head_pass pr ar I C n l r (by omega)
      simpa [result,PNP.SelectedListDecoder.select,PNP.SquareShell.walk_eq_unpair,
        PNP.SelectorCost.cost] using h
  | succ k ih =>
    cases c with
    | zero =>
      have hc : PNP.SelectorCost.cost I (k+1) 0=2*(j+k+1)+j+7 := by
        simp only [PNP.SelectorCost.cost_succ_zero]
        omega
      rw [hc]
      have hI : j+k+1=I := by omega
      simpa only [result,PNP.SelectedListDecoder.select,ite_true,Nat.zero_sub,hI] using
        PNP.BinarySelectorRestoration.empty_tail pr ar j k C l r
    | succ n =>
      have ht := Nat.unpair_right_le n
      have hs := tail_pass pr ar j k C n l r (by omega)
      have hI : j+k+1=I := by omega
      rw [hI] at hs
      have hr := ih (j+1) (Nat.unpair n).2 (by omega) (by omega)
      have h := executes_trans hs hr
      simpa only [PNP.SelectorCost.cost_succ_succ,PNP.SelectedListDecoder.select,
        PNP.SquareShell.walk_eq_unpair] using h

/-- One fixed 265-state machine implements optional list selection on every
prepared unary code/index input. Caller exits are not executed. -/
theorem selects (I e C : Nat) (l r : List Symbol) (hspace : 2*e≤C) :
    Executes (step (selector pr ar)) (initial I C e l r) (PNP.SelectorCost.cost I I e)
      (result I C (PNP.SelectedListDecoder.select e I) l r) :=
  selects_from pr ar I 0 I e C e l r (by omega) le_rfl hspace

/-- The prepared layout includes the entire fixed-width index and all scratch. -/
theorem initial_layout (I C e : Nat) (l r : List Symbol) :
    initial I C e l r=(0,l,none,List.replicate I (some true)++none::
      (List.replicate e (some true)++none::none::none::(List.replicate (C-e) none++r))) := by
  simp [initial,loop,indexWord,region]

/-- Exact agreement with the original Encodable-list numbering, including
arbitrary element types: the returned raw payload is the element's code. -/
theorem selects_encode {α : Type*} [Encodable α] (I : Nat) (xs : List α) (C : Nat)
    (l r : List Symbol) (hspace : 2*Encodable.encode xs≤C) :
    Executes (step (selector pr ar)) (initial I C (Encodable.encode xs) l r)
      (PNP.SelectorCost.cost I I (Encodable.encode xs))
      (result I C (Encodable.encode (xs[I]?)) l r) := by
  simpa only [PNP.SelectedListDecoder.select_encode] using
    selects pr ar I (Encodable.encode xs) C l r hspace

/-- A successful selection returns its raw payload via port 12, even for zero. -/
theorem selects_present (I e C u : Nat) (l r : List Symbol) (hspace : 2*e≤C)
    (hs : PNP.SelectedListDecoder.select e I=u+1) :
    Executes (step (selector pr ar)) (initial I C e l r) (PNP.SelectorCost.cost I I e)
      (final 12 I C u l r) := by
  simpa [hs,result] using selects pr ar I e C l r hspace

/-- Absence uses port 15 with a harmless empty output field. -/
theorem selects_absent (I e C : Nat) (l r : List Symbol) (hspace : 2*e≤C)
    (hs : PNP.SelectedListDecoder.select e I=0) :
    Executes (step (selector pr ar)) (initial I C e l r) (PNP.SelectorCost.cost I I e)
      (final 15 I C 0 l r) := by
  simpa [hs,result] using selects pr ar I e C l r hspace

/-- Installing halt rows makes either optional-result port terminal; the tape head is blank and carries no Boolean machine answer. -/
@[simp] theorem result_halts (I C s : Nat) (l r : List Symbol) :
    step selectorProgram (result I C s l r)=none := by
  unfold result
  split_ifs <;> rfl

@[simp] theorem result_output (I C s : Nat) (l r : List Symbol) :
    haltOutput selectorProgram (result I C s l r)=none := by
  unfold result
  split_ifs <;> rfl

/-- The recurrence is exactly the number reported by bounded physical execution. -/
theorem exact_runtime (I e C fuel : Nat) (l r : List Symbol) (hspace : 2*e≤C)
    (hf : PNP.SelectorCost.cost I I e≤fuel) :
    boundedRun selectorProgram fuel (initial I C e l r)=
      (result I C (PNP.SelectedListDecoder.select e I) l r,PNP.SelectorCost.cost I I e) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (selects haltRow haltRow I e C l r hspace)
    (result_halts _ _ _ _ _) fuel hf

/-- The explicit polynomial is a budget for this actual fixed 265-state table,
including the entire unary index width I and every inter-block transition. -/
theorem bounded_runtime (I e C : Nat) (l r : List Symbol) (hspace : 2*e≤C) :
    boundedRun selectorProgram
      ((e+1)*(24*(e+2)^3+12*(e+1)^2+2*e+3*I+12)) (initial I C e l r)=
      (result I C (PNP.SelectedListDecoder.select e I) l r,PNP.SelectorCost.cost I I e) :=
  exact_runtime I e C _ l r hspace (PNP.SelectorCost.initial_bound e I)

/-- All selection transitions are actual moves/writes of an ordinary
three-symbol Mathlib TM0 machine. -/
theorem actual_moves_with_exits (I e C : Nat) (l r : List Symbol) (hspace : 2*e≤C) :
    Executes (Turing.TM0.step (machine (selector pr ar))) (toConfig (initial I C e l r))
      (PNP.SelectorCost.cost I I e)
      (toConfig (result I C (PNP.SelectedListDecoder.select e I) l r)) :=
  executes_toTM0 _ (selects pr ar I e C l r hspace)

@[simp] theorem decode_selectorCode : decodeProgram selectorCode=selectorProgram := by
  simp [selectorCode]

/-- The literal selector is in the existing numerical enumeration without
renumbering any program or introducing a unit-cost arithmetic instruction. -/
theorem code_actual_moves (I e C : Nat) (l r : List Symbol) (hspace : 2*e≤C) :
    Executes (Turing.TM0.step (machine (decodeProgram selectorCode)))
      (toConfig (initial I C e l r)) (PNP.SelectorCost.cost I I e)
      (toConfig (result I C (PNP.SelectedListDecoder.select e I) l r)) := by
  simpa [selectorProgram] using actual_moves_with_exits haltRow haltRow I e C l r hspace

end PNP.BinaryOptionalSelector
