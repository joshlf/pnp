import PNP.BinarySelectorDecodeBlocks
import PNP.BinarySelectorRestoration

/-!
# Binary Optional List Selector

Verifies physical execution of the fixed 265-state optional list selector table
(`PNP.PromotionSelectorCandidate.selector`) on every prepared unary index/code
input with scratch capacity `C ≥ 2 * e`.

## Scope and modeling boundaries
- Computes `PNP.SelectedListDecoder.select e I` directly on the three-symbol
  `TM0` tape, restoring all index markers on both exits and distinguishing a
  present `0` payload (port `12`) from out-of-bounds absence (port `15`).
- Assumes the caller supplies a prepared layout (`initial_layout`) with
  sufficient blank scratch `2 * e ≤ C`; preparing or copying caller inputs is
  charged separately to callers.
- Every transition, including inter-block jumps and index restoration, is
  counted in the exact recurrence `PNP.SelectorCost.cost I I e` and bounded by
  an explicit polynomial (`bounded_runtime`).
-/
namespace PNP.BinaryOptionalSelector
open PNP.BinaryMachine PNP.ClockedSearch PNP.PromotionSelectorCandidate
open PNP.BinarySelectorDriver PNP.BinarySelectorDecodeBlocks
open PNP.BinaryUnaryRecord (leftAt)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

variable (pr ar : Row)

/-- Tail-mode promotion exit: steps left from state `138` and returns to the
main loop anchor in `j + k + 2` steps while retaining the `j` consumed index
markers. -/
theorem tail_return (j k C c : Nat) (l r : List Symbol) :
    Executes (step (selector pr ar)) (anchor 138 j k C c l r) (j+k+2)
      (loop j k C c l r) := by
  have hm := anchor_left pr ar 138 7 j k C c l r (by rfl) (by decide)
  simp only [indexWord,List.reverse_append,List.reverse_replicate] at hm
  have h := Executes.next hm
    (PNP.BinarySelectorRestoration.return_loop pr ar j k l (none::region C c r))
  simpa [loop,indexWord,List.append_assoc,Nat.add_assoc] using h

/-- Head-mode promotion exit: steps left from state `264`, restores all `j`
marked index cells, and lands at present-result port `12` in `2 * j + 2` steps. -/
theorem head_return (j C c : Nat) (l r : List Symbol) :
    Executes (step (selector pr ar)) (anchor 264 j 0 C c l r) (2*j+2)
      (final 12 j C c l r) := by
  have hm := anchor_left pr ar 264 9 j 0 C c l r (by rfl) (by decide)
  simp only [indexWord,List.reverse_append,List.reverse_replicate] at hm
  have h := Executes.next hm
    (PNP.BinarySelectorRestoration.restore_present pr ar j 0 l (none::region C c r))
  simpa [final,Nat.add_assoc] using h

/-- One positive tail pass: replaces code `n + 1` with its pairing tail
`(Nat.unpair n).2`, marks one more index bit (`j` to `j + 1`), and returns to
`loop` ready for the next pass inside the same capacity-`C` region. -/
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

/-- Positive head selection: extracts the raw head `(Nat.unpair n).1`, restores
the marked index, and exits via present port `12` even when that head is `0`. -/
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

/-- Output configuration for optional selection result `s`: routes absence
(`s = 0`) to port `15` and a present value `u + 1` to port `12` with raw unary
payload `u = s - 1`, separating control from payload even when `u = 0`. -/
def result (I C s : Nat) (l r : List Symbol) : Config :=
  final (if s=0 then 15 else 12) I C (s-1) l r

/-- Initial prepared selector configuration with unmarked index width `I`,
scratch capacity `C`, and encoded list `e`. -/
def initial (I C e : Nat) (l r : List Symbol) : Config := loop 0 I C e l r

/-- Inductive physical loop invariant: total index width `j + k = I` stays
fixed, current code `c ≤ e` never exceeds the capacity guarantee `2 * e ≤ C`,
and the machine completes in exactly `PNP.SelectorCost.cost I k c` steps. -/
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

/-- End-to-end execution of the fixed 265-state selector on every prepared
unary code/index input (`2 * e ≤ C`); caller exit rows `pr`, `ar` are reached
but not executed. -/
theorem selects (I e C : Nat) (l r : List Symbol) (hspace : 2*e≤C) :
    Executes (step (selector pr ar)) (initial I C e l r) (PNP.SelectorCost.cost I I e)
      (result I C (PNP.SelectedListDecoder.select e I) l r) :=
  selects_from pr ar I 0 I e C e l r (by omega) le_rfl hspace

/-- Explicit expansion of the prepared initial tape layout showing the full
index width `I`, unary code `e`, separators, and trailing scratch `C - e`. -/
theorem initial_layout (I C e : Nat) (l r : List Symbol) :
    initial I C e l r=(0,l,none,List.replicate I (some true)++none::
      (List.replicate e (some true)++none::none::none::(List.replicate (C-e) none++r))) := by
  simp [initial,loop,indexWord,region]

/-- Exact agreement with Mathlib's `Encodable` list numbering for arbitrary
element types `α`: selecting index `I` from `Encodable.encode xs` returns
`Encodable.encode (xs[I]?)`. -/
theorem selects_encode {α : Type*} [Encodable α] (I : Nat) (xs : List α) (C : Nat)
    (l r : List Symbol) (hspace : 2*Encodable.encode xs≤C) :
    Executes (step (selector pr ar)) (initial I C (Encodable.encode xs) l r)
      (PNP.SelectorCost.cost I I (Encodable.encode xs))
      (result I C (Encodable.encode (xs[I]?)) l r) := by
  simpa only [PNP.SelectedListDecoder.select_encode] using
    selects pr ar I (Encodable.encode xs) C l r hspace

/-- Specialization for present entries (`select e I = u + 1`): exits via port
`12` with raw unary payload `u`, including when `u = 0`. -/
theorem selects_present (I e C u : Nat) (l r : List Symbol) (hspace : 2*e≤C)
    (hs : PNP.SelectedListDecoder.select e I=u+1) :
    Executes (step (selector pr ar)) (initial I C e l r) (PNP.SelectorCost.cost I I e)
      (final 12 I C u l r) := by
  simpa [hs,result] using selects pr ar I e C l r hspace

/-- Specialization for out-of-bounds absence (`select e I = 0`): exits via port
`15` with an empty payload field. -/
theorem selects_absent (I e C : Nat) (l r : List Symbol) (hspace : 2*e≤C)
    (hs : PNP.SelectedListDecoder.select e I=0) :
    Executes (step (selector pr ar)) (initial I C e l r) (PNP.SelectorCost.cost I I e)
      (final 15 I C 0 l r) := by
  simpa [hs,result] using selects pr ar I e C l r hspace

/-- Installing halt rows makes both optional-result ports (`12` and `15`)
terminal in `selectorProgram`. -/
@[simp] theorem result_halts (I C s : Nat) (l r : List Symbol) :
    step selectorProgram (result I C s l r)=none := by
  unfold result
  split_ifs <;> rfl

/-- Because the exit head sits on a blank delimiter, `selectorProgram` produces
no standalone Boolean `haltOutput` at either exit port. -/
@[simp] theorem result_output (I C s : Nat) (l r : List Symbol) :
    haltOutput selectorProgram (result I C s l r)=none := by
  unfold result
  split_ifs <;> rfl

/-- Any `boundedRun` of `selectorProgram` with fuel at least
`PNP.SelectorCost.cost I I e` terminates with the exact selection result and
exact step count. -/
theorem exact_runtime (I e C fuel : Nat) (l r : List Symbol) (hspace : 2*e≤C)
    (hf : PNP.SelectorCost.cost I I e≤fuel) :
    boundedRun selectorProgram fuel (initial I C e l r)=
      (result I C (PNP.SelectedListDecoder.select e I) l r,PNP.SelectorCost.cost I I e) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (selects haltRow haltRow I e C l r hspace)
    (result_halts _ _ _ _ _) fuel hf

/-- The explicit quartic-in-`e` (linear-in-`I`) polynomial budget suffices for
the fixed 265-state `selectorProgram` on every prepared input. -/
theorem bounded_runtime (I e C : Nat) (l r : List Symbol) (hspace : 2*e≤C) :
    boundedRun selectorProgram
      ((e+1)*(24*(e+2)^3+12*(e+1)^2+2*e+3*I+12)) (initial I C e l r)=
      (result I C (PNP.SelectedListDecoder.select e I) l r,PNP.SelectorCost.cost I I e) :=
  exact_runtime I e C _ l r hspace (PNP.SelectorCost.initial_bound e I)

/-- All selection transitions execute in the same exact step count under
Mathlib's ordinary three-symbol `Turing.TM0` semantics. -/
theorem actual_moves_with_exits (I e C : Nat) (l r : List Symbol) (hspace : 2*e≤C) :
    Executes (Turing.TM0.step (machine (selector pr ar))) (toConfig (initial I C e l r))
      (PNP.SelectorCost.cost I I e)
      (toConfig (result I C (PNP.SelectedListDecoder.select e I) l r)) :=
  executes_toTM0 _ (selects pr ar I e C l r hspace)

/-- Decoding `selectorCode` recovers `selectorProgram` identically. -/
@[simp] theorem decode_selectorCode : decodeProgram selectorCode=selectorProgram := by
  simp [selectorCode]

/-- The literal 265-state selector resides in the unchanged numerical program
enumeration without renumbering or unit-cost arithmetic instructions. -/
theorem code_actual_moves (I e C : Nat) (l r : List Symbol) (hspace : 2*e≤C) :
    Executes (Turing.TM0.step (machine (decodeProgram selectorCode)))
      (toConfig (initial I C e l r)) (PNP.SelectorCost.cost I I e)
      (toConfig (result I C (PNP.SelectedListDecoder.select e I) l r)) := by
  simpa [selectorProgram] using actual_moves_with_exits haltRow haltRow I e C l r hspace

end PNP.BinaryOptionalSelector
