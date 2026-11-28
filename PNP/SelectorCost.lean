import PNP.PromotionSelectorCandidate
import Mathlib.Tactic.GCongr

/-!
# Optional-Selector Step-Cost Recurrence and Polynomial Bounds

Defines the exact step-cost recurrence `cost I k c` matching the 265-state
optional list selector (`PNP.PromotionSelectorCandidate.selector`) and derives
the uniform polynomial upper bound `initial_bound`.

## Scope and modeling boundaries
- This file proves purely arithmetic bounds on `cost`; the proof that the
  actual 265-state `TM0` machine executes in `cost I I e` transitions lives in
  `PNP.BinaryOptionalSelector`.
-/
namespace PNP.SelectorCost
open PNP.PromotionSelectorCandidate
set_option maxHeartbeats 2000000

/-- Exact remaining physical step count of `PromotionSelectorCandidate.selector`
for total index width `I`, remaining index `k`, and current list code `c`. -/
def cost (I : Nat) : Nat → Nat → Nat
  | 0, 0 => 3*I+5
  | k+1, 0 => 2*I+(I-(k+1))+7
  | 0, n+1 => 3*I+2*(n+1)+11+PNP.BinaryUnaryUnpair.cost n+
      headCost n (Nat.unpair n).1 (Nat.unpair n).2
  | k+1, n+1 => 2*I+2*(n+1)+12+PNP.BinaryUnaryUnpair.cost n+
      tailCost n (Nat.unpair n).1 (Nat.unpair n).2+cost I k (Nat.unpair n).2

/-- Base-case unfolding of `cost I 0 0`. -/
@[simp] theorem cost_zero_zero (I : Nat) : cost I 0 0=3*I+5 := rfl
/-- Empty-list tail-mode unfolding of `cost I (k + 1) 0`. -/
@[simp] theorem cost_succ_zero (I k : Nat) : cost I (k+1) 0=2*I+(I-(k+1))+7 := rfl
/-- Nonempty-list head-mode unfolding of `cost I 0 (n + 1)`. -/
@[simp] theorem cost_zero_succ (I n : Nat) : cost I 0 (n+1)=
    3*I+2*(n+1)+11+PNP.BinaryUnaryUnpair.cost n+
      headCost n (Nat.unpair n).1 (Nat.unpair n).2 := rfl
/-- Nonempty-list tail-mode unfolding of `cost I (k + 1) (n + 1)`. -/
@[simp] theorem cost_succ_succ (I k n : Nat) : cost I (k+1) (n+1)=
    2*I+2*(n+1)+12+PNP.BinaryUnaryUnpair.cost n+
      tailCost n (Nat.unpair n).1 (Nat.unpair n).2+cost I k (Nat.unpair n).2 := rfl

/-- Uniform per-pass cost upper bound `24 * (e + 2)^3 + 12 * (e + 1)^2 + 2 * e + 3 * I + 12`
retaining the physical unary index width `I`. -/
def envelope (e I : Nat) : Nat := 24*(e+2)^3+12*(e+1)^2+2*e+3*I+12

/-- The coordinate sum `(Nat.unpair n).1 + (Nat.unpair n).2` never exceeds `n`. -/
theorem unpair_sum_le (n : Nat) : (Nat.unpair n).1+(Nat.unpair n).2≤n := by
  simpa only [PNP.SquareShell.walk_eq_unpair] using PNP.SquareShell.coordinate_sum_le n

/-- Quadratic bound `headCost n h t ≤ 12 * (n + 2)^2` whenever `h + t ≤ n`. -/
theorem headCost_bound (n h t : Nat) (hs : h+t≤n) : headCost n h t≤12*(n+2)^2 := by
  have hh : h≤n := by omega
  have ht : t≤n := by omega
  calc
    headCost n h t ≤ (2*n+10)*n+4*n+4*n+11 := by unfold headCost; gcongr
    _ ≤ 12*(n+2)^2 := by nlinarith [Nat.zero_le (n*n)]

/-- Quadratic bound `tailCost n h t ≤ 12 * (n + 2)^2` whenever `h + t ≤ n`. -/
theorem tailCost_bound (n h t : Nat) (hs : h+t≤n) : tailCost n h t≤12*(n+2)^2 := by
  have hh : h≤n := by omega
  have ht : t≤n := by omega
  calc
    tailCost n h t ≤ (2*n+2*n+10)*n+4*n+4*n+11 := by unfold tailCost; gcongr
    _ ≤ 12*(n+2)^2 := by nlinarith [Nat.zero_le (n*n)]

private theorem unpair_cost_bound (n e : Nat) (h : n+1≤e) :
    PNP.BinaryUnaryUnpair.cost n≤24*(e+2)^3 := by
  calc
    PNP.BinaryUnaryUnpair.cost n≤24*(n+3)^3 := PNP.BinaryUnaryUnpair.cubic_bound n
    _ ≤ 24*(e+2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private theorem head_bound (n e : Nat) (h : n+1≤e) :
    headCost n (Nat.unpair n).1 (Nat.unpair n).2≤12*(e+1)^2 := by
  calc
    _ ≤ 12*(n+2)^2 := headCost_bound n _ _ (unpair_sum_le n)
    _ ≤ 12*(e+1)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private theorem tail_bound (n e : Nat) (h : n+1≤e) :
    tailCost n (Nat.unpair n).1 (Nat.unpair n).2≤12*(e+1)^2 := by
  calc
    _ ≤ 12*(n+2)^2 := tailCost_bound n _ _ (unpair_sum_le n)
    _ ≤ 12*(e+1)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- Charges each recursive pass of `cost I k c` against one visited list cell
in `SelectedListDecoder.visits c k`, bounded by `envelope e I`. -/
theorem cost_le_visits (e I k c : Nat) (hc : c≤e) (hk : k≤I) :
    cost I k c≤PNP.SelectedListDecoder.visits c k*envelope e I := by
  induction k generalizing c with
  | zero =>
    cases c with
    | zero => simp only [cost,PNP.SelectedListDecoder.visits,Nat.one_mul]; unfold envelope; omega
    | succ n =>
      have hu := unpair_cost_bound n e hc
      have hh := head_bound n e hc
      simp only [cost,PNP.SelectedListDecoder.visits,Nat.one_mul]
      unfold envelope
      omega
  | succ k ih =>
    cases c with
    | zero => simp only [cost,PNP.SelectedListDecoder.visits,Nat.one_mul]; unfold envelope; omega
    | succ n =>
      have hs := unpair_sum_le n
      have hi := ih (Nat.unpair n).2 (by omega) (by omega)
      have hu := unpair_cost_bound n e hc
      have ht := tail_bound n e hc
      have hm : 2*I+2*(n+1)+12+PNP.BinaryUnaryUnpair.cost n+
          tailCost n (Nat.unpair n).1 (Nat.unpair n).2≤envelope e I := by
        unfold envelope
        omega
      simp only [cost,PNP.SelectedListDecoder.visits,PNP.SquareShell.walk_eq_unpair,
        Nat.add_mul,Nat.one_mul]
      omega

/-- Uniform polynomial bound `(e + 1) * envelope e I` for any reachable loop
state (`c ≤ e`, `k ≤ I`). -/
theorem cost_bound (e I k c : Nat) (hc : c≤e) (hk : k≤I) :
    cost I k c≤(e+1)*envelope e I := by
  have hv := PNP.SelectedListDecoder.visits_le_code c k
  exact (cost_le_visits e I k c hc hk).trans
    (Nat.mul_le_mul_right (envelope e I) (by omega))

/-- Explicit initial polynomial bound
`(e + 1) * (24 * (e + 2)^3 + 12 * (e + 1)^2 + 2 * e + 3 * I + 12)` on
`cost I I e` for arbitrary unary index width `I`. -/
theorem initial_bound (e I : Nat) :
    cost I I e≤(e+1)*(24*(e+2)^3+12*(e+1)^2+2*e+3*I+12) :=
  cost_bound e I I e le_rfl le_rfl

end PNP.SelectorCost
