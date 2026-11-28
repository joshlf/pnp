import PNP.DispatchCost
import Mathlib.Tactic.GCongr

/-!
Polynomial upper bounds on the dispatcher's exact branch-count specification
`DispatchCost.cost`, culminating in the uniform quartic bound
`cost e q s ≤ 256 * (e + q + 4) ^ 4`.

These are arithmetic bounds on `DispatchCost.cost`; they become physical
machine-runtime bounds only when paired with the dispatch execution proof.
-/
namespace PNP.DispatchCostBounds
open PNP.DispatchCost PNP.SelectedDispatchCandidate PNP.SelectedListDecoder
open PNP.PromotionSelectorCandidate (headCost)
open PNP.BinaryMachine
set_option maxHeartbeats 4000000

/-- Common size parameter `e + q + 4`, chosen so that `4 ≤ width e q` and every
intermediate operand (`e`, `q`, `r`, `j`, `d`, `u`, `a ≤ 2`, and `c + 2`) is
bounded by `width e q`. -/
def width (e q : Nat) : Nat := e+q+4

/-- Uniform quartic bound on `SelectorCost.cost I I c` whenever `4 ≤ W`,
`c + 2 ≤ W`, and `I ≤ W`. -/
theorem selector_bound (c I W : Nat) (hW : 4≤W) (hc : c+2≤W) (hI : I≤W) :
    PNP.SelectorCost.cost I I c≤32*W^4 := by
  calc
    _ ≤ (c+1)*(24*(c+2)^3+12*(c+1)^2+2*c+3*I+12) := PNP.SelectorCost.initial_bound c I
    _ ≤ W*(24*W^3+12*W^2+2*W+3*W+12) := by gcongr <;> omega
    _ ≤ 32*W^4 := by
      obtain ⟨v,hv⟩ : ∃ v, W=v+4 := ⟨W-4,by omega⟩
      rw [hv]
      nlinarith [Nat.zero_le (v*v),Nat.zero_le (v*v*v),Nat.zero_le (v*v*v*v)]

/-- Quadratic upper bound on `copyCost e I` in terms of `W ≥ max(4, e, I)`. -/
theorem copy_bound (e I W : Nat) (hW : 4≤W) (he : e≤W) (hI : I≤W) :
    copyCost e I≤16*W^2 := by
  have hee := Nat.mul_le_mul he he
  have hei := Nat.mul_le_mul hI he
  have hw := Nat.mul_le_mul_right W hW
  unfold copyCost
  nlinarith

/-- Quadratic upper bound on `firstClear I` in terms of `W ≥ max(4, I)`. -/
theorem clear_bound (I W : Nat) (hW : 4≤W) (hI : I≤W) : firstClear I≤4*W^2 := by
  have hii := Nat.mul_le_mul hI hI
  have hw := Nat.mul_le_mul_right W hW
  simp only [firstClear,PNP.BinaryUnaryClear.First.cost,ite_true]
  nlinarith

/-- Quadratic upper bound on `secondClear d u` in terms of `W ≥ max(4, d, u)`. -/
theorem second_bound (d u W : Nat) (hW : 4≤W) (hd : d≤W) (hu : u≤W) :
    secondClear d u≤8*W^2 := by
  have hw := Nat.mul_le_mul_right W hW
  unfold secondClear
  nlinarith

/-- Quartic upper bound on the outer state-row lookup stage `outer e q`. -/
theorem outer_bound (e q : Nat) :
    outer e q≤32*(width e q)^4+16*(width e q)^2+width e q+5 := by
  have hw : 4≤width e q := by unfold width; omega
  have he : e≤width e q := by unfold width; omega
  have hq : q≤width e q := by unfold width; omega
  have hx := copy_bound e q (width e q) hw he hq
  have hs := selector_bound e q (width e q) hw (by unfold width; omega) hq
  unfold outer
  omega

/-- Quartic upper bound on the inner symbol-lookup stage `inner e q a r`,
using `ha : a ≤ 2` (three tape symbols) and `hr : r ≤ e` (row payload bound). -/
theorem inner_bound (e q a r : Nat) (ha : a≤2) (hr : r≤e) :
    inner e q a r≤64*(width e q)^4+24*(width e q)^2+3*width e q+12 := by
  have hw : 4≤width e q := by unfold width; omega
  have he : e≤width e q := by unfold width; omega
  have hp := outer_bound e q
  have hreset := PNP.BinarySelectorIndexReset.quadratic_bound a q r ha
  have hr' : PNP.BinarySelectorIndexReset.cost a q r≤8*(width e q)^2 :=
    hreset.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold width; omega) _))
  have hs := selector_bound r a (width e q) hw (by unfold width; omega) (by omega)
  unfold inner
  omega

/-- Quartic upper bound on `cleanup e q a r j`, combining `inner_bound` with
the cubic unpair bound and quadratic head-promotion bounds under `a ≤ 2` and
`r, j ≤ e`. -/
theorem cleanup_bound (e q a r j : Nat) (ha : a≤2) (hr : r≤e) (hj : j≤e) :
    cleanup e q a r j≤64*(width e q)^4+24*(width e q)^3+48*(width e q)^2+
      9*width e q+41 := by
  let W := width e q
  have hw : 4≤W := by dsimp [W,width]; omega
  have he : e≤W := by dsimp [W,width]; omega
  have hu : PNP.BinaryUnaryUnpair.cost j≤24*W^3 :=
    (PNP.BinaryUnaryUnpair.cubic_bound j).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [W,width]; omega) _))
  have hsum := PNP.SelectorCost.unpair_sum_le j
  have hd : (Nat.unpair j).1≤W := by omega
  have ho := PNP.BinaryOpcodeClassifier.cost_bound (Nat.unpair j).2
  have hH : headCost j (Nat.unpair j).1 (Nat.unpair j).2≤12*W^2 :=
    (PNP.SelectorCost.headCost_bound j _ _ hsum).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [W,width]; omega) _))
  have hA : headCost a (Nat.unpair j).1 0≤12*W^2 := by
    have hm := Nat.mul_le_mul ha hd
    have hw' := Nat.mul_le_mul_right W hw
    unfold headCost
    nlinarith
  have hi := inner_bound e q a r ha hr
  change inner e q a r≤64*W^4+24*W^2+3*W+12 at hi
  change cleanup e q a r j≤64*W^4+24*W^3+48*W^2+9*W+41
  unfold cleanup
  dsimp only
  omega

/-- Quartic upper bound on the active-branch stage `active e q a r j`, adding
the successor-row copy and selector costs to `cleanup_bound`. -/
theorem active_bound (e q a r j : Nat) (ha : a≤2) (hr : r≤e) (hj : j≤e) :
    active e q a r j≤96*(width e q)^4+24*(width e q)^3+64*(width e q)^2+
      11*width e q+47 := by
  have hw : 4≤width e q := by unfold width; omega
  have he : e≤width e q := by unfold width; omega
  have hd' := Nat.unpair_left_le j
  have hd : (Nat.unpair j).1≤width e q := by omega
  have hc := cleanup_bound e q a r j ha hr hj
  have hx := copy_bound e (Nat.unpair j).1 (width e q) hw he hd
  have hs := selector_bound e (Nat.unpair j).1 (width e q) hw (by unfold width; omega) hd
  unfold active
  dsimp only
  omega

/-- Explicit degree-4 polynomial envelope dominating every branch of
`DispatchCost.cost` as a function of `W = width e q`. -/
def ceiling (W : Nat) : Nat := 96*W^4+24*W^3+72*W^2+12*W+60

/-- Every branch of `DispatchCost.cost e q s` is bounded above by
`ceiling (width e q)`. -/
theorem cost_le_ceiling (e q : Nat) (s : Symbol) : cost e q s≤ceiling (width e q) := by
  have hw : 4≤width e q := by unfold width; omega
  have he : e≤width e q := by unfold width; omega
  have hq : q≤width e q := by unfold width; omega
  have ha := PNP.DecoderResources.symbol_index_le_two s
  have hrow := select_le e q
  unfold cost
  cases h₁ : select e q with
  | zero =>
    have hp := outer_bound e q
    have hf := clear_bound q (width e q) hw hq
    simp only
    unfold ceiling
    omega
  | succ r =>
    have hr : r≤e := by omega
    have hi := inner_bound e q (Encodable.encode s) r ha hr
    have hcell := select_le r (Encodable.encode s)
    dsimp only
    cases h₂ : select r (Encodable.encode s) with
    | zero =>
      have hf := clear_bound (Encodable.encode s) (width e q) hw (by omega)
      simp only
      unfold ceiling
      omega
    | succ j =>
      have hj : j≤e := by omega
      have hd' := Nat.unpair_left_le j
      have hd : (Nat.unpair j).1≤width e q := by omega
      have hc := cleanup_bound e q (Encodable.encode s) r j ha hr hj
      have hz := active_bound e q (Encodable.encode s) r j ha hr hj
      have hf := clear_bound (Nat.unpair j).1 (width e q) hw hd
      dsimp only
      split_ifs
      · unfold ceiling; omega
      · have hu' := select_le e (Nat.unpair j).1
        cases h₃ : select e (Nat.unpair j).1 with
        | zero => simp only; unfold ceiling; omega
        | succ u =>
          have hu : u≤width e q := by omega
          have hg := second_bound (Nat.unpair j).1 u (width e q) hw hd hu
          simp only
          unfold ceiling
          omega
      · unfold ceiling; omega

/-- Uniform fourth-degree bound `cost e q s ≤ 256 * (e + q + 4) ^ 4` for every
program code `e`, state label `q`, and tape symbol `s`. -/
theorem quartic_bound (e q : Nat) (s : Symbol) : cost e q s≤256*(e+q+4)^4 := by
  have hc := cost_le_ceiling e q s
  have he : ceiling (width e q)≤256*(width e q)^4 := by
    unfold ceiling width
    nlinarith [Nat.zero_le ((e+q)*(e+q)),Nat.zero_le ((e+q)*(e+q)*(e+q)),
      Nat.zero_le ((e+q)*(e+q)*(e+q)*(e+q))]
  exact hc.trans he

end PNP.DispatchCostBounds
