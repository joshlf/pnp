/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.ComparatorCircuitValueRobustnessCore

/-!
# Non-Monotone Comparator Circuits: Structural Bounds, Useful Gates, & Counting (`Gál–Robere '20`)

This module formalizes Sections 2, 3, and 4 (Lemma 6, Remarks 7–8) of Anna Gál and Robert Robere,
*Lower Bounds for (Non-Monotone) Comparator Circuits*, 11th Innovations in Theoretical Computer
Science Conference (ITCS 2020), LIPIcs Vol. 151, pp. 58:1–58:13,
`doi:10.4230/LIPIcs.ITCS.2020.58`, bridged directly to the live fanout-1 comparator model
`PNP.ComparatorCircuitValueRobustnessCore.CompCircuit` (`Cook–Filmus–Lê '14`,
`doi:10.1145/2635822`):

1. **Oriented Sequential Comparator Circuits & Bidirectional `CompCircuit` Equivalence (`Section 1`):**
   - Defines `WireLabel n`, `CompGate w`, and `SeqCompCircuit n w` matching Gál–Robere §2,
     proving wire-permutation equivariance (`evalList_comp_perm`) and backward dependency-cone
     pruning (`exists_connected_equiv_circuit`: every `s`-gate circuit has an equivalent circuit
     with `w' ≤ s' + 1 ≤ s + 1` wires).
   - Proves exact bidirectional semantic equivalence with live
     `ComparatorCircuitValueRobustnessCore.CompCircuit`:
     - `compCircuitToSeq`: exact wire count `C.numWires`, exact gate count `C.gateCount`;
     - `SeqCompCircuit.toCompCircuit`: exact wire count `w`, gate count `≤ C.gateCount`, using
       dynamic wire-permutation tracking to orient arbitrary gates `(a, b)` into standard
       `min`-on-top `CompLayer` comparators.
2. **Useful Gates, Repaired Proposition 4 (`[GR20-E1]`), & Counterexample Witnesses (`Section 2`):**
   - Formalizes `IsUsefulPair`, `IsUsefulGateAt`, and `AllGatesUseful` (Definition 3).
   - Exhibits and kernel-checks two explicit finite counterexamples witnessing the published bug
     in Proposition 4 Case 2 (`[GR20-E1]`): (a) an opposite-orientation next gate `h = (1, 0)`
     wrongly treated as redundant corrupts `x₀ ∧ x₁` to `x₀` at `(true, false)`; (b) omitting
     output-wire redirection corrupts `x₀ ∧ x₁` to `false`.
   - Proves the completely repaired **Proposition 4** (`proposition4_remove_useless_gates`) by
     applying `Equiv.swap i j` to every gate in the suffix AND redirecting output wire `o ↦ swap i j o`,
     preserving wire count `w` and all initial wire labels `C.inits` identically.
   - Proves constant-wire isolation (`allGatesUseful_no_const_wire`) and the §5 single-gate
     constant-rewiring identities.
3. **Theorem 2 (`s ≤ w(w - 1) / 2`) & Bubblesort Sharpness (`Section 3`):**
   - Proves Claim 5 via the `Equiv.swap a b` involution injection on ordered useful pairs
     (`useful_gate_decreases_ordUseful`), yielding **Theorem 2**
     (`theorem2_useful_gates_le_choose`: `C.AllGatesUseful → C.gateCount ≤ w * (w - 1) / 2`).
   - Constructs `bubblesortCircuit w` on `w` wires with exact `w * (w - 1) / 2` gates, proving
     every gate is useful (`bubblesortCircuit_allUseful`) and the network sorts every Boolean
     vector (`bubblesortCircuit_sorts`), establishing exact sharpness of Theorem 2.
4. **Repaired Lemma 6 (`[GR20-E2]`), Remark 7 Gate Counting, & Remark 8 Overlap (`Section 4`):**
   - Incorporates explicit no-op gate slot handling (`PaddedGateSlot w := Option (DistinctPair w)`,
     cardinality `w * (w - 1) + 1`) AND explicit retention of unconnected non-constant wires
     (`retain_nonconst_wires_projection`) to prove **Repaired Lemma 6** (`lemma6_fixed_labeling_count`): for
     every `w ≥ 1` and fixed labeling `I : Fin w → WireLabel n`, at most
     `w * (w * (w - 1) + 1) ^ (w * (w - 1) / 2) ≤ w ^ (w ^ 2 - w + 1) ≤ w ^ (w ^ 2)` Boolean
     functions are computable on `I`.
   - Proves **Remark 7** (`remark7_gate_count_bound`) and its Shannon hard-function corollary
     (`exists_hard_function_comparator_gates`), plus **Remark 8** (`remark8_gate_overlap_witness`):
     for every `k ≥ 2`, an explicit circuit on disjoint `k`-variable blocks `S₀, S₁` whose
     `k(k - 1)/2` bubblesort gates remain simultaneously useful under both `S₀` and `S₁`
     restrictions.
-/

set_option autoImplicit false

namespace PNP.GR20ComparatorCircuitLowerBoundsCore

open PNP.AKS83ComparatorAndHalverCore
open PNP.ComparatorCircuitValueRobustnessCore
open PNP.OracleCircuit (Word)
open Finset

/-! ## Section 1: Oriented Sequential Comparator Circuits & Live `CompCircuit` Equivalence -/

/-- Initial wire label for an `n`-variable non-monotone comparator circuit: Boolean constant,
positive literal `x_v`, or negated literal `¬x_v`. -/
inductive WireLabel (n : Nat) : Type where
  -- Boolean constant wire (`false` or `true`).
  | const (b : Bool) : WireLabel n
  -- Positive input literal `x_v`.
  | pos (v : Fin n) : WireLabel n
  -- Negated input literal `¬x_v`.
  | neg (v : Fin n) : WireLabel n
  deriving DecidableEq, Repr

namespace WireLabel

/-- Evaluates a `WireLabel n` on Boolean input `x : Fin n → Bool`. -/
def eval {n : Nat} (x : Fin n → Bool) : WireLabel n → Bool
  | .const b => b
  | .pos v => x v
  | .neg v => !(x v)

/-- Returns `true` iff the label is a Boolean constant `const b`. -/
def isConst {n : Nat} : WireLabel n → Bool
  | .const _ => true
  | .pos _ => false
  | .neg _ => false

/-- Returns `true` iff the label is a negated literal `neg v`. -/
def isNeg {n : Nat} : WireLabel n → Bool
  | .const _ => false
  | .pos _ => false
  | .neg _ => true

/-- Converts a `WireLabel n` into a live `ComparatorCircuitValueRobustnessCore.WireInit`. -/
def toWireInit {n : Nat} : WireLabel n → WireInit
  | .const b => .const b
  | .pos v => .pos v.1
  | .neg v => .neg v.1

/-- Converts a valid `WireInit` (`w.valid n = true`) into a `WireLabel n`. -/
def ofWireInit (n : Nat) : (w : WireInit) → w.valid n = true → WireLabel n
  | .const b, _ => .const b
  | .pos idx, h => .pos ⟨idx, by simpa [WireInit.valid] using h⟩
  | .neg idx, h => .neg ⟨idx, by simpa [WireInit.valid] using h⟩

/-- Every `WireLabel n` converts to a `WireInit` that is valid for `n` variables. -/
theorem toWireInit_valid {n : Nat} : ∀ l : WireLabel n, l.toWireInit.valid n = true
  | .const _ => rfl
  | .pos v => by simp [toWireInit, WireInit.valid, v.2]
  | .neg v => by simp [toWireInit, WireInit.valid, v.2]

/-- Explicit equivalence `WireLabel n ≃ Bool × Option (Fin n)` witnessing exact cardinality
`2 * (n + 1)`. -/
def equivBoolOption (n : Nat) : WireLabel n ≃ Bool × Option (Fin n) where
  toFun
    | .const b => (b, none)
    | .pos v => (true, some v)
    | .neg v => (false, some v)
  invFun
    | (b, none) => .const b
    | (true, some v) => .pos v
    | (false, some v) => .neg v
  left_inv l := by cases l <;> rfl
  right_inv p := by rcases p with ⟨b, o⟩; cases b <;> cases o <;> rfl

/-- `Fintype` instance on `WireLabel n` induced by `equivBoolOption`. -/
instance instFintype (n : Nat) : Fintype (WireLabel n) :=
  Fintype.ofEquiv (Bool × Option (Fin n)) (equivBoolOption n).symm

/-- Exact cardinality of `WireLabel n` is `2 * (n + 1)`. -/
theorem card_eq (n : Nat) : Fintype.card (WireLabel n) = 2 * (n + 1) := by
  rw [Fintype.card_congr (equivBoolOption n), Fintype.card_prod, Fintype.card_bool,
    Fintype.card_option, Fintype.card_fin]

/-- Restricts a `WireLabel n` by substituting assignment `α` outside variable block `S`. -/
def restrict {n : Nat} (S : Finset (Fin n)) (α : Fin n → Bool) : WireLabel n → WireLabel n
  | .const b => .const b
  | .pos v => if v ∈ S then .pos v else .const (α v)
  | .neg v => if v ∈ S then .neg v else .const (!(α v))

/-- Evaluating a restricted `WireLabel` on `y` equals evaluating the original label on the
combined assignment `fun v => if v ∈ S then y v else α v`. -/
theorem eval_restrict {n : Nat} (S : Finset (Fin n)) (α y : Fin n → Bool) (l : WireLabel n) :
    (l.restrict S α).eval y = l.eval (fun v => if v ∈ S then y v else α v) := by
  cases l with
  | const b => rfl
  | pos v => by_cases hv : v ∈ S <;> simp [restrict, eval, hv]
  | neg v => by_cases hv : v ∈ S <;> simp [restrict, eval, hv]

end WireLabel

/-- Encodes a Boolean input vector `x : Fin n → Bool` as a `Word` (`List Bool`) of length `n`. -/
def finToWord {n : Nat} (x : Fin n → Bool) : Word :=
  (List.finRange n).map x

/-- Exact length of `finToWord x` is `n`. -/
@[simp] theorem finToWord_length {n : Nat} (x : Fin n → Bool) : (finToWord x).length = n := by
  simp [finToWord]

/-- Looking up bit `k < n` in `finToWord x` yields `x ⟨k, hk⟩`. -/
theorem lookup_finToWord {n : Nat} (x : Fin n → Bool) {k : Nat} (hk : k < n) :
    OracleCircuit.lookup (finToWord x) k = x ⟨k, hk⟩ := by
  dsimp only [finToWord, OracleCircuit.lookup]
  rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem_map, List.getElem_finRange]
  rfl

/-- `WireLabel.toWireInit` evaluates identically on `finToWord x` to `WireLabel.eval x`. -/
theorem WireLabel.eval_toWireInit {n : Nat} (x : Fin n → Bool) (l : WireLabel n) :
    l.toWireInit.eval (finToWord x) = l.eval x := by
  cases l with
  | const b => rfl
  | pos v => exact lookup_finToWord x v.2
  | neg v =>
    dsimp only [toWireInit, WireInit.eval, eval]
    rw [lookup_finToWord x v.2]

/-- `WireLabel.ofWireInit` evaluates identically on `x` to `WireInit.eval (finToWord x)`. -/
theorem WireLabel.eval_ofWireInit {n : Nat} (x : Fin n → Bool) (w : WireInit)
    (hw : w.valid n = true) :
    (WireLabel.ofWireInit n w hw).eval x = w.eval (finToWord x) := by
  cases w with
  | const b => rfl
  | pos idx =>
    have hlt : idx < n := by simpa [WireInit.valid] using hw
    exact (lookup_finToWord x hlt).symm
  | neg idx =>
    have hlt : idx < n := by simpa [WireInit.valid] using hw
    dsimp only [ofWireInit, WireInit.eval, eval]
    rw [lookup_finToWord x hlt]

/-- Oriented comparator gate on `w` wires: routes `v andWire && v orWire` to `andWire` and
`v andWire || v orWire` to `orWire`. If `andWire = orWire`, the gate acts as a no-op. -/
structure CompGate (w : Nat) where
  -- Wire receiving the conjunction (`∧`) output.
  andWire : Fin w
  -- Wire receiving the disjunction (`∨`) output.
  orWire : Fin w
  deriving DecidableEq, Repr

namespace CompGate

/-- Applies a single oriented comparator gate `g` to wire vector `v : Fin w → Bool`. -/
def apply {w : Nat} (g : CompGate w) (v : Fin w → Bool) : Fin w → Bool :=
  fun k =>
    if k = g.andWire then v g.andWire && v g.orWire
    else if k = g.orWire then v g.andWire || v g.orWire
    else v k

/-- Applying a diagonal gate `g` (`g.andWire = g.orWire`) is the identity. -/
theorem apply_diag {w : Nat} (g : CompGate w) (h : g.andWire = g.orWire) (v : Fin w → Bool) :
    g.apply v = v := by
  funext k
  dsimp only [apply]
  split_ifs with h1 h2
  · subst h1; rw [← h, Bool.and_self]
  · exact absurd (h2.trans h.symm) h1
  · rfl

/-- Applying a gate `g` to `v` leaves every wire `k ∉ {g.andWire, g.orWire}` unchanged. -/
theorem apply_other {w : Nat} (g : CompGate w) (v : Fin w → Bool) {k : Fin w}
    (h1 : k ≠ g.andWire) (h2 : k ≠ g.orWire) : g.apply v k = v k := by
  simp [apply, h1, h2]

/-- Applying `g` writes `v g.andWire && v g.orWire` to `g.andWire`. -/
@[simp] theorem apply_andWire {w : Nat} (g : CompGate w) (v : Fin w → Bool) :
    g.apply v g.andWire = (v g.andWire && v g.orWire) := by
  simp [apply]

/-- Applying `g` with distinct endpoints writes `v g.andWire || v g.orWire` to `g.orWire`. -/
theorem apply_orWire {w : Nat} (g : CompGate w) (hne : g.andWire ≠ g.orWire) (v : Fin w → Bool) :
    g.apply v g.orWire = (v g.andWire || v g.orWire) := by
  simp [apply, hne.symm]

/-- Every oriented comparator gate is monotone in its input Boolean wire vector. -/
theorem apply_monotone {w : Nat} (g : CompGate w) {u v : Fin w → Bool}
    (huv : ∀ k, u k ≤ v k) : ∀ k, g.apply u k ≤ g.apply v k := by
  intro k
  dsimp only [apply]
  split_ifs
  · have h1 := huv g.andWire; have h2 := huv g.orWire
    cases hu1 : u g.andWire <;> cases hu2 : u g.orWire <;>
      cases hv1 : v g.andWire <;> cases hv2 : v g.orWire <;> simp_all
  · have h1 := huv g.andWire; have h2 := huv g.orWire
    cases hu1 : u g.andWire <;> cases hu2 : u g.orWire <;>
      cases hv1 : v g.andWire <;> cases hv2 : v g.orWire <;> simp_all
  · exact huv k

/-- Section 5 constant-rewiring identity (left constant): fixing `v g.andWire = false` preserves
`(false, v g.orWire)`, while fixing `v g.andWire = true` swaps `(true, v g.orWire)` to
`(v g.orWire, true)`. -/
theorem apply_const_left {w : Nat} (g : CompGate w) (v : Fin w → Bool) :
    (v g.andWire = false → g.apply v = v) ∧
    (v g.andWire = true → g.apply v = v ∘ Equiv.swap g.andWire g.orWire) := by
  constructor
  · intro h0; funext k; dsimp only [apply]
    split_ifs with h1 h2
    · subst h1; simp [h0]
    · subst h2; simp [h0]
    · rfl
  · intro h1; funext k; dsimp only [apply, Function.comp_apply]
    split_ifs with ha hb
    · subst ha; simp [h1, Equiv.swap_apply_left]
    · subst hb; simp [h1, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Section 5 constant-rewiring identity (right constant): fixing `v g.orWire = true` preserves
`(v g.andWire, true)`, while fixing `v g.orWire = false` swaps `(v g.andWire, false)` to
`(false, v g.andWire)`. -/
theorem apply_const_right {w : Nat} (g : CompGate w) (v : Fin w → Bool) :
    (v g.orWire = true → g.apply v = v) ∧
    (v g.orWire = false → g.apply v = v ∘ Equiv.swap g.andWire g.orWire) := by
  constructor
  · intro h1; funext k; dsimp only [apply]
    split_ifs with ha hb
    · subst ha; simp [h1]
    · subst hb; simp [h1]
    · rfl
  · intro h0; funext k; dsimp only [apply, Function.comp_apply]
    split_ifs with ha hb
    · subst ha; simp [h0, Equiv.swap_apply_left]
    · subst hb; simp [h0, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Evaluates a sequence of oriented comparator gates left-to-right on wire vector `v`. -/
def evalList {w : Nat} (gs : List (CompGate w)) (v : Fin w → Bool) : Fin w → Bool :=
  gs.foldl (fun acc g => g.apply acc) v

/-- Evaluating the empty gate list returns `v`. -/
@[simp] theorem evalList_nil {w : Nat} (v : Fin w → Bool) : evalList [] v = v := rfl

/-- Evaluating `g :: gs` applies `g` then evaluates `gs`. -/
@[simp] theorem evalList_cons {w : Nat} (g : CompGate w) (gs : List (CompGate w))
    (v : Fin w → Bool) : evalList (g :: gs) v = evalList gs (g.apply v) := rfl

/-- Evaluating concatenated gate lists composes sequentially. -/
@[simp] theorem evalList_append {w : Nat} (gs₁ gs₂ : List (CompGate w)) (v : Fin w → Bool) :
    evalList (gs₁ ++ gs₂) v = evalList gs₂ (evalList gs₁ v) :=
  List.foldl_append

/-- Sequential gate evaluation is monotone in its input Boolean wire vector. -/
theorem evalList_monotone {w : Nat} (gs : List (CompGate w)) {u v : Fin w → Bool}
    (huv : ∀ k, u k ≤ v k) : ∀ k, evalList gs u k ≤ evalList gs v k := by
  induction gs generalizing u v with
  | nil => exact huv
  | cons g rest ih => exact ih (g.apply_monotone huv)

/-- Relabels both endpoints of gate `g` by wire map `f : Fin w → Fin w'`. -/
def mapWires {w w' : Nat} (f : Fin w → Fin w') (g : CompGate w) : CompGate w' :=
  ⟨f g.andWire, f g.orWire⟩

/-- Permutation equivariance of a single gate: applying `g` to `v ∘ π` agrees with applying
`g.mapWires π` to `v` and then precomposing with `π`. -/
theorem apply_comp_perm {w : Nat} (π : Equiv.Perm (Fin w)) (g : CompGate w) (v : Fin w → Bool) :
    g.apply (v ∘ π) = ((g.mapWires π).apply v) ∘ π := by
  funext k
  dsimp only [apply, mapWires, Function.comp_apply]
  by_cases h1 : k = g.andWire
  · subst h1; simp
  · have h1' : π k ≠ π g.andWire := fun h => h1 (π.injective h)
    by_cases h2 : k = g.orWire
    · subst h2; simp [h1, h1']
    · have h2' : π k ≠ π g.orWire := fun h => h2 (π.injective h)
      simp [h1, h2, h1', h2']

/-- Permutation equivariance of a gate list. -/
theorem evalList_comp_perm {w : Nat} (π : Equiv.Perm (Fin w)) (gs : List (CompGate w))
    (v : Fin w → Bool) :
    evalList gs (v ∘ π) = (evalList (gs.map (mapWires π)) v) ∘ π := by
  induction gs generalizing v with
  | nil => rfl
  | cons g rest ih =>
    simp only [evalList_cons, List.map_cons]
    rw [apply_comp_perm π g v, ih ((g.mapWires π).apply v)]

/-- Specialized transposition equivariance for `σ = Equiv.swap i j`: mapping all gates through `σ`
and evaluating on `v` equals evaluating the original list on `v ∘ σ` and then swapping by `σ`. -/
theorem evalList_map_swap {w : Nat} (i j : Fin w) (gs : List (CompGate w)) (v : Fin w → Bool) :
    evalList (gs.map (mapWires (Equiv.swap i j))) v =
      (evalList gs (v ∘ Equiv.swap i j)) ∘ Equiv.swap i j := by
  have h := evalList_comp_perm (Equiv.swap i j) gs v
  funext k
  have hk := congrFun h (Equiv.swap i j k)
  simpa [Function.comp_apply] using hk.symm

end CompGate

/-- Concrete `n`-variable, `w`-wire non-monotone comparator circuit (`Gál–Robere '20`, §2):
initial literal/constant wire labeling `inits`, ordered gate list `gates`, and designated output
wire `outWire`. -/
structure SeqCompCircuit (n w : Nat) where
  -- Initial literal or constant label for each wire `k : Fin w`.
  inits : Fin w → WireLabel n
  -- Ordered list of oriented comparator gates.
  gates : List (CompGate w)
  -- Designated output wire index.
  outWire : Fin w

namespace SeqCompCircuit

/-- Initial Boolean wire vector of `C` on input `x : Fin n → Bool`. -/
def initVec {n w : Nat} (C : SeqCompCircuit n w) (x : Fin n → Bool) : Fin w → Bool :=
  fun k => (C.inits k).eval x

/-- Final Boolean wire vector of `C` on input `x` after executing all gates in `C.gates`. -/
def evalVec {n w : Nat} (C : SeqCompCircuit n w) (x : Fin n → Bool) : Fin w → Bool :=
  CompGate.evalList C.gates (C.initVec x)

/-- Boolean output computed by `C` on input `x`. -/
def eval {n w : Nat} (C : SeqCompCircuit n w) (x : Fin n → Bool) : Bool :=
  C.evalVec x C.outWire

/-- Number of comparator gates in `C`. -/
def gateCount {n w : Nat} (C : SeqCompCircuit n w) : Nat := C.gates.length

/-- Monotonicity predicate: `C` is monotone iff no wire carries a negated literal. -/
def IsMonotone {n w : Nat} (C : SeqCompCircuit n w) : Prop :=
  ∀ k : Fin w, (C.inits k).isNeg = false

/-- Every monotone comparator circuit computes a monotone Boolean function. -/
theorem eval_monotone_of_isMonotone {n w : Nat} (C : SeqCompCircuit n w) (hM : C.IsMonotone)
    {x y : Fin n → Bool} (hxy : ∀ i, x i ≤ y i) : C.eval x ≤ C.eval y := by
  apply CompGate.evalList_monotone C.gates _ C.outWire
  intro k
  dsimp only [initVec]
  cases hl : C.inits k with
  | const b => exact le_rfl
  | pos v => exact hxy v
  | neg v =>
    have hfalse := hM k
    rw [hl] at hfalse
    exact Bool.noConfusion hfalse

/-- Wire-vector state after executing the first `t` gates of `C`. -/
def prefixVec {n w : Nat} (C : SeqCompCircuit n w) (t : Nat) (x : Fin n → Bool) : Fin w → Bool :=
  CompGate.evalList (C.gates.take t) (C.initVec x)

/-- Restricts all variables outside `S` to assignment `α` in `C`, preserving wires, gates, and
output wire while rewriting external literal wires to constants. -/
def restrict {n w : Nat} (C : SeqCompCircuit n w) (S : Finset (Fin n)) (α : Fin n → Bool) :
    SeqCompCircuit n w where
  inits := fun k => (C.inits k).restrict S α
  gates := C.gates
  outWire := C.outWire

/-- Evaluating `C.restrict S α` on `y` equals evaluating `C` on the patched input. -/
theorem eval_restrict {n w : Nat} (C : SeqCompCircuit n w) (S : Finset (Fin n))
    (α y : Fin n → Bool) :
    (C.restrict S α).eval y = C.eval (fun v => if v ∈ S then y v else α v) := by
  dsimp only [eval, evalVec, restrict]
  have hinit : (fun k => ((C.inits k).restrict S α).eval y) =
      C.initVec (fun v => if v ∈ S then y v else α v) := by
    funext k; exact WireLabel.eval_restrict S α y (C.inits k)
  change CompGate.evalList C.gates (fun k => ((C.inits k).restrict S α).eval y) C.outWire = _
  rw [hinit]

/-- Permutes wire indices of `C` via `π`, preserving gate count and exact Boolean semantics. -/
def permuteWires {n w : Nat} (π : Equiv.Perm (Fin w)) (C : SeqCompCircuit n w) :
    SeqCompCircuit n w where
  inits := C.inits ∘ π.symm
  gates := C.gates.map (CompGate.mapWires π)
  outWire := π C.outWire

/-- Permuting wires preserves exact evaluation on every input `x`. -/
theorem eval_permuteWires {n w : Nat} (π : Equiv.Perm (Fin w)) (C : SeqCompCircuit n w)
    (x : Fin n → Bool) : (C.permuteWires π).eval x = C.eval x := by
  dsimp only [eval, evalVec, permuteWires]
  have hinit : C.initVec x = (fun k => (C.inits (π.symm k)).eval x) ∘ π := by
    funext k; simp [initVec]
  have hperm := CompGate.evalList_comp_perm π C.gates (fun k => (C.inits (π.symm k)).eval x)
  rw [← hinit] at hperm
  exact (congrFun hperm C.outWire).symm

end SeqCompCircuit

/-! ### Backward Dependency Cone & Connected-Wire Pruning (`w' ≤ s' + 1 ≤ s + 1`) -/

/-- Backward dependency cone of wire set `S` through gate sequence `gs`. -/
def backCone {w : Nat} : List (CompGate w) → Finset (Fin w) → Finset (Fin w)
  | [], S => S
  | g :: rest, S =>
    let R := backCone rest S
    if g.andWire ∈ R ∨ g.orWire ∈ R then insert g.andWire (insert g.orWire R) else R

/-- Drops every gate disjoint from the backward dependency cone of `S`. -/
def pruneGates {w : Nat} : List (CompGate w) → Finset (Fin w) → List (CompGate w)
  | [], _ => []
  | g :: rest, S =>
    let R := backCone rest S
    if g.andWire ∈ R ∨ g.orWire ∈ R then g :: pruneGates rest S else pruneGates rest S

/-- `backCone gs S` always contains `S`. -/
theorem subset_backCone {w : Nat} : ∀ (gs : List (CompGate w)) (S : Finset (Fin w)),
    S ⊆ backCone gs S
  | [], _ => Finset.Subset.refl _
  | g :: rest, S => by
    dsimp only [backCone]
    split_ifs
    · exact Finset.Subset.trans (subset_backCone rest S)
        (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _))
    · exact subset_backCone rest S

/-- Every surviving gate in `pruneGates gs S` has both endpoints in `backCone gs S`. -/
theorem pruneGates_endpoints_mem_backCone {w : Nat} :
    ∀ (gs : List (CompGate w)) (S : Finset (Fin w)) (g : CompGate w),
      g ∈ pruneGates gs S → g.andWire ∈ backCone gs S ∧ g.orWire ∈ backCone gs S
  | [], _, _, h => by cases h
  | hd :: rest, S, g, h => by
    dsimp only [pruneGates, backCone] at h ⊢
    split_ifs at h ⊢ with htouch
    · simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · have ih := pruneGates_endpoints_mem_backCone rest S g hmem
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ih.1),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ih.2)⟩
    · exact pruneGates_endpoints_mem_backCone rest S g h

/-- `pruneGates gs S` has length at most `gs.length`. -/
theorem pruneGates_length_le {w : Nat} :
    ∀ (gs : List (CompGate w)) (S : Finset (Fin w)), (pruneGates gs S).length ≤ gs.length
  | [], _ => le_rfl
  | g :: rest, S => by
    dsimp only [pruneGates]
    split_ifs <;> simp only [List.length_cons] <;> have := pruneGates_length_le rest S <;> omega

/-- Exact wire-vs-gate cardinality invariant for the backward cone:
`|backCone gs S| ≤ |S| + (pruneGates gs S).length`. -/
theorem card_backCone_le {w : Nat} :
    ∀ (gs : List (CompGate w)) (S : Finset (Fin w)),
      (backCone gs S).card ≤ S.card + (pruneGates gs S).length
  | [], _ => by simp [backCone, pruneGates]
  | g :: rest, S => by
    have ih := card_backCone_le rest S
    dsimp only [backCone, pruneGates]
    split_ifs with htouch
    · simp only [List.length_cons]
      rcases htouch with ha | hb
      · have h1 : insert g.andWire (insert g.orWire (backCone rest S)) =
            insert g.orWire (backCone rest S) :=
          Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)
        rw [h1]
        have h2 := Finset.card_insert_le g.orWire (backCone rest S)
        omega
      · have h1 : insert g.orWire (backCone rest S) = backCone rest S :=
          Finset.insert_eq_of_mem hb
        rw [h1]
        have h2 := Finset.card_insert_le g.andWire (backCone rest S)
        omega
    · exact ih

/-- Semantic agreement on `S`: if `u` and `v` agree on `backCone gs S`, then `evalList gs u` and
`evalList (pruneGates gs S) v` agree on `S`. -/
theorem evalList_pruneGates_eq_on {w : Nat} :
    ∀ (gs : List (CompGate w)) (S : Finset (Fin w)) (u v : Fin w → Bool),
      (∀ k ∈ backCone gs S, u k = v k) →
      ∀ k ∈ S, CompGate.evalList gs u k = CompGate.evalList (pruneGates gs S) v k
  | [], S, u, v, huv, k, hk => huv k hk
  | g :: rest, S, u, v, huv, k, hk => by
    dsimp only [backCone, pruneGates] at huv ⊢
    split_ifs at huv ⊢ with htouch
    · simp only [CompGate.evalList_cons]
      apply evalList_pruneGates_eq_on rest S (g.apply u) (g.apply v) _ k hk
      intro j hj
      have ha : u g.andWire = v g.andWire := huv g.andWire (Finset.mem_insert_self _ _)
      have hb : u g.orWire = v g.orWire :=
        huv g.orWire (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hj' : u j = v j :=
        huv j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
      dsimp only [CompGate.apply]
      split_ifs <;> simp [ha, hb, hj']
    · simp only [CompGate.evalList_cons]
      apply evalList_pruneGates_eq_on rest S (g.apply u) v _ k hk
      intro j hj
      push Not at htouch
      have hj1 : j ≠ g.andWire := fun h => htouch.1 (h ▸ hj)
      have hj2 : j ≠ g.orWire := fun h => htouch.2 (h ▸ hj)
      rw [g.apply_other u hj1 hj2]
      exact huv j hj

/-- Projects a gate list whose endpoints all lie in `R : Finset (Fin w)` along an order
isomorphism `e : Fin R.card ≃o R`. -/
private def projectGateList {w : Nat} (R : Finset (Fin w)) (e : Fin R.card ≃o R) :
    (gs : List (CompGate w)) → (∀ g ∈ gs, g.andWire ∈ R ∧ g.orWire ∈ R) → List (CompGate R.card)
  | [], _ => []
  | g :: rest, h =>
    have hg := h g (by simp)
    ⟨e.symm ⟨g.andWire, hg.1⟩, e.symm ⟨g.orWire, hg.2⟩⟩ ::
      projectGateList R e rest (fun g' hg' => h g' (by simp [hg']))

private theorem projectGateList_length {w : Nat} (R : Finset (Fin w)) (e : Fin R.card ≃o R) :
    ∀ (gs : List (CompGate w)) (h : ∀ g ∈ gs, g.andWire ∈ R ∧ g.orWire ∈ R),
      (projectGateList R e gs h).length = gs.length
  | [], _ => rfl
  | _ :: rest, h => by
    simp [projectGateList, projectGateList_length R e rest]

private theorem evalList_projectGateList {w : Nat} (R : Finset (Fin w)) (e : Fin R.card ≃o R) :
    ∀ (gs : List (CompGate w)) (h : ∀ g ∈ gs, g.andWire ∈ R ∧ g.orWire ∈ R)
      (v : Fin w → Bool) (r : Fin R.card),
      CompGate.evalList (projectGateList R e gs h) (fun i => v (e i).1) r =
        CompGate.evalList gs v (e r).1
  | [], _, _, _ => rfl
  | g :: rest, h, v, r => by
    simp only [projectGateList, CompGate.evalList_cons]
    have hstep : (CompGate.mk (e.symm ⟨g.andWire, (h g (by simp)).1⟩)
        (e.symm ⟨g.orWire, (h g (by simp)).2⟩)).apply (fun i => v (e i).1) =
        fun i => g.apply v (e i).1 := by
      funext i
      dsimp only [CompGate.apply]
      have ha : (e (e.symm ⟨g.andWire, (h g (by simp)).1⟩)).1 = g.andWire := by simp
      have hb : (e (e.symm ⟨g.orWire, (h g (by simp)).2⟩)).1 = g.orWire := by simp
      rw [ha, hb]
      by_cases h1 : i = e.symm ⟨g.andWire, (h g (by simp)).1⟩
      · simp [h1]
      · have h1' : (e i).1 ≠ g.andWire := fun heq => h1 (by
          apply e.injective; apply Subtype.ext; simpa [ha] using heq)
        by_cases h2 : i = e.symm ⟨g.orWire, (h g (by simp)).2⟩
        · simp [h2]
        · have h2' : (e i).1 ≠ g.orWire := fun heq => h2 (by
            apply e.injective; apply Subtype.ext; simpa [hb] using heq)
          simp [h1, h1', h2, h2']
    rw [hstep]
    exact evalList_projectGateList R e rest (fun g' hg' => h g' (by simp [hg'])) (g.apply v) r

/-- **Connected-Wire Pruning Theorem:** Every `w`-wire, `s`-gate comparator circuit `C` has an
equivalent comparator circuit `C'` with `w'` wires and `s' ≤ s` gates satisfying
`w' ≤ s' + 1 ≤ s + 1`. Consequently, every wire lower bound immediately implies a gate lower bound
without any external connectedness assumption. -/
theorem exists_connected_equiv_circuit {n w : Nat} (C : SeqCompCircuit n w) :
    ∃ (w' : Nat) (C' : SeqCompCircuit n w'),
      w' ≤ C'.gateCount + 1 ∧
      C'.gateCount ≤ C.gateCount ∧
      (∀ x : Fin n → Bool, C'.eval x = C.eval x) := by
  let R := backCone C.gates {C.outWire}
  let e : Fin R.card ≃o R := R.orderIsoOfFin rfl
  let gs' := pruneGates C.gates {C.outWire}
  have hends : ∀ g ∈ gs', g.andWire ∈ R ∧ g.orWire ∈ R :=
    pruneGates_endpoints_mem_backCone C.gates {C.outWire}
  have hout : C.outWire ∈ R := subset_backCone C.gates {C.outWire} (Finset.mem_singleton_self _)
  let C' : SeqCompCircuit n R.card := {
    inits := fun i => C.inits (e i).1
    gates := projectGateList R e gs' hends
    outWire := e.symm ⟨C.outWire, hout⟩
  }
  refine ⟨R.card, C', ?_, ?_, ?_⟩
  · have hlen : C'.gateCount = gs'.length := projectGateList_length R e gs' hends
    have hcard := card_backCone_le C.gates {C.outWire}
    simp only [Finset.card_singleton] at hcard
    dsimp only [R, gs'] at hlen hcard ⊢
    omega
  · have hlen : C'.gateCount = gs'.length := projectGateList_length R e gs' hends
    rw [hlen]
    exact pruneGates_length_le C.gates {C.outWire}
  · intro x
    dsimp only [SeqCompCircuit.eval, SeqCompCircuit.evalVec, C']
    change CompGate.evalList (projectGateList R e gs' hends) (fun i => C.initVec x (e i).1)
        (e.symm ⟨C.outWire, hout⟩) = _
    rw [evalList_projectGateList R e gs' hends (C.initVec x) (e.symm ⟨C.outWire, hout⟩)]
    simp only [OrderIso.apply_symm_apply]
    exact (evalList_pruneGates_eq_on C.gates {C.outWire} (C.initVec x) (C.initVec x)
      (fun _ _ => rfl) C.outWire (Finset.mem_singleton_self _)).symm

/-! ### Exact Bidirectional Equivalence with Live `ComparatorCircuitValueRobustnessCore.CompCircuit` -/

/-- Converts a single parallel `CompLayer w` into its sequential list of active oriented
comparator gates `(i, L.partner i)` for `i < L.partner i`. -/
def compLayerToGates {w : Nat} (L : CompLayer w) : List (CompGate w) :=
  ((List.finRange w).filter fun i => decide (i < L.partner i)).map fun i => ⟨i, L.partner i⟩

/-- Converts a `CompNet w` into a flat sequential list of oriented comparator gates. -/
def compNetToGates {w : Nat} (N : CompNet w) : List (CompGate w) :=
  N.flatMap compLayerToGates

/-- Exact gate count preservation for a single `CompLayer`. -/
theorem compLayerToGates_length {w : Nat} (L : CompLayer w) :
    (compLayerToGates L).length = L.size := by
  dsimp only [compLayerToGates, CompLayer.size]
  rw [List.length_map]
  have hnodup : ((List.finRange w).filter fun i => decide (i < L.partner i)).Nodup :=
    (List.nodup_finRange w).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

/-- Exact gate count preservation for `CompNet`. -/
theorem compNetToGates_length {w : Nat} (N : CompNet w) :
    (compNetToGates N).length = CompNet.size N := by
  induction N with
  | nil => rfl
  | cons L rest _ =>
    simp [compNetToGates, CompNet.size, compLayerToGates_length]

private theorem evalList_compLayer_subset {w : Nat} (L : CompLayer w) :
    ∀ (xs : List (Fin w)), xs.Nodup → (∀ a ∈ xs, a < L.partner a) →
      ∀ (v : Fin w → Bool) (k : Fin w),
        CompGate.evalList (xs.map fun a => ⟨a, L.partner a⟩) v k =
          if k < L.partner k ∧ k ∈ xs then v k && v (L.partner k)
          else if L.partner k < k ∧ L.partner k ∈ xs then v (L.partner k) || v k
          else v k
  | [], _, _, v, k => by simp
  | a :: rest, hnd, hlt, v, k => by
    have ⟨hanot, hnd_rest⟩ := List.nodup_cons.mp hnd
    have ha_lt : a < L.partner a := hlt a (by simp)
    have hrest_lt : ∀ b ∈ rest, b < L.partner b := fun b hb => hlt b (by simp [hb])
    simp only [List.map_cons, CompGate.evalList_cons]
    rw [evalList_compLayer_subset L rest hnd_rest hrest_lt]
    have hpa_ne : L.partner a ≠ a := ne_of_gt ha_lt
    have hinv_a : L.partner (L.partner a) = a := L.involutive a
    have hpa_not_lt : ¬ L.partner a < a := not_lt.mpr (le_of_lt ha_lt)
    by_cases hka : k = a
    · subst hka
      simp [ha_lt, hanot, hpa_not_lt, CompGate.apply]
    · by_cases hkpa : k = L.partner a
      · subst hkpa
        have h_eq : (⟨a, L.partner a⟩ : CompGate w).apply v (L.partner a) = (v a || v (L.partner a)) :=
          CompGate.apply_orWire ⟨a, L.partner a⟩ hpa_ne.symm v
        simp [hinv_a, ha_lt, hpa_not_lt, hanot, h_eq]
      · have hpk_ne_a : L.partner k ≠ a := fun h => hkpa (by rw [← h, L.involutive])
        have hpk_ne_pa : L.partner k ≠ L.partner a := fun h => hka (L.involutive.injective h)
        have h_k : (⟨a, L.partner a⟩ : CompGate w).apply v k = v k :=
          CompGate.apply_other _ v hka hkpa
        have h_pk : (⟨a, L.partner a⟩ : CompGate w).apply v (L.partner k) = v (L.partner k) :=
          CompGate.apply_other _ v hpk_ne_a hpk_ne_pa
        simp [hka, hpk_ne_a, h_k, h_pk]

/-- Sequential evaluation of `compLayerToGates L` equals `L.eval` pointwise. -/
theorem evalList_compLayerToGates {w : Nat} (L : CompLayer w) (v : Fin w → Bool) :
    CompGate.evalList (compLayerToGates L) v = L.eval v := by
  funext k
  dsimp only [compLayerToGates]
  rw [evalList_compLayer_subset L _ ((List.nodup_finRange w).filter _)
    (fun a ha => by simpa using ha) v k, compLayer_eval_bool]
  by_cases h1 : k < L.partner k
  · simp [h1]
  · by_cases h2 : L.partner k < k
    · have hinv : L.partner (L.partner k) = k := L.involutive k
      have hmem : L.partner k ∈ (List.finRange w).filter fun i => decide (i < L.partner i) := by
        simp [hinv, h2]
      simp [h1, h2, hmem]
    · simp [h1, h2]

/-- Sequential evaluation of `compNetToGates N` equals `CompNet.eval N`. -/
theorem evalList_compNetToGates {w : Nat} (N : CompNet w) (v : Fin w → Bool) :
    CompGate.evalList (compNetToGates N) v = CompNet.eval N v := by
  induction N generalizing v with
  | nil => rfl
  | cons L rest ih =>
    simp only [compNetToGates, List.flatMap_cons, CompGate.evalList_append, CompNet.eval_cons]
    rw [evalList_compLayerToGates]
    exact ih (L.eval v)

/-- Translates any well-formed live `ComparatorCircuitValueRobustnessCore.CompCircuit` into an
exact-size `SeqCompCircuit` preserving wire count, gate count, and Boolean semantics. -/
def compCircuitToSeq (C : CompCircuit) (hW : C.WellFormed) :
    SeqCompCircuit C.varCount C.numWires where
  inits := fun k => WireLabel.ofWireInit C.varCount (C.inits k) (hW.2 k)
  gates := compNetToGates C.net
  outWire := C.outWire

/-- Exact gate count equality between `CompCircuit` and `compCircuitToSeq`. -/
theorem compCircuitToSeq_gateCount (C : CompCircuit) (hW : C.WellFormed) :
    (compCircuitToSeq C hW).gateCount = C.gateCount :=
  compNetToGates_length C.net

/-- Exact semantic agreement between `CompCircuit` on `finToWord x` and `compCircuitToSeq` on `x`. -/
theorem compCircuitToSeq_eval (C : CompCircuit) (hW : C.WellFormed) (x : Fin C.varCount → Bool) :
    (compCircuitToSeq C hW).eval x = C.eval (finToWord x) := by
  dsimp only [SeqCompCircuit.eval, SeqCompCircuit.evalVec, CompCircuit.eval, CompCircuit.evalVec,
    compCircuitToSeq]
  have hinit : (fun k => (WireLabel.ofWireInit C.varCount (C.inits k) (hW.2 k)).eval x) =
      C.initVec (finToWord x) := by
    funext k; exact WireLabel.eval_ofWireInit x (C.inits k) (hW.2 k)
  change CompGate.evalList (compNetToGates C.net)
      (fun k => (WireLabel.ofWireInit C.varCount (C.inits k) (hW.2 k)).eval x) C.outWire = _
  rw [hinit, evalList_compNetToGates]

/-- Compiles an arbitrarily oriented gate list into standard `min`-on-top `CompLayer.single`
layers by dynamically tracking the logical-to-physical wire permutation `π`. -/
def compileGatesToCompNet {w : Nat} :
    List (CompGate w) → Equiv.Perm (Fin w) → CompNet w × Equiv.Perm (Fin w)
  | [], π => ([], π)
  | g :: rest, π =>
    let a := π g.andWire
    let b := π g.orWire
    if a < b then
      let res := compileGatesToCompNet rest π
      (CompLayer.single a b :: res.1, res.2)
    else if b < a then
      let res := compileGatesToCompNet rest (π * Equiv.swap g.andWire g.orWire)
      (CompLayer.single b a :: res.1, res.2)
    else
      compileGatesToCompNet rest π

private theorem compLayer_single_size_of_lt {w : Nat} {a b : Fin w} (hab : a < b) :
    (CompLayer.single a b).size = 1 := by
  dsimp only [CompLayer.size, CompLayer.single]
  have hset : Finset.univ.filter (fun i : Fin w => i < Equiv.swap a b i) = {a} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_cases hia : i = a
      · exact hia
      · by_cases hib : i = b
        · subst hib; rw [Equiv.swap_apply_right] at hi; exact absurd hi (not_lt.mpr (le_of_lt hab))
        · rw [Equiv.swap_apply_of_ne_of_ne hia hib] at hi; exact absurd hi (lt_irrefl i)
    · rintro rfl; rw [Equiv.swap_apply_left]; exact hab
  rw [hset, Finset.card_singleton]

private theorem compLayer_single_eval_lt {w : Nat} {a b : Fin w} (hab : a < b)
    (u : Fin w → Bool) (k : Fin w) :
    (CompLayer.single a b).eval u k =
      if k = a then u a && u b
      else if k = b then u a || u b
      else u k := by
  rw [compLayer_eval_bool]
  dsimp only [CompLayer.single]
  by_cases hka : k = a
  · subst hka; simp [Equiv.swap_apply_left, hab]
  · by_cases hkb : k = b
    · have hba : ¬ b < a := not_lt.mpr (le_of_lt hab)
      subst hkb
      simp [Equiv.swap_apply_right, hka, hab, hba]
    · simp [Equiv.swap_apply_of_ne_of_ne hka hkb, hka, hkb]

/-- `compileGatesToCompNet` produces at most `gs.length` comparator gates. -/
theorem compileGatesToCompNet_size_le {w : Nat} :
    ∀ (gs : List (CompGate w)) (π : Equiv.Perm (Fin w)),
      CompNet.size (compileGatesToCompNet gs π).1 ≤ gs.length
  | [], _ => le_rfl
  | g :: rest, π => by
    dsimp only [compileGatesToCompNet]
    split_ifs with h1 h2
    · simp only [CompNet.size, List.map_cons, List.sum_cons, compLayer_single_size_of_lt h1,
        List.length_cons]
      have := compileGatesToCompNet_size_le rest π
      dsimp only [CompNet.size] at this
      omega
    · simp only [CompNet.size, List.map_cons, List.sum_cons, compLayer_single_size_of_lt h2,
        List.length_cons]
      have := compileGatesToCompNet_size_le rest (π * Equiv.swap g.andWire g.orWire)
      dsimp only [CompNet.size] at this
      omega
    · simp only [List.length_cons]
      have := compileGatesToCompNet_size_le rest π; omega

/-- Exact permutation-tracked evaluation invariant for `compileGatesToCompNet`. -/
theorem compileGatesToCompNet_eval {w : Nat} :
    ∀ (gs : List (CompGate w)) (π : Equiv.Perm (Fin w)) (u v : Fin w → Bool),
      (∀ k : Fin w, u (π k) = v k) →
      ∀ k : Fin w,
        CompNet.eval (compileGatesToCompNet gs π).1 u ((compileGatesToCompNet gs π).2 k) =
          CompGate.evalList gs v k
  | [], π, u, v, huv, k => huv k
  | g :: rest, π, u, v, huv, k => by
    dsimp only [compileGatesToCompNet]
    split_ifs with h1 h2
    · simp only [CompNet.eval_cons, CompGate.evalList_cons]
      refine compileGatesToCompNet_eval rest π ((CompLayer.single (π g.andWire) (π g.orWire)).eval u)
        (g.apply v) (fun j => ?_) k
      rw [compLayer_single_eval_lt h1 u (π j)]
      dsimp only [CompGate.apply]
      by_cases hja : j = g.andWire
      · subst hja; simp [huv g.andWire, huv g.orWire]
      · have hja' : π j ≠ π g.andWire := fun h => hja (π.injective h)
        by_cases hjb : j = g.orWire
        · subst hjb; simp [hja, hja', huv g.andWire, huv g.orWire]
        · have hjb' : π j ≠ π g.orWire := fun h => hjb (π.injective h)
          simp [hja, hja', hjb, hjb', huv j]
    · simp only [CompNet.eval_cons, CompGate.evalList_cons]
      refine compileGatesToCompNet_eval rest (π * Equiv.swap g.andWire g.orWire)
        ((CompLayer.single (π g.orWire) (π g.andWire)).eval u) (g.apply v) (fun j => ?_) k
      rw [compLayer_single_eval_lt h2 u ((π * Equiv.swap g.andWire g.orWire) j)]
      dsimp only [CompGate.apply, Equiv.Perm.mul_apply]
      by_cases hja : j = g.andWire
      · subst hja
        simp [Equiv.swap_apply_left, huv g.andWire, huv g.orWire, Bool.and_comm]
      · by_cases hjb : j = g.orWire
        · subst hjb
          have hne : π g.andWire ≠ π g.orWire := ne_of_gt h2
          simp [Equiv.swap_apply_right, hja, hne, huv g.andWire, huv g.orWire, Bool.or_comm]
        · have hja' : π j ≠ π g.andWire := fun h => hja (π.injective h)
          have hjb' : π j ≠ π g.orWire := fun h => hjb (π.injective h)
          simp only [Equiv.swap_apply_of_ne_of_ne hja hjb, hja, hjb, hja', hjb', huv j, ↓reduceIte]
    · simp only [CompGate.evalList_cons]
      have hab_eq : π g.andWire = π g.orWire := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      have hdiag : g.andWire = g.orWire := π.injective hab_eq
      rw [g.apply_diag hdiag v]
      exact compileGatesToCompNet_eval rest π u v huv k

/-- Translates any `SeqCompCircuit n w` into a well-formed live
`ComparatorCircuitValueRobustnessCore.CompCircuit` with exact wire count `w`, gate count `≤ s`,
and identical Boolean evaluation on every `x : Fin n → Bool`. -/
def SeqCompCircuit.toCompCircuit {n w : Nat} (C : SeqCompCircuit n w) : CompCircuit :=
  let compiled := compileGatesToCompNet C.gates 1
  { varCount := n
    numWires := w
    inits := fun k => (C.inits k).toWireInit
    net := compiled.1
    outWire := compiled.2 C.outWire }

/-- `SeqCompCircuit.toCompCircuit` is well-formed, preserves wire count, does not increase gate
count, and evaluates identically to `C`. -/
theorem SeqCompCircuit.toCompCircuit_spec {n w : Nat} (C : SeqCompCircuit n w) :
    C.toCompCircuit.WellFormed ∧
    C.toCompCircuit.varCount = n ∧
    C.toCompCircuit.numWires = w ∧
    C.toCompCircuit.gateCount ≤ C.gateCount ∧
    ∀ x : Fin n → Bool, C.toCompCircuit.eval (finToWord x) = C.eval x := by
  refine ⟨⟨Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ C.outWire)),
      fun k => (C.inits k).toWireInit_valid⟩, rfl, rfl,
    compileGatesToCompNet_size_le C.gates 1, fun x => ?_⟩
  dsimp only [CompCircuit.eval, CompCircuit.evalVec, CompCircuit.initVec, SeqCompCircuit.eval,
    SeqCompCircuit.evalVec, SeqCompCircuit.toCompCircuit]
  exact compileGatesToCompNet_eval C.gates 1
    (fun k => (C.inits k).toWireInit.eval (finToWord x)) (C.initVec x)
    (fun k => (C.inits k).eval_toWireInit x) C.outWire

/-! ## Section 2: Useful Gates, Repaired Proposition 4 (`[GR20-E1]`), & Finite Counterexamples -/

/-- Definition 3 (`Gál–Robere '20`): wire pair `(i, j)` is *useful* under wire-state family
`v : (Fin n → Bool) → (Fin w → Bool)` iff both `(1, 0)` and `(0, 1)` occur on `(v x i, v x j)`. -/
def IsUsefulPair {n w : Nat} (v : (Fin n → Bool) → (Fin w → Bool)) (i j : Fin w) : Prop :=
  (∃ x : Fin n → Bool, v x i = true ∧ v x j = false) ∧
  (∃ y : Fin n → Bool, v y i = false ∧ v y j = true)

/-- Decidability of `IsUsefulPair` over finite input space `Fin n → Bool`. -/
instance instDecidableIsUsefulPair {n w : Nat} (v : (Fin n → Bool) → (Fin w → Bool)) (i j : Fin w) :
    Decidable (IsUsefulPair v i j) := by
  unfold IsUsefulPair; infer_instance

/-- Symmetry of `IsUsefulPair`. -/
theorem isUsefulPair_symm {n w : Nat} {v : (Fin n → Bool) → (Fin w → Bool)} {i j : Fin w} :
    IsUsefulPair v i j ↔ IsUsefulPair v j i :=
  ⟨fun ⟨h1, h2⟩ => ⟨h2.imp fun _ ⟨a, b⟩ => ⟨b, a⟩, h1.imp fun _ ⟨a, b⟩ => ⟨b, a⟩⟩,
   fun ⟨h1, h2⟩ => ⟨h2.imp fun _ ⟨a, b⟩ => ⟨b, a⟩, h1.imp fun _ ⟨a, b⟩ => ⟨b, a⟩⟩⟩

/-- No diagonal pair `(i, i)` is ever useful. -/
theorem not_isUsefulPair_self {n w : Nat} (v : (Fin n → Bool) → (Fin w → Bool)) (i : Fin w) :
    ¬ IsUsefulPair v i i := by
  rintro ⟨⟨x, h1, h2⟩, _⟩
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- Any useful pair `(i, j)` has distinct wires `i ≠ j`. -/
theorem isUsefulPair_ne {n w : Nat} {v : (Fin n → Bool) → (Fin w → Bool)} {i j : Fin w}
    (h : IsUsefulPair v i j) : i ≠ j := by
  rintro rfl; exact not_isUsefulPair_self v i h

/-- Gate at index `t < C.gates.length` is *useful* iff its wire pair is useful immediately before
executing gate `t`. -/
def IsUsefulGateAt {n w : Nat} (C : SeqCompCircuit n w) (t : Nat) (ht : t < C.gates.length) : Prop :=
  IsUsefulPair (C.prefixVec t) (C.gates[t]'ht).andWire (C.gates[t]'ht).orWire

/-- Circuit `C` has *all gates useful* iff every gate index `t < C.gates.length` is useful. -/
def SeqCompCircuit.AllGatesUseful {n w : Nat} (C : SeqCompCircuit n w) : Prop :=
  ∀ (t : Nat) (ht : t < C.gates.length), IsUsefulGateAt C t ht

/-- Decidability of `AllGatesUseful` on finite circuits (computable, `Classical.choice`-free). -/
instance instDecidableAllGatesUseful {n w : Nat} (C : SeqCompCircuit n w) :
    Decidable C.AllGatesUseful := by
  unfold SeqCompCircuit.AllGatesUseful IsUsefulGateAt
  exact decidable_of_iff (∀ t : Fin C.gates.length,
    IsUsefulPair (C.prefixVec t.1) (C.gates[t.1]'t.2).andWire (C.gates[t.1]'t.2).orWire)
    ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t.1 t.2⟩

/-- Explicit finite counterexample witnessing the published Proposition 4 Case 2 bug (`[GR20-E1]`):
3 wires `[x₀, 0, x₁]`, gates `[(0, 1), (1, 0), (0, 2)]`, output wire `0`.
Gate `(0, 1)` is Case-2 useless (`(x₀, 0)` is never `(0, 1)`), and the next gate `h = (1, 0)` has
opposite orientation on `{0, 1}`. The circuit computes `x₀ ∧ x₁`. -/
def gr20E1Counterexample : SeqCompCircuit 2 3 where
  inits
    | ⟨0, _⟩ => .pos ⟨0, by decide⟩
    | ⟨1, _⟩ => .const false
    | ⟨2, _⟩ => .pos ⟨1, by decide⟩
  gates := [⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩,
            ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩,
            ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩]
  outWire := ⟨0, by decide⟩

/-- Result of the published naive Case-2 rule on `gr20E1Counterexample`: removes useless `(0, 1)`,
erroneously drops opposite-orientation same-pair gate `h = (1, 0)` as redundant, and rewires the
next gate `(0, 2)` on wire `0` to `(1, 2)` while keeping output wire `0`. -/
def gr20E1NaiveBroken : SeqCompCircuit 2 3 where
  inits := gr20E1Counterexample.inits
  gates := [⟨⟨1, by decide⟩, ⟨2, by decide⟩⟩]
  outWire := ⟨0, by decide⟩

/-- Second counterexample witnessing omitted output-wire redirection in Proposition 4 Case 2:
3 wires `[x₀, 0, x₁]`, gates `[(0, 1), (1, 2)]`, output wire `1` computes `x₀ ∧ x₁`. -/
def gr20E1OutWireCounterexample : SeqCompCircuit 2 3 where
  inits := gr20E1Counterexample.inits
  gates := [⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨1, by decide⟩, ⟨2, by decide⟩⟩]
  outWire := ⟨1, by decide⟩

/-- Result of dropping `(0, 1)` and swapping wire `1 ↔ 0` on `(1, 2)` without redirecting
`outWire := 1 ↦ 0`: produces constant `false` instead of `x₀ ∧ x₁`. -/
def gr20E1OutWireNaiveBroken : SeqCompCircuit 2 3 where
  inits := gr20E1Counterexample.inits
  gates := [⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩]
  outWire := ⟨1, by decide⟩

/-- Repaired Case-2 elimination step at gate `t` (`g = (i, j)`): deletes gate `t`, maps every
subsequent gate through `Equiv.swap i j`, and redirects `outWire ↦ Equiv.swap i j outWire`. -/
def repairedCase2Elim {n w : Nat} (C : SeqCompCircuit n w) (t : Nat) (ht : t < C.gates.length) :
    SeqCompCircuit n w :=
  let g := C.gates[t]'ht
  let σ := Equiv.swap g.andWire g.orWire
  { inits := C.inits
    gates := C.gates.take t ++ (C.gates.drop (t + 1)).map (CompGate.mapWires σ)
    outWire := σ C.outWire }

/-- Concrete result of applying two repaired Case-2 steps to `gr20E1Counterexample`:
first eliminates `(0, 1)` mapping suffix `[(1, 0), (0, 2)] ↦ [(0, 1), (1, 2)]` and `outWire = 1`;
second eliminates `(0, 1)` mapping suffix `[(1, 2)] ↦ [(0, 2)]` and `outWire = 0`. -/
def gr20E1RepairedOnce : SeqCompCircuit 2 3 :=
  repairedCase2Elim gr20E1Counterexample 0 (by decide)

/-- Fully reduced all-useful circuit obtained after the second repaired Case-2 step on
`gr20E1Counterexample`. -/
def gr20E1RepairedFinal : SeqCompCircuit 2 3 :=
  repairedCase2Elim gr20E1RepairedOnce 0 (by decide)

/-- Kernel-checked choice-free witness (`[GR20-E1]` Part 1): `gr20E1Counterexample` computes
`x₀ ∧ x₁`, whereas `gr20E1NaiveBroken` corrupts it to `x₀` and disagrees on `(true, false)`. -/
theorem gr20E1_naive_corrupts_witness :
    (∀ x : Fin 2 → Bool, gr20E1Counterexample.eval x = (x ⟨0, by decide⟩ && x ⟨1, by decide⟩)) ∧
    (∀ x : Fin 2 → Bool, gr20E1NaiveBroken.eval x = x ⟨0, by decide⟩) ∧
    (let xBad : Fin 2 → Bool := fun i => decide (i.1 = 0)
     gr20E1Counterexample.eval xBad = false ∧ gr20E1NaiveBroken.eval xBad = true) := by
  decide

/-- Kernel-checked choice-free witness (`[GR20-E1]` Part 2): omitting output-wire redirection on
`gr20E1OutWireCounterexample` corrupts `x₀ ∧ x₁` to `false` at `(true, true)`. -/
theorem gr20E1_missing_outWire_witness :
    (∀ x : Fin 2 → Bool, gr20E1OutWireCounterexample.eval x = (x ⟨0, by decide⟩ && x ⟨1, by decide⟩)) ∧
    (∀ x : Fin 2 → Bool, gr20E1OutWireNaiveBroken.eval x = false) ∧
    (let xBad : Fin 2 → Bool := fun _ => true
     gr20E1OutWireCounterexample.eval xBad = true ∧ gr20E1OutWireNaiveBroken.eval xBad = false) := by
  decide

/-- Kernel-checked choice-free witness (`[GR20-E1]` Repair): `repairedCase2Elim` preserves exact
semantics at every step and terminates in the 1-gate all-useful circuit `gr20E1RepairedFinal`. -/
theorem gr20E1_repaired_sound_witness :
    (∀ x : Fin 2 → Bool, gr20E1RepairedOnce.eval x = gr20E1Counterexample.eval x) ∧
    (∀ x : Fin 2 → Bool, gr20E1RepairedFinal.eval x = gr20E1Counterexample.eval x) ∧
    gr20E1RepairedFinal.gateCount = 1 ∧
    gr20E1RepairedFinal.AllGatesUseful := by
  decide

/-- Case 1 elimination (deleting a no-op useless gate at index `t`) preserves exact evaluation. -/
private theorem elim_case1_sound {n w : Nat} (C : SeqCompCircuit n w) (t : Nat)
    (ht : t < C.gates.length)
    (h1 : ∀ x : Fin n → Bool,
      ¬ (C.prefixVec t x (C.gates[t]'ht).andWire = true ∧
         C.prefixVec t x (C.gates[t]'ht).orWire = false)) :
    let C' : SeqCompCircuit n w := {
      inits := C.inits
      gates := C.gates.take t ++ C.gates.drop (t + 1)
      outWire := C.outWire
    }
    C'.gates.length < C.gates.length ∧ ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  dsimp only
  have hsplit : C.gates = C.gates.take t ++ (C.gates[t]'ht) :: C.gates.drop (t + 1) := by
    have h1' := (List.take_append_drop t C.gates).symm
    rw [List.drop_eq_getElem_cons ht] at h1'
    exact h1'
  constructor
  · have hlen := congrArg List.length hsplit
    simp only [List.length_append, List.length_cons] at hlen ⊢
    omega
  · intro x
    dsimp only [SeqCompCircuit.eval, SeqCompCircuit.evalVec]
    conv_rhs => rw [hsplit]
    simp only [CompGate.evalList_append, CompGate.evalList_cons]
    have hnoop : (C.gates[t]'ht).apply (C.prefixVec t x) = C.prefixVec t x := by
      funext k
      dsimp only [CompGate.apply]
      have hx := h1 x
      split_ifs with ha hb
      · subst ha
        cases ha' : C.prefixVec t x (C.gates[t]'ht).andWire <;>
          cases hb' : C.prefixVec t x (C.gates[t]'ht).orWire
        · rfl
        · rfl
        · exact absurd ⟨ha', hb'⟩ hx
        · rfl
      · subst hb
        cases ha' : C.prefixVec t x (C.gates[t]'ht).andWire <;>
          cases hb' : C.prefixVec t x (C.gates[t]'ht).orWire
        · rfl
        · rfl
        · exact absurd ⟨ha', hb'⟩ hx
        · rfl
      · rfl
    change CompGate.evalList (C.gates.drop (t + 1)) (C.prefixVec t x) C.outWire =
      CompGate.evalList (C.gates.drop (t + 1)) ((C.gates[t]'ht).apply (C.prefixVec t x)) C.outWire
    rw [hnoop]

/-- Repaired Case 2 elimination (`repairedCase2Elim`, `[GR20-E1]`): when `(0, 1)` never occurs on
`(g.andWire, g.orWire)`, removing `g`, applying `Equiv.swap g.andWire g.orWire` to all suffix gates,
and redirecting `outWire` strictly decreases gate count and preserves exact semantics on every input. -/
theorem repairedCase2Elim_sound {n w : Nat} (C : SeqCompCircuit n w) (t : Nat)
    (ht : t < C.gates.length)
    (h2 : ∀ x : Fin n → Bool,
      ¬ (C.prefixVec t x (C.gates[t]'ht).andWire = false ∧
         C.prefixVec t x (C.gates[t]'ht).orWire = true)) :
    (repairedCase2Elim C t ht).gates.length < C.gates.length ∧
    (repairedCase2Elim C t ht).inits = C.inits ∧
    ∀ x : Fin n → Bool, (repairedCase2Elim C t ht).eval x = C.eval x := by
  have hsplit : C.gates = C.gates.take t ++ (C.gates[t]'ht) :: C.gates.drop (t + 1) := by
    have h1' := (List.take_append_drop t C.gates).symm
    rw [List.drop_eq_getElem_cons ht] at h1'
    exact h1'
  refine ⟨?_, rfl, ?_⟩
  · dsimp only [repairedCase2Elim]
    have hlen := congrArg List.length hsplit
    simp only [List.length_append, List.length_map, List.length_cons] at hlen ⊢
    omega
  · intro x
    let g := C.gates[t]'ht
    let σ := Equiv.swap g.andWire g.orWire
    have hswap : g.apply (C.prefixVec t x) = C.prefixVec t x ∘ σ := by
      funext k
      dsimp only [CompGate.apply, Function.comp_apply, σ]
      have hx := h2 x
      by_cases ha : k = g.andWire
      · subst ha
        simp only [↓reduceIte, Equiv.swap_apply_left]
        cases ha' : C.prefixVec t x g.andWire <;> cases hb' : C.prefixVec t x g.orWire
        · rfl
        · exact absurd ⟨ha', hb'⟩ hx
        · rfl
        · rfl
      · by_cases hb : k = g.orWire
        · subst hb
          simp only [ha, ↓reduceIte, Equiv.swap_apply_right]
          cases ha' : C.prefixVec t x g.andWire <;> cases hb' : C.prefixVec t x g.orWire
          · rfl
          · exact absurd ⟨ha', hb'⟩ hx
          · rfl
          · rfl
        · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
    dsimp only [repairedCase2Elim, SeqCompCircuit.eval, SeqCompCircuit.evalVec]
    conv_rhs => rw [hsplit]
    simp only [CompGate.evalList_append, CompGate.evalList_cons]
    change CompGate.evalList ((C.gates.drop (t + 1)).map (CompGate.mapWires σ))
        (C.prefixVec t x) (σ C.outWire) =
      CompGate.evalList (C.gates.drop (t + 1)) (g.apply (C.prefixVec t x)) C.outWire
    rw [CompGate.evalList_map_swap g.andWire g.orWire (C.gates.drop (t + 1)) (C.prefixVec t x)]
    dsimp only [Function.comp_apply, σ]
    rw [Equiv.swap_apply_self, hswap]

/-- **Repaired Proposition 4 (`Gál–Robere '20`, incorporating `[GR20-E1]`):**
Every `n`-variable, `w`-wire comparator circuit `C` has an equivalent comparator circuit `C'` on
the **exact same `w` wires and exact same initial labeling `C.inits`** with `C'.gateCount ≤ C.gateCount`
such that every gate in `C'` is useful (`C'.AllGatesUseful`). -/
theorem proposition4_remove_useless_gates {n w : Nat} (C : SeqCompCircuit n w) :
    ∃ C' : SeqCompCircuit n w,
      C'.inits = C.inits ∧
      C'.gateCount ≤ C.gateCount ∧
      C'.AllGatesUseful ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  suffices h : ∀ (s : Nat) (D : SeqCompCircuit n w), D.gates.length ≤ s →
      ∃ D' : SeqCompCircuit n w,
        D'.inits = D.inits ∧
        D'.gates.length ≤ D.gates.length ∧
        D'.AllGatesUseful ∧
        ∀ x : Fin n → Bool, D'.eval x = D.eval x from
    h C.gates.length C le_rfl
  intro s
  induction s with
  | zero =>
    intro D hlen
    refine ⟨D, rfl, le_rfl, ?_, fun _ => rfl⟩
    intro t ht; omega
  | succ s ih =>
    intro D hlen
    by_cases hall : D.AllGatesUseful
    · exact ⟨D, rfl, le_rfl, hall, fun _ => rfl⟩
    · have hex : ∃ t : Fin D.gates.length, ¬ IsUsefulGateAt D t.1 t.2 := by
        by_contra hnone
        push Not at hnone
        exact hall (fun t ht => hnone ⟨t, ht⟩)
      rcases hex with ⟨⟨t, ht⟩, hnot⟩
      dsimp only [IsUsefulGateAt, IsUsefulPair] at hnot
      have hcases : (∀ x, ¬ (D.prefixVec t x (D.gates[t]'ht).andWire = true ∧
            D.prefixVec t x (D.gates[t]'ht).orWire = false)) ∨
          (∀ y, ¬ (D.prefixVec t y (D.gates[t]'ht).andWire = false ∧
            D.prefixVec t y (D.gates[t]'ht).orWire = true)) := by
        by_cases h1 : ∃ x, D.prefixVec t x (D.gates[t]'ht).andWire = true ∧
            D.prefixVec t x (D.gates[t]'ht).orWire = false
        · right; intro y hy; exact hnot ⟨h1, ⟨y, hy⟩⟩
        · left; push Not at h1; exact fun x hx => h1 x hx.1 hx.2
      rcases hcases with h1 | h2
      · have hstep := elim_case1_sound D t ht h1
        let D₁ : SeqCompCircuit n w := {
          inits := D.inits
          gates := D.gates.take t ++ D.gates.drop (t + 1)
          outWire := D.outWire
        }
        have hD₁_len : D₁.gates.length ≤ s := by
          have := hstep.1; dsimp only [D₁] at this ⊢; omega
        obtain ⟨D', hin, hle', hu', hev'⟩ := ih D₁ hD₁_len
        exact ⟨D', hin, Nat.le_trans hle' (le_of_lt hstep.1), hu',
          fun x => (hev' x).trans (hstep.2 x)⟩
      · have hstep := repairedCase2Elim_sound D t ht h2
        let D₁ := repairedCase2Elim D t ht
        have hD₁_len : D₁.gates.length ≤ s := by
          have := hstep.1; dsimp only [D₁] at this ⊢; omega
        obtain ⟨D', hin, hle', hu', hev'⟩ := ih D₁ hD₁_len
        exact ⟨D', hin.trans hstep.2.1, Nat.le_trans hle' (le_of_lt hstep.1), hu',
          fun x => (hev' x).trans (hstep.2.2 x)⟩

/-- **Constant-Wire Isolation Lemma:** In any circuit whose gates are all useful, no gate ever
touches a wire whose initial label is a Boolean constant (`const b`), and every constant-labeled
wire retains its constant value throughout execution. -/
theorem allGatesUseful_no_const_wire {n w : Nat} (C : SeqCompCircuit n w) (hU : C.AllGatesUseful) :
    (∀ (t : Nat) (ht : t < C.gates.length),
      (C.inits (C.gates[t]'ht).andWire).isConst = false ∧
      (C.inits (C.gates[t]'ht).orWire).isConst = false) ∧
    (∀ (k : Fin w) (b : Bool), C.inits k = .const b → ∀ x : Fin n → Bool, C.evalVec x k = b) := by
  have hprefix : ∀ (m : Nat) (hm : m ≤ C.gates.length),
      (∀ (t : Nat) (ht : t < m),
        let ht' : t < C.gates.length := Nat.lt_of_lt_of_le ht hm
        (C.inits (C.gates[t]'ht').andWire).isConst = false ∧
        (C.inits (C.gates[t]'ht').orWire).isConst = false) ∧
      (∀ (k : Fin w) (b : Bool), C.inits k = .const b → ∀ x : Fin n → Bool, C.prefixVec m x k = b) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun t ht => by omega, fun k b hkb x => ?_⟩
      simp [SeqCompCircuit.prefixVec, SeqCompCircuit.initVec, hkb, WireLabel.eval]
    | succ m ih =>
      intro hm
      have ⟨hprev_g, hprev_v⟩ := ih (by omega)
      have hm_lt : m < C.gates.length := hm
      set g := C.gates[m]'hm_lt
      have hgm : IsUsefulPair (C.prefixVec m) g.andWire g.orWire := hU m hm_lt
      have hand_nc : (C.inits g.andWire).isConst = false := by
        cases hl : C.inits g.andWire with
        | const b =>
          cases b
          · rcases hgm.1 with ⟨x, hx1, _⟩
            rw [hprev_v g.andWire false hl x] at hx1; exact Bool.noConfusion hx1
          · rcases hgm.2 with ⟨y, hy1, _⟩
            rw [hprev_v g.andWire true hl y] at hy1; exact Bool.noConfusion hy1
        | pos _ => rfl
        | neg _ => rfl
      have hor_nc : (C.inits g.orWire).isConst = false := by
        cases hl : C.inits g.orWire with
        | const b =>
          cases b
          · rcases hgm.2 with ⟨y, _, hy2⟩
            rw [hprev_v g.orWire false hl y] at hy2; exact Bool.noConfusion hy2
          · rcases hgm.1 with ⟨x, _, hx2⟩
            rw [hprev_v g.orWire true hl x] at hx2; exact Bool.noConfusion hx2
        | pos _ => rfl
        | neg _ => rfl
      refine ⟨fun t ht => ?_, fun k b hkb x => ?_⟩
      · by_cases htm : t < m
        · exact hprev_g t htm
        · have heq : t = m := by omega
          subst heq; exact ⟨hand_nc, hor_nc⟩
      · have hne1 : k ≠ g.andWire := fun h => by
          rw [← h, hkb] at hand_nc; exact Bool.noConfusion hand_nc
        have hne2 : k ≠ g.orWire := fun h => by
          rw [← h, hkb] at hor_nc; exact Bool.noConfusion hor_nc
        dsimp only [SeqCompCircuit.prefixVec]
        rw [List.take_succ_eq_append_getElem hm_lt, CompGate.evalList_append]
        change CompGate.evalList [g] (C.prefixVec m x) k = b
        simp only [CompGate.evalList_cons, CompGate.evalList_nil]
        rw [g.apply_other _ hne1 hne2]
        exact hprev_v k b hkb x
  have hfull := hprefix C.gates.length le_rfl
  refine ⟨hfull.1, fun k b hkb x => ?_⟩
  have hv := hfull.2 k b hkb x
  simpa [SeqCompCircuit.prefixVec, SeqCompCircuit.evalVec] using hv

/-! ## Section 3: Theorem 2 (`s ≤ w(w - 1) / 2`) & Bubblesort Sharpness -/

/-- Set of ordered useful wire pairs `(i, j) ∈ Fin w × Fin w` under wire-state family `v`. -/
def ordUsefulPairs {n w : Nat} (v : (Fin n → Bool) → (Fin w → Bool)) : Finset (Fin w × Fin w) :=
  Finset.univ.filter fun p => IsUsefulPair v p.1 p.2

/-- **Claim 5 (`Gál–Robere '20`, Left-Hand Cases):** If applying gate `g = (a, b)` creates a new
useful pair `(α, d)` with `α ∈ {a, b}` and `d ∉ {a, b}`, then swapping `a ↔ b` yields a pair
`(swap a b α, d)` that was useful *before* `g` and is no longer useful *after* `g`. -/
private theorem claim5_left_swap {n w : Nat} (v : (Fin n → Bool) → (Fin w → Bool))
    (g : CompGate w) (hne : g.andWire ≠ g.orWire) {c d : Fin w}
    (hc : c = g.andWire ∨ c = g.orWire) (hd1 : d ≠ g.andWire) (hd2 : d ≠ g.orWire)
    (hnew : IsUsefulPair (fun x => g.apply (v x)) c d)
    (hold : ¬ IsUsefulPair v c d) :
    IsUsefulPair v (Equiv.swap g.andWire g.orWire c) d ∧
    ¬ IsUsefulPair (fun x => g.apply (v x)) (Equiv.swap g.andWire g.orWire c) d := by
  let a := g.andWire; let b := g.orWire
  have hvd : ∀ x, g.apply (v x) d = v x d := fun x => g.apply_other (v x) hd1 hd2
  rcases hc with rfl | rfl
  · rw [Equiv.swap_apply_left]
    rcases hnew with ⟨⟨x, hxa, hxd⟩, ⟨y, hya, hyd⟩⟩
    dsimp only at hxa hxd hya hyd
    rw [g.apply_andWire, Bool.and_eq_true] at hxa
    rw [hvd] at hxd hyd
    rw [g.apply_andWire] at hya
    have hvya : v y a = true := by
      cases h : v y a
      · exact absurd ⟨⟨x, hxa.1, hxd⟩, ⟨y, h, hyd⟩⟩ hold
      · rfl
    have hvyb : v y b = false := by
      rw [hvya, Bool.true_and] at hya; exact hya
    refine ⟨⟨⟨x, hxa.2, hxd⟩, ⟨y, hvyb, hyd⟩⟩, ?_⟩
    rintro ⟨_, ⟨z, hzb, hzd⟩⟩
    dsimp only at hzb hzd
    rw [g.apply_orWire hne, Bool.or_eq_false_iff] at hzb
    rw [hvd] at hzd
    exact hold ⟨⟨x, hxa.1, hxd⟩, ⟨z, hzb.1, hzd⟩⟩
  · rw [Equiv.swap_apply_right]
    rcases hnew with ⟨⟨x, hxb, hxd⟩, ⟨y, hyb, hyd⟩⟩
    dsimp only at hxb hxd hyb hyd
    rw [g.apply_orWire hne] at hxb
    rw [g.apply_orWire hne, Bool.or_eq_false_iff] at hyb
    rw [hvd] at hxd hyd
    have hvxb : v x b = false := by
      cases h : v x b
      · rfl
      · exact absurd ⟨⟨x, h, hxd⟩, ⟨y, hyb.2, hyd⟩⟩ hold
    have hvxa : v x a = true := by
      rw [hvxb, Bool.or_false] at hxb; exact hxb
    refine ⟨⟨⟨x, hvxa, hxd⟩, ⟨y, hyb.1, hyd⟩⟩, ?_⟩
    rintro ⟨⟨z, hza, hzd⟩, _⟩
    dsimp only at hza hzd
    rw [g.apply_andWire, Bool.and_eq_true] at hza
    rw [hvd] at hzd
    exact hold ⟨⟨z, hza.2, hzd⟩, ⟨y, hyb.2, hyd⟩⟩

/-- **Claim 5 (Unified Involution Form):** Applying a useful gate `g = (a, b)` kills both `(a, b)`
and `(b, a)`, and maps every newly created useful ordered pair `(c, d)` injectively via
`(swap a b c, swap a b d)` into previously useful pairs destroyed by `g` outside `{(a, b), (b, a)}`. -/
theorem claim5_swap_injection {n w : Nat} (v : (Fin n → Bool) → (Fin w → Bool)) (g : CompGate w)
    (hg : IsUsefulPair v g.andWire g.orWire) :
    let u := fun x => g.apply (v x)
    let σ := Equiv.swap g.andWire g.orWire
    (¬ IsUsefulPair u g.andWire g.orWire ∧ ¬ IsUsefulPair u g.orWire g.andWire) ∧
    ∀ p : Fin w × Fin w,
      p ∈ ordUsefulPairs u \ ordUsefulPairs v →
      (σ p.1, σ p.2) ∈ (ordUsefulPairs v \ ordUsefulPairs u) \ {(g.andWire, g.orWire), (g.orWire, g.andWire)} := by
  have hne : g.andWire ≠ g.orWire := isUsefulPair_ne hg
  have hkill_ab : ¬ IsUsefulPair (fun x => g.apply (v x)) g.andWire g.orWire := by
    rintro ⟨⟨x, h1, h2⟩, _⟩
    dsimp only at h1 h2
    rw [g.apply_andWire, Bool.and_eq_true] at h1
    rw [g.apply_orWire hne, Bool.or_eq_false_iff] at h2
    rw [h1.1] at h2; exact Bool.noConfusion h2.1
  have hkill_ba : ¬ IsUsefulPair (fun x => g.apply (v x)) g.orWire g.andWire :=
    fun h => hkill_ab (isUsefulPair_symm.mp h)
  refine ⟨⟨hkill_ab, hkill_ba⟩, ?_⟩
  rintro ⟨c, d⟩ hp
  simp only [Finset.mem_sdiff, ordUsefulPairs, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  rcases hp with ⟨hnew, hold⟩
  have hcd_ne : c ≠ d := isUsefulPair_ne hnew
  by_cases hc : c = g.andWire ∨ c = g.orWire
  · have hd1 : d ≠ g.andWire := by
      rintro rfl
      rcases hc with rfl | rfl
      · exact hcd_ne rfl
      · exact hkill_ba hnew
    have hd2 : d ≠ g.orWire := by
      rintro rfl
      rcases hc with rfl | rfl
      · exact hkill_ab hnew
      · exact hcd_ne rfl
    have hres := claim5_left_swap v g hne hc hd1 hd2 hnew hold
    rw [Equiv.swap_apply_of_ne_of_ne hd1 hd2]
    refine ⟨hres, ?_⟩
    rintro (heq | heq)
    · exact hd2 (congrArg Prod.snd heq)
    · exact hd1 (congrArg Prod.snd heq)
  · push Not at hc
    have hd : d = g.andWire ∨ d = g.orWire := by
      by_contra hdn
      push Not at hdn
      have hsame : IsUsefulPair (fun x => g.apply (v x)) c d ↔ IsUsefulPair v c d := by
        simp [IsUsefulPair, g.apply_other _ hc.1 hc.2, g.apply_other _ hdn.1 hdn.2]
      exact hold (hsame.mp hnew)
    have hres := claim5_left_swap v g hne hd hc.1 hc.2
      (isUsefulPair_symm.mp hnew) (fun h => hold (isUsefulPair_symm.mpr h))
    rw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2]
    refine ⟨⟨isUsefulPair_symm.mpr hres.1, fun h => hres.2 (isUsefulPair_symm.mp h)⟩, ?_⟩
    rintro (heq | heq)
    · exact hc.1 (congrArg Prod.fst heq)
    · exact hc.2 (congrArg Prod.fst heq)

/-- Every useful gate strictly decreases `|ordUsefulPairs|` by at least `2`. -/
theorem useful_gate_decreases_ordUseful {n w : Nat} (v : (Fin n → Bool) → (Fin w → Bool))
    (g : CompGate w) (hg : IsUsefulPair v g.andWire g.orWire) :
    (ordUsefulPairs (fun x => g.apply (v x))).card + 2 ≤ (ordUsefulPairs v).card := by
  let u := fun x => g.apply (v x)
  let σ := Equiv.swap g.andWire g.orWire
  have hclaim := claim5_swap_injection v g hg
  have hne : g.andWire ≠ g.orWire := isUsefulPair_ne hg
  let f : Fin w × Fin w → Fin w × Fin w := fun p => (σ p.1, σ p.2)
  have hfinj : Function.Injective f := by
    intro p₁ p₂ heq
    have h1 := σ.injective (congrArg Prod.fst heq)
    have h2 := σ.injective (congrArg Prod.snd heq)
    exact Prod.ext h1 h2
  have himg_sub : (ordUsefulPairs u \ ordUsefulPairs v).image f ⊆
      (ordUsefulPairs v \ ordUsefulPairs u) \ {(g.andWire, g.orWire), (g.orWire, g.andWire)} := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact hclaim.2 p hp
  have hcard_le : (ordUsefulPairs u \ ordUsefulPairs v).card ≤
      ((ordUsefulPairs v \ ordUsefulPairs u) \ {(g.andWire, g.orWire), (g.orWire, g.andWire)}).card := by
    rw [← Finset.card_image_of_injective _ hfinj]
    exact Finset.card_le_card himg_sub
  have hpair_sub : ({(g.andWire, g.orWire), (g.orWire, g.andWire)} : Finset (Fin w × Fin w)) ⊆
      ordUsefulPairs v \ ordUsefulPairs u := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_sdiff, ordUsefulPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hp with rfl | rfl
    · exact ⟨hg, hclaim.1.1⟩
    · exact ⟨isUsefulPair_symm.mp hg, hclaim.1.2⟩
  have hpair_card : ({(g.andWire, g.orWire), (g.orWire, g.andWire)} : Finset (Fin w × Fin w)).card = 2 :=
    Finset.card_pair (fun h => hne (congrArg Prod.fst h))
  have hsdiff_card :
      ((ordUsefulPairs v \ ordUsefulPairs u) \ {(g.andWire, g.orWire), (g.orWire, g.andWire)}).card + 2 =
      (ordUsefulPairs v \ ordUsefulPairs u).card := by
    rw [← hpair_card, Finset.card_sdiff_add_card_eq_card hpair_sub]
  have hbal : (ordUsefulPairs u).card + (ordUsefulPairs v \ ordUsefulPairs u).card =
      (ordUsefulPairs v).card + (ordUsefulPairs u \ ordUsefulPairs v).card := by
    have h1 := Finset.card_sdiff_add_card_inter (ordUsefulPairs v) (ordUsefulPairs u)
    have h2 := Finset.card_sdiff_add_card_inter (ordUsefulPairs u) (ordUsefulPairs v)
    rw [Finset.inter_comm] at h2
    omega
  change (ordUsefulPairs u).card + 2 ≤ (ordUsefulPairs v).card
  omega

/-- Initially, `|ordUsefulPairs v| ≤ w * (w - 1)` because no diagonal pair `(i, i)` is useful. -/
theorem card_ordUsefulPairs_le {n w : Nat} (v : (Fin n → Bool) → (Fin w → Bool)) :
    (ordUsefulPairs v).card ≤ w * (w - 1) := by
  let diag : Finset (Fin w × Fin w) := Finset.univ.image fun i : Fin w => (i, i)
  have hsub : ordUsefulPairs v ⊆ Finset.univ \ diag := by
    intro p hp
    simp only [ordUsefulPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, diag, Finset.mem_image]
    rintro ⟨i, hi⟩
    rw [← hi] at hp
    exact not_isUsefulPair_self v i hp
  have hdiag_card : diag.card = w := by
    dsimp only [diag]
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_fin]
  have hdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ diag)
  have huniv : (Finset.univ : Finset (Fin w × Fin w)).card = w * w := by
    simp [Fintype.card_prod]
  have hle := Finset.card_le_card hsub
  cases w with
  | zero =>
    rw [Finset.eq_empty_of_isEmpty (ordUsefulPairs v)]; simp
  | succ k =>
    have hmul : (k + 1) * k + (k + 1) = (k + 1) * (k + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

/-- **Theorem 2 (`Gál–Robere '20`):** Any comparator circuit on `w` wires whose gates are all
useful has at most `w * (w - 1) / 2` gates (`2 * C.gateCount ≤ w * (w - 1)`). -/
theorem theorem2_useful_gates_le_choose {n w : Nat} (C : SeqCompCircuit n w)
    (hU : C.AllGatesUseful) :
    2 * C.gateCount ≤ w * (w - 1) ∧ C.gateCount ≤ w * (w - 1) / 2 := by
  have hstep : ∀ (m : Nat), m ≤ C.gates.length →
      (ordUsefulPairs (C.prefixVec m)).card + 2 * m ≤ (ordUsefulPairs (C.prefixVec 0)).card := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hgm : IsUsefulPair (C.prefixVec m) (C.gates[m]'hm).andWire (C.gates[m]'hm).orWire :=
        hU m hm
      have hdec := useful_gate_decreases_ordUseful (C.prefixVec m) (C.gates[m]'hm) hgm
      have hnext : C.prefixVec (m + 1) = fun x => (C.gates[m]'hm).apply (C.prefixVec m x) := by
        funext x
        dsimp only [SeqCompCircuit.prefixVec]
        rw [List.take_succ_eq_append_getElem hm, CompGate.evalList_append]
        rfl
      rw [hnext]
      omega
  have hfinal := hstep C.gates.length le_rfl
  have hinit := card_ordUsefulPairs_le (C.prefixVec 0)
  have h2 : 2 * C.gateCount ≤ w * (w - 1) := by
    dsimp only [SeqCompCircuit.gateCount]; omega
  exact ⟨h2, Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr (by omega)⟩

/-! ### Exact Sharpness of Theorem 2: Bubblesort Comparator Network (`w(w - 1) / 2` Useful Gates) -/

/-- One bubble pass on wires `0 .. m` (`m < w`): compares `(0, 1), (1, 2), ..., (m - 1, m)`. -/
def bubblePass (w m : Nat) : List (CompGate w) :=
  (List.range m).filterMap fun j =>
    if h : j + 1 < w then some ⟨⟨j, by omega⟩, ⟨j + 1, h⟩⟩ else none

/-- Full bubblesort gate list on `w` wires: passes of length `w - 1, w - 2, ..., 1`. -/
def bubblesortGates (w : Nat) : List (CompGate w) :=
  (List.range (w - 1)).flatMap fun k => bubblePass w (w - 1 - k)

/-- Exact length of `bubblePass w m` when `m < w`. -/
theorem bubblePass_length {w m : Nat} (hm : m < w) : (bubblePass w m).length = m := by
  dsimp only [bubblePass]
  have h : ∀ l : List Nat, (∀ j ∈ l, j + 1 < w) →
      (l.filterMap fun j => if h : j + 1 < w then some (⟨⟨j, by omega⟩, ⟨j + 1, h⟩⟩ : CompGate w)
        else none).length = l.length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a rest ih =>
      have ha : a + 1 < w := hl a (by simp)
      simp [ha, ih (fun j hj => hl j (by simp [hj]))]
  rw [h (List.range m) (fun j hj => by rw [List.mem_range] at hj; omega), List.length_range]

/-- Exact gate count of `bubblesortGates w` is `w * (w - 1) / 2`. -/
theorem bubblesortGates_length (w : Nat) : (bubblesortGates w).length = w * (w - 1) / 2 := by
  dsimp only [bubblesortGates]
  rw [List.length_flatMap]
  have hmap : ((List.range (w - 1)).map fun k => (bubblePass w (w - 1 - k)).length) =
      (List.range (w - 1)).map fun k => w - 1 - k := by
    refine List.map_congr_left fun k hk => ?_
    rw [List.mem_range] at hk
    exact bubblePass_length (by omega)
  rw [hmap]
  have hsum : ∀ n : Nat, ((List.range n).map fun k => n - k).sum = n * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hshift : ((List.range n).map fun k => n + 1 - k).sum =
          ((List.range n).map fun k => n - k).sum + n := by
        have hstep : ∀ l : List Nat, (∀ k ∈ l, k < n) →
            (l.map fun k => n + 1 - k).sum = (l.map fun k => n - k).sum + l.length := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a rest ihr =>
            have ha := hl a (by simp)
            have h1 : n + 1 - a = (n - a) + 1 := by omega
            simp only [List.map_cons, List.sum_cons, List.length_cons, h1,
              ihr (fun k hk => hl k (by simp [hk]))]
            omega
        simpa [List.length_range] using hstep (List.range n) (fun k hk => List.mem_range.mp hk)
      rw [hshift, ih]
      have h1 : n + 1 - n = 1 := by omega
      rw [h1]
      have hmul : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
      calc n * (n + 1) / 2 + n + 1
          = n * (n + 1) / 2 + (n + 1) := by omega
        _ = (n * (n + 1) + 2 * (n + 1)) / 2 := (Nat.add_mul_div_left _ (n + 1) (by decide)).symm
        _ = (n + 1) * (n + 2) / 2 := by rw [← hmul]
  rw [hsum (w - 1)]
  cases w with
  | zero => rfl
  | succ k => simp [Nat.mul_comm]

/-- Bubblesort comparator circuit on `w ≥ 1` wires (`inits := pos`, `gates := bubblesortGates w`). -/
def bubblesortCircuit (w : Nat) (hw : 0 < w) : SeqCompCircuit w w where
  inits := fun i => .pos i
  gates := bubblesortGates w
  outWire := ⟨w - 1, by omega⟩

private theorem evalList_standard_monotone_fixed {w : Nat} (gs : List (CompGate w))
    (hstd : ∀ g ∈ gs, g.andWire < g.orWire) {v : Fin w → Bool} (hv : Monotone v) :
    CompGate.evalList gs v = v := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have hg : g.andWire < g.orWire := hstd g (by simp)
    have hfix : g.apply v = v := by
      funext k; dsimp only [CompGate.apply]
      have hle : v g.andWire ≤ v g.orWire := hv (le_of_lt hg)
      split_ifs with h1 h2
      · subst h1
        cases ha : v g.andWire <;> cases hb : v g.orWire <;> rw [ha, hb] at hle
        · rfl
        · rfl
        · exact Bool.noConfusion (hle rfl)
        · rfl
      · subst h2
        cases ha : v g.andWire <;> cases hb : v g.orWire <;> rw [ha, hb] at hle
        · rfl
        · rfl
        · exact Bool.noConfusion (hle rfl)
        · rfl
      · rfl
    simp only [CompGate.evalList_cons, hfix]
    exact ih (fun g' hg' => hstd g' (by simp [hg']))

private theorem bubblePass_std {w m : Nat} :
    ∀ g ∈ bubblePass w m, g.andWire < g.orWire := by
  intro g hg
  dsimp only [bubblePass] at hg
  rw [List.mem_filterMap] at hg
  rcases hg with ⟨j, _, hj⟩
  by_cases hlt : j + 1 < w
  · rw [dite_eq_left hlt] at hj
    injection hj with hEq; subst hEq; exact Nat.lt_succ_self j
  · rw [dite_eq_right hlt] at hj
    cases hj

private theorem bubblesortGates_std (w : Nat) :
    ∀ g ∈ bubblesortGates w, g.andWire < g.orWire := by
  intro g hg
  dsimp only [bubblesortGates] at hg
  rw [List.mem_flatMap] at hg
  rcases hg with ⟨k, _, hmem⟩
  exact bubblePass_std g hmem

/-- Exact action of `bubblePass w m` on a vector consisting of `a` leading `true`s (`0 .. a - 1`),
zeros on `a .. m`, and arbitrary values above `m`. -/
private theorem evalList_bubblePass_prefixOnes {w : Nat} :
    ∀ (j a : Nat) (_hj : j < w) (v : Fin w → Bool),
      (∀ i : Fin w, i.1 ≤ j → v i = decide (i.1 < a)) →
      1 ≤ a →
      ∀ i : Fin w, CompGate.evalList (bubblePass w j) v i =
        if i.1 ≤ j then
          if a ≤ j then decide (i.1 + 1 < a ∨ i.1 = j)
          else decide (i.1 < a)
        else v i := by
  intro j
  induction j with
  | zero =>
    intro a _ v hv ha i
    simp only [bubblePass, List.range_zero, List.filterMap_nil, CompGate.evalList_nil]
    by_cases hi : i.1 ≤ 0
    · have hi0 : i.1 = 0 := by omega
      rw [hv i hi]
      split_ifs with hle <;> simp_all
    · simp [hi]
  | succ j ih =>
    intro a hj v hv ha i
    have hsplit : bubblePass w (j + 1) =
        bubblePass w j ++ [⟨⟨j, by omega⟩, ⟨j + 1, hj⟩⟩] := by
      dsimp only [bubblePass]
      rw [List.range_succ, List.filterMap_append]
      simp [hj]
    rw [hsplit, CompGate.evalList_append]
    simp only [CompGate.evalList_cons, CompGate.evalList_nil]
    have hprev := ih a (by omega) v (fun idx hidx => hv idx (by omega)) ha
    set u := CompGate.evalList (bubblePass w j) v
    have hu : ∀ idx : Fin w, u idx =
        if idx.1 ≤ j then
          if a ≤ j then decide (idx.1 + 1 < a ∨ idx.1 = j) else decide (idx.1 < a)
        else v idx := hprev
    have huj : u ⟨j, by omega⟩ = if a ≤ j then true else decide (j < a) := by
      have := hu ⟨j, by omega⟩; simpa using this
    have huj1 : u ⟨j + 1, hj⟩ = decide (j + 1 < a) := by
      have := hu ⟨j + 1, hj⟩
      simp only [Nat.not_le.mpr (Nat.lt_succ_self j), ↓reduceIte] at this
      rw [this, hv ⟨j + 1, hj⟩ le_rfl]
    dsimp only [CompGate.apply]
    by_cases hia : i = ⟨j, by omega⟩
    · subst hia
      simp only [↓reduceIte, huj, huj1, Nat.le_succ]
      by_cases h1 : a ≤ j
      · simp_all; omega
      · simp_all
    · by_cases hib : i = ⟨j + 1, hj⟩
      · subst hib
        simp only [hia, ↓reduceIte, huj, huj1, le_refl]
        split_ifs with h1 <;> simp_all
      · simp only [hia, hib, ↓reduceIte, hu i]
        have hi_ne_j : i.1 ≠ j := fun h => hia (Fin.ext h)
        have hi_ne_j1 : i.1 ≠ j + 1 := fun h => hib (Fin.ext h)
        by_cases hile : i.1 ≤ j
        · have hile1 : i.1 ≤ j + 1 := by omega
          simp only [hile, hile1, ↓reduceIte]
          split_ifs with h1 <;> simp_all <;> omega
        · have hnot1 : ¬ i.1 ≤ j + 1 := by omega
          simp [hile, hnot1]

private theorem bubblesort_first_k_passes {w : Nat} :
    ∀ (k : Nat), k < w - 1 → ∀ (i : Fin w),
      CompGate.evalList ((List.range k).flatMap fun p => bubblePass w (w - 1 - p))
        (fun idx => decide (idx.1 ≤ k)) i =
        if i.1 = 0 then true
        else if i.1 ≤ w - 1 - k then false
        else true := by
  have hgen : ∀ (p a : Nat), p ≤ w - 1 → p < a → a < w →
      ∀ i : Fin w,
        CompGate.evalList ((List.range p).flatMap fun r => bubblePass w (w - 1 - r))
          (fun idx => decide (idx.1 < a)) i =
          if i.1 < a - p then true
          else if i.1 ≤ w - 1 - p then false
          else true := by
    intro p
    induction p with
    | zero =>
      intro a _ _ ha i
      simp only [List.range_zero, List.flatMap_nil, CompGate.evalList_nil, Nat.sub_zero]
      have hle : i.1 ≤ w - 1 := by omega
      by_cases h : i.1 < a <;> simp [h, hle]
    | succ p ihp =>
      intro a hp hpa ha i
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, CompGate.evalList_append]
      have hprev := ihp a (by omega) (by omega) ha
      have hstep := evalList_bubblePass_prefixOnes (w - 1 - p) (a - p) (by omega)
        (CompGate.evalList ((List.range p).flatMap fun r => bubblePass w (w - 1 - r))
          (fun idx => decide (idx.1 < a)))
        (fun idx hidx => by
          rw [hprev idx]
          by_cases h : idx.1 < a - p <;> simp [h, hidx])
        (by omega) i
      rw [hstep]
      by_cases h1 : i.1 ≤ w - 1 - p
      · simp only [h1, ↓reduceIte]
        have hle_ap : a - p ≤ w - 1 - p := by omega
        simp only [hle_ap, ↓reduceIte]
        by_cases h2 : i.1 < a - (p + 1)
        · have h2' : i.1 + 1 < a - p := by omega
          simp [h2, h2']
        · by_cases h3 : i.1 ≤ w - 1 - (p + 1)
          · have h3a : ¬ (i.1 + 1 < a - p) := by omega
            have h3b : i.1 ≠ w - 1 - p := by omega
            simp [h2, h3, h3a, h3b]
          · have heq : i.1 = w - 1 - p := by omega
            simp only [h2, h3, ↓reduceIte]
            rw [heq]; simp
      · simp only [h1, ↓reduceIte]
        rw [hprev i]
        have hnot1 : ¬ i.1 < a - p := by omega
        have hnot2 : ¬ i.1 < a - (p + 1) := by omega
        have hnot3 : ¬ i.1 ≤ w - 1 - (p + 1) := by omega
        simp [h1, hnot1, hnot2, hnot3]
  intro k hk i
  have hx : (fun idx : Fin w => decide (idx.1 ≤ k)) = fun idx => decide (idx.1 < k + 1) := by
    funext idx; simp
  rw [hx, hgen k (k + 1) (by omega) (by omega) (by omega) i]
  have hsub : k + 1 - k = 1 := by omega
  rw [hsub]
  by_cases h0 : i.1 = 0
  · simp [h0]
  · have hnot : ¬ i.1 < 1 := by omega
    simp [h0, hnot]

/-- **Sharpness of Theorem 2 (`Gál–Robere '20`, §3):** Every single one of the `w * (w - 1) / 2`
gates in `bubblesortCircuit w hw` is useful! -/
theorem bubblesortCircuit_allUseful (w : Nat) (hw : 0 < w) :
    (bubblesortCircuit w hw).AllGatesUseful := by
  intro t ht
  dsimp only [IsUsefulGateAt, bubblesortCircuit] at ht ⊢
  -- Locate the pass `k < w - 1` and within-pass offset `j < w - 1 - k` for gate index `t`.
  have hlocate : ∀ (m : Nat) (_hm : m ≤ w - 1) (t : Nat)
      (ht' : t < ((List.range m).flatMap fun p => bubblePass w (w - 1 - p)).length),
      let L := (List.range m).flatMap fun p => bubblePass w (w - 1 - p)
      ∃ (k j : Nat) (_hk : k < m) (_hj : j < w - 1 - k),
        L.take t =
          ((List.range k).flatMap fun p => bubblePass w (w - 1 - p)) ++ bubblePass w j ∧
        L[t]'ht' = ⟨⟨j, by omega⟩, ⟨j + 1, by omega⟩⟩ := by
    intro m
    induction m with
    | zero => intro _ _ ht0; simp at ht0
    | succ m ihm =>
      intro hm t ht'
      have hfm : ((List.range (m + 1)).flatMap fun p => bubblePass w (w - 1 - p)) =
          ((List.range m).flatMap fun p => bubblePass w (w - 1 - p)) ++
          bubblePass w (w - 1 - m) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      set pref := (List.range m).flatMap fun p => bubblePass w (w - 1 - p)
      by_cases hlt : t < pref.length
      · obtain ⟨k, j, hk, hj, htake, hget⟩ := ihm (by omega) t hlt
        refine ⟨k, j, by omega, hj, ?_, ?_⟩
        · rw [hfm, List.take_append_of_le_length (le_of_lt hlt)]; exact htake
        · simp only [hfm, List.getElem_append_left hlt]; exact hget
      · let j := t - pref.length
        have hj : j < w - 1 - m := by
          have hlen := congrArg List.length hfm
          rw [List.length_append, bubblePass_length (by omega)] at hlen
          omega
        refine ⟨m, j, Nat.lt_succ_self m, hj, ?_, ?_⟩
        · rw [hfm, List.take_append]
          rw [List.take_of_length_le (by omega)]
          congr 1
          dsimp only [bubblePass]
          have hbp_take : ∀ (a b : Nat), b ≤ a → a < w →
              (bubblePass w a).take b = bubblePass w b := by
            intro a
            induction a with
            | zero =>
              intro b hba _
              have hb0 : b = 0 := by omega
              subst hb0; rfl
            | succ a iha =>
              intro b hba haw
              have hsp : bubblePass w (a + 1) =
                  bubblePass w a ++ [⟨⟨a, by omega⟩, ⟨a + 1, haw⟩⟩] := by
                dsimp only [bubblePass]; rw [List.range_succ, List.filterMap_append]; simp [haw]
              by_cases hle : b ≤ a
              · rw [hsp, List.take_append_of_le_length (by rw [bubblePass_length (by omega)]; exact hle)]
                exact iha b hle (by omega)
              · have heq : b = a + 1 := by omega
                subst heq
                rw [List.take_of_length_le (by rw [bubblePass_length haw])]
          exact hbp_take (w - 1 - m) j (le_of_lt hj) (by omega)
        · have hge : pref.length ≤ t := by omega
          have hj_lt : j < (bubblePass w (w - 1 - m)).length := by
            rw [bubblePass_length (by omega)]; exact hj
          let L1 := (List.range (m + 1)).flatMap fun p => bubblePass w (w - 1 - p)
          let L2 := bubblePass w (w - 1 - m)
          have hget_eq : L1[t]'ht' = L2[j]'hj_lt := by
            simp only [L1, L2, hfm, List.getElem_append_right hge, j]
          change L1[t]'ht' = _
          rw [hget_eq]
          have hbp_get : ∀ (a : Nat) (ha : a < w) (r : Nat) (hr : r < (bubblePass w a).length),
              let bp := bubblePass w a
              bp[r]'hr = ⟨⟨r, by rw [bubblePass_length ha] at hr; omega⟩,
                ⟨r + 1, by rw [bubblePass_length ha] at hr; omega⟩⟩ := by
            intro a
            induction a with
            | zero => intro _ r hr; simp [bubblePass] at hr
            | succ a iha =>
              intro ha r hr
              have hsp : bubblePass w (a + 1) =
                  bubblePass w a ++ [⟨⟨a, by omega⟩, ⟨a + 1, ha⟩⟩] := by
                dsimp only [bubblePass]; rw [List.range_succ, List.filterMap_append]; simp [ha]
              have hlen_a : (bubblePass w a).length = a := bubblePass_length (by omega)
              by_cases hra : r < a
              · have hra' : r < (bubblePass w a).length := by omega
                let bp1 := bubblePass w (a + 1)
                let bp0 := bubblePass w a
                have h1 : bp1[r]'hr = bp0[r]'hra' := by
                  simp only [bp1, bp0, hsp, List.getElem_append_left hra']
                change bp1[r]'hr = _
                rw [h1]
                exact iha (by omega) r hra'
              · have hreq : r = a := by rw [bubblePass_length ha] at hr; omega
                subst hreq
                have hge' : (bubblePass w r).length ≤ r := by omega
                simp only [hsp, List.getElem_append_right hge', hlen_a, Nat.sub_self,
                  List.getElem_singleton]
          exact hbp_get (w - 1 - m) (by omega) j hj_lt
  obtain ⟨k, j, hk, hj, htake, hget⟩ := hlocate (w - 1) le_rfl t ht
  let bs := bubblesortGates w
  change bs.take t = _ at htake
  change bs[t]'ht = _ at hget
  change IsUsefulPair _ (bs[t]'ht).andWire (bs[t]'ht).orWire
  rw [hget]
  constructor
  · -- Witness `x`: `xk(i) := decide (i ≤ k)` reaches `(1, 0)` right before gate `(j, j + 1)` in pass `k`!
    let xk : Fin w → Bool := fun i => decide (i.1 ≤ k)
    refine ⟨xk, ?_, ?_⟩
    · dsimp only [SeqCompCircuit.prefixVec, SeqCompCircuit.initVec, WireLabel.eval]
      change CompGate.evalList ((bubblesortGates w).take t) xk ⟨j, by omega⟩ = true
      rw [htake, CompGate.evalList_append]
      have hpass := evalList_bubblePass_prefixOnes j 1 (by omega)
        (CompGate.evalList ((List.range k).flatMap fun p => bubblePass w (w - 1 - p)) xk)
        (fun idx hidx => by
          rw [bubblesort_first_k_passes k hk idx]
          have hle : idx.1 ≤ w - 1 - k := by omega
          by_cases h0 : idx.1 = 0 <;> simp [h0, hle])
        le_rfl ⟨j, by omega⟩
      rw [hpass]
      by_cases hj0 : j = 0
      · simp [hj0]
      · have h1j : 1 ≤ j := by omega
        simp [h1j]
    · dsimp only [SeqCompCircuit.prefixVec, SeqCompCircuit.initVec, WireLabel.eval]
      change CompGate.evalList ((bubblesortGates w).take t) xk ⟨j + 1, by omega⟩ = false
      rw [htake, CompGate.evalList_append]
      have hpass := evalList_bubblePass_prefixOnes j 1 (by omega)
        (CompGate.evalList ((List.range k).flatMap fun p => bubblePass w (w - 1 - p)) xk)
        (fun idx hidx => by
          rw [bubblesort_first_k_passes k hk idx]
          have hle : idx.1 ≤ w - 1 - k := by omega
          by_cases h0 : idx.1 = 0 <;> simp [h0, hle])
        le_rfl ⟨j + 1, by omega⟩
      rw [hpass]
      simp only [Nat.not_le.mpr (Nat.lt_succ_self j), ↓reduceIte]
      rw [bubblesort_first_k_passes k hk ⟨j + 1, by omega⟩]
      have hle : j + 1 ≤ w - 1 - k := by omega
      simp [hle]
  · -- Witness `y`: monotone threshold `y(i) := decide (j + 1 ≤ i)` is fixed by every standard gate!
    let y : Fin w → Bool := fun i => decide (j + 1 ≤ i.1)
    have hymono : Monotone y := by
      intro a b hab
      dsimp only [y]
      by_cases ha : j + 1 ≤ a.1
      · have hb : j + 1 ≤ b.1 := le_trans ha hab
        simp [ha, hb]
      · simp [ha]
    have hfix : CompGate.evalList ((bubblesortGates w).take t) y = y :=
      evalList_standard_monotone_fixed _ (fun g hg => bubblesortGates_std w g (List.mem_of_mem_take hg))
        hymono
    refine ⟨y, ?_, ?_⟩
    · dsimp only [SeqCompCircuit.prefixVec, SeqCompCircuit.initVec, WireLabel.eval]
      change CompGate.evalList ((bubblesortGates w).take t) y ⟨j, by omega⟩ = false
      rw [hfix]; simp [y]
    · dsimp only [SeqCompCircuit.prefixVec, SeqCompCircuit.initVec, WireLabel.eval]
      change CompGate.evalList ((bubblesortGates w).take t) y ⟨j + 1, by omega⟩ = true
      rw [hfix]; simp [y]

private theorem bubblePass_props {w : Nat} :
    ∀ (m : Nat) (hm : m < w) (v : Fin w → Bool),
      let u := CompGate.evalList (bubblePass w m) v
      (∀ i : Fin w, i.1 ≤ m → u i ≤ u ⟨m, hm⟩) ∧
      (∀ i : Fin w, m < i.1 → u i = v i) ∧
      (∀ b : Bool, (∀ i : Fin w, i.1 ≤ m → v i ≤ b) → ∀ i : Fin w, i.1 ≤ m → u i ≤ b) := by
  intro m
  induction m with
  | zero =>
    intro hm v
    refine ⟨fun i hi => by have h0 : i = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi); rw [h0],
      fun _ _ => rfl, fun _ hb i hi => hb i hi⟩
  | succ m ih =>
    intro hm v
    have hsp : bubblePass w (m + 1) =
        bubblePass w m ++ [⟨⟨m, by omega⟩, ⟨m + 1, hm⟩⟩] := by
      dsimp only [bubblePass]; rw [List.range_succ, List.filterMap_append]; simp [hm]
    have hprev := ih (by omega) v
    set u0 := CompGate.evalList (bubblePass w m) v
    have hstep : CompGate.evalList (bubblePass w (m + 1)) v =
        (⟨⟨m, by omega⟩, ⟨m + 1, hm⟩⟩ : CompGate w).apply u0 := by
      rw [hsp, CompGate.evalList_append]; rfl
    dsimp only
    rw [hstep]
    have hne : (⟨m, by omega⟩ : Fin w) ≠ ⟨m + 1, hm⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hu_m1 : (⟨⟨m, by omega⟩, ⟨m + 1, hm⟩⟩ : CompGate w).apply u0 ⟨m + 1, hm⟩ =
        (u0 ⟨m, by omega⟩ || u0 ⟨m + 1, hm⟩) := CompGate.apply_orWire _ hne u0
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun b hb i hi => ?_⟩
    · rw [hu_m1]
      dsimp only [CompGate.apply]
      by_cases him : i = ⟨m, by omega⟩
      · simp only [him, ↓reduceIte]; cases u0 ⟨m, by omega⟩ <;> cases u0 ⟨m + 1, hm⟩ <;> decide
      · by_cases him1 : i = ⟨m + 1, hm⟩
        · simp only [him1, hne.symm, ↓reduceIte]; exact le_rfl
        · simp only [him, him1, ↓reduceIte]
          have hi_le : i.1 ≤ m := by
            have : i.1 ≠ m + 1 := fun h => him1 (Fin.ext h); omega
          have h1 := hprev.1 i hi_le
          cases ha : u0 i <;> cases hb' : u0 ⟨m, by omega⟩ <;> cases hc : u0 ⟨m + 1, hm⟩ <;>
            rw [ha, hb'] at h1 <;> first | decide | exact Bool.noConfusion (h1 rfl)
    · have h1 : i ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h2 : i ≠ ⟨m + 1, hm⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [CompGate.apply_other _ _ h1 h2, hprev.2.1 i (by omega)]
    · have hu0_le : ∀ j : Fin w, j.1 ≤ m → u0 j ≤ b :=
        hprev.2.2 b (fun j hj => hb j (by omega))
      have hm1_le : u0 ⟨m + 1, hm⟩ ≤ b := by
        rw [hprev.2.1 ⟨m + 1, hm⟩ (Nat.lt_succ_self m)]; exact hb ⟨m + 1, hm⟩ le_rfl
      have hm_le : u0 ⟨m, by omega⟩ ≤ b := hu0_le ⟨m, by omega⟩ le_rfl
      dsimp only [CompGate.apply]
      by_cases him : i = ⟨m, by omega⟩
      · simp only [him, ↓reduceIte]
        cases ha : u0 ⟨m, by omega⟩ <;> cases hc : u0 ⟨m + 1, hm⟩ <;> cases b <;>
          simp_all
      · by_cases him1 : i = ⟨m + 1, hm⟩
        · simp only [him1, hne.symm, ↓reduceIte]
          cases ha : u0 ⟨m, by omega⟩ <;> cases hc : u0 ⟨m + 1, hm⟩ <;> cases b <;>
            simp_all
        · simp only [him, him1, ↓reduceIte]
          have hi_le : i.1 ≤ m := by
            have : i.1 ≠ m + 1 := fun h => him1 (Fin.ext h); omega
          exact hu0_le i hi_le

/-- `bubblesortCircuit w hw` sorts every Boolean input vector `x : Fin w → Bool` into monotone
nondecreasing order. -/
theorem bubblesortCircuit_sorts (w : Nat) (hw : 0 < w) (x : Fin w → Bool) :
    Monotone ((bubblesortCircuit w hw).evalVec x) := by
  have hinv : ∀ (p : Nat), p ≤ w - 1 →
      let u := CompGate.evalList ((List.range p).flatMap fun k => bubblePass w (w - 1 - k)) x
      (∀ a b : Fin w, w - 1 - p ≤ a.1 → a ≤ b → u a ≤ u b) ∧
      (∀ a b : Fin w, a.1 ≤ w - 1 - p → w - 1 - p < b.1 → u a ≤ u b) := by
    intro p
    induction p with
    | zero =>
      intro _
      refine ⟨fun a b ha hab => ?_, fun a b _ hb => by omega⟩
      have heq : a = b := Fin.ext (by omega)
      subst heq; exact le_rfl
    | succ p ih =>
      intro hp
      have hprev := ih (by omega)
      have hsp : ((List.range (p + 1)).flatMap fun k => bubblePass w (w - 1 - k)) =
          ((List.range p).flatMap fun k => bubblePass w (w - 1 - k)) ++
          bubblePass w (w - 1 - p) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      dsimp only
      rw [hsp, CompGate.evalList_append]
      set u0 := CompGate.evalList ((List.range p).flatMap fun k => bubblePass w (w - 1 - k)) x
      have hbp := bubblePass_props (w - 1 - p) (by omega) u0
      refine ⟨fun a b ha hab => ?_, fun a b ha hb => ?_⟩
      · by_cases ha_gt : w - 1 - p < a.1
        · have hb_gt : w - 1 - p < b.1 := lt_of_lt_of_le ha_gt hab
          rw [hbp.2.1 a ha_gt, hbp.2.1 b hb_gt]
          exact hprev.1 a b (by omega) hab
        · by_cases hb_gt : w - 1 - p < b.1
          · rw [hbp.2.1 b hb_gt]
            exact hbp.2.2 (u0 b) (fun i hi => hprev.2 i b hi hb_gt) a (by omega)
          · have ha_eq : a.1 = b.1 ∨ b.1 = w - 1 - p := by omega
            rcases ha_eq with hae | hbe
            · have heq : a = b := Fin.ext hae
              rw [heq]
            · have hb_fin : b = ⟨w - 1 - p, by omega⟩ := Fin.ext hbe
              rw [hb_fin]
              exact hbp.1 a (by omega)
      · by_cases hb_gt : w - 1 - p < b.1
        · rw [hbp.2.1 b hb_gt]
          exact hbp.2.2 (u0 b) (fun i hi => hprev.2 i b hi hb_gt) a (by omega)
        · have hbe : b.1 = w - 1 - p := by omega
          have hb_fin : b = ⟨w - 1 - p, by omega⟩ := Fin.ext hbe
          rw [hb_fin]
          exact hbp.1 a (by omega)
  have hfull := (hinv (w - 1) le_rfl).1
  intro a b hab
  have ha : w - 1 - (w - 1) ≤ a.1 := by omega
  exact hfull a b ha hab

/-- Kernel-checked choice-free witness: `bubblesortCircuit 4` has exactly `6 = 4 * 3 / 2` gates,
all useful. -/
theorem bubblesort_four_sharpness_witness :
    (bubblesortCircuit 4 (by decide)).gateCount = 6 ∧
    (bubblesortCircuit 4 (by decide)).AllGatesUseful := by
  decide

/-! ## Section 4: Repaired Lemma 6 (`[GR20-E2]`), Remark 7, & Remark 8 Overlap Witness -/

/-- Distinct ordered wire pairs `(i, j) ∈ Fin w × Fin w` with `i ≠ j`. -/
abbrev DistinctPair (w : Nat) := { p : Fin w × Fin w // p.1 ≠ p.2 }

/-- Explicit padded gate slot for Lemma 6 (`[GR20-E2]`): either `none` (explicit no-op slot) or
`some p` (an oriented gate on distinct wires `p.1.1 ≠ p.1.2`). -/
abbrev PaddedGateSlot (w : Nat) := Option (DistinctPair w)

/-- Exact cardinality of `DistinctPair w` is `w * (w - 1)`. -/
theorem card_distinctPair (w : Nat) : Fintype.card (DistinctPair w) = w * (w - 1) := by
  rw [Fintype.card_subtype]
  let diag : Finset (Fin w × Fin w) := Finset.univ.image fun i : Fin w => (i, i)
  have heq : (Finset.univ.filter fun p : Fin w × Fin w => p.1 ≠ p.2) = Finset.univ \ diag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, diag,
      Finset.mem_image]
    constructor
    · intro hne; rintro ⟨i, hi⟩; rw [← hi] at hne; exact hne rfl
    · intro h heq; exact h ⟨p.1, Prod.ext rfl heq⟩
  rw [heq]
  have hdiag : diag.card = w := by
    dsimp only [diag]
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_fin]
  have hdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ diag)
  have huniv : (Finset.univ : Finset (Fin w × Fin w)).card = w * w := by simp [Fintype.card_prod]
  cases w with
  | zero =>
    rw [Finset.eq_empty_of_isEmpty (Finset.univ \ diag)]; simp
  | succ k =>
    have hmul : (k + 1) * k + (k + 1) = (k + 1) * (k + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

/-- Exact cardinality of `PaddedGateSlot w` (including the explicit no-op slot `none`, `[GR20-E2]`)
is `w * (w - 1) + 1`. -/
theorem card_paddedGateSlot (w : Nat) : Fintype.card (PaddedGateSlot w) = w * (w - 1) + 1 := by
  rw [Fintype.card_option, card_distinctPair]

/-- Applies a single `PaddedGateSlot w` to wire vector `v`: `none` is a no-op, `some ⟨(a, b), _⟩`
applies comparator `(a, b)`. -/
def applyPaddedSlot {w : Nat} (slot : PaddedGateSlot w) (v : Fin w → Bool) : Fin w → Bool :=
  match slot with
  | none => v
  | some p => (⟨p.1.1, p.1.2⟩ : CompGate w).apply v

/-- Evaluates a fixed-length vector of `M` padded gate slots on wire vector `v`. -/
def evalPaddedSlots {w M : Nat} (slots : Fin M → PaddedGateSlot w) (v : Fin w → Bool) :
    Fin w → Bool :=
  (List.finRange M).foldl (fun acc t => applyPaddedSlot (slots t) acc) v

/-- Pads any gate list `gs` of length `≤ M` (whose gates all have distinct endpoints) into an
exact `Fin M → PaddedGateSlot w` by filling trailing slots with explicit `none` no-ops. -/
def padGatesToSlots {w M : Nat} (gs : List (CompGate w))
    (hdist : ∀ (t : Nat) (ht : t < gs.length), (gs[t]'ht).andWire ≠ (gs[t]'ht).orWire) :
    Fin M → PaddedGateSlot w :=
  fun t =>
    if h : t.1 < gs.length then
      some ⟨((gs[t.1]'h).andWire, (gs[t.1]'h).orWire), hdist t.1 h⟩
    else none

private theorem evalPaddedSlots_padGates {w M : Nat} (gs : List (CompGate w))
    (hlen : gs.length ≤ M)
    (hdist : ∀ (t : Nat) (ht : t < gs.length), (gs[t]'ht).andWire ≠ (gs[t]'ht).orWire)
    (v : Fin w → Bool) :
    evalPaddedSlots (padGatesToSlots (M := M) gs hdist) v = CompGate.evalList gs v := by
  dsimp only [evalPaddedSlots]
  suffices h : ∀ (k : Nat) (hk : k ≤ M),
      ((List.finRange M).take k).foldl
        (fun acc t => applyPaddedSlot (padGatesToSlots (M := M) gs hdist t) acc) v =
      CompGate.evalList (gs.take k) v by
    have hM := h M le_rfl
    rw [List.take_of_length_le (by simp), List.take_of_length_le hlen] at hM
    exact hM
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hk_lt : k < (List.finRange M).length := by simp; omega
    rw [List.take_succ_eq_append_getElem hk_lt, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, List.getElem_finRange]
    dsimp only [padGatesToSlots]
    simp only [Fin.val_cast]
    by_cases hkg : k < gs.length
    · rw [dite_eq_left hkg, List.take_succ_eq_append_getElem hkg, CompGate.evalList_append]
      rfl
    · rw [dite_eq_right hkg]
      have hge : gs.length ≤ k := by omega
      rw [List.take_of_length_le (by omega : gs.length ≤ k + 1), List.take_of_length_le hge]
      rfl

/-- Elementary `Nat` upper bound used in Lemma 6: for every `w ≥ 1`,
`w * (w * (w - 1) + 1) ^ (w * (w - 1) / 2) ≤ w ^ (w ^ 2 - w + 1) ≤ w ^ (w ^ 2)`. -/
theorem lemma6_arith_bound {w : Nat} (hw : 1 ≤ w) :
    w * (w * (w - 1) + 1) ^ (w * (w - 1) / 2) ≤ w ^ (w ^ 2 - w + 1) ∧
    w ^ (w ^ 2 - w + 1) ≤ w ^ (w ^ 2) := by
  have hbase : w * (w - 1) + 1 ≤ w ^ 2 := by
    cases w with
    | zero => omega
    | succ k =>
      have : (k + 1) * k + 1 ≤ (k + 1) ^ 2 := by nlinarith
      simpa using this
  have hpow1 : (w * (w - 1) + 1) ^ (w * (w - 1) / 2) ≤ (w ^ 2) ^ (w * (w - 1) / 2) :=
    Nat.pow_le_pow_left hbase _
  have heven : 2 * (w * (w - 1) / 2) = w * (w - 1) := by
    have hdvd : 2 ∣ w * (w - 1) := by
      rcases Nat.even_or_odd w with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · refine ⟨(2 * k + 1) * k, ?_⟩
        simp only [Nat.add_sub_cancel]; ring
    exact Nat.mul_div_cancel' hdvd
  have hsub : w * (w - 1) = w ^ 2 - w := by
    cases w with
    | zero => omega
    | succ k =>
      have h1 : (k + 1) * k + (k + 1) = (k + 1) ^ 2 := by ring
      simp only [Nat.add_sub_cancel]
      omega
  have hpow2 : (w ^ 2) ^ (w * (w - 1) / 2) = w ^ (w ^ 2 - w) := by
    rw [← Nat.pow_mul, heven, hsub]
  have h1 : w * (w * (w - 1) + 1) ^ (w * (w - 1) / 2) ≤ w ^ (w ^ 2 - w + 1) := by
    calc w * (w * (w - 1) + 1) ^ (w * (w - 1) / 2)
        ≤ w * w ^ (w ^ 2 - w) := by rw [← hpow2]; exact Nat.mul_le_mul_left w hpow1
      _ = w ^ (w ^ 2 - w + 1) := (Nat.pow_succ' (m := w) (n := w ^ 2 - w)).symm
  have h2 : w ^ (w ^ 2 - w + 1) ≤ w ^ (w ^ 2) := by
    apply Nat.pow_le_pow_right hw
    have : w ≤ w ^ 2 := by nlinarith
    omega
  exact ⟨h1, h2⟩

open Classical in
/-- Set of Boolean functions on `Fin n → Bool` computable by some `w`-wire comparator circuit with
exact fixed wire labeling `I : Fin w → WireLabel n`. -/
noncomputable def computableWithLabeling {n w : Nat} (I : Fin w → WireLabel n) :
    Finset ((Fin n → Bool) → Bool) :=
  Finset.univ.filter fun f => ∃ C : SeqCompCircuit n w, C.inits = I ∧ ∀ x, C.eval x = f x

/-- **Repaired Lemma 6 (`Gál–Robere '20`, incorporating `[GR20-E1]` & `[GR20-E2]`):**
For every `w ≥ 1` and fixed labeling `I : Fin w → WireLabel n`, the number of distinct Boolean
functions computable by `w`-wire comparator circuits with labeling `I` is at most
`w * (w * (w - 1) + 1) ^ (w * (w - 1) / 2) ≤ w ^ (w ^ 2 - w + 1) ≤ w ^ (w ^ 2)`.
Uses explicit no-op slots (`PaddedGateSlot w`) and retains all `w` wires identically. -/
theorem lemma6_fixed_labeling_count {n w : Nat} (hw : 1 ≤ w) (I : Fin w → WireLabel n) :
    (computableWithLabeling I).card ≤ w * (w * (w - 1) + 1) ^ (w * (w - 1) / 2) ∧
    (computableWithLabeling I).card ≤ w ^ (w ^ 2 - w + 1) ∧
    (computableWithLabeling I).card ≤ w ^ (w ^ 2) := by
  let M := w * (w - 1) / 2
  let evalCode : Fin w × (Fin M → PaddedGateSlot w) → ((Fin n → Bool) → Bool) :=
    fun ⟨o, slots⟩ x => evalPaddedSlots slots (fun k => (I k).eval x) o
  have hsub : computableWithLabeling I ⊆ Finset.univ.image evalCode := by
    intro f hf
    simp only [computableWithLabeling, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases hf with ⟨C, hI, hC⟩
    obtain ⟨C', hI', _, hU', hev'⟩ := proposition4_remove_useless_gates C
    have hM_le : C'.gates.length ≤ M := (theorem2_useful_gates_le_choose C' hU').2
    have hdist : ∀ (t : Nat) (ht : t < C'.gates.length),
        (C'.gates[t]'ht).andWire ≠ (C'.gates[t]'ht).orWire :=
      fun t ht => isUsefulPair_ne (hU' t ht)
    refine Finset.mem_image.mpr ⟨(C'.outWire, padGatesToSlots (M := M) C'.gates hdist),
      Finset.mem_univ _, ?_⟩
    funext x
    dsimp only [evalCode]
    rw [evalPaddedSlots_padGates C'.gates hM_le hdist]
    have hinit : (fun k => (I k).eval x) = C'.initVec x := by
      funext k; dsimp only [SeqCompCircuit.initVec]; rw [hI', hI]
    rw [hinit]
    exact (hev' x).trans (hC x)
  have hcard : (computableWithLabeling I).card ≤ w * (w * (w - 1) + 1) ^ M := by
    calc (computableWithLabeling I).card
        ≤ (Finset.univ.image evalCode).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin w × (Fin M → PaddedGateSlot w))).card := Finset.card_image_le
      _ = Fintype.card (Fin w × (Fin M → PaddedGateSlot w)) := Finset.card_univ
      _ = w * (w * (w - 1) + 1) ^ M := by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
            card_paddedGateSlot]
  have harith := lemma6_arith_bound hw
  exact ⟨hcard, le_trans hcard harith.1, le_trans hcard (le_trans harith.1 harith.2)⟩

/-- Helper retaining ALL non-constant wires (`[GR20-E2]`) of an all-useful circuit `C` whose output
wire is non-constant: projects `C` onto the exact finset of non-constant wires (even those not
connected to any remaining gate!), keeping the fixed non-constant labeling intact. -/
theorem retain_nonconst_wires_projection {n w : Nat} (C : SeqCompCircuit n w)
    (hU : C.AllGatesUseful) (S : Finset (Fin w))
    (hS : ∀ k : Fin w, k ∉ S → (C.inits k).isConst = true)
    (hout : C.outWire ∈ S) :
    let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
    ∃ C' : SeqCompCircuit n S.card,
      C'.inits = (fun r => C.inits (e r).1) ∧
      C'.gateCount ≤ C.gateCount ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  intro e
  have hnc := (allGatesUseful_no_const_wire C hU).1
  have hends : ∀ g ∈ C.gates, g.andWire ∈ S ∧ g.orWire ∈ S := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hg
    have hgt := hnc t ht
    constructor
    · by_contra hnot; have hc := hS _ hnot; rw [hc] at hgt; exact Bool.noConfusion hgt.1
    · by_contra hnot; have hc := hS _ hnot; rw [hc] at hgt; exact Bool.noConfusion hgt.2
  let C' : SeqCompCircuit n S.card := {
    inits := fun r => C.inits (e r).1
    gates := projectGateList S e C.gates hends
    outWire := e.symm ⟨C.outWire, hout⟩
  }
  refine ⟨C', rfl, ?_, fun x => ?_⟩
  · dsimp only [SeqCompCircuit.gateCount, C']
    rw [projectGateList_length S e C.gates hends]
  · dsimp only [SeqCompCircuit.eval, SeqCompCircuit.evalVec, C']
    change CompGate.evalList (projectGateList S e C.gates hends) (fun i => C.initVec x (e i).1)
        (e.symm ⟨C.outWire, hout⟩) = _
    rw [evalList_projectGateList S e C.gates hends (C.initVec x) (e.symm ⟨C.outWire, hout⟩)]
    simp only [OrderIso.apply_symm_apply]

/-! ### Remark 7: Counting Functions by Gate Count `s` & Shannon Hard-Function Existence -/

open Classical in
/-- Set of `n`-variable Boolean functions computable by some comparator circuit with `≤ s` gates
(and arbitrary wire count). -/
noncomputable def computableWithGates (n s : Nat) : Finset ((Fin n → Bool) → Bool) :=
  Finset.univ.filter fun f =>
    ∃ (w : Nat) (C : SeqCompCircuit n w), C.gateCount ≤ s ∧ ∀ x, C.eval x = f x

/-- **Remark 7 (`Gál–Robere '20`, exact finite-`s` version):**
Every `s`-gate circuit prunes to `≤ s + 1` wires (`exists_connected_equiv_circuit`) and pads to
`w = s + 1` wires with `outWire = 0` (by `permuteWires`) and `s` gate slots in `Fin (s+1) × Fin (s+1)`
(where diagonal `(0, 0)` serves as a no-op). Hence for all `n, s`:
`|(computableWithGates n s)| ≤ (2 * (n + 1)) ^ (s + 1) * (s + 1) ^ (2 * s)`,
which for `s ≥ 1` is `≤ (2 * (n + 1) * (s + 1)) ^ (2 * s)`. -/
theorem remark7_gate_count_bound (n s : Nat) :
    (computableWithGates n s).card ≤ (2 * (n + 1)) ^ (s + 1) * (s + 1) ^ (2 * s) ∧
    (1 ≤ s → (computableWithGates n s).card ≤ (2 * (n + 1) * (s + 1)) ^ (2 * s)) := by
  let W := s + 1
  let evalCode : (Fin W → WireLabel n) × (Fin s → Fin W × Fin W) → ((Fin n → Bool) → Bool) :=
    fun ⟨I, gs⟩ x =>
      let glist : List (CompGate W) := (List.finRange s).map fun t => ⟨(gs t).1, (gs t).2⟩
      CompGate.evalList glist (fun k => (I k).eval x) ⟨0, Nat.zero_lt_succ s⟩
  have hsub : computableWithGates n s ⊆ Finset.univ.image evalCode := by
    intro f hf
    simp only [computableWithGates, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases hf with ⟨w, C, hCs, hCf⟩
    obtain ⟨w', C₁, hw'le, hs'le, hC₁f⟩ := exists_connected_equiv_circuit C
    have hw'W : w' ≤ W := by omega
    have hw'pos : 0 < w' := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ C₁.outWire))
    -- Permute `C₁.outWire` to wire `0 : Fin w'`
    let π := Equiv.swap C₁.outWire ⟨0, hw'pos⟩
    let C₂ := C₁.permuteWires π
    have hC₂_out : C₂.outWire = ⟨0, hw'pos⟩ := by simp [C₂, SeqCompCircuit.permuteWires, π]
    have hC₂_len : C₂.gates.length ≤ s := by
      dsimp only [C₂, SeqCompCircuit.permuteWires]; rw [List.length_map]
      exact le_trans hs'le hCs
    -- Embed `Fin w'` into `Fin W` and pad trailing gates with no-op `(0, 0)`.
    let Ipad : Fin W → WireLabel n := fun k =>
      if hk : k.1 < w' then C₂.inits ⟨k.1, hk⟩ else .const false
    let gpad : Fin s → Fin W × Fin W := fun t =>
      if ht : t.1 < C₂.gates.length then
        (⟨(C₂.gates[t.1]'ht).andWire.1, lt_of_lt_of_le (C₂.gates[t.1]'ht).andWire.2 hw'W⟩,
         ⟨(C₂.gates[t.1]'ht).orWire.1, lt_of_lt_of_le (C₂.gates[t.1]'ht).orWire.2 hw'W⟩)
      else (⟨0, Nat.zero_lt_succ s⟩, ⟨0, Nat.zero_lt_succ s⟩)
    refine Finset.mem_image.mpr ⟨(Ipad, gpad), Finset.mem_univ _, ?_⟩
    funext x
    dsimp only [evalCode]
    have hpad_inv : ∀ (k : Nat) (hk : k ≤ s) (j : Fin w'),
        CompGate.evalList (((List.finRange s).take k).map fun t => ⟨(gpad t).1, (gpad t).2⟩)
          (fun idx => (Ipad idx).eval x) ⟨j.1, lt_of_lt_of_le j.2 hw'W⟩ =
        CompGate.evalList (C₂.gates.take k) (C₂.initVec x) j := by
      intro k
      induction k with
      | zero =>
        intro _ j
        simp [Ipad, j.2, SeqCompCircuit.initVec]
      | succ k ihk =>
        intro hk j
        have hk_fr : k < (List.finRange s).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hk_fr, List.map_append, List.map_singleton,
          CompGate.evalList_append]
        simp only [List.getElem_finRange, CompGate.evalList_cons, CompGate.evalList_nil]
        have hstep_g : ∀ (a b : Fin W),
            (⟨a, b⟩ : CompGate W) =
              ⟨(gpad ⟨k, by omega⟩).1, (gpad ⟨k, by omega⟩).2⟩ →
            (gpad ⟨k, by omega⟩ = (a, b)) → True := fun _ _ _ _ => trivial
        clear hstep_g
        by_cases hkc : k < C₂.gates.length
        · set g := C₂.gates[k]'hkc
          have hgpad_eq : (⟨(gpad (Fin.cast List.length_finRange ⟨k, hk_fr⟩)).1,
              (gpad (Fin.cast List.length_finRange ⟨k, hk_fr⟩)).2⟩ : CompGate W) =
              ⟨⟨g.andWire.1, lt_of_lt_of_le g.andWire.2 hw'W⟩,
               ⟨g.orWire.1, lt_of_lt_of_le g.orWire.2 hw'W⟩⟩ := by
            dsimp only [gpad, Fin.val_cast]
            rw [dite_eq_left hkc]
          rw [hgpad_eq, List.take_succ_eq_append_getElem hkc, CompGate.evalList_append]
          simp only [CompGate.evalList_cons, CompGate.evalList_nil]
          change (⟨⟨g.andWire.1, lt_of_lt_of_le g.andWire.2 hw'W⟩,
              ⟨g.orWire.1, lt_of_lt_of_le g.orWire.2 hw'W⟩⟩ : CompGate W).apply _ _ =
            g.apply _ j
          dsimp only [CompGate.apply]
          have h1 := ihk (by omega) g.andWire
          have h2 := ihk (by omega) g.orWire
          have h3 := ihk (by omega) j
          by_cases hja : j = g.andWire
          · subst hja
            simp only [↓reduceIte, h1, h2]
          · have hja' : (⟨j.1, lt_of_lt_of_le j.2 hw'W⟩ : Fin W) ≠
                ⟨g.andWire.1, lt_of_lt_of_le g.andWire.2 hw'W⟩ := fun h =>
              hja (Fin.ext (by simpa using congrArg Fin.val h))
            by_cases hjb : j = g.orWire
            · subst hjb
              simp only [hja, hja', ↓reduceIte, h1, h2]
            · have hjb' : (⟨j.1, lt_of_lt_of_le j.2 hw'W⟩ : Fin W) ≠
                  ⟨g.orWire.1, lt_of_lt_of_le g.orWire.2 hw'W⟩ := fun h =>
                hjb (Fin.ext (by simpa using congrArg Fin.val h))
              simp only [hja, hja', hjb, hjb', ↓reduceIte, h3]
        · have hgpad_eq : (⟨(gpad (Fin.cast List.length_finRange ⟨k, hk_fr⟩)).1,
              (gpad (Fin.cast List.length_finRange ⟨k, hk_fr⟩)).2⟩ : CompGate W) =
              ⟨⟨0, Nat.zero_lt_succ s⟩, ⟨0, Nat.zero_lt_succ s⟩⟩ := by
            dsimp only [gpad, Fin.val_cast]
            rw [dite_eq_right hkc]
          rw [hgpad_eq, CompGate.apply_diag _ rfl]
          have hge : C₂.gates.length ≤ k := by omega
          rw [List.take_of_length_le (by omega : C₂.gates.length ≤ k + 1),
            ← List.take_of_length_le hge]
          exact ihk (by omega) j
    have hfull := hpad_inv s le_rfl ⟨0, hw'pos⟩
    rw [List.take_of_length_le (by simp), List.take_of_length_le hC₂_len] at hfull
    rw [hfull, ← hC₂_out]
    exact ((C₁.eval_permuteWires π x).trans (hC₁f x)).trans (hCf x)
  have hcard : (computableWithGates n s).card ≤ (2 * (n + 1)) ^ (s + 1) * (s + 1) ^ (2 * s) := by
    calc (computableWithGates n s).card
        ≤ (Finset.univ.image evalCode).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset ((Fin W → WireLabel n) × (Fin s → Fin W × Fin W))).card :=
          Finset.card_image_le
      _ = Fintype.card ((Fin W → WireLabel n) × (Fin s → Fin W × Fin W)) := Finset.card_univ
      _ = (2 * (n + 1)) ^ (s + 1) * ((s + 1) * (s + 1)) ^ s := by
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, WireLabel.card_eq]
      _ = (2 * (n + 1)) ^ (s + 1) * (s + 1) ^ (2 * s) := by
          congr 1; rw [← pow_two, ← pow_mul]
  refine ⟨hcard, fun hs => ?_⟩
  have hle : (2 * (n + 1)) ^ (s + 1) ≤ (2 * (n + 1)) ^ (2 * s) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc (computableWithGates n s).card
      ≤ (2 * (n + 1)) ^ (s + 1) * (s + 1) ^ (2 * s) := hcard
    _ ≤ (2 * (n + 1)) ^ (2 * s) * (s + 1) ^ (2 * s) := Nat.mul_le_mul_right _ hle
    _ = (2 * (n + 1) * (s + 1)) ^ (2 * s) := (Nat.mul_pow _ _ _).symm

/-- **Shannon Hard-Function Corollary of Remark 7:** For every `n ≥ 4`, if
`(2 * (n + 1) * (s + 1)) ^ (2 * s) < 2 ^ (2 ^ n)` (e.g., for all `s ≥ 1` below `2^n / (4 n)`),
there exists an `n`-variable Boolean function requiring strictly more than `s` comparator gates. -/
theorem exists_hard_function_comparator_gates (n s : Nat) (hs : 1 ≤ s)
    (hsmall : (2 * (n + 1) * (s + 1)) ^ (2 * s) < 2 ^ (2 ^ n)) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ (w : Nat) (C : SeqCompCircuit n w), (∀ x, C.eval x = f x) → s < C.gateCount := by
  have hcard_lt : (computableWithGates n s).card <
      (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := by
    have huniv : (Finset.univ : Finset ((Fin n → Bool) → Bool)).card = 2 ^ (2 ^ n) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    rw [huniv]
    exact lt_of_le_of_lt ((remark7_gate_count_bound n s).2 hs) hsmall
  have hne : (Finset.univ \ computableWithGates n s).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset ((Fin n → Bool) → Bool)) ⊆ computableWithGates n s :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hge := Finset.card_le_card hsub
    omega
  rcases hne with ⟨f, hf⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, computableWithGates, Finset.mem_filter] at hf
  refine ⟨f, fun w C hCf => ?_⟩
  by_contra hle
  push Not at hle
  exact hf ⟨w, C, hle, hCf⟩

/-! ### Remark 8: Explicit Gate-Overlap Witness Explaining Why Gate-Based Nechiporuk Fails -/

/-- Explicit `2 * k`-variable, `2 * k`-wire circuit witnessing Remark 8 (`Gál–Robere '20`):
wires `0 .. k - 1` carry `x₀ .. x_{k-1}` (block `S₀`), wires `k .. 2k - 1` carry `y₀ .. y_{k-1}`
(block `S₁`). First `k` gates `(j, k + j)` compute `x_j ∨ y_j` on wires `k .. 2k - 1`; then an
entire `k(k - 1)/2`-gate bubblesort subcircuit operates on wires `k .. 2k - 1`. -/
def remark8OverlapCircuit (k : Nat) (hk : 0 < k) : SeqCompCircuit (2 * k) (2 * k) where
  inits := fun i => .pos i
  gates :=
    ((List.finRange k).map fun j => ⟨⟨j.1, by omega⟩, ⟨k + j.1, by omega⟩⟩) ++
    (bubblesortGates k).map (CompGate.mapWires fun j => ⟨k + j.1, by omega⟩)
  outWire := ⟨2 * k - 1, by omega⟩

/-- Gate count of `remark8OverlapCircuit k` is exactly `k + k * (k - 1) / 2`. -/
theorem remark8OverlapCircuit_gateCount (k : Nat) (hk : 0 < k) :
    (remark8OverlapCircuit k hk).gateCount = k + k * (k - 1) / 2 := by
  dsimp only [SeqCompCircuit.gateCount, remark8OverlapCircuit]
  rw [List.length_append, List.length_map, List.length_finRange, List.length_map,
    bubblesortGates_length]

private theorem remark8_merge_step (k : Nat) :
    ∀ (m : Nat) (hm : m ≤ k) (x : Fin (2 * k) → Bool) (i : Fin (2 * k)),
      CompGate.evalList
        (((List.finRange k).take m).map fun j => ⟨⟨j.1, by omega⟩, ⟨k + j.1, by omega⟩⟩)
        x i =
      if hi : i.1 < m then x i && x ⟨k + i.1, by omega⟩
      else if k ≤ i.1 ∧ i.1 - k < m then x ⟨i.1 - k, by omega⟩ || x i
      else x i := by
  intro m
  induction m with
  | zero =>
    intro _ x i; simp
  | succ m ih =>
    intro hm x i
    have hm_lt : m < (List.finRange k).length := by simp; omega
    rw [List.take_succ_eq_append_getElem hm_lt, List.map_append, List.map_singleton,
      CompGate.evalList_append]
    simp only [List.getElem_finRange, Fin.val_cast, CompGate.evalList_cons, CompGate.evalList_nil]
    set u := CompGate.evalList
      (((List.finRange k).take m).map fun j => ⟨⟨j.1, by omega⟩, ⟨k + j.1, by omega⟩⟩) x
    have hu1 : u ⟨m, by omega⟩ = x ⟨m, by omega⟩ := by
      have h := ih (by omega) x ⟨m, by omega⟩
      change u ⟨m, by omega⟩ = _ at h
      have h1 : ¬ m < m := lt_irrefl m
      have h2 : ¬ (k ≤ m ∧ m - k < m) := by omega
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at h
      exact h
    have hu2 : u ⟨k + m, by omega⟩ = x ⟨k + m, by omega⟩ := by
      have h := ih (by omega) x ⟨k + m, by omega⟩
      change u ⟨k + m, by omega⟩ = _ at h
      have h1 : ¬ k + m < m := by omega
      have h2 : ¬ (k ≤ k + m ∧ k + m - k < m) := by omega
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at h
      exact h
    dsimp only [CompGate.apply]
    by_cases h1 : i = ⟨m, by omega⟩
    · subst h1; simp [hu1, hu2]
    · by_cases h2 : i = ⟨k + m, by omega⟩
      · subst h2
        have hnot1 : ¬ k + m < m + 1 := by omega
        have hsub : k + m - k = m := by omega
        simp [h1, hnot1, hsub, hu1, hu2]
      · have h3 : u i = _ := ih (by omega) x i
        simp only [h1, h2, ↓reduceIte, h3]
        have hi1 : i.1 ≠ m := fun h => h1 (Fin.ext h)
        have hi2 : i.1 ≠ k + m := fun h => h2 (Fin.ext h)
        by_cases hlt : i.1 < m
        · have hlt' : i.1 < m + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ i.1 < m + 1 := by omega
          by_cases hge : k ≤ i.1 ∧ i.1 - k < m
          · have hge' : k ≤ i.1 ∧ i.1 - k < m + 1 := ⟨hge.1, by omega⟩
            simp [hlt, hlt', hge, hge']
          · have hge' : ¬ (k ≤ i.1 ∧ i.1 - k < m + 1) := by omega
            simp only [hlt, hlt', hge, hge', ↓reduceDIte, ↓reduceIte]

private theorem evalList_map_upper_shift (k : Nat) (gs : List (CompGate k))
    (u : Fin (2 * k) → Bool) (r : Fin k) :
    CompGate.evalList (gs.map (CompGate.mapWires fun j => ⟨k + j.1, by omega⟩)) u
      ⟨k + r.1, by omega⟩ =
    CompGate.evalList gs (fun j => u ⟨k + j.1, by omega⟩) r := by
  induction gs generalizing u with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons, CompGate.evalList_cons]
    rw [ih]
    congr 1
    funext j
    dsimp only [CompGate.apply, CompGate.mapWires]
    by_cases h1 : j = g.andWire
    · subst h1; simp
    · have h1' : (⟨k + j.1, by omega⟩ : Fin (2 * k)) ≠ ⟨k + g.andWire.1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; exact h1 (Fin.ext (by omega))
      by_cases h2 : j = g.orWire
      · subst h2; simp [h1, h1']
      · have h2' : (⟨k + j.1, by omega⟩ : Fin (2 * k)) ≠ ⟨k + g.orWire.1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; exact h2 (Fin.ext (by omega))
        simp [h1, h1', h2, h2']

/-- **Remark 8 (`Gál–Robere '20`, Gate-Overlap Theorem):**
In `remark8OverlapCircuit k`, let `S₀ = {0 .. k - 1}` and `S₁ = {k .. 2k - 1}` be disjoint blocks
of `k` variables. Under restricting `S₁ := 0` (leaving `S₀` free) AND under restricting `S₀ := 0`
(leaving `S₁` free), ALL `k * (k - 1) / 2` bubblesort gates (indices `t ≥ k`) remain useful in
**BOTH** restricted circuits simultaneously! Thus `|G₀ ∩ G₁| ≥ k(k - 1)/2` while total gates are
only `k + k(k - 1)/2`, confirming why Nechiporuk must count wires rather than gates. -/
theorem remark8_gate_overlap_witness (k : Nat) (hk : 2 ≤ k) :
    let C := remark8OverlapCircuit k (by omega)
    let S₀ : Finset (Fin (2 * k)) := Finset.univ.filter fun i => i.1 < k
    let S₁ : Finset (Fin (2 * k)) := Finset.univ.filter fun i => k ≤ i.1
    Disjoint S₀ S₁ ∧
    C.gateCount = k + k * (k - 1) / 2 ∧
    ∀ (r : Nat) (hr : r < k * (k - 1) / 2),
      let t := k + r
      have ht : t < C.gates.length := by
        have hgc := remark8OverlapCircuit_gateCount k (by omega)
        dsimp only [C, SeqCompCircuit.gateCount] at hgc ⊢
        omega
      IsUsefulGateAt (C.restrict S₀ (fun _ => false)) t ht ∧
      IsUsefulGateAt (C.restrict S₁ (fun _ => false)) t ht := by
  intro C S₀ S₁
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  refine ⟨hdisj, remark8OverlapCircuit_gateCount k (by omega), fun r hr => ?_⟩
  intro t ht
  have hbs_len : (bubblesortGates k).length = k * (k - 1) / 2 := bubblesortGates_length k
  have hr_bs : r < (bubblesortGates k).length := by omega
  have hbu := bubblesortCircuit_allUseful k (by omega) r hr_bs
  dsimp only [IsUsefulGateAt, bubblesortCircuit] at hbu
  let bs := bubblesortGates k
  have hr_bs' : r < bs.length := hr_bs
  set g := bs[r]'hr_bs'
  have hgate_t : C.gates[t]'ht = g.mapWires (fun j => ⟨k + j.1, by omega⟩) := by
    have hlen1 : ((List.finRange k).map fun j =>
        (⟨⟨j.1, by omega⟩, ⟨k + j.1, by omega⟩⟩ : CompGate (2 * k))).length = k := by simp
    have hge : ((List.finRange k).map fun j =>
        (⟨⟨j.1, by omega⟩, ⟨k + j.1, by omega⟩⟩ : CompGate (2 * k))).length ≤ t := by omega
    simp only [C, remark8OverlapCircuit, List.getElem_append_right hge, List.getElem_map,
      hlen1, t, Nat.add_sub_cancel_left, g, bs]
  have htake_t : C.gates.take t =
      ((List.finRange k).map fun j => ⟨⟨j.1, by omega⟩, ⟨k + j.1, by omega⟩⟩) ++
      ((bubblesortGates k).take r).map (CompGate.mapWires fun j => ⟨k + j.1, by omega⟩) := by
    dsimp only [C, remark8OverlapCircuit]
    rw [List.take_append]
    have hlen1 : ((List.finRange k).map fun j =>
        (⟨⟨j.1, by omega⟩, ⟨k + j.1, by omega⟩⟩ : CompGate (2 * k))).length = k := by simp
    rw [List.take_of_length_le (by omega), hlen1, Nat.add_sub_cancel_left, ← List.map_take]
  have hhelper : ∀ (S : Finset (Fin (2 * k)))
      (lift : (Fin k → Bool) → (Fin (2 * k) → Bool)),
      (∀ z (j : Fin k),
        CompGate.evalList
          ((List.finRange k).map fun j => ⟨⟨j.1, by omega⟩, ⟨k + j.1, by omega⟩⟩)
          ((C.restrict S (fun _ => false)).initVec (lift z)) ⟨k + j.1, by omega⟩ = z j) →
      IsUsefulGateAt (C.restrict S (fun _ => false)) t ht := by
    intro S lift hlift
    dsimp only [IsUsefulGateAt]
    change IsUsefulPair ((C.restrict S (fun _ => false)).prefixVec t)
      (C.gates[t]'ht).andWire (C.gates[t]'ht).orWire
    rw [hgate_t]
    have heval : ∀ (z : Fin k → Bool) (j : Fin k),
        (C.restrict S (fun _ => false)).prefixVec t (lift z) ⟨k + j.1, by omega⟩ =
        (bubblesortCircuit k (by omega)).prefixVec r z j := by
      intro z j
      dsimp only [SeqCompCircuit.prefixVec, SeqCompCircuit.restrict]
      rw [htake_t, CompGate.evalList_append, evalList_map_upper_shift]
      congr 1; funext idx
      exact hlift z idx
    rcases hbu with ⟨⟨x, hx1, hx2⟩, ⟨y, hy1, hy2⟩⟩
    exact ⟨⟨lift x, by dsimp only [CompGate.mapWires]; rw [heval x]; exact hx1,
        by dsimp only [CompGate.mapWires]; rw [heval x]; exact hx2⟩,
      ⟨lift y, by dsimp only [CompGate.mapWires]; rw [heval y]; exact hy1,
        by dsimp only [CompGate.mapWires]; rw [heval y]; exact hy2⟩⟩
  constructor
  · apply hhelper S₀ (fun z i => if hi : i.1 < k then z ⟨i.1, hi⟩ else false)
    intro z j
    have hinit : (C.restrict S₀ (fun _ => false)).initVec
        (fun i => if hi : i.1 < k then z ⟨i.1, hi⟩ else false) =
        fun i => if hi : i.1 < k then z ⟨i.1, hi⟩ else false := by
      funext i
      dsimp only [SeqCompCircuit.initVec, SeqCompCircuit.restrict, C, remark8OverlapCircuit]
      rw [WireLabel.eval_restrict]
      by_cases hi : i.1 < k <;> simp [S₀, WireLabel.eval, hi]
    rw [hinit]
    have hmg := remark8_merge_step k k le_rfl
      (fun i => if hi : i.1 < k then z ⟨i.1, hi⟩ else false) ⟨k + j.1, by omega⟩
    rw [List.take_of_length_le (by simp)] at hmg
    rw [hmg]
    have h1 : ¬ k + j.1 < k := by omega
    have h2 : k ≤ k + j.1 ∧ k + j.1 - k < k := by omega
    have h3 : k + j.1 - k = j.1 := by omega
    simp [h1, h2, h3]
  · apply hhelper S₁ (fun z i => if hi : k ≤ i.1 then z ⟨i.1 - k, by omega⟩ else false)
    intro z j
    have hinit : (C.restrict S₁ (fun _ => false)).initVec
        (fun i => if hi : k ≤ i.1 then z ⟨i.1 - k, by omega⟩ else false) =
        fun i => if hi : k ≤ i.1 then z ⟨i.1 - k, by omega⟩ else false := by
      funext i
      dsimp only [SeqCompCircuit.initVec, SeqCompCircuit.restrict, C, remark8OverlapCircuit]
      rw [WireLabel.eval_restrict]
      by_cases hi : k ≤ i.1 <;> simp [S₁, WireLabel.eval, hi]
    rw [hinit]
    have hmg := remark8_merge_step k k le_rfl
      (fun i => if hi : k ≤ i.1 then z ⟨i.1 - k, by omega⟩ else false) ⟨k + j.1, by omega⟩
    rw [List.take_of_length_le (by simp)] at hmg
    rw [hmg]
    have h1 : ¬ k + j.1 < k := by omega
    have h2 : k ≤ k + j.1 ∧ k + j.1 - k < k := by omega
    have h3 : k + j.1 - k = j.1 := by omega
    simp [h1, h2, h3]

end PNP.GR20ComparatorCircuitLowerBoundsCore
