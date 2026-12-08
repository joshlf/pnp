/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HazardFreeCircuitCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Combinatorial Hazard Derivative, `L_u = L_+`, & `KW_f^u` `2 · 3^n - 1` `MUX_n` Bound

This module formalizes the core structural theorems linking hazard-free Boolean circuits,
monotone circuit complexity, and hazard-free Karchmer–Wigderson communication games:

1. **Positive `DeMorganCircuit` Projection & Exact DAG Equivalence `L_u(f) = L_+(f)`:**
   - Defines `DeMorganCircuit.IsPositive`, negative-literal elimination
     `toPositiveDeMorganCircuit` (`C_+`), and bidirectional simulations between positive
     `DeMorganCircuit`s and negation-free `MonotoneCircuit`s.
   - Proves `posDeMorganCircuit_hazardFree_of_monotone` and the exact gate-count identity
     `hazardFreeComplexity_eq_monotoneComplexity` (`L_u(f) = L_+(f)` for every monotone `f`,
     Ikenmeyer–Komarath–Lenzen–Lysikov–Mokhov–Sreenivasaiah, *STOC '18* / *J. ACM* '19,
     `doi:10.1145/3188745.3188912`, `doi:10.1145/3320123`).
   - Also provides dual-rail De Morgan simulation `InterpCircuit.toDualDeMorgan` (`≤ 2 * C.size`)
     preserving three-valued Kleene evaluation.

2. **Combinatorial Hazard Derivative (`pairHazardDeriv` & `dualRailHazardDeriv`):**
   - Formalizes both the pairwise transition derivative `pairHazardDeriv f x y` (`df(x; y)`) and
     the dual-rail `2n`-bit monotone hazard derivative `dualRailHazardDeriv f` (`δf`), proving
     monotonicity (`dualRailHazardDeriv_monotone`) and constructive monotone circuit compilation
     `toHazardDerivCircuit` of size `2 * C.size + 1` from any hazard-free `DeMorganCircuit`.

3. **Hazard-Free Karchmer–Wigderson Games (`KWUProtocol`, IKS '23):**
   - Formalizes `KWUProtocol n` for `KW_f^u` (Ikenmeyer–Karchmer–Sokolov, *ITCS '23*,
     `doi:10.4230/LIPIcs.ITCS.2023.74`) and constant elimination `simplifyConst`, proving exact
     size and depth equivalences (`kwU_leafCount_iff_hazardFree_formula`,
     `kwU_depth_iff_hazardFree_formula`) with hazard-free `DeMorganFormula`s.

4. **Multiplexer `MUX_n` Tight Formula Complexity `2 · 3^n - 1`:**
   - Constructs `muxFn n` and the recursive hazard-free formula `muxFormula n` of exact leaf
     count `2 * 3 ^ n - 1` and gate count `2 * 3 ^ n - 2`, alongside explicit `MUX_1` witnesses
     distinguishing `5` formula leaves (Prop 17 of IKS '23) from `4` De Morgan DAG gates and
     the `6`-gate consensus `{AND, OR, NOT}` circuit in *IKLLMS '19*.
   - Proves the matching lower bound `2 * 3 ^ n - 1 ≤ F.leafCount` for every hazard-free
     `DeMorganFormula` computing `muxFn n` via an exact integer Kronecker-inverse rank argument
     (`compatN * invN = I_{3^n}` on data leaves, `(J - compatN) * invN = -I_{3^n - 1}` off
     `u^n` on address leaves).
-/

set_option autoImplicit false

namespace PNP.HazardDerivativeMonotoneBridge

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation
  (MonoWire MonoGate MonotoneCircuit evalMonoGates evalMonoGates_length evalMonoGates_append
   evalMonoGates_getElem?_prefix InterpWire InterpGate InterpCircuit evalInterpGates
   evalInterpGates_length)
open PNP.HazardFreeCircuitCore

/-! ## Section 1: Positive `DeMorganCircuit` Projection & `L_u(f) = L_+(f)` -/

/-- Predicate asserting a `DeMorganWire n` contains no negated input literal (`sign = false`). -/
def isPositiveWire {n : Nat} : DeMorganWire n → Prop
  | .const _ => True
  | .lit _ sign => sign = true
  | .gate _ => True

/-- Predicate asserting a `DeMorganGate n` contains no negated input literals. -/
def isPositiveGate {n : Nat} : DeMorganGate n → Prop
  | .and l r => isPositiveWire l ∧ isPositiveWire r
  | .or l r => isPositiveWire l ∧ isPositiveWire r

/-- Predicate asserting every gate and output wire of `C : DeMorganCircuit n` is positive. -/
def isPositiveCircuit {n : Nat} (C : DeMorganCircuit n) : Prop :=
  isPositiveWire C.output ∧ ∀ i (hi : i < C.gates.length), isPositiveGate C.gates[i]

/-- Replace negated input literals `.lit v false` with `.const false` in a `DeMorganWire`. -/
def toPositiveDeMorganWire {n : Nat} : DeMorganWire n → DeMorganWire n
  | .const b => .const b
  | .lit v true => .lit v true
  | .lit _ false => .const false
  | .gate idx => .gate idx

/-- Replace negated input literals with `.const false` in a `DeMorganGate`. -/
def toPositiveDeMorganGate {n : Nat} : DeMorganGate n → DeMorganGate n
  | .and l r => .and (toPositiveDeMorganWire l) (toPositiveDeMorganWire r)
  | .or l r => .or (toPositiveDeMorganWire l) (toPositiveDeMorganWire r)

/-- Positive-literal projection `C_+` of `C : DeMorganCircuit n` (same gate count). -/
def toPositiveDeMorganCircuit {n : Nat} (C : DeMorganCircuit n) : DeMorganCircuit n where
  gates := C.gates.map toPositiveDeMorganGate
  output := toPositiveDeMorganWire C.output

/-- `toPositiveDeMorganCircuit` preserves circuit size. -/
@[simp] theorem toPositiveDeMorganCircuit_size {n : Nat} (C : DeMorganCircuit n) :
    (toPositiveDeMorganCircuit C).size = C.size :=
  List.length_map _

/-- `toPositiveDeMorganCircuit` always yields a positive circuit (`isPositiveCircuit`). -/
theorem toPositiveDeMorganCircuit_isPositive {n : Nat} (C : DeMorganCircuit n) :
    isPositiveCircuit (toPositiveDeMorganCircuit C) := by
  have hw : ∀ w : DeMorganWire n, isPositiveWire (toPositiveDeMorganWire w) := by
    rintro (_ | ⟨_, _ | _⟩ | _) <;> simp [toPositiveDeMorganWire, isPositiveWire]
  refine ⟨hw C.output, fun i hi => ?_⟩
  have hi' : i < C.gates.length := by simpa [toPositiveDeMorganCircuit] using hi
  simp only [toPositiveDeMorganCircuit, List.getElem_map]
  cases C.gates[i]'hi' <;> exact ⟨hw _, hw _⟩

/-- `toPositiveDeMorganCircuit` preserves `WellFormed`. -/
theorem toPositiveDeMorganCircuit_wellFormed {n : Nat} {C : DeMorganCircuit n}
    (hWF : C.WellFormed) : (toPositiveDeMorganCircuit C).WellFormed := by
  have hw : ∀ b (w : DeMorganWire n), (toPositiveDeMorganWire w).valid b = w.valid b := by
    intro b w; rcases w with _ | ⟨_, _ | _⟩ | _ <;> rfl
  refine ⟨by simpa [toPositiveDeMorganCircuit, hw] using hWF.1, fun i hi => ?_⟩
  have hi' : i < C.gates.length := by simpa [toPositiveDeMorganCircuit] using hi
  have hg := hWF.2 i hi'
  simp only [toPositiveDeMorganCircuit, List.getElem_map]
  cases h : C.gates[i] <;> simp [h, DeMorganGate.valid, toPositiveDeMorganGate, hw] at hg ⊢ <;> exact hg

/-- Embed a `MonoWire` into a positive `DeMorganWire`. -/
def monoWireToDeMorgan {n : Nat} : MonoWire n → DeMorganWire n
  | .const b => .const b
  | .var v => .lit v true
  | .gate idx => .gate idx

/-- Embed a `MonoGate` into a positive `DeMorganGate`. -/
def monoGateToDeMorgan {n : Nat} : MonoGate n → DeMorganGate n
  | .and l r => .and (monoWireToDeMorgan l) (monoWireToDeMorgan r)
  | .or l r => .or (monoWireToDeMorgan l) (monoWireToDeMorgan r)

/-- Embed a `MonotoneCircuit n` into a positive `DeMorganCircuit n` of exact same size. -/
def monotoneCircuitToDeMorgan {n : Nat} (C : MonotoneCircuit n) : DeMorganCircuit n where
  gates := C.gates.map monoGateToDeMorgan
  output := monoWireToDeMorgan C.output

/-- Embed a `DeMorganWire` into `MonoWire` (mapping negative literals to `false`). -/
def deMorganWireToMono {n : Nat} : DeMorganWire n → MonoWire n
  | .const b => .const b
  | .lit v true => .var v
  | .lit _ false => .const false
  | .gate idx => .gate idx

/-- Embed a `DeMorganGate` into `MonoGate`. -/
def deMorganGateToMono {n : Nat} : DeMorganGate n → MonoGate n
  | .and l r => .and (deMorganWireToMono l) (deMorganWireToMono r)
  | .or l r => .or (deMorganWireToMono l) (deMorganWireToMono r)

/-- Project any `DeMorganCircuit n` into a negation-free `MonotoneCircuit n` of the same size
(matching `toPositiveDeMorganCircuit` identically on evaluation). -/
def deMorganCircuitToMonotone {n : Nat} (C : DeMorganCircuit n) : MonotoneCircuit n where
  gates := C.gates.map deMorganGateToMono
  output := deMorganWireToMono C.output

/-- Exact specification of `monotoneCircuitToDeMorgan`: preserves well-formedness, positivity,
size, and Boolean evaluation. -/
theorem monotoneCircuitToDeMorgan_spec {n : Nat} (C : MonotoneCircuit n) :
    isPositiveCircuit (monotoneCircuitToDeMorgan C) ∧
    (C.WellFormed ↔ (monotoneCircuitToDeMorgan C).WellFormed) ∧
    (monotoneCircuitToDeMorgan C).size = C.size ∧
    (∀ z : Assignment n, (monotoneCircuitToDeMorgan C).eval z = C.eval z) := by
  have hwPos : ∀ w : MonoWire n, isPositiveWire (monoWireToDeMorgan w) := by
    intro w; cases w <;> simp [monoWireToDeMorgan, isPositiveWire]
  have hwVal : ∀ b (w : MonoWire n), (monoWireToDeMorgan w).valid b = w.valid b := fun b w => by
    cases w <;> rfl
  have hevW : ∀ z vals (w : MonoWire n),
      (monoWireToDeMorgan w).eval z vals = w.eval z vals := fun z vals w => by
    cases w <;> simp [monoWireToDeMorgan, DeMorganWire.eval, MonoWire.eval]
  have hevG : ∀ (gs : List (MonoGate n)) (z : Assignment n) (acc : List Bool),
      evalDeMorganGates z (gs.map monoGateToDeMorgan) acc = evalMonoGates z gs acc := by
    intro gs z; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc; simp only [List.map_cons, evalDeMorganGates, evalMonoGates, List.foldl_cons]
        have hg : (monoGateToDeMorgan g).eval z acc = g.eval z acc := by
          cases g <;> simp [monoGateToDeMorgan, DeMorganGate.eval, MonoGate.eval, hevW]
        rw [hg]; exact ih _
  refine ⟨⟨hwPos C.output, fun i hi => ?_⟩,
    ?_, by simp [monotoneCircuitToDeMorgan, DeMorganCircuit.size, MonotoneCircuit.size], fun z => ?_⟩
  · have hi' : i < C.gates.length := by simpa [monotoneCircuitToDeMorgan] using hi
    simp only [monotoneCircuitToDeMorgan, List.getElem_map]
    cases C.gates[i]'hi' <;> exact ⟨hwPos _, hwPos _⟩
  · simp only [MonotoneCircuit.WellFormed, DeMorganCircuit.WellFormed, monotoneCircuitToDeMorgan,
      List.length_map, List.getElem_map, hwVal]
    constructor
    · rintro ⟨ho, hg⟩; refine ⟨ho, fun i hi => ?_⟩
      have h := hg i hi; cases hg' : C.gates[i] <;> simp [hg', monoGateToDeMorgan,
        DeMorganGate.valid, MonoGate.valid, hwVal] at h ⊢ <;> exact h
    · rintro ⟨ho, hg⟩; refine ⟨ho, fun i hi => ?_⟩
      have h := hg i hi; cases hg' : C.gates[i] <;> simp [hg', monoGateToDeMorgan,
        DeMorganGate.valid, MonoGate.valid, hwVal] at h ⊢ <;> exact h
  · simp only [DeMorganCircuit.eval, MonotoneCircuit.eval, monotoneCircuitToDeMorgan, hevG, hevW]

/-- Exact specification of `deMorganCircuitToMonotone`: preserves well-formedness and size,
and agrees semantically with `toPositiveDeMorganCircuit`. -/
theorem deMorganCircuitToMonotone_spec {n : Nat} (C : DeMorganCircuit n) :
    (C.WellFormed → (deMorganCircuitToMonotone C).WellFormed) ∧
    (deMorganCircuitToMonotone C).size = C.size ∧
    (∀ z : Assignment n,
      (deMorganCircuitToMonotone C).eval z = (toPositiveDeMorganCircuit C).eval z) := by
  have hwVal : ∀ b (w : DeMorganWire n),
      (deMorganWireToMono w).valid b = (toPositiveDeMorganWire w).valid b := by
    intro b w; rcases w with _ | ⟨_, _ | _⟩ | _ <;> rfl
  have hevW : ∀ z vals (w : DeMorganWire n),
      (deMorganWireToMono w).eval z vals = (toPositiveDeMorganWire w).eval z vals := by
    intro z vals w; rcases w with _ | ⟨_, _ | _⟩ | _ <;>
      simp [deMorganWireToMono, toPositiveDeMorganWire, MonoWire.eval, DeMorganWire.eval]
  have hevG : ∀ (gs : List (DeMorganGate n)) (z : Assignment n) (acc : List Bool),
      evalMonoGates z (gs.map deMorganGateToMono) acc =
        evalDeMorganGates z (gs.map toPositiveDeMorganGate) acc := by
    intro gs z; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc; simp only [List.map_cons, evalMonoGates, evalDeMorganGates, List.foldl_cons]
        have hg : (deMorganGateToMono g).eval z acc = (toPositiveDeMorganGate g).eval z acc := by
          cases g <;> simp [deMorganGateToMono, toPositiveDeMorganGate, MonoGate.eval,
            DeMorganGate.eval, hevW]
        rw [hg]; exact ih _
  refine ⟨fun hWF => ?_, by simp [deMorganCircuitToMonotone, MonotoneCircuit.size, DeMorganCircuit.size],
    fun z => ?_⟩
  · have hp := toPositiveDeMorganCircuit_wellFormed hWF
    refine ⟨by simpa [deMorganCircuitToMonotone, toPositiveDeMorganCircuit, hwVal] using hp.1,
      fun i hi => ?_⟩
    have hi' : i < C.gates.length := by simpa [deMorganCircuitToMonotone] using hi
    have hgi := hp.2 i (by simpa [toPositiveDeMorganCircuit] using hi')
    simp only [deMorganCircuitToMonotone, List.getElem_map]
    simp only [toPositiveDeMorganCircuit, List.getElem_map] at hgi
    cases h : C.gates[i] <;> simp [h, deMorganGateToMono, toPositiveDeMorganGate, MonoGate.valid,
      DeMorganGate.valid, hwVal] at hgi ⊢ <;> exact hgi
  · simp only [MonotoneCircuit.eval, DeMorganCircuit.eval, deMorganCircuitToMonotone,
      toPositiveDeMorganCircuit, hevG, hevW]

private theorem list_getD_append_cons {α : Type} (xs : List α) (y : α) (d : α) (i : Nat) :
    (xs ++ [y]).getD i d = if i = xs.length then y else xs.getD i d := by
  by_cases heq : i = xs.length
  · subst heq; simp [List.getD_eq_getElem?_getD]
  · by_cases hlt : i < xs.length
    · simp [heq, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    · have hge : (xs ++ [y]).length ≤ i := by rw [List.length_append, List.length_singleton]; omega
      have hge0 : xs.length ≤ i := Nat.le_of_not_lt hlt
      simp [heq, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, List.getElem?_eq_none hge0]

private theorem deMorganWire_pos_k3_one {n : Nat} (x : Fin n → K3) :
    let aMin : Assignment n := fun j => match x j with | .one => true | _ => false
    ∀ (vB : List Bool) (vK : List K3),
      vB.length = vK.length → (∀ i, vB.getD i false = true → vK.getD i .zero = .one) →
      ∀ w : DeMorganWire n, isPositiveWire w → w.eval aMin vB = true → w.evalK3 x vK = .one := by
  intro aMin vB vK _ hv w hwPos hw
  rcases w with b | ⟨v, s⟩ | idx
  · cases b <;> [cases hw; rfl]
  · cases s
    · cases hwPos
    · cases hx : x v <;> simp [DeMorganWire.eval, aMin, hx] at hw
      simp [DeMorganWire.evalK3, hx]
  · exact hv idx hw

private theorem deMorganWire_pos_k3_zero {n : Nat} (x : Fin n → K3) :
    let aMax : Assignment n := fun j => match x j with | .zero => false | _ => true
    ∀ (vB : List Bool) (vK : List K3),
      vB.length = vK.length → (∀ i, vB.getD i false = false → vK.getD i .zero = .zero) →
      ∀ w : DeMorganWire n, isPositiveWire w → w.eval aMax vB = false → w.evalK3 x vK = .zero := by
  intro aMax vB vK _ hv w hwPos hw
  rcases w with b | ⟨v, s⟩ | idx
  · cases b <;> [rfl; cases hw]
  · cases s
    · cases hwPos
    · cases hx : x v <;> simp [DeMorganWire.eval, aMax, hx] at hw
      simp [DeMorganWire.evalK3, hx]
  · exact hv idx hw

/-- Any positive well-formed `DeMorganCircuit` is unconditionally hazard-free for its own
Boolean function (`C.eval`). -/
theorem posDeMorganCircuit_hazardFree {n : Nat} {C : DeMorganCircuit n}
    (hWF : C.WellFormed) (hPos : isPositiveCircuit C) : C.IsHazardFreeFor C.eval := by
  refine ⟨hWF, fun x => ?_⟩
  let aMin : Assignment n := fun j => match x j with | .one => true | _ => false
  let aMax : Assignment n := fun j => match x j with | .zero => false | _ => true
  have hgMin : ∀ (gs : List (DeMorganGate n)) (vB : List Bool) (vK : List K3),
      (∀ g ∈ gs, isPositiveGate g) → vB.length = vK.length →
      (∀ i, vB.getD i false = true → vK.getD i .zero = .one) →
      (evalDeMorganGates aMin gs vB).length = (evalDeMorganGatesK3 x gs vK).length ∧
      ∀ i, (evalDeMorganGates aMin gs vB).getD i false = true →
        (evalDeMorganGatesK3 x gs vK).getD i .zero = .one := by
    intro gs; induction gs with
    | nil => intro vB vK _ hl hv; exact ⟨hl, hv⟩
    | cons g gs ih =>
        intro vB vK hgs hl hv
        have hgP := hgs g List.mem_cons_self
        have hstep : g.eval aMin vB = true → g.evalK3 x vK = .one := fun h => by
          cases g with
          | and l r =>
              simp only [DeMorganGate.eval, Bool.and_eq_true] at h
              simp [DeMorganGate.evalK3, deMorganWire_pos_k3_one x vB vK hl hv l hgP.1 h.1,
                deMorganWire_pos_k3_one x vB vK hl hv r hgP.2 h.2, K3.and]
          | or l r =>
              simp only [DeMorganGate.eval, Bool.or_eq_true] at h
              rcases h with h | h
              · simp [DeMorganGate.evalK3, deMorganWire_pos_k3_one x vB vK hl hv l hgP.1 h, K3.or]
              · rw [DeMorganGate.evalK3, deMorganWire_pos_k3_one x vB vK hl hv r hgP.2 h]
                cases (l.evalK3 x vK) <;> rfl
        refine ih _ _ (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
          (by simp [hl]) fun i hi => ?_
        rw [list_getD_append_cons, hl] at hi
        rw [list_getD_append_cons]
        split_ifs at hi ⊢
        · exact hstep hi
        · exact hv i hi
  have hgMax : ∀ (gs : List (DeMorganGate n)) (vB : List Bool) (vK : List K3),
      (∀ g ∈ gs, isPositiveGate g) → vB.length = vK.length →
      (∀ i, vB.getD i false = false → vK.getD i .zero = .zero) →
      (evalDeMorganGates aMax gs vB).length = (evalDeMorganGatesK3 x gs vK).length ∧
      ∀ i, (evalDeMorganGates aMax gs vB).getD i false = false →
        (evalDeMorganGatesK3 x gs vK).getD i .zero = .zero := by
    intro gs; induction gs with
    | nil => intro vB vK _ hl hv; exact ⟨hl, hv⟩
    | cons g gs ih =>
        intro vB vK hgs hl hv
        have hgP := hgs g List.mem_cons_self
        have hstep : g.eval aMax vB = false → g.evalK3 x vK = .zero := fun h => by
          cases g with
          | and l r =>
              simp only [DeMorganGate.eval, Bool.and_eq_false_eq_eq_false_or_eq_false] at h
              rcases h with h | h
              · simp [DeMorganGate.evalK3, deMorganWire_pos_k3_zero x vB vK hl hv l hgP.1 h, K3.and]
              · rw [DeMorganGate.evalK3, deMorganWire_pos_k3_zero x vB vK hl hv r hgP.2 h]
                cases (l.evalK3 x vK) <;> rfl
          | or l r =>
              simp only [DeMorganGate.eval, Bool.or_eq_false_iff] at h
              simp [DeMorganGate.evalK3, deMorganWire_pos_k3_zero x vB vK hl hv l hgP.1 h.1,
                deMorganWire_pos_k3_zero x vB vK hl hv r hgP.2 h.2, K3.or]
        refine ih _ _ (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
          (by simp [hl]) fun i hi => ?_
        rw [list_getD_append_cons, hl] at hi
        rw [list_getD_append_cons]
        split_ifs at hi ⊢
        · exact hstep hi
        · exact hv i hi
  have hgsP : ∀ g ∈ C.gates, isPositiveGate g := fun g hg => by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hg; exact heq ▸ hPos.2 i hi
  have h1 : C.eval aMin = true → C.evalK3 x = .one := fun he => by
    obtain ⟨hl, hv⟩ := hgMin C.gates [] [] hgsP rfl (fun _ h => by cases h)
    exact deMorganWire_pos_k3_one x _ _ hl hv C.output hPos.1 he
  have h0 : C.eval aMax = false → C.evalK3 x = .zero := fun he => by
    obtain ⟨hl, hv⟩ := hgMax C.gates [] [] hgsP rfl (fun _ _ => rfl)
    exact deMorganWire_pos_k3_zero x _ _ hl hv C.output hPos.1 he
  have hs := (deMorganCircuit_toInterpCircuit_spec C).2.2
  have hsound : K3.InfoLe (C.evalK3 x) (hazardExt C.eval x) := by
    have hst := interpCircuitEvalK3_sound C.toInterpCircuit x
    have hev : C.toInterpCircuit.eval = C.eval := funext hs.1
    rwa [hs.2, hev] at hst
  cases hx : hazardExt C.eval x with
  | one =>
      exact h1 ((hazardExt_eq_one_iff C.eval x).mp hx aMin fun j => by
        dsimp [aMin, K3.resolves]; cases x j <;> rfl)
  | zero =>
      exact h0 ((hazardExt_eq_zero_iff C.eval x).mp hx aMax fun j => by
        dsimp [aMax, K3.resolves]; cases x j <;> rfl)
  | unk =>
      rw [hx] at hsound
      rcases hsound with h | h <;> exact h

/-- Any positive well-formed `DeMorganCircuit` computes a monotone Boolean function. -/
theorem eval_monotone_of_isPositive {n : Nat} {C : DeMorganCircuit n}
    (hPos : isPositiveCircuit C) : IsMonotoneBool C.eval := by
  intro a b hab
  have hev := (deMorganCircuitToMonotone_spec C).2.2
  have hpos_id : toPositiveDeMorganCircuit C = C := by
    have hw : ∀ w : DeMorganWire n, isPositiveWire w → toPositiveDeMorganWire w = w := by
      rintro (_ | ⟨_, _ | _⟩ | _) h
      · rfl
      · cases h
      · rfl
      · rfl
    have hg : ∀ g : DeMorganGate n, isPositiveGate g → toPositiveDeMorganGate g = g := by
      intro g hg'; cases g <;> simp [toPositiveDeMorganGate, hw _ hg'.1, hw _ hg'.2]
    have hmap : ∀ gs : List (DeMorganGate n), (∀ g ∈ gs, isPositiveGate g) →
        gs.map toPositiveDeMorganGate = gs := fun gs hgs => by
      induction gs with
      | nil => rfl
      | cons g gs ih =>
          simp only [List.map_cons, hg g (hgs g List.mem_cons_self),
            ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))]
    rcases C with ⟨gs, out⟩
    simp only [toPositiveDeMorganCircuit, hw out hPos.1, hmap gs fun g hg' => by
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hg'; exact heq ▸ hPos.2 i hi]
  rw [hpos_id] at hev
  rw [← hev a, ← hev b]
  cases ha : (deMorganCircuitToMonotone C).eval a with
  | false => exact Bool.false_le _
  | true =>
      have htb := (deMorganCircuitToMonotone C).eval_monotone (z₁ := a) (z₂ := b)
        (fun v hv => by have := hab v; rw [hv] at this; exact Bool.eq_true_of_true_le this) ha
      rw [htb]

/-- **IKLLMS (`L_u = L_+`) Structural Projection (`posDeMorganCircuit_hazardFree_of_monotone`):**
If `f` is monotone (`IsMonotoneBool f`) and `C : DeMorganCircuit n` is hazard-free for `f`,
then replacing every negative literal `.lit v false` with `.const false` produces a positive
circuit `C_+` (`toPositiveDeMorganCircuit C`) of identical size `C_+.size = C.size` that is
still well-formed and hazard-free for `f` (*STOC '18* / *J. ACM* '19). -/
theorem posDeMorganCircuit_hazardFree_of_monotone {n : Nat} {f : Assignment n → Bool}
    (hf : IsMonotoneBool f) {C : DeMorganCircuit n} (hHF : C.IsHazardFreeFor f) :
    isPositiveCircuit (toPositiveDeMorganCircuit C) ∧
    (toPositiveDeMorganCircuit C).size = C.size ∧
    (toPositiveDeMorganCircuit C).IsHazardFreeFor f := by
  have hleW : ∀ (a : Assignment n) (vP v : List Bool) (w : DeMorganWire n),
      (∀ i, vP.getD i false = true → v.getD i false = true) →
      (toPositiveDeMorganWire w).eval a vP = true → w.eval a v = true := by
    intro a vP v w hv h
    rcases w with _ | ⟨_, _ | _⟩ | idx
    · exact h
    · cases h
    · exact h
    · exact hv idx h
  have hleG : ∀ (a : Assignment n) (gs : List (DeMorganGate n)) (vP v : List Bool),
      vP.length = v.length → (∀ i, vP.getD i false = true → v.getD i false = true) →
      (evalDeMorganGates a (gs.map toPositiveDeMorganGate) vP).length = (evalDeMorganGates a gs v).length ∧
      ∀ i, (evalDeMorganGates a (gs.map toPositiveDeMorganGate) vP).getD i false = true →
        (evalDeMorganGates a gs v).getD i false = true := by
    intro a gs; induction gs with
    | nil => intro vP v hl hv; exact ⟨hl, hv⟩
    | cons g gs ih =>
        intro vP v hl hv
        have hstep : (toPositiveDeMorganGate g).eval a vP = true → g.eval a v = true := fun h => by
          cases g with
          | and l r =>
              simp only [toPositiveDeMorganGate, DeMorganGate.eval, Bool.and_eq_true] at h ⊢
              exact ⟨hleW a vP v l hv h.1, hleW a vP v r hv h.2⟩
          | or l r =>
              simp only [toPositiveDeMorganGate, DeMorganGate.eval, Bool.or_eq_true] at h ⊢
              exact h.elim (fun hl' => Or.inl (hleW a vP v l hv hl'))
                (fun hr' => Or.inr (hleW a vP v r hv hr'))
        refine ih _ _ (by simp [hl]) fun i hi => ?_
        rw [list_getD_append_cons] at hi
        rw [list_getD_append_cons, ← hl]
        split_ifs at hi ⊢
        · exact hstep hi
        · exact hv i hi
  have hle : ∀ a, (toPositiveDeMorganCircuit C).eval a ≤ C.eval a := fun a => by
    obtain ⟨_, hv⟩ := hleG a C.gates [] [] rfl (fun _ h => h)
    cases h : (toPositiveDeMorganCircuit C).eval a with
    | false => exact Bool.false_le _
    | true =>
        simp only [DeMorganCircuit.eval, toPositiveDeMorganCircuit] at h ⊢
        rw [hleW a _ _ C.output hv h]
  have honeW : ∀ (a : Assignment n) (vK : List K3) (vP : List Bool) (w : DeMorganWire n),
      (∀ i, vK.getD i .zero = .one → vP.getD i false = true) →
      w.evalK3 (fun j => if a j then .one else .unk) vK = .one →
      (toPositiveDeMorganWire w).eval a vP = true := by
    intro a vK vP w hv hk
    rcases w with b | ⟨v, _ | _⟩ | idx
    · cases b <;> [cases hk; rfl]
    · cases ha : a v <;> simp [DeMorganWire.evalK3, ha, K3.not] at hk
    · cases ha : a v <;> simp [DeMorganWire.evalK3, ha] at hk
      simp [toPositiveDeMorganWire, DeMorganWire.eval, ha]
    · exact hv idx hk
  have honeG : ∀ (a : Assignment n) (gs : List (DeMorganGate n)) (vK : List K3) (vP : List Bool),
      vK.length = vP.length → (∀ i, vK.getD i .zero = .one → vP.getD i false = true) →
      (evalDeMorganGatesK3 (fun j => if a j then .one else .unk) gs vK).length =
        (evalDeMorganGates a (gs.map toPositiveDeMorganGate) vP).length ∧
      ∀ i, (evalDeMorganGatesK3 (fun j => if a j then .one else .unk) gs vK).getD i .zero = .one →
        (evalDeMorganGates a (gs.map toPositiveDeMorganGate) vP).getD i false = true := by
    intro a gs; induction gs with
    | nil => intro vK vP hl hv; exact ⟨hl, hv⟩
    | cons g gs ih =>
        intro vK vP hl hv
        have hstep : g.evalK3 (fun j => if a j then .one else .unk) vK = .one →
            (toPositiveDeMorganGate g).eval a vP = true := fun h => by
          cases g with
          | and l r =>
              simp only [DeMorganGate.evalK3, K3.and_eq_one_iff] at h
              simp [toPositiveDeMorganGate, DeMorganGate.eval,
                honeW a vK vP l hv h.1, honeW a vK vP r hv h.2]
          | or l r =>
              simp only [DeMorganGate.evalK3, K3.or_eq_one_iff] at h
              rcases h with hl' | hr' <;> simp [toPositiveDeMorganGate, DeMorganGate.eval]
              · exact Or.inl (honeW a vK vP l hv hl')
              · exact Or.inr (honeW a vK vP r hv hr')
        refine ih _ _ (by simp [hl]) fun i hi => ?_
        rw [list_getD_append_cons] at hi
        rw [list_getD_append_cons, ← hl]
        split_ifs at hi ⊢
        · exact hstep hi
        · exact hv i hi
  have hevC : ∀ a, C.eval a = f a := fun a => K3.ofBool_injective (by
    have hk := hHF.2 (fun i => K3.ofBool (a i))
    have hspec := deMorganCircuit_toInterpCircuit_spec C
    rw [← hspec.2.2.2, interpCircuitEvalK3_ofBool, hspec.2.2.1] at hk
    rw [hk, hazardExt_ofBool])
  have hevPos : (toPositiveDeMorganCircuit C).eval = f := funext fun a => Bool.eq_iff_iff.mpr
    ⟨fun h => (hevC a) ▸ Bool.eq_true_of_true_le (h ▸ hle a), fun hfa => by
      have hk1 : C.evalK3 (fun j => if a j then .one else .unk) = .one := by
        rw [hHF.2]
        refine (hazardExt_eq_one_iff f _).mpr fun b hb => Bool.eq_true_of_true_le (hfa ▸ hf a b fun i => ?_)
        have hi := hb i; cases ha : a i
        · exact Bool.false_le _
        · simp [ha, K3.resolves] at hi; rw [hi]
      obtain ⟨_, hv⟩ := honeG a C.gates [] [] rfl (fun _ h => by cases h)
      exact honeW a _ _ C.output hv hk1⟩
  have hHFpos := posDeMorganCircuit_hazardFree (toPositiveDeMorganCircuit_wellFormed hHF.1)
    (toPositiveDeMorganCircuit_isPositive C)
  refine ⟨toPositiveDeMorganCircuit_isPositive C, toPositiveDeMorganCircuit_size C, hHFpos.1, fun x => ?_⟩
  rw [hHFpos.2 x, hevPos]

/-- Bounded monotone DAG circuit complexity predicate `L_+(f) ≤ s`. -/
def HasMonotoneCircuitSizeLe {n : Nat} (f : Assignment n → Bool) (s : Nat) : Prop :=
  ∃ C : MonotoneCircuit n, C.WellFormed ∧ (∀ z : Assignment n, C.eval z = f z) ∧ C.size ≤ s

/-- Exact monotone-to-hazard-free DAG size equivalence (`HasHazardFreeDeMorganSizeLe f s ↔
HasMonotoneCircuitSizeLe f s`) for every monotone Boolean function `f`. -/
theorem monotone_hazardFree_size_iff {n : Nat} {f : Assignment n → Bool}
    (hf : IsMonotoneBool f) (s : Nat) :
    HasHazardFreeDeMorganSizeLe f s ↔ HasMonotoneCircuitSizeLe f s := by
  constructor
  · rintro ⟨C, hHF, hsz⟩
    obtain ⟨_, hszPos, hHFpos⟩ := posDeMorganCircuit_hazardFree_of_monotone hf hHF
    have hm := deMorganCircuitToMonotone_spec C
    refine ⟨deMorganCircuitToMonotone C, hm.1 hHF.1, fun z => (hm.2.2 z).trans ?_, hm.2.1 ▸ hsz⟩
    exact K3.ofBool_injective (by
      have := hHFpos.2 (fun i => K3.ofBool (z i))
      have hs := deMorganCircuit_toInterpCircuit_spec (toPositiveDeMorganCircuit C)
      rw [← hs.2.2.2, interpCircuitEvalK3_ofBool, hs.2.2.1] at this
      rw [this, hazardExt_ofBool])
  · rintro ⟨C, hWF, hev, hsz⟩
    have hm := monotoneCircuitToDeMorgan_spec C
    have hHF := posDeMorganCircuit_hazardFree (hm.2.1.mp hWF) hm.1
    refine ⟨monotoneCircuitToDeMorgan C, ⟨hHF.1, fun x => (hHF.2 x).trans ?_⟩, hm.2.2.1 ▸ hsz⟩
    congr 1; funext z; exact hm.2.2.2 z ▸ hev z

/-- Every monotone Boolean function admits a well-formed `MonotoneCircuit`. -/
theorem hasMonotoneCircuitSizeLe_exists {n : Nat} {f : Assignment n → Bool} (hf : IsMonotoneBool f) :
    ∃ s : Nat, HasMonotoneCircuitSizeLe f s := by
  obtain ⟨s, hs⟩ := hasHazardFreeDeMorganSizeLe_exists f
  exact ⟨s, (monotone_hazardFree_size_iff hf s).mp hs⟩

/-- Exact monotone DAG circuit complexity `L_+(f)` of a monotone `f : Assignment n → Bool`. -/
noncomputable def monotoneComplexity {n : Nat} {f : Assignment n → Bool} (hf : IsMonotoneBool f) : Nat :=
  @Nat.find (HasMonotoneCircuitSizeLe f) (Classical.decPred _) (hasMonotoneCircuitSizeLe_exists hf)

/-- Universality and minimality specification of `monotoneComplexity` (`L_+(f)`). -/
theorem monotoneComplexity_spec {n : Nat} {f : Assignment n → Bool} (hf : IsMonotoneBool f) :
    HasMonotoneCircuitSizeLe f (monotoneComplexity hf) ∧
    ∀ s, HasMonotoneCircuitSizeLe f s → monotoneComplexity hf ≤ s :=
  ⟨@Nat.find_spec (HasMonotoneCircuitSizeLe f) (Classical.decPred _) (hasMonotoneCircuitSizeLe_exists hf),
    fun _ hs => @Nat.find_min' (HasMonotoneCircuitSizeLe f) (Classical.decPred _)
      (hasMonotoneCircuitSizeLe_exists hf) _ hs⟩

/-- **Exact Monotone-to-Hazard-Free DAG Complexity Identity (`L_u(f) = L_+(f)`):**
For every monotone Boolean function `f : Assignment n → Bool`, its minimum hazard-free De Morgan
DAG complexity equals its minimum monotone circuit complexity
(IKLLMS, *STOC '18*, `doi:10.1145/3188745.3188912`; *J. ACM* '19, `doi:10.1145/3320123`). -/
theorem hazardFreeComplexity_eq_monotoneComplexity {n : Nat} {f : Assignment n → Bool}
    (hf : IsMonotoneBool f) :
    hazardFreeComplexity f = monotoneComplexity hf := by
  have h1 := hazardFreeComplexity_spec f
  have h2 := monotoneComplexity_spec hf
  exact Nat.le_antisymm
    (h1.2 _ ((monotone_hazardFree_size_iff hf _).mpr h2.1))
    (h2.2 _ ((monotone_hazardFree_size_iff hf _).mp h1.1))

private def dualWirePos {n : Nat} : InterpWire n → DeMorganWire n
  | .const b => .const b
  | .lit v s => .lit v s
  | .gate idx => .gate (2 * idx)

private def dualWireNeg {n : Nat} : InterpWire n → DeMorganWire n
  | .const b => .const (!b)
  | .lit v s => .lit v (!s)
  | .gate idx => .gate (2 * idx + 1)

private def dualGatePair {n : Nat} : InterpGate n → DeMorganGate n × DeMorganGate n
  | .not w => (.and (dualWireNeg w) (dualWireNeg w), .and (dualWirePos w) (dualWirePos w))
  | .and l r => (.and (dualWirePos l) (dualWirePos r), .or (dualWireNeg l) (dualWireNeg r))
  | .or l r => (.or (dualWirePos l) (dualWirePos r), .and (dualWireNeg l) (dualWireNeg r))

private def dualGatesAux {n : Nat} : List (InterpGate n) → List (DeMorganGate n)
  | [] => []
  | g :: gs =>
      let p := dualGatePair g
      p.1 :: p.2 :: dualGatesAux gs

/-- Dual-rail simulation converting an arbitrary `InterpCircuit n` into a `DeMorganCircuit n`
of size `2 * C.size`, pushing internal `NOT` gates to literals while preserving `eval` and `evalK3`. -/
def interpCircuitToDualDeMorgan {n : Nat} (C : InterpCircuit n) : DeMorganCircuit n where
  gates := dualGatesAux C.gates
  output := dualWirePos C.output

/-- Exact specification of `interpCircuitToDualDeMorgan`: preserves well-formedness, gives
size `2 * C.size`, and preserves both Boolean `eval` and three-valued `evalK3`. -/
theorem interpCircuitToDualDeMorgan_spec {n : Nat} (C : InterpCircuit n) :
    (C.WellFormed → (interpCircuitToDualDeMorgan C).WellFormed) ∧
    (interpCircuitToDualDeMorgan C).size = 2 * C.size ∧
    (C.WellFormed → ∀ z : Assignment n, (interpCircuitToDualDeMorgan C).eval z = C.eval z) ∧
    (C.WellFormed → ∀ x : Fin n → K3,
      (interpCircuitToDualDeMorgan C).evalK3 x = interpCircuitEvalK3 C x) := by
  have hlenD : ∀ gs : List (InterpGate n), (dualGatesAux gs).length = 2 * gs.length := fun gs => by
    induction gs with
    | nil => rfl
    | cons _ _ ih => simp only [dualGatesAux, List.length_cons, ih]; omega
  have hgetD : ∀ (gs : List (InterpGate n)) (i : Nat) (hi : i < gs.length),
      let dg := dualGatesAux gs
      dg[2 * i]'(by simp [dg, hlenD]; omega) = (dualGatePair gs[i]).1 ∧
      dg[2 * i + 1]'(by simp [dg, hlenD]; omega) = (dualGatePair gs[i]).2 := by
    intro gs; induction gs with
    | nil => intro i hi; cases hi
    | cons g gs ih =>
        intro i hi; cases i with
        | zero => exact ⟨rfl, rfl⟩
        | succ i' =>
            have h1 : 2 * (i' + 1) = (2 * i') + 2 := by omega
            have h2 : 2 * (i' + 1) + 1 = (2 * i' + 1) + 2 := by omega
            simpa [dualGatesAux, h1, h2] using ih i' (by simpa using hi)
  have hwVal : ∀ b (w : InterpWire n), w.valid b = true →
      (dualWirePos w).valid (2 * b) = true ∧ (dualWireNeg w).valid (2 * b) = true := by
    intro b w hw; rcases w with _ | _ | idx
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · have h := of_decide_eq_true hw
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  have hwf : C.WellFormed → (interpCircuitToDualDeMorgan C).WellFormed := fun ⟨ho, hg⟩ => by
    refine ⟨by simpa [interpCircuitToDualDeMorgan, hlenD] using (hwVal C.gates.length C.output ho).1,
      fun j hj => ?_⟩
    have hj' : j < 2 * C.gates.length := by simpa [interpCircuitToDualDeMorgan, hlenD] using hj
    let q := j / 2
    have hq : q < C.gates.length := by omega
    have hgd := hg q hq
    obtain ⟨hg0, hg1⟩ := hgetD C.gates q hq
    let dg := dualGatesAux C.gates
    have hjd : j < dg.length := by simpa [dg, hlenD] using hj'
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm
    · have hjq : j = 2 * q := by omega
      simp only [interpCircuitToDualDeMorgan] at hj ⊢
      have heq : dg[j]'hjd = (dualGatePair C.gates[q]).1 := by
        simpa [hjq] using hg0
      change dg[j].valid j = true; rw [heq, hjq]
      cases hgq : C.gates[q] with
      | not w =>
          have hv := (hwVal q w (by simpa [hgq, InterpGate.valid] using hgd)).2
          simp [dualGatePair, DeMorganGate.valid, hv]
      | and l r | or l r =>
          simp only [hgq, InterpGate.valid, Bool.and_eq_true] at hgd
          simp [dualGatePair, DeMorganGate.valid, (hwVal q l hgd.1).1, (hwVal q r hgd.2).1]
    · have hjq : j = 2 * q + 1 := by omega
      simp only [interpCircuitToDualDeMorgan] at hj ⊢
      have heq : dg[j]'hjd = (dualGatePair C.gates[q]).2 := by
        simpa [hjq] using hg1
      change dg[j].valid j = true; rw [heq]
      have hw1 : ∀ {w : DeMorganWire n}, w.valid (2 * q) = true → w.valid j = true := fun hw =>
        DeMorganWire.valid_mono (by omega) hw
      cases hgq : C.gates[q] with
      | not w =>
          have hv := (hwVal q w (by simpa [hgq, InterpGate.valid] using hgd)).1
          simp [dualGatePair, DeMorganGate.valid, hw1 hv]
      | and l r | or l r =>
          simp only [hgq, InterpGate.valid, Bool.and_eq_true] at hgd
          simp [dualGatePair, DeMorganGate.valid, hw1 (hwVal q l hgd.1).2, hw1 (hwVal q r hgd.2).2]
  have hevK : ∀ (x : Fin n → K3) (gs : List (InterpGate n)) (vD : List K3) (vI : List K3),
      (∀ i (hi : i < gs.length), gs[i].valid (vI.length + i) = true) →
      vD.length = 2 * vI.length →
      (∀ i, i < vI.length → vD.getD (2 * i) .zero = vI.getD i .zero ∧
        vD.getD (2 * i + 1) .zero = (vI.getD i .zero).not) →
      (evalDeMorganGatesK3 x (dualGatesAux gs) vD).length = 2 * (evalInterpGatesK3 x gs vI).length ∧
      ∀ i, i < (evalInterpGatesK3 x gs vI).length →
        (evalDeMorganGatesK3 x (dualGatesAux gs) vD).getD (2 * i) .zero =
        (evalInterpGatesK3 x gs vI).getD i .zero ∧
        (evalDeMorganGatesK3 x (dualGatesAux gs) vD).getD (2 * i + 1) .zero =
        ((evalInterpGatesK3 x gs vI).getD i .zero).not := by
    intro x gs; induction gs with
    | nil => intro vD vI _ hl hv; exact ⟨hl, hv⟩
    | cons g gs ih =>
        intro vD vI hgs hl hv
        have hg0 := hgs 0 (by simp)
        have hgs' : ∀ i (hi : i < gs.length),
            gs[i].valid ((vI ++ [interpGateEvalK3 x vI g]).length + i) = true := fun i hi => by
          have h1 := hgs (i + 1) (by simp; omega)
          rw [show (vI ++ [interpGateEvalK3 x vI g]).length + i = vI.length + (i + 1) by simp; omega]
          exact h1
        have hg0_valid : g.valid vI.length = true := by simpa using hg0
        have hwPos : ∀ w : InterpWire n, w.valid vI.length = true →
            (dualWirePos w).evalK3 x vD = interpWireEvalK3 x vI w := fun w hw => by
          rcases w with b | ⟨v, s⟩ | idx
          · rfl
          · rfl
          · have hlt : idx < vI.length := of_decide_eq_true hw
            exact (hv idx hlt).1
        have hwNeg : ∀ w : InterpWire n, w.valid vI.length = true →
            (dualWireNeg w).evalK3 x vD = (interpWireEvalK3 x vI w).not := fun w hw => by
          rcases w with b | ⟨v, s⟩ | idx
          · cases b <;> rfl
          · cases s <;> cases hxv : x v <;>
              simp [dualWireNeg, DeMorganWire.evalK3, interpWireEvalK3, hxv, K3.not]
          · have hlt : idx < vI.length := of_decide_eq_true hw
            exact (hv idx hlt).2
        have hstep : (dualGatePair g).1.evalK3 x vD = interpGateEvalK3 x vI g ∧
            (dualGatePair g).2.evalK3 x vD = (interpGateEvalK3 x vI g).not := by
          cases g with
          | not w =>
              have hw := by simpa [InterpGate.valid] using hg0_valid
              refine ⟨?_, ?_⟩
              · simp [dualGatePair, DeMorganGate.evalK3, interpGateEvalK3, hwNeg w hw, K3.and_self]
              · simp [dualGatePair, DeMorganGate.evalK3, interpGateEvalK3, hwPos w hw, K3.and_self, K3.not_not]
          | and l r =>
              simp only [InterpGate.valid, Bool.and_eq_true] at hg0_valid
              refine ⟨?_, ?_⟩
              · simp [dualGatePair, DeMorganGate.evalK3, interpGateEvalK3,
                  hwPos l hg0_valid.1, hwPos r hg0_valid.2]
              · simp [dualGatePair, DeMorganGate.evalK3, interpGateEvalK3,
                  hwNeg l hg0_valid.1, hwNeg r hg0_valid.2, K3.not_and]
          | or l r =>
              simp only [InterpGate.valid, Bool.and_eq_true] at hg0_valid
              refine ⟨?_, ?_⟩
              · simp [dualGatePair, DeMorganGate.evalK3, interpGateEvalK3,
                  hwPos l hg0_valid.1, hwPos r hg0_valid.2]
              · simp [dualGatePair, DeMorganGate.evalK3, interpGateEvalK3,
                  hwNeg l hg0_valid.1, hwNeg r hg0_valid.2, K3.not_or]
        have hstep1 : (dualGatePair g).2.evalK3 x (vD ++ [(dualGatePair g).1.evalK3 x vD]) =
            (dualGatePair g).2.evalK3 x vD := by
          have hwe : ∀ (w : DeMorganWire n) (v1 : K3), w.valid vD.length = true →
              w.evalK3 x (vD ++ [v1]) = w.evalK3 x vD := fun w v1 hw => by
            rcases w with _ | _ | idx
            · rfl
            · rfl
            · have hlt : idx ≠ vD.length := Nat.ne_of_lt (of_decide_eq_true hw)
              simp only [DeMorganWire.evalK3, list_getD_append_cons, hlt, ↓reduceIte]
          dsimp only [List.getElem_cons_zero] at hg0
          cases g with
          | not w =>
              have hv0 := (hwVal vI.length w (by simpa [InterpGate.valid] using hg0)).1
              dsimp only [dualGatePair, DeMorganGate.evalK3]; rw [hwe _ _ (hl ▸ hv0)]
          | and l r =>
              simp only [InterpGate.valid, Bool.and_eq_true, Nat.add_zero] at hg0
              have hv1 := (hwVal vI.length l hg0.1).2
              have hv2 := (hwVal vI.length r hg0.2).2
              dsimp only [dualGatePair, DeMorganGate.evalK3]
              rw [hwe _ _ (hl ▸ hv1), hwe _ _ (hl ▸ hv2)]
          | or l r =>
              simp only [InterpGate.valid, Bool.and_eq_true, Nat.add_zero] at hg0
              have hv1 := (hwVal vI.length l hg0.1).2
              have hv2 := (hwVal vI.length r hg0.2).2
              dsimp only [dualGatePair, DeMorganGate.evalK3]
              rw [hwe _ _ (hl ▸ hv1), hwe _ _ (hl ▸ hv2)]
        simp only [dualGatesAux, evalDeMorganGatesK3, evalInterpGatesK3, List.foldl_cons] at ih ⊢
        refine ih _ _ hgs' (by simp [hl]; omega) fun i hi => ?_
        have hi_lt : i < vI.length + 1 := by simpa using hi
        simp only [list_getD_append_cons, List.length_append, List.length_singleton, hl]
        by_cases hlt : i < vI.length
        · have h1 : 2 * i ≠ 2 * vI.length + 1 := by omega
          have h2 : 2 * i ≠ 2 * vI.length := by omega
          have h3 : i ≠ vI.length := by omega
          have h4 : 2 * i + 1 ≠ 2 * vI.length + 1 := by omega
          have h5 : 2 * i + 1 ≠ 2 * vI.length := by omega
          simp only [h1, h2, h3, h4, h5, ↓reduceIte]
          exact hv i hlt
        · have hieq : i = vI.length := by omega
          subst hieq
          have he1 : ¬ (2 * vI.length = 2 * vI.length + 1) := by omega
          have he2 : ¬ (2 * vI.length + 1 = 2 * vI.length) := by omega
          refine ⟨?_, ?_⟩
          · simp only [he1, ↓reduceIte]; exact hstep.1
          · simp only [↓reduceIte]; exact hstep1.trans hstep.2
  have hevK_out : C.WellFormed → ∀ x,
      (interpCircuitToDualDeMorgan C).evalK3 x = interpCircuitEvalK3 C x := fun hWF x => by
    obtain ⟨_, hv⟩ := hevK x C.gates [] [] (fun i hi => by simpa using hWF.2 i hi)
      rfl (fun _ h => absurd h (Nat.not_lt_zero _))
    simp only [DeMorganCircuit.evalK3, interpCircuitEvalK3, interpCircuitToDualDeMorgan]
    rcases hc : C.output with b | ⟨v, s⟩ | idx
    · rfl
    · rfl
    · have ho : idx < (evalInterpGatesK3 x C.gates []).length := by
        have := hWF.1; simp only [hc, InterpWire.valid] at this
        simpa [evalInterpGatesK3_length] using of_decide_eq_true this
      exact (hv idx ho).1
  refine ⟨hwf, by simp [interpCircuitToDualDeMorgan, DeMorganCircuit.size, InterpCircuit.size, hlenD],
    fun hWF z => K3.ofBool_injective ?_, hevK_out⟩
  have h1 := hevK_out hWF (fun i => K3.ofBool (z i))
  have hsp := (deMorganCircuit_toInterpCircuit_spec (interpCircuitToDualDeMorgan C)).2.2
  rw [← hsp.2, interpCircuitEvalK3_ofBool, hsp.1] at h1
  rw [h1, interpCircuitEvalK3_ofBool]

/-- Every hazard-free `InterpCircuit` of size `s` yields a hazard-free `DeMorganCircuit` of
size `≤ 2 * s`. -/
theorem hasHazardFreeDeMorganSizeLe_of_interp {n : Nat} {f : Assignment n → Bool} {s : Nat}
    (h : HasHazardFreeInterpSizeLe f s) : HasHazardFreeDeMorganSizeLe f (2 * s) := by
  obtain ⟨C, ⟨hWF, hK3⟩, hsz⟩ := h
  have hs := interpCircuitToDualDeMorgan_spec C
  exact ⟨interpCircuitToDualDeMorgan C, ⟨hs.1 hWF, fun x => (hs.2.2.2 hWF x).trans (hK3 x)⟩,
    hs.2.1.symm ▸ Nat.mul_le_mul_left 2 hsz⟩

/-- For monotone `f`, a hazard-free `InterpCircuit` of size `s` yields a `MonotoneCircuit` of
size `≤ 2 * s`. -/
theorem hasMonotoneCircuitSizeLe_of_hazardFree_interp {n : Nat} {f : Assignment n → Bool}
    (hf : IsMonotoneBool f) {s : Nat} (h : HasHazardFreeInterpSizeLe f s) :
    HasMonotoneCircuitSizeLe f (2 * s) :=
  (monotone_hazardFree_size_iff hf (2 * s)).mp (hasHazardFreeDeMorganSizeLe_of_interp h)

/-! ## Section 2: Combinatorial Hazard Derivative `df(x; y)` & Monotone Compiler -/

/-- Transition subcube vector spanned by two Boolean assignments `x, y : Assignment n`:
`pairToK3 x y i = K3.ofBool (x i)` when `x i = y i`, and `K3.unk` where `x i ≠ y i`. -/
def pairToK3 {n : Nat} (x y : Assignment n) : Fin n → K3 :=
  fun i => if x i == y i then K3.ofBool (x i) else .unk

/-- Both Boolean endpoints `x` and `y` resolve the transition cube `pairToK3 x y`. -/
theorem resolvesVec_pairToK3 {n : Nat} (x y : Assignment n) :
    ResolvesVec (pairToK3 x y) x ∧ ResolvesVec (pairToK3 x y) y := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · dsimp only [pairToK3]; cases hx : x i <;> cases hy : y i <;> rfl
  · dsimp only [pairToK3]; cases hx : x i <;> cases hy : y i <;> rfl

/-- Pairwise combinatorial hazard derivative `df(x; y)`: `true` iff `f` takes both values
`true` and `false` inside the transition subcube spanned by `(x, y)`. -/
def pairHazardDeriv {n : Nat} (f : Assignment n → Bool) (x y : Assignment n) : Bool :=
  decide (hazardExt f (pairToK3 x y) = .unk)

/-- If `f x ≠ f y`, then the pairwise hazard derivative `pairHazardDeriv f x y` is `true`. -/
theorem pairHazardDeriv_of_ne {n : Nat} (f : Assignment n → Bool) {x y : Assignment n}
    (hne : f x ≠ f y) : pairHazardDeriv f x y = true := by
  dsimp only [pairHazardDeriv]; rw [decide_eq_true_eq, hazardExt_eq_unk_iff]
  obtain ⟨hx, hy⟩ := resolvesVec_pairToK3 x y
  cases hfx : f x <;> cases hfy : f y
  · exact absurd (hfx.trans hfy.symm) hne
  · exact ⟨⟨y, hy, hfy⟩, ⟨x, hx, hfx⟩⟩
  · exact ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩
  · exact absurd (hfx.trans hfy.symm) hne

/-- Dual-rail positive coordinate index `(v, true)` (`canBeOne`) inside `Fin (2 * n)`. -/
def dualPosVar {n : Nat} (v : Fin n) : Fin (2 * n) := ⟨2 * v.val, by omega⟩

/-- Dual-rail negative coordinate index `(v, false)` (`canBeZero`) inside `Fin (2 * n)`. -/
def dualNegVar {n : Nat} (v : Fin n) : Fin (2 * n) := ⟨2 * v.val + 1, by omega⟩

/-- Encode a Kleene vector `x : Fin n → K3` into a dual-rail assignment `k3ToDualRail x`
where bit `dualPosVar v` means `x v ≠ .zero` and `dualNegVar v` means `x v ≠ .one`. -/
def k3ToDualRail {n : Nat} (x : Fin n → K3) : Assignment (2 * n) := fun i =>
  let v : Fin n := ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then decide (x v ≠ .zero) else decide (x v ≠ .one)

private theorem k3ToDualRail_vars {n : Nat} (x : Fin n → K3) (v : Fin n) :
    k3ToDualRail x (dualPosVar v) = decide (x v ≠ .zero) ∧
    k3ToDualRail x (dualNegVar v) = decide (x v ≠ .one) := by
  refine ⟨?_, ?_⟩
  · dsimp only [k3ToDualRail, dualPosVar]
    have h0 : (2 * v.val) % 2 = 0 := by omega
    have hdiv : (2 * v.val) / 2 = v.val := by omega
    have hv : (⟨(2 * v.val) / 2, by omega⟩ : Fin n) = v := Fin.ext hdiv
    simp only [h0, ↓reduceIte, hv]
  · dsimp only [k3ToDualRail, dualNegVar]
    have h1 : (2 * v.val + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * v.val + 1) / 2 = v.val := by omega
    have hv : (⟨(2 * v.val + 1) / 2, by omega⟩ : Fin n) = v := Fin.ext hdiv
    simp only [h1, ↓reduceIte, hv]

/-- Predicate checking whether a dual-rail assignment `z : Assignment (2 * n)` is compatible
with Boolean assignment `a : Assignment n` (`a v = true ⇒ z (dualPosVar v)`,
`a v = false ⇒ z (dualNegVar v)`). -/
def DualRailResolves {n : Nat} (z : Assignment (2 * n)) (a : Assignment n) : Prop :=
  ∀ v : Fin n, if a v then z (dualPosVar v) = true else z (dualNegVar v) = true

/-- Compatibility of `k3ToDualRail x` with `a` coincides with `ResolvesVec x a`. -/
theorem dualRailResolves_k3ToDualRail_iff {n : Nat} (x : Fin n → K3) (a : Assignment n) :
    DualRailResolves (k3ToDualRail x) a ↔ ResolvesVec x a := by
  constructor
  · intro hz v
    have h := hz v; obtain ⟨hp, hn⟩ := k3ToDualRail_vars x v
    cases ha : a v <;> cases hx : x v <;> simp [ha, hp, hn, hx, K3.resolves] at h ⊢
  · intro hx v
    obtain ⟨hp, hn⟩ := k3ToDualRail_vars x v
    have hv := hx v
    cases ha : a v <;> cases hxv : x v <;> simp [ha, hp, hn, hxv, K3.resolves] at hv ⊢

/-- Global `2n`-bit monotone hazard derivative `dualRailHazardDeriv f z`: `true` iff both
`f a = true` and `f b = false` are realized by Boolean assignments `a, b` compatible with `z`. -/
noncomputable def dualRailHazardDeriv {n : Nat} (f : Assignment n → Bool) :
    Assignment (2 * n) → Bool := fun z =>
  letI : Decidable (∃ a, DualRailResolves z a ∧ f a = true) := Classical.propDecidable _
  letI : Decidable (∃ b, DualRailResolves z b ∧ f b = false) := Classical.propDecidable _
  decide (∃ a, DualRailResolves z a ∧ f a = true) &&
  decide (∃ b, DualRailResolves z b ∧ f b = false)

/-- Monotonicity of `dualRailHazardDeriv f`: flipping bits of `z` from `false` to `true`
can only add compatible assignments, so `dualRailHazardDeriv f` is monotone on `Assignment (2 * n)`. -/
theorem dualRailHazardDeriv_monotone {n : Nat} (f : Assignment n → Bool) :
    IsMonotoneBool (dualRailHazardDeriv f) := by
  intro z₁ z₂ hle
  have hres : ∀ a, DualRailResolves z₁ a → DualRailResolves z₂ a := fun a ha v => by
    have hv := ha v; cases ha' : a v <;> simp only [ha', ↓reduceIte] at hv ⊢
    · have h := hle (dualNegVar v); rw [hv] at h; exact Bool.eq_true_of_true_le h
    · have h := hle (dualPosVar v); rw [hv] at h; exact Bool.eq_true_of_true_le h
  by_cases h1 : ∃ a, DualRailResolves z₁ a ∧ f a = true
  · obtain ⟨a, ha, hfa⟩ := h1
    by_cases h2 : ∃ b, DualRailResolves z₁ b ∧ f b = false
    · obtain ⟨b, hb, hfb⟩ := h2
      have hz2 : dualRailHazardDeriv f z₂ = true := by
        dsimp only [dualRailHazardDeriv]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨a, hres a ha, hfa⟩, ⟨b, hres b hb, hfb⟩⟩
      rw [hz2]; exact Bool.le_true _
    · have hz1 : dualRailHazardDeriv f z₁ = false := by
        dsimp only [dualRailHazardDeriv]
        simp [h2]
      rw [hz1]; exact Bool.false_le _
  · have hz1 : dualRailHazardDeriv f z₁ = false := by
      dsimp only [dualRailHazardDeriv]; simp [h1]
    rw [hz1]; exact Bool.false_le _

/-- On any dual-rail lift `k3ToDualRail x`, `dualRailHazardDeriv f (k3ToDualRail x)` equals
`decide (hazardExt f x = .unk)`. -/
theorem dualRailHazardDeriv_k3ToDualRail {n : Nat} (f : Assignment n → Bool) (x : Fin n → K3) :
    dualRailHazardDeriv f (k3ToDualRail x) = decide (hazardExt f x = .unk) := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [dualRailHazardDeriv]
  simp only [Bool.and_eq_true, decide_eq_true_eq, dualRailResolves_k3ToDualRail_iff,
    hazardExt_eq_unk_iff]

private def wireCanNotZero {n : Nat} : DeMorganWire n → MonoWire (2 * n)
  | .const b => .const b
  | .lit v true => .var (dualPosVar v)
  | .lit v false => .var (dualNegVar v)
  | .gate idx => .gate (2 * idx)

private def wireCanNotOne {n : Nat} : DeMorganWire n → MonoWire (2 * n)
  | .const b => .const (!b)
  | .lit v true => .var (dualNegVar v)
  | .lit v false => .var (dualPosVar v)
  | .gate idx => .gate (2 * idx + 1)

private def gateCanPair {n : Nat} : DeMorganGate n → MonoGate (2 * n) × MonoGate (2 * n)
  | .and l r => (.and (wireCanNotZero l) (wireCanNotZero r), .or (wireCanNotOne l) (wireCanNotOne r))
  | .or l r => (.or (wireCanNotZero l) (wireCanNotZero r), .and (wireCanNotOne l) (wireCanNotOne r))

private def dualRailMonoGates {n : Nat} : List (DeMorganGate n) → List (MonoGate (2 * n))
  | [] => []
  | g :: gs =>
      let p := gateCanPair g
      p.1 :: p.2 :: dualRailMonoGates gs

/-- Constructive `MonotoneCircuit (2 * n)` of size `2 * C.size + 1` compiled from `C : DeMorganCircuit n`
whose output computes `decide (C.evalK3 x = .unk)` on every dual-rail input `k3ToDualRail x`. -/
def toHazardDerivCircuit {n : Nat} (C : DeMorganCircuit n) : MonotoneCircuit (2 * n) where
  gates := dualRailMonoGates C.gates ++
    [.and (wireCanNotZero C.output) (wireCanNotOne C.output)]
  output := .gate (2 * C.gates.length)

/-- Exact size, well-formedness, and Kleene-derivative soundness of `toHazardDerivCircuit`:
when `C.IsHazardFreeFor f`, `(toHazardDerivCircuit C).eval (k3ToDualRail x)` equals
`dualRailHazardDeriv f (k3ToDualRail x)` for every `x : Fin n → K3`. -/
theorem toHazardDerivCircuit_spec {n : Nat} (C : DeMorganCircuit n) :
    (C.WellFormed → (toHazardDerivCircuit C).WellFormed) ∧
    (toHazardDerivCircuit C).size = 2 * C.size + 1 ∧
    (C.WellFormed → ∀ x : Fin n → K3,
      (toHazardDerivCircuit C).eval (k3ToDualRail x) = decide (C.evalK3 x = .unk)) := by
  have hlenM : ∀ gs : List (DeMorganGate n), (dualRailMonoGates gs).length = 2 * gs.length := fun gs => by
    induction gs with
    | nil => rfl
    | cons _ _ ih => simp only [dualRailMonoGates, List.length_cons, ih]; omega
  have hgetM : ∀ (gs : List (DeMorganGate n)) (i : Nat) (hi : i < gs.length),
      let dg := dualRailMonoGates gs
      dg[2 * i]'(by simp [dg, hlenM]; omega) = (gateCanPair gs[i]).1 ∧
      dg[2 * i + 1]'(by simp [dg, hlenM]; omega) = (gateCanPair gs[i]).2 := by
    intro gs; induction gs with
    | nil => intro i hi; cases hi
    | cons g gs ih =>
        intro i hi; cases i with
        | zero => exact ⟨rfl, rfl⟩
        | succ i' =>
            have h1 : 2 * (i' + 1) = 2 * i' + 2 := by omega
            have h2 : 2 * (i' + 1) + 1 = 2 * i' + 3 := by omega
            simpa [dualRailMonoGates, h1, h2] using ih i' (by simpa using hi)
  have hwVal : ∀ b (w : DeMorganWire n), w.valid b = true →
      (wireCanNotZero w).valid (2 * b) = true ∧ (wireCanNotOne w).valid (2 * b) = true := by
    intro b w hw; rcases w with _ | ⟨_, _ | _⟩ | idx
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · have h := of_decide_eq_true hw
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  have hwf : C.WellFormed → (toHazardDerivCircuit C).WellFormed := fun ⟨ho, hg⟩ => by
    have hlenAll : (toHazardDerivCircuit C).gates.length = 2 * C.gates.length + 1 := by
      simp [toHazardDerivCircuit, hlenM]
    refine ⟨by simp [toHazardDerivCircuit, MonoWire.valid, hlenM], fun j hj => ?_⟩
    rw [hlenAll] at hj
    by_cases hlast : j = 2 * C.gates.length
    · subst hlast
      have hgt : (dualRailMonoGates C.gates).length = 2 * C.gates.length := hlenM _
      let allG := (toHazardDerivCircuit C).gates
      have heq : allG[2 * C.gates.length]'(by rw [hlenAll]; omega) =
          .and (wireCanNotZero C.output) (wireCanNotOne C.output) := by
        simp [allG, toHazardDerivCircuit, List.getElem_append_right (Nat.le_of_eq hgt), hgt]
      change allG[2 * C.gates.length].valid _ = true
      rw [heq]
      have ho' := hwVal C.gates.length C.output ho
      simp [MonoGate.valid, ho'.1, ho'.2]
    · have hj2 : j < (dualRailMonoGates C.gates).length := by rw [hlenM]; omega
      let allG := (toHazardDerivCircuit C).gates
      let dmG := dualRailMonoGates C.gates
      have heq : allG[j]'(by rw [hlenAll]; omega) = dmG[j]'hj2 := by
        simp [allG, dmG, toHazardDerivCircuit, List.getElem_append_left hj2]
      change allG[j].valid j = true; rw [heq]
      let q := j / 2
      have hq : q < C.gates.length := by omega
      have hgd := hg q hq
      obtain ⟨hg0, hg1⟩ := hgetM C.gates q hq
      rcases Nat.mod_two_eq_zero_or_one j with hm | hm
      · have hjq : j = 2 * q := by omega
        have he0 : dmG[j]'hj2 = (gateCanPair C.gates[q]).1 := by
          simpa [dmG, hjq] using hg0
        rw [he0, hjq]
        cases hgq : C.gates[q] <;> simp only [hgq, DeMorganGate.valid, Bool.and_eq_true] at hgd <;>
          simp [gateCanPair, MonoGate.valid, (hwVal q _ hgd.1).1, (hwVal q _ hgd.2).1]
      · have hjq : j = 2 * q + 1 := by omega
        have he1 : dmG[j]'hj2 = (gateCanPair C.gates[q]).2 := by
          simpa [dmG, hjq] using hg1
        rw [he1]
        have hm1 : ∀ {w : MonoWire (2 * n)}, w.valid (2 * q) = true → w.valid j = true := fun hw =>
          MonoWire.valid_mono (by omega) hw
        cases hgq : C.gates[q] <;> simp only [hgq, DeMorganGate.valid, Bool.and_eq_true] at hgd <;>
          simp [gateCanPair, MonoGate.valid, hm1 (hwVal q _ hgd.1).2, hm1 (hwVal q _ hgd.2).2]
  have hev : ∀ (x : Fin n → K3) (gs : List (DeMorganGate n)) (vB : List Bool) (vK : List K3),
      (∀ i (hi : i < gs.length), gs[i].valid (vK.length + i) = true) →
      vB.length = 2 * vK.length →
      (∀ i, i < vK.length → vB.getD (2 * i) false = decide (vK.getD i .zero ≠ .zero) ∧
        vB.getD (2 * i + 1) false = decide (vK.getD i .zero ≠ .one)) →
      (evalMonoGates (k3ToDualRail x) (dualRailMonoGates gs) vB).length =
        2 * (evalDeMorganGatesK3 x gs vK).length ∧
      ∀ i, i < (evalDeMorganGatesK3 x gs vK).length →
        (evalMonoGates (k3ToDualRail x) (dualRailMonoGates gs) vB).getD (2 * i) false =
        decide ((evalDeMorganGatesK3 x gs vK).getD i .zero ≠ .zero) ∧
        (evalMonoGates (k3ToDualRail x) (dualRailMonoGates gs) vB).getD (2 * i + 1) false =
        decide ((evalDeMorganGatesK3 x gs vK).getD i .zero ≠ .one) := by
    intro x gs; induction gs with
    | nil => intro vB vK _ hl hv; exact ⟨hl, hv⟩
    | cons g gs ih =>
        intro vB vK hgs hl hv
        have hg0 := hgs 0 (by simp)
        have hgs' : ∀ i (hi : i < gs.length),
            gs[i].valid ((vK ++ [g.evalK3 x vK]).length + i) = true := fun i hi => by
          have h1 := hgs (i + 1) (by simp; omega)
          rw [show (vK ++ [g.evalK3 x vK]).length + i = vK.length + (i + 1) by simp; omega]
          exact h1
        have hg0_valid : g.valid vK.length = true := by simpa using hg0
        have hw0 : ∀ w : DeMorganWire n, w.valid vK.length = true →
            (wireCanNotZero w).eval (k3ToDualRail x) vB = decide (w.evalK3 x vK ≠ .zero) := fun w hw => by
          rcases w with b | ⟨v, s⟩ | idx
          · cases b <;> rfl
          · obtain ⟨hp, hn⟩ := k3ToDualRail_vars x v
            cases s <;> cases hxv : x v <;>
              simp [wireCanNotZero, MonoWire.eval, DeMorganWire.evalK3, hp, hn, hxv, K3.not]
          · have hlt : idx < vK.length := of_decide_eq_true hw
            exact (hv idx hlt).1
        have hw1 : ∀ w : DeMorganWire n, w.valid vK.length = true →
            (wireCanNotOne w).eval (k3ToDualRail x) vB = decide (w.evalK3 x vK ≠ .one) := fun w hw => by
          rcases w with b | ⟨v, s⟩ | idx
          · cases b <;> rfl
          · obtain ⟨hp, hn⟩ := k3ToDualRail_vars x v
            cases s <;> cases hxv : x v <;>
              simp [wireCanNotOne, MonoWire.eval, DeMorganWire.evalK3, hp, hn, hxv, K3.not]
          · have hlt : idx < vK.length := of_decide_eq_true hw
            exact (hv idx hlt).2
        have k3_and_dual : ∀ a b : K3,
            (decide (a ≠ .zero) && decide (b ≠ .zero)) = decide (a.and b ≠ .zero) ∧
            (decide (a ≠ .one) || decide (b ≠ .one)) = decide (a.and b ≠ .one) := fun a b => by
          cases a <;> cases b <;> decide
        have k3_or_dual : ∀ a b : K3,
            (decide (a ≠ .zero) || decide (b ≠ .zero)) = decide (a.or b ≠ .zero) ∧
            (decide (a ≠ .one) && decide (b ≠ .one)) = decide (a.or b ≠ .one) := fun a b => by
          cases a <;> cases b <;> decide
        have hstep : (gateCanPair g).1.eval (k3ToDualRail x) vB = decide (g.evalK3 x vK ≠ .zero) ∧
            (gateCanPair g).2.eval (k3ToDualRail x) vB = decide (g.evalK3 x vK ≠ .one) := by
          cases g with
          | and l r =>
              simp only [DeMorganGate.valid, Bool.and_eq_true] at hg0_valid
              simp only [gateCanPair, MonoGate.eval, DeMorganGate.evalK3,
                hw0 l hg0_valid.1, hw0 r hg0_valid.2, hw1 l hg0_valid.1, hw1 r hg0_valid.2]
              exact k3_and_dual _ _
          | or l r =>
              simp only [DeMorganGate.valid, Bool.and_eq_true] at hg0_valid
              simp only [gateCanPair, MonoGate.eval, DeMorganGate.evalK3,
                hw0 l hg0_valid.1, hw0 r hg0_valid.2, hw1 l hg0_valid.1, hw1 r hg0_valid.2]
              exact k3_or_dual _ _
        have hstep1 : (gateCanPair g).2.eval (k3ToDualRail x)
            (vB ++ [(gateCanPair g).1.eval (k3ToDualRail x) vB]) =
            (gateCanPair g).2.eval (k3ToDualRail x) vB := by
          have hwe : ∀ (w : MonoWire (2 * n)) (v1 : Bool), w.valid vB.length = true →
              w.eval (k3ToDualRail x) (vB ++ [v1]) = w.eval (k3ToDualRail x) vB := fun w v1 hw => by
            rcases w with _ | _ | idx
            · rfl
            · rfl
            · have hlt : idx ≠ vB.length := Nat.ne_of_lt (of_decide_eq_true hw)
              simp only [MonoWire.eval, list_getD_append_cons, hlt, ↓reduceIte]
          dsimp only [List.getElem_cons_zero] at hg0
          cases g with
          | and l r =>
              simp only [DeMorganGate.valid, Bool.and_eq_true, Nat.add_zero] at hg0
              have hv1 := (hwVal vK.length l hg0.1).2
              have hv2 := (hwVal vK.length r hg0.2).2
              dsimp only [gateCanPair, MonoGate.eval]
              rw [hwe _ _ (hl ▸ hv1), hwe _ _ (hl ▸ hv2)]
          | or l r =>
              simp only [DeMorganGate.valid, Bool.and_eq_true, Nat.add_zero] at hg0
              have hv1 := (hwVal vK.length l hg0.1).2
              have hv2 := (hwVal vK.length r hg0.2).2
              dsimp only [gateCanPair, MonoGate.eval]
              rw [hwe _ _ (hl ▸ hv1), hwe _ _ (hl ▸ hv2)]
        simp only [dualRailMonoGates, evalMonoGates, evalDeMorganGatesK3, List.foldl_cons] at ih ⊢
        refine ih _ _ hgs' (by simp [hl]; omega) fun i hi => ?_
        have hi_lt : i < vK.length + 1 := by simpa using hi
        simp only [list_getD_append_cons, List.length_append, List.length_singleton, hl]
        by_cases hlt : i < vK.length
        · have h1 : 2 * i ≠ 2 * vK.length + 1 := by omega
          have h2 : 2 * i ≠ 2 * vK.length := by omega
          have h3 : i ≠ vK.length := by omega
          have h4 : 2 * i + 1 ≠ 2 * vK.length + 1 := by omega
          have h5 : 2 * i + 1 ≠ 2 * vK.length := by omega
          simp only [h1, h2, h3, h4, h5, ↓reduceIte]
          exact hv i hlt
        · have hieq : i = vK.length := by omega
          subst hieq
          have he1 : ¬ (2 * vK.length = 2 * vK.length + 1) := by omega
          have he2 : ¬ (2 * vK.length + 1 = 2 * vK.length) := by omega
          refine ⟨?_, ?_⟩
          · simp only [he1, ↓reduceIte]; exact hstep.1
          · simp only [↓reduceIte]; exact hstep1.trans hstep.2
  refine ⟨hwf, by simp [toHazardDerivCircuit, MonotoneCircuit.size, DeMorganCircuit.size, hlenM],
    fun hWF x => ?_⟩
  obtain ⟨hl, hv⟩ := hev x C.gates [] [] (fun i hi => by simpa using hWF.2 i hi)
    rfl (fun _ h => absurd h (Nat.not_lt_zero _))
  have hlenG : (evalMonoGates (k3ToDualRail x) (dualRailMonoGates C.gates) []).length =
      2 * C.gates.length := by
    rw [hl, evalDeMorganGatesK3_length, List.length_nil, Nat.zero_add]
  have hlast : (toHazardDerivCircuit C).eval (k3ToDualRail x) =
      ((wireCanNotZero C.output).eval (k3ToDualRail x)
        (evalMonoGates (k3ToDualRail x) (dualRailMonoGates C.gates) []) &&
       (wireCanNotOne C.output).eval (k3ToDualRail x)
        (evalMonoGates (k3ToDualRail x) (dualRailMonoGates C.gates) [])) := by
    have h1g : ∀ (acc : List Bool) (g : MonoGate (2 * n)),
        (evalMonoGates (k3ToDualRail x) [g] acc).getD acc.length false = g.eval (k3ToDualRail x) acc := by
      intro acc g
      dsimp only [evalMonoGates, List.foldl_cons, List.foldl_nil]
      rw [list_getD_append_cons]
      simp
    dsimp only [MonotoneCircuit.eval, toHazardDerivCircuit, MonoWire.eval]
    rw [evalMonoGates_append, ← hlenG, h1g]
    rfl
  have hcw : ∀ w : DeMorganWire n, w.valid (evalDeMorganGatesK3 x C.gates []).length = true →
      ((wireCanNotZero w).eval (k3ToDualRail x)
        (evalMonoGates (k3ToDualRail x) (dualRailMonoGates C.gates) []) =
        decide (w.evalK3 x (evalDeMorganGatesK3 x C.gates []) ≠ .zero)) ∧
      ((wireCanNotOne w).eval (k3ToDualRail x)
        (evalMonoGates (k3ToDualRail x) (dualRailMonoGates C.gates) []) =
        decide (w.evalK3 x (evalDeMorganGatesK3 x C.gates []) ≠ .one)) := fun w hw => by
    rcases w with b | ⟨v, s⟩ | idx
    · cases b <;> exact ⟨rfl, rfl⟩
    · obtain ⟨hp, hn⟩ := k3ToDualRail_vars x v
      cases s <;> cases hxv : x v <;>
        simp [wireCanNotZero, wireCanNotOne, MonoWire.eval, DeMorganWire.evalK3, hp, hn, hxv, K3.not]
    · exact hv idx (of_decide_eq_true hw)
  have ho_valid : C.output.valid (evalDeMorganGatesK3 x C.gates []).length = true := by
    simpa [evalDeMorganGatesK3_length] using hWF.1
  obtain ⟨hcw0, hcw1⟩ := hcw C.output ho_valid
  have hk3 : ∀ a : K3, (decide (a ≠ .zero) && decide (a ≠ .one)) = decide (a = .unk) := fun a => by
    cases a <;> decide
  rw [hlast, hcw0, hcw1]
  exact hk3 (C.output.evalK3 x (evalDeMorganGatesK3 x C.gates []))

/-! ## Section 3: Hazard-Free Karchmer–Wigderson Games (`KWUProtocol`, IKS '23) -/

/-- Deterministic communication protocol for the hazard-free Karchmer–Wigderson game `KW_f^u`
over `n`-bit Kleene inputs (Ikenmeyer–Karchmer–Sokolov, *ITCS '23*,
`doi:10.4230/LIPIcs.ITCS.2023.74`). -/
inductive KWUProtocol (n : Nat) where
  | leaf (i : Fin n)
  | alice (bit : (Fin n → K3) → Bool) (onFalse onTrue : KWUProtocol n)
  | bob (bit : (Fin n → K3) → Bool) (onFalse onTrue : KWUProtocol n)

/-- Execute a `KWUProtocol n` on Alice's Kleene input `x` and Bob's Kleene input `y`. -/
def KWUProtocol.run {n : Nat} : KWUProtocol n → (Fin n → K3) → (Fin n → K3) → Fin n
  | .leaf i, _, _ => i
  | .alice bit onF onT, x, y => if bit x then onT.run x y else onF.run x y
  | .bob bit onF onT, x, y => if bit y then onT.run x y else onF.run x y

/-- Number of leaves in a `KWUProtocol n` tree (matching `DeMorganFormula.leafCount`). -/
def KWUProtocol.leafCount {n : Nat} : KWUProtocol n → Nat
  | .leaf _ => 1
  | .alice _ onF onT => onF.leafCount + onT.leafCount
  | .bob _ onF onT => onF.leafCount + onT.leafCount

/-- Worst-case communication depth of a `KWUProtocol n` (matching formula depth). -/
def KWUProtocol.depth {n : Nat} : KWUProtocol n → Nat
  | .leaf _ => 0
  | .alice _ onF onT => max onF.depth onT.depth + 1
  | .bob _ onF onT => max onF.depth onT.depth + 1

/-- Depth of a `DeMorganFormula n` (longest root-to-leaf path). -/
def formulaDepth {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 0
  | .literal _ _ => 0
  | .and l r => max (formulaDepth l) (formulaDepth r) + 1
  | .or l r => max (formulaDepth l) (formulaDepth r) + 1

/-- Two Kleene vectors `x, y : Fin n → K3` strictly disagree at definite coordinate `i`
(`x i = 1, y i = 0` or `x i = 0, y i = 1`). -/
def K3DisagreeAt {n : Nat} (x y : Fin n → K3) (i : Fin n) : Prop :=
  (x i = .one ∧ y i = .zero) ∨ (x i = .zero ∧ y i = .one)

/-- Correctness of `π : KWUProtocol n` on combinatorial rectangle `PAlice × PBob`. -/
def KWUProtocol.SolvesKWURect {n : Nat} (π : KWUProtocol n)
    (PAlice PBob : (Fin n → K3) → Prop) : Prop :=
  ∀ x y : Fin n → K3, PAlice x → PBob y → K3DisagreeAt x y (π.run x y)

/-- Correctness of `π : KWUProtocol n` for the hazard-free Karchmer–Wigderson relation `KW_f^u`
(`x ∈ (f^u)⁻¹(1)` vs `y ∈ (f^u)⁻¹(0)`). -/
def KWUProtocol.SolvesKWU {n : Nat} (π : KWUProtocol n) (f : Assignment n → Bool) : Prop :=
  π.SolvesKWURect (fun x => hazardExt f x = .one) (fun y => hazardExt f y = .zero)

/-- Helper criterion: a `DeMorganFormula` whose Kleene evaluation returns `.one` whenever
`hazardExt f x = .one` and `.zero` whenever `hazardExt f x = .zero` is hazard-free for `f`. -/
theorem formulaIsHazardFreeFor_of_one_zero {n : Nat} {F : DeMorganFormula n}
    {f : Assignment n → Bool}
    (h1 : ∀ x, hazardExt f x = .one → F.evalK3 x = .one)
    (h0 : ∀ x, hazardExt f x = .zero → F.evalK3 x = .zero) : F.IsHazardFreeFor f := by
  have hev : F.eval = f := funext fun a => K3.ofBool_injective (by
    rw [← F.evalK3_ofBool a]
    cases ha : f a
    · exact h0 _ (by rw [hazardExt_ofBool, ha]; rfl)
    · exact h1 _ (by rw [hazardExt_ofBool, ha]; rfl))
  intro x
  cases hx : hazardExt f x with
  | one => exact h1 x hx
  | zero => exact h0 x hx
  | unk =>
      have hs := F.evalK3_sound x
      rw [hev, hx] at hs
      rcases hs with h | h <;> exact h

/-- Compile any `KWUProtocol n` solving `PAlice × PBob` into a `DeMorganFormula n` with the
same leaf count and depth that separates `PAlice` (`.one`) from `PBob` (`.zero`). -/
noncomputable def kwUToFormula {n : Nat} :
    KWUProtocol n → ((Fin n → K3) → Prop) → ((Fin n → K3) → Prop) → DeMorganFormula n
  | .leaf i, PAlice, PBob =>
      letI : Decidable (∃ x, PAlice x) := Classical.propDecidable _
      letI : Decidable (∃ y, PBob y) := Classical.propDecidable _
      letI : Decidable (∀ x, PAlice x → x i = .one) := Classical.propDecidable _
      if ∃ x, PAlice x then
        if ∃ y, PBob y then
          if ∀ x, PAlice x → x i = .one then .literal i true else .literal i false
        else .const true
      else .const false
  | .alice bit onF onT, PAlice, PBob =>
      .or (kwUToFormula onF (fun x => PAlice x ∧ bit x = false) PBob)
          (kwUToFormula onT (fun x => PAlice x ∧ bit x = true) PBob)
  | .bob bit onF onT, PAlice, PBob =>
      .and (kwUToFormula onF PAlice (fun y => PBob y ∧ bit y = false))
           (kwUToFormula onT PAlice (fun y => PBob y ∧ bit y = true))

/-- Specification of `kwUToFormula`: achieves `leafCount ≤ π.leafCount` and `depth ≤ π.depth`
and produces a formula evaluating to `.one` on `PAlice` and `.zero` on `PBob`. -/
theorem kwUToFormula_spec {n : Nat} :
    ∀ (π : KWUProtocol n) (PAlice PBob : (Fin n → K3) → Prop),
      π.SolvesKWURect PAlice PBob →
      (kwUToFormula π PAlice PBob).leafCount ≤ π.leafCount ∧
      formulaDepth (kwUToFormula π PAlice PBob) ≤ π.depth ∧
      (∀ x, PAlice x → (kwUToFormula π PAlice PBob).evalK3 x = .one) ∧
      (∀ y, PBob y → (kwUToFormula π PAlice PBob).evalK3 y = .zero)
  | .leaf i, PAlice, PBob, hsol => by
      dsimp only [kwUToFormula, KWUProtocol.leafCount, KWUProtocol.depth]
      split_ifs with hA hB h1
      · refine ⟨le_rfl, le_rfl, fun x hx => by simp [DeMorganFormula.evalK3, h1 x hx], fun y hy => ?_⟩
        obtain ⟨x₀, hx0⟩ := hA
        have hx1 := h1 x₀ hx0
        rcases (by simpa [KWUProtocol.run] using hsol x₀ y hx0 hy) with ⟨_, hy0⟩ | ⟨hx0', _⟩
        · simp [DeMorganFormula.evalK3, hy0]
        · rw [hx1] at hx0'; cases hx0'
      · obtain ⟨y₀, hy0⟩ := hB
        push Not at h1
        obtain ⟨x₁, hx1, hx1_ne⟩ := h1
        have hy0_one : y₀ i = .one := by
          rcases (by simpa [KWUProtocol.run] using hsol x₁ y₀ hx1 hy0) with ⟨hx1', _⟩ | ⟨_, hy0'⟩
          · exact False.elim (hx1_ne hx1')
          · exact hy0'
        refine ⟨le_rfl, le_rfl, fun x hx => ?_, fun y hy => ?_⟩
        · rcases (by simpa [KWUProtocol.run] using hsol x y₀ hx hy0) with ⟨_, hy0z⟩ | ⟨hx0', _⟩
          · rw [hy0_one] at hy0z; cases hy0z
          · simp [DeMorganFormula.evalK3, hx0', K3.not]
        · have hx1_zero : x₁ i = .zero := by
            rcases (by simpa [KWUProtocol.run] using hsol x₁ y₀ hx1 hy0) with ⟨hx1', _⟩ | ⟨hx1', _⟩
            · exact False.elim (hx1_ne hx1')
            · exact hx1'
          rcases (by simpa [KWUProtocol.run] using hsol x₁ y hx1 hy) with ⟨hx1', _⟩ | ⟨_, hy1⟩
          · rw [hx1_zero] at hx1'; cases hx1'
          · simp [DeMorganFormula.evalK3, hy1, K3.not]
      · exact ⟨by simp [DeMorganFormula.leafCount], le_rfl,
          fun _ _ => rfl, fun y hy => False.elim (hB ⟨y, hy⟩)⟩
      · exact ⟨by simp [DeMorganFormula.leafCount], le_rfl,
          fun x hx => False.elim (hA ⟨x, hx⟩), fun _ _ => rfl⟩
  | .alice bit onF onT, PAlice, PBob, hsol => by
      have hsolF : onF.SolvesKWURect (fun x => PAlice x ∧ bit x = false) PBob :=
        fun x y ⟨hx, hbx⟩ hy => by simpa [KWUProtocol.run, hbx] using hsol x y hx hy
      have hsolT : onT.SolvesKWURect (fun x => PAlice x ∧ bit x = true) PBob :=
        fun x y ⟨hx, hbx⟩ hy => by simpa [KWUProtocol.run, hbx] using hsol x y hx hy
      obtain ⟨hlF, hdF, hAF, hBF⟩ := kwUToFormula_spec onF _ PBob hsolF
      obtain ⟨hlT, hdT, hAT, hBT⟩ := kwUToFormula_spec onT _ PBob hsolT
      refine ⟨by dsimp [kwUToFormula, DeMorganFormula.leafCount, KWUProtocol.leafCount]; exact Nat.add_le_add hlF hlT,
        by dsimp [kwUToFormula, formulaDepth, KWUProtocol.depth]
           exact Nat.succ_le_succ (max_le (le_trans hdF (le_max_left _ _))
             (le_trans hdT (le_max_right _ _))),
        fun x hx => ?_, fun y hy => ?_⟩
      · dsimp only [kwUToFormula, DeMorganFormula.evalK3]
        cases hbx : bit x
        · simp [hAF x ⟨hx, hbx⟩]
        · simp [hAT x ⟨hx, hbx⟩]
      · dsimp only [kwUToFormula, DeMorganFormula.evalK3]
        simp [hBF y hy, hBT y hy, K3.or]
  | .bob bit onF onT, PAlice, PBob, hsol => by
      have hsolF : onF.SolvesKWURect PAlice (fun y => PBob y ∧ bit y = false) :=
        fun x y hx ⟨hy, hby⟩ => by simpa [KWUProtocol.run, hby] using hsol x y hx hy
      have hsolT : onT.SolvesKWURect PAlice (fun y => PBob y ∧ bit y = true) :=
        fun x y hx ⟨hy, hby⟩ => by simpa [KWUProtocol.run, hby] using hsol x y hx hy
      obtain ⟨hlF, hdF, hAF, hBF⟩ := kwUToFormula_spec onF PAlice _ hsolF
      obtain ⟨hlT, hdT, hAT, hBT⟩ := kwUToFormula_spec onT PAlice _ hsolT
      refine ⟨by dsimp [kwUToFormula, DeMorganFormula.leafCount, KWUProtocol.leafCount]; exact Nat.add_le_add hlF hlT,
        by dsimp [kwUToFormula, formulaDepth, KWUProtocol.depth]
           exact Nat.succ_le_succ (max_le (le_trans hdF (le_max_left _ _))
             (le_trans hdT (le_max_right _ _))),
        fun x hx => ?_, fun y hy => ?_⟩
      · dsimp only [kwUToFormula, DeMorganFormula.evalK3]
        simp [hAF x hx, hAT x hx, K3.and]
      · dsimp only [kwUToFormula, DeMorganFormula.evalK3]
        cases hby : bit y
        · simp [hBF y ⟨hy, hby⟩]
        · simp [hBT y ⟨hy, hby⟩]

/-- Predicate asserting a `DeMorganFormula n` contains no `.const` subformulas. -/
def formulaNoConst {n : Nat} : DeMorganFormula n → Prop
  | .const _ => False
  | .literal _ _ => True
  | .and l r => formulaNoConst l ∧ formulaNoConst r
  | .or l r => formulaNoConst l ∧ formulaNoConst r

private def simpAnd {n : Nat} : DeMorganFormula n → DeMorganFormula n → DeMorganFormula n
  | .const false, _ => .const false
  | _, .const false => .const false
  | .const true, r' => r'
  | l', .const true => l'
  | l', r' => .and l' r'

private def simpOr {n : Nat} : DeMorganFormula n → DeMorganFormula n → DeMorganFormula n
  | .const true, _ => .const true
  | _, .const true => .const true
  | .const false, r' => r'
  | l', .const false => l'
  | l', r' => .or l' r'

/-- Simplify Boolean constant leaves out of a `DeMorganFormula n`, preserving `evalK3` and
decreasing or preserving `leafCount` and `depth` (either reaching `.const b` or `formulaNoConst`). -/
def simplifyConst {n : Nat} : DeMorganFormula n → DeMorganFormula n
  | .const b => .const b
  | .literal v s => .literal v s
  | .and l r => simpAnd (simplifyConst l) (simplifyConst r)
  | .or l r => simpOr (simplifyConst l) (simplifyConst r)

private theorem simpAnd_spec {n : Nat} (l' r' : DeMorganFormula n)
    (hcl : (∃ b, l' = .const b) ∨ formulaNoConst l')
    (hcr : (∃ b, r' = .const b) ∨ formulaNoConst r') :
    (∀ x, (simpAnd l' r').evalK3 x = K3.and (l'.evalK3 x) (r'.evalK3 x)) ∧
    (simpAnd l' r').leafCount ≤ l'.leafCount + r'.leafCount ∧
    formulaDepth (simpAnd l' r') ≤ max (formulaDepth l') (formulaDepth r') + 1 ∧
    ((∃ b, simpAnd l' r' = .const b) ∨ formulaNoConst (simpAnd l' r')) := by
  have ka0r : ∀ y : K3, K3.and y .zero = .zero := fun y => by cases y <;> rfl
  have ka1l : ∀ y : K3, K3.and .one y = y := fun y => by cases y <;> rfl
  have ka1r : ∀ y : K3, K3.and y .one = y := fun y => by cases y <;> rfl
  cases l' with
  | const bl =>
      cases bl
      · cases r' with
        | const br =>
            cases br <;> simp [simpAnd, DeMorganFormula.evalK3, K3.ofBool, K3.and,
              DeMorganFormula.leafCount, formulaDepth]
        | _ =>
            exact ⟨fun x => by simp [simpAnd, DeMorganFormula.evalK3, K3.ofBool, K3.and],
              by simp [simpAnd, DeMorganFormula.leafCount],
              by simp [simpAnd, formulaDepth], Or.inl ⟨false, rfl⟩⟩
      · cases r' with
        | const br =>
            cases br <;> simp [simpAnd, DeMorganFormula.evalK3, K3.ofBool, K3.and,
              DeMorganFormula.leafCount, formulaDepth]
        | _ =>
            have hnr : formulaNoConst _ := hcr.elim (fun ⟨_, h⟩ => by cases h) id
            exact ⟨fun x => by simp [simpAnd, DeMorganFormula.evalK3, K3.ofBool, ka1l],
              by simp [simpAnd, DeMorganFormula.leafCount],
              by simp [simpAnd, formulaDepth], Or.inr hnr⟩
  | _ =>
      have hnl : formulaNoConst _ := hcl.elim (fun ⟨_, h⟩ => by cases h) id
      cases r' with
      | const br =>
          cases br
          · exact ⟨fun x => by simp [simpAnd, DeMorganFormula.evalK3, K3.ofBool, ka0r],
              by simp [simpAnd, DeMorganFormula.leafCount],
              by simp [simpAnd, formulaDepth], Or.inl ⟨false, rfl⟩⟩
          · exact ⟨fun x => by simp [simpAnd, DeMorganFormula.evalK3, K3.ofBool, ka1r],
              by simp [simpAnd, DeMorganFormula.leafCount],
              by simp [simpAnd, formulaDepth], Or.inr hnl⟩
      | _ =>
          have hnr : formulaNoConst _ := hcr.elim (fun ⟨_, h⟩ => by cases h) id
          exact ⟨fun _ => rfl, le_rfl, le_rfl, Or.inr ⟨hnl, hnr⟩⟩

private theorem simpOr_spec {n : Nat} (l' r' : DeMorganFormula n)
    (hcl : (∃ b, l' = .const b) ∨ formulaNoConst l')
    (hcr : (∃ b, r' = .const b) ∨ formulaNoConst r') :
    (∀ x, (simpOr l' r').evalK3 x = K3.or (l'.evalK3 x) (r'.evalK3 x)) ∧
    (simpOr l' r').leafCount ≤ l'.leafCount + r'.leafCount ∧
    formulaDepth (simpOr l' r') ≤ max (formulaDepth l') (formulaDepth r') + 1 ∧
    ((∃ b, simpOr l' r' = .const b) ∨ formulaNoConst (simpOr l' r')) := by
  have ko1r : ∀ y : K3, K3.or y .one = .one := fun y => by cases y <;> rfl
  have ko0l : ∀ y : K3, K3.or .zero y = y := fun y => by cases y <;> rfl
  have ko0r : ∀ y : K3, K3.or y .zero = y := fun y => by cases y <;> rfl
  cases l' with
  | const bl =>
      cases bl
      · cases r' with
        | const br =>
            cases br <;> simp [simpOr, DeMorganFormula.evalK3, K3.ofBool, K3.or,
              DeMorganFormula.leafCount, formulaDepth]
        | _ =>
            have hnr : formulaNoConst _ := hcr.elim (fun ⟨_, h⟩ => by cases h) id
            exact ⟨fun x => by simp [simpOr, DeMorganFormula.evalK3, K3.ofBool, ko0l],
              by simp [simpOr, DeMorganFormula.leafCount],
              by simp [simpOr, formulaDepth], Or.inr hnr⟩
      · cases r' with
        | const br =>
            cases br <;> simp [simpOr, DeMorganFormula.evalK3, K3.ofBool, K3.or,
              DeMorganFormula.leafCount, formulaDepth]
        | _ =>
            exact ⟨fun x => by simp [simpOr, DeMorganFormula.evalK3, K3.ofBool, K3.or],
              by simp [simpOr, DeMorganFormula.leafCount],
              by simp [simpOr, formulaDepth], Or.inl ⟨true, rfl⟩⟩
  | _ =>
      have hnl : formulaNoConst _ := hcl.elim (fun ⟨_, h⟩ => by cases h) id
      cases r' with
      | const br =>
          cases br
          · exact ⟨fun x => by simp [simpOr, DeMorganFormula.evalK3, K3.ofBool, ko0r],
              by simp [simpOr, DeMorganFormula.leafCount],
              by simp [simpOr, formulaDepth], Or.inr hnl⟩
          · exact ⟨fun x => by simp [simpOr, DeMorganFormula.evalK3, K3.ofBool, ko1r],
              by simp [simpOr, DeMorganFormula.leafCount],
              by simp [simpOr, formulaDepth], Or.inl ⟨true, rfl⟩⟩
      | _ =>
          have hnr : formulaNoConst _ := hcr.elim (fun ⟨_, h⟩ => by cases h) id
          exact ⟨fun _ => rfl, le_rfl, le_rfl, Or.inr ⟨hnl, hnr⟩⟩

/-- Exact properties of `simplifyConst F`: preserves `evalK3` everywhere, satisfies
`leafCount ≤ F.leafCount` and `depth ≤ F.depth`, and either equals `.const b` or satisfies
`formulaNoConst`. -/
theorem simplifyConst_spec {n : Nat} (F : DeMorganFormula n) :
    (∀ x, (simplifyConst F).evalK3 x = F.evalK3 x) ∧
    (simplifyConst F).leafCount ≤ F.leafCount ∧
    formulaDepth (simplifyConst F) ≤ formulaDepth F ∧
    ((∃ b, simplifyConst F = .const b) ∨ formulaNoConst (simplifyConst F)) := by
  induction F with
  | const b => exact ⟨fun _ => rfl, le_rfl, le_rfl, Or.inl ⟨b, rfl⟩⟩
  | literal v s => exact ⟨fun _ => rfl, le_rfl, le_rfl, Or.inr trivial⟩
  | and l r ihl ihr =>
      obtain ⟨hevl, hll, hdl, hcl⟩ := ihl
      obtain ⟨hevr, hlr, hdr, hcr⟩ := ihr
      obtain ⟨heva, hla, hda, hca⟩ := simpAnd_spec (simplifyConst l) (simplifyConst r) hcl hcr
      refine ⟨fun x => by simp only [simplifyConst, heva x, hevl x, hevr x]; rfl,
        by simp only [simplifyConst, DeMorganFormula.leafCount]; omega,
        by simp only [simplifyConst, formulaDepth]; omega, hca⟩
  | or l r ihl ihr =>
      obtain ⟨hevl, hll, hdl, hcl⟩ := ihl
      obtain ⟨hevr, hlr, hdr, hcr⟩ := ihr
      obtain ⟨hevo, hlo, hdo, hco⟩ := simpOr_spec (simplifyConst l) (simplifyConst r) hcl hcr
      refine ⟨fun x => by simp only [simplifyConst, hevo x, hevl x, hevr x]; rfl,
        by simp only [simplifyConst, DeMorganFormula.leafCount]; omega,
        by simp only [simplifyConst, formulaDepth]; omega, hco⟩

/-- Compile a `formulaNoConst` `DeMorganFormula n` directly into a `KWUProtocol n` of the exact
same `leafCount` and `depth`. -/
def noConstFormulaToKWU {n : Nat} : DeMorganFormula n → Option (KWUProtocol n)
  | .const _ => none
  | .literal v _ => some (.leaf v)
  | .and l r =>
      match noConstFormulaToKWU l, noConstFormulaToKWU r with
      | some πl, some πr => some (.bob (fun y => decide (l.evalK3 y = .zero)) πr πl)
      | _, _ => none
  | .or l r =>
      match noConstFormulaToKWU l, noConstFormulaToKWU r with
      | some πl, some πr => some (.alice (fun x => decide (l.evalK3 x = .one)) πr πl)
      | _, _ => none

/-- Exact specification of `noConstFormulaToKWU`: total on `formulaNoConst` formulas, preserving `leafCount`
and `depth` identically and solving `KWU` on `(F.evalK3 ⁻¹(.one), F.evalK3 ⁻¹(.zero))`. -/
theorem noConstFormulaToKWU_spec {n : Nat} :
    ∀ F : DeMorganFormula n, formulaNoConst F →
      ∃ π : KWUProtocol n, noConstFormulaToKWU F = some π ∧
        π.leafCount = F.leafCount ∧ π.depth = formulaDepth F ∧
        π.SolvesKWURect (fun x => F.evalK3 x = .one) (fun y => F.evalK3 y = .zero)
  | .const _, h => False.elim h
  | .literal v s, _ =>
      ⟨.leaf v, rfl, rfl, rfl, fun x y hx hy => by
        cases s <;> cases hxv : x v <;> cases hyv : y v <;>
          simp [DeMorganFormula.evalK3, hxv, hyv, K3.not] at hx hy
        · exact Or.inr ⟨by simp [KWUProtocol.run, hxv], by simp [KWUProtocol.run, hyv]⟩
        · exact Or.inl ⟨by simp [KWUProtocol.run, hxv], by simp [KWUProtocol.run, hyv]⟩⟩
  | .and l r, ⟨hnl, hnr⟩ => by
      obtain ⟨πl, hπl, hll, hdl, hsolL⟩ := noConstFormulaToKWU_spec l hnl
      obtain ⟨πr, hπr, hlr, hdr, hsolR⟩ := noConstFormulaToKWU_spec r hnr
      refine ⟨.bob (fun y => decide (l.evalK3 y = .zero)) πr πl,
        by simp [noConstFormulaToKWU, hπl, hπr],
        by simp [KWUProtocol.leafCount, DeMorganFormula.leafCount, hll, hlr, Nat.add_comm],
        by simp [KWUProtocol.depth, formulaDepth, hdl, hdr, Nat.max_comm], fun x y hx hy => ?_⟩
      simp only [DeMorganFormula.evalK3, K3.and_eq_one_iff] at hx
      simp only [DeMorganFormula.evalK3, K3.and_eq_zero_iff] at hy
      dsimp only [KWUProtocol.run]
      by_cases hly : l.evalK3 y = .zero
      · simp only [hly, decide_true, ↓reduceIte]; exact hsolL x y hx.1 hly
      · have hry : r.evalK3 y = .zero := hy.elim (fun h => False.elim (hly h)) id
        simp only [hly, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hsolR x y hx.2 hry
  | .or l r, ⟨hnl, hnr⟩ => by
      obtain ⟨πl, hπl, hll, hdl, hsolL⟩ := noConstFormulaToKWU_spec l hnl
      obtain ⟨πr, hπr, hlr, hdr, hsolR⟩ := noConstFormulaToKWU_spec r hnr
      refine ⟨.alice (fun x => decide (l.evalK3 x = .one)) πr πl,
        by simp [noConstFormulaToKWU, hπl, hπr],
        by simp [KWUProtocol.leafCount, DeMorganFormula.leafCount, hll, hlr, Nat.add_comm],
        by simp [KWUProtocol.depth, formulaDepth, hdl, hdr, Nat.max_comm], fun x y hx hy => ?_⟩
      simp only [DeMorganFormula.evalK3, K3.or_eq_one_iff] at hx
      simp only [DeMorganFormula.evalK3, K3.or_eq_zero_iff] at hy
      dsimp only [KWUProtocol.run]
      by_cases hlx : l.evalK3 x = .one
      · simp only [hlx, decide_true, ↓reduceIte]; exact hsolL x y hlx hy.1
      · have hrx : r.evalK3 x = .one := hx.elim (fun h => False.elim (hlx h)) id
        simp only [hlx, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hsolR x y hrx hy.2

/-- **IKS '23 Equivalence on Leaf Count (`kwU_leafCount_iff_hazardFree_formula`):**
For every non-constant `f : Assignment n → Bool`, there exists a hazard-free `DeMorganFormula n`
computing `f` with `≤ L` leaves if and only if there exists a `KWUProtocol n` solving `KW_f^u`
with `≤ L` leaves (*ITCS '23*, `doi:10.4230/LIPIcs.ITCS.2023.74`). -/
theorem kwU_leafCount_iff_hazardFree_formula {n : Nat} {f : Assignment n → Bool}
    (hNonConst : (∃ a, f a = true) ∧ (∃ b, f b = false)) (L : Nat) :
    (∃ F : DeMorganFormula n, F.IsHazardFreeFor f ∧ F.leafCount ≤ L) ↔
    (∃ π : KWUProtocol n, π.SolvesKWU f ∧ π.leafCount ≤ L) := by
  constructor
  · rintro ⟨F, hHF, hL⟩
    obtain ⟨hevS, hlcS, _, hst⟩ := simplifyConst_spec F
    rcases hst with ⟨b, hb⟩ | hnc
    · obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := hNonConst
      cases b
      · have hk := hHF (fun i => K3.ofBool (a i))
        rw [← hevS, hb, DeMorganFormula.evalK3, hazardExt_ofBool, ha] at hk
        cases hk
      · have hk := hHF (fun i => K3.ofBool (c i))
        rw [← hevS, hb, DeMorganFormula.evalK3, hazardExt_ofBool, hc] at hk
        cases hk
    · obtain ⟨π, _, hlc, _, hsol⟩ := noConstFormulaToKWU_spec (simplifyConst F) hnc
      refine ⟨π, fun x y hx hy => hsol x y (by dsimp only; rw [hevS, hHF x, hx])
        (by dsimp only; rw [hevS, hHF y, hy]), hlc ▸ hlcS.trans hL⟩
  · rintro ⟨π, hsol, hL⟩
    obtain ⟨hlc, _, h1, h0⟩ := kwUToFormula_spec π _ _ hsol
    exact ⟨kwUToFormula π _ _, formulaIsHazardFreeFor_of_one_zero h1 h0, hlc.trans hL⟩

/-- **IKS '23 Equivalence on Depth (`kwU_depth_iff_hazardFree_formula`):**
For every non-constant `f : Assignment n → Bool`, there exists a hazard-free `DeMorganFormula n`
computing `f` of depth `≤ d` iff there exists a `KWUProtocol n` solving `KW_f^u` of depth `≤ d`. -/
theorem kwU_depth_iff_hazardFree_formula {n : Nat} {f : Assignment n → Bool}
    (hNonConst : (∃ a, f a = true) ∧ (∃ b, f b = false)) (d : Nat) :
    (∃ F : DeMorganFormula n, F.IsHazardFreeFor f ∧ formulaDepth F ≤ d) ↔
    (∃ π : KWUProtocol n, π.SolvesKWU f ∧ π.depth ≤ d) := by
  constructor
  · rintro ⟨F, hHF, hd⟩
    obtain ⟨hevS, _, hdS, hst⟩ := simplifyConst_spec F
    rcases hst with ⟨b, hb⟩ | hnc
    · obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := hNonConst
      cases b
      · have hk := hHF (fun i => K3.ofBool (a i))
        rw [← hevS, hb, DeMorganFormula.evalK3, hazardExt_ofBool, ha] at hk; cases hk
      · have hk := hHF (fun i => K3.ofBool (c i))
        rw [← hevS, hb, DeMorganFormula.evalK3, hazardExt_ofBool, hc] at hk; cases hk
    · obtain ⟨π, _, _, hdc, hsol⟩ := noConstFormulaToKWU_spec (simplifyConst F) hnc
      refine ⟨π, fun x y hx hy => hsol x y (by dsimp only; rw [hevS, hHF x, hx])
        (by dsimp only; rw [hevS, hHF y, hy]), hdc ▸ hdS.trans hd⟩
  · rintro ⟨π, hsol, hd⟩
    obtain ⟨_, hdc, h1, h0⟩ := kwUToFormula_spec π _ _ hsol
    exact ⟨kwUToFormula π _ _, formulaIsHazardFreeFor_of_one_zero h1 h0, hdc.trans hd⟩

/-! ## Section 4: `MUX_n` Tight Formula Complexity `2 · 3^n - 1` & Leaf-vs-Gate Comparison -/

/-- Big-endian encoding of a Boolean `n`-bit address into `Fin (2 ^ n)`. -/
def assignToFin : {n : Nat} → Assignment n → Fin (2 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | n + 1, a =>
      let tail := assignToFin (fun j : Fin n => a j.succ)
      ⟨(if a 0 then 2 ^ n else 0) + tail.val, by
        rw [Nat.pow_succ, Nat.mul_two]; have := tail.isLt; split_ifs <;> omega⟩

/-- Decoding of `Fin (2 ^ n)` back into an `Assignment n`. -/
def finToAssign : {n : Nat} → Fin (2 ^ n) → Assignment n
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, w =>
      let hi := decide (2 ^ n ≤ w.val)
      let tail : Fin (2 ^ n) := ⟨if 2 ^ n ≤ w.val then w.val - 2 ^ n else w.val, by
        have hlt : w.val < 2 ^ n * 2 := by simpa [Nat.pow_succ, Nat.mul_two] using w.isLt
        split_ifs <;> omega⟩
      Fin.cases hi (finToAssign tail)

/-- Round-trip `finToAssign (assignToFin a) = a`. -/
theorem finToAssign_assignToFin : ∀ {n : Nat} (a : Assignment n), finToAssign (assignToFin a) = a
  | 0, a => funext fun i => Fin.elim0 i
  | n + 1, a => by
      let tail := assignToFin (fun j : Fin n => a j.succ)
      have hlt : tail.val < 2 ^ n := tail.isLt
      have ha : finToAssign (assignToFin a) =
          Fin.cases (a 0) (fun j => finToAssign tail j) := by
        dsimp only [assignToFin, finToAssign]
        rcases Bool.dichotomy (a 0) with ha0 | ha0
        · have hnot : ¬ (2 ^ n ≤ (assignToFin fun j : Fin n => a j.succ).val) :=
            Nat.not_le_of_lt hlt
          simp only [ha0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hnot]
          rfl
        · have hle : 2 ^ n ≤ 2 ^ n + (assignToFin fun j : Fin n => a j.succ).val :=
            Nat.le_add_right _ _
          simp only [ha0, ↓reduceIte, hle]
          refine congrArg (fun (f : Fin n → Bool) => (Fin.cases true f : Fin (n + 1) → Bool))
            (congrArg finToAssign (Fin.ext ?_))
          dsimp only [tail]; exact Nat.add_sub_cancel_left _ _
      rw [ha, finToAssign_assignToFin (fun j => a j.succ)]
      exact funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- Round-trip `assignToFin (finToAssign w) = w`. -/
theorem assignToFin_finToAssign : ∀ {n : Nat} (w : Fin (2 ^ n)), assignToFin (finToAssign w) = w
  | 0, w => Fin.ext (by have := w.isLt; simp at this; omega)
  | n + 1, w => by
      let tail : Fin (2 ^ n) := ⟨if 2 ^ n ≤ w.val then w.val - 2 ^ n else w.val, by
        have hlt : w.val < 2 ^ n * 2 := by simpa [Nat.pow_succ, Nat.mul_two] using w.isLt
        split_ifs <;> omega⟩
      have hsub : (fun j : Fin n => finToAssign w j.succ) = finToAssign tail := funext fun j => rfl
      have h0 : finToAssign w 0 = decide (2 ^ n ≤ w.val) := rfl
      ext; dsimp only [assignToFin]
      rw [h0, hsub, assignToFin_finToAssign tail]
      dsimp only [tail]; by_cases h : 2 ^ n ≤ w.val
      · simp [h]
      · simp [h]

/-- Address projection of `n + 2 ^ n` multiplexer inputs. -/
def muxAddrBits {n : Nat} (z : Assignment (n + 2 ^ n)) : Assignment n :=
  fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

/-- Data projection of `n + 2 ^ n` multiplexer inputs. -/
def muxDataBits {n : Nat} (z : Assignment (n + 2 ^ n)) : Assignment (2 ^ n) :=
  fun w => z ⟨n + w.val, by omega⟩

/-- The `n`-bit-address multiplexer function `MUX_n : {0, 1}^{n + 2^n} → {0, 1}`. -/
def muxFn (n : Nat) (z : Assignment (n + 2 ^ n)) : Bool :=
  muxDataBits z (assignToFin (muxAddrBits z))

/-- `muxFn n` is non-constant for every `n : Nat`. -/
theorem muxFn_nonConst (n : Nat) :
    (∃ a, muxFn n a = true) ∧ (∃ b, muxFn n b = false) :=
  ⟨⟨fun i => if i.val < n then false else true, by simp [muxFn, muxDataBits]⟩,
   ⟨fun _ => false, by simp [muxFn, muxDataBits]⟩⟩

private def muxSubK3 : {m : Nat} → (Fin m → K3) → (Fin (2 ^ m) → K3) → K3
  | 0, _, d => d ⟨0, by decide⟩
  | m + 1, a, d => k3Mux1 (a 0)
      (muxSubK3 (fun j => a j.succ) (fun w => d ⟨w.val, by rw [Nat.pow_succ, Nat.mul_two]; omega⟩))
      (muxSubK3 (fun j => a j.succ) (fun w => d ⟨2 ^ m + w.val, by
        rw [Nat.pow_succ, Nat.mul_two]; omega⟩))

private def muxFormulaGo {N : Nat} : (m aOff dOff : Nat) → aOff + m ≤ N → dOff + 2 ^ m ≤ N →
    DeMorganFormula N
  | 0, _, dOff, _, hd => .literal ⟨dOff, by have : 1 ≤ 2 ^ 0 := Nat.one_le_pow _ _ (by decide); omega⟩ true
  | m + 1, aOff, dOff, hm, hd =>
      let f0 := muxFormulaGo m (aOff + 1) dOff (by omega)
        (by have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
            rw [Nat.pow_succ, Nat.mul_two] at hd; omega)
      let f1 := muxFormulaGo m (aOff + 1) (dOff + 2 ^ m) (by omega)
        (by have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
            rw [Nat.pow_succ, Nat.mul_two] at hd; omega)
      let v : Fin N := ⟨aOff, by omega⟩
      .or (.and f0 (.or (.literal v false) f1)) (.and (.literal v true) f1)

/-- Canonical recursive hazard-free `DeMorganFormula` for `MUX_n` achieving the exact optimal
leaf count `2 * 3 ^ n - 1` and gate count `2 * 3 ^ n - 2`. -/
def muxFormula (n : Nat) : DeMorganFormula (n + 2 ^ n) :=
  let h2n : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  muxFormulaGo n 0 n (by omega) (by omega)

private theorem muxFormulaGo_size : ∀ {N : Nat} (m aOff dOff : Nat) (hm : aOff + m ≤ N)
    (hd : dOff + 2 ^ m ≤ N),
    (muxFormulaGo m aOff dOff hm hd).leafCount = 2 * 3 ^ m - 1 ∧
    (muxFormulaGo m aOff dOff hm hd).gateCount = 2 * 3 ^ m - 2
  | _, 0, _, _, _, _ => ⟨rfl, rfl⟩
  | N, m + 1, aOff, dOff, hm, hd => by
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
      obtain ⟨hl0, hg0⟩ := @muxFormulaGo_size N m (aOff + 1) dOff (by omega)
        (by rw [Nat.pow_succ, Nat.mul_two] at hd; omega)
      obtain ⟨hl1, hg1⟩ := @muxFormulaGo_size N m (aOff + 1) (dOff + 2 ^ m) (by omega)
        (by rw [Nat.pow_succ, Nat.mul_two] at hd; omega)
      have h3m : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
      refine ⟨?_, ?_⟩
      · dsimp only [muxFormulaGo, DeMorganFormula.leafCount]; rw [hl0, hl1, Nat.pow_succ]; omega
      · dsimp only [muxFormulaGo, DeMorganFormula.gateCount]; rw [hg0, hg1, Nat.pow_succ]; omega

private theorem muxFormulaGo_evalK3 : ∀ {N : Nat} (m aOff dOff : Nat) (hm : aOff + m ≤ N)
    (hd : dOff + 2 ^ m ≤ N) (x : Fin N → K3),
    (muxFormulaGo m aOff dOff hm hd).evalK3 x =
      muxSubK3 (fun j : Fin m => x ⟨aOff + j.val, by omega⟩)
        (fun w : Fin (2 ^ m) => x ⟨dOff + w.val, by omega⟩)
  | _, 0, _, _, _, _, _ => rfl
  | N, m + 1, aOff, dOff, hm, hd, x => by
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
      have ih0 := @muxFormulaGo_evalK3 N m (aOff + 1) dOff (by omega)
        (by rw [Nat.pow_succ, Nat.mul_two] at hd; omega) x
      have ih1 := @muxFormulaGo_evalK3 N m (aOff + 1) (dOff + 2 ^ m) (by omega)
        (by rw [Nat.pow_succ, Nat.mul_two] at hd; omega) x
      dsimp only [muxFormulaGo, DeMorganFormula.evalK3, muxSubK3]
      rw [ih0, ih1]
      have ha : x ⟨aOff, by omega⟩ = x ⟨aOff + (0 : Fin (m + 1)).val, by omega⟩ := rfl
      have hsh : (fun j : Fin m => x ⟨aOff + 1 + j.val, by omega⟩) =
          fun j : Fin m => x ⟨aOff + j.succ.val, by omega⟩ :=
        funext fun j => congrArg x (Fin.ext (by simp [Fin.val_succ]; omega))
      have hd1 : (fun w : Fin (2 ^ m) => x ⟨dOff + 2 ^ m + w.val, by omega⟩) =
          fun w : Fin (2 ^ m) => x ⟨dOff + (2 ^ m + w.val), by omega⟩ :=
        funext fun w => congrArg x (Fin.ext (Nat.add_assoc _ _ _))
      rw [← ha, hsh, hd1]; rfl

private theorem muxSubK3_eq_hazardExt : ∀ {m : Nat} (a : Fin m → K3) (d : Fin (2 ^ m) → K3),
    muxSubK3 a d = hazardExt (fun z : Assignment (m + 2 ^ m) =>
      z ⟨m + (assignToFin (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)).val,
        by omega⟩)
      (fun i : Fin (m + 2 ^ m) => if h : i.val < m then a ⟨i.val, h⟩
        else d ⟨i.val - m, by have := i.isLt; omega⟩)
  | 0, a, d => by
      dsimp only [muxSubK3]
      have hx : (fun i : Fin (0 + 2 ^ 0) => if h : i.val < 0 then a ⟨i.val, h⟩
          else d ⟨i.val - 0, by have := i.isLt; omega⟩) =
          fun _ => d ⟨0, by decide⟩ := funext fun ⟨k, hk⟩ => by
        have hk0 : k = 0 := by omega
        subst hk0; simp
      have hf : (fun z : Assignment (0 + 2 ^ 0) =>
          z ⟨0 + (assignToFin (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt
            (Nat.le_add_right _ _)⟩)).val, by omega⟩) =
          fun z : Assignment (0 + 2 ^ 0) => z ⟨0, by decide⟩ :=
        funext fun _ => rfl
      rw [hx, hf]
      cases hd0 : d ⟨0, by decide⟩
      · exact (hazardExt_eq_zero_iff (fun z : Assignment (0 + 2 ^ 0) => z ⟨0, by decide⟩)
          (fun _ => .zero)).mpr fun z hz => by
            have hz0 := hz ⟨0, by decide⟩
            simpa [K3.resolves] using hz0
      · refine (hazardExt_eq_unk_iff (fun z : Assignment (0 + 2 ^ 0) => z ⟨0, by decide⟩)
          (fun _ => .unk)).mpr ⟨⟨fun _ => true, fun _ => rfl, rfl⟩,
            ⟨fun _ => false, fun _ => rfl, rfl⟩⟩
      · exact (hazardExt_eq_one_iff (fun z : Assignment (0 + 2 ^ 0) => z ⟨0, by decide⟩)
          (fun _ => .one)).mpr fun z hz => by
            have hz0 := hz ⟨0, by decide⟩
            simpa [K3.resolves] using hz0
  | m + 1, a, d => by
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
      let d0 : Fin (2 ^ m) → K3 := fun w => d ⟨w.val, by rw [Nat.pow_succ, Nat.mul_two]; omega⟩
      let d1 : Fin (2 ^ m) → K3 := fun w => d ⟨2 ^ m + w.val, by rw [Nat.pow_succ, Nat.mul_two]; omega⟩
      let tailA : Fin m → K3 := fun j => a j.succ
      let fFull (z : Assignment ((m + 1) + 2 ^ (m + 1))) : Bool :=
        z ⟨(m + 1) + (assignToFin (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt
          (Nat.le_add_right _ _)⟩)).val, by omega⟩
      let xFull : Fin ((m + 1) + 2 ^ (m + 1)) → K3 :=
        fun i => if h : i.val < m + 1 then a ⟨i.val, h⟩ else d ⟨i.val - (m + 1), by omega⟩
      let fSub (b : Bool) (z : Assignment (m + 2 ^ m)) : Bool :=
        z ⟨m + (assignToFin (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt
          (Nat.le_add_right _ _)⟩)).val, by omega⟩
      let xSub (db : Fin (2 ^ m) → K3) : Fin (m + 2 ^ m) → K3 :=
        fun i => if h : i.val < m then tailA ⟨i.val, h⟩ else db ⟨i.val - m, by omega⟩
      have liftRes : ∀ (b : Bool) (zb : Assignment (m + 2 ^ m)),
          (a 0).resolves b = true → ResolvesVec (xSub (if b then d1 else d0)) zb →
          ∃ z : Assignment ((m + 1) + 2 ^ (m + 1)), ResolvesVec xFull z ∧ fFull z = fSub b zb := by
        intro b zb hba hzb
        let dummyBit (k : Fin (2 ^ (m + 1))) : Bool :=
          match d k with | .one => true | _ => false
        have dummyRes : ∀ k : Fin (2 ^ (m + 1)), (d k).resolves (dummyBit k) = true := fun k => by
          dsimp only [dummyBit]; cases d k <;> rfl
        let z : Assignment ((m + 1) + 2 ^ (m + 1)) := fun i =>
          if h0 : i.val = 0 then b
          else if hm : i.val < m + 1 then zb ⟨i.val - 1, by omega⟩
          else if hhalf : i.val - (m + 1) < 2 ^ m then
            if b then dummyBit ⟨i.val - (m + 1), by omega⟩ else zb ⟨m + (i.val - (m + 1)), by omega⟩
          else
            if b then zb ⟨m + (i.val - (m + 1) - 2 ^ m), by omega⟩
            else dummyBit ⟨i.val - (m + 1), by omega⟩
        refine ⟨z, fun i => ?_, ?_⟩
        · dsimp only [xFull, z]; rcases i with ⟨_ | k, hk⟩
          · exact hba
          · by_cases hk' : k < m
            · have h1 : k + 1 < m + 1 := by omega
              simpa [xSub, tailA, h1, hk'] using hzb ⟨k, by omega⟩
            · have h1 : ¬ (k + 1 < m + 1) := by omega
              simp only [h1, ↓reduceDIte]
              by_cases hh : k - m < 2 ^ m
              · have hh1 : k + 1 - (m + 1) < 2 ^ m := by omega
                cases b
                · simpa [xSub, d0, hk', hh, hh1, show k + 1 - (m + 1) = k - m by omega] using
                    hzb ⟨m + (k - m), by omega⟩
                · simp only [hh1, ↓reduceDIte, ↓reduceIte]
                  exact dummyRes ⟨k + 1 - (m + 1), by omega⟩
              · have hh1 : ¬ (k + 1 - (m + 1) < 2 ^ m) := by omega
                cases b
                · simp only [hh1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
                  exact dummyRes ⟨k + 1 - (m + 1), by omega⟩
                · simpa [xSub, d1, hk', hh, hh1, show 2 ^ m + (k - m - 2 ^ m) = k + 1 - (m + 1) by omega] using
                    hzb ⟨m + (k - m - 2 ^ m), by omega⟩
        · have hz0 : z ⟨0, by omega⟩ = b := by simp [z]
          have hztail : (fun j : Fin m => z ⟨j.succ.val, by omega⟩) =
              fun j : Fin m => zb ⟨j.val, by omega⟩ :=
            funext fun j => by simp [z]
          have haddr : assignToFin (fun i : Fin (m + 1) => z ⟨i.val,
              Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) =
              ⟨(if b then 2 ^ m else 0) +
                (assignToFin (fun j : Fin m => zb ⟨j.val, by omega⟩)).val, by
                rw [Nat.pow_succ, Nat.mul_two]
                have := (assignToFin (fun j : Fin m => zb ⟨j.val, by omega⟩)).isLt
                split_ifs <;> omega⟩ := by
            ext; dsimp only [assignToFin]
            have hz0' : z ⟨(0 : Fin (m + 1)).val, Nat.lt_of_lt_of_le (0 : Fin (m + 1)).isLt
                (Nat.le_add_right _ _)⟩ = b := hz0
            simp only [hz0', hztail]
          dsimp only [fFull, fSub]
          have haddrV : (assignToFin (fun i : Fin (m + 1) => z ⟨i.val,
              Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)).val =
              (if b then 2 ^ m else 0) +
                (assignToFin (fun j : Fin m => zb ⟨j.val, by omega⟩)).val :=
            congrArg Fin.val haddr
          let t := assignToFin (fun j : Fin m => zb ⟨j.val, by omega⟩)
          have htlt : t.val < 2 ^ m := t.isLt
          cases b
          · have hIdx : (⟨(m + 1) + (assignToFin (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt
                (Nat.le_add_right _ _)⟩)).val, by omega⟩ : Fin ((m + 1) + 2 ^ (m + 1))) =
                ⟨(m + 1) + t.val, by omega⟩ := Fin.ext (by simp [haddrV, t])
            rw [hIdx]
            have h0z : (m + 1) + t.val ≠ 0 := by omega
            have hmz : ¬ ((m + 1) + t.val < m + 1) := by omega
            have hhz : ((m + 1) + t.val) - (m + 1) < 2 ^ m := by omega
            have hzL : z ⟨(m + 1) + t.val, by omega⟩ = zb ⟨m + t.val, by omega⟩ := by
              have hzbEq : zb ⟨m + (((m + 1) + t.val) - (m + 1)), by omega⟩ = zb ⟨m + t.val, by omega⟩ :=
                congrArg zb (Fin.ext (congrArg (m + ·) (Nat.add_sub_cancel_left (m + 1) t.val)))
              dsimp only [z]
              simp only [h0z, ↓reduceDIte, hmz, hhz, Bool.false_eq_true, ↓reduceIte]
              exact hzbEq
            rw [hzL]
          · have hIdx : (⟨(m + 1) + (assignToFin (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt
                (Nat.le_add_right _ _)⟩)).val, by omega⟩ : Fin ((m + 1) + 2 ^ (m + 1))) =
                ⟨(m + 1) + (2 ^ m + t.val), by omega⟩ := Fin.ext (by simp [haddrV, t])
            rw [hIdx]
            have h0z : (m + 1) + (2 ^ m + t.val) ≠ 0 := by omega
            have hmz : ¬ ((m + 1) + (2 ^ m + t.val) < m + 1) := by omega
            have hhz : ¬ (((m + 1) + (2 ^ m + t.val)) - (m + 1) < 2 ^ m) := by omega
            have hzR : z ⟨(m + 1) + (2 ^ m + t.val), by omega⟩ = zb ⟨m + t.val, by omega⟩ := by
              have hnat : m + (((m + 1) + (2 ^ m + t.val)) - (m + 1) - 2 ^ m) = m + t.val := by omega
              have hzbEq : zb ⟨m + (((m + 1) + (2 ^ m + t.val)) - (m + 1) - 2 ^ m), by omega⟩ =
                  zb ⟨m + t.val, by omega⟩ := congrArg zb (Fin.ext hnat)
              dsimp only [z]
              simp only [h0z, ↓reduceDIte, hmz, hhz, ↓reduceIte]
              exact hzbEq
            rw [hzR]
      have dropRes : ∀ (z : Assignment ((m + 1) + 2 ^ (m + 1))), ResolvesVec xFull z →
          ∃ zb : Assignment (m + 2 ^ m),
            ResolvesVec (xSub (if z 0 then d1 else d0)) zb ∧ fFull z = fSub (z 0) zb ∧
            (a 0).resolves (z 0) = true := by
        intro z hz
        let zb : Assignment (m + 2 ^ m) := fun i =>
          if hi : i.val < m then z ⟨i.val + 1, by omega⟩
          else if z 0 then z ⟨m + 1 + 2 ^ m + (i.val - m), by omega⟩
          else z ⟨m + 1 + (i.val - m), by omega⟩
        refine ⟨zb, fun i => ?_, ?_, hz 0⟩
        · dsimp only [xSub, tailA, zb]; by_cases hi : i.val < m
          · simpa [xFull, hi] using hz ⟨i.val + 1, by omega⟩
          · simp only [hi, ↓reduceDIte]; cases hb : z 0
            · have hnotm0 : ¬ (m + 1 + (i.val - m) < m + 1) := by omega
              simp only [Bool.false_eq_true, ↓reduceIte]
              dsimp only [d0]
              have hsub0 : m + 1 + (i.val - m) - (m + 1) = i.val - m := by omega
              simpa only [xFull, hnotm0, ↓reduceDIte, hsub0] using hz ⟨m + 1 + (i.val - m), by omega⟩
            · have hnotm1 : ¬ (m + 1 + 2 ^ m + (i.val - m) < m + 1) := by omega
              simp only [↓reduceIte]
              dsimp only [d1]
              have hsub1 : m + 1 + 2 ^ m + (i.val - m) - (m + 1) = 2 ^ m + (i.val - m) := by omega
              simpa only [xFull, hnotm1, ↓reduceDIte, hsub1] using
                hz ⟨m + 1 + 2 ^ m + (i.val - m), by omega⟩
        · have htail : (fun j : Fin m => zb ⟨j.val, Nat.lt_of_lt_of_le j.isLt
              (Nat.le_add_right _ _)⟩) =
              fun j : Fin m => z ⟨j.succ.val, Nat.lt_of_lt_of_le j.succ.isLt
                (Nat.le_add_right _ _)⟩ :=
            funext fun j => by simp [zb, j.isLt]
          let t := assignToFin (fun j : Fin m => z ⟨j.succ.val, Nat.lt_of_lt_of_le j.succ.isLt
            (Nat.le_add_right _ _)⟩)
          have haddrF : (assignToFin (fun i : Fin (m + 1) => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt
              (Nat.le_add_right _ _)⟩)).val =
              (if z 0 then 2 ^ m else 0) + t.val := rfl
          have haddrB : (assignToFin (fun j : Fin m => zb ⟨j.val, Nat.lt_of_lt_of_le j.isLt
              (Nat.le_add_right _ _)⟩)).val = t.val := by rw [htail]
          dsimp only [fFull, fSub]
          have htlt : t.val < 2 ^ m := t.isLt
          cases hb : z 0
          · have hL : (⟨(m + 1) + (assignToFin (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt
                (Nat.le_add_right _ _)⟩)).val, by omega⟩ : Fin ((m + 1) + 2 ^ (m + 1))) =
                ⟨m + 1 + t.val, by omega⟩ := Fin.ext (by simp [haddrF, hb])
            have hR : (⟨m + (assignToFin (fun j => zb ⟨j.val, Nat.lt_of_lt_of_le j.isLt
                (Nat.le_add_right _ _)⟩)).val, by omega⟩ : Fin (m + 2 ^ m)) =
                ⟨m + t.val, by omega⟩ := Fin.ext (by simp [haddrB])
            rw [hL, hR]
            simp [zb, hb, show ¬ (m + t.val < m) by omega]
          · have hL : (⟨(m + 1) + (assignToFin (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt
                (Nat.le_add_right _ _)⟩)).val, by omega⟩ : Fin ((m + 1) + 2 ^ (m + 1))) =
                ⟨m + 1 + (2 ^ m + t.val), by omega⟩ := Fin.ext (by simp [haddrF, hb])
            have hR : (⟨m + (assignToFin (fun j => zb ⟨j.val, Nat.lt_of_lt_of_le j.isLt
                (Nat.le_add_right _ _)⟩)).val, by omega⟩ : Fin (m + 2 ^ m)) =
                ⟨m + t.val, by omega⟩ := Fin.ext (by simp [haddrB])
            rw [hL, hR]
            simp [zb, hb, show ¬ (m + t.val < m) by omega,
              show m + 1 + (2 ^ m + t.val) = m + 1 + 2 ^ m + t.val by omega]
      have hm1 : ∀ (v u0 u1 : K3), k3Mux1 v u0 u1 = .one ↔
          (v.resolves false = true → u0 = .one) ∧ (v.resolves true = true → u1 = .one) :=
        fun v u0 u1 => by cases v <;> cases u0 <;> cases u1 <;> decide
      have hm0 : ∀ (v u0 u1 : K3), k3Mux1 v u0 u1 = .zero ↔
          (v.resolves false = true → u0 = .zero) ∧ (v.resolves true = true → u1 = .zero) :=
        fun v u0 u1 => by cases v <;> cases u0 <;> cases u1 <;> decide
      have ih0 := @muxSubK3_eq_hazardExt m tailA d0
      have ih1 := @muxSubK3_eq_hazardExt m tailA d1
      dsimp only [muxSubK3]; rw [ih0, ih1]
      have k3eq : ∀ u w : K3, (u = .one ↔ w = .one) → (u = .zero ↔ w = .zero) → u = w := fun u w => by
        cases u <;> cases w <;> simp
      refine k3eq _ _ ?_ ?_
      · rw [hm1, hazardExt_eq_one_iff, hazardExt_eq_one_iff, hazardExt_eq_one_iff]
        refine ⟨fun ⟨hF, hT⟩ z hz => ?_, fun hall => ⟨fun ha zb hzb => ?_, fun ha zb hzb => ?_⟩⟩
        · obtain ⟨zb, hzb, heq, hza⟩ := dropRes z hz
          dsimp only [fFull, fSub] at heq
          rw [heq]; cases hb : z 0
          · rw [hb] at hza hzb; exact hF hza zb hzb
          · rw [hb] at hza hzb; exact hT hza zb hzb
        · obtain ⟨z, hz, he⟩ := liftRes false zb ha (by simpa using hzb)
          dsimp only [fFull, fSub] at he
          rw [← he]; exact hall z hz
        · obtain ⟨z, hz, he⟩ := liftRes true zb ha (by simpa using hzb)
          dsimp only [fFull, fSub] at he
          rw [← he]; exact hall z hz
      · rw [hm0, hazardExt_eq_zero_iff, hazardExt_eq_zero_iff, hazardExt_eq_zero_iff]
        refine ⟨fun ⟨hF, hT⟩ z hz => ?_, fun hall => ⟨fun ha zb hzb => ?_, fun ha zb hzb => ?_⟩⟩
        · obtain ⟨zb, hzb, heq, hza⟩ := dropRes z hz
          dsimp only [fFull, fSub] at heq
          rw [heq]; cases hb : z 0
          · rw [hb] at hza hzb; exact hF hza zb hzb
          · rw [hb] at hza hzb; exact hT hza zb hzb
        · obtain ⟨z, hz, he⟩ := liftRes false zb ha (by simpa using hzb)
          dsimp only [fFull, fSub] at he
          rw [← he]; exact hall z hz
        · obtain ⟨z, hz, he⟩ := liftRes true zb ha (by simpa using hzb)
          dsimp only [fFull, fSub] at he
          rw [← he]; exact hall z hz

private theorem muxFormulaGo_noConst : ∀ {N : Nat} (m aOff dOff : Nat) (hm : aOff + m ≤ N)
    (hd : dOff + 2 ^ m ≤ N), formulaNoConst (muxFormulaGo m aOff dOff hm hd)
  | _, 0, _, _, _, _ => trivial
  | _, m + 1, aOff, dOff, hm, hd =>
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
      ⟨⟨muxFormulaGo_noConst m (aOff + 1) dOff (by omega)
          (by rw [Nat.pow_succ, Nat.mul_two] at hd; omega),
        ⟨trivial, muxFormulaGo_noConst m (aOff + 1) (dOff + 2 ^ m) (by omega)
          (by rw [Nat.pow_succ, Nat.mul_two] at hd; omega)⟩⟩,
       ⟨trivial, muxFormulaGo_noConst m (aOff + 1) (dOff + 2 ^ m) (by omega)
          (by rw [Nat.pow_succ, Nat.mul_two] at hd; omega)⟩⟩

/-- Exact specification of `muxFormula n`: `formulaNoConst`, hazard-free for `muxFn n`, with exact
optimal leaf count `2 * 3 ^ n - 1` and gate count `2 * 3 ^ n - 2`. -/
theorem muxFormula_spec (n : Nat) :
    (muxFormula n).IsHazardFreeFor (muxFn n) ∧
    (muxFormula n).leafCount = 2 * 3 ^ n - 1 ∧
    (muxFormula n).gateCount = 2 * 3 ^ n - 2 ∧
    formulaNoConst (muxFormula n) := by
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  obtain ⟨hlc, hgc⟩ := @muxFormulaGo_size (n + 2 ^ n) n 0 n (by omega) (by omega)
  refine ⟨fun x => ?_, hlc, hgc, @muxFormulaGo_noConst (n + 2 ^ n) n 0 n (by omega) (by omega)⟩
  dsimp only [muxFormula]
  rw [@muxFormulaGo_evalK3 (n + 2 ^ n) n 0 n (by omega) (by omega) x, muxSubK3_eq_hazardExt]
  have hfn : (fun z : Assignment (n + 2 ^ n) =>
      z ⟨n + (assignToFin (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)).val,
        by omega⟩) = muxFn n := rfl
  have hx : (fun i : Fin (n + 2 ^ n) =>
      if h : i.val < n then x ⟨0 + i.val, by rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)⟩
      else x ⟨n + (i.val - n), by omega⟩) = x := by
    funext i
    split_ifs with hi
    · exact congrArg x (Fin.ext (Nat.zero_add _))
    · exact congrArg x (Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.mp hi)))
  rw [hfn, hx]

/-- Consensus DNF `{AND, OR, NOT}` `InterpCircuit` of size `6` for `MUX_1` (`(¬a ∧ d₀) ∨ (a ∧ d₁)
∨ (d₀ ∧ d₁)`), contrasting gate count `6` (IKLLMS '19) against formula leaf count `5`
(IKS '23, Prop 17) and binary De Morgan DAG gate count `4`. -/
def mux1ConsensusCircuit : InterpCircuit 3 where
  gates :=
    [ .not (.lit ⟨0, by decide⟩ true)
    , .and (.gate 0) (.lit ⟨1, by decide⟩ true)
    , .and (.lit ⟨0, by decide⟩ true) (.lit ⟨2, by decide⟩ true)
    , .and (.lit ⟨1, by decide⟩ true) (.lit ⟨2, by decide⟩ true)
    , .or (.gate 1) (.gate 2)
    , .or (.gate 4) (.gate 3)
    ]
  output := .gate 5

/-- Explicit `MUX_1` leaf-vs-gate reconciliation (`mux1_leaf_vs_gate_comparison`):
- Formula leaf count `5 = 2 * 3 ^ 1 - 1` (`muxFormula 1`, Prop 17 of IKS '23),
- Binary De Morgan gate count `4 = 2 * 3 ^ 1 - 2` (`muxFormula 1`),
- Consensus `{AND, OR, NOT}` gate count `6` (`mux1ConsensusCircuit`, IKLLMS '19). -/
theorem mux1_leaf_vs_gate_comparison :
    (muxFormula 1).IsHazardFreeFor (muxFn 1) ∧
    (muxFormula 1).leafCount = 5 ∧
    (muxFormula 1).gateCount = 4 ∧
    InterpIsHazardFreeFor mux1ConsensusCircuit (muxFn 1) ∧
    mux1ConsensusCircuit.size = 6 := by
  have hmf := muxFormula_spec 1
  have hwf : mux1ConsensusCircuit.WellFormed := by
    refine ⟨rfl, fun i hi => ?_⟩
    have hi6 : i < 6 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let vec3 (a b c : K3) : Fin 3 → K3 := fun i =>
    match i.val with | 0 => a | 1 => b | _ => c
  have hvec3 : ∀ x : Fin 3 → K3, x = vec3 (x 0) (x 1) (x 2) := fun x => funext fun ⟨k, hk⟩ => by
    cases k with
    | zero => rfl
    | succ k => cases k with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ _ => omega
  have h27 : ∀ a b c : K3,
      interpCircuitEvalK3 mux1ConsensusCircuit (vec3 a b c) = hazardExt (muxFn 1) (vec3 a b c) :=
    fun a b c => by cases a <;> cases b <;> cases c <;> decide
  refine ⟨hmf.1, hmf.2.1, hmf.2.2.1, ⟨hwf, fun x => ?_⟩, rfl⟩
  rw [hvec3 x]; exact h27 (x 0) (x 1) (x 2)

/-- Abbreviation for `n`-bit Kleene vector space `{0, u, 1}^n` (`card = 3^n`). -/
abbrev K3Vec (n : Nat) : Type := Fin n → K3

/-- All-uncertain Kleene vector `(u, ..., u) : K3Vec n`. -/
def unkVec (n : Nat) : K3Vec n := fun _ => .unk

private def consK3Equiv (n : Nat) : K3 × K3Vec n ≃ K3Vec (n + 1) where
  toFun p := Fin.cases p.1 p.2
  invFun u := (u 0, fun j => u j.succ)
  left_inv p := by ext <;> rfl
  right_inv u := funext fun i => Fin.cases rfl (fun _ => rfl) i

private theorem card_k3Vec (n : Nat) : Fintype.card (K3Vec n) = 3 ^ n := by
  rw [Fintype.card_fun, card_K3, Fintype.card_fin]

private def resolvesVecB {n : Nat} (u : K3Vec n) (a : Assignment n) : Bool :=
  (List.finRange n).all fun j => (u j).resolves (a j)

private theorem resolvesVecB_eq_true {n : Nat} (u : K3Vec n) (a : Assignment n) :
    resolvesVecB u a = true ↔ ResolvesVec u a := by
  simp [resolvesVecB, List.all_eq_true, ResolvesVec]

/-- Canonical Alice ternary instance `aliceMuxVec u` for `MUX_n`: address `u`, and data bit `w`
set to `.one` iff `finToAssign w` resolves `u` (and `.unk` otherwise). -/
def aliceMuxVec {n : Nat} (u : K3Vec n) : K3Vec (n + 2 ^ n) :=
  fun i => if hi : i.val < n then u ⟨i.val, hi⟩
    else if resolvesVecB u (finToAssign ⟨i.val - n, by omega⟩) then .one else .unk

/-- Canonical Bob ternary instance `bobMuxVec v` for `MUX_n`: address `v`, and data bit `w`
set to `.zero` iff `finToAssign w` resolves `v` (and `.unk` otherwise). -/
def bobMuxVec {n : Nat} (v : K3Vec n) : K3Vec (n + 2 ^ n) :=
  fun i => if hi : i.val < n then v ⟨i.val, hi⟩
    else if resolvesVecB v (finToAssign ⟨i.val - n, by omega⟩) then .zero else .unk

/-- Every `aliceMuxVec u` lies in `(muxFn n)^u ⁻¹(1)`. -/
theorem hazardExt_mux_aliceMuxVec {n : Nat} (u : K3Vec n) :
    hazardExt (muxFn n) (aliceMuxVec u) = .one := by
  refine (hazardExt_eq_one_iff (muxFn n) (aliceMuxVec u)).mpr fun z hz => ?_
  have haddr : ResolvesVec u (muxAddrBits z) := fun i => by
    simpa [aliceMuxVec, i.isLt, muxAddrBits] using
      hz ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
  let w := assignToFin (muxAddrBits z)
  have hwlt : w.val < 2 ^ n := w.isLt
  have hresW : resolvesVecB u (finToAssign w) = true :=
    (resolvesVecB_eq_true u _).mpr (by rwa [finToAssign_assignToFin])
  have hzw := hz ⟨n + w.val, by omega⟩
  have hnlt : ¬ (n + w.val < n) := by omega
  have hfin : (⟨n + w.val - n, by omega⟩ : Fin (2 ^ n)) = w := Fin.ext (Nat.add_sub_cancel_left _ _)
  simp only [aliceMuxVec, hnlt, ↓reduceDIte, hfin, hresW, ↓reduceIte, K3.resolves] at hzw
  exact hzw

/-- Every `bobMuxVec v` lies in `(muxFn n)^u ⁻¹(0)`. -/
theorem hazardExt_mux_bobMuxVec {n : Nat} (v : K3Vec n) :
    hazardExt (muxFn n) (bobMuxVec v) = .zero := by
  refine (hazardExt_eq_zero_iff (muxFn n) (bobMuxVec v)).mpr fun z hz => ?_
  have haddr : ResolvesVec v (muxAddrBits z) := fun i => by
    simpa [bobMuxVec, i.isLt, muxAddrBits] using
      hz ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
  let w := assignToFin (muxAddrBits z)
  have hwlt : w.val < 2 ^ n := w.isLt
  have hresW : resolvesVecB v (finToAssign w) = true :=
    (resolvesVecB_eq_true v _).mpr (by rwa [finToAssign_assignToFin])
  have hzw := hz ⟨n + w.val, by omega⟩
  have hnlt : ¬ (n + w.val < n) := by omega
  have hfin : (⟨n + w.val - n, by omega⟩ : Fin (2 ^ n)) = w := Fin.ext (Nat.add_sub_cancel_left _ _)
  simp only [bobMuxVec, hnlt, ↓reduceDIte, hfin, hresW, ↓reduceIte, K3.resolves] at hzw
  dsimp only [muxFn, muxDataBits]
  cases hzv : z ⟨n + w.val, by omega⟩
  · rfl
  · rw [hzv] at hzw; cases hzw

private def compat1 (u v : K3) : Int :=
  match u, v with
  | .zero, .one | .one, .zero => 0
  | _, _ => 1

private def inv1 (v w : K3) : Int :=
  match v, w with
  | .zero, .zero => 0
  | .zero, .unk => 1
  | .zero, .one => -1
  | .unk, .zero => 1
  | .unk, .unk => -1
  | .unk, .one => 1
  | .one, .zero => -1
  | .one, .unk => 1
  | .one, .one => 0

private def compatN {n : Nat} (u v : K3Vec n) : Int := ∏ i : Fin n, compat1 (u i) (v i)

private def invN {n : Nat} (v w : K3Vec n) : Int := ∏ i : Fin n, inv1 (v i) (w i)

private theorem compat1_eq_one_iff (u v : K3) :
    compat1 u v = 1 ↔ ∃ b : Bool, u.resolves b = true ∧ v.resolves b = true := by
  cases u <;> cases v <;> decide

private theorem compat1_zero_or_one (u v : K3) : compat1 u v = 0 ∨ compat1 u v = 1 := by
  cases u <;> cases v <;> decide

private theorem compatN_eq_one_iff {n : Nat} (u v : K3Vec n) :
    compatN u v = 1 ↔ ∃ a : Assignment n, ResolvesVec u a ∧ ResolvesVec v a := by
  have hc : compatN u v = 1 ↔ ∀ i : Fin n, compat1 (u i) (v i) = 1 := by
    constructor
    · intro hp i
      by_contra hne
      rcases compat1_zero_or_one (u i) (v i) with h0 | h1
      · have := Finset.prod_eq_zero (f := fun i => compat1 (u i) (v i)) (Finset.mem_univ i) h0
        change compatN u v = 0 at this; omega
      · exact hne h1
    · intro hall; exact Finset.prod_eq_one fun i _ => hall i
  rw [hc]; constructor
  · intro hall
    have hch : ∀ i : Fin n, ∃ b : Bool, (u i).resolves b = true ∧ (v i).resolves b = true :=
      fun i => (compat1_eq_one_iff (u i) (v i)).mp (hall i)
    exact ⟨fun i => Classical.choose (hch i),
      fun i => (Classical.choose_spec (hch i)).1,
      fun i => (Classical.choose_spec (hch i)).2⟩
  · rintro ⟨a, hua, hva⟩ i
    exact (compat1_eq_one_iff (u i) (v i)).mpr ⟨a i, hua i, hva i⟩

private theorem compatN_zero_or_one {n : Nat} (u v : K3Vec n) :
    compatN u v = 0 ∨ compatN u v = 1 := by
  by_cases hall : ∀ i : Fin n, compat1 (u i) (v i) = 1
  · exact Or.inr (Finset.prod_eq_one fun i _ => hall i)
  · push Not at hall; obtain ⟨i, hi⟩ := hall
    rcases compat1_zero_or_one (u i) (v i) with h0 | h1
    · exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    · exact absurd h1 hi

private theorem sum_compat1_mul_inv1 (u w : K3) :
    ∑ v : K3, compat1 u v * inv1 v w = if u = w then 1 else 0 := by
  cases u <;> cases w <;> decide

private theorem sum_inv1 (w : K3) :
    ∑ v : K3, inv1 v w = if w = .unk then 1 else 0 := by
  cases w <;> decide

private theorem sum_compatN_mul_invN : ∀ {n : Nat} (u w : K3Vec n),
    ∑ v : K3Vec n, compatN u v * invN v w = if u = w then 1 else 0
  | 0, u, w => by
      have heq : u = w := funext fun i => Fin.elim0 i
      have hv : ∀ v : K3Vec 0, v = u := fun v => funext fun i => Fin.elim0 i
      have hsum : ∑ v : K3Vec 0, compatN u v * invN v w = 1 := by
        rw [Fintype.sum_eq_single u fun v hne => False.elim (hne (hv v))]
        have h1 : compatN u u = 1 := Fin.prod_univ_zero _
        have h2 : invN u w = 1 := Fin.prod_univ_zero _
        rw [h1, h2, mul_one]
      rw [hsum, show (if u = w then (1 : Int) else 0) = 1 from by simp [heq]]
  | n + 1, u, w => by
      rw [← Fintype.sum_equiv (consK3Equiv n) (fun p : K3 × K3Vec n =>
          compatN u (Fin.cases p.1 p.2) * invN (Fin.cases p.1 p.2) w)
        (fun x => compatN u x * invN x w) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hsplit : ∀ a : K3, ∀ b : K3Vec n,
          compatN u (Fin.cases a b) * invN (Fin.cases a b) w =
          (compat1 (u 0) a * inv1 a (w 0)) *
            (compatN (fun j => u j.succ) b * invN b (fun j => w j.succ)) := fun a b => by
        dsimp only [compatN, invN]; rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp only [Fin.cases_zero,
          Fin.cases_succ]; ring
      simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, sum_compat1_mul_inv1, sum_compatN_mul_invN]
      by_cases h0 : u 0 = w 0 <;> by_cases ht : (fun j : Fin n => u j.succ) = (fun j => w j.succ)
      · have huw : u = w := funext fun i => Fin.cases h0 (fun j => congrFun ht j) i
        have hL : (if u 0 = w 0 then (1 : Int) else 0) *
            (if (fun j : Fin n => u j.succ) = fun j => w j.succ then 1 else 0) = 1 := by simp [h0, ht]
        have hR : (if u = w then (1 : Int) else 0) = 1 := by simp [huw]
        rw [hL, hR]
      · have hne : u ≠ w := fun heq => ht (funext fun j => congrFun heq j.succ)
        have hL : (if u 0 = w 0 then (1 : Int) else 0) *
            (if (fun j : Fin n => u j.succ) = fun j => w j.succ then 1 else 0) = 0 := by simp [ht]
        have hR : (if u = w then (1 : Int) else 0) = 0 := by simp [hne]
        rw [hL, hR]
      · have hne : u ≠ w := fun heq => h0 (congrFun heq 0)
        have hL : (if u 0 = w 0 then (1 : Int) else 0) *
            (if (fun j : Fin n => u j.succ) = fun j => w j.succ then 1 else 0) = 0 := by simp [h0]
        have hR : (if u = w then (1 : Int) else 0) = 0 := by simp [hne]
        rw [hL, hR]
      · have hne : u ≠ w := fun heq => h0 (congrFun heq 0)
        have hL : (if u 0 = w 0 then (1 : Int) else 0) *
            (if (fun j : Fin n => u j.succ) = fun j => w j.succ then 1 else 0) = 0 := by simp [h0]
        have hR : (if u = w then (1 : Int) else 0) = 0 := by simp [hne]
        rw [hL, hR]

private theorem sum_invN : ∀ {n : Nat} (w : K3Vec n),
    ∑ v : K3Vec n, invN v w = if w = unkVec n then 1 else 0
  | 0, w => by
      have hw : w = unkVec 0 := funext fun i => Fin.elim0 i
      have hv : ∀ v : K3Vec 0, v = unkVec 0 := fun v => funext fun i => Fin.elim0 i
      rw [Fintype.sum_eq_single (unkVec 0) fun v hne => False.elim (hne (hv v))]
      simp [invN, hw]
  | n + 1, w => by
      rw [← Fintype.sum_equiv (consK3Equiv n) (fun p : K3 × K3Vec n =>
          invN (Fin.cases p.1 p.2) w)
        (fun x => invN x w) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hsplit : ∀ a : K3, ∀ b : K3Vec n,
          invN (Fin.cases a b) w = inv1 a (w 0) * invN b (fun j => w j.succ) := fun a b => by
        dsimp only [invN]; rw [Fin.prod_univ_succ]; rfl
      simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, sum_inv1, sum_invN]
      by_cases h0 : w 0 = .unk <;> by_cases ht : (fun j : Fin n => w j.succ) = unkVec n
      · have hwu : w = unkVec (n + 1) := funext fun i => Fin.cases h0 (fun j => congrFun ht j) i
        have hL : (if w 0 = .unk then (1 : Int) else 0) *
            (if (fun j : Fin n => w j.succ) = unkVec n then 1 else 0) = 1 := by simp [h0, ht]
        have hR : (if w = unkVec (n + 1) then (1 : Int) else 0) = 1 := by simp [hwu]
        rw [hL, hR]
      · have hne : w ≠ unkVec (n + 1) := fun heq => ht (funext fun j => congrFun heq j.succ)
        have hL : (if w 0 = .unk then (1 : Int) else 0) *
            (if (fun j : Fin n => w j.succ) = unkVec n then 1 else 0) = 0 := by simp [ht]
        have hR : (if w = unkVec (n + 1) then (1 : Int) else 0) = 0 := by simp [hne]
        rw [hL, hR]
      · have hne : w ≠ unkVec (n + 1) := fun heq => h0 (congrFun heq 0)
        have hL : (if w 0 = .unk then (1 : Int) else 0) *
            (if (fun j : Fin n => w j.succ) = unkVec n then 1 else 0) = 0 := by simp [h0]
        have hR : (if w = unkVec (n + 1) then (1 : Int) else 0) = 0 := by simp [hne]
        rw [hL, hR]
      · have hne : w ≠ unkVec (n + 1) := fun heq => h0 (congrFun heq 0)
        have hL : (if w 0 = .unk then (1 : Int) else 0) *
            (if (fun j : Fin n => w j.succ) = unkVec n then 1 else 0) = 0 := by simp [h0]
        have hR : (if w = unkVec (n + 1) then (1 : Int) else 0) = 0 := by simp [hne]
        rw [hL, hR]

private theorem exists_nonzero_int_kernel : ∀ (k r : Nat), k < r →
    ∀ E : Fin k → Fin r → Int,
      ∃ w : Fin r → Int, (∃ j : Fin r, w j ≠ 0) ∧ ∀ ℓ : Fin k, ∑ j : Fin r, E ℓ j * w j = 0
  | 0, 0, hk, _ => by omega
  | 0, _ + 1, _, _ => ⟨fun _ => 1, ⟨0, Int.one_ne_zero⟩, fun ℓ => Fin.elim0 ℓ⟩
  | k + 1, 0, hk, _ => by omega
  | k + 1, r + 1, hk, E => by
      by_cases h0 : ∃ j₀ : Fin (r + 1), E 0 j₀ ≠ 0
      · obtain ⟨j₀, hj0⟩ := h0
        let σ := Equiv.swap (0 : Fin (r + 1)) j₀
        let F : Fin (k + 1) → Fin (r + 1) → Int := fun ℓ j => E ℓ (σ j)
        have ha : F 0 0 ≠ 0 := by simpa [F, σ] using hj0
        let a := F 0 0
        let F' : Fin k → Fin r → Int := fun ℓ' j' =>
          a * F ℓ'.succ j'.succ - F ℓ'.succ 0 * F 0 j'.succ
        obtain ⟨w', ⟨j'₀, hj'0⟩, hw'⟩ := exists_nonzero_int_kernel k r (by omega) F'
        let S0 : Int := ∑ j' : Fin r, F 0 j'.succ * w' j'
        let u : Fin (r + 1) → Int := Fin.cases (-S0) (fun j' => a * w' j')
        let w : Fin (r + 1) → Int := fun j => u (σ j)
        have hnz : w (σ j'₀.succ) ≠ 0 := by
          have : w (σ j'₀.succ) = a * w' j'₀ := by simp [w, σ, u]
          rw [this]; exact mul_ne_zero ha hj'0
        refine ⟨w, ⟨σ j'₀.succ, hnz⟩, fun ℓ => ?_⟩
        rw [← Equiv.sum_comp σ (fun j => E ℓ j * w j)]
        have hwu : ∀ j, E ℓ (σ j) * w (σ j) = F ℓ j * u j := fun j => by
          dsimp [F, w]; simp [σ]
        simp_rw [hwu, Fin.sum_univ_succ]
        cases ℓ using Fin.cases with
        | zero =>
            simp only [u, Fin.cases_zero, Fin.cases_succ, S0, a]
            have hrw : ∀ j' : Fin r, F 0 j'.succ * (F 0 0 * w' j') =
                F 0 0 * (F 0 j'.succ * w' j') := fun _ => by ring
            simp_rw [hrw, ← Finset.mul_sum]; ring
        | succ ℓ' =>
            simp only [u, Fin.cases_zero, Fin.cases_succ, S0, a]
            have h0eq : F ℓ'.succ 0 * -∑ x : Fin r, F 0 x.succ * w' x =
                ∑ x : Fin r, -(F ℓ'.succ 0 * F 0 x.succ) * w' x := by
              rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
            have h1eq : ∑ x : Fin r, F ℓ'.succ x.succ * (F 0 0 * w' x) =
                ∑ x : Fin r, (F 0 0 * F ℓ'.succ x.succ) * w' x :=
              Finset.sum_congr rfl fun x _ => by ring
            rw [h0eq, h1eq, ← Finset.sum_add_distrib]
            have h2eq : ∀ x : Fin r, -(F ℓ'.succ 0 * F 0 x.succ) * w' x +
                (F 0 0 * F ℓ'.succ x.succ) * w' x = F' ℓ' x * w' x := fun x => by
              dsimp only [F']; ring
            simp_rw [h2eq]; exact hw' ℓ'
      · push Not at h0
        obtain ⟨w, hnz, hw⟩ := exists_nonzero_int_kernel k (r + 1) (by omega) (fun ℓ' j => E ℓ'.succ j)
        refine ⟨w, hnz, fun ℓ => Fin.cases (by simp [h0]) hw ℓ⟩

private theorem int_diag_factorization_le {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (k : Nat) (c : Int) (hc : c ≠ 0)
    (P : α → Fin k → Int) (Q : Fin k → α → Int)
    (hPQ : ∀ u ∈ S, ∀ w ∈ S, ∑ ℓ : Fin k, P u ℓ * Q ℓ w = if u = w then c else 0) :
    S.card ≤ k := by
  by_contra hlt; push Not at hlt
  have hcard : Fintype.card S = S.card := Fintype.card_coe S
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  obtain ⟨w', ⟨j0, hj0⟩, hw'⟩ := exists_nonzero_int_kernel k (Fintype.card S) (hcard ▸ hlt)
    (fun ℓ j => Q ℓ (e.symm j).1)
  let w : S → Int := fun v => w' (e v)
  have hall : ∀ u : S, c * w u = 0 := fun u => by
    have h1 : ∑ v : S, (if u = v then c else 0) * w v = c * w u := by
      rw [Fintype.sum_eq_single u (fun v hv => by simp [hv.symm])]; simp
    have h2 : ∑ v : S, (if u = v then c else 0) * w v =
        ∑ ℓ : Fin k, P u.1 ℓ * ∑ v : S, Q ℓ v.1 * w v := by
      calc ∑ v : S, (if u = v then c else 0) * w v
          = ∑ v : S, (∑ ℓ : Fin k, P u.1 ℓ * Q ℓ v.1) * w v := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [hPQ u.1 u.2 v.1 v.2]
              by_cases huv : u = v
              · simp [huv]
              · have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
                simp [huv, huv']
        _ = ∑ v : S, ∑ ℓ : Fin k, P u.1 ℓ * (Q ℓ v.1 * w v) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ℓ _ => by ring
        _ = ∑ ℓ : Fin k, ∑ v : S, P u.1 ℓ * (Q ℓ v.1 * w v) := Finset.sum_comm
        _ = ∑ ℓ : Fin k, P u.1 ℓ * ∑ v : S, Q ℓ v.1 * w v :=
              Finset.sum_congr rfl fun ℓ _ => by rw [Finset.mul_sum]
    have hzero : ∀ ℓ : Fin k, ∑ v : S, Q ℓ v.1 * w v = 0 := fun ℓ => by
      have hsub : ∑ v : S, Q ℓ v.1 * w v = ∑ j : Fin (Fintype.card S), Q ℓ (e.symm j).1 * w' j := by
        rw [← Equiv.sum_comp e (fun j => Q ℓ (e.symm j).1 * w' j)]
        refine Finset.sum_congr rfl fun v _ => by simp [w]
      exact hsub.trans (hw' ℓ)
    rw [← h1, h2]
    exact Finset.sum_eq_zero fun ℓ _ => by rw [hzero ℓ, mul_zero]
  have h0 := hall (e.symm j0)
  rcases mul_eq_zero.mp h0 with h | h
  · exact hc h
  · exact hj0 (by simpa [w] using h)

private def kwuRects {n : Nat} :
    KWUProtocol (n + 2 ^ n) → (K3Vec n → Prop) → (K3Vec n → Prop) →
    List (Fin (n + 2 ^ n) × (K3Vec n → Prop) × (K3Vec n → Prop))
  | .leaf i, A, B => [(i, A, B)]
  | .alice bit onF onT, A, B =>
      kwuRects onF (fun u => A u ∧ bit (aliceMuxVec u) = false) B ++
      kwuRects onT (fun u => A u ∧ bit (aliceMuxVec u) = true) B
  | .bob bit onF onT, A, B =>
      kwuRects onF A (fun v => B v ∧ bit (bobMuxVec v) = false) ++
      kwuRects onT A (fun v => B v ∧ bit (bobMuxVec v) = true)

private theorem kwuRects_length {n : Nat} : ∀ (π : KWUProtocol (n + 2 ^ n)) A B,
    (kwuRects π A B).length = π.leafCount
  | .leaf _, _, _ => rfl
  | .alice _ onF onT, A, B => by
      simp [kwuRects, KWUProtocol.leafCount, kwuRects_length onF, kwuRects_length onT]
  | .bob _ onF onT, A, B => by
      simp [kwuRects, KWUProtocol.leafCount, kwuRects_length onF, kwuRects_length onT]

private theorem kwuRects_sound {n : Nat} : ∀ (π : KWUProtocol (n + 2 ^ n))
    (A B : K3Vec n → Prop),
    (∀ u v, A u → B v → K3DisagreeAt (aliceMuxVec u) (bobMuxVec v) (π.run (aliceMuxVec u) (bobMuxVec v))) →
    ∀ r ∈ kwuRects π A B, ∀ u v, r.2.1 u → r.2.2 v → K3DisagreeAt (aliceMuxVec u) (bobMuxVec v) r.1
  | .leaf i, A, B, hsol, r, hr, u, v, hu, hv => by
      simp only [kwuRects, List.mem_singleton] at hr; subst hr; exact hsol u v hu hv
  | .alice bit onF onT, A, B, hsol, r, hr, u, v, hu, hv => by
      rcases List.mem_append.mp hr with hrF | hrT
      · exact kwuRects_sound onF _ B (fun u v ⟨huA, hbit⟩ hvB => by
          simpa [KWUProtocol.run, hbit] using hsol u v huA hvB) r hrF u v hu hv
      · exact kwuRects_sound onT _ B (fun u v ⟨huA, hbit⟩ hvB => by
          simpa [KWUProtocol.run, hbit] using hsol u v huA hvB) r hrT u v hu hv
  | .bob bit onF onT, A, B, hsol, r, hr, u, v, hu, hv => by
      rcases List.mem_append.mp hr with hrF | hrT
      · exact kwuRects_sound onF A _ (fun u v huA ⟨hvB, hbit⟩ => by
          simpa [KWUProtocol.run, hbit] using hsol u v huA hvB) r hrF u v hu hv
      · exact kwuRects_sound onT A _ (fun u v huA ⟨hvB, hbit⟩ => by
          simpa [KWUProtocol.run, hbit] using hsol u v huA hvB) r hrT u v hu hv

private theorem kwuRects_sum {n : Nat} (u v : K3Vec n) :
    ∀ (π : KWUProtocol (n + 2 ^ n)) (A B : K3Vec n → Prop),
      letI : Decidable (A u) := Classical.propDecidable _
      letI : Decidable (B v) := Classical.propDecidable _
      ((kwuRects π A B).map fun (r : Fin (n + 2 ^ n) × (K3Vec n → Prop) × (K3Vec n → Prop)) =>
        (letI : Decidable (r.2.1 u) := Classical.propDecidable _
         letI : Decidable (r.2.2 v) := Classical.propDecidable _
         (if r.2.1 u then (1 : Int) else 0) * (if r.2.2 v then 1 else 0))).sum =
        if A u ∧ B v then 1 else 0
  | .leaf _, A, B => by by_cases hA : A u <;> by_cases hB : B v <;> simp [kwuRects, hA, hB]
  | .alice bit onF onT, A, B => by
      simp only [kwuRects, List.map_append, List.sum_append, kwuRects_sum u v onF, kwuRects_sum u v onT]
      cases bit (aliceMuxVec u) <;> by_cases hA : A u <;> by_cases hB : B v <;> simp [hA, hB]
  | .bob bit onF onT, A, B => by
      simp only [kwuRects, List.map_append, List.sum_append, kwuRects_sum u v onF, kwuRects_sum u v onT]
      cases bit (bobMuxVec v) <;> by_cases hA : A u <;> by_cases hB : B v <;> simp [hA, hB]

private theorem list_map_sum_eq_fin_sum {α : Type} (L : List α) (f : α → Int) :
    (L.map f).sum = ∑ idx : Fin L.length, f L[idx] := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
      rw [ih]; rfl

/-- **IKS '23 Exact `2 · 3^n - 1` `KWU` Lower Bound (`mux_kwu_leafCount_ge`):**
Every hazard-free Karchmer–Wigderson protocol `π : KWUProtocol (n + 2 ^ n)` solving `KW_{MUX_n}^u`
must have at least `2 * 3 ^ n - 1` leaves (*ITCS '23*, `doi:10.4230/LIPIcs.ITCS.2023.74`). -/
theorem mux_kwu_leafCount_ge {n : Nat} {π : KWUProtocol (n + 2 ^ n)}
    (hsol : π.SolvesKWU (muxFn n)) : 2 * 3 ^ n - 1 ≤ π.leafCount := by
  let rects := kwuRects π (fun _ => True) (fun _ => True)
  have hrect_sol : ∀ r ∈ rects, ∀ u v, r.2.1 u → r.2.2 v →
      K3DisagreeAt (aliceMuxVec u) (bobMuxVec v) r.1 :=
    kwuRects_sound π _ _ (fun u v _ _ =>
      hsol (aliceMuxVec u) (bobMuxVec v) (hazardExt_mux_aliceMuxVec u) (hazardExt_mux_bobMuxVec v))
  have haddr_zero : ∀ r ∈ rects, r.1.val < n → ∀ u v, r.2.1 u → r.2.2 v → compatN u v = 0 := by
    intro r hr hi u v hu hv
    have hd := hrect_sol r hr u v hu hv
    have hcompat0 : compat1 (u ⟨r.1.val, hi⟩) (v ⟨r.1.val, hi⟩) = 0 := by
      simp only [K3DisagreeAt, aliceMuxVec, bobMuxVec, hi, ↓reduceDIte] at hd
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [compat1, h1, h2]
    exact Finset.prod_eq_zero (Finset.mem_univ _) hcompat0
  have hdata_one : ∀ r ∈ rects, n ≤ r.1.val → ∀ u v, r.2.1 u → r.2.2 v → compatN u v = 1 := by
    intro r hr hi u v hu hv
    have hd := hrect_sol r hr u v hu hv
    have hnlt : ¬ r.1.val < n := Nat.not_lt.mpr hi
    simp only [K3DisagreeAt, aliceMuxVec, bobMuxVec, hnlt, ↓reduceDIte] at hd
    let w : Fin (2 ^ n) := ⟨r.1.val - n, by omega⟩
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases Bool.dichotomy (resolvesVecB u (finToAssign w)) with hru | hru
      · simp [w, hru] at h1
      · rcases Bool.dichotomy (resolvesVecB v (finToAssign w)) with hrv | hrv
        · simp [w, hrv] at h2
        · exact (compatN_eq_one_iff u v).mpr ⟨finToAssign w,
            (resolvesVecB_eq_true u _).mp hru, (resolvesVecB_eq_true v _).mp hrv⟩
    · rcases Bool.dichotomy (resolvesVecB u (finToAssign w)) with hru | hru <;>
        simp [w, hru] at h1
  let dataRects := rects.filter (fun r => decide (n ≤ r.1.val))
  let addrRects := rects.filter (fun r => !decide (n ≤ r.1.val))
  have hdata_mem : ∀ r ∈ dataRects, r ∈ rects ∧ n ≤ r.1.val := fun r hr => by
    obtain ⟨hm, hd⟩ := List.mem_filter.mp hr; exact ⟨hm, of_decide_eq_true hd⟩
  have haddr_mem : ∀ r ∈ addrRects, r ∈ rects ∧ r.1.val < n := fun r hr => by
    obtain ⟨hm, hd⟩ := List.mem_filter.mp hr
    exact ⟨hm, by simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hd; omega⟩
  have hlen_sum : dataRects.length + addrRects.length = π.leafCount := by
    have hfp : ∀ L : List (Fin (n + 2 ^ n) × (K3Vec n → Prop) × (K3Vec n → Prop)),
        (L.filter (fun r => decide (n ≤ r.1.val))).length +
        (L.filter (fun r => !decide (n ≤ r.1.val))).length = L.length := fun L => by
      induction L with
      | nil => rfl
      | cons a as ih =>
          by_cases hn : n ≤ a.1.val <;> simp [hn] <;> omega
    exact (hfp rects).trans (kwuRects_length π (fun _ => True) (fun _ => True))
  have hsum_part : ∀ (u v : K3Vec n),
      let item : Fin (n + 2 ^ n) × (K3Vec n → Prop) × (K3Vec n → Prop) → Int := fun r =>
        letI : Decidable (r.2.1 u) := Classical.propDecidable _
        letI : Decidable (r.2.2 v) := Classical.propDecidable _
        (if r.2.1 u then 1 else 0) * (if r.2.2 v then 1 else 0)
      (dataRects.map item).sum + (addrRects.map item).sum = 1 := fun u v => by
    have hall := kwuRects_sum u v π (fun _ => True) (fun _ => True)
    simp only [true_and, ↓reduceIte] at hall
    let item : Fin (n + 2 ^ n) × (K3Vec n → Prop) × (K3Vec n → Prop) → Int := fun r =>
      letI : Decidable (r.2.1 u) := Classical.propDecidable _
      letI : Decidable (r.2.2 v) := Classical.propDecidable _
      (if r.2.1 u then 1 else 0) * (if r.2.2 v then 1 else 0)
    have hsplit : ∀ L : List (Fin (n + 2 ^ n) × (K3Vec n → Prop) × (K3Vec n → Prop)),
        ((L.filter (fun r => decide (n ≤ r.1.val))).map item).sum +
        ((L.filter (fun r => !decide (n ≤ r.1.val))).map item).sum = (L.map item).sum := fun L => by
      induction L with
      | nil => simp
      | cons a as ih =>
          by_cases hn : n ≤ a.1.val
          · simp only [List.filter_cons, decide_eq_true hn, Bool.not_true, List.map_cons,
              List.sum_cons, ↓reduceIte, Bool.false_eq_true]; omega
          · simp only [List.filter_cons, decide_eq_false hn, Bool.not_false, List.map_cons,
              List.sum_cons, Bool.false_eq_true, ↓reduceIte]; omega
    exact (hsplit rects).trans hall
  have hsum_data : ∀ u v : K3Vec n,
      (dataRects.map fun (r : Fin (n + 2 ^ n) × (K3Vec n → Prop) × (K3Vec n → Prop)) =>
        letI : Decidable (r.2.1 u) := Classical.propDecidable _
        letI : Decidable (r.2.2 v) := Classical.propDecidable _
        (if r.2.1 u then (1 : Int) else 0) * (if r.2.2 v then 1 else 0)).sum = compatN u v := by
    intro u v
    have hpart_sum := hsum_part u v
    rcases compatN_zero_or_one u v with hc0 | hc1
    · suffices hz : (dataRects.map fun (r : Fin (n + 2 ^ n) × (K3Vec n → Prop) × (K3Vec n → Prop)) =>
          letI : Decidable (r.2.1 u) := Classical.propDecidable _
          letI : Decidable (r.2.2 v) := Classical.propDecidable _
          (if r.2.1 u then (1 : Int) else 0) * (if r.2.2 v then 1 else 0)).sum = 0 from hz.trans hc0.symm
      rw [list_map_sum_eq_fin_sum]; refine Finset.sum_eq_zero fun idx _ => ?_
      obtain ⟨hm, hle⟩ := hdata_mem _ (List.getElem_mem idx.isLt)
      by_cases hu : (dataRects[idx.val]'idx.isLt).2.1 u
      · by_cases hv : (dataRects[idx.val]'idx.isLt).2.2 v
        · exact absurd (hdata_one _ hm hle u v hu hv) (by rw [hc0]; decide)
        · simp [hv]
      · simp [hu]
    · suffices hz : (addrRects.map fun (r : Fin (n + 2 ^ n) × (K3Vec n → Prop) × (K3Vec n → Prop)) =>
          letI : Decidable (r.2.1 u) := Classical.propDecidable _
          letI : Decidable (r.2.2 v) := Classical.propDecidable _
          (if r.2.1 u then (1 : Int) else 0) * (if r.2.2 v then 1 else 0)).sum = 0 by omega
      rw [list_map_sum_eq_fin_sum]; refine Finset.sum_eq_zero fun idx _ => ?_
      obtain ⟨hm, hlt⟩ := haddr_mem _ (List.getElem_mem idx.isLt)
      by_cases hu : (addrRects[idx.val]'idx.isLt).2.1 u
      · by_cases hv : (addrRects[idx.val]'idx.isLt).2.2 v
        · exact absurd (haddr_zero _ hm hlt u v hu hv) (by rw [hc1]; decide)
        · simp [hv]
      · simp [hu]
  have hsum_addr : ∀ u v : K3Vec n,
      (addrRects.map fun (r : Fin (n + 2 ^ n) × (K3Vec n → Prop) × (K3Vec n → Prop)) =>
        letI : Decidable (r.2.1 u) := Classical.propDecidable _
        letI : Decidable (r.2.2 v) := Classical.propDecidable _
        (if r.2.1 u then (1 : Int) else 0) * (if r.2.2 v then 1 else 0)).sum = 1 - compatN u v := by
    intro u v; have h := hsum_part u v; have hd := hsum_data u v; omega
  have hdata_lb : 3 ^ n ≤ dataRects.length := by
    let P : K3Vec n → Fin dataRects.length → Int := fun u ℓ =>
      letI : Decidable ((dataRects[ℓ]).2.1 u) := Classical.propDecidable _
      if (dataRects[ℓ]).2.1 u then 1 else 0
    let Q : Fin dataRects.length → K3Vec n → Int := fun ℓ w =>
      ∑ v : K3Vec n,
        (letI : Decidable ((dataRects[ℓ]).2.2 v) := Classical.propDecidable _
         if (dataRects[ℓ]).2.2 v then (1 : Int) else 0) * invN v w
    have hPQ : ∀ u ∈ (Finset.univ : Finset (K3Vec n)), ∀ w ∈ (Finset.univ : Finset (K3Vec n)),
        ∑ ℓ : Fin dataRects.length, P u ℓ * Q ℓ w = if u = w then (1 : Int) else 0 := by
      intro u _ w _
      calc ∑ ℓ : Fin dataRects.length, P u ℓ * Q ℓ w
          = ∑ ℓ : Fin dataRects.length, ∑ v : K3Vec n,
              (P u ℓ * (letI : Decidable ((dataRects[ℓ]).2.2 v) := Classical.propDecidable _
                        if (dataRects[ℓ]).2.2 v then (1 : Int) else 0)) * invN v w := by
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        _ = ∑ v : K3Vec n, (∑ ℓ : Fin dataRects.length,
              P u ℓ * (letI : Decidable ((dataRects[ℓ]).2.2 v) := Classical.propDecidable _
                       if (dataRects[ℓ]).2.2 v then (1 : Int) else 0)) * invN v w := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]
        _ = ∑ v : K3Vec n, compatN u v * invN v w := by
              refine Finset.sum_congr rfl fun v _ => ?_
              have hd := hsum_data u v
              rw [list_map_sum_eq_fin_sum] at hd
              congr 1
        _ = if u = w then 1 else 0 := by rw [sum_compatN_mul_invN u w]
    have hle := int_diag_factorization_le Finset.univ dataRects.length 1 (by decide) P Q hPQ
    simpa [card_k3Vec] using hle
  have haddr_lb : 3 ^ n - 1 ≤ addrRects.length := by
    let S : Finset (K3Vec n) := Finset.univ.erase (unkVec n)
    have hScard : S.card = 3 ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_k3Vec]
    let P : K3Vec n → Fin addrRects.length → Int := fun u ℓ =>
      letI : Decidable ((addrRects[ℓ]).2.1 u) := Classical.propDecidable _
      if (addrRects[ℓ]).2.1 u then 1 else 0
    let Q : Fin addrRects.length → K3Vec n → Int := fun ℓ w =>
      ∑ v : K3Vec n,
        (letI : Decidable ((addrRects[ℓ]).2.2 v) := Classical.propDecidable _
         if (addrRects[ℓ]).2.2 v then (1 : Int) else 0) * invN v w
    have hPQ : ∀ u ∈ S, ∀ w ∈ S,
        ∑ ℓ : Fin addrRects.length, P u ℓ * Q ℓ w = if u = w then (-1 : Int) else 0 := by
      intro u _ w hw
      have hwne : w ≠ unkVec n := (Finset.mem_erase.mp hw).1
      calc ∑ ℓ : Fin addrRects.length, P u ℓ * Q ℓ w
          = ∑ ℓ : Fin addrRects.length, ∑ v : K3Vec n,
              (P u ℓ * (letI : Decidable ((addrRects[ℓ]).2.2 v) := Classical.propDecidable _
                        if (addrRects[ℓ]).2.2 v then (1 : Int) else 0)) * invN v w := by
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        _ = ∑ v : K3Vec n, (∑ ℓ : Fin addrRects.length,
              P u ℓ * (letI : Decidable ((addrRects[ℓ]).2.2 v) := Classical.propDecidable _
                       if (addrRects[ℓ]).2.2 v then (1 : Int) else 0)) * invN v w := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]
        _ = ∑ v : K3Vec n, (1 - compatN u v) * invN v w := by
              refine Finset.sum_congr rfl fun v _ => ?_
              have ha := hsum_addr u v
              rw [list_map_sum_eq_fin_sum] at ha
              congr 1
        _ = (∑ v : K3Vec n, invN v w) - ∑ v : K3Vec n, compatN u v * invN v w := by
              have hr : ∀ v : K3Vec n, (1 - compatN u v) * invN v w =
                  invN v w - compatN u v * invN v w := fun _ => by ring
              simp_rw [hr, Finset.sum_sub_distrib]
        _ = if u = w then (-1 : Int) else 0 := by
              rw [sum_invN w, sum_compatN_mul_invN u w]
              simp only [hwne, ↓reduceIte]; split_ifs <;> decide
    exact hScard ▸ int_diag_factorization_le S addrRects.length (-1) (by decide) P Q hPQ
  have h3n : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
  omega

/-- **IKS '23 Exact `2 · 3^n - 1` `MUX_n` Formula Lower Bound (`mux_hazardFree_formula_leafCount_ge`):**
Every hazard-free `DeMorganFormula (n + 2 ^ n)` computing `muxFn n` has at least `2 * 3 ^ n - 1`
leaves (*ITCS '23*, `doi:10.4230/LIPIcs.ITCS.2023.74`). -/
theorem mux_hazardFree_formula_leafCount_ge {n : Nat} {F : DeMorganFormula (n + 2 ^ n)}
    (hHF : F.IsHazardFreeFor (muxFn n)) : 2 * 3 ^ n - 1 ≤ F.leafCount := by
  by_contra hlt; push Not at hlt
  obtain ⟨π, hsol, hL⟩ := (kwU_leafCount_iff_hazardFree_formula (muxFn_nonConst n) F.leafCount).mp
    ⟨F, hHF, le_rfl⟩
  have hge := mux_kwu_leafCount_ge hsol
  omega

/-- **Exact Tightness of `2 · 3^n - 1` for `MUX_n` (`mux_hazardFree_formula_leafCount_exact`):**
`2 * 3 ^ n - 1` is simultaneously achieved by `muxFormula n` and a lower bound for all
hazard-free formulas computing `muxFn n`. -/
theorem mux_hazardFree_formula_leafCount_exact (n : Nat) :
    (muxFormula n).IsHazardFreeFor (muxFn n) ∧
    (muxFormula n).leafCount = 2 * 3 ^ n - 1 ∧
    ∀ F : DeMorganFormula (n + 2 ^ n), F.IsHazardFreeFor (muxFn n) → 2 * 3 ^ n - 1 ≤ F.leafCount :=
  ⟨(muxFormula_spec n).1, (muxFormula_spec n).2.1, fun _ h => mux_hazardFree_formula_leafCount_ge h⟩

end PNP.HazardDerivativeMonotoneBridge
