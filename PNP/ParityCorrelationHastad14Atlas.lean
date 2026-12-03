/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PNP.Hastad14OptimalParityCorrelationTheorem
import PNP.AC0ParityLowerBound
import PNP.AC0FregeMultiSwitchingCore
import PNP.AC0FregePHPSwitchingCore
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.NaturalProofsBarrier

/-!
# Håstad (2014) Optimal Parity Correlation Atlas (`PNP.ParityCorrelationHastad14Atlas`)

This capstone atlas connects our standalone Lean 4 formalization of Johan Håstad's
(2014 *SICOMP*, `doi:10.1137/120897432`) optimal parity-correlation theorem—proved across
`PNP.Hastad14CommonDecisionTreeCore`, `PNP.Hastad14CircuitCollapseCore`, and
`PNP.Hastad14OptimalParityCorrelationTheorem`—to five published complexity-theoretic modules in the
repository:

1. **Exact Circuit & Parity Bridge (`PNP.AC0ParityLowerBound`)**:
   - Proves exact input-by-input equivalence between `AC0ParityLowerBound.parityWord (List.ofFn x)`
     and `Hastad14CircuitCollapseCore.parityFn x` (`parityWord_ofFn_eq_parityFn`).
   - Constructs a depth-preserving, at-most-factor-2-size De Morgan dual-rail compiler
     `ac0CircuitToAC0Dag` translating any `mod3`-free well-formed
     `AC0ParityLowerBound.AC0Circuit` into a well-formed `AC0Dag n` with identical truth table,
     `size ≤ 2 * C.gates.length`, and `depth ≤ C.depth` (`ac0CircuitToAC0Dag_spec`).
   - Transfers Håstad's sharp `2^{-Ω(n / (C · log₂ S)^{d - 1})}` correlation bound and exact
     `2^{Ω(n^{1 / (d - 1)})}` size lower bound directly onto `mod3`-free
     `AC0ParityLowerBound.AC0Circuit`s (`hastad14_on_live_ac0Circuit`,
     `hastad14_live_ac0Circuit_size_lb`), juxtaposed with Razborov–Smolensky's `AC⁰[3]` lower
     bounds (`parity_ac0_exponential_lower_bound`, `parity_not_in_AC0`).
2. **Multi-Switching Across Circuit Complexity & Proof Complexity
   (`PNP.AC0FregePHPSwitchingCore`, `PNP.AC0FregeMultiSwitchingCore`)**:
   - Pairs Håstad's Boolean random-restriction multi-switching lemma (`hastad14_multi_switching_lemma`,
     `hastad14_multi_switching_exp_bound`) and depth-`d` `AC⁰` collapse (`hastad14_depth_d_collapse`)
     with the pigeonhole-principle switching lemma (`php_switching_lemma`,
     `exists_good_matching_for_family`) and bounded-depth `AC⁰`-Frege lower bounds
     (`ac0Frege_php_keval_contradiction`, `ac0Frege_depthSepCNF_pullback_lb`,
     `strict_p_separation_of_depth_tradeoff`).
3. **The `AC⁰` vs. `TC⁰` Threshold Frontier (`PNP.ThresholdAndNaturalProofsFrontier`)**:
   - Contrasts Håstad's sharp `AC⁰` parity correlation ceiling (and matching depth-`d` upper bound
     `parity_ac0_matching_upper_bound`) against exact `PARITY ∈ TC⁰` at depth 2 with linear unit
     weights (`parity_in_TC0`), exponential depth-2 `TC⁰` lower bounds for `IP₂`
     (`ip2_depth2_tc0_exp_lower_bound`), and exact depth-3 linear-size unit-weight `IP₂ ∈ TC⁰`
     (`ip2_in_TC0_depth3`).
4. **Razborov–Rudich Natural-Proofs Context (`PNP.NaturalProofsBarrier`)**:
   - Contextualizes `AC⁰` correlation bounds, Razborov–Smolensky polynomial approximation, and
     threshold discrepancy alongside the natural-proofs barrier
     (`razborov_rudich_natural_proofs_barrier`, `razborov_rudich_polynomial_method_barrier`,
     `discrepancy_razborov_rudich_barrier`).

All four pillars are united in the capstone theorem `parity_correlation_hastad14_atlas`.
-/

namespace PNP.ParityCorrelationHastad14Atlas

open PNP.Hastad14CommonDecisionTreeCore
open PNP.Hastad14CircuitCollapseCore
open PNP.Hastad14OptimalParityCorrelationTheorem

/-! ## Section 1: Exact Equivalence & Dual-Rail Compilation from `AC0ParityLowerBound.AC0Circuit` -/

/-- Exact equivalence between `AC0ParityLowerBound.parityWord` on `List.ofFn x` and
`Hastad14CircuitCollapseCore.parityFn x`. -/
theorem parityWord_ofFn_eq_parityFn {n : Nat} (x : Fin n → Bool) :
    AC0ParityLowerBound.parityWord (List.ofFn x) = parityFn x := by
  unfold AC0ParityLowerBound.parityWord parityFn parityOn
  have hof : List.ofFn x = (List.finRange n).map x := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [hof, List.foldl_map]
  congr 1
  funext acc i
  simp

/-- Predicate asserting that an `AC0ParityLowerBound.AC0Circuit` contains no `mod3` gates (so it is
a pure `AC⁰` circuit over `const`, `input`, `neg`, `andGate`, and `orGate`). -/
def IsMod3Free (C : AC0ParityLowerBound.AC0Circuit) : Prop :=
  ∀ g ∈ C.gates, ∀ srcs, g ≠ .mod3 srcs

/-- Single dual-rail De Morgan translation step: given accumulated `AC0Dag` gates `state.1` and
positive/negative wire pairs `state.2` for earlier source gates, emits `0` gates for
`const`/`input`/`neg` and `2` dual gates for `andGate`/`orGate`, pushing negation down to the
input literals without increasing depth. -/
def dualRailStep {n : Nat} (state : List (DagGate n) × List (Wire n × Wire n))
    (g : AC0ParityLowerBound.AC0GateOp) :
    List (DagGate n) × List (Wire n × Wire n) :=
  let gs := state.1
  let ws := state.2
  let k := gs.length
  let lookupPair (s : Nat) : Wire n × Wire n :=
    ws.getD s (Wire.const false, Wire.const true)
  match g with
  | .const b => (gs, ws ++ [(Wire.const b, Wire.const (!b))])
  | .input idx =>
      if h : idx < n then
        (gs, ws ++ [(Wire.lit ⟨⟨idx, h⟩, false⟩, Wire.lit ⟨⟨idx, h⟩, true⟩)])
      else
        (gs, ws ++ [(Wire.const false, Wire.const true)])
  | .neg s =>
      let pq := lookupPair s
      (gs, ws ++ [(pq.2, pq.1)])
  | .andGate srcs =>
      let gPos : DagGate n := ⟨.and, srcs.map (fun s => (lookupPair s).1)⟩
      let gNeg : DagGate n := ⟨.or, srcs.map (fun s => (lookupPair s).2)⟩
      (gs ++ [gPos, gNeg], ws ++ [(Wire.gate k, Wire.gate (k + 1))])
  | .orGate srcs =>
      let gPos : DagGate n := ⟨.or, srcs.map (fun s => (lookupPair s).1)⟩
      let gNeg : DagGate n := ⟨.and, srcs.map (fun s => (lookupPair s).2)⟩
      (gs ++ [gPos, gNeg], ws ++ [(Wire.gate k, Wire.gate (k + 1))])
  | .mod3 _ => (gs, ws ++ [(Wire.const false, Wire.const true)])

/-- Compiles a `mod3`-free `AC0ParityLowerBound.AC0Circuit` (with `varCount = n`) into a De Morgan
dual-rail `AC0Dag n` of size `≤ 2 * C.gates.length` and depth `≤ C.depth`. -/
def ac0CircuitToAC0Dag (n : Nat) (C : AC0ParityLowerBound.AC0Circuit) : AC0Dag n :=
  let res := C.gates.foldl dualRailStep ([], [])
  { gates := res.1
    output := (res.2.getD C.output (Wire.const false, Wire.const true)).1 }

private theorem wire_valid_mono {n : Nat} : ∀ {w : Wire n} {a b : Nat},
    w.valid a = true → a ≤ b → w.valid b = true
  | .const _, _, _, _, _ => rfl
  | .lit _, _, _, _, _ => rfl
  | .gate idx, a, b, h, hab => by
      have hlt : idx < a := of_decide_eq_true h
      simp only [Wire.valid, decide_eq_true_eq]
      omega

private theorem wire_eval_append_left {n : Nat} (x : Fin n → Bool) :
    ∀ (w : Wire n) (pre suf : List Bool), w.valid pre.length = true →
      w.eval x (pre ++ suf) = w.eval x pre
  | .const _, _, _, _ => rfl
  | .lit _, _, _, _ => rfl
  | .gate idx, pre, suf, hv => by
      have hlt : idx < pre.length := of_decide_eq_true hv
      simp only [Wire.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private theorem wire_depth_append_left {n : Nat} :
    ∀ (w : Wire n) (pre suf : List Nat), w.valid pre.length = true →
      w.depth (pre ++ suf) = w.depth pre
  | .const _, _, _, _ => rfl
  | .lit _, _, _, _ => rfl
  | .gate idx, pre, suf, hv => by
      have hlt : idx < pre.length := of_decide_eq_true hv
      simp only [Wire.depth, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private theorem dagEvalGates_length {n : Nat} (x : Fin n → Bool) (gs : List (DagGate n))
    (acc : List Bool) : (AC0Dag.evalGates x gs acc).length = acc.length + gs.length := by
  unfold AC0Dag.evalGates
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem dagDepths_length {n : Nat} (gs : List (DagGate n)) :
    (AC0Dag.depths gs).length = gs.length := by
  unfold AC0Dag.depths
  suffices h : ∀ (l : List (DagGate n)) (ds : List Nat),
      (l.foldl (fun a g => a ++ [g.depth a]) ds).length = ds.length + l.length by
    simpa using h gs []
  intro l
  induction l with
  | nil => intro ds; simp
  | cons g l ih =>
      intro ds
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem foldl_max_le_iff (l : List Nat) (init M : Nat) :
    l.foldl max init ≤ M ↔ init ≤ M ∧ ∀ a ∈ l, a ≤ M := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons]
      constructor
      · rintro ⟨⟨hi, hx⟩, hxs⟩
        exact ⟨hi, fun a ha => by rcases ha with rfl | hmem; exact hx; exact hxs a hmem⟩
      · rintro ⟨hi, hall⟩
        exact ⟨⟨hi, hall x (Or.inl rfl)⟩, fun a ha => hall a (Or.inr ha)⟩

private theorem foldl_max_le_foldl_max {α : Type} (l : List α) (f g : α → Nat)
    (hfg : ∀ a ∈ l, f a ≤ g a) (init₁ init₂ : Nat) (hinit : init₁ ≤ init₂) :
    l.foldl (fun acc a => max acc (f a)) init₁ ≤ l.foldl (fun acc a => max acc (g a)) init₂ := by
  induction l generalizing init₁ init₂ with
  | nil => exact hinit
  | cons a ls ih =>
      simp only [List.foldl_cons]
      exact ih (fun b hb => hfg b (List.mem_cons_of_mem _ hb)) _ _
        (max_le_max hinit (hfg a List.mem_cons_self))

private theorem list_any_not_eq_not_all {α : Type} (l : List α) (p : α → Bool) :
    l.any (fun a => !p a) = !(l.all p) := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
      simp only [List.any_cons, List.all_cons, ih]
      cases p a <;> cases ls.all p <;> rfl

private theorem list_all_not_eq_not_any {α : Type} (l : List α) (p : α → Bool) :
    l.all (fun a => !p a) = !(l.any p) := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
      simp only [List.all_cons, List.any_cons, ih]
      cases p a <;> cases ls.any p <;> rfl

private theorem list_all_congr_mem {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
      simp only [List.all_cons, h a List.mem_cons_self,
        ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem list_any_congr_mem {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
      simp only [List.any_cons, h a List.mem_cons_self,
        ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem lookup_eq_getD (xs : List Bool) (i : Nat) :
    OracleCircuit.lookup xs i = xs.getD i false := by
  simp [OracleCircuit.lookup, List.getD_eq_getElem?_getD]

/-- Loop invariant for `dualRailStep` over a prefix of an `AC0ParityLowerBound.AC0Circuit`. -/
private structure DualRailInv (n : Nat) (x : Fin n → Bool) (vals : List Bool)
    (ds_src : List Nat) (gs : List (DagGate n)) (ws : List (Wire n × Wire n)) : Prop where
  ws_len : ws.length = vals.length
  ds_len : ds_src.length = vals.length
  wf_gates : ∀ i : Fin gs.length, ∀ w ∈ gs[i.val].inputs, w.valid i.val = true
  wire_spec : ∀ j : Nat, j < ws.length →
    let pq := ws.getD j (Wire.const false, Wire.const true)
    pq.1.valid gs.length = true ∧
    pq.2.valid gs.length = true ∧
    pq.1.eval x (AC0Dag.evalGates x gs []) = vals.getD j false ∧
    pq.2.eval x (AC0Dag.evalGates x gs []) = !(vals.getD j false) ∧
    pq.1.depth (AC0Dag.depths gs) ≤ ds_src.getD j 0 ∧
    pq.2.depth (AC0Dag.depths gs) ≤ ds_src.getD j 0
  gate_depths : ∀ d ∈ AC0Dag.depths gs, d ≤ ds_src.foldl max 0

private theorem list_getD_append_left' {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_getD_append_self' {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem dualRailStep_preserves {n : Nat} (x : Fin n → Bool)
    (vals : List Bool) (ds_src : List Nat) (gs : List (DagGate n)) (ws : List (Wire n × Wire n))
    (g : AC0ParityLowerBound.AC0GateOp)
    (hinv : DualRailInv n x vals ds_src gs ws)
    (hvalid : g.valid n vals.length = true)
    (hnomod3 : ∀ srcs, g ≠ .mod3 srcs) :
    let st' := dualRailStep (gs, ws) g
    st'.1.length ≤ gs.length + 2 ∧
    DualRailInv n x
      (vals ++ [g.eval (List.ofFn x) vals])
      (ds_src ++ [AC0ParityLowerBound.ac0GateDepth ds_src g])
      st'.1 st'.2 := by
  have hmax_le : ds_src.foldl max 0 ≤
      (ds_src ++ [AC0ParityLowerBound.ac0GateDepth ds_src g]).foldl max 0 := by
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact le_max_left _ _
  have hmax_new : AC0ParityLowerBound.ac0GateDepth ds_src g ≤
      (ds_src ++ [AC0ParityLowerBound.ac0GateDepth ds_src g]).foldl max 0 := by
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact le_max_right _ _
  cases g with
  | mod3 srcs => exact absurd rfl (hnomod3 srcs)
  | const b =>
      refine ⟨by simp [dualRailStep], ?_⟩
      refine ⟨?_, ?_, hinv.wf_gates, ?_, ?_⟩
      · simp [dualRailStep, hinv.ws_len]
      · simp [hinv.ds_len]
      · intro j hj
        simp only [dualRailStep, List.length_append, List.length_singleton] at hj ⊢
        by_cases hlt : j < ws.length
        · have hlt_v : j < vals.length := hinv.ws_len ▸ hlt
          have hlt_d : j < ds_src.length := hinv.ds_len ▸ hlt_v
          rw [list_getD_append_left' _ _ _ _ hlt, list_getD_append_left' _ _ _ _ hlt_v,
            list_getD_append_left' _ _ _ _ hlt_d]
          exact hinv.wire_spec j hlt
        · have heq : j = ws.length := by omega
          subst heq
          rw [list_getD_append_self', hinv.ws_len, list_getD_append_self', ← hinv.ds_len,
            list_getD_append_self']
          simp [Wire.valid, Wire.eval, Wire.depth, AC0ParityLowerBound.AC0GateOp.eval]
      · intro d hd; exact le_trans (hinv.gate_depths d hd) hmax_le
  | input idx =>
      have hidx : idx < n := of_decide_eq_true hvalid
      have hst : dualRailStep (gs, ws) (.input idx) =
          (gs, ws ++ [(Wire.lit ⟨⟨idx, hidx⟩, false⟩, Wire.lit ⟨⟨idx, hidx⟩, true⟩)]) := by
        simp [dualRailStep, hidx]
      dsimp only
      rw [hst]
      refine ⟨by simp, ?_, ?_, hinv.wf_gates, ?_, ?_⟩
      · simp [hinv.ws_len]
      · simp [hinv.ds_len]
      · intro j hj
        simp only [List.length_append, List.length_singleton] at hj ⊢
        by_cases hlt : j < ws.length
        · have hlt_v : j < vals.length := hinv.ws_len ▸ hlt
          have hlt_d : j < ds_src.length := hinv.ds_len ▸ hlt_v
          rw [list_getD_append_left' _ _ _ _ hlt, list_getD_append_left' _ _ _ _ hlt_v,
            list_getD_append_left' _ _ _ _ hlt_d]
          exact hinv.wire_spec j hlt
        · have heq : j = ws.length := by omega
          subst heq
          rw [list_getD_append_self', hinv.ws_len, list_getD_append_self', ← hinv.ds_len,
            list_getD_append_self']
          have hlook : OracleCircuit.lookup (List.ofFn x) idx = x ⟨idx, hidx⟩ := by
            simp [OracleCircuit.lookup, hidx]
          simp [Wire.valid, Wire.eval, Wire.depth, Lit.eval, AC0ParityLowerBound.AC0GateOp.eval,
            hlook]
      · intro d hd
        exact le_trans (hinv.gate_depths d hd) hmax_le
  | neg s =>
      have hs : s < vals.length := of_decide_eq_true hvalid
      have hs_w : s < ws.length := hinv.ws_len ▸ hs
      have hsp := hinv.wire_spec s hs_w
      refine ⟨by simp [dualRailStep], ?_⟩
      refine ⟨?_, ?_, hinv.wf_gates, ?_, ?_⟩
      · simp [dualRailStep, hinv.ws_len]
      · simp [hinv.ds_len]
      · intro j hj
        simp only [dualRailStep, List.length_append, List.length_singleton] at hj ⊢
        by_cases hlt : j < ws.length
        · have hlt_v : j < vals.length := hinv.ws_len ▸ hlt
          have hlt_d : j < ds_src.length := hinv.ds_len ▸ hlt_v
          rw [list_getD_append_left' _ _ _ _ hlt, list_getD_append_left' _ _ _ _ hlt_v,
            list_getD_append_left' _ _ _ _ hlt_d]
          exact hinv.wire_spec j hlt
        · have heq : j = ws.length := by omega
          subst heq
          rw [list_getD_append_self', hinv.ws_len, list_getD_append_self', ← hinv.ds_len,
            list_getD_append_self']
          dsimp only
          refine ⟨hsp.2.1, hsp.1, ?_, ?_, hsp.2.2.2.2.2, hsp.2.2.2.2.1⟩
          · rw [hsp.2.2.2.1]; simp [AC0ParityLowerBound.AC0GateOp.eval, lookup_eq_getD]
          · rw [hsp.2.2.1]; simp [AC0ParityLowerBound.AC0GateOp.eval, lookup_eq_getD]
      · intro d hd; exact le_trans (hinv.gate_depths d hd) hmax_le
  | andGate srcs =>
      have hsrcs : ∀ s ∈ srcs, s < vals.length := fun s hs =>
        of_decide_eq_true (List.all_eq_true.mp hvalid s hs)
      let lp := fun s => ws.getD s (Wire.const false, Wire.const true)
      let gPos : DagGate n := ⟨.and, srcs.map (fun s => (lp s).1)⟩
      let gNeg : DagGate n := ⟨.or, srcs.map (fun s => (lp s).2)⟩
      let gs' := gs ++ [gPos, gNeg]
      have hpos_valid : ∀ w ∈ gPos.inputs, w.valid gs.length = true := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨s, hs, rfl⟩
        exact (hinv.wire_spec s (hinv.ws_len ▸ hsrcs s hs)).1
      have hneg_valid : ∀ w ∈ gNeg.inputs, w.valid gs.length = true := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨s, hs, rfl⟩
        exact (hinv.wire_spec s (hinv.ws_len ▸ hsrcs s hs)).2.1
      have hgv_len : (AC0Dag.evalGates x gs []).length = gs.length := by
        rw [dagEvalGates_length]; simp
      have hgd_len : (AC0Dag.depths gs).length = gs.length := dagDepths_length gs
      have hev_ext : AC0Dag.evalGates x gs' [] =
          AC0Dag.evalGates x gs [] ++
            [gPos.eval x (AC0Dag.evalGates x gs []),
             gNeg.eval x (AC0Dag.evalGates x gs [] ++ [gPos.eval x (AC0Dag.evalGates x gs [])])] := by
        unfold AC0Dag.evalGates
        simp only [gs', List.foldl_append, List.foldl_cons, List.foldl_nil, List.append_assoc,
          List.singleton_append]
      have hpos_ev : gPos.eval x (AC0Dag.evalGates x gs []) =
          (AC0ParityLowerBound.AC0GateOp.andGate srcs).eval (List.ofFn x) vals := by
        simp only [gPos, DagGate.eval, AC0ParityLowerBound.AC0GateOp.eval, List.all_map]
        apply list_all_congr_mem
        intro s hs
        simp only [Function.comp_apply, lookup_eq_getD]
        exact (hinv.wire_spec s (hinv.ws_len ▸ hsrcs s hs)).2.2.1
      have hneg_ev : gNeg.eval x (AC0Dag.evalGates x gs [] ++
            [gPos.eval x (AC0Dag.evalGates x gs [])]) =
          !((AC0ParityLowerBound.AC0GateOp.andGate srcs).eval (List.ofFn x) vals) := by
        simp only [gNeg, DagGate.eval, AC0ParityLowerBound.AC0GateOp.eval, List.any_map]
        rw [← list_any_not_eq_not_all]
        apply list_any_congr_mem
        intro s hs
        simp only [Function.comp_apply, lookup_eq_getD]
        have hsp := hinv.wire_spec s (hinv.ws_len ▸ hsrcs s hs)
        rw [wire_eval_append_left x _ _ _ (hgv_len ▸ hsp.2.1), hsp.2.2.2.1]
      have hdep_ext : AC0Dag.depths gs' =
          AC0Dag.depths gs ++
            [gPos.depth (AC0Dag.depths gs),
             gNeg.depth (AC0Dag.depths gs ++ [gPos.depth (AC0Dag.depths gs)])] := by
        unfold AC0Dag.depths
        simp only [gs', List.foldl_append, List.foldl_cons, List.foldl_nil, List.append_assoc,
          List.singleton_append]
      have hpos_dep : gPos.depth (AC0Dag.depths gs) ≤
          AC0ParityLowerBound.ac0GateDepth ds_src (.andGate srcs) := by
        simp only [gPos, DagGate.depth, AC0ParityLowerBound.ac0GateDepth, List.foldl_map]
        exact Nat.add_le_add_left
          (foldl_max_le_foldl_max srcs _ _
            (fun s hs => (hinv.wire_spec s (hinv.ws_len ▸ hsrcs s hs)).2.2.2.2.1) 0 0 (le_refl 0))
          1
      have hneg_dep : gNeg.depth (AC0Dag.depths gs ++ [gPos.depth (AC0Dag.depths gs)]) ≤
          AC0ParityLowerBound.ac0GateDepth ds_src (.andGate srcs) := by
        simp only [gNeg, DagGate.depth, AC0ParityLowerBound.ac0GateDepth, List.foldl_map]
        apply Nat.add_le_add_left
        refine foldl_max_le_foldl_max srcs _ _ (fun s hs => ?_) 0 0 (le_refl 0)
        have hsp := hinv.wire_spec s (hinv.ws_len ▸ hsrcs s hs)
        rw [wire_depth_append_left _ _ _ (hgd_len ▸ hsp.2.1)]
        exact hsp.2.2.2.2.2
      refine ⟨by simp [dualRailStep], ?_⟩
      refine ⟨by simp [dualRailStep, hinv.ws_len], by simp [hinv.ds_len], ?_, ?_, ?_⟩
      · intro i w hw
        change w ∈ gs'[i.val].inputs at hw
        by_cases hilt : i.val < gs.length
        · rw [List.getElem_append_left hilt] at hw
          exact hinv.wf_gates ⟨i.val, hilt⟩ w hw
        · have hge : gs.length ≤ i.val := by omega
          have hlt_tot : i.val < gs.length + 2 := by have := i.isLt; simp [dualRailStep] at this; omega
          rw [List.getElem_append_right hge] at hw
          rcases (by omega : i.val = gs.length ∨ i.val = gs.length + 1) with heq | heq
          · simp only [heq, Nat.sub_self, List.getElem_cons_zero] at hw
            exact wire_valid_mono (hpos_valid w hw) (by omega)
          · simp only [heq, Nat.add_sub_cancel_left, List.getElem_cons_succ,
              List.getElem_cons_zero] at hw
            exact wire_valid_mono (hneg_valid w hw) (by omega)
      · intro j hj
        simp only [dualRailStep, List.length_append, List.length_singleton] at hj ⊢
        by_cases hlt : j < ws.length
        · have hlt_v : j < vals.length := hinv.ws_len ▸ hlt
          have hlt_d : j < ds_src.length := hinv.ds_len ▸ hlt_v
          rw [list_getD_append_left' _ _ _ _ hlt, list_getD_append_left' _ _ _ _ hlt_v,
            list_getD_append_left' _ _ _ _ hlt_d]
          have hsp := hinv.wire_spec j hlt
          refine ⟨wire_valid_mono hsp.1 (by simp), wire_valid_mono hsp.2.1 (by simp), ?_, ?_,
            ?_, ?_⟩
          · change (ws.getD j _).1.eval x (AC0Dag.evalGates x gs' []) = _
            rw [hev_ext, wire_eval_append_left x _ _ _ (hgv_len ▸ hsp.1)]
            exact hsp.2.2.1
          · change (ws.getD j _).2.eval x (AC0Dag.evalGates x gs' []) = _
            rw [hev_ext, wire_eval_append_left x _ _ _ (hgv_len ▸ hsp.2.1)]
            exact hsp.2.2.2.1
          · change (ws.getD j _).1.depth (AC0Dag.depths gs') ≤ _
            rw [hdep_ext, wire_depth_append_left _ _ _ (hgd_len ▸ hsp.1)]
            exact hsp.2.2.2.2.1
          · change (ws.getD j _).2.depth (AC0Dag.depths gs') ≤ _
            rw [hdep_ext, wire_depth_append_left _ _ _ (hgd_len ▸ hsp.2.1)]
            exact hsp.2.2.2.2.2
        · have heq : j = ws.length := by omega
          subst heq
          rw [list_getD_append_self', hinv.ws_len, list_getD_append_self', ← hinv.ds_len,
            list_getD_append_self']
          dsimp only
          refine ⟨by simp [Wire.valid], by simp [Wire.valid], ?_, ?_, ?_, ?_⟩
          · change (Wire.gate gs.length).eval x (AC0Dag.evalGates x gs' []) = _
            rw [hev_ext]
            simp only [Wire.eval, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (le_of_eq hgv_len), hgv_len, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            exact hpos_ev
          · change (Wire.gate (gs.length + 1)).eval x (AC0Dag.evalGates x gs' []) = _
            rw [hev_ext]
            simp only [Wire.eval, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : (AC0Dag.evalGates x gs []).length ≤ gs.length + 1),
              hgv_len, Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some]
            exact hneg_ev
          · change (Wire.gate gs.length).depth (AC0Dag.depths gs') ≤ _
            rw [hdep_ext]
            simp only [Wire.depth, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (le_of_eq hgd_len), hgd_len, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            exact hpos_dep
          · change (Wire.gate (gs.length + 1)).depth (AC0Dag.depths gs') ≤ _
            rw [hdep_ext]
            simp only [Wire.depth, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : (AC0Dag.depths gs).length ≤ gs.length + 1),
              hgd_len, Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some]
            exact hneg_dep
      · intro d hd
        change d ∈ AC0Dag.depths gs' at hd
        rw [hdep_ext] at hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact le_trans (hinv.gate_depths d h1) hmax_le
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl
          · exact le_trans hpos_dep hmax_new
          · exact le_trans hneg_dep hmax_new
  | orGate srcs =>
      have hsrcs : ∀ s ∈ srcs, s < vals.length := fun s hs =>
        of_decide_eq_true (List.all_eq_true.mp hvalid s hs)
      let lp := fun s => ws.getD s (Wire.const false, Wire.const true)
      let gPos : DagGate n := ⟨.or, srcs.map (fun s => (lp s).1)⟩
      let gNeg : DagGate n := ⟨.and, srcs.map (fun s => (lp s).2)⟩
      let gs' := gs ++ [gPos, gNeg]
      have hpos_valid : ∀ w ∈ gPos.inputs, w.valid gs.length = true := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨s, hs, rfl⟩
        exact (hinv.wire_spec s (hinv.ws_len ▸ hsrcs s hs)).1
      have hneg_valid : ∀ w ∈ gNeg.inputs, w.valid gs.length = true := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨s, hs, rfl⟩
        exact (hinv.wire_spec s (hinv.ws_len ▸ hsrcs s hs)).2.1
      have hgv_len : (AC0Dag.evalGates x gs []).length = gs.length := by
        rw [dagEvalGates_length]; simp
      have hgd_len : (AC0Dag.depths gs).length = gs.length := dagDepths_length gs
      have hev_ext : AC0Dag.evalGates x gs' [] =
          AC0Dag.evalGates x gs [] ++
            [gPos.eval x (AC0Dag.evalGates x gs []),
             gNeg.eval x (AC0Dag.evalGates x gs [] ++ [gPos.eval x (AC0Dag.evalGates x gs [])])] := by
        unfold AC0Dag.evalGates
        simp only [gs', List.foldl_append, List.foldl_cons, List.foldl_nil, List.append_assoc,
          List.singleton_append]
      have hpos_ev : gPos.eval x (AC0Dag.evalGates x gs []) =
          (AC0ParityLowerBound.AC0GateOp.orGate srcs).eval (List.ofFn x) vals := by
        simp only [gPos, DagGate.eval, AC0ParityLowerBound.AC0GateOp.eval, List.any_map]
        apply list_any_congr_mem
        intro s hs
        simp only [Function.comp_apply, lookup_eq_getD]
        exact (hinv.wire_spec s (hinv.ws_len ▸ hsrcs s hs)).2.2.1
      have hneg_ev : gNeg.eval x (AC0Dag.evalGates x gs [] ++
            [gPos.eval x (AC0Dag.evalGates x gs [])]) =
          !((AC0ParityLowerBound.AC0GateOp.orGate srcs).eval (List.ofFn x) vals) := by
        simp only [gNeg, DagGate.eval, AC0ParityLowerBound.AC0GateOp.eval, List.all_map]
        rw [← list_all_not_eq_not_any]
        apply list_all_congr_mem
        intro s hs
        simp only [Function.comp_apply, lookup_eq_getD]
        have hsp := hinv.wire_spec s (hinv.ws_len ▸ hsrcs s hs)
        rw [wire_eval_append_left x _ _ _ (hgv_len ▸ hsp.2.1), hsp.2.2.2.1]
      have hdep_ext : AC0Dag.depths gs' =
          AC0Dag.depths gs ++
            [gPos.depth (AC0Dag.depths gs),
             gNeg.depth (AC0Dag.depths gs ++ [gPos.depth (AC0Dag.depths gs)])] := by
        unfold AC0Dag.depths
        simp only [gs', List.foldl_append, List.foldl_cons, List.foldl_nil, List.append_assoc,
          List.singleton_append]
      have hpos_dep : gPos.depth (AC0Dag.depths gs) ≤
          AC0ParityLowerBound.ac0GateDepth ds_src (.orGate srcs) := by
        simp only [gPos, DagGate.depth, AC0ParityLowerBound.ac0GateDepth, List.foldl_map]
        exact Nat.add_le_add_left
          (foldl_max_le_foldl_max srcs _ _
            (fun s hs => (hinv.wire_spec s (hinv.ws_len ▸ hsrcs s hs)).2.2.2.2.1) 0 0 (le_refl 0))
          1
      have hneg_dep : gNeg.depth (AC0Dag.depths gs ++ [gPos.depth (AC0Dag.depths gs)]) ≤
          AC0ParityLowerBound.ac0GateDepth ds_src (.orGate srcs) := by
        simp only [gNeg, DagGate.depth, AC0ParityLowerBound.ac0GateDepth, List.foldl_map]
        apply Nat.add_le_add_left
        refine foldl_max_le_foldl_max srcs _ _ (fun s hs => ?_) 0 0 (le_refl 0)
        have hsp := hinv.wire_spec s (hinv.ws_len ▸ hsrcs s hs)
        rw [wire_depth_append_left _ _ _ (hgd_len ▸ hsp.2.1)]
        exact hsp.2.2.2.2.2
      refine ⟨by simp [dualRailStep], ?_⟩
      refine ⟨by simp [dualRailStep, hinv.ws_len], by simp [hinv.ds_len], ?_, ?_, ?_⟩
      · intro i w hw
        change w ∈ gs'[i.val].inputs at hw
        by_cases hilt : i.val < gs.length
        · rw [List.getElem_append_left hilt] at hw
          exact hinv.wf_gates ⟨i.val, hilt⟩ w hw
        · have hge : gs.length ≤ i.val := by omega
          have hlt_tot : i.val < gs.length + 2 := by have := i.isLt; simp [dualRailStep] at this; omega
          rw [List.getElem_append_right hge] at hw
          rcases (by omega : i.val = gs.length ∨ i.val = gs.length + 1) with heq | heq
          · simp only [heq, Nat.sub_self, List.getElem_cons_zero] at hw
            exact wire_valid_mono (hpos_valid w hw) (by omega)
          · simp only [heq, Nat.add_sub_cancel_left, List.getElem_cons_succ,
              List.getElem_cons_zero] at hw
            exact wire_valid_mono (hneg_valid w hw) (by omega)
      · intro j hj
        simp only [dualRailStep, List.length_append, List.length_singleton] at hj ⊢
        by_cases hlt : j < ws.length
        · have hlt_v : j < vals.length := hinv.ws_len ▸ hlt
          have hlt_d : j < ds_src.length := hinv.ds_len ▸ hlt_v
          rw [list_getD_append_left' _ _ _ _ hlt, list_getD_append_left' _ _ _ _ hlt_v,
            list_getD_append_left' _ _ _ _ hlt_d]
          have hsp := hinv.wire_spec j hlt
          refine ⟨wire_valid_mono hsp.1 (by simp), wire_valid_mono hsp.2.1 (by simp), ?_, ?_,
            ?_, ?_⟩
          · change (ws.getD j _).1.eval x (AC0Dag.evalGates x gs' []) = _
            rw [hev_ext, wire_eval_append_left x _ _ _ (hgv_len ▸ hsp.1)]
            exact hsp.2.2.1
          · change (ws.getD j _).2.eval x (AC0Dag.evalGates x gs' []) = _
            rw [hev_ext, wire_eval_append_left x _ _ _ (hgv_len ▸ hsp.2.1)]
            exact hsp.2.2.2.1
          · change (ws.getD j _).1.depth (AC0Dag.depths gs') ≤ _
            rw [hdep_ext, wire_depth_append_left _ _ _ (hgd_len ▸ hsp.1)]
            exact hsp.2.2.2.2.1
          · change (ws.getD j _).2.depth (AC0Dag.depths gs') ≤ _
            rw [hdep_ext, wire_depth_append_left _ _ _ (hgd_len ▸ hsp.2.1)]
            exact hsp.2.2.2.2.2
        · have heq : j = ws.length := by omega
          subst heq
          rw [list_getD_append_self', hinv.ws_len, list_getD_append_self', ← hinv.ds_len,
            list_getD_append_self']
          dsimp only
          refine ⟨by simp [Wire.valid], by simp [Wire.valid], ?_, ?_, ?_, ?_⟩
          · change (Wire.gate gs.length).eval x (AC0Dag.evalGates x gs' []) = _
            rw [hev_ext]
            simp only [Wire.eval, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (le_of_eq hgv_len), hgv_len, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            exact hpos_ev
          · change (Wire.gate (gs.length + 1)).eval x (AC0Dag.evalGates x gs' []) = _
            rw [hev_ext]
            simp only [Wire.eval, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : (AC0Dag.evalGates x gs []).length ≤ gs.length + 1),
              hgv_len, Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some]
            exact hneg_ev
          · change (Wire.gate gs.length).depth (AC0Dag.depths gs') ≤ _
            rw [hdep_ext]
            simp only [Wire.depth, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (le_of_eq hgd_len), hgd_len, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            exact hpos_dep
          · change (Wire.gate (gs.length + 1)).depth (AC0Dag.depths gs') ≤ _
            rw [hdep_ext]
            simp only [Wire.depth, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : (AC0Dag.depths gs).length ≤ gs.length + 1),
              hgd_len, Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some]
            exact hneg_dep
      · intro d hd
        change d ∈ AC0Dag.depths gs' at hd
        rw [hdep_ext] at hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact le_trans (hinv.gate_depths d h1) hmax_le
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl
          · exact le_trans hpos_dep hmax_new
          · exact le_trans hneg_dep hmax_new

private theorem dualRailFold_preserves {n : Nat} (x : Fin n → Bool) :
    ∀ (rest : List AC0ParityLowerBound.AC0GateOp)
      (vals : List Bool) (ds_src : List Nat)
      (gs : List (DagGate n)) (ws : List (Wire n × Wire n)),
      DualRailInv n x vals ds_src gs ws →
      (∀ (i : Nat) (hi : i < rest.length), rest[i].valid n (vals.length + i) = true) →
      (∀ g ∈ rest, ∀ srcs, g ≠ .mod3 srcs) →
      let st' := rest.foldl dualRailStep (gs, ws)
      st'.1.length ≤ gs.length + 2 * rest.length ∧
      DualRailInv n x
        (AC0ParityLowerBound.ac0EvalGates (List.ofFn x) rest vals)
        (rest.foldl (fun a g => a ++ [AC0ParityLowerBound.ac0GateDepth a g]) ds_src)
        st'.1 st'.2
  | [], vals, ds_src, gs, ws, hinv, _, _ => ⟨by simp, hinv⟩
  | g :: rest, vals, ds_src, gs, ws, hinv, hvalid, hnomod3 => by
      have hg_valid : g.valid n vals.length = true := by
        simpa using hvalid 0 (Nat.zero_lt_succ _)
      have hg_nomod3 : ∀ srcs, g ≠ .mod3 srcs := hnomod3 g List.mem_cons_self
      rcases dualRailStep_preserves x vals ds_src gs ws g hinv hg_valid hg_nomod3 with
        ⟨hlen1, hinv1⟩
      have hrest_valid : ∀ (i : Nat) (hi : i < rest.length),
          rest[i].valid n ((vals ++ [g.eval (List.ofFn x) vals]).length + i) = true := by
        intro i hi
        have h := hvalid (i + 1) (Nat.succ_lt_succ hi)
        simp only [List.getElem_cons_succ] at h
        have hlen_eq : (vals ++ [g.eval (List.ofFn x) vals]).length + i = vals.length + (i + 1) := by
          simp; omega
        rw [hlen_eq]
        exact h
      have hrest_nomod3 : ∀ g' ∈ rest, ∀ srcs, g' ≠ .mod3 srcs := fun g' hg' =>
        hnomod3 g' (List.mem_cons_of_mem _ hg')
      rcases dualRailFold_preserves x rest
        (vals ++ [g.eval (List.ofFn x) vals])
        (ds_src ++ [AC0ParityLowerBound.ac0GateDepth ds_src g])
        (dualRailStep (gs, ws) g).1 (dualRailStep (gs, ws) g).2
        hinv1 hrest_valid hrest_nomod3 with ⟨hlen2, hinv2⟩
      refine ⟨?_, ?_⟩
      · have h1 : (rest.foldl dualRailStep (dualRailStep (gs, ws) g)).1.length ≤
            (dualRailStep (gs, ws) g).1.length + 2 * rest.length := hlen2
        simp only [List.foldl_cons, List.length_cons]
        omega
      · simpa only [AC0ParityLowerBound.ac0EvalGates, List.foldl_cons] using hinv2

/-- **Dual-Rail Translation Specification (`ac0CircuitToAC0Dag_spec`)**:
Every `mod3`-free well-formed `AC0ParityLowerBound.AC0Circuit` with `C.varCount = n` compiles via
`ac0CircuitToAC0Dag n C` to a well-formed `AC0Dag n` with:
1. `size ≤ 2 * C.gates.length`,
2. `depth ≤ C.depth`, and
3. identical Boolean evaluation `(ac0CircuitToAC0Dag n C).eval x = C.eval (List.ofFn x)` for all
   `x : Fin n → Bool`. -/
theorem ac0CircuitToAC0Dag_spec {n : Nat} (C : AC0ParityLowerBound.AC0Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hnomod3 : IsMod3Free C) :
    (ac0CircuitToAC0Dag n C).WellFormed ∧
    (ac0CircuitToAC0Dag n C).size ≤ 2 * C.gates.length ∧
    (ac0CircuitToAC0Dag n C).depth ≤ C.depth ∧
    ∀ x : Fin n → Bool, (ac0CircuitToAC0Dag n C).eval x = C.eval (List.ofFn x) := by
  have hinv_all : ∀ x : Fin n → Bool,
      let st := C.gates.foldl dualRailStep ([], [])
      st.1.length ≤ 2 * C.gates.length ∧
      DualRailInv n x
        (AC0ParityLowerBound.ac0EvalGates (List.ofFn x) C.gates [])
        (AC0ParityLowerBound.ac0Depths C.gates) st.1 st.2 := by
    intro x
    have hinit : DualRailInv n x [] [] [] [] :=
      ⟨rfl, rfl, fun i => absurd i.isLt (Nat.not_lt_zero _),
       fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => by simp [AC0Dag.depths] at h⟩
    have hval : ∀ (i : Nat) (hi : i < C.gates.length),
        C.gates[i].valid n (([] : List Bool).length + i) = true := by
      intro i hi
      simpa [hvc] using hwf.2 ⟨i, hi⟩
    have h := dualRailFold_preserves x C.gates [] [] [] [] hinit hval hnomod3
    simpa [AC0ParityLowerBound.ac0Depths] using h
  rcases hinv_all (fun _ => false) with ⟨hsz, hinv0⟩
  have hvals_len : (AC0ParityLowerBound.ac0EvalGates (List.ofFn (fun _ : Fin n => false))
      C.gates []).length = C.gates.length := by
    unfold AC0ParityLowerBound.ac0EvalGates
    suffices h : ∀ (l : List AC0ParityLowerBound.AC0GateOp) (acc : List Bool),
        (l.foldl (fun a g => a ++ [g.eval (List.ofFn (fun _ : Fin n => false)) a]) acc).length =
        acc.length + l.length by
      simpa using h C.gates []
    intro l
    induction l with
    | nil => intro acc; simp
    | cons g l ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
        omega
  have hout_lt : C.output < (C.gates.foldl (@dualRailStep n) ([], [])).2.length := by
    rw [hinv0.ws_len, hvals_len]
    exact hwf.1
  refine ⟨⟨(hinv0.wire_spec C.output hout_lt).1, hinv0.wf_gates⟩, hsz, ?_, ?_⟩
  · unfold AC0Dag.depth AC0ParityLowerBound.AC0Circuit.depth ac0CircuitToAC0Dag
    dsimp only
    exact (foldl_max_le_iff _ _ _).mpr ⟨Nat.zero_le _, hinv0.gate_depths⟩
  · intro x
    rcases hinv_all x with ⟨_, hinvx⟩
    unfold AC0Dag.eval AC0ParityLowerBound.AC0Circuit.eval ac0CircuitToAC0Dag
    dsimp only
    rw [lookup_eq_getD]
    exact (hinvx.wire_spec C.output hout_lt).2.2.1

/-- **Håstad (2014) Correlation Bound Directly on Published `AC0ParityLowerBound.AC0Circuit`
(`hastad14_on_live_ac0Circuit`)**:
Any `mod3`-free well-formed `C : AC0ParityLowerBound.AC0Circuit` with `varCount = n`,
`depth ≤ d` (`d ≥ 2`), and gate count `C.gates.length ≤ S` (`S ≥ 1`) satisfies the optimal
`1 / (d - 1)` parity-correlation upper bound
`|corr (fun x => C.eval (List.ofFn x)) (fun x => parityWord (List.ofFn x))| ≤
 (d + 1) * (1 / 2) ^ (hastad14Exp n d (2 * S))`. -/
theorem hastad14_on_live_ac0Circuit {n d S : Nat} (hd : 2 ≤ d) (hS_ge : 1 ≤ S)
    (C : AC0ParityLowerBound.AC0Circuit) (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hnomod3 : IsMod3Free C) (hS : C.gates.length ≤ S) (hdep : C.depth ≤ d) :
    |corr (fun x : Fin n → Bool => C.eval (List.ofFn x))
          (fun x : Fin n → Bool => AC0ParityLowerBound.parityWord (List.ofFn x))| ≤
      ((d + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ (hastad14Exp n d (2 * S)) := by
  rcases ac0CircuitToAC0Dag_spec C hwf hvc hnomod3 with ⟨hdag_wf, hdag_sz, hdag_dep, hdag_ev⟩
  have hmain := hastad14_ac0_parity_correlation_bound hd (by omega : 2 ≤ 2 * S)
    (ac0CircuitToAC0Dag n C) hdag_wf (by omega) (le_trans hdag_dep hdep)
  have hf1 : (ac0CircuitToAC0Dag n C).eval = fun x : Fin n → Bool => C.eval (List.ofFn x) := by
    funext x; exact hdag_ev x
  have hf2 : parityFn = fun x : Fin n → Bool => AC0ParityLowerBound.parityWord (List.ofFn x) := by
    funext x; exact (parityWord_ofFn_eq_parityFn x).symm
  rwa [hf1, hf2] at hmain

/-- **Sharp `2^{Ω(n^{1 / (d - 1)})}` Size Lower Bound on Published `mod3`-Free
`AC0ParityLowerBound.AC0Circuit`s (`hastad14_live_ac0Circuit_size_lb`)**:
If a `mod3`-free well-formed `AC0ParityLowerBound.AC0Circuit` of depth `≤ d` (`d ≥ 2`) and size
`≤ S` (`S ≥ 1`) computes `AC0ParityLowerBound.parityWord` on all `n`-bit inputs `List.ofFn x`,
then `n < 768 * (d + 2) * (1536 * (Nat.log 2 (2 * S) + 1)) ^ (d - 1)` and `2 ^ L ≤ S` whenever
`768 * (d + 2) * (1536 * (L + 1)) ^ (d - 1) ≤ n`. -/
theorem hastad14_live_ac0Circuit_size_lb {n d S : Nat} (hd : 2 ≤ d) (hS_ge : 1 ≤ S)
    (C : AC0ParityLowerBound.AC0Circuit) (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hnomod3 : IsMod3Free C) (hS : C.gates.length ≤ S) (hdep : C.depth ≤ d)
    (hexact : ∀ x : Fin n → Bool, C.eval (List.ofFn x) =
      AC0ParityLowerBound.parityWord (List.ofFn x)) :
    n < 768 * (d + 2) * (1536 * (Nat.log 2 (2 * S) + 1)) ^ (d - 1) ∧
    (∀ L : Nat, 768 * (d + 2) * (1536 * (L + 1)) ^ (d - 1) ≤ n → 2 ^ L ≤ S) := by
  rcases ac0CircuitToAC0Dag_spec C hwf hvc hnomod3 with ⟨hdag_wf, hdag_sz, hdag_dep, hdag_ev⟩
  have hdag_ex : ∀ x : Fin n → Bool, (ac0CircuitToAC0Dag n C).eval x = parityFn x := by
    intro x
    rw [hdag_ev x, hexact x, parityWord_ofFn_eq_parityFn x]
  rcases hastad14_ac0_parity_size_lb hd (by omega : 2 ≤ 2 * S) (ac0CircuitToAC0Dag n C)
    hdag_wf (by omega) (le_trans hdag_dep hdep) hdag_ex with ⟨h1, h2⟩
  refine ⟨h1, fun L hL => ?_⟩
  have hpow : 2 ^ (L + 1) ≤ 2 * S := h2 L hL
  rw [Nat.pow_succ'] at hpow
  omega

/-! ## Section 2: Four-Pillar Frontier Bridges -/

/-- **Pillar 1 Bridge (`hastad14_vs_razborov_smolensky_bridge`)**:
Unites Håstad's optimal `1 / (d - 1)` `AC⁰` parity correlation bound and matching depth-`d` upper
bound with the published Razborov–Smolensky `AC⁰[3]` exponential lower bounds
(`AC0ParityLowerBound.parity_ac0_exponential_lower_bound`, `AC0ParityLowerBound.parity_not_in_AC0`)
and polynomial-method natural-proofs barrier. -/
theorem hastad14_vs_razborov_smolensky_bridge :
    (∀ {n d S : Nat}, 2 ≤ d → 1 ≤ S →
      ∀ C : AC0ParityLowerBound.AC0Circuit, C.WellFormed → C.varCount = n →
        IsMod3Free C → C.gates.length ≤ S → C.depth ≤ d →
        |corr (fun x : Fin n → Bool => C.eval (List.ofFn x))
              (fun x : Fin n → Bool => AC0ParityLowerBound.parityWord (List.ofFn x))| ≤
          ((d + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ (hastad14Exp n d (2 * S))) ∧
    (∀ {n d b : Nat}, 1 ≤ n → 2 ≤ d → 2 ≤ b →
      (n ≤ b ^ (d - 1) →
        ∃ C : AC0Dag n, C.WellFormed ∧ C.depth ≤ d ∧
          C.size ≤ 2 * b ^ (d - 2) * 2 ^ b + 1 ∧ ∀ x, C.eval x = parityFn x) ∧
      (let m := b ^ (d - 1)
       let r := (n + m - 1) / m
       ∃ C : AC0Dag n, C.WellFormed ∧ C.depth ≤ d ∧
         C.size ≤ 2 * r * b ^ (d - 2) * 2 ^ b + 1 ∧
         |corr C.eval parityFn| = (1 / 2 : ℚ) ^ (r - 1))) ∧
    (∀ d ℓ : Nat, 1 ≤ ℓ →
      ∃ n : Nat, ∀ C : AC0ParityLowerBound.AC0Circuit, C.WellFormed → C.varCount = n →
        C.depth ≤ d → 4 * C.gates.length < 3 ^ ℓ →
        ¬ (∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, C.eval x = AC0ParityLowerBound.parityWord x)) ∧
    (∀ (d A k : Nat) (C : Nat → AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n,
        (C n).eval x = AC0ParityLowerBound.parityWord x)) :=
  ⟨fun hd hS C hwf hvc hnm hsz hdep =>
      hastad14_on_live_ac0Circuit hd hS C hwf hvc hnm hsz hdep,
   fun hn hd hb => parity_ac0_matching_upper_bound hn hd hb,
   fun d ℓ hℓ => AC0ParityLowerBound.parity_ac0_exponential_lower_bound d ℓ hℓ,
   fun d A k C hwf hvc hd hsz => AC0ParityLowerBound.parity_not_in_AC0 d A k C hwf hvc hd hsz⟩

/-- **Pillar 2 Bridge (`hastad14_vs_php_multiswitching_bridge`)**:
Connects Håstad's Boolean random-restriction multi-switching lemma and iterative depth-`d` `AC⁰`
collapse to the published pigeonhole-principle switching lemma
(`AC0FregePHPSwitching.php_switching_lemma`, `exists_good_matching_for_family`) and bounded-depth
`AC⁰`-Frege lower bounds (`AC0FregeMultiSwitchingCore.ac0Frege_php_keval_contradiction`,
`ac0Frege_depthSepCNF_pullback_lb`, `strict_p_separation_of_depth_tradeoff`). -/
theorem hastad14_vs_php_multiswitching_bridge :
    (∀ {n k : Nat} (_hk : 1 ≤ k) {ℱ : List (DNF n)} (_hℱ : ∀ F ∈ ℱ, F.IsKDNF k)
      (s b : Nat) {p : ℚ} (_hp0 : 0 ≤ p) (_hp_le : p ≤ 1 / (96 * (k : ℚ))),
        restrProb p (fun ρ => b ≤ commonPDTBlockDepth ℱ s ρ) ≤
          2 * (ℱ.length : ℚ) ^ b * (24 * p * (k : ℚ) / (1 - p)) ^ (b * (s + 1))) ∧
    (∀ {n k : Nat} (_hk : 1 ≤ k) {ℱ : List (DNF n)} (_hℱ : ∀ F ∈ ℱ, F.IsKDNF k)
      {s b : Nat} (_hb : 1 ≤ b) (_hM : ℱ.length ≤ 2 ^ s),
        restrProb (1 / (192 * (k : ℚ)))
          (fun ρ => (b - 1) * (s + k) < (canonCommonPDT ℱ s ρ).depth) ≤
          (1 / 2 : ℚ) ^ (b * (s + 1))) ∧
    (∀ (n ℓ s t : Nat), 1 ≤ s → s ≤ ℓ → ℓ ≤ n →
      ∀ F : List (AC0FregePHPSwitching.PMatch n), (∀ C ∈ F, C.size ≤ t) →
        ((AC0FregePHPSwitching.allMatchings n ℓ).filter fun ρ =>
          decide (2 * s ≤ (AC0FregePHPSwitching.canonPHPTree F ρ).height)).length *
            (n - ℓ + 1) ^ s ≤
          (AC0FregePHPSwitching.allMatchings n ℓ).length *
            (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s) ∧
    (∀ (d n s : Nat), 2 ≤ s → (64 * s) ^ (5 ^ (d + 1)) ≤ n →
      ∀ π : ParisWilkieAC0FregeIndependence.AC0FregeRefutation (PigeonholeTreeResolution.phpCNF n) d,
        π.symbolSize < 2 ^ (s - 1) → False) ∧
    (∀ (d N m₀ : Nat), 1 ≤ d → 4 ≤ m₀ →
      m₀ ^ (5 ^ (d + 2)) ≤ SipserDepthPHPUpperBound.phpScaleM d N →
      ∀ π : ParisWilkieAC0FregeIndependence.AC0FregeRefutation (SipserDepthPHPUpperBound.depthSepCNF d N) d,
        2 ^ m₀ ≤ π.symbolSize * (2 * SipserDepthPHPUpperBound.phpScaleM d N + 8)) :=
  ⟨fun {_ _} hk {_} hℱ s b {_} hp0 hp_le => hastad14_multi_switching_lemma hk hℱ s b hp0 hp_le,
   fun {_ _} hk {_} hℱ {_ _} hb hM => hastad14_multi_switching_exp_bound hk hℱ hb hM,
   fun n ℓ s t hs hsℓ hℓn F hF => AC0FregePHPSwitching.php_switching_lemma n ℓ s t hs hsℓ hℓn F hF,
   fun _ _ _ hs hn π hsmall => AC0FregeMultiSwitchingCore.ac0Frege_php_keval_contradiction hs hn π hsmall,
   fun _ _ _ hd hm hpow π => AC0FregeMultiSwitchingCore.ac0Frege_depthSepCNF_pullback_lb hd hm hpow π⟩

/-- **Pillar 3 Bridge (`hastad14_vs_tc0_frontier_bridge`)**:
Contrasts Håstad's optimal `AC⁰` parity correlation ceiling (and exact size lower bound) with the
threshold-circuit frontier in `PNP.ThresholdAndNaturalProofsFrontier`:
- `PARITY ∈ TC⁰` at depth 2 with linear unit weights (`parity_in_TC0`),
- `PARITY ∉ AC⁰[3]` (`parity_not_in_AC0_3`),
- exponential depth-2 `TC⁰` lower bound for `IP₂` (`ip2_depth2_tc0_exp_lower_bound`), and
- exact linear-size depth-3 unit-weight `IP₂ ∈ TC⁰` (`ip2_in_TC0_depth3`). -/
theorem hastad14_vs_tc0_frontier_bridge :
    (∀ {n d S : Nat}, 2 ≤ d → 2 ≤ S →
      ∀ C : AC0Dag n, C.WellFormed → C.size ≤ S → C.depth ≤ d →
        |corr C.eval parityFn| ≤
          ((d + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ (hastad14Exp n d S)) ∧
    ThresholdAndNaturalProofsFrontier.InTC0 AC0ParityLowerBound.parityWord ∧
    ¬ ThresholdAndNaturalProofsFrontier.InAC0_3 AC0ParityLowerBound.parityWord ∧
    (∀ (n W : Nat) (C : ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit (2 * n)),
      (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, ∀ y ∈ ConstructiveKarpLipton.wordsOfLen n,
        C.eval (x ++ y) = ThresholdAndNaturalProofsFrontier.ip2 x y) →
      2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
    (∀ m : Nat,
      (ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit m).WellFormed ∧
      (ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit m).varCount = m ∧
      (ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit m).depth ≤ 3 ∧
      (ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit m).gates.length ≤ 2 * m + 2 ∧
      (ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit m).maxAbsWeight ≤ 1 ∧
      ∀ z : AC0ParityLowerBound.Word, z.length = m →
        (ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit m).eval z =
          ThresholdAndNaturalProofsFrontier.ip2Word z) :=
  ⟨fun hd hS C hwf hsz hdep => hastad14_ac0_parity_correlation_bound hd hS C hwf hsz hdep,
   ThresholdAndNaturalProofsFrontier.parity_in_TC0,
   ThresholdAndNaturalProofsFrontier.parity_not_in_AC0_3,
   fun n W C hW hcomp =>
     ThresholdAndNaturalProofsFrontier.ip2_depth2_tc0_exp_lower_bound n W C hW hcomp,
   fun m => ThresholdAndNaturalProofsFrontier.ip2_in_TC0_depth3 m⟩

/-- **Pillar 4 Bridge (`hastad14_vs_natural_proofs_barrier_bridge`)**:
Links the lower-bound techniques (`AC⁰` switching/correlation, Razborov–Smolensky polynomials, and
threshold discrepancy) to the foundational Razborov–Rudich natural-proofs barrier in
`PNP.NaturalProofsBarrier`, `PNP.AC0ParityLowerBound`, and
`PNP.ThresholdAndNaturalProofsFrontier`. -/
theorem hastad14_vs_natural_proofs_barrier_bridge :
    (∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
      NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : NaturalProofsBarrier.TruthTableProperty,
        ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
           NaturalProofsBarrier.LargeDensity P invDenom ∧
           NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {S : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
      NaturalProofsBarrier.PRFSecure F (fun _ => 2) →
      NaturalProofsBarrier.LargeDensity AC0ParityLowerBound.rsApproxProp (fun _ => 2) ∧
      (∀ d A k, AC0ParityLowerBound.UsefulAgainstAC0 AC0ParityLowerBound.rsApproxProp d
        (fun n => A * (n + 2) ^ k))) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      NaturalProofsBarrier.LargeDensity ThresholdAndNaturalProofsFrontier.highDiscrepancyProp
        (fun _ => 2) ∧
      NaturalProofsBarrier.UsefulAgainstBitSize
        ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (fun m => m + m / 4)) :=
  ⟨fun F hSec P => NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun F hSec =>
     let h := AC0ParityLowerBound.razborov_rudich_polynomial_method_barrier F hSec
     ⟨h.1, h.2.2.1⟩,
   fun S hS =>
     let h := ThresholdAndNaturalProofsFrontier.discrepancy_razborov_rudich_barrier S hS
     ⟨h.1, h.2.1⟩⟩

/-! ## Section 3: Master Capstone Theorem (`parity_correlation_hastad14_atlas`) -/

/-- **Capstone Atlas (`parity_correlation_hastad14_atlas`)**:
Unites all four pillars of the Håstad (2014 *SICOMP*) optimal parity-correlation formalization and
its repository bridges in a single unconditional theorem:
1. **Multi-Switching & Depth-`d` Collapse**: Håstad's exact common-PDT multi-switching lemma
   (`hastad14_multi_switching_lemma`, `hastad14_multi_switching_exp_bound`) and iterative depth-`d`
   `AC⁰` collapse (`hastad14_depth_d_collapse`).
2. **Optimal Parity Correlation, Size Lower Bounds & Matching Tightness**: The sharp
   `2^{-Ω(n / (1536 · (log₂ S + 1))^{d - 1})}` correlation bound
   (`hastad14_ac0_parity_correlation_bound`, `hastad14_ac0_parity_correlation_exp_bound`),
   exact depth-2 DNF/CNF specializations (`hastad14_depth2_dnf_parity_corr`,
   `hastad14_depth2_cnf_parity_corr`), `2^{Ω(n^{1 / (d - 1)})}` size lower bound
   (`hastad14_ac0_parity_size_lb`), and matching depth-`d` exact and correlation upper bounds
   (`parity_ac0_matching_upper_bound`).
3. **Exact `AC0ParityLowerBound` & `TC⁰` Frontier Bridges**: Direct De Morgan dual-rail
   application to published `mod3`-free `AC0ParityLowerBound.AC0Circuit`s
   (`hastad14_on_live_ac0Circuit`, `hastad14_live_ac0Circuit_size_lb`) paired with
   Razborov–Smolensky `PARITY ∉ AC⁰[3]` (`parity_not_in_AC0`) and the `TC⁰` separation
   (`parity_in_TC0`, `ip2_depth2_tc0_exp_lower_bound`, `ip2_in_TC0_depth3`).
4. **Proof-Complexity Multi-Switching & Natural-Proofs Barrier**: Bridges to PHP/`AC⁰`-Frege
   multi-switching (`php_switching_lemma`, `ac0Frege_php_keval_contradiction`,
   `ac0Frege_depthSepCNF_pullback_lb`) and the Razborov–Rudich natural-proofs barrier
   (`razborov_rudich_natural_proofs_barrier`, `razborov_rudich_polynomial_method_barrier`,
   `discrepancy_razborov_rudich_barrier`). -/
theorem parity_correlation_hastad14_atlas :
    -- Pillar 1: Håstad (2014) Multi-Switching & Depth-d AC⁰ Collapse
    ((∀ {n k : Nat} (_hk : 1 ≤ k) {ℱ : List (DNF n)} (_hℱ : ∀ F ∈ ℱ, F.IsKDNF k)
        (s b : Nat) {p : ℚ} (_hp0 : 0 ≤ p) (_hp_le : p ≤ 1 / (96 * (k : ℚ))),
          restrProb p (fun ρ => b ≤ commonPDTBlockDepth ℱ s ρ) ≤
            2 * (ℱ.length : ℚ) ^ b * (24 * p * (k : ℚ) / (1 - p)) ^ (b * (s + 1))) ∧
     (∀ {n d S t : Nat} (_hd : 2 ≤ d) (C : AC0Dag n),
        C.WellFormed → C.size ≤ S → C.depth ≤ d →
        let s := Nat.log 2 S + 1
        let p : ℚ := 1 / (192 * (192 * (s : ℚ)) ^ (d - 1))
        @restrProb n p (fun ρ => ¬ HasDTDepth C.eval ρ t) (fun _ => Classical.propDecidable _) ≤
          (d : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ (d - 1)))) ∧
    -- Pillar 2: Optimal Correlation Bound, Depth-2 DNF/CNF, Size LB, & Matching Upper Bounds
    ((∀ {n d S : Nat}, 2 ≤ d → 2 ≤ S →
        ∀ C : AC0Dag n, C.WellFormed → C.size ≤ S → C.depth ≤ d →
          |corr C.eval parityFn| ≤
            ((d + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ (hastad14Exp n d S)) ∧
     (∀ {n d S : Nat}, 2 ≤ d → 2 ≤ S →
        1536 * (d + 1) * (1536 * (Nat.log 2 S + 1)) ^ (d - 1) ≤ n →
        ∀ C : AC0Dag n, C.WellFormed → C.size ≤ S → C.depth ≤ d →
          |corr C.eval parityFn| ≤
            (1 / 2 : ℚ) ^ (n / (1536 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1)))) ∧
     (∀ {n S : Nat}, 1 ≤ S → ∀ F : DNF n, F.length ≤ S →
        |corr (DNF.eval F) parityFn| ≤
          3 * (1 / 2 : ℚ) ^ (n / (1179648 * (Nat.log 2 (S + 1) + 1)))) ∧
     (∀ {n S : Nat}, 1 ≤ S → ∀ F : CNF n, F.length ≤ S →
        |corr (CNF.eval F) parityFn| ≤
          3 * (1 / 2 : ℚ) ^ (n / (1179648 * (Nat.log 2 (S + 1) + 1)))) ∧
     (∀ {n d S : Nat}, 2 ≤ d → 2 ≤ S →
        ∀ C : AC0Dag n, C.WellFormed → C.size ≤ S → C.depth ≤ d →
          (∀ x, C.eval x = parityFn x) →
          n < 768 * (d + 2) * (1536 * (Nat.log 2 S + 1)) ^ (d - 1) ∧
          (∀ L : Nat, 768 * (d + 2) * (1536 * (L + 1)) ^ (d - 1) ≤ n → 2 ^ (L + 1) ≤ S)) ∧
     (∀ {n d b : Nat}, 1 ≤ n → 2 ≤ d → 2 ≤ b →
        (n ≤ b ^ (d - 1) →
          ∃ C : AC0Dag n, C.WellFormed ∧ C.depth ≤ d ∧
            C.size ≤ 2 * b ^ (d - 2) * 2 ^ b + 1 ∧ ∀ x, C.eval x = parityFn x) ∧
        (let m := b ^ (d - 1)
         let r := (n + m - 1) / m
         ∃ C : AC0Dag n, C.WellFormed ∧ C.depth ≤ d ∧
           C.size ≤ 2 * r * b ^ (d - 2) * 2 ^ b + 1 ∧
           |corr C.eval parityFn| = (1 / 2 : ℚ) ^ (r - 1)))) ∧
    -- Pillar 3: Live AC0ParityLowerBound & TC⁰ Frontier Bridges
    ((∀ {n d S : Nat}, 2 ≤ d → 1 ≤ S →
        ∀ C : AC0ParityLowerBound.AC0Circuit, C.WellFormed → C.varCount = n →
          IsMod3Free C → C.gates.length ≤ S → C.depth ≤ d →
          |corr (fun x : Fin n → Bool => C.eval (List.ofFn x))
                (fun x : Fin n → Bool => AC0ParityLowerBound.parityWord (List.ofFn x))| ≤
            ((d + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ (hastad14Exp n d (2 * S))) ∧
     (∀ (d A k : Nat) (C : Nat → AC0ParityLowerBound.AC0Circuit),
        (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
        ¬ (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n,
          (C n).eval x = AC0ParityLowerBound.parityWord x)) ∧
     ThresholdAndNaturalProofsFrontier.InTC0 AC0ParityLowerBound.parityWord ∧
     (∀ (n W : Nat) (C : ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit (2 * n)),
        (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, ∀ y ∈ ConstructiveKarpLipton.wordsOfLen n,
          C.eval (x ++ y) = ThresholdAndNaturalProofsFrontier.ip2 x y) →
        2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧
        2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
     (∀ m : Nat,
        (ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit m).WellFormed ∧
        (ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit m).varCount = m ∧
        (ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit m).depth ≤ 3 ∧
        (ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit m).gates.length ≤ 2 * m + 2 ∧
        (ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit m).maxAbsWeight ≤ 1 ∧
        ∀ z : AC0ParityLowerBound.Word, z.length = m →
          (ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit m).eval z =
            ThresholdAndNaturalProofsFrontier.ip2Word z)) ∧
    -- Pillar 4: PHP/AC⁰-Frege Multi-Switching & Razborov–Rudich Natural-Proofs Barrier
    ((∀ (n ℓ s t : Nat), 1 ≤ s → s ≤ ℓ → ℓ ≤ n →
        ∀ F : List (AC0FregePHPSwitching.PMatch n), (∀ C ∈ F, C.size ≤ t) →
          ((AC0FregePHPSwitching.allMatchings n ℓ).filter fun ρ =>
            decide (2 * s ≤ (AC0FregePHPSwitching.canonPHPTree F ρ).height)).length *
              (n - ℓ + 1) ^ s ≤
            (AC0FregePHPSwitching.allMatchings n ℓ).length *
              (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s) ∧
     (∀ (d n s : Nat), 2 ≤ s → (64 * s) ^ (5 ^ (d + 1)) ≤ n →
        ∀ π : ParisWilkieAC0FregeIndependence.AC0FregeRefutation (PigeonholeTreeResolution.phpCNF n) d,
          π.symbolSize < 2 ^ (s - 1) → False) ∧
     (∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
        NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : NaturalProofsBarrier.TruthTableProperty,
          ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
             NaturalProofsBarrier.LargeDensity P invDenom ∧
             NaturalProofsBarrier.UsefulAgainstBitSize P S))) :=
  ⟨⟨fun {_ _} hk {_} hℱ s b {_} hp0 hp_le => hastad14_multi_switching_lemma hk hℱ s b hp0 hp_le,
    fun hd C hwf hsz hdep => hastad14_depth_d_collapse hd C hwf hsz hdep⟩,
   ⟨fun hd hS C hwf hsz hdep => hastad14_ac0_parity_correlation_bound hd hS C hwf hsz hdep,
    fun hd hS hn C hwf hsz hdep => hastad14_ac0_parity_correlation_exp_bound hd hS hn C hwf hsz hdep,
    fun hS F hF => hastad14_depth2_dnf_parity_corr hS F hF,
    fun hS F hF => hastad14_depth2_cnf_parity_corr hS F hF,
    fun hd hS C hwf hsz hdep hex => hastad14_ac0_parity_size_lb hd hS C hwf hsz hdep hex,
    fun hn hd hb => parity_ac0_matching_upper_bound hn hd hb⟩,
   ⟨fun hd hS C hwf hvc hnm hsz hdep =>
      hastad14_on_live_ac0Circuit hd hS C hwf hvc hnm hsz hdep,
    fun d A k C hwf hvc hd hsz => AC0ParityLowerBound.parity_not_in_AC0 d A k C hwf hvc hd hsz,
    ThresholdAndNaturalProofsFrontier.parity_in_TC0,
    fun n W C hW hcomp =>
      ThresholdAndNaturalProofsFrontier.ip2_depth2_tc0_exp_lower_bound n W C hW hcomp,
    fun m => ThresholdAndNaturalProofsFrontier.ip2_in_TC0_depth3 m⟩,
   ⟨fun n ℓ s t hs hsℓ hℓn F hF => AC0FregePHPSwitching.php_switching_lemma n ℓ s t hs hsℓ hℓn F hF,
    fun _ _ _ hs hn π hsmall =>
      AC0FregeMultiSwitchingCore.ac0Frege_php_keval_contradiction hs hn π hsmall,
    fun F hSec P => NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P⟩⟩

end PNP.ParityCorrelationHastad14Atlas
