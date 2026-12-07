/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneKWAndRazborovBarrier
import PNP.TreeCPDensityCore
import PNP.TreeCPVsDAGCP

/-!
# Monotone `NC` Hierarchy Core, DAG Depth Unfolding, & Pyramid Generation `PyrGen`

This module lays the circuit-complexity and monotone-generation foundations for the
Raz–McKenzie (*FOCS 1997*, pp. 234–243; *Combinatorica* 19(3):403–435, 1999) separation
of the monotone `NC` hierarchy:

1. **Exact DAG Depth for `MonotoneCircuit` & Formula/KW Extraction:**
   Defines longest-path DAG depth `circuitDepth` for `MonotoneCircuit n`, constructs
   a topological unfolding `circuitToMonoFormula` preserving exact Boolean semantics and
   `depth ≤ circuitDepth C`, and compiles any well-formed `MonotoneCircuit` into a
   deterministic Karchmer–Wigderson protocol `KWProtocol n` of depth `≤ circuitDepth C`
   (`monotoneCircuit_to_kwProtocol`). Also provides a composable `MonoBuilder` with
   balanced binary-tree `balancedOr` / `balancedAnd` reductions of logarithmic depth.

2. **Monotone Complexity Classes (`mNC^i`, `mNC`, `mNL`, `mP`):**
   Formalizes monotone Boolean function families (`BoolFamily`, `IsMonotoneFamily`),
   `InMonotoneNCLevel i`, `InMonotoneNC`, `InMonotoneP`, and monotone branching programs
   `MonoBP` (`InMonotoneNL`), proving `mNC^i ⊆ mNC^j` (`i ≤ j`), `mNC^i ⊆ mP`, and
   Savitch's recursive-doubling simulation `InMonotoneNL F → InMonotoneNCLevel 2 F`
   (`inMonotoneNL_subset_mNC2`).

3. **Lifted Pyramid Generation Function `PyrGen(h, m)` & `O(h · log m)` Upper Bound:**
   Defines the monotone Boolean function `pyrGenEval h m` on `pyrGenVars h m` variables
   (parameterized by height `h ≥ 1` and alphabet size `m ≥ 1`), builds an explicit
   polynomial-size `MonotoneCircuit` of size `O(tri h · m^3)` and depth `O(h · log m)`
   (`pyrGenCircuit_spec`), and defines the Alice/Bob encodings `pyrGenAliceInput` and
   `pyrGenBobInput` bridging `KW_m(pyrGenEval h m)` to falsified-clause search in
   `pebIndCNF h m` (`pyrGen_kw_reduction`).

Prior-art attribution: extends `PNP.MonotoneKWAndRazborovBarrier` and
`PNP.TreeCPDensityCore`, following Raz & McKenzie (*FOCS* 1997; *Combinatorica*
19(3):403–435, 1999) and Göös–Pitassi–Watson (*FOCS* 2015; *SICOMP* 2018);
`cslib-frontier` (`Computability/Pebbling/Pyramid.lean`,
`Computability/Communication/Lifting/*`) independently formalizes pyramid pebbling
and query-to-communication lifting primitives.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MonotoneNCHierarchyCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP (indCombXY indEncA indEncB)

/-! ## Section 1: `MonotoneCircuit` DAG Depth, Formula Unfolding, & `KW` Extraction -/

/-- Depth of a `MonoWire` relative to a prefix list of gate depths (`const`/`var` have depth `0`). -/
def wireDepth {n : Nat} (depths : List Nat) : MonoWire n → Nat
  | .const _ => 0
  | .var _ => 0
  | .gate idx => depths.getD idx 0

/-- Depth of a `MonoGate` relative to previously computed gate depths. -/
def gateDepth {n : Nat} (depths : List Nat) : MonoGate n → Nat
  | .and l r => max (wireDepth depths l) (wireDepth depths r) + 1
  | .or l r => max (wireDepth depths l) (wireDepth depths r) + 1

/-- Sequentially compute the DAG depth of every gate in a `List (MonoGate n)`. -/
def evalMonoGateDepths {n : Nat} (gs : List (MonoGate n)) (acc : List Nat) : List Nat :=
  gs.foldl (fun ds g => ds ++ [gateDepth ds g]) acc

/-- Longest-path DAG depth of a `MonotoneCircuit n`. -/
def circuitDepth {n : Nat} (C : MonotoneCircuit n) : Nat :=
  wireDepth (evalMonoGateDepths C.gates []) C.output

/-- Appending gate lists distributes over `evalMonoGateDepths`. -/
theorem evalMonoGateDepths_append {n : Nat} (gs₁ gs₂ : List (MonoGate n)) (acc : List Nat) :
    evalMonoGateDepths (gs₁ ++ gs₂) acc =
      evalMonoGateDepths gs₂ (evalMonoGateDepths gs₁ acc) :=
  List.foldl_append

/-- Length of `evalMonoGateDepths gs acc` equals `acc.length + gs.length`. -/
theorem evalMonoGateDepths_length {n : Nat} (gs : List (MonoGate n)) (acc : List Nat) :
    (evalMonoGateDepths gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      simp only [evalMonoGateDepths, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Prefix entries `i < acc.length` are preserved by `evalMonoGateDepths`. -/
theorem evalMonoGateDepths_getElem?_prefix {n : Nat} (gs : List (MonoGate n))
    (acc : List Nat) (i : Nat) (hi : i < acc.length) :
    let res := evalMonoGateDepths gs acc
    res[i]? = acc[i]? := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (acc ++ [gateDepth acc g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [evalMonoGateDepths, List.foldl_cons] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

/-- Any `MonoWire` valid for `gs₁.length` has identical depth before and after appending `gs₂`. -/
theorem wireDepth_append {n : Nat} (gs₁ gs₂ : List (MonoGate n))
    {w : MonoWire n} (hw : w.valid gs₁.length = true) :
    wireDepth (evalMonoGateDepths (gs₁ ++ gs₂) []) w =
      wireDepth (evalMonoGateDepths gs₁ []) w := by
  rw [evalMonoGateDepths_append]
  rcases w with _ | _ | idx
  · rfl
  · rfl
  · have hidx : idx < (evalMonoGateDepths gs₁ []).length := by
      rw [evalMonoGateDepths_length, List.length_nil, Nat.zero_add]
      exact of_decide_eq_true hw
    simp only [wireDepth, List.getD_eq_getElem?_getD]
    rw [evalMonoGateDepths_getElem?_prefix gs₂ (evalMonoGateDepths gs₁ []) idx hidx]

/-- Reading index `gs.length` after evaluating depths of `gs ++ [g]` yields `gateDepth`. -/
theorem evalMonoGateDepths_snoc_getD {n : Nat} (gs : List (MonoGate n)) (g : MonoGate n) :
    (evalMonoGateDepths (gs ++ [g]) []).getD gs.length 0 =
      gateDepth (evalMonoGateDepths gs []) g := by
  rw [evalMonoGateDepths_append]
  have hs : evalMonoGateDepths [g] (evalMonoGateDepths gs []) =
      evalMonoGateDepths gs [] ++ [gateDepth (evalMonoGateDepths gs []) g] := rfl
  rw [hs]
  have hlen : (evalMonoGateDepths gs []).length = gs.length := by
    rw [evalMonoGateDepths_length, List.length_nil, Nat.zero_add]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Exact depth computed at gate `i < gs.length` inside `evalMonoGateDepths gs []`. -/
private theorem evalMonoGateDepths_getD_eq {n : Nat} (gs : List (MonoGate n)) :
    ∀ (i : Nat) (hi : i < gs.length),
      (evalMonoGateDepths gs []).getD i 0 =
        gateDepth (evalMonoGateDepths (gs.take i) []) gs[i] := by
  intro i hi
  have hsplit : gs = gs.take i ++ gs[i] :: gs.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i gs]
    rw [List.drop_eq_getElem_cons hi]
  have htake_len : (gs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have h1 : evalMonoGateDepths gs [] =
      evalMonoGateDepths (gs.drop (i + 1))
        (evalMonoGateDepths (gs.take i ++ [gs[i]]) []) := by
    conv_lhs =>
      rw [hsplit, show gs.take i ++ gs[i] :: gs.drop (i + 1) =
        (gs.take i ++ [gs[i]]) ++ gs.drop (i + 1) from by simp [List.append_assoc]]
    exact evalMonoGateDepths_append _ _ _
  have hlen_pre : i < (evalMonoGateDepths (gs.take i ++ [gs[i]]) []).length := by
    rw [evalMonoGateDepths_length, List.length_nil, Nat.zero_add, List.length_append,
      List.length_singleton, htake_len]
    exact Nat.lt_succ_self i
  rw [h1, List.getD_eq_getElem?_getD, evalMonoGateDepths_getElem?_prefix _ _ i hlen_pre,
    ← List.getD_eq_getElem?_getD]
  have hsnoc := evalMonoGateDepths_snoc_getD (gs.take i) gs[i]
  rwa [htake_len] at hsnoc

/-- Exact Boolean value at gate `i < gs.length` inside `evalMonoGates z gs []`. -/
private theorem evalMonoGates_getD_eq {n : Nat} (z : Assignment n) (gs : List (MonoGate n)) :
    ∀ (i : Nat) (hi : i < gs.length),
      (evalMonoGates z gs []).getD i false =
        gs[i].eval z (evalMonoGates z (gs.take i) []) := by
  intro i hi
  have hsplit : gs = gs.take i ++ gs[i] :: gs.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i gs]
    rw [List.drop_eq_getElem_cons hi]
  have htake_len : (gs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have h1 : evalMonoGates z gs [] =
      evalMonoGates z (gs.drop (i + 1))
        (evalMonoGates z (gs.take i ++ [gs[i]]) []) := by
    conv_lhs =>
      rw [hsplit, show gs.take i ++ gs[i] :: gs.drop (i + 1) =
        (gs.take i ++ [gs[i]]) ++ gs.drop (i + 1) from by simp [List.append_assoc]]
    exact evalMonoGates_append z _ _ []
  have hlen_pre : i < (evalMonoGates z (gs.take i ++ [gs[i]]) []).length := by
    rw [evalMonoGates_length, List.length_nil, Nat.zero_add, List.length_append,
      List.length_singleton, htake_len]
    exact Nat.lt_succ_self i
  rw [h1, List.getD_eq_getElem?_getD, evalMonoGates_getElem?_prefix z _ _ i hlen_pre,
    ← List.getD_eq_getElem?_getD]
  have hsnoc := evalMonoGates_snoc_getD z (gs.take i) gs[i]
  rwa [htake_len] at hsnoc

/-- Unfold a single `MonoWire` at index `i` using recursive callback `f`. -/
private def unfoldWireWith {n : Nat} (i : Nat)
    (f : (j : Nat) → j < i → MonoFormula n)
    (w : MonoWire n) (hw : w.valid i = true) : MonoFormula n :=
  match w with
  | .const b => .const b
  | .var v => .var v
  | .gate j => f j (of_decide_eq_true hw)

/-- Unfold gate `i < gs.length` of an acyclic gate list into an equivalent `MonoFormula n`. -/
private def unfoldMonoGateAux {n : Nat} (gs : List (MonoGate n))
    (hWF : ∀ (k : Nat) (hk : k < gs.length), gs[k].valid k = true) :
    (i : Nat) → i < gs.length → MonoFormula n
  | i, hi =>
      let recF : (j : Nat) → j < i → MonoFormula n := fun j hj =>
        unfoldMonoGateAux gs hWF j (Nat.lt_trans hj hi)
      match hg : gs[i] with
      | .and l r =>
          have hval : (MonoGate.and l r).valid i = true := by rw [← hg]; exact hWF i hi
          have hl : l.valid i = true := (Bool.and_eq_true_iff.mp hval).1
          have hr : r.valid i = true := (Bool.and_eq_true_iff.mp hval).2
          .and (unfoldWireWith i recF l hl) (unfoldWireWith i recF r hr)
      | .or l r =>
          have hval : (MonoGate.or l r).valid i = true := by rw [← hg]; exact hWF i hi
          have hl : l.valid i = true := (Bool.and_eq_true_iff.mp hval).1
          have hr : r.valid i = true := (Bool.and_eq_true_iff.mp hval).2
          .or (unfoldWireWith i recF l hl) (unfoldWireWith i recF r hr)
termination_by i _ => i

private theorem unfoldMonoGateAux_and {n : Nat} (gs : List (MonoGate n))
    (hWF : ∀ (k : Nat) (hk : k < gs.length), gs[k].valid k = true)
    (i : Nat) (hi : i < gs.length) (l r : MonoWire n) (hg : gs[i] = .and l r)
    (hl : l.valid i = true) (hr : r.valid i = true) :
    unfoldMonoGateAux gs hWF i hi =
      .and
        (unfoldWireWith i (fun j hj => unfoldMonoGateAux gs hWF j (Nat.lt_trans hj hi)) l hl)
        (unfoldWireWith i (fun j hj => unfoldMonoGateAux gs hWF j (Nat.lt_trans hj hi)) r hr) := by
  conv_lhs => rw [unfoldMonoGateAux]
  split <;> rename_i heq
  · rw [hg] at heq; cases heq; rfl
  · rw [hg] at heq; cases heq

private theorem unfoldMonoGateAux_or {n : Nat} (gs : List (MonoGate n))
    (hWF : ∀ (k : Nat) (hk : k < gs.length), gs[k].valid k = true)
    (i : Nat) (hi : i < gs.length) (l r : MonoWire n) (hg : gs[i] = .or l r)
    (hl : l.valid i = true) (hr : r.valid i = true) :
    unfoldMonoGateAux gs hWF i hi =
      .or
        (unfoldWireWith i (fun j hj => unfoldMonoGateAux gs hWF j (Nat.lt_trans hj hi)) l hl)
        (unfoldWireWith i (fun j hj => unfoldMonoGateAux gs hWF j (Nat.lt_trans hj hi)) r hr) := by
  conv_lhs => rw [unfoldMonoGateAux]
  split <;> rename_i heq
  · rw [hg] at heq; cases heq
  · rw [hg] at heq; cases heq; rfl

/-- Unfold a `MonoWire n` valid at bound `bound ≤ gs.length` into a `MonoFormula n`. -/
private def unfoldMonoWire {n : Nat} (gs : List (MonoGate n))
    (hWF : ∀ (k : Nat) (hk : k < gs.length), gs[k].valid k = true)
    (bound : Nat) (hbound : bound ≤ gs.length)
    (w : MonoWire n) (hw : w.valid bound = true) : MonoFormula n :=
  match w with
  | .const b => .const b
  | .var v => .var v
  | .gate j =>
      have hj : j < gs.length := Nat.lt_of_lt_of_le (of_decide_eq_true hw) hbound
      unfoldMonoGateAux gs hWF j hj

/-- Unfold a well-formed `MonotoneCircuit n` into an equivalent `MonoFormula n`. -/
def circuitToMonoFormula {n : Nat} (C : MonotoneCircuit n)
    (hWF : C.WellFormed) : MonoFormula n :=
  unfoldMonoWire C.gates hWF.2 C.gates.length (Nat.le_refl _) C.output hWF.1

private theorem unfoldMonoGateAux_spec {n : Nat} (gs : List (MonoGate n))
    (hWF : ∀ (k : Nat) (hk : k < gs.length), gs[k].valid k = true) :
    ∀ (i : Nat) (hi : i < gs.length),
      (∀ z : Assignment n,
        (unfoldMonoGateAux gs hWF i hi).eval z = (evalMonoGates z gs []).getD i false) ∧
      (unfoldMonoGateAux gs hWF i hi).depth ≤ (evalMonoGateDepths gs []).getD i 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi
      have unfoldWire_spec : ∀ (w : MonoWire n) (hw : w.valid i = true),
          let φ := unfoldWireWith i (fun j hj => unfoldMonoGateAux gs hWF j (Nat.lt_trans hj hi)) w hw
          (∀ z : Assignment n, φ.eval z = w.eval z (evalMonoGates z (gs.take i) [])) ∧
          φ.depth ≤ wireDepth (evalMonoGateDepths (gs.take i) []) w := by
        intro w hw
        cases w with
        | const b => exact ⟨fun _ => rfl, Nat.le_refl 0⟩
        | var v => exact ⟨fun _ => rfl, Nat.le_refl 0⟩
        | gate j =>
            have hj : j < i := of_decide_eq_true hw
            have hrec := ih j hj (Nat.lt_trans hj hi)
            have htake_len : (gs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
            have hsplit : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
            have hjw : (MonoWire.gate j : MonoWire n).valid (gs.take i).length = true := by
              rw [htake_len]; exact hw
            refine ⟨fun z => ?_, ?_⟩
            · dsimp only [unfoldWireWith]
              rw [hrec.1 z]
              change (MonoWire.gate j : MonoWire n).eval z (evalMonoGates z gs []) =
                (MonoWire.gate j : MonoWire n).eval z (evalMonoGates z (gs.take i) [])
              conv_lhs => rw [hsplit]
              exact MonoWire.eval_append z (gs.take i) (gs.drop i) hjw
            · dsimp only [unfoldWireWith]
              refine Nat.le_trans hrec.2 ?_
              change wireDepth (evalMonoGateDepths gs []) (@MonoWire.gate n j) ≤
                wireDepth (evalMonoGateDepths (gs.take i) []) (@MonoWire.gate n j)
              conv_lhs => rw [hsplit]
              exact Nat.le_of_eq (wireDepth_append (gs.take i) (gs.drop i) hjw)
      have heval_i := evalMonoGates_getD_eq (n := n)
      have hdep_i := evalMonoGateDepths_getD_eq gs i hi
      rw [hdep_i]
      cases hg : gs[i] with
      | and l r =>
          have hval : (MonoGate.and l r).valid i = true := by rw [← hg]; exact hWF i hi
          have hl := (Bool.and_eq_true_iff.mp hval).1
          have hr := (Bool.and_eq_true_iff.mp hval).2
          have hsl := unfoldWire_spec l hl
          have hsr := unfoldWire_spec r hr
          rw [unfoldMonoGateAux_and gs hWF i hi l r hg hl hr]
          refine ⟨fun z => ?_, ?_⟩
          · rw [heval_i z gs i hi, hg]
            dsimp only [MonoFormula.eval, MonoGate.eval]
            rw [hsl.1 z, hsr.1 z]
          · dsimp only [MonoFormula.depth, gateDepth]
            exact Nat.succ_le_succ (Nat.max_le.mpr
              ⟨Nat.le_trans hsl.2 (Nat.le_max_left _ _),
               Nat.le_trans hsr.2 (Nat.le_max_right _ _)⟩)
      | or l r =>
          have hval : (MonoGate.or l r).valid i = true := by rw [← hg]; exact hWF i hi
          have hl := (Bool.and_eq_true_iff.mp hval).1
          have hr := (Bool.and_eq_true_iff.mp hval).2
          have hsl := unfoldWire_spec l hl
          have hsr := unfoldWire_spec r hr
          rw [unfoldMonoGateAux_or gs hWF i hi l r hg hl hr]
          refine ⟨fun z => ?_, ?_⟩
          · rw [heval_i z gs i hi, hg]
            dsimp only [MonoFormula.eval, MonoGate.eval]
            rw [hsl.1 z, hsr.1 z]
          · dsimp only [MonoFormula.depth, gateDepth]
            exact Nat.succ_le_succ (Nat.max_le.mpr
              ⟨Nat.le_trans hsl.2 (Nat.le_max_left _ _),
               Nat.le_trans hsr.2 (Nat.le_max_right _ _)⟩)

private theorem unfoldMonoWire_spec {n : Nat} (gs : List (MonoGate n))
    (hWF : ∀ (k : Nat) (hk : k < gs.length), gs[k].valid k = true)
    (bound : Nat) (hbound : bound ≤ gs.length)
    (w : MonoWire n) (hw : w.valid bound = true) :
    (∀ z : Assignment n,
      (unfoldMonoWire gs hWF bound hbound w hw).eval z = w.eval z (evalMonoGates z gs [])) ∧
    (unfoldMonoWire gs hWF bound hbound w hw).depth ≤ wireDepth (evalMonoGateDepths gs []) w := by
  cases w with
  | const b => exact ⟨fun _ => rfl, Nat.le_refl 0⟩
  | var v => exact ⟨fun _ => rfl, Nat.le_refl 0⟩
  | gate j =>
      have hj : j < gs.length := Nat.lt_of_lt_of_le (of_decide_eq_true hw) hbound
      exact unfoldMonoGateAux_spec gs hWF j hj

/-- Unfolding a well-formed `MonotoneCircuit n` preserves Boolean semantics on every input. -/
theorem circuitToMonoFormula_eval {n : Nat} (C : MonotoneCircuit n)
    (hWF : C.WellFormed) (z : Assignment n) :
    (circuitToMonoFormula C hWF).eval z = C.eval z :=
  (unfoldMonoWire_spec C.gates hWF.2 C.gates.length (Nat.le_refl _) C.output hWF.1).1 z

/-- Unfolding a well-formed `MonotoneCircuit n` preserves DAG depth (`depth ≤ circuitDepth C`). -/
theorem circuitToMonoFormula_depth_le {n : Nat} (C : MonotoneCircuit n)
    (hWF : C.WellFormed) :
    (circuitToMonoFormula C hWF).depth ≤ circuitDepth C :=
  (unfoldMonoWire_spec C.gates hWF.2 C.gates.length (Nat.le_refl _) C.output hWF.1).2

/-- Every well-formed `MonotoneCircuit n` (`0 < n`) yields a deterministic monotone
Karchmer–Wigderson protocol `KWProtocol n` of depth at most `circuitDepth C`. -/
theorem monotoneCircuit_to_kwProtocol {n : Nat} (hn : 0 < n) (C : MonotoneCircuit n)
    (hWF : C.WellFormed) :
    ∃ π : KWProtocol n, π.depth ≤ circuitDepth C ∧ π.SolvesMonoKW C.eval := by
  let φ := circuitToMonoFormula C hWF
  exact (kw_monotone_depth_iff hn C.eval (circuitDepth C)).mpr
    ⟨φ, circuitToMonoFormula_depth_le C hWF, fun z => circuitToMonoFormula_eval C hWF z⟩

/-! ### Composable `MonoBuilder` & Balanced Tree Reductions -/

/-- Monotone circuit builder tracking a topologically well-formed `MonoGate` list. -/
structure MonoBuilder (n : Nat) where
  gates : List (MonoGate n)
  wf : ∀ (i : Nat) (hi : i < gates.length), gates[i].valid i = true

/-- Empty `MonoBuilder` with `0` gates. -/
def MonoBuilder.empty (n : Nat) : MonoBuilder n where
  gates := []
  wf _ hi := by cases hi

/-- Emit a single `MonoGate` into a `MonoBuilder`, returning the updated builder and output wire. -/
def MonoBuilder.emit {n : Nat} (b : MonoBuilder n) (g : MonoGate n)
    (hg : g.valid b.gates.length = true) : MonoBuilder n × MonoWire n :=
  let gates' := b.gates ++ [g]
  have hwf' : ∀ (i : Nat) (hi : i < gates'.length), gates'[i].valid i = true := by
    intro i hi
    simp only [gates', List.length_append, List.length_singleton] at hi
    by_cases hlt : i < b.gates.length
    · simp only [gates', List.getElem_append_left hlt]
      exact b.wf i hlt
    · have heq : i = b.gates.length := by omega
      subst heq
      simp only [gates', List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
      exact hg
  (⟨gates', hwf'⟩, .gate b.gates.length)

/-- Package a `MonoBuilder` with an output wire into a `MonotoneCircuit n`. -/
def MonoBuilder.toCircuit {n : Nat} (b : MonoBuilder n) (out : MonoWire n) :
    MonotoneCircuit n :=
  { gates := b.gates, output := out }

/-- Well-formedness of `(b.toCircuit out)` whenever `out.valid b.gates.length = true`. -/
theorem MonoBuilder.toCircuit_wellFormed {n : Nat} (b : MonoBuilder n) (out : MonoWire n)
    (hout : out.valid b.gates.length = true) : (b.toCircuit out).WellFormed :=
  ⟨hout, b.wf⟩

/-- Spec of `MonoBuilder.emit`: appends `1` gate, preserves earlier wire values/depths, and computes
`g.eval` / `gateDepth`. -/
theorem MonoBuilder.emit_spec {n : Nat} (b : MonoBuilder n) (g : MonoGate n)
    (hg : g.valid b.gates.length = true) :
    let res := b.emit g hg
    res.1.gates.length = b.gates.length + 1 ∧
    res.2.valid res.1.gates.length = true ∧
    (∀ (z : Assignment n) (w : MonoWire n), w.valid b.gates.length = true →
      w.eval z (evalMonoGates z res.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
    (∀ (w : MonoWire n), w.valid b.gates.length = true →
      wireDepth (evalMonoGateDepths res.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
    (∀ z : Assignment n,
      res.2.eval z (evalMonoGates z res.1.gates []) = g.eval z (evalMonoGates z b.gates [])) ∧
    (wireDepth (evalMonoGateDepths res.1.gates []) res.2 = gateDepth (evalMonoGateDepths b.gates []) g) := by
  dsimp only [MonoBuilder.emit]
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [MonoWire.valid, List.length_append, List.length_singleton]
    exact decide_eq_true (Nat.lt_succ_self _)
  · intro z w hw; exact MonoWire.eval_append z b.gates [g] hw
  · intro w hw; exact wireDepth_append b.gates [g] hw
  · intro z; exact evalMonoGates_snoc_getD z b.gates g
  · exact evalMonoGateDepths_snoc_getD b.gates g

/-- Binary gate constructor parameterized by `isAnd : Bool`. -/
private def mkBinGate {n : Nat} (isAnd : Bool) (l r : MonoWire n) : MonoGate n :=
  if isAnd then .and l r else .or l r

private theorem mkBinGate_valid {n : Nat} (isAnd : Bool) {l r : MonoWire n} {bound : Nat}
    (hl : l.valid bound = true) (hr : r.valid bound = true) :
    (mkBinGate isAnd l r).valid bound = true := by
  cases isAnd <;> simp [mkBinGate, MonoGate.valid, hl, hr]

private theorem mkBinGate_eval {n : Nat} (isAnd : Bool) (l r : MonoWire n)
    (z : Assignment n) (vals : List Bool) :
    (mkBinGate isAnd l r).eval z vals =
      if isAnd then l.eval z vals && r.eval z vals
      else l.eval z vals || r.eval z vals := by
  cases isAnd <;> rfl

private theorem mkBinGate_depth {n : Nat} (isAnd : Bool) (l r : MonoWire n) (ds : List Nat) :
    gateDepth ds (mkBinGate isAnd l r) = max (wireDepth ds l) (wireDepth ds r) + 1 := by
  cases isAnd <;> rfl

/-- Aggregate Boolean semantics of a wire list (`all` when `isAnd`, `any` when `!isAnd`). -/
private def foldWireBool {n : Nat} (isAnd : Bool) (z : Assignment n) (vals : List Bool)
    (ws : List (MonoWire n)) : Bool :=
  if isAnd then ws.all (fun w => w.eval z vals) else ws.any (fun w => w.eval z vals)

/-- Pairwise reduction pass for `balancedFold`: combines adjacent pairs in `1` depth layer,
halving list length for both `OR` (`isAnd = false`) and `AND` (`isAnd = true`). -/
private def pairFoldPass {n : Nat} (isAnd : Bool) :
    (b : MonoBuilder n) → (ws : List (MonoWire n)) →
    (∀ w ∈ ws, w.valid b.gates.length = true) →
    { p : MonoBuilder n × List (MonoWire n) //
      (∀ w ∈ p.2, w.valid p.1.gates.length = true) ∧
      p.2.length ≤ (ws.length + 1) / 2 ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + ws.length / 2 ∧
      (∀ (w : MonoWire n), w.valid b.gates.length = true →
        (∀ z : Assignment n,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ z : Assignment n,
        foldWireBool isAnd z (evalMonoGates z p.1.gates []) p.2 =
          foldWireBool isAnd z (evalMonoGates z b.gates []) ws) ∧
      ∀ (D : Nat), (∀ w ∈ ws, wireDepth (evalMonoGateDepths b.gates []) w ≤ D) →
        ∀ w ∈ p.2, wireDepth (evalMonoGateDepths p.1.gates []) w ≤ D + 1 }
  | b, [], _ => by
      refine ⟨(b, []), ?_, by simp, Nat.le_refl _, by simp,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, ?_⟩
      · intro _ h; cases h
      · intro _ _ _ h; cases h
  | b, [w], hw => by
      refine ⟨(b, [w]), ?_, by simp, Nat.le_refl _, by simp,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, ?_⟩
      · intro u hu
        rcases List.mem_singleton.mp hu with rfl
        exact hw u List.mem_cons_self
      · intro D hD u hu
        rcases List.mem_singleton.mp hu with rfl
        exact Nat.le_trans (hD u List.mem_cons_self) (Nat.le_succ D)
  | b, w₁ :: w₂ :: rest, hw => by
      have hw₁ : w₁.valid b.gates.length = true := hw w₁ List.mem_cons_self
      have hw₂ : w₂.valid b.gates.length = true := hw w₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      let g := mkBinGate isAnd w₁ w₂
      have hg : g.valid b.gates.length = true := mkBinGate_valid isAnd hw₁ hw₂
      let e := b.emit g hg
      have he := b.emit_spec g hg
      have he_len : e.1.gates.length = b.gates.length + 1 := he.1
      have hlen1 : b.gates.length ≤ e.1.gates.length := by rw [he_len]; exact Nat.le_succ _
      have hrest : ∀ u ∈ rest, u.valid e.1.gates.length = true := fun u hu =>
        MonoWire.valid_mono hlen1 (hw u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
      obtain ⟨⟨b2, ws2⟩, hws2_val, hws2_len, hmono2, hsz2, hpres2, hev2, hdep2⟩ :=
        pairFoldPass isAnd e.1 rest hrest
      refine ⟨(b2, e.2 :: ws2), ?_, ?_, Nat.le_trans hlen1 hmono2, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact MonoWire.valid_mono hmono2 he.2.1
        · exact hws2_val u hu'
      · simp only [List.length_cons] at hws2_len ⊢; omega
      · simp only [List.length_cons] at hsz2 ⊢; omega
      · intro w hwb
        have hwe : w.valid e.1.gates.length = true := MonoWire.valid_mono hlen1 hwb
        exact ⟨fun z => ((hpres2 w hwe).1 z).trans (he.2.2.1 z w hwb),
          (hpres2 w hwe).2.trans (he.2.2.2.1 w hwb)⟩
      · intro z
        have he2_eq : e.2.eval z (evalMonoGates z b2.gates []) =
            g.eval z (evalMonoGates z b.gates []) := by
          rw [(hpres2 e.2 he.2.1).1 z, he.2.2.2.2.1 z]
        have hrest_eq : foldWireBool isAnd z (evalMonoGates z e.1.gates []) rest =
            foldWireBool isAnd z (evalMonoGates z b.gates []) rest := by
          have hall_eq : ∀ u ∈ rest,
              u.eval z (evalMonoGates z e.1.gates []) = u.eval z (evalMonoGates z b.gates []) :=
            fun u hu => he.2.2.1 z u
              (hw u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
          cases isAnd
          · dsimp only [foldWireBool]; simp only [Bool.false_eq_true, ↓reduceIte]
            clear * - hall_eq
            induction rest with
            | nil => rfl
            | cons u us ih =>
                simp only [List.any_cons, hall_eq u List.mem_cons_self,
                  ih (fun v hv => hall_eq v (List.mem_cons_of_mem _ hv))]
          · dsimp only [foldWireBool]; simp only [↓reduceIte]
            clear * - hall_eq
            induction rest with
            | nil => rfl
            | cons u us ih =>
                simp only [List.all_cons, hall_eq u List.mem_cons_self,
                  ih (fun v hv => hall_eq v (List.mem_cons_of_mem _ hv))]
        cases isAnd with
        | false =>
            dsimp only [foldWireBool] at hev2 hrest_eq ⊢
            simp only [Bool.false_eq_true, ↓reduceIte, List.any_cons] at hev2 hrest_eq ⊢
            rw [hev2 z, he2_eq, mkBinGate_eval]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hrest_eq, Bool.or_assoc]
        | true =>
            dsimp only [foldWireBool] at hev2 hrest_eq ⊢
            simp only [↓reduceIte, List.all_cons] at hev2 hrest_eq ⊢
            rw [hev2 z, he2_eq, mkBinGate_eval]
            simp only [↓reduceIte]
            rw [hrest_eq, Bool.and_assoc]
      · intro D hD u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · rw [(hpres2 e.2 he.2.1).2, he.2.2.2.2.2]
          dsimp only [g]; rw [mkBinGate_depth]
          have hd1 := hD w₁ List.mem_cons_self
          have hd2 := hD w₂ (List.mem_cons_of_mem _ List.mem_cons_self)
          omega
        · refine hdep2 D (fun v hv => ?_) u hu'
          have hv_b : v.valid b.gates.length = true :=
            hw v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
          rw [he.2.2.2.1 v hv_b]
          exact hD v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))

/-- Auxiliary logarithmic-depth balanced `OR`/`AND` tree builder over valid wires. -/
private def balancedFoldAux {n : Nat} (isAnd : Bool) :
    (fuel : Nat) → (b : MonoBuilder n) → (ws : List (MonoWire n)) →
    (∀ w ∈ ws, w.valid b.gates.length = true) →
    ws.length ≤ 2 ^ fuel →
    { p : MonoBuilder n × MonoWire n //
      p.2.valid p.1.gates.length = true ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + ws.length ∧
      (∀ (w : MonoWire n), w.valid b.gates.length = true →
        (∀ z : Assignment n,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ z : Assignment n,
        p.2.eval z (evalMonoGates z p.1.gates []) =
          foldWireBool isAnd z (evalMonoGates z b.gates []) ws) ∧
      ∀ (D : Nat), (∀ w ∈ ws, wireDepth (evalMonoGateDepths b.gates []) w ≤ D) →
        wireDepth (evalMonoGateDepths p.1.gates []) p.2 ≤ D + fuel }
  | _, b, [], _, _ =>
      ⟨(b, .const isAnd), rfl, Nat.le_refl _, Nat.le_refl _,
        fun _ _ => ⟨fun _ => rfl, rfl⟩,
        fun _ => by cases isAnd <;> rfl,
        fun D _ => by simp [wireDepth]⟩
  | _, b, [w], hw, _ =>
      ⟨(b, w), hw w List.mem_cons_self, Nat.le_refl _, by simp,
        fun _ _ => ⟨fun _ => rfl, rfl⟩,
        fun z => by cases isAnd <;> simp [foldWireBool],
        fun D hD => Nat.le_trans (hD w List.mem_cons_self) (Nat.le_add_right D _)⟩
  | 0, _, w₁ :: w₂ :: ws, _, hlen => by
      simp only [List.length_cons, Nat.pow_zero] at hlen; omega
  | fuel + 1, b, w₁ :: w₂ :: ws, hw, hlen => by
      obtain ⟨⟨b1, ws1⟩, hws1_val, hws1_len, hmono1, hsz1, hpres1, hev1, hdep1⟩ :=
        pairFoldPass isAnd b (w₁ :: w₂ :: ws) hw
      dsimp only at hws1_val hws1_len hmono1 hsz1 hpres1 hev1 hdep1
      have hws1_pow : ws1.length ≤ 2 ^ fuel := by
        simp only [List.length_cons] at hws1_len hlen
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      obtain ⟨⟨b2, out⟩, hout_val, hmono2, hsz2, hpres2, hev2, hdep2⟩ :=
        balancedFoldAux isAnd fuel b1 ws1 hws1_val hws1_pow
      dsimp only at hout_val hmono2 hsz2 hpres2 hev2 hdep2
      refine ⟨(b2, out), hout_val, Nat.le_trans hmono1 hmono2, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hws1_len hsz1 ⊢
        omega
      · intro w hwb
        have hwb1 : w.valid b1.gates.length = true := MonoWire.valid_mono hmono1 hwb
        exact ⟨fun z => ((hpres2 w hwb1).1 z).trans ((hpres1 w hwb).1 z),
          (hpres2 w hwb1).2.trans (hpres1 w hwb).2⟩
      · intro z
        rw [hev2 z, hev1 z]
      · intro D hD
        have hd := hdep2 (D + 1) (hdep1 D hD)
        exact Nat.le_trans hd (by omega)

/-- Combine a list `ws` of valid wires via a balanced `OR` tree (`≤ ws.length` gates,
depth `≤ D + Nat.log 2 (ws.length + 1) + 1`). -/
def MonoBuilder.balancedOr {n : Nat} (b : MonoBuilder n) (ws : List (MonoWire n))
    (hw : ∀ w ∈ ws, w.valid b.gates.length = true) :
    { p : MonoBuilder n × MonoWire n //
      p.2.valid p.1.gates.length = true ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + ws.length ∧
      (∀ (w : MonoWire n), w.valid b.gates.length = true →
        (∀ z : Assignment n,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ z : Assignment n,
        p.2.eval z (evalMonoGates z p.1.gates []) =
          ws.any fun w => w.eval z (evalMonoGates z b.gates [])) ∧
      ∀ (D : Nat), (∀ w ∈ ws, wireDepth (evalMonoGateDepths b.gates []) w ≤ D) →
        wireDepth (evalMonoGateDepths p.1.gates []) p.2 ≤ D + (Nat.log 2 (ws.length + 1) + 1) } := by
  let fuel := Nat.log 2 (ws.length + 1) + 1
  have hpow : ws.length ≤ 2 ^ fuel := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (ws.length + 1)
    dsimp only [fuel]; omega
  obtain ⟨p, hv, hmono, hsz, hpres, hev, hdep⟩ := balancedFoldAux false fuel b ws hw hpow
  exact ⟨p, hv, hmono, hsz, hpres, hev, hdep⟩

/-- Combine a list `ws` of valid wires via a balanced `AND` tree (`≤ ws.length` gates,
depth `≤ D + Nat.log 2 (ws.length + 1) + 1`). -/
def MonoBuilder.balancedAnd {n : Nat} (b : MonoBuilder n) (ws : List (MonoWire n))
    (hw : ∀ w ∈ ws, w.valid b.gates.length = true) :
    { p : MonoBuilder n × MonoWire n //
      p.2.valid p.1.gates.length = true ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + ws.length ∧
      (∀ (w : MonoWire n), w.valid b.gates.length = true →
        (∀ z : Assignment n,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ z : Assignment n,
        p.2.eval z (evalMonoGates z p.1.gates []) =
          ws.all fun w => w.eval z (evalMonoGates z b.gates [])) ∧
      ∀ (D : Nat), (∀ w ∈ ws, wireDepth (evalMonoGateDepths b.gates []) w ≤ D) →
        wireDepth (evalMonoGateDepths p.1.gates []) p.2 ≤ D + (Nat.log 2 (ws.length + 1) + 1) } := by
  let fuel := Nat.log 2 (ws.length + 1) + 1
  have hpow : ws.length ≤ 2 ^ fuel := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (ws.length + 1)
    dsimp only [fuel]; omega
  obtain ⟨p, hv, hmono, hsz, hpres, hev, hdep⟩ := balancedFoldAux true fuel b ws hw hpow
  exact ⟨p, hv, hmono, hsz, hpres, hev, hdep⟩

/-! ## Section 2: Monotone Complexity Classes (`mNC^i`, `mNC`, `mNL`, `mP`) -/

/-- Uniformly length-indexed family of Boolean functions `Assignment n → Bool`. -/
abbrev BoolFamily := (n : Nat) → Assignment n → Bool

/-- Monotonicity predicate for a `BoolFamily` across every input length `n`. -/
def IsMonotoneFamily (F : BoolFamily) : Prop :=
  ∀ (n : Nat) (x y : Assignment n),
    (∀ v : Fin n, x v = true → y v = true) → F n x = true → F n y = true

/-- Predicate asserting that `C : MonotoneCircuit n` is well-formed and computes `f`. -/
def ComputesMonoFn {n : Nat} (C : MonotoneCircuit n) (f : Assignment n → Bool) : Prop :=
  C.WellFormed ∧ ∀ z : Assignment n, C.eval z = f z

/-- Monotone `NC^i` (`InMonotoneNCLevel i F`): polynomial-size `MonotoneCircuit` family of
depth `O((log n)^i)`. -/
def InMonotoneNCLevel (i : Nat) (F : BoolFamily) : Prop :=
  ∃ (cS kS cD d₀ : Nat) (C : (n : Nat) → MonotoneCircuit n),
    ∀ n : Nat,
      ComputesMonoFn (C n) (F n) ∧
      (C n).size ≤ cS * (n + 2) ^ kS + cS ∧
      circuitDepth (C n) ≤ cD * (Nat.log 2 (n + 2)) ^ i + d₀

/-- The union `mNC = ⋃_i mNC^i`. -/
def InMonotoneNC (F : BoolFamily) : Prop :=
  ∃ i : Nat, InMonotoneNCLevel i F

/-- Monotone `P` (`InMonotoneP F`): polynomial-size `MonotoneCircuit` family without depth bound. -/
def InMonotoneP (F : BoolFamily) : Prop :=
  ∃ (cS kS : Nat) (C : (n : Nat) → MonotoneCircuit n),
    ∀ n : Nat,
      ComputesMonoFn (C n) (F n) ∧
      (C n).size ≤ cS * (n + 2) ^ kS + cS

/-- Monotone inclusion `mNC^i ⊆ mNC^j` for all `i ≤ j`. -/
theorem monotoneNCLevel_mono {i j : Nat} (hij : i ≤ j) {F : BoolFamily}
    (hF : InMonotoneNCLevel i F) : InMonotoneNCLevel j F := by
  obtain ⟨cS, kS, cD, d₀, C, hC⟩ := hF
  refine ⟨cS, kS, cD, d₀, C, fun n => ?_⟩
  obtain ⟨hcomp, hsz, hdep⟩ := hC n
  refine ⟨hcomp, hsz, Nat.le_trans hdep ?_⟩
  have hlog : 1 ≤ Nat.log 2 (n + 2) := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hpow : (Nat.log 2 (n + 2)) ^ i ≤ (Nat.log 2 (n + 2)) ^ j :=
    Nat.pow_le_pow_right hlog hij
  exact Nat.add_le_add_right (Nat.mul_le_mul_left cD hpow) d₀

/-- Every `mNC^i` family belongs to `mP`. -/
theorem monotoneNCLevel_subset_monotoneP {i : Nat} {F : BoolFamily}
    (hF : InMonotoneNCLevel i F) : InMonotoneP F := by
  obtain ⟨cS, kS, _, _, C, hC⟩ := hF
  exact ⟨cS, kS, C, fun n => ⟨(hC n).1, (hC n).2.1⟩⟩

/-- Inclusion `mNC ⊆ mP`. -/
theorem monotoneNC_subset_monotoneP {F : BoolFamily} (hF : InMonotoneNC F) : InMonotoneP F := by
  obtain ⟨_, hi⟩ := hF
  exact monotoneNCLevel_subset_monotoneP hi

/-! ### Monotone Branching Programs (`mNL`) & Savitch's `mNL ⊆ mNC^2` Simulation -/

/-- Edge label in a monotone branching program: absent (`none`), unconditional (`always`), or
guarded by a positive input variable (`var v`). -/
inductive MonoBPLabel (n : Nat) where
  | none
  | always
  | var (v : Fin n)
  deriving DecidableEq, Repr

/-- Evaluate a `MonoBPLabel` on assignment `z`. -/
def MonoBPLabel.eval {n : Nat} (z : Assignment n) : MonoBPLabel n → Bool
  | .none => false
  | .always => true
  | .var v => z v

/-- Compile a `MonoBPLabel` into a `MonoWire n`. -/
def MonoBPLabel.toWire {n : Nat} : MonoBPLabel n → MonoWire n
  | .none => .const false
  | .always => .const true
  | .var v => .var v

/-- Directed monotone branching program over `numStates` vertices (`0` = start, `accept` = target). -/
structure MonoBP (n : Nat) where
  numStates : Nat
  numStates_pos : 0 < numStates
  accept : Fin numStates
  edge : Fin numStates → Fin numStates → MonoBPLabel n

/-- Inductive reachability in at most `k` steps inside a `MonoBP`. -/
def MonoBP.reachWithin {n : Nat} (bp : MonoBP n) (z : Assignment n) :
    Nat → Fin bp.numStates → Fin bp.numStates → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v =>
      MonoBP.reachWithin bp z k u v ||
      (List.finRange bp.numStates).any fun w =>
        MonoBP.reachWithin bp z k u w && (bp.edge w v).eval z

/-- Doubling reachability in at most `2 ^ k` steps inside a `MonoBP` (Savitch's recurrence). -/
def MonoBP.reachPow2 {n : Nat} (bp : MonoBP n) (z : Assignment n) :
    Nat → Fin bp.numStates → Fin bp.numStates → Bool
  | 0, u, v => decide (u = v) || (bp.edge u v).eval z
  | k + 1, u, v =>
      (List.finRange bp.numStates).any fun w =>
        MonoBP.reachPow2 bp z k u w && MonoBP.reachPow2 bp z k w v

/-- Single step expansion of a reachable-vertex indicator function inside `bp`. -/
private def bpStep {n : Nat} (bp : MonoBP n) (z : Assignment n)
    (S : Fin bp.numStates → Bool) : Fin bp.numStates → Bool :=
  fun v => S v || (List.finRange bp.numStates).any fun w => S w && (bp.edge w v).eval z

private theorem reachWithin_eq_iterate {n : Nat} (bp : MonoBP n) (z : Assignment n) :
    ∀ (k : Nat) (u v : Fin bp.numStates),
      bp.reachWithin z k u v = Nat.iterate (bpStep bp z) k (fun w => decide (w = u)) v := by
  intro k
  induction k with
  | zero =>
      intro u v
      simp only [MonoBP.reachWithin, Function.iterate_zero, id_eq]
      exact decide_eq_decide.mpr eq_comm
  | succ k ih =>
      intro u v
      rw [Function.iterate_succ_apply']
      dsimp only [MonoBP.reachWithin, bpStep]
      rw [ih u v]
      congr 1
      exact congrArg (List.any (List.finRange bp.numStates)) (funext fun w => by rw [ih u w])

private theorem bpStep_fix_of_card_le {n : Nat} (bp : MonoBP n) (z : Assignment n)
    (u : Fin bp.numStates) :
    ∀ (k m : Nat), bp.numStates ≤ k → k ≤ m →
      bp.reachWithin z m u = bp.reachWithin z k u := by
  have hmono : ∀ (S : Fin bp.numStates → Bool) (v : Fin bp.numStates),
      S v = true → bpStep bp z S v = true := fun S v hv =>
    Bool.or_eq_true_iff.mpr (Or.inl hv)
  have hcard_inc : ∀ S : Fin bp.numStates → Bool,
      bpStep bp z S = S ∨ bsetCard S + 1 ≤ bsetCard (bpStep bp z S) := by
    intro S
    by_cases hfix : ∀ v : Fin bp.numStates, bpStep bp z S v = S v
    · left; funext v; exact hfix v
    · right
      have hex : ∃ v : Fin bp.numStates, bpStep bp z S v ≠ S v := by
        by_contra hnone; exact hfix fun v => by by_contra hne; exact hnone ⟨v, hne⟩
      obtain ⟨v, hv⟩ := hex
      have hSv : S v = false := by
        cases h : S v with
        | false => rfl
        | true => rw [hmono S v h, h] at hv; exact False.elim (hv rfl)
      have hStepv : bpStep bp z S v = true := by
        cases h : bpStep bp z S v with
        | true => rfl
        | false => rw [h, hSv] at hv; exact False.elim (hv rfl)
      have hsub : ∀ w : Fin bp.numStates, (insertBset S v) w = true →
          bpStep bp z S w = true := by
        intro w hw
        dsimp only [insertBset] at hw
        split at hw
        · rename_i heq; subst heq; exact hStepv
        · exact hmono S w hw
      have hcard_ins := bsetCard_insert_of_false S v hSv
      have hsub_le : bsetCard (insertBset S v) ≤ bsetCard (bpStep bp z S) := by
        dsimp only [bsetCard]
        have hfl : ∀ l : List (Fin bp.numStates),
            (l.filter (insertBset S v)).length ≤ (l.filter (bpStep bp z S)).length := by
          intro l
          induction l with
          | nil => simp
          | cons a as ih =>
              simp only [List.filter_cons]
              cases h1 : insertBset S v a with
              | false =>
                  cases h2 : bpStep bp z S a <;> simp only [Bool.false_eq_true, ↓reduceIte,
                    List.length_cons] <;> omega
              | true =>
                  rw [hsub a h1]
                  simp only [↓reduceIte, List.length_cons]; omega
        exact hfl (List.finRange bp.numStates)
      omega
  have hbound : ∀ (t : Nat) (S : Fin bp.numStates → Bool),
      bsetCard S ≤ bp.numStates := by
    intro t S
    dsimp only [bsetCard]
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
  have hstep_eq : ∀ t : Nat, bp.reachWithin z (t + 1) u = bpStep bp z (bp.reachWithin z t u) := by
    intro t; funext v
    have hfn : bp.reachWithin z t u = Nat.iterate (bpStep bp z) t (fun w => decide (w = u)) :=
      funext (reachWithin_eq_iterate bp z t u)
    rw [reachWithin_eq_iterate, hfn, Function.iterate_succ_apply']
  have h0pos : 1 ≤ bsetCard (bp.reachWithin z 0 u) := by
    have hcu : bp.reachWithin z 0 u u = true := by simp [MonoBP.reachWithin]
    have hmem : u ∈ (List.finRange bp.numStates).filter (bp.reachWithin z 0 u) :=
      List.mem_filter.mpr ⟨List.mem_finRange u, hcu⟩
    exact List.length_pos_of_ne_nil (fun heq => by rw [heq] at hmem; cases hmem)
  have hprogress : ∀ t : Nat,
      bpStep bp z (bp.reachWithin z t u) = bp.reachWithin z t u ∨
      t + 1 ≤ bsetCard (bp.reachWithin z t u) := by
    intro t
    induction t with
    | zero => exact Or.inr h0pos
    | succ t ih =>
        rcases ih with hfix | hcard
        · left
          rw [hstep_eq t, hfix]
          exact hfix
        · rcases hcard_inc (bp.reachWithin z (t + 1) u) with hfix' | hinc'
          · exact Or.inl hfix'
          · right
            rcases hcard_inc (bp.reachWithin z t u) with hfix0 | hinc0
            · exfalso
              have heq : bp.reachWithin z (t + 1) u = bp.reachWithin z t u := by
                rw [hstep_eq t, hfix0]
              rw [heq] at hinc'
              have hno : bsetCard (bp.reachWithin z t u) + 1 ≤
                  bsetCard (bpStep bp z (bp.reachWithin z t u)) := hinc'
              rw [hfix0] at hno
              omega
            · rw [hstep_eq t]
              omega
  have hstabilize : ∀ k : Nat,
      bp.numStates ≤ k → bpStep bp z (bp.reachWithin z k u) = bp.reachWithin z k u := by
    intro k hk
    rcases hprogress k with hfix | hcard
    · exact hfix
    · have := hbound k (bp.reachWithin z k u); omega
  intro k m hk hkm
  induction m with
  | zero =>
      have : k = 0 := by omega
      subst this; rfl
  | succ m ih =>
      by_cases hkm' : k ≤ m
      · have ihm := ih hkm'
        rw [hstep_eq m, ihm]
        exact hstabilize k hk
      · have : k = m + 1 := by omega
        subst this; rfl

/-- Exact equivalence between `reachPow2 k` and `reachWithin (2 ^ k)`. -/
private theorem monoBP_reachPow2_iff_within {n : Nat} (bp : MonoBP n) (z : Assignment n) :
    ∀ (k : Nat) (u v : Fin bp.numStates),
      bp.reachPow2 z k u v = true ↔ bp.reachWithin z (2 ^ k) u v = true := by
  have hwithin_mono : ∀ (a b : Nat), a ≤ b → ∀ u v,
      bp.reachWithin z a u v = true → bp.reachWithin z b u v = true := by
    intro a b hab
    induction b with
    | zero =>
        have : a = 0 := by omega
        subst this; exact fun _ _ h => h
    | succ b ih =>
        intro u v h
        by_cases ha : a ≤ b
        · exact Bool.or_eq_true_iff.mpr (Or.inl (ih ha u v h))
        · have : a = b + 1 := by omega
          subst this; exact h
  have hwithin_trans : ∀ (a b : Nat) (u w v : Fin bp.numStates),
      bp.reachWithin z a u w = true → bp.reachWithin z b w v = true →
      bp.reachWithin z (a + b) u v = true := by
    intro a b
    induction b with
    | zero =>
        intro u w v hu hw
        dsimp only [MonoBP.reachWithin] at hw
        have heq : w = v := of_decide_eq_true hw
        subst heq; simpa using hu
    | succ b ih =>
        intro u w v hu hw
        dsimp only [MonoBP.reachWithin] at hw
        rcases Bool.or_eq_true_iff.mp hw with h1 | h2
        · have := ih u w v hu h1
          exact hwithin_mono (a + b) (a + (b + 1)) (by omega) u v this
        · obtain ⟨mid, _, hmid⟩ := List.any_eq_true.mp h2
          have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hmid
          have hrec := ih u w mid hu h1
          have hstep : bp.reachWithin z ((a + b) + 1) u v = true := by
            dsimp only [MonoBP.reachWithin]
            exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
              ⟨mid, List.mem_finRange mid, Bool.and_eq_true_iff.mpr ⟨hrec, h2⟩⟩))
          simpa [Nat.add_assoc] using hstep
  have hwithin_split : ∀ (a b : Nat) (u v : Fin bp.numStates),
      bp.reachWithin z (a + b) u v = true →
      ∃ w : Fin bp.numStates, bp.reachWithin z a u w = true ∧ bp.reachWithin z b w v = true := by
    intro a b
    induction b with
    | zero =>
        intro u v h
        exact ⟨v, by simpa using h, decide_eq_true rfl⟩
    | succ b ih =>
        intro u v h
        have h' : bp.reachWithin z ((a + b) + 1) u v = true := by
          simpa [Nat.add_assoc] using h
        dsimp only [MonoBP.reachWithin] at h'
        rcases Bool.or_eq_true_iff.mp h' with h1 | h2
        · obtain ⟨w, hw1, hw2⟩ := ih u v h1
          exact ⟨w, hw1, hwithin_mono b (b + 1) (Nat.le_succ b) w v hw2⟩
        · obtain ⟨mid, _, hmid⟩ := List.any_eq_true.mp h2
          have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hmid
          obtain ⟨w, hw1, hw2⟩ := ih u mid h1
          have hstep : bp.reachWithin z (b + 1) w v = true := by
            dsimp only [MonoBP.reachWithin]
            exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
              ⟨mid, List.mem_finRange mid, Bool.and_eq_true_iff.mpr ⟨hw2, h2⟩⟩))
          exact ⟨w, hw1, hstep⟩
  intro k
  induction k with
  | zero =>
      intro u v
      constructor
      · intro h
        dsimp only [MonoBP.reachPow2] at h
        rcases Bool.or_eq_true_iff.mp h with heq | hedge
        · have huv : u = v := of_decide_eq_true heq
          subst huv
          exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
        · refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ?_))
          refine ⟨u, List.mem_finRange u, Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, hedge⟩⟩
      · intro h
        change bp.reachWithin z 1 u v = true at h
        dsimp only [MonoBP.reachWithin] at h
        rcases Bool.or_eq_true_iff.mp h with heq | hstep
        · exact Bool.or_eq_true_iff.mpr (Or.inl heq)
        · obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hstep
          have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hw
          have huw : u = w := of_decide_eq_true h1
          subst huw
          exact Bool.or_eq_true_iff.mpr (Or.inr h2)
  | succ k ih =>
      intro u v
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
      constructor
      · intro h
        dsimp only [MonoBP.reachPow2] at h
        obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hw
        rw [hpow]
        exact hwithin_trans (2 ^ k) (2 ^ k) u w v ((ih u w).mp h1) ((ih w v).mp h2)
      · intro h
        rw [hpow] at h
        obtain ⟨w, hw1, hw2⟩ := hwithin_split (2 ^ k) (2 ^ k) u v h
        exact List.any_eq_true.mpr ⟨w, List.mem_finRange w,
          Bool.and_eq_true_iff.mpr ⟨(ih u w).mpr hw1, (ih w v).mpr hw2⟩⟩

/-- Evaluate a `MonoBP` from start state `0` to `accept`. -/
def MonoBP.eval {n : Nat} (bp : MonoBP n) (z : Assignment n) : Bool :=
  bp.reachWithin z bp.numStates ⟨0, bp.numStates_pos⟩ bp.accept

/-- `MonotoneNL` (`InMonotoneNL F`): polynomial-state monotone branching programs. -/
def InMonotoneNL (F : BoolFamily) : Prop :=
  ∃ (cS kS : Nat) (bp : (n : Nat) → MonoBP n),
    ∀ n : Nat,
      (bp n).numStates ≤ cS * (n + 2) ^ kS + cS ∧
      ∀ z : Assignment n, (bp n).eval z = F n z

/-- Emit the conjunction wires `prev u w ∧ prev w v` across `ws : List (Fin S)`. -/
private def buildAndPairs {n S : Nat} (prev : Fin S → Fin S → MonoWire n) (u v : Fin S) :
    (b : MonoBuilder n) → (ws : List (Fin S)) →
    (∀ a c, (prev a c).valid b.gates.length = true) →
    { p : MonoBuilder n × List (MonoWire n) //
      p.2.length = ws.length ∧
      (∀ x ∈ p.2, x.valid p.1.gates.length = true) ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + ws.length ∧
      (∀ (w : MonoWire n), w.valid b.gates.length = true →
        (∀ z : Assignment n,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ z : Assignment n,
        (p.2.any fun x => x.eval z (evalMonoGates z p.1.gates [])) =
          ws.any fun w => (prev u w).eval z (evalMonoGates z b.gates []) &&
            (prev w v).eval z (evalMonoGates z b.gates [])) ∧
      ∀ D : Nat, (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (prev a c) ≤ D) →
        ∀ x ∈ p.2, wireDepth (evalMonoGateDepths p.1.gates []) x ≤ D + 1 }
  | b, [], _ => by
      refine ⟨(b, []), rfl, ?_, Nat.le_refl _, Nat.le_refl _,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, ?_⟩
      · intro _ h; cases h
      · intro _ _ _ h; cases h
  | b, w :: ws, hprev_val => by
      have hg : (MonoGate.and (prev u w) (prev w v)).valid b.gates.length = true :=
        Bool.and_eq_true_iff.mpr ⟨hprev_val u w, hprev_val w v⟩
      let e := b.emit (.and (prev u w) (prev w v)) hg
      have he := b.emit_spec (.and (prev u w) (prev w v)) hg
      have hlen1 : b.gates.length ≤ e.1.gates.length := by rw [he.1]; exact Nat.le_succ _
      have hprev1 : ∀ a c, (prev a c).valid e.1.gates.length = true := fun a c =>
        MonoWire.valid_mono hlen1 (hprev_val a c)
      obtain ⟨⟨b2, rest⟩, hlen2, hval2, hmono2, hsz2, hpres2, hev2, hdep2⟩ :=
        buildAndPairs prev u v e.1 ws hprev1
      dsimp only at hlen2 hval2 hmono2 hsz2 hpres2 hev2 hdep2
      refine ⟨(b2, e.2 :: rest), by simp [hlen2], ?_, Nat.le_trans hlen1 hmono2, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact MonoWire.valid_mono hmono2 he.2.1
        · exact hval2 x hx'
      · have he1 : e.1.gates.length = b.gates.length + 1 := he.1
        simp only [List.length_cons] at hsz2 ⊢; omega
      · intro x hxb
        have hxe : x.valid e.1.gates.length = true := MonoWire.valid_mono hlen1 hxb
        exact ⟨fun z => ((hpres2 x hxe).1 z).trans (he.2.2.1 z x hxb),
          (hpres2 x hxe).2.trans (he.2.2.2.1 x hxb)⟩
      · intro z
        simp only [List.any_cons]
        rw [hev2 z]
        have he2_eq : e.2.eval z (evalMonoGates z b2.gates []) =
            ((prev u w).eval z (evalMonoGates z b.gates []) &&
              (prev w v).eval z (evalMonoGates z b.gates [])) := by
          rw [(hpres2 e.2 he.2.1).1 z, he.2.2.2.2.1 z]
          rfl
        have hws_eq : (ws.any fun w' =>
            (prev u w').eval z (evalMonoGates z e.1.gates []) &&
              (prev w' v).eval z (evalMonoGates z e.1.gates [])) =
            (ws.any fun w' =>
              (prev u w').eval z (evalMonoGates z b.gates []) &&
                (prev w' v).eval z (evalMonoGates z b.gates [])) :=
          congrArg (List.any ws) (funext fun w' => by
            rw [he.2.2.1 z (prev u w') (hprev_val u w'), he.2.2.1 z (prev w' v) (hprev_val w' v)])
        rw [he2_eq, hws_eq]
      · intro D hD x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [(hpres2 e.2 he.2.1).2, he.2.2.2.2.2]
          dsimp only [gateDepth]
          have h1 := hD u w
          have h2 := hD w v
          omega
        · refine hdep2 D (fun a c => ?_) x hx'
          rw [he.2.2.2.1 (prev a c) (hprev_val a c)]
          exact hD a c

/-- Build one Savitch doubling layer over a list of vertex pairs `ps : List (Fin S × Fin S)`. -/
private def buildSavitchLayerAux {n S : Nat} (prev : Fin S → Fin S → MonoWire n) :
    (b : MonoBuilder n) → (ps : List (Fin S × Fin S)) →
    (∀ a c, (prev a c).valid b.gates.length = true) →
    { p : MonoBuilder n × (Fin S → Fin S → MonoWire n) //
      (∀ a c, (p.2 a c).valid p.1.gates.length = true) ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + ps.length * (2 * S) ∧
      (∀ (w : MonoWire n), w.valid b.gates.length = true →
        (∀ z : Assignment n,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ (z : Assignment n) (u v : Fin S), (u, v) ∈ ps →
        (p.2 u v).eval z (evalMonoGates z p.1.gates []) =
          (List.finRange S).any fun w =>
            (prev u w).eval z (evalMonoGates z b.gates []) &&
              (prev w v).eval z (evalMonoGates z b.gates [])) ∧
      ∀ D : Nat, (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (prev a c) ≤ D) →
        ∀ u v, (u, v) ∈ ps →
          wireDepth (evalMonoGateDepths p.1.gates []) (p.2 u v) ≤
            D + (Nat.log 2 (S + 1) + 2) }
  | b, [], _ => by
      refine ⟨(b, fun _ _ => .const false), fun _ _ => rfl, Nat.le_refl _, by simp,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, ?_, ?_⟩
      · intro _ _ _ h; cases h
      · intro _ _ _ _ h; cases h
  | b, (u, v) :: ps, hprev_val => by
      obtain ⟨⟨b1, ws1⟩, hws1_len, hws1_val, hmono1, hsz1, hpres1, hev1, hdep1⟩ :=
        buildAndPairs prev u v b (List.finRange S) hprev_val
      dsimp only at hws1_len hws1_val hmono1 hsz1 hpres1 hev1 hdep1
      obtain ⟨⟨b2, out_uv⟩, hout_val, hmono2, hsz2, hpres2, hev2, hdep2⟩ :=
        b1.balancedOr ws1 hws1_val
      dsimp only at hout_val hmono2 hsz2 hpres2 hev2 hdep2
      have hlen12 : b.gates.length ≤ b2.gates.length := Nat.le_trans hmono1 hmono2
      have hprev2 : ∀ a c, (prev a c).valid b2.gates.length = true := fun a c =>
        MonoWire.valid_mono hlen12 (hprev_val a c)
      obtain ⟨⟨b3, fn3⟩, hfn3_val, hmono3, hsz3, hpres3, hev3, hdep3⟩ :=
        buildSavitchLayerAux prev b2 ps hprev2
      dsimp only at hfn3_val hmono3 hsz3 hpres3 hev3 hdep3
      let fn : Fin S → Fin S → MonoWire n := fun a c =>
        if a = u ∧ c = v then out_uv else fn3 a c
      have hpres12 : ∀ (w : MonoWire n), w.valid b.gates.length = true →
          (∀ z : Assignment n,
            w.eval z (evalMonoGates z b2.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
          wireDepth (evalMonoGateDepths b2.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w := by
        intro w hwb
        have hwb1 : w.valid b1.gates.length = true := MonoWire.valid_mono hmono1 hwb
        exact ⟨fun z => ((hpres2 w hwb1).1 z).trans ((hpres1 w hwb).1 z),
          (hpres2 w hwb1).2.trans (hpres1 w hwb).2⟩
      have hpres13 : ∀ (w : MonoWire n), w.valid b.gates.length = true →
          (∀ z : Assignment n,
            w.eval z (evalMonoGates z b3.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
          wireDepth (evalMonoGateDepths b3.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w := by
        intro w hwb
        have hwb2 : w.valid b2.gates.length = true := MonoWire.valid_mono hlen12 hwb
        exact ⟨fun z => ((hpres3 w hwb2).1 z).trans ((hpres12 w hwb).1 z),
          (hpres3 w hwb2).2.trans ((hpres12 w hwb).2)⟩
      refine ⟨(b3, fn), ?_, Nat.le_trans hlen12 hmono3, ?_, hpres13, ?_, ?_⟩
      · intro a c
        dsimp only [fn]
        split
        · exact MonoWire.valid_mono hmono3 hout_val
        · exact hfn3_val a c
      · rw [List.length_finRange] at hws1_len hsz1
        rw [hws1_len] at hsz2
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsz3 ⊢
        omega
      · intro z a c hac
        dsimp only [fn]
        by_cases hEq : a = u ∧ c = v
        · rcases hEq with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [(hpres3 out_uv hout_val).1 z, hev2 z, hev1 z]
        · simp only [hEq, ↓reduceIte]
          have hac' : (a, c) ∈ ps := by
            rcases List.mem_cons.mp hac with h | h
            · cases h; exact False.elim (hEq ⟨rfl, rfl⟩)
            · exact h
          rw [hev3 z a c hac']
          exact congrArg (List.any (List.finRange S)) (funext fun w => by
            rw [(hpres12 (prev a w) (hprev_val a w)).1 z, (hpres12 (prev w c) (hprev_val w c)).1 z])
      · intro D hD a c hac
        dsimp only [fn]
        by_cases hEq : a = u ∧ c = v
        · rcases hEq with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [(hpres3 out_uv hout_val).2]
          have hdep_ws1 := hdep1 D hD
          have hdep_out := hdep2 (D + 1) hdep_ws1
          rw [hws1_len, List.length_finRange] at hdep_out
          omega
        · simp only [hEq, ↓reduceIte]
          have hac' : (a, c) ∈ ps := by
            rcases List.mem_cons.mp hac with h | h
            · cases h; exact False.elim (hEq ⟨rfl, rfl⟩)
            · exact h
          refine hdep3 D (fun a' c' => ?_) a c hac'
          rw [(hpres12 (prev a' c') (hprev_val a' c')).2]
          exact hD a' c'

/-- Compile a `MonoBP n` into an equivalent `MonotoneCircuit n` of depth `O((log S)^2)`
and size `O((log S) * S^3)`. -/
private def buildSavitchCircuitAux {n : Nat} (bp : MonoBP n) :
    (k : Nat) →
    { p : MonoBuilder n × (Fin bp.numStates → Fin bp.numStates → MonoWire n) //
      (∀ u v, (p.2 u v).valid p.1.gates.length = true) ∧
      p.1.gates.length ≤ k * (bp.numStates * bp.numStates * (2 * bp.numStates)) ∧
      (∀ (z : Assignment n) (u v : Fin bp.numStates),
        (p.2 u v).eval z (evalMonoGates z p.1.gates []) = bp.reachPow2 z k u v) ∧
      ∀ u v, wireDepth (evalMonoGateDepths p.1.gates []) (p.2 u v) ≤
        k * (Nat.log 2 (bp.numStates + 1) + 2) }
  | 0 =>
      let fn : Fin bp.numStates → Fin bp.numStates → MonoWire n := fun u v =>
        if u = v then .const true else (bp.edge u v).toWire
      have hval : ∀ u v, (fn u v).valid (MonoBuilder.empty n).gates.length = true := by
        intro u v; dsimp only [fn]
        split
        · rfl
        · cases bp.edge u v <;> rfl
      have hev : ∀ z u v, (fn u v).eval z (evalMonoGates z (MonoBuilder.empty n).gates []) =
          bp.reachPow2 z 0 u v := by
        intro z u v; dsimp only [fn, MonoBP.reachPow2]
        by_cases huv : u = v
        · simp [huv, MonoWire.eval]
        · simp only [huv, ↓reduceIte, decide_eq_false huv, Bool.false_or]
          cases bp.edge u v <;> rfl
      have hdep : ∀ u v, wireDepth (evalMonoGateDepths (MonoBuilder.empty n).gates []) (fn u v) ≤ 0 := by
        intro u v; dsimp only [fn]
        split
        · exact Nat.le_refl 0
        · cases bp.edge u v <;> exact Nat.le_refl 0
      ⟨(MonoBuilder.empty n, fn), hval, by dsimp only [MonoBuilder.empty]; simp, hev, by simpa using hdep⟩
  | k + 1 => by
      let prevRes := buildSavitchCircuitAux bp k
      let allPairs : List (Fin bp.numStates × Fin bp.numStates) :=
        (List.finRange bp.numStates).flatMap fun u =>
          (List.finRange bp.numStates).map fun v => (u, v)
      let layerRes := buildSavitchLayerAux prevRes.1.2 prevRes.1.1 allPairs prevRes.2.1
      have hlen_pairs : allPairs.length = bp.numStates * bp.numStates := by
        dsimp only [allPairs]
        have hfl : ∀ (l : List (Fin bp.numStates)),
            (l.flatMap fun u => (List.finRange bp.numStates).map fun v => (u, v)).length =
              l.length * bp.numStates := by
          intro l
          induction l with
          | nil => simp
          | cons u us ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_map,
                List.length_finRange, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        rw [hfl, List.length_finRange]
      have hmem_pairs : ∀ u v : Fin bp.numStates, (u, v) ∈ allPairs := fun u v =>
        List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
          List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩
      refine ⟨layerRes.1, layerRes.2.1, ?_, ?_, ?_⟩
      · have h1 : prevRes.1.1.gates.length ≤ k * (bp.numStates * bp.numStates * (2 * bp.numStates)) :=
          prevRes.2.2.1
        have h2 : layerRes.1.1.gates.length ≤
            prevRes.1.1.gates.length + allPairs.length * (2 * bp.numStates) := layerRes.2.2.2.1
        calc layerRes.1.1.gates.length
            ≤ prevRes.1.1.gates.length + allPairs.length * (2 * bp.numStates) := h2
          _ = prevRes.1.1.gates.length + bp.numStates * bp.numStates * (2 * bp.numStates) := by
              rw [hlen_pairs]
          _ ≤ k * (bp.numStates * bp.numStates * (2 * bp.numStates)) +
                bp.numStates * bp.numStates * (2 * bp.numStates) :=
              Nat.add_le_add_right h1 _
          _ = (k + 1) * (bp.numStates * bp.numStates * (2 * bp.numStates)) := by
              rw [Nat.add_mul, Nat.one_mul]
      · intro z u v
        rw [layerRes.2.2.2.2.2.1 z u v (hmem_pairs u v)]
        dsimp only [MonoBP.reachPow2]
        exact congrArg (List.any (List.finRange bp.numStates)) (funext fun w => by
          rw [prevRes.2.2.2.1 z u w, prevRes.2.2.2.1 z w v])
      · intro u v
        have h1 := layerRes.2.2.2.2.2.2 (k * (Nat.log 2 (bp.numStates + 1) + 2))
          prevRes.2.2.2.2 u v (hmem_pairs u v)
        rw [Nat.add_mul, Nat.one_mul]
        exact h1

/-- Savitch's Theorem for Monotone Branching Programs: `mNL ⊆ mNC^2`. -/
theorem inMonotoneNL_subset_mNC2 {F : BoolFamily} (hF : InMonotoneNL F) :
    InMonotoneNCLevel 2 F := by
  obtain ⟨cS, kS, bp, hbp⟩ := hF
  let C : (n : Nat) → MonotoneCircuit n := fun n =>
    let K := Nat.log 2 ((bp n).numStates + 1) + 1
    let res := buildSavitchCircuitAux (bp n) K
    res.1.1.toCircuit (res.1.2 ⟨0, (bp n).numStates_pos⟩ (bp n).accept)
  -- Express size and depth bounds cleanly as `cS' * (n + 2) ^ kS' + cS'` and `cD * (log₂(n+2))^2 + d₀`.
  let S0 := 2 * cS + 2
  let cS_tot := 4 * S0 ^ 4 + 4
  let kS_tot := 4 * kS + 1
  let cD := 4 * (2 * kS + 2) ^ 2 + 4
  let d0 := 4 * (Nat.log 2 (S0 + 2) + 4) ^ 2 + 4
  refine ⟨cS_tot, kS_tot, cD, d0, C, fun n => ?_⟩
  let S := (bp n).numStates
  let K := Nat.log 2 (S + 1) + 1
  have hS_bound : S ≤ cS * (n + 2) ^ kS + cS := (hbp n).1
  have hS_pos : 1 ≤ S := (bp n).numStates_pos
  have hpowK : S ≤ 2 ^ K := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (S + 1)
    dsimp only [K]; omega
  let res := buildSavitchCircuitAux (bp n) K
  have hWF : (C n).WellFormed :=
    res.1.1.toCircuit_wellFormed _ (res.2.1 ⟨0, (bp n).numStates_pos⟩ (bp n).accept)
  have heval : ∀ z : Assignment n, (C n).eval z = F n z := by
    intro z
    change (res.1.2 ⟨0, (bp n).numStates_pos⟩ (bp n).accept).eval z
        (evalMonoGates z res.1.1.gates []) = F n z
    rw [res.2.2.2.1 z ⟨0, (bp n).numStates_pos⟩ (bp n).accept, ← (hbp n).2 z]
    dsimp only [MonoBP.eval]
    have h1 := (monoBP_reachPow2_iff_within (bp n) z K ⟨0, (bp n).numStates_pos⟩ (bp n).accept)
    have hfix := bpStep_fix_of_card_le (bp n) z ⟨0, (bp n).numStates_pos⟩ S (2 ^ K)
      (Nat.le_refl S) hpowK
    cases hpow_val : (bp n).reachPow2 z K ⟨0, (bp n).numStates_pos⟩ (bp n).accept with
    | true =>
        symm; exact (congrFun hfix (bp n).accept).symm ▸ (h1.mp hpow_val)
    | false =>
        cases hwin : (bp n).reachWithin z S ⟨0, (bp n).numStates_pos⟩ (bp n).accept with
        | false => rfl
        | true =>
            have h2 := congrFun hfix (bp n).accept
            have hw2 : (bp n).reachWithin z (2 ^ K) ⟨0, (bp n).numStates_pos⟩ (bp n).accept = true := by
              rw [h2]; exact hwin
            rw [h1.mpr hw2] at hpow_val; cases hpow_val
  have hS_le_S0 : S + 1 ≤ S0 * (n + 2) ^ kS := by
    have hpow_pos : 1 ≤ (n + 2) ^ kS := Nat.pow_pos (by omega)
    dsimp only [S0]
    calc S + 1 ≤ cS * (n + 2) ^ kS + cS + 1 := by omega
      _ = cS * (n + 2) ^ kS + (cS + 1) * 1 := by omega
      _ ≤ cS * (n + 2) ^ kS + (cS + 1) * (n + 2) ^ kS :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (cS + 1) hpow_pos) _
      _ ≤ (2 * cS + 2) * (n + 2) ^ kS := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hK_le : K ≤ 2 * (S + 1) := by
    have hlog : Nat.log 2 (S + 1) ≤ S + 1 := Nat.log_le_self 2 (S + 1)
    dsimp only [K]; omega
  have hsz_bound : (C n).size ≤ cS_tot * (n + 2) ^ kS_tot + cS_tot := by
    have hraw := res.2.2.1
    change (C n).size ≤ K * (S * S * (2 * S)) at hraw
    have h4 : K * (S * S * (2 * S)) ≤ 4 * (S + 1) ^ 4 := by
      have h1 : S * S * (2 * S) ≤ 2 * (S + 1) ^ 3 := by
        have : S ≤ S + 1 := Nat.le_succ S
        calc S * S * (2 * S) = 2 * (S * S * S) := by ac_rfl
          _ ≤ 2 * ((S + 1) * (S + 1) * (S + 1)) := by
              exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul this this) this)
          _ = 2 * (S + 1) ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
      calc K * (S * S * (2 * S)) ≤ (2 * (S + 1)) * (2 * (S + 1) ^ 3) := Nat.mul_le_mul hK_le h1
        _ = (2 * 2) * ((S + 1) * (S + 1) ^ 3) := by ac_rfl
        _ = 4 * (S + 1) ^ 4 := by rw [← Nat.pow_succ']
    have hpow4 : (S + 1) ^ 4 ≤ S0 ^ 4 * (n + 2) ^ (4 * kS) := by
      calc (S + 1) ^ 4 ≤ (S0 * (n + 2) ^ kS) ^ 4 := Nat.pow_le_pow_left hS_le_S0 4
        _ = S0 ^ 4 * ((n + 2) ^ kS) ^ 4 := Nat.mul_pow _ _ 4
        _ = S0 ^ 4 * (n + 2) ^ (4 * kS) := by rw [← Nat.pow_mul, Nat.mul_comm kS 4]
    have hpow_le : (n + 2) ^ (4 * kS) ≤ (n + 2) ^ kS_tot :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [kS_tot]; omega)
    have hfin : 4 * (S + 1) ^ 4 ≤ cS_tot * (n + 2) ^ kS_tot + cS_tot := by
      calc 4 * (S + 1) ^ 4 ≤ 4 * (S0 ^ 4 * (n + 2) ^ kS_tot) := by
            exact Nat.mul_le_mul_left 4 (Nat.le_trans hpow4 (Nat.mul_le_mul_left _ hpow_le))
        _ ≤ cS_tot * (n + 2) ^ kS_tot + cS_tot := by
            dsimp only [cS_tot]
            have : 4 * (S0 ^ 4 * (n + 2) ^ kS_tot) = (4 * S0 ^ 4) * (n + 2) ^ kS_tot := by ac_rfl
            rw [this]
            exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (by omega))
    exact Nat.le_trans hraw (Nat.le_trans h4 hfin)
  have hdep_bound : circuitDepth (C n) ≤ cD * (Nat.log 2 (n + 2)) ^ 2 + d0 := by
    have hraw := res.2.2.2.2 ⟨0, (bp n).numStates_pos⟩ (bp n).accept
    change circuitDepth (C n) ≤ K * (Nat.log 2 (S + 1) + 2) at hraw
    have hL : Nat.log 2 (S + 1) ≤ Nat.log 2 (S0 + 2) + 1 + 2 * kS * Nat.log 2 (n + 2) := by
      have hpow_log_S0 : S0 < 2 ^ (Nat.log 2 S0 + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) S0
      have hpow_log_n : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
      have hlog_n_pos : 1 ≤ Nat.log 2 (n + 2) :=
        (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
      have h2k : (n + 2) ^ kS ≤ 2 ^ (kS * (Nat.log 2 (n + 2) + 1)) := by
        calc (n + 2) ^ kS ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ kS :=
              Nat.pow_le_pow_left (Nat.le_of_lt hpow_log_n) kS
          _ = 2 ^ (kS * (Nat.log 2 (n + 2) + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have hS1_lt : S + 1 < 2 ^ (Nat.log 2 S0 + 1 + kS * (Nat.log 2 (n + 2) + 1)) := by
        calc S + 1 ≤ S0 * (n + 2) ^ kS := hS_le_S0
          _ < 2 ^ (Nat.log 2 S0 + 1) * 2 ^ (kS * (Nat.log 2 (n + 2) + 1)) := by
              exact Nat.mul_lt_mul_of_lt_of_le hpow_log_S0 h2k (Nat.pow_pos (by decide))
          _ = 2 ^ (Nat.log 2 S0 + 1 + kS * (Nat.log 2 (n + 2) + 1)) := (Nat.pow_add _ _ _).symm
      have hle_exp : Nat.log 2 (S + 1) ≤ Nat.log 2 S0 + 1 + kS * (Nat.log 2 (n + 2) + 1) := by
        have hlt2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (S + 1)
        by_contra hgt
        have h1 : Nat.log 2 S0 + 1 + kS * (Nat.log 2 (n + 2) + 1) + 1 ≤ Nat.log 2 (S + 1) := by omega
        have h2 : 2 ^ (Nat.log 2 S0 + 1 + kS * (Nat.log 2 (n + 2) + 1)) ≤ S + 1 := by
          calc 2 ^ (Nat.log 2 S0 + 1 + kS * (Nat.log 2 (n + 2) + 1))
              ≤ 2 ^ Nat.log 2 (S + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            _ ≤ S + 1 := Nat.pow_log_le_self 2 (by omega)
        omega
      have hlog_S0_le : Nat.log 2 S0 ≤ Nat.log 2 (S0 + 2) := Nat.log_mono_right (by omega)
      have hk_split : kS * (Nat.log 2 (n + 2) + 1) ≤ 2 * kS * Nat.log 2 (n + 2) := by
        rw [Nat.mul_add, Nat.mul_one, show 2 * kS * Nat.log 2 (n + 2) =
          kS * Nat.log 2 (n + 2) + kS * Nat.log 2 (n + 2) by rw [Nat.two_mul, Nat.add_mul]]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right kS hlog_n_pos) _
      omega
    let L0 := Nat.log 2 (S0 + 2) + 4
    let L := Nat.log 2 (n + 2)
    have hK2 : K ≤ L0 + (2 * kS + 2) * L := by
      have hmul : 2 * kS * L ≤ (2 * kS + 2) * L := Nat.mul_le_mul_right L (by omega)
      dsimp only [K, L0, L] at hmul ⊢
      omega
    have hL2 : Nat.log 2 (S + 1) + 2 ≤ L0 + (2 * kS + 2) * L := by
      have hmul : 2 * kS * L ≤ (2 * kS + 2) * L := Nat.mul_le_mul_right L (by omega)
      dsimp only [L0, L] at hmul ⊢
      omega
    have hsq : K * (Nat.log 2 (S + 1) + 2) ≤ (L0 + (2 * kS + 2) * L) ^ 2 := by
      have h1 := Nat.mul_le_mul hK2 hL2
      rwa [← Nat.pow_two] at h1
    have hquad : (L0 + (2 * kS + 2) * L) ^ 2 ≤ 4 * L0 ^ 2 + 4 * ((2 * kS + 2) * L) ^ 2 := by
      by_cases hle : L0 ≤ (2 * kS + 2) * L
      · have hsum : L0 + (2 * kS + 2) * L ≤ 2 * ((2 * kS + 2) * L) := by omega
        calc (L0 + (2 * kS + 2) * L) ^ 2
            ≤ (2 * ((2 * kS + 2) * L)) ^ 2 := Nat.pow_le_pow_left hsum 2
          _ = 4 * ((2 * kS + 2) * L) ^ 2 := by simp [Nat.mul_pow]
          _ ≤ 4 * L0 ^ 2 + 4 * ((2 * kS + 2) * L) ^ 2 := Nat.le_add_left _ _
      · have hsum : L0 + (2 * kS + 2) * L ≤ 2 * L0 := by omega
        calc (L0 + (2 * kS + 2) * L) ^ 2
            ≤ (2 * L0) ^ 2 := Nat.pow_le_pow_left hsum 2
          _ = 4 * L0 ^ 2 := by simp [Nat.mul_pow]
          _ ≤ 4 * L0 ^ 2 + 4 * ((2 * kS + 2) * L) ^ 2 := Nat.le_add_right _ _
    have hfinal : 4 * L0 ^ 2 + 4 * ((2 * kS + 2) * L) ^ 2 ≤ cD * L ^ 2 + d0 := by
      rw [Nat.mul_pow, ← Nat.mul_assoc]
      dsimp only [cD, d0, L0]
      rw [Nat.add_mul]
      omega
    exact Nat.le_trans hraw (Nat.le_trans hsq (Nat.le_trans hquad hfinal))
  exact ⟨⟨hWF, heval⟩, hsz_bound, hdep_bound⟩

/-! ## Section 3: Lifted Pyramid Generation `PyrGen(h, m)` & `O(h · log m)` Upper Bound -/

/-- Total number of Boolean input variables in `PyrGen(h, m)`:
`h * m` source variables + `tri (h - 1) * m^3` rule variables + `m` root-output variables. -/
def pyrGenVars (h m : Nat) : Nat :=
  h * m + tri (h - 1) * m ^ 3 + m

/-- `pyrGenVars h m` is strictly positive whenever `1 ≤ h` and `1 ≤ m`. -/
theorem pyrGenVars_pos {h m : Nat} (_hh : 1 ≤ h) (hm : 1 ≤ m) : 0 < pyrGenVars h m := by
  dsimp only [pyrGenVars]
  have : 1 ≤ m := hm
  omega

/-- Source variable `(c, j)` at bottom row `h - 1` inside `Fin (pyrGenVars h m)`. -/
def pyrSrcVar (h m : Nat) (c : Fin h) (j : Fin m) : Fin (pyrGenVars h m) :=
  ⟨c.val * m + j.val, by
    have h1 : c.val * m + j.val < (c.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (c.val + 1) * m ≤ h * m := Nat.mul_le_mul_right m c.isLt
    dsimp only [pyrGenVars]; omega⟩

/-- Internal rule variable `(r, c, jL, jR, j)` (`r + 1 < h`, `c ≤ r`) inside `Fin (pyrGenVars h m)`. -/
def pyrRuleVar (h m r c : Nat) (hr : r + 1 < h) (hc : c ≤ r)
    (jL jR j : Fin m) : Fin (pyrGenVars h m) :=
  let v := pyrIdx (h - 1) r c (by omega) hc
  let offset := jL.val * m * m + jR.val * m + j.val
  ⟨h * m + v.val * m ^ 3 + offset, by
    have hoff : offset < m ^ 3 := by
      have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hm3 : m ^ 3 = m * m * m := by simp [Nat.pow_succ, Nat.mul_assoc]
      rw [hm3]
      calc offset < jL.val * m * m + jR.val * m + m := by dsimp only [offset]; omega
        _ = jL.val * m * m + (jR.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        _ ≤ jL.val * m * m + m * m := Nat.add_le_add_left (Nat.mul_le_mul_right m jR.isLt) _
        _ = (jL.val + 1) * (m * m) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        _ ≤ m * (m * m) := Nat.mul_le_mul_right _ jL.isLt
        _ = m * m * m := (Nat.mul_assoc m m m).symm
    have hv1 : v.val * m ^ 3 + offset < (v.val + 1) * m ^ 3 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hv2 : (v.val + 1) * m ^ 3 ≤ tri (h - 1) * m ^ 3 :=
      Nat.mul_le_mul_right _ v.isLt
    dsimp only [pyrGenVars]; omega⟩

/-- Root output variable `rootOut(j)` inside `Fin (pyrGenVars h m)`. -/
def pyrRootVar (h m : Nat) (j : Fin m) : Fin (pyrGenVars h m) :=
  ⟨h * m + tri (h - 1) * m ^ 3 + j.val, by dsimp only [pyrGenVars]; omega⟩

private theorem pyrSrcVar_inj {h m : Nat} {c₁ c₂ : Fin h} {j₁ j₂ : Fin m}
    (heq : pyrSrcVar h m c₁ j₁ = pyrSrcVar h m c₂ j₂) : c₁ = c₂ ∧ j₁ = j₂ := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  have hv := congrArg Fin.val heq
  dsimp only [pyrSrcVar] at hv
  have hdiv : (c₁.val * m + j₁.val) / m = c₁.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j₁.isLt, Nat.add_zero]
  have hdiv2 : (c₂.val * m + j₂.val) / m = c₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero]
  have hmod : (c₁.val * m + j₁.val) % m = j₁.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.isLt]
  have hmod2 : (c₂.val * m + j₂.val) % m = j₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.isLt]
  exact ⟨Fin.ext (by rw [← hdiv, hv, hdiv2]), Fin.ext (by rw [← hmod, hv, hmod2])⟩

private theorem pyrRootVar_inj {h m : Nat} {j₁ j₂ : Fin m}
    (heq : pyrRootVar h m j₁ = pyrRootVar h m j₂) : j₁ = j₂ := by
  have hv := congrArg Fin.val heq
  dsimp only [pyrRootVar] at hv
  exact Fin.ext (by omega)

private theorem pyrRuleVar_inj {h m r₁ c₁ r₂ c₂ : Nat}
    {hr₁ : r₁ + 1 < h} {hc₁ : c₁ ≤ r₁} {hr₂ : r₂ + 1 < h} {hc₂ : c₂ ≤ r₂}
    {jL₁ jR₁ j₁ jL₂ jR₂ j₂ : Fin m}
    (heq : pyrRuleVar h m r₁ c₁ hr₁ hc₁ jL₁ jR₁ j₁ =
      pyrRuleVar h m r₂ c₂ hr₂ hc₂ jL₂ jR₂ j₂) :
    r₁ = r₂ ∧ c₁ = c₂ ∧ jL₁ = jL₂ ∧ jR₁ = jR₂ ∧ j₁ = j₂ := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  have hm3_pos : 0 < m ^ 3 := Nat.pow_pos hm
  have hv := congrArg Fin.val heq
  dsimp only [pyrRuleVar] at hv
  have hv' : (pyrIdx (h - 1) r₁ c₁ (by omega) hc₁).val * m ^ 3 +
      (jL₁.val * m * m + jR₁.val * m + j₁.val) =
      (pyrIdx (h - 1) r₂ c₂ (by omega) hc₂).val * m ^ 3 +
      (jL₂.val * m * m + jR₂.val * m + j₂.val) := by omega
  have hoff_lt : ∀ a b e : Fin m, a.val * m * m + b.val * m + e.val < m ^ 3 := by
    intro a b e
    have hm3 : m ^ 3 = m * m * m := by simp [Nat.pow_succ, Nat.mul_assoc]
    rw [hm3]
    calc a.val * m * m + b.val * m + e.val
        < a.val * m * m + b.val * m + m := by omega
      _ = a.val * m * m + (b.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      _ ≤ a.val * m * m + m * m := Nat.add_le_add_left (Nat.mul_le_mul_right m b.isLt) _
      _ = (a.val + 1) * (m * m) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      _ ≤ m * (m * m) := Nat.mul_le_mul_right _ a.isLt
      _ = m * m * m := (Nat.mul_assoc m m m).symm
  have hdiv_v : ∀ (v : Nat) (a b e : Fin m),
      (v * m ^ 3 + (a.val * m * m + b.val * m + e.val)) / m ^ 3 = v := by
    intro v a b e
    rw [Nat.mul_comm, Nat.mul_add_div hm3_pos, Nat.div_eq_of_lt (hoff_lt a b e), Nat.add_zero]
  have hvEq : pyrIdx (h - 1) r₁ c₁ (by omega) hc₁ = pyrIdx (h - 1) r₂ c₂ (by omega) hc₂ := by
    apply Fin.ext
    calc (pyrIdx (h - 1) r₁ c₁ (by omega) hc₁).val
        = ((pyrIdx (h - 1) r₁ c₁ (by omega) hc₁).val * m ^ 3 +
            (jL₁.val * m * m + jR₁.val * m + j₁.val)) / m ^ 3 :=
          (hdiv_v _ jL₁ jR₁ j₁).symm
      _ = ((pyrIdx (h - 1) r₂ c₂ (by omega) hc₂).val * m ^ 3 +
            (jL₂.val * m * m + jR₂.val * m + j₂.val)) / m ^ 3 :=
          congrArg (· / m ^ 3) hv'
      _ = (pyrIdx (h - 1) r₂ c₂ (by omega) hc₂).val :=
          hdiv_v _ jL₂ jR₂ j₂
  obtain ⟨rfl, rfl⟩ := pyrIdx_inj hvEq
  have hoff_eq : jL₁.val * m * m + jR₁.val * m + j₁.val =
      jL₂.val * m * m + jR₂.val * m + j₂.val := by
    have : (pyrIdx (h - 1) r₁ c₁ (by omega) hc₁).val * m ^ 3 =
        (pyrIdx (h - 1) r₁ c₁ (by omega) hc₁).val * m ^ 3 := rfl
    omega
  have hm2_pos : 0 < m * m := Nat.mul_pos hm hm
  have hoff2_lt : ∀ b e : Fin m, b.val * m + e.val < m * m := by
    intro b e
    calc b.val * m + e.val < b.val * m + m := by omega
      _ = (b.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * m := Nat.mul_le_mul_right m b.isLt
  have hL : jL₁ = jL₂ := Fin.ext (by
    have h1 : (jL₁.val * (m * m) + (jR₁.val * m + j₁.val)) / (m * m) = jL₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hm2_pos, Nat.div_eq_of_lt (hoff2_lt jR₁ j₁), Nat.add_zero]
    have h2 : (jL₂.val * (m * m) + (jR₂.val * m + j₂.val)) / (m * m) = jL₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hm2_pos, Nat.div_eq_of_lt (hoff2_lt jR₂ j₂), Nat.add_zero]
    have hre : jL₁.val * (m * m) + (jR₁.val * m + j₁.val) =
        jL₂.val * (m * m) + (jR₂.val * m + j₂.val) := by
      calc jL₁.val * (m * m) + (jR₁.val * m + j₁.val)
          = jL₁.val * m * m + jR₁.val * m + j₁.val := by ac_rfl
        _ = jL₂.val * m * m + jR₂.val * m + j₂.val := hoff_eq
        _ = jL₂.val * (m * m) + (jR₂.val * m + j₂.val) := by ac_rfl
    rw [← h1, hre, h2])
  subst hL
  have hre2 : jR₁.val * m + j₁.val = jR₂.val * m + j₂.val := by omega
  have hR : jR₁ = jR₂ := Fin.ext (by
    have h1 : (jR₁.val * m + j₁.val) / m = jR₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j₁.isLt, Nat.add_zero]
    have h2 : (jR₂.val * m + j₂.val) / m = jR₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero]
    rw [← h1, hre2, h2])
  subst hR
  exact ⟨rfl, rfl, rfl, rfl, Fin.ext (by omega)⟩

/-- Bottom-up generation predicate `pyrGenNodeEval`: node `(r, c)` generates value `j` under `z`.
Parameterized by upward height `d` above bottom row `h - 1` (`r = (h - 1) - d`). -/
def pyrGenNodeEval (h m : Nat) (hh : 1 ≤ h) (z : Assignment (pyrGenVars h m)) :
    (d : Nat) → d < h → (c : Nat) → c ≤ (h - 1) - d → Fin m → Bool
  | 0, _, c, hc, j =>
      z (pyrSrcVar h m ⟨c, by omega⟩ j)
  | d + 1, hd, c, hc, j =>
      let r := (h - 1) - (d + 1)
      have hr : r + 1 < h := by dsimp only [r]; omega
      have hcr : c ≤ r := hc
      (List.finRange m).any fun jL =>
        (List.finRange m).any fun jR =>
          pyrGenNodeEval h m hh z d (by omega) c (by omega) jL &&
          pyrGenNodeEval h m hh z d (by omega) (c + 1) (by omega) jR &&
          z (pyrRuleVar h m r c hr hcr jL jR j)

/-- Monotone Boolean function `PyrGen(h, m)`: `∃ j, gen(root, j) ∧ z(rootOut j)`. -/
def pyrGenEval (h m : Nat) (hh : 1 ≤ h) (_hm : 1 ≤ m)
    (z : Assignment (pyrGenVars h m)) : Bool :=
  (List.finRange m).any fun j =>
    pyrGenNodeEval h m hh z (h - 1) (by omega) 0 (Nat.zero_le _) j &&
    z (pyrRootVar h m j)

/-- `pyrGenNodeEval` is monotone increasing in `z`. -/
private theorem pyrGenNodeEval_monotone (h m : Nat) (hh : 1 ≤ h)
    {z₁ z₂ : Assignment (pyrGenVars h m)}
    (hz : ∀ v : Fin (pyrGenVars h m), z₁ v = true → z₂ v = true) :
    ∀ (d : Nat) (hd : d < h) (c : Nat) (hc : c ≤ (h - 1) - d) (j : Fin m),
      pyrGenNodeEval h m hh z₁ d hd c hc j = true →
      pyrGenNodeEval h m hh z₂ d hd c hc j = true := by
  intro d
  induction d with
  | zero =>
      intro hd c hc j h1
      exact hz _ h1
  | succ d ih =>
      intro hd c hc j h1
      dsimp only [pyrGenNodeEval] at h1 ⊢
      obtain ⟨jL, hjL, hinner⟩ := List.any_eq_true.mp h1
      obtain ⟨jR, hjR, hterm⟩ := List.any_eq_true.mp hinner
      have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hterm
      have ⟨h1', h2'⟩ := Bool.and_eq_true_iff.mp h12
      exact List.any_eq_true.mpr ⟨jL, hjL, List.any_eq_true.mpr ⟨jR, hjR,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
          ⟨ih (by omega) c (by omega) jL h1', ih (by omega) (c + 1) (by omega) jR h2'⟩,
          hz _ h3⟩⟩⟩

/-- `pyrGenEval h m hh hm` is monotone increasing in `z`. -/
theorem pyrGenEval_monotone (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    {z₁ z₂ : Assignment (pyrGenVars h m)}
    (hz : ∀ v : Fin (pyrGenVars h m), z₁ v = true → z₂ v = true) :
    pyrGenEval h m hh hm z₁ = true → pyrGenEval h m hh hm z₂ = true := by
  intro h1
  dsimp only [pyrGenEval] at h1 ⊢
  obtain ⟨j, hj, hterm⟩ := List.any_eq_true.mp h1
  have ⟨hnode, hroot⟩ := Bool.and_eq_true_iff.mp hterm
  exact List.any_eq_true.mpr ⟨j, hj, Bool.and_eq_true_iff.mpr
    ⟨pyrGenNodeEval_monotone h m hh hz (h - 1) (by omega) 0 (Nat.zero_le _) j hnode,
     hz _ hroot⟩⟩

/-- Emit the conjunction wires `wL jL && wR jR && rule(jL, jR, j)` across `(jL, jR)`. -/
private def buildRuleTerms {h m : Nat} (r c : Nat) (hr : r + 1 < h) (hc : c ≤ r)
    (wL wR : Fin m → MonoWire (pyrGenVars h m)) (j : Fin m) :
    (b : MonoBuilder (pyrGenVars h m)) → (pairs : List (Fin m × Fin m)) →
    (∀ a, (wL a).valid b.gates.length = true) →
    (∀ a, (wR a).valid b.gates.length = true) →
    { p : MonoBuilder (pyrGenVars h m) × List (MonoWire (pyrGenVars h m)) //
      p.2.length = pairs.length ∧
      (∀ x ∈ p.2, x.valid p.1.gates.length = true) ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + 2 * pairs.length ∧
      (∀ (w : MonoWire (pyrGenVars h m)), w.valid b.gates.length = true →
        (∀ z : Assignment (pyrGenVars h m),
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ z : Assignment (pyrGenVars h m),
        (p.2.any fun x => x.eval z (evalMonoGates z p.1.gates [])) =
          pairs.any fun pr =>
            (wL pr.1).eval z (evalMonoGates z b.gates []) &&
            (wR pr.2).eval z (evalMonoGates z b.gates []) &&
            z (pyrRuleVar h m r c hr hc pr.1 pr.2 j)) ∧
      ∀ D : Nat,
        (∀ a, wireDepth (evalMonoGateDepths b.gates []) (wL a) ≤ D) →
        (∀ a, wireDepth (evalMonoGateDepths b.gates []) (wR a) ≤ D) →
        ∀ x ∈ p.2, wireDepth (evalMonoGateDepths p.1.gates []) x ≤ D + 2 }
  | b, [], _, _ => by
      refine ⟨(b, []), rfl, ?_, Nat.le_refl _, by simp,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, ?_⟩
      · intro _ h; cases h
      · intro _ _ _ _ h; cases h
  | b, (jL, jR) :: prs, hwL, hwR => by
      have hg1 : (MonoGate.and (wL jL) (wR jR)).valid b.gates.length = true :=
        Bool.and_eq_true_iff.mpr ⟨hwL jL, hwR jR⟩
      let e1 := b.emit (.and (wL jL) (wR jR)) hg1
      have he1 := b.emit_spec (.and (wL jL) (wR jR)) hg1
      let vRule : MonoWire (pyrGenVars h m) := .var (pyrRuleVar h m r c hr hc jL jR j)
      have hg2 : (MonoGate.and e1.2 vRule).valid e1.1.gates.length = true :=
        Bool.and_eq_true_iff.mpr ⟨he1.2.1, rfl⟩
      let e2 := e1.1.emit (.and e1.2 vRule) hg2
      have he2 := e1.1.emit_spec (.and e1.2 vRule) hg2
      have hlen01 : b.gates.length ≤ e1.1.gates.length := by rw [he1.1]; exact Nat.le_succ _
      have hlen12 : b.gates.length ≤ e2.1.gates.length := by
        rw [he2.1, he1.1]; exact Nat.le_add_right _ 2
      have hwL2 : ∀ a, (wL a).valid e2.1.gates.length = true := fun a =>
        MonoWire.valid_mono hlen12 (hwL a)
      have hwR2 : ∀ a, (wR a).valid e2.1.gates.length = true := fun a =>
        MonoWire.valid_mono hlen12 (hwR a)
      obtain ⟨⟨b3, rest⟩, hlen3, hval3, hmono3, hsz3, hpres3, hev3, hdep3⟩ :=
        buildRuleTerms r c hr hc wL wR j e2.1 prs hwL2 hwR2
      dsimp only at hlen3 hval3 hmono3 hsz3 hpres3 hev3 hdep3
      have hpres12 : ∀ (w : MonoWire (pyrGenVars h m)), w.valid b.gates.length = true →
          (∀ z : Assignment (pyrGenVars h m),
            w.eval z (evalMonoGates z e2.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
          wireDepth (evalMonoGateDepths e2.1.gates []) w =
            wireDepth (evalMonoGateDepths b.gates []) w := by
        intro w hwb
        have hwe1 : w.valid e1.1.gates.length = true := MonoWire.valid_mono hlen01 hwb
        exact ⟨fun z => (he2.2.2.1 z w hwe1).trans (he1.2.2.1 z w hwb),
          (he2.2.2.2.1 w hwe1).trans (he1.2.2.2.1 w hwb)⟩
      have hpres13 : ∀ (w : MonoWire (pyrGenVars h m)), w.valid b.gates.length = true →
          (∀ z : Assignment (pyrGenVars h m),
            w.eval z (evalMonoGates z b3.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
          wireDepth (evalMonoGateDepths b3.gates []) w =
            wireDepth (evalMonoGateDepths b.gates []) w := by
        intro w hwb
        have hwe2 : w.valid e2.1.gates.length = true := MonoWire.valid_mono hlen12 hwb
        exact ⟨fun z => ((hpres3 w hwe2).1 z).trans ((hpres12 w hwb).1 z),
          (hpres3 w hwe2).2.trans ((hpres12 w hwb).2)⟩
      refine ⟨(b3, e2.2 :: rest), by simp [hlen3], ?_, Nat.le_trans hlen12 hmono3, ?_, hpres13, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact MonoWire.valid_mono hmono3 he2.2.1
        · exact hval3 x hx'
      · have he1_len : e1.1.gates.length = b.gates.length + 1 := he1.1
        have he2_len : e2.1.gates.length = e1.1.gates.length + 1 := he2.1
        simp only [List.length_cons] at hsz3 ⊢; omega
      · intro z
        simp only [List.any_cons]
        rw [hev3 z]
        have he2_eq : e2.2.eval z (evalMonoGates z b3.gates []) =
            ((wL jL).eval z (evalMonoGates z b.gates []) &&
            (wR jR).eval z (evalMonoGates z b.gates []) &&
            z (pyrRuleVar h m r c hr hc jL jR j)) := by
          rw [(hpres3 e2.2 he2.2.1).1 z, he2.2.2.2.2.1 z]
          dsimp only [MonoGate.eval]
          rw [he1.2.2.2.2.1 z]
          rfl
        have hprs_eq : (prs.any fun pr =>
            (wL pr.1).eval z (evalMonoGates z e2.1.gates []) &&
            (wR pr.2).eval z (evalMonoGates z e2.1.gates []) &&
            z (pyrRuleVar h m r c hr hc pr.1 pr.2 j)) =
            (prs.any fun pr =>
              (wL pr.1).eval z (evalMonoGates z b.gates []) &&
              (wR pr.2).eval z (evalMonoGates z b.gates []) &&
              z (pyrRuleVar h m r c hr hc pr.1 pr.2 j)) :=
          congrArg (List.any prs) (funext fun pr => by
            rw [(hpres12 (wL pr.1) (hwL pr.1)).1 z, (hpres12 (wR pr.2) (hwR pr.2)).1 z])
        rw [he2_eq, hprs_eq]
      · intro D hDL hDR x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [(hpres3 e2.2 he2.2.1).2, he2.2.2.2.2.2]
          dsimp only [gateDepth]
          rw [he1.2.2.2.2.2]
          dsimp only [gateDepth, vRule]
          change max (max (wireDepth (evalMonoGateDepths b.gates []) (wL jL))
            (wireDepth (evalMonoGateDepths b.gates []) (wR jR)) + 1) 0 + 1 ≤ D + 2
          have h1 := hDL jL
          have h2 := hDR jR
          omega
        · refine hdep3 D (fun a => ?_) (fun a => ?_) x hx'
          · rw [(hpres12 (wL a) (hwL a)).2]; exact hDL a
          · rw [(hpres12 (wR a) (hwR a)).2]; exact hDR a

/-- Build wires for all `j : Fin m` at one internal node `(r, c)` (`≤ 3 * m^3` gates,
`+ Nat.log 2 (m^2 + 1) + 3` depth). -/
private def buildNodeSlotsAux {h m : Nat} (r c : Nat) (hr : r + 1 < h) (hc : c ≤ r)
    (wL wR : Fin m → MonoWire (pyrGenVars h m)) :
    (b : MonoBuilder (pyrGenVars h m)) → (js : List (Fin m)) →
    (∀ a, (wL a).valid b.gates.length = true) →
    (∀ a, (wR a).valid b.gates.length = true) →
    { p : MonoBuilder (pyrGenVars h m) × (Fin m → MonoWire (pyrGenVars h m)) //
      (∀ j, (p.2 j).valid p.1.gates.length = true) ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + js.length * (3 * m ^ 2) ∧
      (∀ (w : MonoWire (pyrGenVars h m)), w.valid b.gates.length = true →
        (∀ z : Assignment (pyrGenVars h m),
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ (z : Assignment (pyrGenVars h m)) (j : Fin m), j ∈ js →
        (p.2 j).eval z (evalMonoGates z p.1.gates []) =
          (List.finRange m).any fun jL =>
            (List.finRange m).any fun jR =>
              (wL jL).eval z (evalMonoGates z b.gates []) &&
              (wR jR).eval z (evalMonoGates z b.gates []) &&
              z (pyrRuleVar h m r c hr hc jL jR j)) ∧
      ∀ D : Nat,
        (∀ a, wireDepth (evalMonoGateDepths b.gates []) (wL a) ≤ D) →
        (∀ a, wireDepth (evalMonoGateDepths b.gates []) (wR a) ≤ D) →
        ∀ j ∈ js, wireDepth (evalMonoGateDepths p.1.gates []) (p.2 j) ≤
          D + (Nat.log 2 (m ^ 2 + 1) + 3) }
  | b, [], _, _ => by
      refine ⟨(b, fun _ => .const false), fun _ => rfl, Nat.le_refl _, by simp,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, ?_, ?_⟩
      · intro _ _ h; cases h
      · intro _ _ _ _ h; cases h
  | b, j :: js, hwL, hwR => by
      let allPairs : List (Fin m × Fin m) :=
        (List.finRange m).flatMap fun jL => (List.finRange m).map fun jR => (jL, jR)
      have hlen_pairs : allPairs.length = m ^ 2 := by
        dsimp only [allPairs]
        have hfl : ∀ l : List (Fin m),
            (l.flatMap fun jL => (List.finRange m).map fun jR => (jL, jR)).length = l.length * m := by
          intro l
          induction l with
          | nil => simp
          | cons a as ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_map,
                List.length_finRange, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        rw [hfl, List.length_finRange, Nat.pow_two]
      obtain ⟨⟨b1, terms⟩, hterms_len, hterms_val, hmono1, hsz1, hpres1, hev1, hdep1⟩ :=
        buildRuleTerms r c hr hc wL wR j b allPairs hwL hwR
      dsimp only at hterms_len hterms_val hmono1 hsz1 hpres1 hev1 hdep1
      obtain ⟨⟨b2, out_j⟩, hout_val, hmono2, hsz2, hpres2, hev2, hdep2⟩ :=
        b1.balancedOr terms hterms_val
      dsimp only at hout_val hmono2 hsz2 hpres2 hev2 hdep2
      have hlen12 : b.gates.length ≤ b2.gates.length := Nat.le_trans hmono1 hmono2
      have hwL2 : ∀ a, (wL a).valid b2.gates.length = true := fun a => MonoWire.valid_mono hlen12 (hwL a)
      have hwR2 : ∀ a, (wR a).valid b2.gates.length = true := fun a => MonoWire.valid_mono hlen12 (hwR a)
      obtain ⟨⟨b3, fn3⟩, hfn3_val, hmono3, hsz3, hpres3, hev3, hdep3⟩ :=
        buildNodeSlotsAux r c hr hc wL wR b2 js hwL2 hwR2
      dsimp only at hfn3_val hmono3 hsz3 hpres3 hev3 hdep3
      let fn : Fin m → MonoWire (pyrGenVars h m) := fun j' => if j' = j then out_j else fn3 j'
      have hpres12 : ∀ (w : MonoWire (pyrGenVars h m)), w.valid b.gates.length = true →
          (∀ z : Assignment (pyrGenVars h m),
            w.eval z (evalMonoGates z b2.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
          wireDepth (evalMonoGateDepths b2.gates []) w =
            wireDepth (evalMonoGateDepths b.gates []) w := by
        intro w hwb
        have hwe1 : w.valid b1.gates.length = true := MonoWire.valid_mono hmono1 hwb
        exact ⟨fun z => ((hpres2 w hwe1).1 z).trans ((hpres1 w hwb).1 z),
          (hpres2 w hwe1).2.trans ((hpres1 w hwb).2)⟩
      have hpres13 : ∀ (w : MonoWire (pyrGenVars h m)), w.valid b.gates.length = true →
          (∀ z : Assignment (pyrGenVars h m),
            w.eval z (evalMonoGates z b3.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
          wireDepth (evalMonoGateDepths b3.gates []) w =
            wireDepth (evalMonoGateDepths b.gates []) w := by
        intro w hwb
        have hwe2 : w.valid b2.gates.length = true := MonoWire.valid_mono hlen12 hwb
        exact ⟨fun z => ((hpres3 w hwe2).1 z).trans ((hpres12 w hwb).1 z),
          (hpres3 w hwe2).2.trans ((hpres12 w hwb).2)⟩
      refine ⟨(b3, fn), ?_, Nat.le_trans hlen12 hmono3, ?_, hpres13, ?_, ?_⟩
      · intro j'; dsimp only [fn]; split
        · exact MonoWire.valid_mono hmono3 hout_val
        · exact hfn3_val j'
      · rw [hlen_pairs] at hsz1 hterms_len
        rw [hterms_len] at hsz2
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsz3 ⊢
        omega
      · intro z j' hj'
        dsimp only [fn]
        by_cases hEq : j' = j
        · subst hEq; simp only [↓reduceIte]
          rw [(hpres3 out_j hout_val).1 z, hev2 z, hev1 z]
          dsimp only [allPairs]
          rw [List.any_flatMap]
          exact congrArg (List.any (List.finRange m)) (funext fun jL => by rw [List.any_map]; rfl)
        · simp only [hEq, ↓reduceIte]
          have hj'' : j' ∈ js := (List.mem_cons.mp hj').resolve_left hEq
          rw [hev3 z j' hj'']
          exact congrArg (List.any (List.finRange m)) (funext fun jL =>
            congrArg (List.any (List.finRange m)) (funext fun jR => by
              rw [(hpres12 (wL jL) (hwL jL)).1 z, (hpres12 (wR jR) (hwR jR)).1 z]))
      · intro D hDL hDR j' hj'
        dsimp only [fn]
        by_cases hEq : j' = j
        · subst hEq; simp only [↓reduceIte]
          rw [(hpres3 out_j hout_val).2]
          have hd1 := hdep1 D hDL hDR
          have hd2 := hdep2 (D + 2) hd1
          rw [hterms_len, hlen_pairs] at hd2
          omega
        · simp only [hEq, ↓reduceIte]
          have hj'' : j' ∈ js := (List.mem_cons.mp hj').resolve_left hEq
          refine hdep3 D (fun a => ?_) (fun a => ?_) j' hj''
          · rw [(hpres12 (wL a) (hwL a)).2]; exact hDL a
          · rw [(hpres12 (wR a) (hwR a)).2]; exact hDR a

/-- Build all nodes in row `r` (`c ≤ r`, `cs : List Nat`) at upward height `d + 1`. -/
private def buildPyrRowAux {h m : Nat} (hh : 1 ≤ h) (r : Nat) (hr : r + 1 < h)
    (prev : (c : Nat) → c ≤ r + 1 → Fin m → MonoWire (pyrGenVars h m)) :
    (b : MonoBuilder (pyrGenVars h m)) → (cs : List Nat) →
    (∀ c : Nat, c ∈ cs → c ≤ r) →
    (∀ c (hc : c ≤ r + 1) a, (prev c hc a).valid b.gates.length = true) →
    { p : MonoBuilder (pyrGenVars h m) × ((c : Nat) → c ≤ r → Fin m → MonoWire (pyrGenVars h m)) //
      (∀ c (hc : c ≤ r) j, (p.2 c hc j).valid p.1.gates.length = true) ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + cs.length * (3 * m ^ 3) ∧
      (∀ (w : MonoWire (pyrGenVars h m)), w.valid b.gates.length = true →
        (∀ z : Assignment (pyrGenVars h m),
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ (z : Assignment (pyrGenVars h m)) (c : Nat) (hc : c ≤ r) (j : Fin m),
        c ∈ cs →
        (p.2 c hc j).eval z (evalMonoGates z p.1.gates []) =
          (List.finRange m).any fun jL =>
            (List.finRange m).any fun jR =>
              (prev c (by omega) jL).eval z (evalMonoGates z b.gates []) &&
              (prev (c + 1) (by omega) jR).eval z (evalMonoGates z b.gates []) &&
              z (pyrRuleVar h m r c hr hc jL jR j)) ∧
      ∀ D : Nat,
        (∀ c (hc : c ≤ r + 1) a, wireDepth (evalMonoGateDepths b.gates []) (prev c hc a) ≤ D) →
        ∀ c (hc : c ≤ r) j, c ∈ cs →
          wireDepth (evalMonoGateDepths p.1.gates []) (p.2 c hc j) ≤
            D + (Nat.log 2 (m ^ 2 + 1) + 3) }
  | b, [], _, _ => by
      refine ⟨(b, fun _ _ _ => .const false), fun _ _ _ => rfl, Nat.le_refl _, by simp,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, ?_, ?_⟩
      · intro _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
  | b, c :: cs, hcs, hprev_val => by
      have hcr : c ≤ r := hcs c List.mem_cons_self
      obtain ⟨⟨b1, fn1⟩, hfn1_val, hmono1, hsz1, hpres1, hev1, hdep1⟩ :=
        buildNodeSlotsAux r c hr hcr (prev c (by omega)) (prev (c + 1) (by omega))
          b (List.finRange m) (fun a => hprev_val c (by omega) a)
          (fun a => hprev_val (c + 1) (by omega) a)
      dsimp only at hfn1_val hmono1 hsz1 hpres1 hev1 hdep1
      have hprev1 : ∀ c' (hc' : c' ≤ r + 1) a, (prev c' hc' a).valid b1.gates.length = true :=
        fun c' hc' a => MonoWire.valid_mono hmono1 (hprev_val c' hc' a)
      obtain ⟨⟨b2, fn2⟩, hfn2_val, hmono2, hsz2, hpres2, hev2, hdep2⟩ :=
        buildPyrRowAux hh r hr prev b1 cs (fun c' h2 => hcs c' (List.mem_cons_of_mem _ h2)) hprev1
      dsimp only at hfn2_val hmono2 hsz2 hpres2 hev2 hdep2
      let fn : (c' : Nat) → c' ≤ r → Fin m → MonoWire (pyrGenVars h m) := fun c' hc' j =>
        if c' = c then fn1 j else fn2 c' hc' j
      have hpres12 : ∀ (w : MonoWire (pyrGenVars h m)), w.valid b.gates.length = true →
          (∀ z : Assignment (pyrGenVars h m),
            w.eval z (evalMonoGates z b2.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
          wireDepth (evalMonoGateDepths b2.gates []) w =
            wireDepth (evalMonoGateDepths b.gates []) w := by
        intro w hwb
        have hwe1 : w.valid b1.gates.length = true := MonoWire.valid_mono hmono1 hwb
        exact ⟨fun z => ((hpres2 w hwe1).1 z).trans ((hpres1 w hwb).1 z),
          (hpres2 w hwe1).2.trans ((hpres1 w hwb).2)⟩
      refine ⟨(b2, fn), ?_, Nat.le_trans hmono1 hmono2, ?_, hpres12, ?_, ?_⟩
      · intro c' hc' j; dsimp only [fn]; split
        · exact MonoWire.valid_mono hmono2 (hfn1_val j)
        · exact hfn2_val c' hc' j
      · rw [List.length_finRange] at hsz1
        have hm3 : m * (3 * m ^ 2) = 3 * m ^ 3 := by
          rw [show m ^ 3 = m * m ^ 2 from by rw [Nat.pow_succ, Nat.mul_comm]]
          ac_rfl
        rw [hm3] at hsz1
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsz2 ⊢
        omega
      · intro z c' hc' j hc'_mem
        dsimp only [fn]
        by_cases hEq : c' = c
        · subst hEq; simp only [↓reduceIte]
          rw [(hpres2 (fn1 j) (hfn1_val j)).1 z]
          exact hev1 z j (List.mem_finRange j)
        · simp only [hEq, ↓reduceIte]
          have hc'' : c' ∈ cs := (List.mem_cons.mp hc'_mem).resolve_left hEq
          rw [hev2 z c' hc' j hc'']
          exact congrArg (List.any (List.finRange m)) (funext fun jL =>
            congrArg (List.any (List.finRange m)) (funext fun jR => by
              rw [(hpres1 (prev c' (by omega) jL) (hprev_val c' (by omega) jL)).1 z,
                (hpres1 (prev (c' + 1) (by omega) jR) (hprev_val (c' + 1) (by omega) jR)).1 z]))
      · intro D hD c' hc' j hc'_mem
        dsimp only [fn]
        by_cases hEq : c' = c
        · subst hEq; simp only [↓reduceIte]
          rw [(hpres2 (fn1 j) (hfn1_val j)).2]
          exact hdep1 D (fun a => hD c' (by omega) a) (fun a => hD (c' + 1) (by omega) a)
            j (List.mem_finRange j)
        · simp only [hEq, ↓reduceIte]
          have hc'' : c' ∈ cs := (List.mem_cons.mp hc'_mem).resolve_left hEq
          refine hdep2 D (fun c₀ hc₀ a => ?_) c' hc' j hc''
          rw [(hpres1 (prev c₀ hc₀ a) (hprev_val c₀ hc₀ a)).2]
          exact hD c₀ hc₀ a

/-- Build all layers `0 .. d` upward from bottom sources (`r = h - 1`) to row `(h - 1) - d`. -/
private def buildPyrLayersAux (h m : Nat) (hh : 1 ≤ h) :
    (d : Nat) → (hd : d < h) →
    { p : MonoBuilder (pyrGenVars h m) ×
        ((c : Nat) → c ≤ (h - 1) - d → Fin m → MonoWire (pyrGenVars h m)) //
      (∀ c hc j, (p.2 c hc j).valid p.1.gates.length = true) ∧
      p.1.gates.length ≤ (tri (h - 1) - tri ((h - 1) - d)) * (3 * m ^ 3) ∧
      (∀ (z : Assignment (pyrGenVars h m)) (c : Nat) (hc : c ≤ (h - 1) - d) (j : Fin m),
        (p.2 c hc j).eval z (evalMonoGates z p.1.gates []) =
          pyrGenNodeEval h m hh z d hd c hc j) ∧
      ∀ c hc j, wireDepth (evalMonoGateDepths p.1.gates []) (p.2 c hc j) ≤
        d * (Nat.log 2 (m ^ 2 + 1) + 3) }
  | 0, hd =>
      let fn : (c : Nat) → c ≤ (h - 1) - 0 → Fin m → MonoWire (pyrGenVars h m) :=
        fun c hc j => .var (pyrSrcVar h m ⟨c, by omega⟩ j)
      ⟨(MonoBuilder.empty (pyrGenVars h m), fn),
        fun _ _ _ => rfl, by dsimp only [MonoBuilder.empty]; simp,
        fun _ _ _ _ => rfl, fun _ _ _ => by simp [fn, wireDepth]⟩
  | d + 1, hd => by
      obtain ⟨⟨b_prev, prev⟩, hprev_val, hprev_sz, hprev_ev, hprev_dep⟩ :=
        buildPyrLayersAux h m hh d (by omega)
      dsimp only at hprev_val hprev_sz hprev_ev hprev_dep
      let r := (h - 1) - (d + 1)
      have hr : r + 1 < h := by dsimp only [r]; omega
      have hprev' : ∀ c (hc : c ≤ r + 1) a, (prev c (by dsimp only [r] at hc; omega) a).valid
          b_prev.gates.length = true := fun c hc a => hprev_val c (by dsimp only [r] at hc; omega) a
      let prevWrapped : (c : Nat) → c ≤ r + 1 → Fin m → MonoWire (pyrGenVars h m) :=
        fun c hc a => prev c (by dsimp only [r] at hc; omega) a
      let cs := List.range (r + 1)
      obtain ⟨⟨b2, fn2⟩, hfn2_val, _, hsz2, hpres2, hev2, hdep2⟩ :=
        buildPyrRowAux hh r hr prevWrapped b_prev cs
          (fun c hc => by have := List.mem_range.mp hc; omega) hprev'
      dsimp only at hfn2_val hsz2 hpres2 hev2 hdep2
      refine ⟨(b2, fn2), hfn2_val, ?_, ?_, ?_⟩
      · have hsz_prev : b_prev.gates.length ≤ (tri (h - 1) - tri ((h - 1) - d)) * (3 * m ^ 3) :=
          hprev_sz
        have hsz_row : b2.gates.length ≤ b_prev.gates.length + (r + 1) * (3 * m ^ 3) := by
          simpa [cs] using hsz2
        have htri_step : tri ((h - 1) - d) = tri r + (r + 1) := by
          have : (h - 1) - d = r + 1 := by dsimp only [r]; omega
          rw [this, tri_succ]
        have htri_le : tri ((h - 1) - d) ≤ tri (h - 1) := tri_mono (by omega)
        have htri_sub : (tri (h - 1) - tri r) = (tri (h - 1) - tri ((h - 1) - d)) + (r + 1) := by
          omega
        rw [htri_sub, Nat.add_mul]
        calc b2.gates.length
            ≤ b_prev.gates.length + (r + 1) * (3 * m ^ 3) := hsz_row
          _ ≤ (tri (h - 1) - tri ((h - 1) - d)) * (3 * m ^ 3) + (r + 1) * (3 * m ^ 3) :=
              Nat.add_le_add_right hsz_prev _
      · intro z c hc j
        have hc_mem : c ∈ cs := List.mem_range.mpr (by dsimp only [r] at hc ⊢; omega)
        rw [hev2 z c hc j hc_mem]
        dsimp only [pyrGenNodeEval, prevWrapped]
        exact congrArg (List.any (List.finRange m)) (funext fun jL =>
          congrArg (List.any (List.finRange m)) (funext fun jR => by
            rw [hprev_ev z c (by omega) jL, hprev_ev z (c + 1) (by omega) jR]))
      · intro c hc j
        have hc_mem : c ∈ cs := List.mem_range.mpr (by dsimp only [r] at hc ⊢; omega)
        have h1 := hdep2 (d * (Nat.log 2 (m ^ 2 + 1) + 3))
          (fun c' hc' a => hprev_dep c' (by dsimp only [r] at hc'; omega) a) c hc j hc_mem
        rw [Nat.add_mul, Nat.one_mul]
        exact h1

/-- Emit root-output conjunction wires `w_top j && rootOut j` over `js : List (Fin m)`. -/
private def buildRootAndAux (h m : Nat) (wTop : Fin m → MonoWire (pyrGenVars h m)) :
    (b : MonoBuilder (pyrGenVars h m)) → (js : List (Fin m)) →
    (∀ j, (wTop j).valid b.gates.length = true) →
    { p : MonoBuilder (pyrGenVars h m) × List (MonoWire (pyrGenVars h m)) //
      p.2.length = js.length ∧
      (∀ x ∈ p.2, x.valid p.1.gates.length = true) ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + js.length ∧
      (∀ (w : MonoWire (pyrGenVars h m)), w.valid b.gates.length = true →
        (∀ z : Assignment (pyrGenVars h m),
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ z : Assignment (pyrGenVars h m),
        (p.2.any fun x => x.eval z (evalMonoGates z p.1.gates [])) =
          js.any fun j => (wTop j).eval z (evalMonoGates z b.gates []) && z (pyrRootVar h m j)) ∧
      ∀ D : Nat, (∀ j, wireDepth (evalMonoGateDepths b.gates []) (wTop j) ≤ D) →
        ∀ x ∈ p.2, wireDepth (evalMonoGateDepths p.1.gates []) x ≤ D + 1 }
  | b, [], _ => by
      refine ⟨(b, []), rfl, ?_, Nat.le_refl _, Nat.le_refl _,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, ?_⟩
      · intro _ h; cases h
      · intro _ _ _ h; cases h
  | b, j :: js, hwTop => by
      let vRoot : MonoWire (pyrGenVars h m) := .var (pyrRootVar h m j)
      have hg : (MonoGate.and (wTop j) vRoot).valid b.gates.length = true :=
        Bool.and_eq_true_iff.mpr ⟨hwTop j, rfl⟩
      let e := b.emit (.and (wTop j) vRoot) hg
      have he := b.emit_spec (.and (wTop j) vRoot) hg
      have hlen1 : b.gates.length ≤ e.1.gates.length := by rw [he.1]; exact Nat.le_succ _
      have hwTop1 : ∀ a, (wTop a).valid e.1.gates.length = true := fun a =>
        MonoWire.valid_mono hlen1 (hwTop a)
      obtain ⟨⟨b2, rest⟩, hlen2, hval2, hmono2, hsz2, hpres2, hev2, hdep2⟩ :=
        buildRootAndAux h m wTop e.1 js hwTop1
      dsimp only at hlen2 hval2 hmono2 hsz2 hpres2 hev2 hdep2
      have hpres12 : ∀ (w : MonoWire (pyrGenVars h m)), w.valid b.gates.length = true →
          (∀ z : Assignment (pyrGenVars h m),
            w.eval z (evalMonoGates z b2.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
          wireDepth (evalMonoGateDepths b2.gates []) w =
            wireDepth (evalMonoGateDepths b.gates []) w := by
        intro w hwb
        have hwe1 : w.valid e.1.gates.length = true := MonoWire.valid_mono hlen1 hwb
        exact ⟨fun z => ((hpres2 w hwe1).1 z).trans (he.2.2.1 z w hwb),
          (hpres2 w hwe1).2.trans (he.2.2.2.1 w hwb)⟩
      refine ⟨(b2, e.2 :: rest), by simp [hlen2], ?_, Nat.le_trans hlen1 hmono2, ?_, hpres12, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact MonoWire.valid_mono hmono2 he.2.1
        · exact hval2 x hx'
      · have he1 : e.1.gates.length = b.gates.length + 1 := he.1
        simp only [List.length_cons] at hsz2 ⊢; omega
      · intro z
        simp only [List.any_cons]
        rw [hev2 z]
        have he2_eq : e.2.eval z (evalMonoGates z b2.gates []) =
            ((wTop j).eval z (evalMonoGates z b.gates []) && z (pyrRootVar h m j)) := by
          rw [(hpres2 e.2 he.2.1).1 z, he.2.2.2.2.1 z]
          rfl
        have hjs_eq : (js.any fun a =>
            (wTop a).eval z (evalMonoGates z e.1.gates []) && z (pyrRootVar h m a)) =
            (js.any fun a =>
              (wTop a).eval z (evalMonoGates z b.gates []) && z (pyrRootVar h m a)) :=
          congrArg (List.any js) (funext fun a => by rw [he.2.2.1 z (wTop a) (hwTop a)])
        rw [he2_eq, hjs_eq]
      · intro D hD x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [(hpres2 e.2 he.2.1).2, he.2.2.2.2.2]
          dsimp only [gateDepth, vRoot]
          change max (wireDepth (evalMonoGateDepths b.gates []) (wTop j)) 0 + 1 ≤ D + 1
          have h1 := hD j
          omega
        · refine hdep2 D (fun a => ?_) x hx'
          rw [he.2.2.2.1 (wTop a) (hwTop a)]
          exact hD a

/-- Explicit monotone circuit computing `pyrGenEval h m hh hm` in polynomial size
`≤ 3 * tri (h - 1) * m^3 + 2 * m` and depth `≤ O(h * (log m + 1))`. -/
def pyrGenCircuit (h m : Nat) (hh : 1 ≤ h) (_hm : 1 ≤ m) :
    MonotoneCircuit (pyrGenVars h m) :=
  let top := buildPyrLayersAux h m hh (h - 1) (Nat.sub_lt hh Nat.zero_lt_one)
  let rootAnd := buildRootAndAux h m (top.1.2 0 (Nat.zero_le _)) top.1.1 (List.finRange m)
    (fun j => top.2.1 0 (Nat.zero_le _) j)
  let rootOr := rootAnd.1.1.balancedOr rootAnd.1.2 rootAnd.2.2.1
  rootOr.1.1.toCircuit rootOr.1.2

/-- Specification of `pyrGenCircuit`: well-formed, computes `pyrGenEval h m`, linear-in-`pyrGenVars`
size, and `O(h · (log m + 1))` depth. -/
theorem pyrGenCircuit_spec (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    let C := pyrGenCircuit h m hh hm
    C.WellFormed ∧
    (∀ z : Assignment (pyrGenVars h m), C.eval z = pyrGenEval h m hh hm z) ∧
    C.size ≤ 3 * tri (h - 1) * m ^ 3 + 2 * m ∧
    circuitDepth C ≤
      (h - 1) * (Nat.log 2 (m ^ 2 + 1) + 3) + (Nat.log 2 (m + 1) + 2) := by
  let top := buildPyrLayersAux h m hh (h - 1) (Nat.sub_lt hh Nat.zero_lt_one)
  let rootAnd := buildRootAndAux h m (top.1.2 0 (Nat.zero_le _)) top.1.1 (List.finRange m)
    (fun j => top.2.1 0 (Nat.zero_le _) j)
  let rootOr := rootAnd.1.1.balancedOr rootAnd.1.2 rootAnd.2.2.1
  change (rootOr.1.1.toCircuit rootOr.1.2).WellFormed ∧
    (∀ z, (rootOr.1.1.toCircuit rootOr.1.2).eval z = pyrGenEval h m hh hm z) ∧
    (rootOr.1.1.toCircuit rootOr.1.2).size ≤ 3 * tri (h - 1) * m ^ 3 + 2 * m ∧
    circuitDepth (rootOr.1.1.toCircuit rootOr.1.2) ≤
      (h - 1) * (Nat.log 2 (m ^ 2 + 1) + 3) + (Nat.log 2 (m + 1) + 2)
  refine ⟨rootOr.1.1.toCircuit_wellFormed rootOr.1.2 rootOr.2.1, ?_, ?_, ?_⟩
  · intro z
    dsimp only [MonoBuilder.toCircuit, MonotoneCircuit.eval, pyrGenEval]
    rw [rootOr.2.2.2.2.2.1 z, rootAnd.2.2.2.2.2.2.1 z]
    exact congrArg (List.any (List.finRange m)) (funext fun j => by
      rw [top.2.2.2.1 z 0 (Nat.zero_le _) j])
  · have h1 : top.1.1.gates.length ≤ 3 * tri (h - 1) * m ^ 3 := by
      have htri0 : tri ((h - 1) - (h - 1)) = 0 := by simp [tri]
      calc top.1.1.gates.length
          ≤ (tri (h - 1) - tri ((h - 1) - (h - 1))) * (3 * m ^ 3) := top.2.2.1
        _ = 3 * tri (h - 1) * m ^ 3 := by rw [htri0, Nat.sub_zero]; ac_rfl
    have h2 : rootAnd.1.1.gates.length ≤ top.1.1.gates.length + m := by
      calc rootAnd.1.1.gates.length ≤ top.1.1.gates.length + (List.finRange m).length := rootAnd.2.2.2.2.1
        _ = top.1.1.gates.length + m := by rw [List.length_finRange]
    have h3 : rootOr.1.1.gates.length ≤ rootAnd.1.1.gates.length + m := by
      calc rootOr.1.1.gates.length ≤ rootAnd.1.1.gates.length + rootAnd.1.2.length := rootOr.2.2.2.1
        _ = rootAnd.1.1.gates.length + m := by rw [rootAnd.2.1]; simp
    dsimp only [MonoBuilder.toCircuit, MonotoneCircuit.size]
    change rootOr.1.1.gates.length ≤ 3 * tri (h - 1) * m ^ 3 + 2 * m
    omega
  · have hd := rootOr.2.2.2.2.2.2 ((h - 1) * (Nat.log 2 (m ^ 2 + 1) + 3) + 1)
      (rootAnd.2.2.2.2.2.2.2 ((h - 1) * (Nat.log 2 (m ^ 2 + 1) + 3))
        (fun j => top.2.2.2.2 0 (Nat.zero_le _) j))
    have hlen' : rootAnd.1.2.length = m := rootAnd.2.1.trans List.length_finRange
    have hd' : wireDepth (evalMonoGateDepths rootOr.1.1.gates []) rootOr.1.2 ≤
        (h - 1) * (Nat.log 2 (m ^ 2 + 1) + 3) + 1 + (Nat.log 2 (m + 1) + 1) := by
      calc wireDepth (evalMonoGateDepths rootOr.1.1.gates []) rootOr.1.2
          ≤ (h - 1) * (Nat.log 2 (m ^ 2 + 1) + 3) + 1 +
              (Nat.log 2 (rootAnd.1.2.length + 1) + 1) := hd
        _ = (h - 1) * (Nat.log 2 (m ^ 2 + 1) + 3) + 1 + (Nat.log 2 (m + 1) + 1) := by rw [hlen']
    change wireDepth (evalMonoGateDepths rootOr.1.1.gates []) rootOr.1.2 ≤ _
    omega

/-! ### Alice & Bob Encodings & Bridge to `pebIndCNF h m` -/

/-- Alice `1`-input for `PyrGen(h, m)` encoded from a pointer assignment `x : XDom (tri h) m`. -/
def pyrGenAliceInput (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (x : XDom (tri h) m) : Assignment (pyrGenVars h m) := fun u =>
  if h1 : u.val < h * m then
    let c : Fin h := ⟨u.val / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr h1⟩
    let j : Fin m := ⟨u.val % m, Nat.mod_lt _ (by omega)⟩
    decide (x (pyrIdx h (h - 1) c.val (by omega) (by omega)) = j)
  else if h2 : u.val < h * m + tri (h - 1) * m ^ 3 then
    let off := u.val - h * m
    let vIdx : Nat := off / m ^ 3
    let rem : Nat := off % m ^ 3
    let jL : Fin m := ⟨rem / (m * m), by
      have hrem : rem < m ^ 3 := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hm3 : m ^ 3 = m * (m * m) := by simp [Nat.pow_succ, Nat.mul_assoc]
      exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))).mpr (hm3 ▸ hrem)⟩
    let jR : Fin m := ⟨(rem % (m * m)) / m, by
      have hrem2 : rem % (m * m) < m * m := Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem2⟩
    let j : Fin m := ⟨(rem % (m * m)) % m, Nat.mod_lt _ (by omega)⟩
    (List.finRange (h - 1)).any fun r =>
      (List.finRange (r.val + 1)).any fun c =>
        decide (pyrIdx (h - 1) r.val c.val r.isLt (by omega) =
          ⟨vIdx, (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by omega)⟩) &&
        decide (x (pyrIdx h (r.val + 1) c.val (by omega) (by omega)) = jL) &&
        decide (x (pyrIdx h (r.val + 1) (c.val + 1) (by omega) (by omega)) = jR) &&
        decide (x (pyrIdx h r.val c.val (by omega) (by omega)) = j)
  else
    let j : Fin m :=
      ⟨u.val - (h * m + tri (h - 1) * m ^ 3), by have := u.isLt; dsimp [pyrGenVars] at *; omega⟩
    decide (x (pyrIdx h 0 0 hh (Nat.le_refl 0)) = j)

/-- Bob `0`-input for `PyrGen(h, m)` encoded from a table assignment `y : YDom (tri h) m`. -/
def pyrGenBobInput (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (y : YDom (tri h) m) : Assignment (pyrGenVars h m) := fun u =>
  if h1 : u.val < h * m then
    let c : Fin h := ⟨u.val / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr h1⟩
    let j : Fin m := ⟨u.val % m, Nat.mod_lt _ (by omega)⟩
    y (pyrIdx h (h - 1) c.val (by omega) (by omega)) j
  else if h2 : u.val < h * m + tri (h - 1) * m ^ 3 then
    let off := u.val - h * m
    let vIdx : Nat := off / m ^ 3
    let rem : Nat := off % m ^ 3
    let jL : Fin m := ⟨rem / (m * m), by
      have hrem : rem < m ^ 3 := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hm3 : m ^ 3 = m * (m * m) := by simp [Nat.pow_succ, Nat.mul_assoc]
      exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))).mpr (hm3 ▸ hrem)⟩
    let jR : Fin m := ⟨(rem % (m * m)) / m, by
      have hrem2 : rem % (m * m) < m * m := Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem2⟩
    let j : Fin m := ⟨(rem % (m * m)) % m, Nat.mod_lt _ (by omega)⟩
    !(List.finRange (h - 1)).any fun r =>
      (List.finRange (r.val + 1)).any fun c =>
        decide (pyrIdx (h - 1) r.val c.val r.isLt (by omega) =
          ⟨vIdx, (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by omega)⟩) &&
        y (pyrIdx h (r.val + 1) c.val (by omega) (by omega)) jL &&
        y (pyrIdx h (r.val + 1) (c.val + 1) (by omega) (by omega)) jR &&
        !y (pyrIdx h r.val c.val (by omega) (by omega)) j
  else
    let j : Fin m :=
      ⟨u.val - (h * m + tri (h - 1) * m ^ 3), by have := u.isLt; dsimp [pyrGenVars] at *; omega⟩
    !y (pyrIdx h 0 0 hh (Nat.le_refl 0)) j

private theorem pyrGenAliceInput_src {h m : Nat} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (x : XDom (tri h) m) (c : Fin h) (j : Fin m) :
    pyrGenAliceInput h m hh hm x (pyrSrcVar h m c j) =
      decide (x (pyrIdx h (h - 1) c.val (by omega) (by omega)) = j) := by
  have h1 : (pyrSrcVar h m c j).val < h * m := by
    dsimp only [pyrSrcVar]
    have ha : c.val * m + j.val < (c.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_right m c.isLt)
  dsimp only [pyrGenAliceInput]
  simp only [h1, ↓reduceDIte]
  have hc_val : (pyrSrcVar h m c j).val / m = c.val := by
    dsimp only [pyrSrcVar]
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hidx : pyrIdx h (h - 1)
      ((⟨(pyrSrcVar h m c j).val / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr h1⟩ : Fin h).val)
      (by omega) (by omega) = pyrIdx h (h - 1) c.val (by omega) (by omega) :=
    Fin.ext (by simp [pyrIdx, hc_val])
  have hj : (⟨(pyrSrcVar h m c j).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
    apply Fin.ext; dsimp only [pyrSrcVar]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [hidx, hj]

private theorem pyrGenAliceInput_rule_true {h m : Nat} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (x : XDom (tri h) m) (r c : Nat) (hr : r + 1 < h) (hc : c ≤ r) :
    pyrGenAliceInput h m hh hm x (pyrRuleVar h m r c hr hc
      (x (pyrIdx h (r + 1) c hr (by omega)))
      (x (pyrIdx h (r + 1) (c + 1) hr (by omega)))
      (x (pyrIdx h r c (by omega) hc))) = true := by
  let jL := x (pyrIdx h (r + 1) c hr (by omega))
  let jR := x (pyrIdx h (r + 1) (c + 1) hr (by omega))
  let j := x (pyrIdx h r c (by omega) hc)
  let u := pyrRuleVar h m r c hr hc jL jR j
  have hnot1 : ¬(u.val < h * m) := by dsimp only [u, pyrRuleVar]; omega
  have hlt2 : u.val < h * m + tri (h - 1) * m ^ 3 := by
    have hlt := u.isLt; dsimp only [u, pyrRuleVar] at hlt ⊢
    have hv := (pyrIdx (h - 1) r c (by omega) hc).isLt
    have hoff : jL.val * m * m + jR.val * m + j.val < m ^ 3 := by
      have hm3 : m ^ 3 = m * m * m := by simp [Nat.pow_succ, Nat.mul_assoc]
      rw [hm3]
      calc jL.val * m * m + jR.val * m + j.val
          < jL.val * m * m + jR.val * m + m := by omega
        _ = jL.val * m * m + (jR.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        _ ≤ jL.val * m * m + m * m := Nat.add_le_add_left (Nat.mul_le_mul_right m jR.isLt) _
        _ = (jL.val + 1) * (m * m) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        _ ≤ m * (m * m) := Nat.mul_le_mul_right _ jL.isLt
        _ = m * m * m := (Nat.mul_assoc m m m).symm
    have h1 : (pyrIdx (h - 1) r c (by omega) hc).val * m ^ 3 +
        (jL.val * m * m + jR.val * m + j.val) <
        ((pyrIdx (h - 1) r c (by omega) hc).val + 1) * m ^ 3 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : ((pyrIdx (h - 1) r c (by omega) hc).val + 1) * m ^ 3 ≤ tri (h - 1) * m ^ 3 :=
      Nat.mul_le_mul_right _ hv
    omega
  dsimp only [pyrGenAliceInput]
  have hcond1 : (u.val < h * m) = False := eq_false hnot1
  have hcond2 : (u.val < h * m + tri (h - 1) * m ^ 3) = True := eq_true hlt2
  dsimp only [u, jL, jR, j] at hcond1 hcond2
  simp only [hcond1, hcond2, ↓reduceDIte]
  have hoff_lt : jL.val * m * m + jR.val * m + j.val < m ^ 3 := by
    have hm3 : m ^ 3 = m * m * m := by simp [Nat.pow_succ, Nat.mul_assoc]
    rw [hm3]
    calc jL.val * m * m + jR.val * m + j.val
        < jL.val * m * m + jR.val * m + m := by omega
      _ = jL.val * m * m + (jR.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      _ ≤ jL.val * m * m + m * m := Nat.add_le_add_left (Nat.mul_le_mul_right m jR.isLt) _
      _ = (jL.val + 1) * (m * m) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      _ ≤ m * (m * m) := Nat.mul_le_mul_right _ jL.isLt
      _ = m * m * m := (Nat.mul_assoc m m m).symm
  have hoff_eq : u.val - h * m =
      (pyrIdx (h - 1) r c (by omega) hc).val * m ^ 3 +
        (jL.val * m * m + jR.val * m + j.val) := by
    dsimp only [u, pyrRuleVar]; omega
  have hv_eq : (u.val - h * m) / m ^ 3 = (pyrIdx (h - 1) r c (by omega) hc).val := by
    rw [hoff_eq, Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by omega)),
      Nat.div_eq_of_lt hoff_lt, Nat.add_zero]
  have hrem_eq : (u.val - h * m) % m ^ 3 = jL.val * m * m + jR.val * m + j.val := by
    rw [hoff_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_lt]
  have hrem2_lt : jR.val * m + j.val < m * m := by
    calc jR.val * m + j.val < jR.val * m + m := by omega
      _ = (jR.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * m := Nat.mul_le_mul_right m jR.isLt
  have hjL_eq : (⟨((u.val - h * m) % m ^ 3) / (m * m), by
      have hrem : (u.val - h * m) % m ^ 3 < m ^ 3 := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hm3 : m ^ 3 = m * (m * m) := by simp [Nat.pow_succ, Nat.mul_assoc]
      exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))).mpr (hm3 ▸ hrem)⟩ : Fin m) = jL := by
    apply Fin.ext
    change ((u.val - h * m) % m ^ 3) / (m * m) = jL.val
    rw [hrem_eq]
    have hre : jL.val * m * m + jR.val * m + j.val =
        jL.val * (m * m) + (jR.val * m + j.val) := by ac_rfl
    rw [hre, Nat.mul_comm jL.val _, Nat.mul_add_div (Nat.mul_pos (by omega) (by omega)),
      Nat.div_eq_of_lt hrem2_lt, Nat.add_zero]
  have hmod2_eq : ((u.val - h * m) % m ^ 3) % (m * m) = jR.val * m + j.val := by
    rw [hrem_eq]
    have hre : jL.val * m * m + jR.val * m + j.val =
        jL.val * (m * m) + (jR.val * m + j.val) := by ac_rfl
    rw [hre, Nat.mul_comm jL.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem2_lt]
  have hjR_eq : (⟨(((u.val - h * m) % m ^ 3) % (m * m)) / m, by
      have hrem2 : ((u.val - h * m) % m ^ 3) % (m * m) < m * m :=
        Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem2⟩ : Fin m) = jR := by
    apply Fin.ext
    change (((u.val - h * m) % m ^ 3) % (m * m)) / m = jR.val
    rw [hmod2_eq, Nat.mul_comm, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hj_eq : (⟨(((u.val - h * m) % m ^ 3) % (m * m)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
    apply Fin.ext
    change (((u.val - h * m) % m ^ 3) % (m * m)) % m = j.val
    rw [hmod2_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  refine List.any_eq_true.mpr ⟨⟨r, by omega⟩, List.mem_finRange _,
    List.any_eq_true.mpr ⟨⟨c, by dsimp; omega⟩, List.mem_finRange _, ?_⟩⟩
  have hvfin : (⟨(u.val - h * m) / m ^ 3,
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by omega)⟩ : Fin (tri (h - 1))) =
      pyrIdx (h - 1) r c (by omega) hc := Fin.ext hv_eq
  dsimp only [u, jL, jR, j] at hvfin hjL_eq hjR_eq hj_eq
  simp only [Bool.and_eq_true, decide_eq_true_eq, hvfin, hjL_eq, hjR_eq, hj_eq]
  exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩

private theorem pyrGenAliceInput_root {h m : Nat} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (x : XDom (tri h) m) (j : Fin m) :
    pyrGenAliceInput h m hh hm x (pyrRootVar h m j) =
      decide (x (pyrIdx h 0 0 hh (Nat.le_refl 0)) = j) := by
  let u := pyrRootVar h m j
  have h1 : ¬(u.val < h * m) := by dsimp only [u, pyrRootVar]; omega
  have h2 : ¬(u.val < h * m + tri (h - 1) * m ^ 3) := by dsimp only [u, pyrRootVar]; omega
  dsimp only [pyrGenAliceInput]
  dsimp only [u] at h1 h2
  simp only [h1, ↓reduceDIte, h2]
  have hj : (⟨u.val - (h * m + tri (h - 1) * m ^ 3),
      by have := u.isLt; dsimp [pyrGenVars] at *; omega⟩ : Fin m) = j := by
    apply Fin.ext; dsimp only [u, pyrRootVar]; omega
  rw [hj]

/-- Every Alice input `pyrGenAliceInput h m hh hm x` satisfies `pyrGenEval h m hh hm = true`. -/
theorem pyrGenEval_aliceInput (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (x : XDom (tri h) m) :
    pyrGenEval h m hh hm (pyrGenAliceInput h m hh hm x) = true := by
  have hnode : ∀ (d : Nat) (hd : d < h) (c : Nat) (hc : c ≤ (h - 1) - d),
      pyrGenNodeEval h m hh (pyrGenAliceInput h m hh hm x) d hd c hc
        (x (pyrIdx h ((h - 1) - d) c (by omega) hc)) = true := by
    intro d
    induction d with
    | zero =>
        intro hd c hc
        dsimp only [pyrGenNodeEval]
        rw [pyrGenAliceInput_src]
        exact decide_eq_true rfl
    | succ d ih =>
        intro hd c hc
        dsimp only [pyrGenNodeEval]
        let r := (h - 1) - (d + 1)
        let jL := x (pyrIdx h (r + 1) c (by dsimp only [r]; omega) (by dsimp only [r]; omega))
        let jR := x (pyrIdx h (r + 1) (c + 1) (by dsimp only [r]; omega) (by dsimp only [r]; omega))
        refine List.any_eq_true.mpr ⟨jL, List.mem_finRange jL,
          List.any_eq_true.mpr ⟨jR, List.mem_finRange jR, ?_⟩⟩
        have hL := ih (by omega) c (by omega)
        have hR := ih (by omega) (c + 1) (by omega)
        have hRule := pyrGenAliceInput_rule_true hh hm x r c (by dsimp only [r]; omega) hc
        have hL' : pyrGenNodeEval h m hh (pyrGenAliceInput h m hh hm x) d (by omega) c
            (by omega) jL = true := by
          have hidxL : pyrIdx h ((h - 1) - d) c (by omega) (by omega) =
              pyrIdx h (r + 1) c (by dsimp only [r]; omega) (by dsimp only [r]; omega) :=
            Fin.ext (by simp [pyrIdx, show (h - 1) - d = r + 1 from by dsimp only [r]; omega])
          dsimp only [jL]; rw [← hidxL]; exact hL
        have hR' : pyrGenNodeEval h m hh (pyrGenAliceInput h m hh hm x) d (by omega) (c + 1)
            (by omega) jR = true := by
          have hidxR : pyrIdx h ((h - 1) - d) (c + 1) (by omega) (by omega) =
              pyrIdx h (r + 1) (c + 1) (by dsimp only [r]; omega) (by dsimp only [r]; omega) :=
            Fin.ext (by simp [pyrIdx, show (h - 1) - d = r + 1 from by dsimp only [r]; omega])
          dsimp only [jR]; rw [← hidxR]; exact hR
        rw [hL', hR', hRule]; rfl
  dsimp only [pyrGenEval]
  let j0 := x (pyrIdx h 0 0 hh (Nat.le_refl 0))
  refine List.any_eq_true.mpr ⟨j0, List.mem_finRange j0, ?_⟩
  have ht := hnode (h - 1) (by omega) 0 (Nat.zero_le _)
  have ht' : pyrGenNodeEval h m hh (pyrGenAliceInput h m hh hm x) (h - 1) (by omega) 0
      (Nat.zero_le _) j0 = true := by
    have hidx0 : pyrIdx h ((h - 1) - (h - 1)) 0 (by omega) (Nat.zero_le _) =
        pyrIdx h 0 0 hh (Nat.le_refl 0) :=
      Fin.ext (by simp [pyrIdx, Nat.sub_self])
    dsimp only [j0]; rw [← hidx0]; exact ht
  rw [ht', pyrGenAliceInput_root]
  exact decide_eq_true rfl

private theorem pyrGenBobInput_src {h m : Nat} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (y : YDom (tri h) m) (c : Fin h) (j : Fin m) :
    pyrGenBobInput h m hh hm y (pyrSrcVar h m c j) =
      y (pyrIdx h (h - 1) c.val (by omega) (by omega)) j := by
  have h1 : (pyrSrcVar h m c j).val < h * m := by
    dsimp only [pyrSrcVar]
    have ha : c.val * m + j.val < (c.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_right m c.isLt)
  dsimp only [pyrGenBobInput]
  simp only [h1, ↓reduceDIte]
  have hc_val : (pyrSrcVar h m c j).val / m = c.val := by
    dsimp only [pyrSrcVar]
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hidx : pyrIdx h (h - 1)
      ((⟨(pyrSrcVar h m c j).val / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr h1⟩ : Fin h).val)
      (by omega) (by omega) = pyrIdx h (h - 1) c.val (by omega) (by omega) :=
    Fin.ext (by simp [pyrIdx, hc_val])
  have hj : (⟨(pyrSrcVar h m c j).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
    apply Fin.ext; dsimp only [pyrSrcVar]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [hidx, hj]

private theorem pyrGenBobInput_root {h m : Nat} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (y : YDom (tri h) m) (j : Fin m) :
    pyrGenBobInput h m hh hm y (pyrRootVar h m j) =
      !y (pyrIdx h 0 0 hh (Nat.le_refl 0)) j := by
  let u := pyrRootVar h m j
  have h1 : ¬(u.val < h * m) := by dsimp only [u, pyrRootVar]; omega
  have h2 : ¬(u.val < h * m + tri (h - 1) * m ^ 3) := by dsimp only [u, pyrRootVar]; omega
  dsimp only [pyrGenBobInput]
  dsimp only [u] at h1 h2
  simp only [h1, ↓reduceDIte, h2]
  have hj : (⟨u.val - (h * m + tri (h - 1) * m ^ 3),
      by have := u.isLt; dsimp [pyrGenVars] at *; omega⟩ : Fin m) = j := by
    apply Fin.ext; dsimp only [u, pyrRootVar]; omega
  rw [hj]

private theorem pyrGenBobInput_rule_imp {h m : Nat} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (y : YDom (tri h) m) (r c : Nat) (hr : r + 1 < h) (hc : c ≤ r) (jL jR j : Fin m)
    (hrule : pyrGenBobInput h m hh hm y (pyrRuleVar h m r c hr hc jL jR j) = true)
    (hL : y (pyrIdx h (r + 1) c hr (by omega)) jL = true)
    (hR : y (pyrIdx h (r + 1) (c + 1) hr (by omega)) jR = true) :
    y (pyrIdx h r c (by omega) hc) j = true := by
  let u := pyrRuleVar h m r c hr hc jL jR j
  have hnot1 : ¬(u.val < h * m) := by dsimp only [u, pyrRuleVar]; omega
  have hlt2 : u.val < h * m + tri (h - 1) * m ^ 3 := by
    have hlt := u.isLt; dsimp only [u, pyrRuleVar] at hlt ⊢
    have hv := (pyrIdx (h - 1) r c (by omega) hc).isLt
    have hoff : jL.val * m * m + jR.val * m + j.val < m ^ 3 := by
      have hm3 : m ^ 3 = m * m * m := by simp [Nat.pow_succ, Nat.mul_assoc]
      rw [hm3]
      calc jL.val * m * m + jR.val * m + j.val
          < jL.val * m * m + jR.val * m + m := by omega
        _ = jL.val * m * m + (jR.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        _ ≤ jL.val * m * m + m * m := Nat.add_le_add_left (Nat.mul_le_mul_right m jR.isLt) _
        _ = (jL.val + 1) * (m * m) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        _ ≤ m * (m * m) := Nat.mul_le_mul_right _ jL.isLt
        _ = m * m * m := (Nat.mul_assoc m m m).symm
    have h1 : (pyrIdx (h - 1) r c (by omega) hc).val * m ^ 3 +
        (jL.val * m * m + jR.val * m + j.val) <
        ((pyrIdx (h - 1) r c (by omega) hc).val + 1) * m ^ 3 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : ((pyrIdx (h - 1) r c (by omega) hc).val + 1) * m ^ 3 ≤ tri (h - 1) * m ^ 3 :=
      Nat.mul_le_mul_right _ hv
    omega
  dsimp only [pyrGenBobInput] at hrule
  have hcond1 : (u.val < h * m) = False := eq_false hnot1
  have hcond2 : (u.val < h * m + tri (h - 1) * m ^ 3) = True := eq_true hlt2
  dsimp only [u] at hcond1 hcond2
  simp only [hcond1, hcond2, ↓reduceDIte] at hrule
  have hany_f : ((List.finRange (h - 1)).any fun r' =>
      (List.finRange (r'.val + 1)).any fun c' =>
        decide (pyrIdx (h - 1) r'.val c'.val r'.isLt (by omega) =
          ⟨(u.val - h * m) / m ^ 3, (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by omega)⟩) &&
        y (pyrIdx h (r'.val + 1) c'.val (by omega) (by omega))
          ⟨((u.val - h * m) % m ^ 3) / (m * m), by
            have hrem : (u.val - h * m) % m ^ 3 < m ^ 3 := Nat.mod_lt _ (Nat.pow_pos (by omega))
            have hm3 : m ^ 3 = m * (m * m) := by simp [Nat.pow_succ, Nat.mul_assoc]
            exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))).mpr (hm3 ▸ hrem)⟩ &&
        y (pyrIdx h (r'.val + 1) (c'.val + 1) (by omega) (by omega))
          ⟨(((u.val - h * m) % m ^ 3) % (m * m)) / m, by
            have hrem2 : ((u.val - h * m) % m ^ 3) % (m * m) < m * m :=
              Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
            exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem2⟩ &&
        !y (pyrIdx h r'.val c'.val (by omega) (by omega))
          ⟨(((u.val - h * m) % m ^ 3) % (m * m)) % m, Nat.mod_lt _ (by omega)⟩) = false := by
    cases hany : ((List.finRange (h - 1)).any _) with
    | false => rfl
    | true => rw [hany] at hrule; cases hrule
  by_contra hnf
  have hyf : y (pyrIdx h r c (by omega) hc) j = false := by
    cases hy : y (pyrIdx h r c (by omega) hc) j with
    | false => rfl
    | true => exact False.elim (hnf hy)
  have hoff_lt : jL.val * m * m + jR.val * m + j.val < m ^ 3 := by
    have hm3 : m ^ 3 = m * m * m := by simp [Nat.pow_succ, Nat.mul_assoc]
    rw [hm3]
    calc jL.val * m * m + jR.val * m + j.val
        < jL.val * m * m + jR.val * m + m := by omega
      _ = jL.val * m * m + (jR.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      _ ≤ jL.val * m * m + m * m := Nat.add_le_add_left (Nat.mul_le_mul_right m jR.isLt) _
      _ = (jL.val + 1) * (m * m) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      _ ≤ m * (m * m) := Nat.mul_le_mul_right _ jL.isLt
      _ = m * m * m := (Nat.mul_assoc m m m).symm
  have hoff_eq : u.val - h * m =
      (pyrIdx (h - 1) r c (by omega) hc).val * m ^ 3 +
        (jL.val * m * m + jR.val * m + j.val) := by
    dsimp only [u, pyrRuleVar]; omega
  have hv_eq : (u.val - h * m) / m ^ 3 = (pyrIdx (h - 1) r c (by omega) hc).val := by
    rw [hoff_eq, Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by omega)),
      Nat.div_eq_of_lt hoff_lt, Nat.add_zero]
  have hrem_eq : (u.val - h * m) % m ^ 3 = jL.val * m * m + jR.val * m + j.val := by
    rw [hoff_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_lt]
  have hrem2_lt : jR.val * m + j.val < m * m := by
    calc jR.val * m + j.val < jR.val * m + m := by omega
      _ = (jR.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * m := Nat.mul_le_mul_right m jR.isLt
  have hjL_eq : (⟨((u.val - h * m) % m ^ 3) / (m * m), by
      have hrem : (u.val - h * m) % m ^ 3 < m ^ 3 := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hm3 : m ^ 3 = m * (m * m) := by simp [Nat.pow_succ, Nat.mul_assoc]
      exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))).mpr (hm3 ▸ hrem)⟩ : Fin m) = jL := by
    apply Fin.ext
    change ((u.val - h * m) % m ^ 3) / (m * m) = jL.val
    rw [hrem_eq]
    have hre : jL.val * m * m + jR.val * m + j.val =
        jL.val * (m * m) + (jR.val * m + j.val) := by ac_rfl
    rw [hre, Nat.mul_comm jL.val _, Nat.mul_add_div (Nat.mul_pos (by omega) (by omega)),
      Nat.div_eq_of_lt hrem2_lt, Nat.add_zero]
  have hmod2_eq : ((u.val - h * m) % m ^ 3) % (m * m) = jR.val * m + j.val := by
    rw [hrem_eq]
    have hre : jL.val * m * m + jR.val * m + j.val =
        jL.val * (m * m) + (jR.val * m + j.val) := by ac_rfl
    rw [hre, Nat.mul_comm jL.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem2_lt]
  have hjR_eq : (⟨(((u.val - h * m) % m ^ 3) % (m * m)) / m, by
      have hrem2 : ((u.val - h * m) % m ^ 3) % (m * m) < m * m :=
        Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem2⟩ : Fin m) = jR := by
    apply Fin.ext
    change (((u.val - h * m) % m ^ 3) % (m * m)) / m = jR.val
    rw [hmod2_eq, Nat.mul_comm, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hj_eq : (⟨(((u.val - h * m) % m ^ 3) % (m * m)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
    apply Fin.ext
    change (((u.val - h * m) % m ^ 3) % (m * m)) % m = j.val
    rw [hmod2_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have htrue : ((List.finRange (h - 1)).any fun r' =>
      (List.finRange (r'.val + 1)).any fun c' =>
        decide (pyrIdx (h - 1) r'.val c'.val r'.isLt (by omega) =
          ⟨(u.val - h * m) / m ^ 3, (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by omega)⟩) &&
        y (pyrIdx h (r'.val + 1) c'.val (by omega) (by omega))
          ⟨((u.val - h * m) % m ^ 3) / (m * m), by
            have hrem : (u.val - h * m) % m ^ 3 < m ^ 3 := Nat.mod_lt _ (Nat.pow_pos (by omega))
            have hm3 : m ^ 3 = m * (m * m) := by simp [Nat.pow_succ, Nat.mul_assoc]
            exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))).mpr (hm3 ▸ hrem)⟩ &&
        y (pyrIdx h (r'.val + 1) (c'.val + 1) (by omega) (by omega))
          ⟨(((u.val - h * m) % m ^ 3) % (m * m)) / m, by
            have hrem2 : ((u.val - h * m) % m ^ 3) % (m * m) < m * m :=
              Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
            exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem2⟩ &&
        !y (pyrIdx h r'.val c'.val (by omega) (by omega))
          ⟨(((u.val - h * m) % m ^ 3) % (m * m)) % m, Nat.mod_lt _ (by omega)⟩) = true := by
    refine List.any_eq_true.mpr ⟨⟨r, by omega⟩, List.mem_finRange _,
      List.any_eq_true.mpr ⟨⟨c, by dsimp; omega⟩, List.mem_finRange _, ?_⟩⟩
    have hvfin : (⟨(u.val - h * m) / m ^ 3,
        (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by omega)⟩ : Fin (tri (h - 1))) =
        pyrIdx (h - 1) r c (by omega) hc := Fin.ext hv_eq
    simp only [Bool.and_eq_true, decide_eq_true_eq, hvfin, hjL_eq, hjR_eq, hj_eq]
    refine ⟨⟨⟨trivial, hL⟩, hR⟩, ?_⟩
    rw [hyf]; rfl
  exact Bool.noConfusion (htrue.symm.trans hany_f)

/-- Every Bob input `pyrGenBobInput h m hh hm y` satisfies `pyrGenEval h m hh hm = false`. -/
theorem pyrGenEval_bobInput (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (y : YDom (tri h) m) :
    pyrGenEval h m hh hm (pyrGenBobInput h m hh hm y) = false := by
  have hnode : ∀ (d : Nat) (hd : d < h) (c : Nat) (hc : c ≤ (h - 1) - d) (j : Fin m),
      pyrGenNodeEval h m hh (pyrGenBobInput h m hh hm y) d hd c hc j = true →
      y (pyrIdx h ((h - 1) - d) c (by omega) hc) j = true := by
    intro d
    induction d with
    | zero =>
        intro hd c hc j h1
        dsimp only [pyrGenNodeEval] at h1
        rw [pyrGenBobInput_src] at h1
        exact h1
    | succ d ih =>
        intro hd c hc j h1
        dsimp only [pyrGenNodeEval] at h1
        obtain ⟨jL, _, hinner⟩ := List.any_eq_true.mp h1
        obtain ⟨jR, _, hterm⟩ := List.any_eq_true.mp hinner
        have ⟨h12, hrule⟩ := Bool.and_eq_true_iff.mp hterm
        have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp h12
        have hyL := ih (by omega) c (by omega) jL hL
        have hyR := ih (by omega) (c + 1) (by omega) jR hR
        have hidxL : pyrIdx h ((h - 1) - d) c (by omega) (by omega) =
            pyrIdx h ((h - 1) - (d + 1) + 1) c (by omega) (by omega) :=
          Fin.ext (by simp [pyrIdx, show (h - 1) - d = (h - 1) - (d + 1) + 1 by omega])
        have hidxR : pyrIdx h ((h - 1) - d) (c + 1) (by omega) (by omega) =
            pyrIdx h ((h - 1) - (d + 1) + 1) (c + 1) (by omega) (by omega) :=
          Fin.ext (by simp [pyrIdx, show (h - 1) - d = (h - 1) - (d + 1) + 1 by omega])
        exact pyrGenBobInput_rule_imp hh hm y ((h - 1) - (d + 1)) c (by omega) hc jL jR j
          hrule (hidxL ▸ hyL) (hidxR ▸ hyR)
  cases hev : pyrGenEval h m hh hm (pyrGenBobInput h m hh hm y) with
  | false => rfl
  | true =>
      dsimp only [pyrGenEval] at hev
      obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hev
      have ⟨hnd, hrt⟩ := Bool.and_eq_true_iff.mp hj
      have hy := hnode (h - 1) (by omega) 0 (Nat.zero_le _) j hnd
      rw [pyrGenBobInput_root] at hrt
      have hidx_eq : pyrIdx h ((h - 1) - (h - 1)) 0 (by omega) (Nat.zero_le _) =
          pyrIdx h 0 0 hh (Nat.le_refl 0) :=
        Fin.ext (by simp [pyrIdx, Nat.sub_self])
      rw [hidx_eq] at hy
      rw [hy] at hrt; cases hrt

/-- Translate a variable index `u : Fin (pyrGenVars h m)` into its corresponding clause
of `pebIndCNF h m hh`. -/
def pyrGenVarToClause (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (u : Fin (pyrGenVars h m)) : Clause (2 * tri h * m) :=
  if h1 : u.val < h * m then
    let c : Fin h := ⟨u.val / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr h1⟩
    let j : Fin m := ⟨u.val % m, Nat.mod_lt _ (by omega)⟩
    indSourceClause h m hh c j
  else if h2 : u.val < h * m + tri (h - 1) * m ^ 3 then
    let off := u.val - h * m
    let vIdx : Nat := off / m ^ 3
    let rem : Nat := off % m ^ 3
    let jL : Fin m := ⟨rem / (m * m), by
      have hrem : rem < m ^ 3 := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hm3 : m ^ 3 = m * (m * m) := by simp [Nat.pow_succ, Nat.mul_assoc]
      exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))).mpr (hm3 ▸ hrem)⟩
    let jR : Fin m := ⟨(rem % (m * m)) / m, by
      have hrem2 : rem % (m * m) < m * m := Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem2⟩
    let j : Fin m := ⟨(rem % (m * m)) % m, Nat.mod_lt _ (by omega)⟩
    let coords : List ((r : Fin (h - 1)) × Fin (r.val + 1)) :=
      (List.finRange (h - 1)).flatMap fun r =>
        (List.finRange (r.val + 1)).map fun c => ⟨r, c⟩
    match coords.find? (fun rc =>
        decide ((pyrIdx (h - 1) rc.1.val rc.2.val rc.1.isLt
          (Nat.le_of_lt_succ rc.2.isLt)).val = vIdx)) with
    | some ⟨r, c⟩ =>
        indPropClause h m r.val c.val (by omega) (Nat.le_of_lt_succ c.isLt) jL jR j
    | none => indSinkClause h m hh j
  else
    let j : Fin m :=
      ⟨u.val - (h * m + tri (h - 1) * m ^ 3), by have := u.isLt; dsimp [pyrGenVars] at *; omega⟩
    indSinkClause h m hh j

private theorem indCombXY_xVar_eq {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m)
    (v : Fin N) (a : Fin m) :
    indCombXY N m hm x y (indXVar N m v a) = decide (x v = a) := by
  have hlt : (indXVar N m v a).val < N * m := by
    dsimp only [indXVar]
    have h1 : v.val * m + a.val < (v.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right m v.isLt)
  have hA : indIsAlice N m (indXVar N m v a) = true := decide_eq_true hlt
  dsimp only [indCombXY]; rw [hA]; simp only [↓reduceIte, indEncA, hlt, ↓reduceDIte]
  have hdiv : (v.val * m + a.val) / m = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : (v.val * m + a.val) % m = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hvEq : (⟨(indXVar N m v a).val / m,
      (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt⟩ : Fin N) = v := Fin.ext hdiv
  have haEq : (⟨(indXVar N m v a).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a := Fin.ext hmod
  rw [hvEq, haEq]

private theorem indCombXY_yVar_eq {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m)
    (v : Fin N) (a : Fin m) :
    indCombXY N m hm x y (indYVar N m v a) = y v a := by
  have hge : N * m ≤ (indYVar N m v a).val := by dsimp only [indYVar]; omega
  have hA : indIsAlice N m (indYVar N m v a) = false := decide_eq_false (by omega)
  dsimp only [indCombXY]; rw [hA]
  simp only [Bool.false_eq_true, ↓reduceIte, indEncB, hge, ↓reduceDIte]
  have hoff : (indYVar N m v a).val - N * m = v.val * m + a.val := by dsimp only [indYVar]; omega
  have hdiv : ((indYVar N m v a).val - N * m) / m = v.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : ((indYVar N m v a).val - N * m) % m = a.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  exact congrArg₂ y (Fin.ext hdiv) (Fin.ext hmod)

/-- Soundness of `pyrGenVarToClause`: whenever Alice's input is `true` and Bob's input is `false`
at coordinate `u`, `pyrGenVarToClause` belongs to `pebIndCNF h m hh` and is falsified by
`indCombXY (tri h) m hm x y`. -/
theorem pyrGenVarToClause_spec (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (x : XDom (tri h) m) (y : YDom (tri h) m) (u : Fin (pyrGenVars h m))
    (hA : pyrGenAliceInput h m hh hm x u = true)
    (hB : pyrGenBobInput h m hh hm y u = false) :
    pyrGenVarToClause h m hh hm u ∈ pebIndCNF h m hh ∧
    (pyrGenVarToClause h m hh hm u).eval (indCombXY (tri h) m hm x y) = false := by
  dsimp only [pyrGenVarToClause]
  by_cases h1 : u.val < h * m
  · simp only [h1, ↓reduceDIte]
    dsimp only [pyrGenAliceInput, pyrGenBobInput] at hA hB
    simp only [h1, ↓reduceDIte] at hA hB
    let c : Fin h := ⟨u.val / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr h1⟩
    let j : Fin m := ⟨u.val % m, Nat.mod_lt _ (by omega)⟩
    have hxc : x (pyrIdx h (h - 1) c.val (by omega) (by omega)) = j := of_decide_eq_true hA
    refine ⟨indSourceClause_mem h m hh c j, ?_⟩
    simp only [indSourceClause, indTargetClause, Clause.eval, List.any_cons, List.any_nil,
      Bool.or_false, Lit.eval, indCombXY_xVar_eq, indCombXY_yVar_eq]
    dsimp only [c, j] at hxc ⊢
    rw [hxc, hB]; simp
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : u.val < h * m + tri (h - 1) * m ^ 3
    · simp only [h2, ↓reduceDIte]
      dsimp only [pyrGenAliceInput, pyrGenBobInput] at hA hB
      simp only [h1, ↓reduceDIte, h2] at hA hB
      let off := u.val - h * m
      let vIdx : Nat := off / m ^ 3
      let rem : Nat := off % m ^ 3
      let jL : Fin m := ⟨rem / (m * m), by
        have hrem : rem < m ^ 3 := Nat.mod_lt _ (Nat.pow_pos (by omega))
        have hm3 : m ^ 3 = m * (m * m) := by simp [Nat.pow_succ, Nat.mul_assoc]
        rw [hm3] at hrem
        exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))).mpr hrem⟩
      let jR : Fin m := ⟨(rem % (m * m)) / m, by
        have hrem2 : rem % (m * m) < m * m := Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem2⟩
      let j : Fin m := ⟨(rem % (m * m)) % m, Nat.mod_lt _ (by omega)⟩
      obtain ⟨r₀, _, hinner⟩ := List.any_eq_true.mp hA
      obtain ⟨c₀, _, hterm⟩ := List.any_eq_true.mp hinner
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hterm
      rcases hterm with ⟨⟨⟨hidx₀, hxL⟩, hxR⟩, hxP⟩
      let coords : List ((r : Fin (h - 1)) × Fin (r.val + 1)) :=
        (List.finRange (h - 1)).flatMap fun r =>
          (List.finRange (r.val + 1)).map fun c => ⟨r, c⟩
      let pred : (r : Fin (h - 1)) × Fin (r.val + 1) → Bool := fun rc =>
        decide ((pyrIdx (h - 1) rc.1.val rc.2.val rc.1.isLt (Nat.le_of_lt_succ rc.2.isLt)).val = vIdx)
      have hmem₀ : (⟨r₀, c₀⟩ : (r : Fin (h - 1)) × Fin (r.val + 1)) ∈ coords :=
        List.mem_flatMap.mpr ⟨r₀, List.mem_finRange r₀,
          List.mem_map.mpr ⟨c₀, List.mem_finRange c₀, rfl⟩⟩
      have hpred₀ : pred ⟨r₀, c₀⟩ = true := by
        dsimp only [pred]
        exact decide_eq_true (congrArg Fin.val hidx₀)
      cases hfind : coords.find? pred with
      | none =>
          have hfn := List.find?_eq_none.mp hfind ⟨r₀, c₀⟩ hmem₀
          rw [hpred₀] at hfn; exact False.elim (hfn rfl)
      | some rc =>
          obtain ⟨r₁, c₁⟩ := rc
          have hpred₁ : pred ⟨r₁, c₁⟩ = true := List.find?_some hfind
          have hvEq₁ : (pyrIdx (h - 1) r₁.val c₁.val r₁.isLt (Nat.le_of_lt_succ c₁.isLt)).val =
              (pyrIdx (h - 1) r₀.val c₀.val r₀.isLt (Nat.le_of_lt_succ c₀.isLt)).val :=
            (of_decide_eq_true hpred₁).trans (congrArg Fin.val hidx₀).symm
          obtain ⟨hrEq, hcEq⟩ := pyrIdx_inj (Fin.ext hvEq₁)
          have hr₁_eq : r₁ = r₀ := Fin.ext hrEq
          have hc₁_val : c₁.val = c₀.val := hcEq
          subst hr₁_eq
          have hc₁_eq : c₁ = c₀ := Fin.ext hc₁_val
          subst hc₁_eq
          have hBany : ((List.finRange (h - 1)).any fun r =>
              (List.finRange (r.val + 1)).any fun c =>
                decide (pyrIdx (h - 1) r.val c.val r.isLt (by omega) =
                  ⟨vIdx, (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by omega)⟩) &&
                y (pyrIdx h (r.val + 1) c.val (by omega) (by omega)) jL &&
                y (pyrIdx h (r.val + 1) (c.val + 1) (by omega) (by omega)) jR &&
                !y (pyrIdx h r.val c.val (by omega) (by omega)) j) = true := by
            cases h : ((List.finRange (h - 1)).any _) with
            | true => rfl
            | false => rw [h] at hB; cases hB
          obtain ⟨r₂, _, hinnerB⟩ := List.any_eq_true.mp hBany
          obtain ⟨c₂, _, htermB⟩ := List.any_eq_true.mp hinnerB
          simp only [Bool.and_eq_true, decide_eq_true_eq] at htermB
          rcases htermB with ⟨⟨⟨hidx₂, hyL⟩, hyR⟩, hyP⟩
          have hvEq₂ : (pyrIdx (h - 1) r₂.val c₂.val r₂.isLt (Nat.le_of_lt_succ c₂.isLt)).val =
              (pyrIdx (h - 1) r₁.val c₁.val r₁.isLt (Nat.le_of_lt_succ c₁.isLt)).val :=
            (congrArg Fin.val hidx₂).trans (congrArg Fin.val hidx₀).symm
          obtain ⟨hrEq₂, hcEq₂⟩ := pyrIdx_inj (Fin.ext hvEq₂)
          have hr₂_eq : r₂ = r₁ := Fin.ext hrEq₂
          have hc₂_val : c₂.val = c₁.val := hcEq₂
          subst hr₂_eq
          have hc₂_eq : c₂ = c₁ := Fin.ext hc₂_val
          subst hc₂_eq
          have hyPf : y (pyrIdx h r₂.val c₂.val (by omega) (Nat.le_of_lt_succ c₂.isLt)) j = false := by
            cases hy : y (pyrIdx h r₂.val c₂.val (by omega) (Nat.le_of_lt_succ c₂.isLt)) j with
            | false => rfl
            | true => rw [hy] at hyP; cases hyP
          refine ⟨indPropClause_mem h m r₂.val c₂.val hh (by omega) (Nat.le_of_lt_succ c₂.isLt) jL jR j, ?_⟩
          simp only [indPropClause, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
            Lit.eval, indCombXY_xVar_eq, indCombXY_yVar_eq]
          rw [hxL, hxR, hxP, hyL, hyR, hyPf]
          simp
    · simp only [h2, ↓reduceDIte]
      dsimp only [pyrGenAliceInput, pyrGenBobInput] at hA hB
      simp only [h1, ↓reduceDIte, h2] at hA hB
      let j : Fin m :=
        ⟨u.val - (h * m + tri (h - 1) * m ^ 3), by have := u.isLt; dsimp [pyrGenVars] at *; omega⟩
      have hxr : x (pyrIdx h 0 0 hh (Nat.le_refl 0)) = j := of_decide_eq_true hA
      have hyr : y (pyrIdx h 0 0 hh (Nat.le_refl 0)) j = true := by
        cases hy : y (pyrIdx h 0 0 hh (Nat.le_refl 0)) j with
        | true => rfl
        | false => rw [hy] at hB; cases hB
      refine ⟨indSinkClause_mem h m hh j, ?_⟩
      simp only [indSinkClause, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        Lit.eval, indCombXY_xVar_eq, indCombXY_yVar_eq]
      dsimp only [j] at hxr hyr ⊢
      rw [hxr, hyr]; simp

end PNP.MonotoneNCHierarchyCore

