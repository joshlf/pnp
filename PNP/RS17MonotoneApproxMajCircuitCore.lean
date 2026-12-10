/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RS17ApproxMajFormulaLBTheorem
import PNP.AC0DepthHierarchyHRST17Atlas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone `AC⁰` Circuits for Approximate Majority (Rossman–Srinivasan '17, §4)

This module formalizes Section 4 (`Lemma 12` and `Theorem 13`) of Benjamin Rossman & Srikanth
Srinivasan, *Separation of `AC⁰[⊕]` Formulas and Circuits* (ICALP 2017,
`doi:10.4230/LIPIcs.ICALP.2017.50`; ECCC TR17-022):

1. **Monotone `AC⁰` Circuits & Pure `AC⁰` Embedding (`Section 1`):**
   - Defines acyclic monotone `AC⁰` DAG circuits `MonoAC0Circuit n` (`const`, `bigOr`, `bigAnd`),
     multi-output layered stages `MonoStage n M`, monotonicity `MonoAC0Circuit.monotone`, and
     exact compilation `MonoAC0Circuit.toAC0Circuit` into `AC0ParityLowerBound.AC0Circuit`
     preserving evaluation, depth, well-formedness, gate count `n + C.numGates`, and
     `AC0DepthHierarchyHRST17Atlas.isPureAC0`.
2. **Elementary Exponential Bounds & Finite Multiplicative Chernoff Bounds (`Section 2`):**
   - Proves self-contained real `exp` bounds (`exp_neg_le_one_sub_half`, `exp_le_one_add_add_sq`,
     `exp_half_le_one_add`, `exp_neg_sub_two_sq_le_one_sub`) and both upper and lower finite
     multiplicative Chernoff tails (`chernoff_upper_fin`, `chernoff_lower_fin`) over `Fin M → α`.
3. **Generalized Sampler Lemma (`Section 3`, `Lemma 12`):**
   - Proves `rs17_general_sampler_lemma` (and its dual `rs17_general_sampler_lemma_and`) for
     arbitrary target density `ρ ∈ (0, 1 / n³]`, `s ≥ 1`, `n ≥ 11`, and `γ ∈ [1 / n, 1 / 10]`,
     eliminating the `2⁻ᴬ` vs `e⁻ᴬ` and small-`s`/`n = 2` boundary defects cleanly.
4. **Monotone `AC⁰` Approximate Majority Construction (`Section 4`, `Theorem 13`):**
   - Implements the dedicated `d = 2` construction (`rs17_d2_monotone_ac0_ub`), the inductive
     `d ≥ 3` stage chain `C₁, …, C_{d-2}` with `ρ₁ = 2⁻ᴬ` and `ρᵢ = e⁻ᴬ` (`i ≥ 2`), both
     odd and even top-2 layer constructions, Stirling-free middle-band counting via
     `central_binom_sq_upper_bound`, and **`Theorem 13` (`rs17_monotone_ac0_approx_maj_ub`)**
     proving both `IsApproxMaj eps C.eval` and `IsApproxMajStrict eps C.eval`.
-/

set_option autoImplicit false

namespace PNP.RS17MonotoneApproxMajCircuitCore

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.RS17ApproxMajFormulaLBTheorem

/-! ## Section 1: Monotone `AC⁰` Circuits, Multi-Output Stages, & Pure `AC⁰` Embedding -/

/-- A monotone unbounded-fan-in gate (`const`, `bigOr`, or `bigAnd`) referencing earlier wires in
`Fin m`. -/
inductive MonoGateOp (m : Nat) where
  -- Constant Boolean gate (`false` or `true`).
  | const (b : Bool)
  -- Unbounded-fan-in disjunction over a list of earlier wires.
  | bigOr (ws : List (Fin m))
  -- Unbounded-fan-in conjunction over a list of earlier wires.
  | bigAnd (ws : List (Fin m))

/-- Evaluate wire `w` in an acyclic sequence of `numGates` monotone gates over `n` inputs. -/
def evalMonoWire (n numGates : Nat) (gates : (i : Fin numGates) → MonoGateOp (n + i.val))
    (x : Cube n) (w : Fin (n + numGates)) : Bool :=
  if h : w.val < n then
    x ⟨w.val, h⟩
  else
    let i : Fin numGates := ⟨w.val - n, by omega⟩
    match gates i with
    | .const b => b
    | .bigOr ws => ws.any (fun u => evalMonoWire n numGates gates x ⟨u.val, by omega⟩)
    | .bigAnd ws => ws.all (fun u => evalMonoWire n numGates gates x ⟨u.val, by omega⟩)
termination_by w.val

/-- Depth of wire `w` in an acyclic sequence of `numGates` monotone gates over `n` inputs
(`const` and inputs have depth `0`; `bigOr` and `bigAnd` add `1` to the max child depth). -/
def monoWireDepth (n numGates : Nat) (gates : (i : Fin numGates) → MonoGateOp (n + i.val))
    (w : Fin (n + numGates)) : Nat :=
  if _ : w.val < n then
    0
  else
    let i : Fin numGates := ⟨w.val - n, by omega⟩
    match gates i with
    | .const _ => 0
    | .bigOr ws =>
      1 + ws.foldl (fun acc u => max acc (monoWireDepth n numGates gates ⟨u.val, by omega⟩)) 0
    | .bigAnd ws =>
      1 + ws.foldl (fun acc u => max acc (monoWireDepth n numGates gates ⟨u.val, by omega⟩)) 0
termination_by w.val

private theorem mono_foldl_max_bounds {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    init ≤ l.foldl (fun acc a => max acc (f a)) init ∧
      ∀ a ∈ l, f a ≤ l.foldl (fun acc a => max acc (f a)) init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons x xs ih =>
    have h := ih (max init (f x))
    refine ⟨le_trans (le_max_left _ _) h.1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_trans (le_max_right _ _) h.1
    · exact h.2 a hmem

private theorem mono_foldl_max_le {α : Type*} (l : List α) (f : α → Nat) (init bound : Nat)
    (hi : init ≤ bound) (hf : ∀ a ∈ l, f a ≤ bound) :
    l.foldl (fun acc a => max acc (f a)) init ≤ bound := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact ih (max init (f x)) (max_le hi (hf x List.mem_cons_self))
      (fun a ha => hf a (List.mem_cons_of_mem _ ha))

/-- Embed a `MonoGateOp a` into `MonoGateOp b` along `a ≤ b`. -/
def MonoGateOp.lift {a b : Nat} (h : a ≤ b) : MonoGateOp a → MonoGateOp b
  | .const c => .const c
  | .bigOr ws => .bigOr (ws.map fun u => ⟨u.val, by omega⟩)
  | .bigAnd ws => .bigAnd (ws.map fun u => ⟨u.val, by omega⟩)

private theorem evalMonoWire_prefix (n num₁ num₂ : Nat)
    (g₁ : (i : Fin num₁) → MonoGateOp (n + i.val))
    (g₂ : (i : Fin num₂) → MonoGateOp (n + i.val))
    (hagree : ∀ (i : Fin num₁) (hi : i.val < num₂),
      g₂ ⟨i.val, hi⟩ = (g₁ i).lift (by rfl : n + i.val ≤ n + (⟨i.val, hi⟩ : Fin num₂).val))
    (hle : num₁ ≤ num₂) (x : Cube n) (w : Fin (n + num₁)) :
    evalMonoWire n num₂ g₂ x ⟨w.val, by omega⟩ = evalMonoWire n num₁ g₁ x w := by
  suffices h : ∀ (m : Nat) (w : Fin (n + num₁)), w.val = m →
      evalMonoWire n num₂ g₂ x ⟨w.val, by omega⟩ = evalMonoWire n num₁ g₁ x w from
    h w.val w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w hwm
    subst hwm
    by_cases hlt : w.val < n
    · unfold evalMonoWire
      simp only [hlt, ↓reduceDIte]
    · have hi₁ : w.val - n < num₁ := by omega
      have hi₂ : w.val - n < num₂ := by omega
      have hg_eq := hagree ⟨w.val - n, hi₁⟩ hi₂
      conv_lhs => unfold evalMonoWire
      conv_rhs => unfold evalMonoWire
      simp only [hlt, ↓reduceDIte]
      rw [hg_eq]
      cases hg₁ : g₁ ⟨w.val - n, hi₁⟩ with
      | const c => rfl
      | bigOr ws =>
        simp only [MonoGateOp.lift, List.any_map]
        congr 1
        funext u
        exact ih u.val (by omega) ⟨u.val, by omega⟩ rfl
      | bigAnd ws =>
        simp only [MonoGateOp.lift, List.all_map]
        congr 1
        funext u
        exact ih u.val (by omega) ⟨u.val, by omega⟩ rfl

private theorem mono_foldl_congr {α : Type} (l : List α) (f₁ f₂ : α → Nat) (init : Nat)
    (hf : ∀ a ∈ l, f₁ a = f₂ a) :
    l.foldl (fun acc a => max acc (f₁ a)) init =
      l.foldl (fun acc a => max acc (f₂ a)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, hf a List.mem_cons_self]
    exact ih _ (fun b hb => hf b (List.mem_cons_of_mem _ hb))

private theorem monoWireDepth_prefix (n num₁ num₂ : Nat)
    (g₁ : (i : Fin num₁) → MonoGateOp (n + i.val))
    (g₂ : (i : Fin num₂) → MonoGateOp (n + i.val))
    (hagree : ∀ (i : Fin num₁) (hi : i.val < num₂),
      g₂ ⟨i.val, hi⟩ = (g₁ i).lift (by rfl : n + i.val ≤ n + (⟨i.val, hi⟩ : Fin num₂).val))
    (hle : num₁ ≤ num₂) (w : Fin (n + num₁)) :
    monoWireDepth n num₂ g₂ ⟨w.val, by omega⟩ = monoWireDepth n num₁ g₁ w := by
  suffices h : ∀ (m : Nat) (w : Fin (n + num₁)), w.val = m →
      monoWireDepth n num₂ g₂ ⟨w.val, by omega⟩ = monoWireDepth n num₁ g₁ w from
    h w.val w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w hwm
    subst hwm
    by_cases hlt : w.val < n
    · unfold monoWireDepth
      simp only [hlt, ↓reduceDIte]
    · have hi₁ : w.val - n < num₁ := by omega
      have hi₂ : w.val - n < num₂ := by omega
      have hg_eq := hagree ⟨w.val - n, hi₁⟩ hi₂
      conv_lhs => unfold monoWireDepth
      conv_rhs => unfold monoWireDepth
      simp only [hlt, ↓reduceDIte]
      rw [hg_eq]
      cases hg₁ : g₁ ⟨w.val - n, hi₁⟩ with
      | const c => rfl
      | bigOr ws =>
        dsimp only [MonoGateOp.lift]
        rw [List.foldl_map]
        congr 1
        refine mono_foldl_congr ws _ _ 0 fun u _ => ?_
        have hu_lt : u.val < w.val := by have := u.isLt; dsimp at this; omega
        exact ih u.val hu_lt ⟨u.val, by omega⟩ rfl
      | bigAnd ws =>
        dsimp only [MonoGateOp.lift]
        rw [List.foldl_map]
        congr 1
        refine mono_foldl_congr ws _ _ 0 fun u _ => ?_
        have hu_lt : u.val < w.val := by have := u.isLt; dsimp at this; omega
        exact ih u.val hu_lt ⟨u.val, by omega⟩ rfl

/-- An acyclic monotone unbounded-fan-in `AC⁰` DAG circuit on `n` Boolean inputs with `numGates`
monotone gates (`const`, `bigOr`, `bigAnd`) and designated output wire `output`. -/
structure MonoAC0Circuit (n : Nat) where
  -- Number of internal monotone gates.
  numGates : Nat
  -- Acyclic gate sequence (`gates i` reads only wires `< n + i.val`).
  gates : (i : Fin numGates) → MonoGateOp (n + i.val)
  -- Output wire index (`< n + numGates`).
  output : Fin (n + numGates)

/-- Evaluate wire `w` of `C : MonoAC0Circuit n` on `x : Cube n`. -/
def MonoAC0Circuit.evalWire {n : Nat} (C : MonoAC0Circuit n) (x : Cube n)
    (w : Fin (n + C.numGates)) : Bool :=
  evalMonoWire n C.numGates C.gates x w

/-- Evaluate the output of `C : MonoAC0Circuit n` on `x : Cube n`. -/
def MonoAC0Circuit.eval {n : Nat} (C : MonoAC0Circuit n) (x : Cube n) : Bool :=
  C.evalWire x C.output

/-- Depth of wire `w` in `C : MonoAC0Circuit n`. -/
def MonoAC0Circuit.wireDepth {n : Nat} (C : MonoAC0Circuit n) (w : Fin (n + C.numGates)) : Nat :=
  monoWireDepth n C.numGates C.gates w

/-- Overall depth of `C : MonoAC0Circuit n` (maximum depth over all wires `< n + C.numGates`). -/
def MonoAC0Circuit.depth {n : Nat} (C : MonoAC0Circuit n) : Nat :=
  (Finset.univ : Finset (Fin (n + C.numGates))).sup C.wireDepth

private theorem evalMonoWire_const {n numGates : Nat}
    (gates : (i : Fin numGates) → MonoGateOp (n + i.val))
    (x : Cube n) (w : Fin (n + numGates)) (hge : ¬ w.val < n)
    {b : Bool} (hg : gates ⟨w.val - n, by omega⟩ = .const b) :
    evalMonoWire n numGates gates x w = b := by
  conv_lhs =>
    unfold evalMonoWire
    simp only [hge, ↓reduceDIte]
    rw [hg]

private theorem evalMonoWire_bigOr {n numGates : Nat}
    (gates : (i : Fin numGates) → MonoGateOp (n + i.val))
    (x : Cube n) (w : Fin (n + numGates)) (hge : ¬ w.val < n)
    {ws : List (Fin (n + (w.val - n)))}
    (hg : gates ⟨w.val - n, by omega⟩ = .bigOr ws) :
    evalMonoWire n numGates gates x w =
      ws.any (fun u => evalMonoWire n numGates gates x ⟨u.val, by omega⟩) := by
  conv_lhs =>
    unfold evalMonoWire
    simp only [hge, ↓reduceDIte]
    rw [hg]

private theorem evalMonoWire_bigAnd {n numGates : Nat}
    (gates : (i : Fin numGates) → MonoGateOp (n + i.val))
    (x : Cube n) (w : Fin (n + numGates)) (hge : ¬ w.val < n)
    {ws : List (Fin (n + (w.val - n)))}
    (hg : gates ⟨w.val - n, by omega⟩ = .bigAnd ws) :
    evalMonoWire n numGates gates x w =
      ws.all (fun u => evalMonoWire n numGates gates x ⟨u.val, by omega⟩) := by
  conv_lhs =>
    unfold evalMonoWire
    simp only [hge, ↓reduceDIte]
    rw [hg]

/-- Every `MonoAC0Circuit n` computes a monotone Boolean function on `Cube n`. -/
theorem MonoAC0Circuit.monotone {n : Nat} (C : MonoAC0Circuit n) {x y : Cube n}
    (hxy : ∀ i : Fin n, x i = true → y i = true) :
    C.eval x = true → C.eval y = true := by
  suffices h : ∀ (m : Nat) (w : Fin (n + C.numGates)), w.val = m →
      C.evalWire x w = true → C.evalWire y w = true from
    h C.output.val C.output rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w hwm hwx
    subst hwm
    by_cases hlt : w.val < n
    · unfold MonoAC0Circuit.evalWire evalMonoWire at hwx ⊢
      simp only [hlt, ↓reduceDIte] at hwx ⊢
      exact hxy ⟨w.val, hlt⟩ hwx
    · unfold MonoAC0Circuit.evalWire at hwx ⊢
      cases hg : C.gates ⟨w.val - n, by omega⟩ with
      | const b =>
        rw [evalMonoWire_const C.gates x w hlt hg] at hwx
        rw [evalMonoWire_const C.gates y w hlt hg]
        exact hwx
      | bigOr ws =>
        rw [evalMonoWire_bigOr C.gates x w hlt hg] at hwx
        rw [evalMonoWire_bigOr C.gates y w hlt hg]
        rw [List.any_eq_true] at hwx ⊢
        rcases hwx with ⟨u, hu, hux⟩
        have hu_lt : u.val < w.val := by
          have := u.isLt; change u.val < n + (w.val - n) at this; omega
        exact ⟨u, hu, ih u.val hu_lt ⟨u.val, by omega⟩ rfl hux⟩
      | bigAnd ws =>
        rw [evalMonoWire_bigAnd C.gates x w hlt hg] at hwx
        rw [evalMonoWire_bigAnd C.gates y w hlt hg]
        rw [List.all_eq_true] at hwx ⊢
        intro u hu
        have hu_lt : u.val < w.val := by
          have := u.isLt; change u.val < n + (w.val - n) at this; omega
        exact ih u.val hu_lt ⟨u.val, by omega⟩ rfl (hwx u hu)

/-- Translate a `MonoGateOp m` into a `mod3`-free `AC0ParityLowerBound.AC0GateOp`. -/
def monoGateToAC0 {m : Nat} : MonoGateOp m → AC0ParityLowerBound.AC0GateOp
  | .const b => .const b
  | .bigOr ws => .orGate (ws.map Fin.val)
  | .bigAnd ws => .andGate (ws.map Fin.val)

/-- Compile a `MonoAC0Circuit n` into a well-formed, `mod3`-free `AC0ParityLowerBound.AC0Circuit`
with `n` `.input` gates followed by `C.numGates` monotone gates. -/
def MonoAC0Circuit.toAC0Circuit {n : Nat} (C : MonoAC0Circuit n) :
    AC0ParityLowerBound.AC0Circuit :=
  { varCount := n
    gates := (List.finRange n).map (fun i => .input i.val) ++
      (List.finRange C.numGates).map (fun i => monoGateToAC0 (C.gates i))
    output := C.output.val }

private theorem monoToAC0_gates_len {n : Nat} (C : MonoAC0Circuit n) :
    C.toAC0Circuit.gates.length = n + C.numGates := by
  simp [MonoAC0Circuit.toAC0Circuit]

private theorem monoToAC0_gates_lt {n : Nat} (C : MonoAC0Circuit n) (i : Nat) (hi : i < n) :
    C.toAC0Circuit.gates[i]'(by rw [monoToAC0_gates_len]; omega) = .input i := by
  simp [MonoAC0Circuit.toAC0Circuit, List.getElem_append_left, hi]

private theorem monoToAC0_gates_ge {n : Nat} (C : MonoAC0Circuit n) (i : Nat)
    (hi : n ≤ i) (hlt : i < n + C.numGates) :
    C.toAC0Circuit.gates[i]'(by rw [monoToAC0_gates_len]; exact hlt) =
      monoGateToAC0 (C.gates ⟨i - n, by omega⟩) := by
  simp only [MonoAC0Circuit.toAC0Circuit]
  rw [List.getElem_append_right (by simp only [List.length_map, List.length_finRange]; omega)]
  simp only [List.length_map, List.length_finRange, List.getElem_map]
  exact congrArg (fun j => monoGateToAC0 (C.gates j)) (by simp)

private theorem mono_ac0Depths_foldl_len (gs : List AC0ParityLowerBound.AC0GateOp) (ds : List Nat) :
    (gs.foldl (fun acc g => acc ++ [AC0ParityLowerBound.ac0GateDepth acc g]) ds).length =
      ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g rest ih =>
    rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem mono_ac0Depths_len (gs : List AC0ParityLowerBound.AC0GateOp) :
    (AC0ParityLowerBound.ac0Depths gs).length = gs.length := by
  unfold AC0ParityLowerBound.ac0Depths
  simpa using mono_ac0Depths_foldl_len gs []

/-- **Pure-`AC⁰` Circuit Embedding (`MonoAC0Circuit.toAC0Circuit_spec`):**
Every `MonoAC0Circuit n` compiles to a well-formed, `mod3`-free `AC0ParityLowerBound.AC0Circuit`
with `varCount = n`, `gates.length = n + C.numGates`, `depth = C.depth`, and identical evaluation
on `AC0DepthHierarchyHRST17Atlas.wordOfFun x` for every `x : Cube n`. -/
theorem MonoAC0Circuit.toAC0Circuit_spec {n : Nat} (C : MonoAC0Circuit n) :
    C.toAC0Circuit.WellFormed ∧
    AC0DepthHierarchyHRST17Atlas.isPureAC0 C.toAC0Circuit ∧
    C.toAC0Circuit.varCount = n ∧
    C.toAC0Circuit.gates.length = n + C.numGates ∧
    C.toAC0Circuit.depth = C.depth ∧
    ∀ x : Cube n, C.toAC0Circuit.eval (AC0DepthHierarchyHRST17Atlas.wordOfFun x) = C.eval x := by
  have hlen : C.toAC0Circuit.gates.length = n + C.numGates := monoToAC0_gates_len C
  have hwf : C.toAC0Circuit.WellFormed := by
    refine ⟨by rw [hlen]; exact C.output.isLt, fun i => ?_⟩
    have hi_len : i.val < n + C.numGates := by rw [← hlen]; exact i.isLt
    by_cases hlt : i.val < n
    · rw [monoToAC0_gates_lt C i.val hlt]
      simp [AC0ParityLowerBound.AC0GateOp.valid, MonoAC0Circuit.toAC0Circuit, hlt]
    · rw [monoToAC0_gates_ge C i.val (Nat.le_of_not_lt hlt) hi_len]
      cases hg : C.gates ⟨i.val - n, by omega⟩ with
      | const b => rfl
      | bigOr ws =>
        simp only [monoGateToAC0, AC0ParityLowerBound.AC0GateOp.valid, List.all_map,
          List.all_eq_true, Function.comp_def, decide_eq_true_eq]
        intro u _; omega
      | bigAnd ws =>
        simp only [monoGateToAC0, AC0ParityLowerBound.AC0GateOp.valid, List.all_map,
          List.all_eq_true, Function.comp_def, decide_eq_true_eq]
        intro u _; omega
  have hpure : AC0DepthHierarchyHRST17Atlas.isPureAC0 C.toAC0Circuit := by
    intro g hg srcs hmod
    simp only [MonoAC0Circuit.toAC0Circuit, List.mem_append, List.mem_map, List.mem_finRange] at hg
    rcases hg with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · cases hmod
    · cases hg_i : C.gates i <;> simp [monoGateToAC0, hg_i] at hmod
  have hwire : ∀ (x : Cube n) (m : Nat) (w : Fin (n + C.numGates)), w.val = m →
      AC0DepthHierarchyHRST17Atlas.wireVal C.toAC0Circuit
          (AC0DepthHierarchyHRST17Atlas.wordOfFun x) w.val = C.evalWire x w ∧
        AC0DepthHierarchyHRST17Atlas.wireDepth C.toAC0Circuit w.val = C.wireDepth w := by
    intro x m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro w hwm
      subst hwm
      have hw_len : w.val < C.toAC0Circuit.gates.length := by rw [hlen]; exact w.isLt
      rw [AC0DepthHierarchyHRST17Atlas.wireVal_at_gate C.toAC0Circuit _ w.val hw_len,
        AC0DepthHierarchyHRST17Atlas.wireDepth_at_gate C.toAC0Circuit w.val hw_len]
      by_cases hlt : w.val < n
      · rw [monoToAC0_gates_lt C w.val hlt]
        constructor
        · simp only [AC0ParityLowerBound.AC0GateOp.eval,
            AC0DepthHierarchyHRST17Atlas.lookup_wordOfFun x ⟨w.val, hlt⟩]
          unfold MonoAC0Circuit.evalWire evalMonoWire
          simp [hlt]
        · simp only [AC0ParityLowerBound.ac0GateDepth]
          unfold MonoAC0Circuit.wireDepth monoWireDepth
          simp [hlt]
      · rw [monoToAC0_gates_ge C w.val (Nat.le_of_not_lt hlt) w.isLt]
        unfold MonoAC0Circuit.evalWire evalMonoWire MonoAC0Circuit.wireDepth monoWireDepth
        simp only [hlt, ↓reduceDIte]
        cases hg : C.gates ⟨w.val - n, by omega⟩ with
        | const b => simp [monoGateToAC0, AC0ParityLowerBound.AC0GateOp.eval,
            AC0ParityLowerBound.ac0GateDepth]
        | bigOr ws =>
          constructor
          · simp only [monoGateToAC0, AC0ParityLowerBound.AC0GateOp.eval, List.any_map]
            congr 1
            funext u
            have hu_lt : u.val < w.val := by
              have := u.isLt; change u.val < n + (w.val - n) at this; omega
            have htk := AC0DepthHierarchyHRST17Atlas.wireVal_take_eq C.toAC0Circuit
              (AC0DepthHierarchyHRST17Atlas.wordOfFun x) w.val u.val (le_of_lt hw_len) hu_lt
            have ihu := (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1
            exact htk.trans ihu
          · simp only [monoGateToAC0, AC0ParityLowerBound.ac0GateDepth, List.foldl_map]
            congr 1
            refine mono_foldl_congr ws _ _ 0 fun u _ => ?_
            have hu_lt : u.val < w.val := by
              have := u.isLt; change u.val < n + (w.val - n) at this; omega
            have htk := AC0DepthHierarchyHRST17Atlas.wireDepth_take_eq C.toAC0Circuit
              w.val u.val (le_of_lt hw_len) hu_lt
            have ihu := (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).2
            exact htk.trans ihu
        | bigAnd ws =>
          constructor
          · simp only [monoGateToAC0, AC0ParityLowerBound.AC0GateOp.eval, List.all_map]
            congr 1
            funext u
            have hu_lt : u.val < w.val := by
              have := u.isLt; change u.val < n + (w.val - n) at this; omega
            have htk := AC0DepthHierarchyHRST17Atlas.wireVal_take_eq C.toAC0Circuit
              (AC0DepthHierarchyHRST17Atlas.wordOfFun x) w.val u.val (le_of_lt hw_len) hu_lt
            have ihu := (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1
            exact htk.trans ihu
          · simp only [monoGateToAC0, AC0ParityLowerBound.ac0GateDepth, List.foldl_map]
            congr 1
            refine mono_foldl_congr ws _ _ 0 fun u _ => ?_
            have hu_lt : u.val < w.val := by
              have := u.isLt; change u.val < n + (w.val - n) at this; omega
            have htk := AC0DepthHierarchyHRST17Atlas.wireDepth_take_eq C.toAC0Circuit
              w.val u.val (le_of_lt hw_len) hu_lt
            have ihu := (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).2
            exact htk.trans ihu
  have hdep_eq : C.toAC0Circuit.depth = C.depth := by
    apply le_antisymm
    · unfold AC0ParityLowerBound.AC0Circuit.depth
      have hfold : ∀ (l : List Nat) (init bound : Nat),
          init ≤ bound → (∀ a ∈ l, a ≤ bound) → l.foldl max init ≤ bound := by
        intro l
        induction l with
        | nil => intro init bound hi _; exact hi
        | cons a rest ihr =>
          intro init bound hi hf
          exact ihr (max init a) bound (max_le hi (hf a List.mem_cons_self))
            (fun b hb => hf b (List.mem_cons_of_mem _ hb))
      exact hfold (AC0ParityLowerBound.ac0Depths C.toAC0Circuit.gates) 0 C.depth
        (Nat.zero_le _) fun d hd => by
          rw [List.mem_iff_getElem] at hd
          rcases hd with ⟨i, hi, rfl⟩
          have hi_len : i < n + C.numGates := by
            simpa [mono_ac0Depths_len, hlen] using hi
          let ds := AC0ParityLowerBound.ac0Depths C.toAC0Circuit.gates
          have hi' : i < ds.length := hi
          have hget : ds[i]'hi' = AC0DepthHierarchyHRST17Atlas.wireDepth C.toAC0Circuit i := by
            unfold AC0DepthHierarchyHRST17Atlas.wireDepth
            change ds[i]'hi' = ds.getD i 0
            simp [List.getD_eq_getElem?_getD, hi']
          change ds[i]'hi' ≤ C.depth
          rw [hget, (hwire (fun _ => false) i ⟨i, hi_len⟩ rfl).2]
          exact Finset.le_sup (f := C.wireDepth)
            (Finset.mem_univ (⟨i, hi_len⟩ : Fin (n + C.numGates)))
    · unfold MonoAC0Circuit.depth
      apply Finset.sup_le
      intro w _
      rw [← (hwire (fun _ => false) w.val w rfl).2]
      exact AC0DepthHierarchyHRST17Atlas.wireDepth_le_depth C.toAC0Circuit w.val (by rw [hlen]; exact w.isLt)
  refine ⟨hwf, hpure, rfl, hlen, hdep_eq, fun x => ?_⟩
  exact (hwire x C.output.val C.output rfl).1

/-- Multi-output monotone `AC⁰` stage with `M` designated output wires. -/
structure MonoStage (n M : Nat) where
  -- Number of internal gates.
  numGates : Nat
  -- Acyclic gate sequence (`gates i` reads only wires `< n + i.val`).
  gates : (i : Fin numGates) → MonoGateOp (n + i.val)
  -- The `M` output wire indices (`< n + numGates`).
  outputs : Fin M → Fin (n + numGates)

/-- Evaluate the `j`-th output wire of `S : MonoStage n M` on `x : Cube n`. -/
def MonoStage.evalVec {n M : Nat} (S : MonoStage n M) (x : Cube n) (j : Fin M) : Bool :=
  evalMonoWire n S.numGates S.gates x (S.outputs j)

/-- Wire depth of `w` in `S : MonoStage n M`. -/
def MonoStage.wireDepth {n M : Nat} (S : MonoStage n M) (w : Fin (n + S.numGates)) : Nat :=
  monoWireDepth n S.numGates S.gates w

/-- Maximum wire depth over all wires in `S : MonoStage n M`. -/
def MonoStage.maxDepth {n M : Nat} (S : MonoStage n M) : Nat :=
  (Finset.univ : Finset (Fin (n + S.numGates))).sup S.wireDepth

/-- Construct the depth-`1` initial monotone stage of `M` fan-in-`A` `AND` gates directly over the
`n` input wires. -/
def MonoStage.initAndLayer (n M A : Nat) (T : Fin M → Fin A → Fin n) : MonoStage n M where
  numGates := M
  gates := fun i => .bigAnd ((List.finRange A).map fun k => ⟨(T i k).val, by omega⟩)
  outputs := fun i => ⟨n + i.val, by omega⟩

/-- Evaluation and depth invariants of `MonoStage.initAndLayer`. -/
theorem MonoStage.initAndLayer_spec (n M A : Nat) (T : Fin M → Fin A → Fin n) :
    (MonoStage.initAndLayer n M A T).numGates = M ∧
    (MonoStage.initAndLayer n M A T).maxDepth ≤ 1 ∧
    ∀ (x : Cube n) (i : Fin M),
      (MonoStage.initAndLayer n M A T).evalVec x i =
        decide (∀ k : Fin A, x (T i k) = true) := by
  refine ⟨rfl, ?_, fun x i => ?_⟩
  · unfold MonoStage.maxDepth MonoStage.wireDepth
    apply Finset.sup_le
    intro w _
    by_cases hlt : w.val < n
    · unfold monoWireDepth; simp [hlt]
    · unfold monoWireDepth
      simp only [hlt, ↓reduceDIte, MonoStage.initAndLayer]
      rw [Nat.add_comm 1 _]
      apply Nat.succ_le_succ
      apply mono_foldl_max_le _ _ _ 0 (le_refl 0)
      intro u hu
      simp only [List.mem_map, List.mem_finRange] at hu
      rcases hu with ⟨k, _, rfl⟩
      unfold monoWireDepth
      simp [(T _ k).isLt]
  · unfold MonoStage.evalVec
    dsimp only [MonoStage.initAndLayer]
    have hge_n : ¬ (n + i.val < n) := by omega
    conv_lhs =>
      unfold evalMonoWire
      simp only [hge_n, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [List.all_map, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    simp only [List.mem_finRange, Function.comp_def, true_implies]
    have hin : ∀ k : Fin A,
        evalMonoWire n M (fun i => .bigAnd ((List.finRange A).map fun k => ⟨(T i k).val, by omega⟩))
          x ⟨(T i k).val, by omega⟩ = x (T i k) := by
      intro k
      unfold evalMonoWire
      simp [(T i k).isLt]
    simp_rw [hin]

/-- Append one monotone layer of `M'` gates (`isOr = true` for `OR`, `false` for `AND`), each
reading `t` output wires of `S` indexed by `children j'`. -/
def MonoStage.appendLayer {n M M' t : Nat} (S : MonoStage n M) (isOr : Bool)
    (children : Fin M' → Fin t → Fin M) : MonoStage n M' where
  numGates := S.numGates + M'
  gates := fun i =>
    if h : i.val < S.numGates then
      (S.gates ⟨i.val, h⟩).lift (by rfl)
    else
      let j' : Fin M' := ⟨i.val - S.numGates, by omega⟩
      let ws : List (Fin (n + i.val)) :=
        (List.finRange t).map fun k => ⟨(S.outputs (children j' k)).val, by omega⟩
      if isOr then .bigOr ws else .bigAnd ws
  outputs := fun j' => ⟨n + S.numGates + j'.val, by omega⟩

/-- Exact evaluation, gate count, and depth invariants for `MonoStage.appendLayer`. -/
theorem MonoStage.appendLayer_spec {n M M' t : Nat} (S : MonoStage n M) (isOr : Bool)
    (children : Fin M' → Fin t → Fin M) :
    (S.appendLayer isOr children).numGates = S.numGates + M' ∧
    (S.appendLayer isOr children).maxDepth ≤ S.maxDepth + 1 ∧
    ∀ (x : Cube n) (j' : Fin M'),
      (S.appendLayer isOr children).evalVec x j' =
        if isOr then decide (∃ k : Fin t, S.evalVec x (children j' k) = true)
        else decide (∀ k : Fin t, S.evalVec x (children j' k) = true) := by
  set S' := S.appendLayer isOr children
  have hagree : ∀ (i : Fin S.numGates) (hi : i.val < S'.numGates),
      S'.gates ⟨i.val, hi⟩ = (S.gates i).lift (by rfl) := by
    intro i hi
    change (if h : i.val < S.numGates then _ else _) = _
    simp only [i.isLt, ↓reduceDIte]
  have hle : S.numGates ≤ S'.numGates := Nat.le_add_right _ _
  have hev_pre : ∀ (x : Cube n) (w : Fin (n + S.numGates)),
      evalMonoWire n S'.numGates S'.gates x ⟨w.val, by omega⟩ =
        evalMonoWire n S.numGates S.gates x w :=
    fun x w => evalMonoWire_prefix n S.numGates S'.numGates S.gates S'.gates hagree hle x w
  have hdep_pre : ∀ (w : Fin (n + S.numGates)),
      monoWireDepth n S'.numGates S'.gates ⟨w.val, by omega⟩ =
        monoWireDepth n S.numGates S.gates w :=
    fun w => monoWireDepth_prefix n S.numGates S'.numGates S.gates S'.gates hagree hle w
  refine ⟨rfl, ?_, fun x j' => ?_⟩
  · unfold MonoStage.maxDepth MonoStage.wireDepth
    apply Finset.sup_le
    intro w _
    by_cases hpre : w.val < n + S.numGates
    · have hw := hdep_pre ⟨w.val, hpre⟩
      have hle_max : monoWireDepth n S.numGates S.gates ⟨w.val, hpre⟩ ≤ S.maxDepth :=
        Finset.le_sup (f := S.wireDepth) (Finset.mem_univ (⟨w.val, hpre⟩ : Fin (n + S.numGates)))
      exact hw ▸ le_trans hle_max (Nat.le_add_right _ _)
    · have hge_n : ¬ w.val < n := by omega
      have hge_s : ¬ (w.val - n < S.numGates) := by omega
      have hnum : S'.numGates = S.numGates + M' := rfl
      have hw_lt' : w.val < n + (S.numGates + M') := hnum ▸ w.isLt
      have hj_lt : (w.val - n) - S.numGates < M' := by omega
      have hgate : S'.gates ⟨w.val - n, by omega⟩ =
            let ws : List (Fin (n + (w.val - n))) :=
              (List.finRange t).map fun k =>
                ⟨(S.outputs (children ⟨(w.val - n) - S.numGates, hj_lt⟩ k)).val, by omega⟩
            if isOr then .bigOr ws else .bigAnd ws := by
          change (if h : w.val - n < S.numGates then _ else _) = _
          simp only [hge_s, ↓reduceDIte]
      conv_lhs =>
        unfold monoWireDepth
        simp only [hge_n, ↓reduceDIte]
        rw [hgate]
      cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals
        rw [Nat.add_comm 1 _]
        apply Nat.succ_le_succ
        apply mono_foldl_max_le _ _ _ S.maxDepth (Nat.zero_le _)
        intro u hu
        simp only [List.mem_map, List.mem_finRange] at hu
        rcases hu with ⟨k, _, rfl⟩
        have h1 := hdep_pre (S.outputs (children ⟨(w.val - n) - S.numGates, hj_lt⟩ k))
        have h2 : monoWireDepth n S.numGates S.gates
            (S.outputs (children ⟨(w.val - n) - S.numGates, hj_lt⟩ k)) ≤ S.maxDepth :=
          Finset.le_sup (f := S.wireDepth) (Finset.mem_univ _)
        exact (h1.trans_le h2)
  · unfold MonoStage.evalVec
    dsimp only [S', MonoStage.appendLayer]
    have hge_n : ¬ n + S.numGates + j'.val < n := by omega
    have hge_s : ¬ ((n + S.numGates + j'.val) - n < S.numGates) := by omega
    have hgate : (if h : n + S.numGates + j'.val - n < S.numGates then
          (S.gates ⟨n + S.numGates + j'.val - n, h⟩).lift (by rfl)
        else
          let j0 : Fin M' := ⟨n + S.numGates + j'.val - n - S.numGates, by omega⟩
          let ws : List (Fin (n + (n + S.numGates + j'.val - n))) :=
            (List.finRange t).map fun k => ⟨(S.outputs (children j0 k)).val, by omega⟩
          if isOr then .bigOr ws else .bigAnd ws) =
        let ws : List (Fin (n + (n + S.numGates + j'.val - n))) :=
          (List.finRange t).map fun k => ⟨(S.outputs (children j' k)).val, by omega⟩
        if isOr then .bigOr ws else .bigAnd ws := by
      simp only [hge_s, ↓reduceDIte]
      have hj0 : (⟨n + S.numGates + j'.val - n - S.numGates, by omega⟩ : Fin M') = j' := by
        refine Fin.ext ?_
        dsimp only
        omega
      simp only [hj0]
    conv_lhs =>
      unfold evalMonoWire
      simp only [hge_n, ↓reduceDIte]
      rw [hgate]
    have hin : ∀ k : Fin t,
        evalMonoWire n S'.numGates S'.gates x ⟨(S.outputs (children j' k)).val, by omega⟩ =
          S.evalVec x (children j' k) := fun k => hev_pre x (S.outputs (children j' k))
    cases isOr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.all_map, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
      simp only [List.mem_finRange, Function.comp_def, true_implies]
      refine ⟨fun h k => (hin k).symm.trans (h k), fun h k => (hin k).trans (h k)⟩
    · simp only [↓reduceIte]
      rw [List.any_map, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      simp only [List.mem_finRange, Function.comp_def, true_and]
      refine ⟨fun ⟨k, hk⟩ => ⟨k, (hin k).symm.trans hk⟩,
        fun ⟨k, hk⟩ => ⟨k, (hin k).trans hk⟩⟩

/-- Cap a `MonoStage n M` with a single top `OR` or `AND` gate over `t` child indices. -/
def MonoStage.topGate {n M t : Nat} (S : MonoStage n M) (isOr : Bool)
    (children : Fin t → Fin M) : MonoAC0Circuit n :=
  let S' := S.appendLayer isOr (fun (_ : Fin 1) => children)
  { numGates := S'.numGates
    gates := S'.gates
    output := S'.outputs 0 }

/-- Exact evaluation, gate count, and depth invariants for `MonoStage.topGate`. -/
theorem MonoStage.topGate_spec {n M t : Nat} (S : MonoStage n M) (isOr : Bool)
    (children : Fin t → Fin M) :
    (S.topGate isOr children).numGates = S.numGates + 1 ∧
    (S.topGate isOr children).depth ≤ S.maxDepth + 1 ∧
    ∀ x : Cube n,
      (S.topGate isOr children).eval x =
        if isOr then decide (∃ k : Fin t, S.evalVec x (children k) = true)
        else decide (∀ k : Fin t, S.evalVec x (children k) = true) := by
  have h := S.appendLayer_spec isOr (fun (_ : Fin 1) => children)
  dsimp only [MonoStage.topGate, MonoAC0Circuit.eval, MonoAC0Circuit.evalWire,
    MonoAC0Circuit.depth, MonoAC0Circuit.wireDepth]
  exact ⟨h.1, h.2.1, fun x => h.2.2 x 0⟩

/-! ## Section 2: Elementary Exponential Bounds & Finite Multiplicative Chernoff Tails -/

/-- For `0 ≤ u ≤ 1`, `Real.exp (-u) ≤ 1 - u / 2`. -/
theorem exp_neg_le_one_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) ≤ 1 - u / 2 := by
  have hsum : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu0 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one] at h
    linarith
  have hprod : 1 ≤ (1 - u / 2) * (1 + u + u ^ 2 / 2) := by
    have hid : (1 - u / 2) * (1 + u + u ^ 2 / 2) = 1 + u * (2 - u ^ 2) / 4 := by ring
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hpos : 0 ≤ u * (2 - u ^ 2) / 4 := by nlinarith
    linarith
  have hmul : 1 ≤ (1 - u / 2) * Real.exp u :=
    hprod.trans (mul_le_mul_of_nonneg_left hsum (by linarith))
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  calc Real.exp (-u) = 1 * Real.exp (-u) := (one_mul _).symm
    _ ≤ ((1 - u / 2) * Real.exp u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hmul hexp_pos.le
    _ = (1 - u / 2) * (Real.exp u * Real.exp (-u)) := by ring
    _ = 1 - u / 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- For `|t| ≤ 1`, `Real.exp t ≤ 1 + t + t ^ 2`. -/
theorem exp_le_one_add_add_sq {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have hb := Real.exp_bound ht (show 0 < 3 by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_succ,
    Nat.cast_one, Nat.cast_ofNat, Nat.cast_mul, div_one] at hb
  have habs_sq : |t| ^ 3 * ((3 + 1 : ℝ) / ((3 * (2 * 1) : ℝ) * 3)) ≤ t ^ 2 / 2 := by
    have h1 : |t| ^ 3 = |t| ^ 2 * |t| := by ring
    have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
    have h3 : |t| ^ 3 ≤ t ^ 2 := by
      rw [h1, h2]
      exact mul_le_of_le_one_right (sq_nonneg t) ht
    have h4 : ((3 + 1 : ℝ) / ((3 * (2 * 1) : ℝ) * 3)) = 2 / 9 := by norm_num
    rw [h4]
    linarith [sq_nonneg t]
  have hle := (abs_sub_le_iff.mp hb).1
  linarith

/-- For `0 ≤ u ≤ 1`, `Real.exp (u / 2) ≤ 1 + u`. -/
theorem exp_half_le_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (u / 2) ≤ 1 + u := by
  have hsq : (Real.exp (u / 2)) ^ 2 ≤ (1 + u) ^ 2 := by
    have hexp_sq : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
      rw [sq, ← Real.exp_add, add_halves]
    have hbd := exp_le_one_add_add_sq (abs_le.mpr ⟨by linarith, hu1⟩)
    rw [hexp_sq]
    nlinarith
  have h1 : |Real.exp (u / 2)| ≤ |1 + u| := sq_le_sq.mp hsq
  rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (by linarith)] at h1
  exact h1

/-- For `0 ≤ β ≤ 1 / 2`, `Real.exp (-β - 2 * β ^ 2) ≤ 1 - β` (and hence `Real.exp (-2 * β) ≤ 1 - β`). -/
theorem exp_neg_sub_two_sq_le_one_sub {β : ℝ} (_h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) :
    Real.exp (-β - 2 * β ^ 2) ≤ 1 - β := by
  have hexp : 1 + (β + 2 * β ^ 2) ≤ Real.exp (β + 2 * β ^ 2) := by
    linarith [Real.add_one_le_exp (β + 2 * β ^ 2)]
  have hprod : 1 ≤ (1 - β) * (1 + (β + 2 * β ^ 2)) := by
    have hid : (1 - β) * (1 + (β + 2 * β ^ 2)) = 1 + β ^ 2 * (1 - 2 * β) := by ring
    have hpos : 0 ≤ β ^ 2 * (1 - 2 * β) := mul_nonneg (sq_nonneg β) (by linarith)
    linarith
  have hmul : 1 ≤ (1 - β) * Real.exp (β + 2 * β ^ 2) :=
    hprod.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hexp_pos : 0 < Real.exp (-β - 2 * β ^ 2) := Real.exp_pos _
  calc Real.exp (-β - 2 * β ^ 2) = 1 * Real.exp (-β - 2 * β ^ 2) := (one_mul _).symm
    _ ≤ ((1 - β) * Real.exp (β + 2 * β ^ 2)) * Real.exp (-β - 2 * β ^ 2) :=
        mul_le_mul_of_nonneg_right hmul hexp_pos.le
    _ = (1 - β) * (Real.exp (β + 2 * β ^ 2) * Real.exp (-β - 2 * β ^ 2)) := by ring
    _ = 1 - β := by
        rw [← Real.exp_add, show (β + 2 * β ^ 2) + (-β - 2 * β ^ 2) = 0 by ring,
          Real.exp_zero, mul_one]

/-- For every real `β`, `Real.exp (-β) ≤ 1 - β * Real.exp (-β)`. -/
theorem exp_neg_le_one_sub_mul_exp_neg (β : ℝ) :
    Real.exp (-β) ≤ 1 - β * Real.exp (-β) := by
  have h1 : (1 + β) * Real.exp (-β) ≤ Real.exp β * Real.exp (-β) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp β]) (Real.exp_pos _).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  linarith

/-- Product-expectation identity over `Fin M → α`:
`∑ ω : Fin M → α, ∏ i : Fin M, g (ω i) = (∑ a : α, g a) ^ M`. -/
theorem sum_pi_prod_eq_pow {α : Type*} [Fintype α] (M : Nat) (g : α → ℝ) :
    (∑ ω : Fin M → α, ∏ i : Fin M, g (ω i)) = (∑ a : α, g a) ^ M := by
  induction M with
  | zero =>
    have hcard1 : (Finset.univ : Finset (Fin 0 → α)).card = 1 := by simp
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hcard1
    rw [hf, Finset.sum_singleton]
    simp
  | succ M ih =>
    let e : (α × (Fin M → α)) ≃ (Fin (M + 1) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun ω => (ω 0, Fin.tail ω)
        left_inv := fun p => by ext <;> simp
        right_inv := fun ω => Fin.cons_self_tail ω }
    rw [← Equiv.sum_comp e]
    dsimp only [e]
    simp only [Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ih, pow_succ']

private theorem sum_exp_indicator_eq {α : Type*} [Fintype α] (M : Nat)
    (good : α → Bool) (t : ℝ) :
    let q : ℝ := ((Finset.univ.filter (fun a : α => good a = true)).card : ℝ) /
      (Fintype.card α : ℝ)
    (∑ ω : Fin M → α, Real.exp (t * ((Finset.univ.filter (fun i : Fin M =>
        good (ω i) = true)).card : ℝ))) =
      (Fintype.card α : ℝ) ^ M * (1 + q * (Real.exp t - 1)) ^ M := by
  intro q
  by_cases hα : Fintype.card α = 0
  · have hEmpty : IsEmpty α := Fintype.card_eq_zero_iff.mp hα
    cases M with
    | zero => simp
    | succ M =>
      have _ : IsEmpty (Fin (M + 1) → α) := ⟨fun f => hEmpty.false (f 0)⟩
      have huniv : (Finset.univ : Finset (Fin (M + 1) → α)) = ∅ :=
        Finset.univ_eq_empty
      rw [huniv]
      simp
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hα)
  have hterm : ∀ ω : Fin M → α,
      Real.exp (t * ((Finset.univ.filter (fun i : Fin M => good (ω i) = true)).card : ℝ)) =
        ∏ i : Fin M, (if good (ω i) = true then Real.exp t else 1) := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    cases good (ω i) <;> simp
  simp_rw [hterm]
  rw [sum_pi_prod_eq_pow M (fun a => if good a = true then Real.exp t else 1)]
  have hsingle : (∑ a : α, (if good a = true then Real.exp t else 1)) =
      (Fintype.card α : ℝ) * (1 + q * (Real.exp t - 1)) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset α))
      (p := fun a => good a = true) (f := fun a => if good a = true then Real.exp t else 1)
    have h1 : (∑ a ∈ Finset.univ.filter (fun a : α => good a = true),
        (if good a = true then Real.exp t else 1)) =
        ((Finset.univ.filter (fun a : α => good a = true)).card : ℝ) * Real.exp t := by
      have hcongr : (∑ a ∈ Finset.univ.filter (fun a : α => good a = true),
          (if good a = true then Real.exp t else 1)) =
          ∑ _a ∈ Finset.univ.filter (fun a : α => good a = true), Real.exp t :=
        Finset.sum_congr rfl fun a ha => by
          simp only [(Finset.mem_filter.mp ha).2, ↓reduceIte]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ a ∈ Finset.univ.filter (fun a : α => ¬ good a = true),
        (if good a = true then Real.exp t else 1)) =
        ((Finset.univ.filter (fun a : α => ¬ good a = true)).card : ℝ) := by
      have hcongr : (∑ a ∈ Finset.univ.filter (fun a : α => ¬ good a = true),
          (if good a = true then Real.exp t else 1)) =
          ∑ _a ∈ Finset.univ.filter (fun a : α => ¬ good a = true), (1 : ℝ) :=
        Finset.sum_congr rfl fun a ha => by
          have hga : good a = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp ha).2
          simp [hga]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.univ.filter (fun a : α => good a = true)).card : ℝ) +
        ((Finset.univ.filter (fun a : α => ¬ good a = true)).card : ℝ) =
        (Fintype.card α : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
        (p := fun a => good a = true))
    rw [← hsplit, h1, h2]
    dsimp [q]
    field_simp [hα_pos.ne']
    linarith
  rw [hsingle, mul_pow]

/-- **Finite Multiplicative Chernoff Upper Tail (`chernoff_upper_fin`):**
For any finite nonempty alphabet `α`, sample count `M`, predicate `good : α → Bool` of density
`q ≤ p₀`, and `0 ≤ δ ≤ 1`,
`#{ω : Fin M → α | (1 + δ) * p₀ * M ≤ X ω} ≤ (Fintype.card α : ℝ)^M * exp(-(δ² * p₀ * M) / 4)`. -/
theorem chernoff_upper_fin {α : Type*} [Fintype α] [Nonempty α] (M : Nat)
    (good : α → Bool) {p₀ δ : ℝ} (hp₀ : 0 ≤ p₀) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hq : ((Finset.univ.filter (fun a : α => good a = true)).card : ℝ) /
        (Fintype.card α : ℝ) ≤ p₀) :
    ((Finset.univ.filter (fun ω : Fin M → α =>
        (1 + δ) * p₀ * (M : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin M => good (ω i) = true)).card : ℝ))).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ M * Real.exp (-(δ ^ 2 * p₀ * (M : ℝ)) / 4) := by
  let X : (Fin M → α) → ℝ := fun ω =>
    ((Finset.univ.filter (fun i : Fin M => good (ω i) = true)).card : ℝ)
  let t : ℝ := δ / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith only [hδ0]
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; dsimp [t]; linarith only [hδ1]
  have hexp_t : Real.exp t - 1 ≤ t + t ^ 2 := by linarith [exp_le_one_add_add_sq ht1]
  have hexp_ge0 : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht0]
  let q : ℝ := ((Finset.univ.filter (fun a : α => good a = true)).card : ℝ) /
    (Fintype.card α : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hmgf_one : 1 + q * (Real.exp t - 1) ≤ Real.exp (p₀ * (t + t ^ 2)) := by
    have h1 : 1 + q * (Real.exp t - 1) ≤ 1 + p₀ * (Real.exp t - 1) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hq hexp_ge0) 1
    have h2 : 1 + p₀ * (Real.exp t - 1) ≤ 1 + p₀ * (t + t ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hexp_t hp₀) 1
    have h3 : 1 + p₀ * (t + t ^ 2) ≤ Real.exp (p₀ * (t + t ^ 2)) := by
      linarith [Real.add_one_le_exp (p₀ * (t + t ^ 2))]
    linarith
  have h1q_nn : 0 ≤ 1 + q * (Real.exp t - 1) := by positivity
  have hmgf_pow : (1 + q * (Real.exp t - 1)) ^ M ≤ Real.exp (p₀ * (t + t ^ 2) * (M : ℝ)) := by
    calc (1 + q * (Real.exp t - 1)) ^ M ≤ (Real.exp (p₀ * (t + t ^ 2))) ^ M :=
          pow_le_pow_left₀ h1q_nn hmgf_one M
      _ = Real.exp ((M : ℝ) * (p₀ * (t + t ^ 2))) := (Real.exp_nat_mul _ M).symm
      _ = Real.exp (p₀ * (t + t ^ 2) * (M : ℝ)) := by ring_nf
  let bad := Finset.univ.filter (fun ω : Fin M → α => (1 + δ) * p₀ * (M : ℝ) ≤ X ω)
  have hmarkov : (bad.card : ℝ) * Real.exp (t * ((1 + δ) * p₀ * (M : ℝ))) ≤
      ∑ ω : Fin M → α, Real.exp (t * X ω) := by
    calc (bad.card : ℝ) * Real.exp (t * ((1 + δ) * p₀ * (M : ℝ)))
        = ∑ _ω ∈ bad, Real.exp (t * ((1 + δ) * p₀ * (M : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ bad, Real.exp (t * X ω) := by
          apply Finset.sum_le_sum
          intro ω hω
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 ht0)
      _ ≤ ∑ ω : Fin M → α, Real.exp (t * X ω) :=
          Finset.sum_le_univ_sum_of_nonneg (fun ω => (Real.exp_pos _).le)
  have hsum_bd : ∑ ω : Fin M → α, Real.exp (t * X ω) ≤
      (Fintype.card α : ℝ) ^ M * Real.exp (p₀ * (t + t ^ 2) * (M : ℝ)) := by
    rw [sum_exp_indicator_eq]
    exact mul_le_mul_of_nonneg_left hmgf_pow (by positivity)
  have hmul_bd : (bad.card : ℝ) * Real.exp (t * ((1 + δ) * p₀ * (M : ℝ))) ≤
      (Fintype.card α : ℝ) ^ M * Real.exp (p₀ * (t + t ^ 2) * (M : ℝ)) :=
    hmarkov.trans hsum_bd
  have hexp_pos : 0 < Real.exp (-(t * ((1 + δ) * p₀ * (M : ℝ)))) := Real.exp_pos _
  have hid_exp : p₀ * (t + t ^ 2) * (M : ℝ) + -(t * ((1 + δ) * p₀ * (M : ℝ))) =
      -(δ ^ 2 * p₀ * (M : ℝ)) / 4 := by
    dsimp [t]; ring
  calc (bad.card : ℝ)
      = ((bad.card : ℝ) * Real.exp (t * ((1 + δ) * p₀ * (M : ℝ)))) *
          Real.exp (-(t * ((1 + δ) * p₀ * (M : ℝ)))) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ ((Fintype.card α : ℝ) ^ M * Real.exp (p₀ * (t + t ^ 2) * (M : ℝ))) *
          Real.exp (-(t * ((1 + δ) * p₀ * (M : ℝ)))) :=
        mul_le_mul_of_nonneg_right hmul_bd hexp_pos.le
    _ = (Fintype.card α : ℝ) ^ M * Real.exp (-(δ ^ 2 * p₀ * (M : ℝ)) / 4) := by
        rw [mul_assoc, ← Real.exp_add, hid_exp]

/-- **Finite Multiplicative Chernoff Lower Tail (`chernoff_lower_fin`):**
For any finite nonempty alphabet `α`, sample count `M`, predicate `good : α → Bool` of density
`p₀ ≤ q`, and `0 ≤ δ ≤ 1`,
`#{ω : Fin M → α | X ω ≤ (1 - δ) * p₀ * M} ≤ (Fintype.card α : ℝ)^M * exp(-(δ² * p₀ * M) / 4)`. -/
theorem chernoff_lower_fin {α : Type*} [Fintype α] [Nonempty α] (M : Nat)
    (good : α → Bool) {p₀ δ : ℝ} (hp₀ : 0 ≤ p₀) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hq : p₀ ≤ ((Finset.univ.filter (fun a : α => good a = true)).card : ℝ) /
        (Fintype.card α : ℝ)) :
    ((Finset.univ.filter (fun ω : Fin M → α =>
        ((Finset.univ.filter (fun i : Fin M => good (ω i) = true)).card : ℝ) ≤
          (1 - δ) * p₀ * (M : ℝ))).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ M * Real.exp (-(δ ^ 2 * p₀ * (M : ℝ)) / 4) := by
  let X : (Fin M → α) → ℝ := fun ω =>
    ((Finset.univ.filter (fun i : Fin M => good (ω i) = true)).card : ℝ)
  let t : ℝ := -(δ / 2)
  have ht0 : t ≤ 0 := by dsimp [t]; linarith only [hδ0]
  have ht1 : |t| ≤ 1 := by dsimp [t]; rw [abs_neg, abs_of_nonneg (by linarith only [hδ0])]; linarith only [hδ1]
  have hexp_t : Real.exp t - 1 ≤ t + t ^ 2 := by linarith [exp_le_one_add_add_sq ht1]
  have hexp_le0 : Real.exp t - 1 ≤ 0 := by
    have : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht0
    linarith
  let q : ℝ := ((Finset.univ.filter (fun a : α => good a = true)).card : ℝ) /
    (Fintype.card α : ℝ)
  have hq_le1 : q ≤ 1 := by
    have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_one hα_pos]
    exact_mod_cast Finset.card_filter_le _ _
  have h1q_nn : 0 ≤ 1 + q * (Real.exp t - 1) := by
    have hid : 1 + q * (Real.exp t - 1) = (1 - q) + q * Real.exp t := by ring
    have hq0 : 0 ≤ q := by positivity
    rw [hid]
    exact add_nonneg (by linarith) (mul_nonneg hq0 (Real.exp_pos _).le)
  have hmgf_one : 1 + q * (Real.exp t - 1) ≤ Real.exp (p₀ * (t + t ^ 2)) := by
    have h1 : 1 + q * (Real.exp t - 1) ≤ 1 + p₀ * (Real.exp t - 1) := by
      have hsub : p₀ * (Real.exp t - 1) - q * (Real.exp t - 1) = (q - p₀) * (1 - Real.exp t) := by
        ring
      have hpos : 0 ≤ (q - p₀) * (1 - Real.exp t) := mul_nonneg (by linarith) (by linarith)
      linarith
    have h2 : 1 + p₀ * (Real.exp t - 1) ≤ 1 + p₀ * (t + t ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hexp_t hp₀) 1
    have h3 : 1 + p₀ * (t + t ^ 2) ≤ Real.exp (p₀ * (t + t ^ 2)) := by
      linarith [Real.add_one_le_exp (p₀ * (t + t ^ 2))]
    linarith
  have hmgf_pow : (1 + q * (Real.exp t - 1)) ^ M ≤ Real.exp (p₀ * (t + t ^ 2) * (M : ℝ)) := by
    calc (1 + q * (Real.exp t - 1)) ^ M ≤ (Real.exp (p₀ * (t + t ^ 2))) ^ M :=
          pow_le_pow_left₀ h1q_nn hmgf_one M
      _ = Real.exp ((M : ℝ) * (p₀ * (t + t ^ 2))) := (Real.exp_nat_mul _ M).symm
      _ = Real.exp (p₀ * (t + t ^ 2) * (M : ℝ)) := by ring_nf
  let bad := Finset.univ.filter (fun ω : Fin M → α => X ω ≤ (1 - δ) * p₀ * (M : ℝ))
  have hmarkov : (bad.card : ℝ) * Real.exp (t * ((1 - δ) * p₀ * (M : ℝ))) ≤
      ∑ ω : Fin M → α, Real.exp (t * X ω) := by
    calc (bad.card : ℝ) * Real.exp (t * ((1 - δ) * p₀ * (M : ℝ)))
        = ∑ _ω ∈ bad, Real.exp (t * ((1 - δ) * p₀ * (M : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ bad, Real.exp (t * X ω) := by
          apply Finset.sum_le_sum
          intro ω hω
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Finset.mem_filter.mp hω).2 ht0)
      _ ≤ ∑ ω : Fin M → α, Real.exp (t * X ω) :=
          Finset.sum_le_univ_sum_of_nonneg (fun ω => (Real.exp_pos _).le)
  have hsum_bd : ∑ ω : Fin M → α, Real.exp (t * X ω) ≤
      (Fintype.card α : ℝ) ^ M * Real.exp (p₀ * (t + t ^ 2) * (M : ℝ)) := by
    rw [sum_exp_indicator_eq]
    exact mul_le_mul_of_nonneg_left hmgf_pow (by positivity)
  have hmul_bd : (bad.card : ℝ) * Real.exp (t * ((1 - δ) * p₀ * (M : ℝ))) ≤
      (Fintype.card α : ℝ) ^ M * Real.exp (p₀ * (t + t ^ 2) * (M : ℝ)) :=
    hmarkov.trans hsum_bd
  have hexp_pos : 0 < Real.exp (-(t * ((1 - δ) * p₀ * (M : ℝ)))) := Real.exp_pos _
  have hid_exp : p₀ * (t + t ^ 2) * (M : ℝ) + -(t * ((1 - δ) * p₀ * (M : ℝ))) =
      -(δ ^ 2 * p₀ * (M : ℝ)) / 4 := by
    dsimp [t]; ring
  calc (bad.card : ℝ)
      = ((bad.card : ℝ) * Real.exp (t * ((1 - δ) * p₀ * (M : ℝ)))) *
          Real.exp (-(t * ((1 - δ) * p₀ * (M : ℝ)))) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ ((Fintype.card α : ℝ) ^ M * Real.exp (p₀ * (t + t ^ 2) * (M : ℝ))) *
          Real.exp (-(t * ((1 - δ) * p₀ * (M : ℝ)))) :=
        mul_le_mul_of_nonneg_right hmul_bd hexp_pos.le
    _ = (Fintype.card α : ℝ) ^ M * Real.exp (-(δ ^ 2 * p₀ * (M : ℝ)) / 4) := by
        rw [mul_assoc, ← Real.exp_add, hid_exp]

/-- Union-bound existence principle: if each `x ∈ S` has `< (Fintype.card α) ^ M` bad witnesses
summed over `S`, there exists `ω : Fin M → α` avoiding every `bad x`. -/
theorem exists_avoiding_union_bound {β α : Type*} {M : Nat} [Fintype α] [DecidableEq (Fin M → α)]
    (S : Finset β) (bad : β → Finset (Fin M → α))
    (hsum : ∑ x ∈ S, ((bad x).card : ℝ) < (Fintype.card α : ℝ) ^ M) :
    ∃ ω : Fin M → α, ∀ x ∈ S, ω ∉ bad x := by
  classical
  have hcard_union : ((S.biUnion bad).card : ℝ) ≤ ∑ x ∈ S, ((bad x).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hlt_univ : (S.biUnion bad).card < Fintype.card (Fin M → α) := by
    have hcard_fn : (Fintype.card (Fin M → α) : ℝ) = (Fintype.card α : ℝ) ^ M := by
      rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    have hlt_r : ((S.biUnion bad).card : ℝ) < (Fintype.card (Fin M → α) : ℝ) :=
      (hcard_union.trans_lt hsum).trans_eq hcard_fn.symm
    exact_mod_cast hlt_r
  have hne : S.biUnion bad ≠ Finset.univ := fun heq => by
    rw [heq, Finset.card_univ] at hlt_univ
    exact Nat.lt_irrefl _ hlt_univ
  obtain ⟨ω, hω⟩ := Finset.not_subset.mp fun hsub =>
    hne (Finset.eq_univ_iff_forall.mpr fun z => hsub (Finset.mem_univ z))
  exact ⟨ω, fun x hx hmem => hω.2 (Finset.mem_biUnion.mpr ⟨x, hx, hmem⟩)⟩

/-! ## Section 3: Generalized Sampler Lemma (`Lemma 12`, `[RS17-E1, E2]`) -/

/-- Exact sample count of `S : Fin t → Fin M` whose entries all evaluate `y` to `false`. -/
theorem card_all_false_eq_pow {M t : Nat} (y : Fin M → Bool) :
    ((Finset.univ.filter (fun S : Fin t → Fin M => ∀ k : Fin t, y (S k) = false)).card : ℝ) =
      ((Finset.univ.filter (fun j : Fin M => y j = false)).card : ℝ) ^ t := by
  let g : Fin M → ℝ := fun j => if y j = false then 1 else 0
  have hprod : ∀ S : Fin t → Fin M,
      (∏ k : Fin t, g (S k)) = if (∀ k : Fin t, y (S k) = false) then (1 : ℝ) else 0 := by
    intro S
    split_ifs with h
    · apply Finset.prod_eq_one
      intro k _
      simp [g, h k]
    · push Not at h
      rcases h with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [g, hk])
  have hlhs : (∑ S : Fin t → Fin M, ∏ k : Fin t, g (S k)) =
      ((Finset.univ.filter (fun S : Fin t → Fin M => ∀ k : Fin t, y (S k) = false)).card : ℝ) := by
    simp_rw [hprod]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  have hrhs : (∑ j : Fin M, g j) =
      ((Finset.univ.filter (fun j : Fin M => y j = false)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g]
  rw [← hlhs, ← hrhs, sum_pi_prod_eq_pow]

/-- **Generalized `Lemma 12` (`OR` polarity over `I₀ / I₁`, `[RS17-E1, E2]`):**
Given `11 ≤ n`, `0 < ρ ≤ 1 / n³`, `1 ≤ s`, `1 / n ≤ γ ≤ 1 / 10`, `1 ≤ M`, and sample size
`t := Nat.ceil (s / ρ)`:
1. If `y ∈ I₀(ρ, γ)` (`#{j | y j = true} ≤ ρ * (1 - γ) * M`), then
   `Pr_S[⋁ k, y (S k) = false] ≥ exp(-s) * exp(s * γ / 2)` (and `≥ exp(-s) * (1 + s * γ * exp(-s * γ))`);
2. If `y ∈ I₁(ρ, γ)` (`ρ * (1 + γ) * M ≤ #{j | y j = true}`), then
   `Pr_S[⋁ k, y (S k) = false] ≤ exp(-s) * exp(-s * γ)` (and `≤ exp(-s) * (1 - s * γ * exp(-s * γ))`). -/
theorem rs17_general_sampler_lemma {M n : Nat} (hM : 1 ≤ M) (hn : 11 ≤ n)
    {ρ s γ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / (n : ℝ) ^ 3)
    (hs : 1 ≤ s) (hγ_lo : 1 / (n : ℝ) ≤ γ) (hγ_hi : γ ≤ 1 / 10)
    (y : Fin M → Bool) :
    let t := Nat.ceil (s / ρ)
    let p_all_false : ℝ :=
      ((Finset.univ.filter (fun S : Fin t → Fin M =>
          ∀ k : Fin t, y (S k) = false)).card : ℝ) / (M : ℝ) ^ t
    (((Finset.univ.filter (fun j : Fin M => y j = true)).card : ℝ) ≤ ρ * (1 - γ) * (M : ℝ) →
      Real.exp (-s) * Real.exp (s * γ / 2) ≤ p_all_false ∧
      Real.exp (-s) * (1 + s * γ * Real.exp (-(s * γ))) ≤ p_all_false) ∧
    (ρ * (1 + γ) * (M : ℝ) ≤ ((Finset.univ.filter (fun j : Fin M => y j = true)).card : ℝ) →
      p_all_false ≤ Real.exp (-s) * Real.exp (-(s * γ)) ∧
      p_all_false ≤ Real.exp (-s) * (1 - s * γ * Real.exp (-(s * γ)))) := by
  intro t p_all_false
  have hn_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hq_add : ((Finset.univ.filter (fun j : Fin M => y j = true)).card : ℝ) +
      ((Finset.univ.filter (fun j : Fin M => y j = false)).card : ℝ) = (M : ℝ) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (p := fun j => y j = true)
    have hnot : Finset.univ.filter (fun j : Fin M => ¬ y j = true) =
        Finset.univ.filter (fun j : Fin M => y j = false) := by
      ext j; simp [Bool.not_eq_true]
    rw [hnot, Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast h1
  let q : ℝ := ((Finset.univ.filter (fun j : Fin M => y j = true)).card : ℝ) / (M : ℝ)
  have hq_nn : 0 ≤ q := by positivity
  have hq_le1 : q ≤ 1 := by
    rw [div_le_one hM_pos]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin M)
  have hp_eq : p_all_false = (1 - q) ^ t := by
    dsimp [p_all_false]
    rw [card_all_false_eq_pow, ← div_pow]
    congr 1
    dsimp [q]
    field_simp [hM_pos.ne']
    linarith
  have ht_ge : s / ρ ≤ (t : ℝ) := Nat.le_ceil _
  have ht_lt : (t : ℝ) < s / ρ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hρ_pos.le)
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lo
  constructor
  · intro hy0
    have hq_le : q ≤ ρ * (1 - γ) := by
      dsimp [q]; rwa [div_le_iff₀ hM_pos]
    let β : ℝ := ρ * (1 - γ)
    have hβ_nn : 0 ≤ β := mul_nonneg hρ_pos.le (by linarith)
    have hβ_le_ρ : β ≤ ρ := mul_le_of_le_one_right hρ_pos.le (by linarith)
    have hn2 : (121 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r]
    have hβ_half : β ≤ 1 / 2 := by
      have h1 : (1 : ℝ) / (n : ℝ) ^ 3 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        rw [show (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 by ring]
        nlinarith only [hn_r, hn2]
      exact hβ_le_ρ.trans (hρ_le.trans h1)
    have hbase : Real.exp (-β - 2 * β ^ 2) ≤ 1 - q :=
      (exp_neg_sub_two_sq_le_one_sub hβ_nn hβ_half).trans (by linarith)
    have hpow : Real.exp ((-β - 2 * β ^ 2) * (t : ℝ)) ≤ (1 - q) ^ t := by
      calc Real.exp ((-β - 2 * β ^ 2) * (t : ℝ))
          = Real.exp ((t : ℝ) * (-β - 2 * β ^ 2)) := by ring_nf
        _ = (Real.exp (-β - 2 * β ^ 2)) ^ t := Real.exp_nat_mul _ t
        _ ≤ (1 - q) ^ t := pow_le_pow_left₀ (Real.exp_pos _).le hbase t
    have hlin : -s + s * γ - 4 * ρ * s ≤ (-β - 2 * β ^ 2) * (t : ℝ) := by
      have hneg_bd : -β - 2 * β ^ 2 ≤ 0 := by nlinarith only [hβ_nn]
      have h1 : (-β - 2 * β ^ 2) * (s / ρ + 1) ≤ (-β - 2 * β ^ 2) * (t : ℝ) :=
        mul_le_mul_of_nonpos_left ht_lt.le hneg_bd
      have h2 : (-β - 2 * β ^ 2) * (s / ρ + 1) =
          -s + s * γ - (2 * ρ * (1 - γ) ^ 2 * s + ρ * (1 - γ) + 2 * ρ ^ 2 * (1 - γ) ^ 2) := by
        dsimp [β]; field_simp [hρ_pos.ne']; ring
      have h3 : (1 - γ) ^ 2 ≤ 1 := by nlinarith only [hγ_pos, hγ_hi]
      have hρ_half : ρ ≤ 1 / 2 := hρ_le.trans (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hn2 : (121 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r]
        rw [show (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 by ring]
        nlinarith only [hn_r, hn2])
      have h4 : ρ ^ 2 ≤ ρ / 2 := by nlinarith only [hρ_pos, hρ_half]
      have h5 : 2 * ρ * (1 - γ) ^ 2 * s ≤ 2 * ρ * s := by
        have h1_nn : 0 ≤ 2 * ρ := by positivity
        have h2_nn : 0 ≤ s := by linarith only [hs]
        exact mul_le_mul_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_left h3 h1_nn) h2_nn
      have h6 : ρ * (1 - γ) + 2 * ρ ^ 2 * (1 - γ) ^ 2 ≤ 2 * ρ * s := by
        have ha : ρ * (1 - γ) ≤ ρ := mul_le_of_le_one_right hρ_pos.le (by linarith only [hγ_pos])
        have hb : 2 * ρ ^ 2 * (1 - γ) ^ 2 ≤ 2 * (ρ / 2) * 1 :=
          mul_le_mul (by linarith only [h4]) h3 (by positivity) (by positivity)
        have hc : 2 * ρ ≤ 2 * ρ * s := by
          simpa using mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * ρ)
        linarith only [ha, hb, hc]
      linarith only [h1, h2, h5, h6]
    have hn2 : (121 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r]
    have h4ρ_le : 4 * ρ ≤ 4 / (n : ℝ) ^ 3 := by
      calc 4 * ρ ≤ 4 * (1 / (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hρ_le (by norm_num)
        _ = 4 / (n : ℝ) ^ 3 := by ring
    have h4ρ : 4 * ρ ≤ γ / 2 := by
      have h2 : 4 / (n : ℝ) ^ 3 ≤ 1 / (2 * (n : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [show (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 by ring]
        nlinarith only [hn_r, hn2]
      have h3 : 1 / (2 * (n : ℝ)) ≤ γ / 2 := by
        rw [show 1 / (2 * (n : ℝ)) = (1 / (n : ℝ)) / 2 by ring]
        linarith only [hγ_lo]
      linarith only [h4ρ_le, h2, h3]
    have hexp_1 : Real.exp (-s) * Real.exp (s * γ / 2) ≤ Real.exp (-s + s * γ - 4 * ρ * s) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmul_s : 4 * ρ * s ≤ (γ / 2) * s := mul_le_mul_of_nonneg_right h4ρ (by linarith only [hs])
      linarith only [hmul_s]
    have h_half : Real.exp (-s) * Real.exp (s * γ / 2) ≤ p_all_false := by
      rw [hp_eq]
      exact (hexp_1.trans (Real.exp_le_exp.mpr hlin)).trans hpow
    have hρ_γ : 1 - 4 * ρ / γ ≥ Real.exp (-(s * γ)) := by
      have h4n2 : 4 * ρ / γ ≤ 4 / (n : ℝ) ^ 2 := by
        have hdiv : 4 * ρ / γ ≤ (4 / (n : ℝ) ^ 3) / (1 / (n : ℝ)) :=
          div_le_div₀ (by positivity) h4ρ_le (by positivity) hγ_lo
        have hid : (4 / (n : ℝ) ^ 3) / (1 / (n : ℝ)) = 4 / (n : ℝ) ^ 2 := by
          field_simp [show (n : ℝ) ≠ 0 by linarith only [hn_r]]
        linarith only [hdiv, hid]
      have hn_le : 4 / (n : ℝ) ^ 2 ≤ 1 / (2 * (n : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hn_r, hn2]
      have hexp_n : Real.exp (-(1 / (n : ℝ))) ≤ 1 - (1 / (n : ℝ)) / 2 :=
        exp_neg_le_one_sub_half (by positivity)
          (by rw [div_le_one (by positivity)]; linarith only [hn_r])
      have h1n_le : -(s * γ) ≤ -(1 / (n : ℝ)) := by
        have h1 : 1 * (1 / (n : ℝ)) ≤ s * γ :=
          mul_le_mul hs hγ_lo (by positivity) (by linarith only [hs])
        linarith only [h1]
      have heq_2n : (1 / (n : ℝ)) / 2 = 1 / (2 * (n : ℝ)) := by ring
      linarith only [h4n2, hn_le, hexp_n, heq_2n, Real.exp_le_exp.mpr h1n_le]
    have hexp_2 : Real.exp (-s) * (1 + s * γ * Real.exp (-(s * γ))) ≤
        Real.exp (-s + s * γ - 4 * ρ * s) := by
      have hadd : 1 + s * γ * Real.exp (-(s * γ)) ≤ Real.exp (s * γ * Real.exp (-(s * γ))) := by
        linarith only [Real.add_one_le_exp (s * γ * Real.exp (-(s * γ)))]
      have hexp_mul : s * γ * Real.exp (-(s * γ)) ≤ s * γ - 4 * ρ * s := by
        have hmul := mul_le_mul_of_nonneg_left hρ_γ (by positivity : 0 ≤ s * γ)
        have hid : s * γ * (1 - 4 * ρ / γ) = s * γ - 4 * ρ * s := by
          field_simp [hγ_pos.ne']
        linarith only [hmul, hid]
      have hle_exp : Real.exp (-s) * (1 + s * γ * Real.exp (-(s * γ))) ≤
          Real.exp (-s) * Real.exp (s * γ - 4 * ρ * s) :=
        mul_le_mul_of_nonneg_left (hadd.trans (Real.exp_le_exp.mpr hexp_mul)) (Real.exp_pos _).le
      rwa [← Real.exp_add, show -s + (s * γ - 4 * ρ * s) = -s + s * γ - 4 * ρ * s by ring]
        at hle_exp
    exact ⟨h_half, (hexp_2.trans (Real.exp_le_exp.mpr hlin)).trans (hpow.trans_eq hp_eq.symm)⟩
  · intro hy1
    have hq_ge : ρ * (1 + γ) ≤ q := by
      dsimp [q]; rwa [le_div_iff₀ hM_pos]
    have hbase : 1 - q ≤ Real.exp (-(ρ * (1 + γ))) := by
      linarith only [Real.add_one_le_exp (-(ρ * (1 + γ))), hq_ge]
    have h1q_nn : 0 ≤ 1 - q := by linarith only [hq_le1]
    have hpow : (1 - q) ^ t ≤ Real.exp (-(ρ * (1 + γ)) * (t : ℝ)) := by
      calc (1 - q) ^ t ≤ (Real.exp (-(ρ * (1 + γ)))) ^ t :=
            pow_le_pow_left₀ h1q_nn hbase t
        _ = Real.exp ((t : ℝ) * (-(ρ * (1 + γ)))) := (Real.exp_nat_mul _ t).symm
        _ = Real.exp (-(ρ * (1 + γ)) * (t : ℝ)) := by ring_nf
    have hlin : -(ρ * (1 + γ)) * (t : ℝ) ≤ -s + -(s * γ) := by
      have hpos : 0 ≤ ρ * (1 + γ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left ht_ge hpos
      have hid : ρ * (1 + γ) * (s / ρ) = s + s * γ := by
        field_simp [hρ_pos.ne']
      linarith only [hmul, hid]
    have h_exp : p_all_false ≤ Real.exp (-s) * Real.exp (-(s * γ)) := by
      rw [hp_eq, ← Real.exp_add]
      exact hpow.trans (Real.exp_le_exp.mpr hlin)
    have h_sub : Real.exp (-s) * Real.exp (-(s * γ)) ≤
        Real.exp (-s) * (1 - s * γ * Real.exp (-(s * γ))) :=
      mul_le_mul_of_nonneg_left (exp_neg_le_one_sub_mul_exp_neg (s * γ)) (Real.exp_pos _).le
    exact ⟨h_exp, h_exp.trans h_sub⟩

/-- **Dual Generalized `Lemma 12` (`AND` polarity over `J₀ / J₁`, `[RS17-E1, E2]`):**
Dual of `rs17_general_sampler_lemma` obtained by flipping `y ↦ fun j => !(y j)`. -/
theorem rs17_general_sampler_lemma_and {M n : Nat} (hM : 1 ≤ M) (hn : 11 ≤ n)
    {ρ s γ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / (n : ℝ) ^ 3)
    (hs : 1 ≤ s) (hγ_lo : 1 / (n : ℝ) ≤ γ) (hγ_hi : γ ≤ 1 / 10)
    (y : Fin M → Bool) :
    let t := Nat.ceil (s / ρ)
    let p_all_true : ℝ :=
      ((Finset.univ.filter (fun S : Fin t → Fin M =>
          ∀ k : Fin t, y (S k) = true)).card : ℝ) / (M : ℝ) ^ t
    (((Finset.univ.filter (fun j : Fin M => y j = false)).card : ℝ) ≤ ρ * (1 - γ) * (M : ℝ) →
      Real.exp (-s) * Real.exp (s * γ / 2) ≤ p_all_true ∧
      Real.exp (-s) * (1 + s * γ * Real.exp (-(s * γ))) ≤ p_all_true) ∧
    (ρ * (1 + γ) * (M : ℝ) ≤ ((Finset.univ.filter (fun j : Fin M => y j = false)).card : ℝ) →
      p_all_true ≤ Real.exp (-s) * Real.exp (-(s * γ)) ∧
      p_all_true ≤ Real.exp (-s) * (1 - s * γ * Real.exp (-(s * γ)))) := by
  let y' : Fin M → Bool := fun j => !(y j)
  have hmain := rs17_general_sampler_lemma hM hn hρ_pos hρ_le hs hγ_lo hγ_hi y'
  have h1 : Finset.univ.filter (fun j : Fin M => y' j = true) =
      Finset.univ.filter (fun j : Fin M => y j = false) := by
    ext j; simp [y']
  have h2 : Finset.univ.filter (fun S : Fin (Nat.ceil (s / ρ)) → Fin M => ∀ k, y' (S k) = false) =
      Finset.univ.filter (fun S : Fin (Nat.ceil (s / ρ)) → Fin M => ∀ k, y (S k) = true) := by
    ext S; simp [y']
  simpa only [h1, h2] using hmain

/-! ## Section 4: Monotone `AC⁰` Approximate Majority Construction (`Theorem 13`) -/

/-- Exact sample count of `S : Fin t → Fin M` whose entries all evaluate `y` to `true`. -/
theorem card_all_true_eq_pow {M t : Nat} (y : Fin M → Bool) :
    ((Finset.univ.filter (fun S : Fin t → Fin M => ∀ k : Fin t, y (S k) = true)).card : ℝ) =
      ((Finset.univ.filter (fun j : Fin M => y j = true)).card : ℝ) ^ t := by
  have h1 : Finset.univ.filter (fun S : Fin t → Fin M => ∀ k : Fin t, (!(y (S k))) = false) =
      Finset.univ.filter (fun S : Fin t → Fin M => ∀ k : Fin t, y (S k) = true) := by
    ext S; simp
  have h2 : Finset.univ.filter (fun j : Fin M => (!(y j)) = false) =
      Finset.univ.filter (fun j : Fin M => y j = true) := by
    ext j; simp
  have h := card_all_false_eq_pow (t := t) (fun j => !(y j))
  exact h1 ▸ h2 ▸ h

private theorem card_eval_at_eq {M t' : Nat} (P : Fin M → Bool) (k : Fin (t' + 1)) :
    ((Finset.univ.filter (fun ch : Fin (t' + 1) → Fin M => P (ch k) = true)).card : ℝ) =
      ((Finset.univ.filter (fun j : Fin M => P j = true)).card : ℝ) * (M : ℝ) ^ t' := by
  let e : (Fin M × (Fin t' → Fin M)) ≃ (Fin (t' + 1) → Fin M) :=
    { toFun := fun p => Fin.insertNth (α := fun _ => Fin M) k p.1 p.2
      invFun := fun ch => (ch k, fun i => ch (k.succAbove i))
      left_inv := fun p => Prod.ext
        (Fin.insertNth_apply_same (α := fun _ => Fin M) k p.1 p.2)
        (funext fun i => Fin.insertNth_apply_succAbove (α := fun _ => Fin M) k p.1 p.2 i)
      right_inv := fun ch => by
        funext i
        refine @Fin.succAboveCases t' (fun i =>
          Fin.insertNth (α := fun _ => Fin M) k (ch k) (fun j => ch (k.succAbove j)) i = ch i)
          k ?_ ?_ i
        · exact Fin.insertNth_apply_same (α := fun _ => Fin M) k (ch k)
            (fun j => ch (k.succAbove j))
        · intro j
          exact Fin.insertNth_apply_succAbove (α := fun _ => Fin M) k (ch k)
            (fun j => ch (k.succAbove j)) j }
  have hcard : (Finset.univ.filter (fun ch : Fin (t' + 1) → Fin M => P (ch k) = true)).card =
      (Finset.univ.filter (fun j : Fin M => P j = true)).card * M ^ t' := by
    have hprod : ((Finset.univ.filter (fun j : Fin M => P j = true)) ×ˢ
        (Finset.univ : Finset (Fin t' → Fin M))).card =
        (Finset.univ.filter (fun j : Fin M => P j = true)).card * M ^ t' := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun]
      simp only [Fintype.card_fin]
    rw [← hprod]
    symm
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change P (Fin.insertNth (α := fun _ => Fin M) k p.1 p.2 k) = true
      rw [Fin.insertNth_apply_same (α := fun _ => Fin M) k p.1 p.2]
      exact hp.1.2
    · intro p₁ _ p₂ _ heq
      exact e.injective heq
    · intro ch hch
      rw [Finset.mem_filter] at hch
      refine ⟨e.symm ch, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hch.2⟩, Finset.mem_univ _⟩, e.apply_symm_apply ch⟩
  exact_mod_cast hcard

private theorem chernoff_upper_lower_stage {n M : Nat} {α : Type*} [Fintype α] [Nonempty α]
    (A_set B_set : Finset (Cube n)) (hdisj : Disjoint A_set B_set)
    (pred : Cube n → α → Bool) {pA pB δ K : ℝ}
    (hpA : 0 ≤ pA) (hpB : 0 ≤ pB) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : ∀ x ∈ A_set, ((Finset.univ.filter (fun a : α => pred x a = true)).card : ℝ) /
        (Fintype.card α : ℝ) ≤ pA)
    (hB : ∀ x ∈ B_set, pB ≤ ((Finset.univ.filter (fun a : α => pred x a = true)).card : ℝ) /
        (Fintype.card α : ℝ))
    (hKA : K ≤ δ ^ 2 * pA * (M : ℝ) / 4)
    (hKB : K ≤ δ ^ 2 * pB * (M : ℝ) / 4)
    (hexp : (2 ^ n : ℝ) * Real.exp (-K) < 1) :
    ∃ ω : Fin M → α,
      (∀ x ∈ A_set, ((Finset.univ.filter (fun i : Fin M => pred x (ω i) = true)).card : ℝ) <
        (1 + δ) * pA * (M : ℝ)) ∧
      (∀ x ∈ B_set, (1 - δ) * pB * (M : ℝ) <
        ((Finset.univ.filter (fun i : Fin M => pred x (ω i) = true)).card : ℝ)) := by
  classical
  let bad : Cube n → Finset (Fin M → α) := fun x =>
    if x ∈ A_set then
      Finset.univ.filter (fun ω => (1 + δ) * pA * (M : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin M => pred x (ω i) = true)).card : ℝ))
    else if x ∈ B_set then
      Finset.univ.filter (fun ω =>
        ((Finset.univ.filter (fun i : Fin M => pred x (ω i) = true)).card : ℝ) ≤
          (1 - δ) * pB * (M : ℝ))
    else ∅
  let total : ℝ := (Fintype.card α : ℝ) ^ M
  have hbad_le : ∀ x : Cube n, ((bad x).card : ℝ) ≤ total * Real.exp (-K) := by
    intro x
    by_cases hxA : x ∈ A_set
    · have hbad_eq : bad x = Finset.univ.filter (fun ω => (1 + δ) * pA * (M : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin M => pred x (ω i) = true)).card : ℝ)) := by
        simp only [bad, hxA, ↓reduceIte]
      rw [hbad_eq]
      have hch := chernoff_upper_fin M (pred x) hpA hδ0 hδ1 (hA x hxA)
      have hexp_le : Real.exp (-(δ ^ 2 * pA * (M : ℝ)) / 4) ≤ Real.exp (-K) :=
        Real.exp_le_exp.mpr (by linarith only [hKA])
      exact hch.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    · by_cases hxB : x ∈ B_set
      · have hbad_eq : bad x = Finset.univ.filter (fun ω =>
            ((Finset.univ.filter (fun i : Fin M => pred x (ω i) = true)).card : ℝ) ≤
              (1 - δ) * pB * (M : ℝ)) := by
          simp only [bad, hxA, hxB, ↓reduceIte]
        rw [hbad_eq]
        have hch := chernoff_lower_fin M (pred x) hpB hδ0 hδ1 (hB x hxB)
        have hexp_le : Real.exp (-(δ ^ 2 * pB * (M : ℝ)) / 4) ≤ Real.exp (-K) :=
          Real.exp_le_exp.mpr (by linarith only [hKB])
        exact hch.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      · simp only [bad, hxA, hxB, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
        positivity
  have hsum_bad : ∑ x ∈ (Finset.univ : Finset (Cube n)), ((bad x).card : ℝ) < total := by
    have h1 : ∑ x ∈ (Finset.univ : Finset (Cube n)), ((bad x).card : ℝ) ≤
        (2 ^ n : ℝ) * (total * Real.exp (-K)) := by
      calc ∑ x ∈ (Finset.univ : Finset (Cube n)), ((bad x).card : ℝ)
          ≤ ∑ _x ∈ (Finset.univ : Finset (Cube n)), total * Real.exp (-K) :=
            Finset.sum_le_sum fun x _ => hbad_le x
        _ = (2 ^ n : ℝ) * (total * Real.exp (-K)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            simp [Cube]
    have htotal_pos : 0 < total := by
      dsimp [total]
      have hcard_pos : 0 < Fintype.card α := Fintype.card_pos
      positivity
    calc ∑ x ∈ (Finset.univ : Finset (Cube n)), ((bad x).card : ℝ)
        ≤ total * ((2 ^ n : ℝ) * Real.exp (-K)) := by linarith only [h1]
      _ < total * 1 := mul_lt_mul_of_pos_left hexp htotal_pos
      _ = total := mul_one total
  obtain ⟨ω, hω⟩ := exists_avoiding_union_bound (Finset.univ : Finset (Cube n)) bad hsum_bad
  refine ⟨ω, fun x hxA => ?_, fun x hxB => ?_⟩
  · have hnot := hω x (Finset.mem_univ x)
    simp only [bad, hxA, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact hnot
  · have hxNA : x ∉ A_set := Finset.disjoint_right.mp hdisj hxB
    have hnot := hω x (Finset.mem_univ x)
    simp only [bad, hxNA, hxB, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact hnot

private theorem card_exists_true_top_le {M t : Nat} (ht : 1 ≤ t) (P : Fin M → Bool) :
    ((Finset.univ.filter (fun ch : Fin t → Fin M => ∃ k : Fin t, P (ch k) = true)).card : ℝ) ≤
      (t : ℝ) * ((Finset.univ.filter (fun j : Fin M => P j = true)).card : ℝ) * (M : ℝ) ^ (t - 1) := by
  cases t with
  | zero => omega
  | succ t' =>
    have hsub : Finset.univ.filter (fun ch : Fin (t' + 1) → Fin M => ∃ k : Fin (t' + 1), P (ch k) = true) ⊆
        (Finset.univ : Finset (Fin (t' + 1))).biUnion
          (fun k => Finset.univ.filter (fun ch : Fin (t' + 1) → Fin M => P (ch k) = true)) := by
      intro ch hch; rw [Finset.mem_filter] at hch; rcases hch.2 with ⟨k, hk⟩
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    have hle : ((Finset.univ.filter (fun ch : Fin (t' + 1) → Fin M =>
          ∃ k : Fin (t' + 1), P (ch k) = true)).card : ℝ) ≤
        ∑ k : Fin (t' + 1), ((Finset.univ.filter (fun ch : Fin (t' + 1) → Fin M => P (ch k) = true)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine hle.trans_eq ?_
    simp_rw [card_eval_at_eq P]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]; ring

private theorem exists_children_bounded_err {n M t : Nat} (hM : 1 ≤ M)
    (A B : Finset (Cube n)) (hdisj : Disjoint A B) (S : MonoStage n M) (isOr : Bool) {η : ℝ} (hη : 0 ≤ η)
    (hA : ∀ x ∈ A, ((Finset.univ.filter (fun ch : Fin t → Fin M =>
        (S.topGate isOr ch).eval x = true)).card : ℝ) ≤ η * (M : ℝ) ^ t)
    (hB : ∀ x ∈ B, ((Finset.univ.filter (fun ch : Fin t → Fin M =>
        (S.topGate isOr ch).eval x = false)).card : ℝ) ≤ η * (M : ℝ) ^ t) :
    ∃ ch : Fin t → Fin M,
      ((A.filter (fun x => (S.topGate isOr ch).eval x = true)).card : ℝ) +
      ((B.filter (fun x => (S.topGate isOr ch).eval x = false)).card : ℝ) ≤ η * (2 ^ n : ℝ) := by
  have hsum_card : ∀ (S0 : Finset (Cube n)) (b : Bool),
      ∑ ch : Fin t → Fin M, ((S0.filter (fun x => (S.topGate isOr ch).eval x = b)).card : ℝ) =
        ∑ x ∈ S0, ((Finset.univ.filter (fun ch : Fin t → Fin M =>
          (S.topGate isOr ch).eval x = b)).card : ℝ) := by
    intro S0 b
    let ind : (Fin t → Fin M) → Cube n → ℝ := fun ch x => if (S.topGate isOr ch).eval x = b then 1 else 0
    have hL : ∀ ch, ((S0.filter (fun x => (S.topGate isOr ch).eval x = b)).card : ℝ) = ∑ x ∈ S0, ind ch x := by
      intro ch
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [ind]; split_ifs <;> simp
    have hR : ∀ x, ((Finset.univ.filter (fun ch : Fin t → Fin M =>
          (S.topGate isOr ch).eval x = b)).card : ℝ) = ∑ ch : Fin t → Fin M, ind ch x := by
      intro x
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ch _ => ?_
      dsimp [ind]; split_ifs <;> simp
    simp_rw [hL, hR]; exact Finset.sum_comm
  have hsum_bd : ∀ (S0 : Finset (Cube n)) (b : Bool),
      (∀ x ∈ S0, ((Finset.univ.filter (fun ch : Fin t → Fin M =>
          (S.topGate isOr ch).eval x = b)).card : ℝ) ≤ η * (M : ℝ) ^ t) →
      ∑ x ∈ S0, ((Finset.univ.filter (fun ch : Fin t → Fin M =>
          (S.topGate isOr ch).eval x = b)).card : ℝ) ≤ (S0.card : ℝ) * (η * (M : ℝ) ^ t) :=
    fun S0 b hS0 => (Finset.sum_le_sum fun x hx => hS0 x hx).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcard_AB : (A.card : ℝ) + (B.card : ℝ) ≤ (2 ^ n : ℝ) := by
    have hcu : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    have hle : (A ∪ B).card ≤ Fintype.card (Cube n) := Finset.card_le_univ _
    have hcube : Fintype.card (Cube n) = 2 ^ n := by simp [Cube]
    exact_mod_cast (by rw [← hcu]; exact hle.trans_eq hcube : A.card + B.card ≤ 2 ^ n)
  have htot_le : ∑ ch : Fin t → Fin M,
      (((A.filter (fun x => (S.topGate isOr ch).eval x = true)).card : ℝ) +
       ((B.filter (fun x => (S.topGate isOr ch).eval x = false)).card : ℝ)) ≤
      ∑ _ch : Fin t → Fin M, η * (2 ^ n : ℝ) := by
    rw [Finset.sum_add_distrib, hsum_card A true, hsum_card B false]
    have hsum_rhs : ∑ _ch : Fin t → Fin M, η * (2 ^ n : ℝ) = (M : ℝ) ^ t * (η * (2 ^ n : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      simp only [Fintype.card_fin, Nat.cast_pow]
    have hcomb : (A.card : ℝ) * (η * (M : ℝ) ^ t) + (B.card : ℝ) * (η * (M : ℝ) ^ t) ≤
        (M : ℝ) ^ t * (η * (2 ^ n : ℝ)) := by
      have hfac : (A.card : ℝ) * (η * (M : ℝ) ^ t) + (B.card : ℝ) * (η * (M : ℝ) ^ t) =
          ((A.card : ℝ) + (B.card : ℝ)) * (η * (M : ℝ) ^ t) := by ring
      have hrhs_eq : (M : ℝ) ^ t * (η * (2 ^ n : ℝ)) = (2 ^ n : ℝ) * (η * (M : ℝ) ^ t) := by ring
      rw [hfac, hrhs_eq]; exact mul_le_mul_of_nonneg_right hcard_AB (by positivity)
    rw [hsum_rhs]
    linarith only [hsum_bd A true hA, hsum_bd B false hB, hcomb]
  have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  by_contra hnone; push Not at hnone
  have hlt := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin t → Fin M)).Nonempty) (fun ch _ => hnone ch)
  linarith only [htot_le, hlt]

/-- Lower Hamming-weight band `N_ε`: inputs with `|x|₁ ≤ (1/2 - eps0 / √n) * n`. -/
noncomputable def rs17NBand (n : Nat) (eps0 : ℝ) : Finset (Cube n) :=
  Finset.univ.filter (fun x : Cube n => (hammingWeight x : ℝ) ≤ (1 / 2 - eps0 / Real.sqrt (n : ℝ)) * (n : ℝ))

/-- Upper Hamming-weight band `Y_ε`: inputs with `(1/2 + eps0 / √n) * n ≤ |x|₁`. -/
noncomputable def rs17YBand (n : Nat) (eps0 : ℝ) : Finset (Cube n) :=
  Finset.univ.filter (fun x : Cube n => (1 / 2 + eps0 / Real.sqrt (n : ℝ)) * (n : ℝ) ≤ (hammingWeight x : ℝ))

private theorem rs17Bands_props {n : Nat} (hn : 1 ≤ n) {eps0 : ℝ} (heps : 0 < eps0) :
    Disjoint (rs17NBand n eps0) (rs17YBand n eps0) ∧
    (∀ x ∈ rs17NBand n eps0, majBool n x = false ∧ majStrictBool n x = false) ∧
    (∀ x ∈ rs17YBand n eps0, majBool n x = true ∧ majStrictBool n x = true) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hgap_pos : 0 < (eps0 / Real.sqrt (n : ℝ)) * (n : ℝ) := by positivity
  refine ⟨Finset.disjoint_filter.mpr fun x _ hN hY => by linarith only [hN, hY, hgap_pos],
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [rs17NBand, Finset.mem_filter] at hx
    have hlt_n : 2 * hammingWeight x < n := by
      exact_mod_cast (by linarith only [hx.2, hgap_pos] : 2 * (hammingWeight x : ℝ) < (n : ℝ))
    simp [majBool, majStrictBool]; omega
  · rw [rs17YBand, Finset.mem_filter] at hx
    have hlt_n : n < 2 * hammingWeight x := by
      exact_mod_cast (by linarith only [hx.2, hgap_pos] : (n : ℝ) < 2 * (hammingWeight x : ℝ))
    simp [majBool, majStrictBool]; omega

/-- **Stirling-Free Middle-Band Reduction (`rs17_approxMaj_of_band`):**
If `1 ≤ n`, `0 < eps0 ≤ 1 / 8`, `1 ≤ eps0² * (n + 1)`, and `f : Cube n → Bool` has combined error
at most `(4 * eps0² + exp(-1 / (2 * eps0²))) * 2^n` on `rs17NBand n eps0 ∪ rs17YBand n eps0`, then
`IsApproxMaj eps f` and `IsApproxMajStrict eps f` both hold for every `eps : ℚ` with
`4 * eps0 ≤ (eps : ℝ)` (proved using only `central_binom_sq_upper_bound`, without Stirling). -/
theorem rs17_approxMaj_of_band {n : Nat} (hn : 1 ≤ n) {eps0 : ℝ}
    (heps_pos : 0 < eps0) (heps_hi : eps0 ≤ 1 / 8)
    (heps_n : 1 ≤ eps0 ^ 2 * ((n : ℝ) + 1)) (f : Cube n → Bool)
    (herr : (((rs17NBand n eps0).filter (fun x => f x = true)).card : ℝ) +
        (((rs17YBand n eps0).filter (fun x => f x = false)).card : ℝ) ≤
        (4 * eps0 ^ 2 + Real.exp (-(1 / (2 * eps0 ^ 2)))) * (2 ^ n : ℝ)) :
    ∀ {eps : ℚ}, 4 * eps0 ≤ (eps : ℝ) → IsApproxMaj eps f ∧ IsApproxMajStrict eps f := by
  intro eps heps_q
  obtain ⟨_, hN_maj, hY_maj⟩ := rs17Bands_props hn heps_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_mul : (eps0 / Real.sqrt (n : ℝ)) * (n : ℝ) = eps0 * Real.sqrt (n : ℝ) := by
    have hdiv : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) :=
      (div_eq_iff hsq_pos.ne').mpr (Real.mul_self_sqrt hn_pos.le).symm
    calc (eps0 / Real.sqrt (n : ℝ)) * (n : ℝ)
        = eps0 * ((n : ℝ) / Real.sqrt (n : ℝ)) := by ring
      _ = eps0 * Real.sqrt (n : ℝ) := by rw [hdiv]
  let M_band : Finset (Cube n) := Finset.univ.filter (fun x : Cube n =>
    ¬ ((hammingWeight x : ℝ) ≤ (1 / 2 - eps0 / Real.sqrt (n : ℝ)) * (n : ℝ)) ∧
    ¬ ((1 / 2 + eps0 / Real.sqrt (n : ℝ)) * (n : ℝ) ≤ (hammingWeight x : ℝ)))
  let S_mid : Finset Nat := (Finset.range (n + 1)).filter (fun k =>
    (n : ℝ) / 2 - eps0 * Real.sqrt (n : ℝ) < (k : ℝ) ∧
    (k : ℝ) < (n : ℝ) / 2 + eps0 * Real.sqrt (n : ℝ))
  have hM_sub : M_band ⊆ S_mid.biUnion (fun k => Finset.univ.filter (fun x : Cube n =>
      hammingWeight x = k)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    refine Finset.mem_biUnion.mpr ⟨hammingWeight x, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le x)), ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · have h1 : (1 / 2 - eps0 / Real.sqrt (n : ℝ)) * (n : ℝ) < (hammingWeight x : ℝ) :=
        lt_of_not_ge hx.2.1
      linarith only [h1, hsqrt_mul]
    · have h2 : (hammingWeight x : ℝ) < (1 / 2 + eps0 / Real.sqrt (n : ℝ)) * (n : ℝ) :=
        lt_of_not_ge hx.2.2
      linarith only [h2, hsqrt_mul]
  have hS_mid_card : (S_mid.card : ℝ) ≤ 2 * eps0 * Real.sqrt (n : ℝ) + 1 := by
    by_cases hne : S_mid.Nonempty
    · let k_min := S_mid.min' hne
      let k_max := S_mid.max' hne
      have hmin_mem : k_min ∈ S_mid := Finset.min'_mem S_mid hne
      have hmax_mem : k_max ∈ S_mid := Finset.max'_mem S_mid hne
      have hsub_icc : S_mid ⊆ Finset.Icc k_min k_max := fun k hk =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le S_mid k hk, Finset.le_max' S_mid k hk⟩
      have hcard_le : S_mid.card ≤ k_max + 1 - k_min := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub_icc
      have hminmax_le : k_min ≤ k_max := Finset.min'_le S_mid k_max hmax_mem
      have hcast : (S_mid.card : ℝ) ≤ (k_max : ℝ) - (k_min : ℝ) + 1 := by
        have h1 : (S_mid.card : ℝ) ≤ ((k_max + 1 - k_min : Nat) : ℝ) := by exact_mod_cast hcard_le
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
        linarith only [h1]
      have hlo := (Finset.mem_filter.mp hmin_mem).2.1
      have hhi := (Finset.mem_filter.mp hmax_mem).2.2
      linarith only [hcast, hlo, hhi]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hM_card_sum : (M_band.card : ℝ) ≤
      (S_mid.card : ℝ) * (Nat.choose n (n / 2) : ℝ) := by
    have h1 : M_band.card ≤ ∑ k ∈ S_mid,
        (Finset.univ.filter (fun x : Cube n => hammingWeight x = k)).card :=
      (Finset.card_le_card hM_sub).trans Finset.card_biUnion_le
    have h2 : ∑ k ∈ S_mid, (Finset.univ.filter (fun x : Cube n => hammingWeight x = k)).card =
        ∑ k ∈ S_mid, Nat.choose n k := by
      refine Finset.sum_congr rfl fun k _ => card_filter_hammingWeight_eq n k
    have h3 : ∑ k ∈ S_mid, Nat.choose n k ≤ S_mid.card * Nat.choose n (n / 2) := by
      calc ∑ k ∈ S_mid, Nat.choose n k
          ≤ ∑ _k ∈ S_mid, Nat.choose n (n / 2) :=
            Finset.sum_le_sum fun k _ => Nat.choose_le_middle k n
        _ = S_mid.card * Nat.choose n (n / 2) := by rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast h1.trans (h2 ▸ h3)
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith only [hn_pos]
  have hsqnp1_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hnp1_pos
  have hcb_le : (Nat.choose n (n / 2) : ℝ) * Real.sqrt ((n : ℝ) + 1) ≤ (2 ^ n : ℝ) := by
    have hnat : ((Nat.choose n (n / 2) : ℝ) ^ 2 * ((n : ℝ) + 1)) ≤ (2 ^ n : ℝ) ^ 2 := by
      exact_mod_cast central_binom_sq_upper_bound n
    have hsq : ((Nat.choose n (n / 2) : ℝ) * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ (2 ^ n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnp1_pos.le]
      exact hnat
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs
  have hcb_div : (Nat.choose n (n / 2) : ℝ) ≤ (2 ^ n : ℝ) / Real.sqrt ((n : ℝ) + 1) :=
    (le_div_iff₀ hsqnp1_pos).mpr hcb_le
  have hinv_le : 1 / Real.sqrt ((n : ℝ) + 1) ≤ eps0 := by
    have hsq : (1 : ℝ) ^ 2 ≤ (eps0 * Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
      rw [one_pow, mul_pow, Real.sq_sqrt hnp1_pos.le]
      exact heps_n
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)] at habs
    exact (div_le_iff₀ hsqnp1_pos).mpr (by linarith only [habs])
  have hsqrt_div_le : Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hsqnp1_pos]
    exact Real.sqrt_le_sqrt (by linarith only [hn_pos])
  have hM_card_le : (M_band.card : ℝ) ≤ 3 * eps0 * (2 ^ n : ℝ) := by
    calc (M_band.card : ℝ)
        ≤ (S_mid.card : ℝ) * (Nat.choose n (n / 2) : ℝ) := hM_card_sum
      _ ≤ (2 * eps0 * Real.sqrt (n : ℝ) + 1) * ((2 ^ n : ℝ) / Real.sqrt ((n : ℝ) + 1)) :=
          mul_le_mul hS_mid_card hcb_div (by positivity) (by positivity)
      _ = (2 * eps0 * (Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) + 1)) +
            1 / Real.sqrt ((n : ℝ) + 1)) * (2 ^ n : ℝ) := by ring
      _ ≤ (2 * eps0 * 1 + eps0) * (2 ^ n : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact add_le_add (mul_le_mul_of_nonneg_left hsqrt_div_le (by positivity)) hinv_le
      _ = 3 * eps0 * (2 ^ n : ℝ) := by ring
  have hexp_band : Real.exp (-(1 / (2 * eps0 ^ 2))) ≤ 2 * eps0 ^ 2 := by
    have hpos : 0 < 1 / (2 * eps0 ^ 2) := by positivity
    have h1 : 1 / (2 * eps0 ^ 2) ≤ Real.exp (1 / (2 * eps0 ^ 2)) := by
      linarith only [Real.add_one_le_exp (1 / (2 * eps0 ^ 2))]
    rw [Real.exp_neg]
    calc (Real.exp (1 / (2 * eps0 ^ 2)))⁻¹ ≤ (1 / (2 * eps0 ^ 2))⁻¹ :=
          inv_anti₀ hpos h1
      _ = 2 * eps0 ^ 2 := by field_simp [heps_pos.ne']
  have hny_eps : 4 * eps0 ^ 2 + Real.exp (-(1 / (2 * eps0 ^ 2))) ≤ eps0 := by
    have h6 : 6 * eps0 ^ 2 ≤ eps0 := by
      have h1 : 6 * eps0 ≤ 1 := by linarith only [heps_hi]
      nlinarith only [h1, heps_pos]
    linarith only [hexp_band, h6]
  have htot_card : (((rs17NBand n eps0).filter (fun x => f x = true)).card : ℝ) +
      (((rs17YBand n eps0).filter (fun x => f x = false)).card : ℝ) +
      (M_band.card : ℝ) ≤ (4 * eps0) * (2 ^ n : ℝ) := by
    have h1 : (4 * eps0 ^ 2 + Real.exp (-(1 / (2 * eps0 ^ 2)))) * (2 ^ n : ℝ) ≤
        eps0 * (2 ^ n : ℝ) := mul_le_mul_of_nonneg_right hny_eps (by positivity)
    linarith only [herr, h1, hM_card_le]
  have hbound_target : ∀ (g : Cube n → Bool),
      (∀ x ∈ rs17NBand n eps0, g x = false) → (∀ x ∈ rs17YBand n eps0, g x = true) →
      ((Finset.univ.filter (fun x : Cube n => f x ≠ g x)).card : ℚ) ≤ eps * (2 ^ n : ℚ) := by
    intro g hgN hgY
    have hsub : Finset.univ.filter (fun x : Cube n => f x ≠ g x) ⊆
        (rs17NBand n eps0).filter (fun x => f x = true) ∪
        ((rs17YBand n eps0).filter (fun x => f x = false) ∪ M_band) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      by_cases hN : (hammingWeight x : ℝ) ≤ (1 / 2 - eps0 / Real.sqrt (n : ℝ)) * (n : ℝ)
      · have hxN : x ∈ rs17NBand n eps0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩
        have hfx : f x = true := by
          cases hf : f x <;> simp_all [hgN x hxN]
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxN, hfx⟩)
      · by_cases hY : (1 / 2 + eps0 / Real.sqrt (n : ℝ)) * (n : ℝ) ≤ (hammingWeight x : ℝ)
        · have hxY : x ∈ rs17YBand n eps0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩
          have hfx : f x = false := by
            cases hf : f x <;> simp_all [hgY x hxY]
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hxY, hfx⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN, hY⟩))
    have hcard_r : ((Finset.univ.filter (fun x : Cube n => f x ≠ g x)).card : ℝ) ≤
        (eps : ℝ) * (2 ^ n : ℝ) := by
      have hcard_nat : (Finset.univ.filter (fun x : Cube n => f x ≠ g x)).card ≤
          ((rs17NBand n eps0).filter (fun x => f x = true)).card +
          (((rs17YBand n eps0).filter (fun x => f x = false)).card + M_band.card) :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      have hcard_cast : ((Finset.univ.filter (fun x : Cube n => f x ≠ g x)).card : ℝ) ≤
          (((rs17NBand n eps0).filter (fun x => f x = true)).card : ℝ) +
          ((((rs17YBand n eps0).filter (fun x => f x = false)).card : ℝ) + (M_band.card : ℝ)) := by
        exact_mod_cast hcard_nat
      have heps_mul : (4 * eps0) * (2 ^ n : ℝ) ≤ (eps : ℝ) * (2 ^ n : ℝ) :=
        mul_le_mul_of_nonneg_right heps_q (by positivity)
      linarith only [hcard_cast, htot_card, heps_mul]
    exact_mod_cast hcard_r
  exact ⟨hbound_target (majBool n) (fun x hx => (hN_maj x hx).1) (fun x hx => (hY_maj x hx).1),
    hbound_target (majStrictBool n) (fun x hx => (hN_maj x hx).2) (fun x hx => (hY_maj x hx).2)⟩

private theorem prob_initAndLayer_eq {n A : Nat} (x : Cube n) :
    ((Finset.univ.filter (fun τ : Fin A → Fin n => ∀ k : Fin A, x (τ k) = true)).card : ℝ) / (n : ℝ) ^ A =
      ((hammingWeight x : ℝ) / (n : ℝ)) ^ A := by
  by_cases hn0 : n = 0
  · subst hn0
    cases A with
    | zero =>
      have h0 : Finset.univ.filter (fun τ : Fin 0 → Fin 0 => ∀ k : Fin 0, x (τ k) = true) = Finset.univ := by
        ext τ; simp
      rw [h0, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; simp
    | succ A =>
      have : IsEmpty (Fin (A + 1) → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
      rw [(Finset.univ_eq_empty : (Finset.univ : Finset (Fin (A + 1) → Fin 0)) = ∅)]; simp
  · rw [card_all_true_eq_pow (fun i => x i), div_pow]; rfl

private theorem rs17_initAndLayer_N_prob {n A : Nat} (hn : 1 ≤ n) {eps0 γ₀ : ℝ}
    (hγ₀_def : γ₀ = eps0 / Real.sqrt (n : ℝ)) (h2γ₀_le1 : 2 * γ₀ ≤ 1)
    {M_exp : ℝ} (hAγ : M_exp ≤ 2 * (A : ℝ) * γ₀) (x : Cube n) (hx : x ∈ rs17NBand n eps0) :
    ((Finset.univ.filter (fun τ : Fin A → Fin n => ∀ k : Fin A, x (τ k) = true)).card : ℝ) / (n : ℝ) ^ A ≤
      (2 : ℝ)⁻¹ ^ A * Real.exp (-M_exp) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhalf_sub_nn : 0 ≤ 1 / 2 - γ₀ := by linarith only [h2γ₀_le1]
  rw [prob_initAndLayer_eq]; rw [rs17NBand, Finset.mem_filter] at hx
  have hdiv : (hammingWeight x : ℝ) / (n : ℝ) ≤ 1 / 2 - γ₀ := by rw [div_le_iff₀ hn_pos, hγ₀_def]; exact hx.2
  have hbase : 1 / 2 - γ₀ ≤ (2 : ℝ)⁻¹ * Real.exp (-2 * γ₀) := by
    have hid : 1 / 2 - γ₀ = (2 : ℝ)⁻¹ * (1 - 2 * γ₀) := by ring
    rw [hid]; exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (-2 * γ₀)]) (by norm_num)
  have hpow2 : (1 / 2 - γ₀) ^ A ≤ (2 : ℝ)⁻¹ ^ A * Real.exp (-2 * (A : ℝ) * γ₀) := calc
    (1 / 2 - γ₀) ^ A ≤ ((2 : ℝ)⁻¹ * Real.exp (-2 * γ₀)) ^ A := pow_le_pow_left₀ hhalf_sub_nn hbase A
    _ = (2 : ℝ)⁻¹ ^ A * (Real.exp (-2 * γ₀)) ^ A := mul_pow _ _ A
    _ = (2 : ℝ)⁻¹ ^ A * Real.exp ((A : ℝ) * (-2 * γ₀)) := by rw [← Real.exp_nat_mul]
    _ = (2 : ℝ)⁻¹ ^ A * Real.exp (-2 * (A : ℝ) * γ₀) := by ring_nf
  exact (pow_le_pow_left₀ (by positivity) hdiv A).trans (hpow2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hAγ])) (by positivity)))

private theorem rs17_initAndLayer_Y_prob {n A : Nat} (hn : 1 ≤ n) {eps0 γ₀ : ℝ}
    (hγ₀_pos : 0 < γ₀) (hγ₀_def : γ₀ = eps0 / Real.sqrt (n : ℝ)) (h2γ₀_le1 : 2 * γ₀ ≤ 1)
    {M_exp : ℝ} (hAγ : M_exp ≤ (A : ℝ) * γ₀) (x : Cube n) (hx : x ∈ rs17YBand n eps0) :
    (2 : ℝ)⁻¹ ^ A * Real.exp M_exp ≤
      ((Finset.univ.filter (fun τ : Fin A → Fin n => ∀ k : Fin A, x (τ k) = true)).card : ℝ) / (n : ℝ) ^ A := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [prob_initAndLayer_eq]; rw [rs17YBand, Finset.mem_filter] at hx
  have hdiv : 1 / 2 + γ₀ ≤ (hammingWeight x : ℝ) / (n : ℝ) := by rw [le_div_iff₀ hn_pos, hγ₀_def]; exact hx.2
  have hbase : (2 : ℝ)⁻¹ * Real.exp γ₀ ≤ 1 / 2 + γ₀ := by
    have hid : 1 / 2 + γ₀ = (2 : ℝ)⁻¹ * (1 + 2 * γ₀) := by ring
    have h1 : Real.exp γ₀ ≤ 1 + 2 * γ₀ := by
      simpa [show (2 * γ₀) / 2 = γ₀ by ring] using exp_half_le_one_add (by linarith only [hγ₀_pos]) h2γ₀_le1
    rw [hid]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hpow2 : (2 : ℝ)⁻¹ ^ A * Real.exp ((A : ℝ) * γ₀) ≤ (1 / 2 + γ₀) ^ A := calc
    (2 : ℝ)⁻¹ ^ A * Real.exp ((A : ℝ) * γ₀) = (2 : ℝ)⁻¹ ^ A * (Real.exp γ₀) ^ A := by rw [← Real.exp_nat_mul]
    _ = ((2 : ℝ)⁻¹ * Real.exp γ₀) ^ A := (mul_pow _ _ A).symm
    _ ≤ (1 / 2 + γ₀) ^ A := pow_le_pow_left₀ (by positivity) hbase A
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hAγ) (by positivity)).trans
    (hpow2.trans (pow_le_pow_left₀ (by linarith only [hγ₀_pos]) hdiv A))

private theorem card_filter_eq_of_pointwise {α : Type*} [Fintype α] (f g : α → Bool) (h : ∀ a, f a = g a) :
    (Finset.univ.filter (fun a => f a = true)).card = (Finset.univ.filter (fun a => g a = true)).card := by
  rw [Finset.card_filter, Finset.card_filter]; exact Finset.sum_congr rfl fun a _ => by rw [h a]

private def rs17AndGatePred (n A : Nat) (x : Cube n) (τ : Fin A → Fin n) : Bool :=
  decide (∀ k : Fin A, x (τ k) = true)

private theorem lt_one_of_two_pow_exp_mul {n : Nat} (hn : 1 ≤ n) {c : ℝ} (hc : 2 ≤ c) :
    (2 ^ n : ℝ) * Real.exp (-(c * (n : ℝ))) < 1 := by
  have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow_e : (2 ^ n : ℝ) < Real.exp (n : ℝ) :=
    (pow_lt_pow_left₀ he_gt2 (by norm_num) (by omega)).trans_eq (by rw [← Real.exp_nat_mul, mul_one])
  have hmul := mul_lt_mul_of_pos_right hpow_e (Real.exp_pos (-(c * (n : ℝ))))
  rw [← Real.exp_add] at hmul
  exact hmul.trans (Real.exp_lt_one_iff.mpr (by nlinarith only [hc, (Nat.cast_pos.mpr hn : (0 : ℝ) < (n : ℝ))]))

private theorem two_le_log_inv_eps {eps0 : ℝ} (heps_pos : 0 < eps0) (heps_hi : eps0 ≤ 1 / 8) :
    2 ≤ Real.log (1 / eps0) := by
  have h3 : (8 : ℝ) ≤ 1 / eps0 := by rw [le_div_iff₀ heps_pos]; linarith only [heps_hi]
  have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : Nat) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have hlt272 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2_le : (Real.exp 1) ^ 2 < 8 := by nlinarith only [hlt272, (Real.exp_pos 1).le]
  exact (Real.log_exp 2).symm.le.trans (Real.log_le_log (Real.exp_pos 2) (by linarith only [he2, h2_le, h3]))

private theorem rs17_d2_stage1_exists {n A2 M2 : Nat} (hn : 11 ≤ n)
    {eps0 γ₀ p0 p1 : ℝ} (heps_pos : 0 < eps0) (hγ₀_pos : 0 < γ₀) (h2γ₀_le1 : 2 * γ₀ ≤ 1)
    (hγ₀_def : γ₀ = eps0 / Real.sqrt (n : ℝ)) (hp0_pos : 0 < p0) (hp0_le_p1 : p0 ≤ p1) (hM2_ge1 : 1 ≤ M2)
    (hA2γ₀ : 16 * Real.log (1 / eps0) ≤ (A2 : ℝ) * γ₀)
    (hp0_def : p0 = (2 : ℝ)⁻¹ ^ A2 * eps0 ^ 32) (hp1_def : p1 = (2 : ℝ)⁻¹ ^ A2 * (1 / eps0) ^ 16)
    (hp0M2 : 64 * (n : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * p0 * (M2 : ℝ) / 4) :
    ∃ T : Fin M2 → Fin A2 → Fin n,
      (∀ x ∈ rs17NBand n eps0,
        ((Finset.univ.filter (fun i : Fin M2 =>
          (MonoStage.initAndLayer n M2 A2 T).evalVec x i = true)).card : ℝ) ≤ (3 / 2 : ℝ) * p0 * (M2 : ℝ)) ∧
      (∀ x ∈ rs17YBand n eps0,
        (1 / 2 : ℝ) * p1 * (M2 : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin M2 =>
            (MonoStage.initAndLayer n M2 A2 T).evalVec x i = true)).card : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hM2_pos_r : (0 : ℝ) < (M2 : ℝ) := Nat.cast_pos.mpr hM2_ge1
  have hfc : (Fintype.card (Fin A2 → Fin n) : ℝ) = (n : ℝ) ^ A2 := by
    rw [Fintype.card_fun]; simp only [Fintype.card_fin]; push_cast; rfl
  have hfe : ∀ x, Finset.univ.filter (fun τ : Fin A2 → Fin n => rs17AndGatePred n A2 x τ = true) =
      Finset.univ.filter (fun τ : Fin A2 → Fin n => ∀ k : Fin A2, x (τ k) = true) := fun x => by
    ext τ; simp [rs17AndGatePred]
  have hA_dens : ∀ x ∈ rs17NBand n eps0,
      ((Finset.univ.filter (fun τ : Fin A2 → Fin n => rs17AndGatePred n A2 x τ = true)).card : ℝ) /
        (Fintype.card (Fin A2 → Fin n) : ℝ) ≤ p0 := by
    intro x hx; rw [hfc, hfe]
    have h1 := rs17_initAndLayer_N_prob hn1 hγ₀_def h2γ₀_le1 (M_exp := 32 * Real.log (1 / eps0))
      (by rw [mul_assoc]; linarith only [hA2γ₀]) x hx
    have hlog_eq : Real.exp (-(32 * Real.log (1 / eps0))) = eps0 ^ 32 := by
      rw [show -(32 * Real.log (1 / eps0)) = ((32 : Nat) : ℝ) * Real.log eps0 by
        rw [one_div, Real.log_inv]; push_cast; ring, Real.exp_nat_mul, Real.exp_log heps_pos]
    rwa [hp0_def, ← hlog_eq]
  have hB_dens : ∀ x ∈ rs17YBand n eps0,
      p1 ≤ ((Finset.univ.filter (fun τ : Fin A2 → Fin n => rs17AndGatePred n A2 x τ = true)).card : ℝ) /
        (Fintype.card (Fin A2 → Fin n) : ℝ) := by
    intro x hx; rw [hfc, hfe]
    have h1 := rs17_initAndLayer_Y_prob hn1 hγ₀_pos hγ₀_def h2γ₀_le1 (M_exp := 16 * Real.log (1 / eps0)) hA2γ₀ x hx
    have hlog_eq : Real.exp (16 * Real.log (1 / eps0)) = (1 / eps0) ^ 16 := by
      rw [show (16 : ℝ) * Real.log (1 / eps0) = ((16 : Nat) : ℝ) * Real.log (1 / eps0) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    rwa [hp1_def, ← hlog_eq]
  have _ : Nonempty (Fin A2 → Fin n) := ⟨fun _ => ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩⟩
  have hp1M2 : 64 * (n : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * p1 * (M2 : ℝ) / 4 :=
    hp0M2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp0_le_p1 (by positivity)) hM2_pos_r.le) (by norm_num))
  obtain ⟨T, hT_N, hT_Y⟩ := chernoff_upper_lower_stage (rs17NBand n eps0) (rs17YBand n eps0)
    (rs17Bands_props hn1 heps_pos).1 (rs17AndGatePred n A2) (pA := p0) (pB := p1)
    (δ := (1 / 2 : ℝ)) (K := 64 * (n : ℝ)) hp0_pos.le (hp0_pos.le.trans hp0_le_p1)
    (by norm_num) (by norm_num) hA_dens hB_dens hp0M2 hp1M2 (lt_one_of_two_pow_exp_mul hn1 (by norm_num))
  have hsp := (MonoStage.initAndLayer_spec n M2 A2 T).2.2
  have hpt : ∀ x i, (MonoStage.initAndLayer n M2 A2 T).evalVec x i = rs17AndGatePred n A2 x (T i) := fun x i => by
    simp [rs17AndGatePred, hsp x i]
  refine ⟨T, fun x hx => ?_, fun x hx => ?_⟩
  · rw [card_filter_eq_of_pointwise _ _ (hpt x)]; have h1 := (hT_N x hx).le
    rwa [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num] at h1
  · rw [card_filter_eq_of_pointwise _ _ (hpt x)]; have h1 := (hT_Y x hx).le
    rwa [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h1

private theorem rs17_d2_from_params {n A2 M2 : Nat} (hn : 11 ≤ n)
    {eps0 γ₀ p0 p1 : ℝ} (heps_pos : 0 < eps0) (heps_hi : eps0 ≤ 1 / 8)
    (hγ₀_pos : 0 < γ₀) (h2γ₀_le1 : 2 * γ₀ ≤ 1) (hγ₀_def : γ₀ = eps0 / Real.sqrt (n : ℝ))
    (hp0_pos : 0 < p0) (hp0_le_p1 : p0 ≤ p1) (hM2_ge1 : 1 ≤ M2)
    (hA2γ₀ : 16 * Real.log (1 / eps0) ≤ (A2 : ℝ) * γ₀)
    (hp0_def : p0 = (2 : ℝ)⁻¹ ^ A2 * eps0 ^ 32) (hp1_def : p1 = (2 : ℝ)⁻¹ ^ A2 * (1 / eps0) ^ 16)
    (hp0M2 : 64 * (n : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * p0 * (M2 : ℝ) / 4) :
    ∃ C : MonoAC0Circuit n, C.depth ≤ 2 ∧ C.numGates = M2 + 1 ∧
      (((rs17NBand n eps0).filter (fun x => C.eval x = true)).card : ℝ) +
        (((rs17YBand n eps0).filter (fun x => C.eval x = false)).card : ℝ) ≤
        (4 * eps0 ^ 2 + Real.exp (-(1 / (2 * eps0 ^ 2)))) * (2 ^ n : ℝ) := by
  have hM2_pos_r : (0 : ℝ) < (M2 : ℝ) := Nat.cast_pos.mpr hM2_ge1
  have h1_eps_ge8 : 8 ≤ 1 / eps0 := by rw [le_div_iff₀ heps_pos]; linarith only [heps_hi]
  obtain ⟨T, hT_N, hT_Y⟩ := rs17_d2_stage1_exists hn heps_pos hγ₀_pos h2γ₀_le1
    hγ₀_def hp0_pos hp0_le_p1 hM2_ge1 hA2γ₀ hp0_def hp1_def hp0M2
  let S1 := MonoStage.initAndLayer n M2 A2 T
  obtain ⟨hS1_num, hS1_dep, _⟩ := MonoStage.initAndLayer_spec n M2 A2 T
  let t2 : Nat := 2 ^ A2
  have ht2_pos : 1 ≤ t2 := Nat.one_le_pow A2 2 (by decide)
  let η : ℝ := 4 * eps0 ^ 2 + Real.exp (-(1 / (2 * eps0 ^ 2)))
  have hη_nn : 0 ≤ η := by positivity
  have hS1_N : ∀ x ∈ rs17NBand n eps0,
      ((Finset.univ.filter (fun ch : Fin t2 → Fin M2 => (S1.topGate true ch).eval x = true)).card : ℝ) ≤
        η * (M2 : ℝ) ^ t2 := by
    intro x hx
    have hcard_eq : (Finset.univ.filter (fun ch : Fin t2 → Fin M2 => (S1.topGate true ch).eval x = true)).card =
        (Finset.univ.filter (fun ch : Fin t2 → Fin M2 => ∃ k : Fin t2, S1.evalVec x (ch k) = true)).card := by
      classical
      rw [Finset.card_filter, Finset.card_filter]
      exact Finset.sum_congr rfl fun ch _ => by rw [(S1.topGate_spec true ch).2.2 x]; simp
    rw [hcard_eq]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hT_N x hx) (Nat.cast_nonneg t2)) (by positivity : 0 ≤ (M2 : ℝ) ^ (t2 - 1))
    have hpow_M2 : (M2 : ℝ) * (M2 : ℝ) ^ (t2 - 1) = (M2 : ℝ) ^ t2 := by rw [← pow_succ', Nat.sub_add_cancel ht2_pos]
    have ht2_p0 : (t2 : ℝ) * ((3 / 2 : ℝ) * p0) = (3 / 2 : ℝ) * eps0 ^ 32 := by
      dsimp [t2]; rw [hp0_def]; push_cast; rw [inv_pow]; field_simp
    have heps32_le : (3 / 2 : ℝ) * eps0 ^ 32 ≤ η := by
      have h32 : eps0 ^ 32 ≤ eps0 ^ 2 := (show eps0 ^ 32 = eps0 ^ 2 * eps0 ^ 30 by ring) ▸
        mul_le_of_le_one_right (sq_nonneg eps0) (pow_le_one₀ heps_pos.le (by linarith only [heps_hi]))
      dsimp [η]; linarith only [mul_le_mul_of_nonneg_left h32 (by norm_num : (0 : ℝ) ≤ 3 / 2),
        Real.exp_pos (-(1 / (2 * eps0 ^ 2))), sq_nonneg eps0]
    calc ((Finset.univ.filter (fun ch : Fin t2 → Fin M2 => ∃ k : Fin t2, S1.evalVec x (ch k) = true)).card : ℝ)
        ≤ (t2 : ℝ) * ((Finset.univ.filter (fun j : Fin M2 => S1.evalVec x j = true)).card : ℝ) *
            (M2 : ℝ) ^ (t2 - 1) := card_exists_true_top_le ht2_pos (fun j => S1.evalVec x j)
      _ ≤ ((t2 : ℝ) * ((3 / 2 : ℝ) * p0)) * ((M2 : ℝ) * (M2 : ℝ) ^ (t2 - 1)) := by linarith only [hmul]
      _ = ((3 / 2 : ℝ) * eps0 ^ 32) * (M2 : ℝ) ^ t2 := by rw [ht2_p0, hpow_M2]
      _ ≤ η * (M2 : ℝ) ^ t2 := mul_le_mul_of_nonneg_right heps32_le (by positivity)
  have hS1_Y : ∀ x ∈ rs17YBand n eps0,
      ((Finset.univ.filter (fun ch : Fin t2 → Fin M2 => (S1.topGate true ch).eval x = false)).card : ℝ) ≤
        η * (M2 : ℝ) ^ t2 := by
    intro x hx
    have hcnt_sum : ((Finset.univ.filter (fun j : Fin M2 => S1.evalVec x j = true)).card : ℝ) +
        ((Finset.univ.filter (fun j : Fin M2 => S1.evalVec x j = false)).card : ℝ) = (M2 : ℝ) := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M2)))
        (p := fun j => S1.evalVec x j = true)
      have hnot_eq : Finset.univ.filter (fun j : Fin M2 => ¬ S1.evalVec x j = true) =
          Finset.univ.filter (fun j : Fin M2 => S1.evalVec x j = false) := by ext j; simp [Bool.not_eq_true]
      rw [hnot_eq, Finset.card_univ, Fintype.card_fin] at h1; exact_mod_cast h1
    have hcnt_false : ((Finset.univ.filter (fun j : Fin M2 => S1.evalVec x j = false)).card : ℝ) ≤
        (1 - (1 / 2 : ℝ) * p1) * (M2 : ℝ) := by linarith only [hT_Y x hx, hcnt_sum]
    have hcard_eq : (Finset.univ.filter (fun ch : Fin t2 → Fin M2 => (S1.topGate true ch).eval x = false)).card =
        (Finset.univ.filter (fun ch : Fin t2 → Fin M2 => ∀ k : Fin t2, S1.evalVec x (ch k) = false)).card := by
      classical
      rw [Finset.card_filter, Finset.card_filter]
      exact Finset.sum_congr rfl fun ch _ => by rw [(S1.topGate_spec true ch).2.2 x]; simp
    rw [hcard_eq, card_all_false_eq_pow]
    have hbase : ((Finset.univ.filter (fun j : Fin M2 => S1.evalVec x j = false)).card : ℝ) ≤
        Real.exp (-((1 / 2 : ℝ) * p1)) * (M2 : ℝ) :=
      hcnt_false.trans (mul_le_mul_of_nonneg_right
        (by linarith only [Real.add_one_le_exp (-((1 / 2 : ℝ) * p1))]) hM2_pos_r.le)
    have hpow_le : ((Finset.univ.filter (fun j : Fin M2 => S1.evalVec x j = false)).card : ℝ) ^ t2 ≤
        Real.exp (-((1 / 2 : ℝ) * p1) * (t2 : ℝ)) * (M2 : ℝ) ^ t2 := calc
      ((Finset.univ.filter (fun j : Fin M2 => S1.evalVec x j = false)).card : ℝ) ^ t2
          ≤ (Real.exp (-((1 / 2 : ℝ) * p1)) * (M2 : ℝ)) ^ t2 := pow_le_pow_left₀ (by positivity) hbase t2
      _ = (Real.exp (-((1 / 2 : ℝ) * p1))) ^ t2 * (M2 : ℝ) ^ t2 := mul_pow _ _ t2
      _ = Real.exp (-((1 / 2 : ℝ) * p1) * (t2 : ℝ)) * (M2 : ℝ) ^ t2 := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp_target : Real.exp (-((1 / 2 : ℝ) * p1) * (t2 : ℝ)) ≤ Real.exp (-(1 / (2 * eps0 ^ 2))) := by
      have ht2_p1 : (t2 : ℝ) * p1 = (1 / eps0) ^ 16 := by
        dsimp [t2]; rw [hp1_def]; push_cast; rw [inv_pow]; field_simp
      have heps16_ge : 1 / eps0 ^ 2 ≤ (1 / eps0) ^ 16 :=
        (show 1 / eps0 ^ 2 = (1 / eps0) ^ 2 by ring) ▸ pow_le_pow_right₀ (by linarith only [h1_eps_ge8]) (by decide)
      apply Real.exp_le_exp.mpr
      rw [show -((1 / 2 : ℝ) * p1) * (t2 : ℝ) = -(1 / 2 : ℝ) * ((t2 : ℝ) * p1) by ring, ht2_p1]
      linarith only [heps16_ge, (show 1 / (2 * eps0 ^ 2) = (1 / 2 : ℝ) * (1 / eps0 ^ 2) by ring)]
    exact hpow_le.trans (mul_le_mul_of_nonneg_right
      (hexp_target.trans (by dsimp [η]; linarith only [sq_nonneg eps0])) (by positivity))
  obtain ⟨ch, hch⟩ := exists_children_bounded_err hM2_ge1 (rs17NBand n eps0) (rs17YBand n eps0)
    (rs17Bands_props (by omega : 1 ≤ n) heps_pos).1 S1 true hη_nn hS1_N hS1_Y
  exact ⟨S1.topGate true ch, (S1.topGate_spec true ch).2.1.trans (Nat.add_le_add_right hS1_dep 1),
    by rw [(S1.topGate_spec true ch).1, hS1_num], hch⟩

/-- **Dedicated Depth-`2` Monotone `AC⁰` Approximate Majority Construction (`[RS17-E3]`):**
For `11 ≤ n`, `0 < eps0 ≤ 1 / 8`, and `1 ≤ eps0² * (n + 1)`, constructs a depth-`≤ 2` monotone
circuit `C : MonoAC0Circuit n` with `C.numGates ≤ exp(25 * √n * ln(1 / eps0) / eps0)` and error
at most `(4 * eps0² + exp(-1 / (2 * eps0²))) * 2^n` on `rs17NBand n eps0 ∪ rs17YBand n eps0`. -/
theorem rs17_d2_monotone_ac0_ub {n : Nat} (hn : 11 ≤ n) {eps0 : ℝ}
    (heps_pos : 0 < eps0) (heps_hi : eps0 ≤ 1 / 8)
    (_heps_n : 1 ≤ eps0 ^ 2 * ((n : ℝ) + 1)) :
    ∃ C : MonoAC0Circuit n, C.depth ≤ 2 ∧
      (C.numGates : ℝ) ≤ Real.exp (25 * Real.sqrt (n : ℝ) * Real.log (1 / eps0) / eps0) ∧
      (((rs17NBand n eps0).filter (fun x => C.eval x = true)).card : ℝ) +
        (((rs17YBand n eps0).filter (fun x => C.eval x = false)).card : ℝ) ≤
        (4 * eps0 ^ 2 + Real.exp (-(1 / (2 * eps0 ^ 2)))) * (2 ^ n : ℝ) := by
  have hn_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_r]
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_gt3 : (3 : ℝ) < Real.sqrt (n : ℝ) := Real.lt_sqrt_of_sq_lt (by linarith only [hn_r])
  have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog_eps_ge2 : 2 ≤ Real.log (1 / eps0) := two_le_log_inv_eps heps_pos heps_hi
  let γ₀ : ℝ := eps0 / Real.sqrt (n : ℝ)
  have hγ₀_pos : 0 < γ₀ := div_pos heps_pos hsq_pos
  have h2γ₀_le1 : 2 * γ₀ ≤ 1 := by
    dsimp [γ₀]
    rw [show 2 * (eps0 / Real.sqrt (n : ℝ)) = (2 * eps0) / Real.sqrt (n : ℝ) by ring, div_le_one hsq_pos]
    linarith only [heps_hi, hsq_gt3]
  let P : ℝ := Real.sqrt (n : ℝ) * Real.log (1 / eps0) / eps0
  let A2 : Nat := Nat.ceil (16 * P)
  have hA2_ge : 16 * P ≤ (A2 : ℝ) := Nat.le_ceil _
  have hA2_lt : (A2 : ℝ) < 16 * P + 1 := Nat.ceil_lt_add_one (by dsimp [P]; positivity)
  have h1_eps_ge8 : 8 ≤ 1 / eps0 := by rw [le_div_iff₀ heps_pos]; linarith only [heps_hi]
  have hparam_ge : 48 ≤ P := by
    have h1 := mul_le_mul hsq_gt3.le hlog_eps_ge2 (by norm_num) (by positivity)
    dsimp [P]; rw [show Real.sqrt (n : ℝ) * Real.log (1 / eps0) / eps0 =
      (Real.sqrt (n : ℝ) * Real.log (1 / eps0)) * (1 / eps0) by ring]
    exact le_trans (by norm_num) (mul_le_mul h1 h1_eps_ge8 (by norm_num) (by positivity))
  have hA2γ₀ : 16 * Real.log (1 / eps0) ≤ (A2 : ℝ) * γ₀ := by
    have hmul := mul_le_mul_of_nonneg_right hA2_ge hγ₀_pos.le
    rw [show (16 * P) * γ₀ = 16 * Real.log (1 / eps0) by
      dsimp [P, γ₀]; field_simp [heps_pos.ne', hsq_pos.ne']] at hmul
    exact hmul
  let R : ℝ := (2 : ℝ) ^ (A2 + 10) * (n : ℝ) / eps0 ^ 32
  let M2 : Nat := Nat.ceil R
  have hM2_ge_r : R ≤ (M2 : ℝ) := Nat.le_ceil _
  have hM2_lt_r : (M2 : ℝ) < R + 1 := Nat.ceil_lt_add_one (by dsimp [R]; positivity)
  have h1_le_ratio : (1 : ℝ) ≤ R := by
    have hp3 : eps0 ^ 32 ≤ 1 := pow_le_one₀ heps_pos.le (by linarith only [heps_hi])
    dsimp [R]; rw [le_div_iff₀ (by positivity)]
    have hmul : (1 : ℝ) ≤ (2 : ℝ) ^ (A2 + 10) * (n : ℝ) := by
      simpa using mul_le_mul (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        (by linarith only [hn_r] : (1 : ℝ) ≤ n) (by norm_num) (by positivity)
    linarith only [hp3, hmul]
  have hM2_ge1 : 1 ≤ M2 := by exact_mod_cast h1_le_ratio.trans hM2_ge_r
  let p0 : ℝ := (2 : ℝ)⁻¹ ^ A2 * eps0 ^ 32; let p1 : ℝ := (2 : ℝ)⁻¹ ^ A2 * (1 / eps0) ^ 16
  have hp0_pos : 0 < p0 := by positivity
  have hp0_le_p1 : p0 ≤ p1 := mul_le_mul_of_nonneg_left ((pow_le_one₀ heps_pos.le
    (by linarith only [heps_hi])).trans (one_le_pow₀ (by linarith only [h1_eps_ge8]))) (by positivity)
  have hp0M2 : 64 * (n : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * p0 * (M2 : ℝ) / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hM2_ge_r hp0_pos.le
    have hid : p0 * R = 1024 * (n : ℝ) := by
      dsimp [p0, R]; rw [pow_add, inv_pow]; field_simp [heps_pos.ne']; norm_num
    linarith only [hmul, hid]
  obtain ⟨C, hC_dep, hC_num, hC_err⟩ := rs17_d2_from_params hn heps_pos heps_hi hγ₀_pos
    h2γ₀_le1 rfl hp0_pos hp0_le_p1 hM2_ge1 hA2γ₀ rfl rfl hp0M2
  refine ⟨C, hC_dep, ?_, hC_err⟩
  rw [hC_num]
  have hlog_n : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hsq_pos
    have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      rw [show (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 2 from (Real.sq_sqrt hn_pos.le).symm, Real.log_pow]
      norm_num
    linarith only [h1, h2]
  have hM2_upper : ((M2 + 1 : Nat) : ℝ) ≤ 4 * R := by push_cast; linarith only [hM2_lt_r, h1_le_ratio]
  have hrhs_eq : 4 * R = Real.exp (((A2 : ℝ) + 12) * Real.log 2 + Real.log (n : ℝ) +
      32 * Real.log (1 / eps0)) := by
    rw [Real.exp_add, Real.exp_add]
    have hA : Real.exp (((A2 : ℝ) + 12) * Real.log 2) = 4 * (2 : ℝ) ^ (A2 + 10) := by
      rw [show ((A2 : ℝ) + 12) * Real.log 2 = ((A2 + 12 : Nat) : ℝ) * Real.log 2 by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num), show A2 + 12 = (A2 + 10) + 2 by omega, pow_add]
      ring
    have he_eq : Real.exp (32 * Real.log (1 / eps0)) = 1 / eps0 ^ 32 := by
      rw [show (32 : ℝ) * Real.log (1 / eps0) = ((32 : Nat) : ℝ) * Real.log (1 / eps0) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity), one_div, inv_pow, one_div]
    rw [hA, Real.exp_log hn_pos, he_eq]; dsimp [R]; ring
  have hlog2_lt1 : Real.log 2 < 1 := by simpa [Real.log_exp] using Real.log_lt_log (by norm_num) he_gt2
  have hexp_le : ((A2 : ℝ) + 12) * Real.log 2 + Real.log (n : ℝ) + 32 * Real.log (1 / eps0) ≤
      25 * Real.sqrt (n : ℝ) * Real.log (1 / eps0) / eps0 := by
    rw [show 25 * Real.sqrt (n : ℝ) * Real.log (1 / eps0) / eps0 = 25 * P by dsimp [P]; ring]
    have h1 := mul_le_of_le_one_right (by positivity : 0 ≤ (A2 : ℝ) + 12) hlog2_lt1.le
    have h16 : (16 : ℝ) ≤ Real.log (1 / eps0) / eps0 := by
      rw [show Real.log (1 / eps0) / eps0 = Real.log (1 / eps0) * (1 / eps0) by ring]
      exact le_trans (by norm_num) (mul_le_mul hlog_eps_ge2 h1_eps_ge8 (by norm_num) (by positivity))
    have h4 : 2 * Real.sqrt (n : ℝ) ≤ P := by
      have hmul := mul_le_mul_of_nonneg_left h16 hsq_pos.le
      rw [show Real.sqrt (n : ℝ) * (Real.log (1 / eps0) / eps0) = P by dsimp [P]; ring] at hmul
      linarith only [hmul, hsq_pos]
    have h5 : 32 * Real.log (1 / eps0) ≤ 2 * P := by
      have h24 : (16 : ℝ) ≤ Real.sqrt (n : ℝ) / eps0 := by
        rw [show Real.sqrt (n : ℝ) / eps0 = Real.sqrt (n : ℝ) * (1 / eps0) by ring]
        exact le_trans (by norm_num) (mul_le_mul hsq_gt3.le h1_eps_ge8 (by norm_num) (by positivity))
      have hmul := mul_le_mul_of_nonneg_right h24 (by positivity : 0 ≤ Real.log (1 / eps0))
      rw [show (Real.sqrt (n : ℝ) / eps0) * Real.log (1 / eps0) = P by dsimp [P]; ring] at hmul
      linarith only [hmul]
    linarith only [h1, hA2_lt, hlog_n, (by linarith only [hparam_ge] : (13 : ℝ) ≤ 2 * P), h4, h5]
  exact hM2_upper.trans (hrhs_eq ▸ Real.exp_le_exp.mpr hexp_le)

/-! ### Stage-Chain Construction for `d ≥ 3` (`C₁, ..., C_{d-2}`) -/

-- Density scale `ρᵢ` at stage `i`: `2⁻ᴬ` at stage `1`, and `exp(-A)` at stages `i ≥ 2`.
private noncomputable def stageRho (A i : Nat) : ℝ :=
  if i = 1 then (1 : ℝ) / (2 : ℝ) ^ A else Real.exp (-(A : ℝ))

-- Separation-gap sequence `γ₀, γ₁, ...` (`γ₀ = eps₀ / √n`, `γᵢ₊₁ = A * γᵢ * exp(-2 A γᵢ)`).
private noncomputable def gammaSeq (A n : Nat) (eps0 : ℝ) : Nat → ℝ
  | 0 => eps0 / Real.sqrt (n : ℝ)
  | i + 1 =>
    let g := gammaSeq A n eps0 i
    (A : ℝ) * g * Real.exp (-2 * (A : ℝ) * g)

private theorem gammaSeq_nonneg {A n : Nat} {eps0 : ℝ} (heps : 0 ≤ eps0) (i : Nat) :
    0 ≤ gammaSeq A n eps0 i := by
  induction i with
  | zero => dsimp [gammaSeq]; positivity
  | succ i _ => dsimp [gammaSeq]; positivity

private theorem gammaSeq_le_pow {A n : Nat} {eps0 : ℝ} (heps : 0 ≤ eps0) (i : Nat) :
    gammaSeq A n eps0 i ≤ (A : ℝ) ^ i * (eps0 / Real.sqrt (n : ℝ)) := by
  induction i with
  | zero => simp [gammaSeq]
  | succ i ih =>
    dsimp [gammaSeq]
    have hexp : Real.exp (-2 * (A : ℝ) * gammaSeq A n eps0 i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := gammaSeq_nonneg (A := A) (n := n) heps i; nlinarith)
    calc (A : ℝ) * gammaSeq A n eps0 i * Real.exp (-2 * (A : ℝ) * gammaSeq A n eps0 i)
        ≤ (A : ℝ) * gammaSeq A n eps0 i :=
          mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg A) (gammaSeq_nonneg heps i)) hexp
      _ ≤ (A : ℝ) * ((A : ℝ) ^ i * (eps0 / Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg A)
      _ = (A : ℝ) ^ (i + 1) * (eps0 / Real.sqrt (n : ℝ)) := by rw [pow_succ']; ring

private theorem sum_pow_lt_frac {A : Nat} (hA : 4 ≤ A) (k : Nat) :
    (∑ j ∈ Finset.range k, (A : ℝ) ^ j) ≤ (4 / (3 * (A : ℝ))) * (A : ℝ) ^ k := by
  have hA_r : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith only [hA_r]
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_one]; positivity
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : 4 / (3 * (A : ℝ)) ≤ 1 / 3 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hA_r]
    have hk_nn : (0 : ℝ) ≤ (A : ℝ) ^ k := pow_nonneg hA_pos.le k
    calc (∑ j ∈ Finset.range k, (A : ℝ) ^ j) + (A : ℝ) ^ k
        ≤ (4 / (3 * (A : ℝ))) * (A : ℝ) ^ k + (A : ℝ) ^ k := add_le_add ih (le_refl _)
      _ = ((4 / (3 * (A : ℝ))) + 1) * (A : ℝ) ^ k := by ring
      _ ≤ (4 / 3) * (A : ℝ) ^ k := mul_le_mul_of_nonneg_right (by linarith only [h1]) hk_nn
      _ = (4 / (3 * (A : ℝ))) * (A : ℝ) ^ (k + 1) := by rw [pow_succ']; field_simp [hA_pos.ne']

private theorem gammaSeq_eq_pow_exp {A n : Nat} (eps0 : ℝ) (i : Nat) :
    gammaSeq A n eps0 i = (A : ℝ) ^ i * (eps0 / Real.sqrt (n : ℝ)) *
      Real.exp (-2 * (A : ℝ) * ∑ j ∈ Finset.range i, gammaSeq A n eps0 j) := by
  induction i with
  | zero => simp [gammaSeq]
  | succ i ih =>
    change (A : ℝ) * gammaSeq A n eps0 i * Real.exp (-2 * (A : ℝ) * gammaSeq A n eps0 i) = _
    nth_rw 1 [ih]
    rw [Finset.sum_range_succ, pow_succ']
    calc (A : ℝ) * ((A : ℝ) ^ i * (eps0 / Real.sqrt (n : ℝ)) *
            Real.exp (-2 * (A : ℝ) * ∑ j ∈ Finset.range i, gammaSeq A n eps0 j)) *
          Real.exp (-2 * (A : ℝ) * gammaSeq A n eps0 i)
        = (A : ℝ) ^ i * (A : ℝ) * (eps0 / Real.sqrt (n : ℝ)) *
            (Real.exp (-2 * (A : ℝ) * ∑ j ∈ Finset.range i, gammaSeq A n eps0 j) *
              Real.exp (-2 * (A : ℝ) * gammaSeq A n eps0 i)) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem log_n_gt_two {n : Nat} (hn : 11 ≤ n) : 2 < Real.log (n : ℝ) := by
  have hn_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt272 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : Nat) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have hexp2_lt : Real.exp 2 < (n : ℝ) := by nlinarith only [he2, hlt272, hn_r, (Real.exp_pos 1).le]
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 2) hexp2_lt

private theorem a_ge21_of_log {n A : Nat} (hn : 11 ≤ n)
    (hA_lo : 10 * Real.log (n : ℝ) ≤ (A : ℝ)) : 21 ≤ A := by
  have hA_gt20 : (20 : ℝ) < (A : ℝ) := by linarith only [hA_lo, log_n_gt_two hn]
  by_contra hlt
  exact absurd (by exact_mod_cast (by omega : A ≤ 20) : (A : ℝ) ≤ 20) (not_le.mpr hA_gt20)

private theorem stageRho_bounds {n A i : Nat} (hn : 11 ≤ n)
    (hA_lo : 10 * Real.log (n : ℝ) ≤ (A : ℝ)) :
    Real.exp (-(A : ℝ)) ≤ stageRho A i ∧ stageRho A i ≤ 1 / (n : ℝ) ^ 3 := by
  have hn_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow2_le_exp : (2 : ℝ) ^ A ≤ Real.exp (A : ℝ) := by
    calc (2 : ℝ) ^ A ≤ (Real.exp 1) ^ A := pow_le_pow_left₀ (by norm_num) he_gt2.le A
      _ = Real.exp (A : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hn3_le_pow2 : (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ A := by
    have h2_3 : (2 : ℝ) < 3 * Real.log 2 := by
      have hlt272 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : Nat) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have hlog := Real.log_lt_log (Real.exp_pos 2)
        (by nlinarith only [he2, hlt272, (Real.exp_pos 1).le] : Real.exp 2 < (2 : ℝ) ^ (3 : Nat))
      rw [Real.log_exp, Real.log_pow] at hlog; simpa using hlog
    have hlog_bd : 3 * Real.log (n : ℝ) ≤ (A : ℝ) * Real.log 2 := by
      have h1 : 3 * Real.log (n : ℝ) ≤ (20 / 3 : ℝ) * Real.log (n : ℝ) := by linarith only [log_n_gt_two hn]
      have h2 : (20 / 3 : ℝ) * Real.log (n : ℝ) = (10 * Real.log (n : ℝ)) * (2 / 3) := by ring
      have h23_le : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith only [h2_3]
      have h3 := mul_le_mul hA_lo h23_le (by norm_num) (by positivity)
      linarith only [h1, h2, h3]
    have hexp_bd := Real.exp_le_exp.mpr hlog_bd
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlhs : Real.exp (3 * Real.log (n : ℝ)) = (n : ℝ) ^ 3 := by
      rw [show (3 : ℝ) * Real.log (n : ℝ) = ((3 : Nat) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    have hrhs : Real.exp ((A : ℝ) * Real.log 2) = (2 : ℝ) ^ A := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    linarith only [hexp_bd, hlhs, hrhs]
  have hle_exp2 : Real.exp (-(A : ℝ)) ≤ (1 : ℝ) / (2 : ℝ) ^ A := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hpow2_le_exp
  dsimp [stageRho]; split_ifs
  · exact ⟨hle_exp2, one_div_le_one_div_of_le (by positivity) hn3_le_pow2⟩
  · exact ⟨le_refl _, hle_exp2.trans (one_div_le_one_div_of_le (by positivity) hn3_le_pow2)⟩

private theorem gammaSeq_bounds {n m A : Nat} (hn : 11 ≤ n) (_hm : 1 ≤ m)
    {eps0 : ℝ} (heps_pos : 0 < eps0) (heps_hi : eps0 ≤ 1 / 8)
    (heps_n : 1 ≤ eps0 ^ 2 * ((n : ℝ) + 1))
    (hA_lo : 10 * Real.log (n : ℝ) ≤ (A : ℝ))
    (hA_pow_lo : Real.sqrt (n : ℝ) / 2 ≤ (A : ℝ) ^ (m + 1))
    (hA_pow_hi : (A : ℝ) ^ (m + 1) ≤ Real.sqrt (n : ℝ)) :
    (∀ i ≤ m, (A : ℝ) * gammaSeq A n eps0 i ≤ eps0) ∧
    (∀ i ≤ m, (1 / 2 : ℝ) * (A : ℝ) ^ i * (eps0 / Real.sqrt (n : ℝ)) ≤ gammaSeq A n eps0 i) ∧
    (∀ i, 1 ≤ i → i ≤ m → 1 / (n : ℝ) ≤ gammaSeq A n eps0 i ∧ gammaSeq A n eps0 i ≤ 1 / 10) ∧
    (∀ j, j < m → 2 / (n : ℝ) ≤ (A : ℝ) * gammaSeq A n eps0 j) ∧
    eps0 / (4 * (A : ℝ)) ≤ gammaSeq A n eps0 m := by
  have hn_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hA_ge21 : 21 ≤ A := a_ge21_of_log hn hA_lo
  have hA_ge4 : 4 ≤ A := by omega
  have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
  have hA21_r : (21 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge21
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hupper : ∀ i ≤ m, (A : ℝ) * gammaSeq A n eps0 i ≤ eps0 := by
    intro i hi
    have hpow_le := (pow_le_pow_right₀ hA_ge1 (by omega : i + 1 ≤ m + 1)).trans hA_pow_hi
    calc (A : ℝ) * gammaSeq A n eps0 i
        ≤ (A : ℝ) * ((A : ℝ) ^ i * (eps0 / Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (gammaSeq_le_pow heps_pos.le i) (by positivity)
      _ = (A : ℝ) ^ (i + 1) * (eps0 / Real.sqrt (n : ℝ)) := by rw [pow_succ']; ring
      _ ≤ Real.sqrt (n : ℝ) * (eps0 / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = eps0 := by field_simp [hsq_pos.ne']
  have hlower : ∀ i ≤ m, (1 / 2 : ℝ) * (A : ℝ) ^ i * (eps0 / Real.sqrt (n : ℝ)) ≤
      gammaSeq A n eps0 i := by
    intro i hi; rw [gammaSeq_eq_pow_exp]
    have hsum_le1 : ∑ j ∈ Finset.range i, gammaSeq A n eps0 j ≤
        (∑ j ∈ Finset.range i, (A : ℝ) ^ j) * (eps0 / Real.sqrt (n : ℝ)) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => gammaSeq_le_pow heps_pos.le j
    have hAi_le := (pow_le_pow_right₀ hA_ge1 (by omega : i + 1 ≤ m + 1)).trans hA_pow_hi
    have h1 : (A : ℝ) ^ i ≤ Real.sqrt (n : ℝ) / (A : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hAi_le, (show (A : ℝ) ^ i * (A : ℝ) = (A : ℝ) ^ (i + 1) by rw [pow_succ])]
    have hAi_div : (A : ℝ) ^ i * (eps0 / Real.sqrt (n : ℝ)) ≤ eps0 / (A : ℝ) := by
      calc (A : ℝ) ^ i * (eps0 / Real.sqrt (n : ℝ))
          ≤ (Real.sqrt (n : ℝ) / (A : ℝ)) * (eps0 / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = eps0 / (A : ℝ) := by field_simp [hsq_pos.ne']
    have hmid_eq : 2 * (A : ℝ) * ((4 / (3 * (A : ℝ)) * (A : ℝ) ^ i) * (eps0 / Real.sqrt (n : ℝ))) =
        (8 / 3 : ℝ) * ((A : ℝ) ^ i * (eps0 / Real.sqrt (n : ℝ))) := by field_simp [show (A : ℝ) ≠ 0 by positivity]; ring
    have hsum_le2 : 2 * (A : ℝ) * ∑ j ∈ Finset.range i, gammaSeq A n eps0 j ≤ 1 / 2 := by
      calc 2 * (A : ℝ) * ∑ j ∈ Finset.range i, gammaSeq A n eps0 j
          ≤ 2 * (A : ℝ) * ((4 / (3 * (A : ℝ)) * (A : ℝ) ^ i) * (eps0 / Real.sqrt (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (hsum_le1.trans
              (mul_le_mul_of_nonneg_right (sum_pow_lt_frac hA_ge4 i) (by positivity))) (by positivity)
        _ = (8 / 3 : ℝ) * ((A : ℝ) ^ i * (eps0 / Real.sqrt (n : ℝ))) := hmid_eq
        _ ≤ (8 / 3 : ℝ) * ((1 / 8 : ℝ) / 21) := mul_le_mul_of_nonneg_left
            (hAi_div.trans (div_le_div₀ (by norm_num) heps_hi (by norm_num) hA21_r)) (by norm_num)
        _ ≤ 1 / 2 := by norm_num
    have hexp_ge : 1 / 2 ≤ Real.exp (-2 * (A : ℝ) * ∑ j ∈ Finset.range i, gammaSeq A n eps0 j) := by
      linarith only [Real.add_one_le_exp (-2 * (A : ℝ) * ∑ j ∈ Finset.range i, gammaSeq A n eps0 j), hsum_le2]
    linarith only [mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (A : ℝ) ^ i * (eps0 / Real.sqrt (n : ℝ)))]
  have hγ0_ge : 1 / (2 * (n : ℝ)) ≤ eps0 / Real.sqrt (n : ℝ) := by
    have h4n : 1 ≤ (eps0 * (2 * Real.sqrt (n : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [heps_n, (show (n : ℝ) + 1 ≤ 4 * (n : ℝ) by linarith only [hn_r]), sq_nonneg eps0]
    have h2sq : 1 ≤ eps0 * (2 * Real.sqrt (n : ℝ)) := by
      have habs := sq_le_sq.mp (by linarith only [h4n] : (1 : ℝ) ^ 2 ≤ (eps0 * (2 * Real.sqrt (n : ℝ))) ^ 2)
      rwa [abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)] at habs
    have hid : eps0 / Real.sqrt (n : ℝ) = (eps0 * (2 * Real.sqrt (n : ℝ))) / (2 * (n : ℝ)) := by
      have hsq_eq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ n)
      field_simp [hsq_pos.ne']; linarith only [hsq_eq]
    rw [hid]; exact div_le_div_of_nonneg_right h2sq (by positivity)
  have hstep_base : ∀ t, 1 ≤ t → t ≤ m + 1 → 2 / (n : ℝ) ≤ (1 / 2 : ℝ) * (A : ℝ) ^ t * (eps0 / Real.sqrt (n : ℝ)) := by
    intro t ht1 _
    have hApow := hA21_r.trans (le_self_pow₀ hA_ge1 (by omega : t ≠ 0))
    have h0 : (2 : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ) * 21 * (1 / (2 * (n : ℝ))) := by
      rw [show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring,
        show (1 / 2 : ℝ) * 21 * (1 / (2 * (n : ℝ))) = (21 / 4 : ℝ) * (1 / (n : ℝ)) by ring]
      linarith only [(by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    exact h0.trans (mul_le_mul (mul_le_mul_of_nonneg_left hApow (by norm_num)) hγ0_ge (by positivity) (by positivity))
  have hmid : ∀ i, 1 ≤ i → i ≤ m → 1 / (n : ℝ) ≤ gammaSeq A n eps0 i ∧ gammaSeq A n eps0 i ≤ 1 / 10 := by
    intro i hi1 him
    have h0 : 1 / (n : ℝ) ≤ (2 : ℝ) / (n : ℝ) := by
      rw [show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]; linarith only [(by positivity : 0 ≤ 1 / (n : ℝ))]
    refine ⟨(h0.trans (hstep_base i hi1 (by omega))).trans (hlower i him), ?_⟩
    have hg := gammaSeq_nonneg (A := A) (n := n) heps_pos.le i
    linarith only [hupper i him, mul_le_mul_of_nonneg_right hA21_r hg, heps_hi]
  have hstep_lo : ∀ j, j < m → 2 / (n : ℝ) ≤ (A : ℝ) * gammaSeq A n eps0 j := by
    intro j hj
    have h1 := hstep_base (j + 1) (by omega) (by omega)
    rw [show (1 / 2 : ℝ) * (A : ℝ) ^ (j + 1) * (eps0 / Real.sqrt (n : ℝ)) =
        (A : ℝ) * ((1 / 2 : ℝ) * (A : ℝ) ^ j * (eps0 / Real.sqrt (n : ℝ))) by rw [pow_succ']; ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hlower j (by omega)) (by positivity))
  have hm_lo : eps0 / (4 * (A : ℝ)) ≤ gammaSeq A n eps0 m := by
    have hAm : Real.sqrt (n : ℝ) / (2 * (A : ℝ)) ≤ (A : ℝ) ^ m := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hA_pow_lo, (show (A : ℝ) ^ m * (2 * (A : ℝ)) = 2 * (A : ℝ) ^ (m + 1) by rw [pow_succ]; ring)]
    rw [show eps0 / (4 * (A : ℝ)) =
        (1 / 2 : ℝ) * (Real.sqrt (n : ℝ) / (2 * (A : ℝ))) * (eps0 / Real.sqrt (n : ℝ)) by
      field_simp [hsq_pos.ne', show (A : ℝ) ≠ 0 by positivity]; ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAm (by norm_num))
      (by positivity)).trans (hlower m (le_refl m))
  exact ⟨hupper, hlower, hmid, hstep_lo, hm_lo⟩

private theorem rs17_delta_absorb {n : Nat} (hn : 11 ≤ n) {x y₁ : ℝ}
    (hx_lo : 2 / (n : ℝ) ≤ x) (hy1_nn : 0 ≤ y₁) (hy1_le1 : y₁ ≤ 1)
    (hgap : (7 / 16 : ℝ) * x ^ 2 ≤ y₁ - x * Real.exp (-2 * x)) :
    let δ : ℝ := 1 / (n : ℝ) ^ 3
    let y₂ : ℝ := x * Real.exp (-2 * x)
    (1 - y₁) * (1 + δ) ≤ 1 - y₂ ∧ 1 + y₂ ≤ (1 + y₁) * (1 - δ) := by
  intro δ y₂
  have hn_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hx2_gt_2δ : 2 * δ ≤ (7 / 16 : ℝ) * x ^ 2 := by
    dsimp only [δ]
    have h1 : (7 / 16 : ℝ) * (2 / (n : ℝ)) ^ 2 ≤ (7 / 16 : ℝ) * x ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx_lo 2) (by norm_num)
    have h2 : 2 * (1 / (n : ℝ) ^ 3) ≤ (7 / 16 : ℝ) * (2 / (n : ℝ)) ^ 2 := by
      rw [show (7 / 16 : ℝ) * (2 / (n : ℝ)) ^ 2 = (7 / 4 : ℝ) / (n : ℝ) ^ 2 by ring,
        show 2 * (1 / (n : ℝ) ^ 3) = 2 / (n : ℝ) ^ 3 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [hn_r, hn2]
    exact h2.trans h1
  have hδ_pos : 0 ≤ δ := by dsimp only [δ]; positivity
  have hdy1_nn : 0 ≤ δ * y₁ := mul_nonneg hδ_pos hy1_nn
  have hdy1_le : δ * y₁ ≤ δ := mul_le_of_le_one_right hδ_pos hy1_le1
  dsimp only [δ, y₂] at hgap hx2_gt_2δ hdy1_nn hdy1_le hδ_pos ⊢
  refine ⟨?_, ?_⟩
  · have hmul : (1 - y₁) * (1 + 1 / (n : ℝ) ^ 3) = 1 - y₁ + 1 / (n : ℝ) ^ 3 - (1 / (n : ℝ) ^ 3) * y₁ := by
      ring
    rw [hmul]
    linarith only [hgap, hx2_gt_2δ, hdy1_nn, hδ_pos]
  · have hmul : (1 + y₁) * (1 - 1 / (n : ℝ) ^ 3) = 1 + y₁ - 1 / (n : ℝ) ^ 3 - (1 / (n : ℝ) ^ 3) * y₁ := by
      ring
    rw [hmul]
    linarith only [hgap, hx2_gt_2δ, hdy1_le]

private def rs17AllFalsePred (M t : Nat) (y : Fin M → Bool) (ch : Fin t → Fin M) : Bool :=
  decide (∀ k : Fin t, y (ch k) = false)

private def rs17AndChildPred (M t : Nat) (y : Fin M → Bool) (ch : Fin t → Fin M) : Bool :=
  decide (∀ k : Fin t, y (ch k) = true)

private theorem rs17_sampler_allFalse_param {M t n : Nat} (hM : 1 ≤ M) (hn : 11 ≤ n)
    {ρ s γ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / (n : ℝ) ^ 3)
    (hs : 1 ≤ s) (hγ_lo : 1 / (n : ℝ) ≤ γ) (hγ_hi : γ ≤ 1 / 10)
    (ht : t = Nat.ceil (s / ρ)) (y : Fin M → Bool) :
    let p_all_false : ℝ :=
      ((Finset.univ.filter (fun ch : Fin t → Fin M =>
          rs17AllFalsePred M t y ch = true)).card : ℝ) / (M : ℝ) ^ t
    (((Finset.univ.filter (fun j : Fin M => y j = true)).card : ℝ) ≤ ρ * (1 - γ) * (M : ℝ) →
      Real.exp (-s) * Real.exp (s * γ / 2) ≤ p_all_false ∧
      Real.exp (-s) * (1 + s * γ * Real.exp (-(s * γ))) ≤ p_all_false) ∧
    (ρ * (1 + γ) * (M : ℝ) ≤ ((Finset.univ.filter (fun j : Fin M => y j = true)).card : ℝ) →
      p_all_false ≤ Real.exp (-s) * Real.exp (-(s * γ)) ∧
      p_all_false ≤ Real.exp (-s) * (1 - s * γ * Real.exp (-(s * γ)))) := by
  subst ht
  have hmain := rs17_general_sampler_lemma hM hn hρ_pos hρ_le hs hγ_lo hγ_hi y
  have hcard : (Finset.univ.filter (fun ch : Fin (Nat.ceil (s / ρ)) → Fin M =>
        rs17AllFalsePred M (Nat.ceil (s / ρ)) y ch = true)).card =
      (Finset.univ.filter (fun S : Fin (Nat.ceil (s / ρ)) → Fin M =>
        ∀ k, y (S k) = false)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun ch _ => ?_
    simp [rs17AllFalsePred]
  simpa only [hcard] using hmain

private theorem rs17_sampler_allTrue_param {M t n : Nat} (hM : 1 ≤ M) (hn : 11 ≤ n)
    {ρ s γ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / (n : ℝ) ^ 3)
    (hs : 1 ≤ s) (hγ_lo : 1 / (n : ℝ) ≤ γ) (hγ_hi : γ ≤ 1 / 10)
    (ht : t = Nat.ceil (s / ρ)) (y : Fin M → Bool) :
    let p_all_true : ℝ :=
      ((Finset.univ.filter (fun ch : Fin t → Fin M =>
          rs17AndChildPred M t y ch = true)).card : ℝ) / (M : ℝ) ^ t
    (((Finset.univ.filter (fun j : Fin M => y j = false)).card : ℝ) ≤ ρ * (1 - γ) * (M : ℝ) →
      Real.exp (-s) * Real.exp (s * γ / 2) ≤ p_all_true ∧
      Real.exp (-s) * (1 + s * γ * Real.exp (-(s * γ))) ≤ p_all_true) ∧
    (ρ * (1 + γ) * (M : ℝ) ≤ ((Finset.univ.filter (fun j : Fin M => y j = false)).card : ℝ) →
      p_all_true ≤ Real.exp (-s) * Real.exp (-(s * γ)) ∧
      p_all_true ≤ Real.exp (-s) * (1 - s * γ * Real.exp (-(s * γ)))) := by
  subst ht
  have hmain := rs17_general_sampler_lemma_and hM hn hρ_pos hρ_le hs hγ_lo hγ_hi y
  have hcard : (Finset.univ.filter (fun ch : Fin (Nat.ceil (s / ρ)) → Fin M =>
        rs17AndChildPred M (Nat.ceil (s / ρ)) y ch = true)).card =
      (Finset.univ.filter (fun S : Fin (Nat.ceil (s / ρ)) → Fin M =>
        ∀ k, y (S k) = true)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun ch _ => ?_
    simp [rs17AndChildPred]
  simpa only [hcard] using hmain

private def StageSep (n M : Nat) (S : MonoStage n M) (eps0 ρ γ : ℝ) (isTrueTarget : Bool) : Prop :=
  if isTrueTarget then
    (∀ x ∈ rs17NBand n eps0,
      ((Finset.univ.filter (fun j : Fin M => S.evalVec x j = true)).card : ℝ) ≤
        ρ * (1 - γ) * (M : ℝ)) ∧
    (∀ x ∈ rs17YBand n eps0,
      ρ * (1 + γ) * (M : ℝ) ≤
        ((Finset.univ.filter (fun j : Fin M => S.evalVec x j = true)).card : ℝ))
  else
    (∀ x ∈ rs17NBand n eps0,
      ρ * (1 + γ) * (M : ℝ) ≤
        ((Finset.univ.filter (fun j : Fin M => S.evalVec x j = false)).card : ℝ)) ∧
    (∀ x ∈ rs17YBand n eps0,
      ((Finset.univ.filter (fun j : Fin M => S.evalVec x j = false)).card : ℝ) ≤
        ρ * (1 - γ) * (M : ℝ))

private theorem card_filter_false_eq_pointwise {α : Type*} [Fintype α] (f g : α → Bool)
    (h : ∀ a, (!(f a)) = g a) :
    (Finset.univ.filter (fun a => f a = false)).card =
      (Finset.univ.filter (fun a => g a = true)).card := by
  rw [Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha := h a
  cases hfa : f a <;> simp [hfa] at ha <;> simp [ha]

private theorem chernoff_k_condition {n A M : Nat} (hn : 11 ≤ n)
    (hA_lo : 10 * Real.log (n : ℝ) ≤ (A : ℝ))
    (hM_ge : Real.exp (10 * (A : ℝ)) ≤ (M : ℝ)) {p : ℝ}
    (hp : (1 / 2 : ℝ) * Real.exp (-(A : ℝ)) ≤ p) :
    4 * (n : ℝ) ≤ (1 / (n : ℝ) ^ 3) ^ 2 * p * (M : ℝ) / 4 := by
  have hn_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_nn : 0 ≤ p := le_trans (by positivity) hp
  have h1 : (1 / 2 : ℝ) * Real.exp (9 * (A : ℝ)) ≤ p * (M : ℝ) := by
    have hmul := mul_le_mul hp hM_ge (by positivity) hp_nn
    rw [show (1 / 2 : ℝ) * Real.exp (-(A : ℝ)) * Real.exp (10 * (A : ℝ)) =
        (1 / 2 : ℝ) * Real.exp (9 * (A : ℝ)) by rw [mul_assoc, ← Real.exp_add]; ring_nf] at hmul
    exact hmul
  have hexp9A : (n : ℝ) ^ 9 ≤ Real.exp (9 * (A : ℝ)) := by
    have h90 : 9 * Real.log (n : ℝ) ≤ 9 * (A : ℝ) := by
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [log_n_gt_two hn]
      nlinarith only [hA_lo, hlog_pos]
    have hpow : (n : ℝ) ^ 9 = Real.exp (9 * Real.log (n : ℝ)) := by
      rw [show (9 : ℝ) * Real.log (n : ℝ) = ((9 : Nat) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    exact hpow ▸ Real.exp_le_exp.mpr h90
  have h32 : 32 * (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 9 := by
    have hn2 : (32 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r]
    calc 32 * (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 7 :=
          mul_le_mul_of_nonneg_right hn2 (by positivity)
      _ = (n : ℝ) ^ 9 := by ring
  have hpm : 16 * (n : ℝ) ^ 7 ≤ p * (M : ℝ) := by linarith only [h1, h32.trans hexp9A]
  have hid : (1 / (n : ℝ) ^ 3) ^ 2 * p * (M : ℝ) / 4 = (p * (M : ℝ)) / (4 * (n : ℝ) ^ 6) := by
    ring
  rw [hid, le_div_iff₀ (by positivity)]
  linarith only [hpm, (show (4 * (n : ℝ)) * (4 * (n : ℝ) ^ 6) = 16 * (n : ℝ) ^ 7 by ring)]

private theorem rs17_ge3_stage1_exists {n A M : Nat} (hn : 11 ≤ n)
    {eps0 : ℝ} (heps_pos : 0 < eps0) (hA_lo : 10 * Real.log (n : ℝ) ≤ (A : ℝ))
    (hM_ge : Real.exp (10 * (A : ℝ)) ≤ (M : ℝ))
    (hAγ_lo : 2 / (n : ℝ) ≤ (A : ℝ) * (eps0 / Real.sqrt (n : ℝ)))
    (hAγ_hi : (A : ℝ) * (eps0 / Real.sqrt (n : ℝ)) ≤ 1 / 8)
    (h2γ0 : 2 * (eps0 / Real.sqrt (n : ℝ)) ≤ 1) :
    ∃ S : MonoStage n M, S.numGates = M ∧ S.maxDepth ≤ 1 ∧
      StageSep n M S eps0 (stageRho A 1) (gammaSeq A n eps0 1) (decide (1 % 2 = 1)) := by
  have hn1 : 1 ≤ n := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hM_ge
  let γ₀ : ℝ := eps0 / Real.sqrt (n : ℝ); let x₀ : ℝ := (A : ℝ) * γ₀
  have hx0_nn : 0 ≤ x₀ := le_trans (by positivity) hAγ_lo
  have h2x0_nn : 0 ≤ 2 * x₀ := by linarith only [hx0_nn]
  have hγ₀_pos : 0 < γ₀ := by dsimp [γ₀]; positivity
  let pA : ℝ := stageRho A 1 * (1 - x₀); let pB : ℝ := stageRho A 1 * (1 + x₀)
  have hρ_nn : 0 ≤ stageRho A 1 := by dsimp [stageRho]; positivity
  have hpA_pos : (1 / 2 : ℝ) * Real.exp (-(A : ℝ)) ≤ pA := by
    have h1 := mul_le_mul (stageRho_bounds (i := 1) hn hA_lo).1
      (by linarith only [hAγ_hi] : (7 / 8 : ℝ) ≤ 1 - x₀) (by norm_num) hρ_nn
    dsimp only [pA]; linarith only [h1, Real.exp_pos (-(A : ℝ))]
  have hpA_le_pB : pA ≤ pB := by
    dsimp only [pA, pB]; exact mul_le_mul_of_nonneg_left (by linarith only [hx0_nn]) hρ_nn
  have hKA := chernoff_k_condition hn hA_lo hM_ge hpA_pos
  have hKB := hKA.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpA_le_pB (by positivity)) hM_pos.le) (by norm_num))
  have hfc : (Fintype.card (Fin A → Fin n) : ℝ) = (n : ℝ) ^ A := by
    rw [Fintype.card_fun]; simp only [Fintype.card_fin]; push_cast; rfl
  have hfe : ∀ x, Finset.univ.filter (fun τ : Fin A → Fin n => rs17AndGatePred n A x τ = true) =
      Finset.univ.filter (fun τ : Fin A → Fin n => ∀ k : Fin A, x (τ k) = true) := fun x => by
    ext τ; simp [rs17AndGatePred]
  have hρ1 : (2 : ℝ)⁻¹ ^ A = stageRho A 1 := by simp [stageRho, inv_pow]
  have hA_dens : ∀ x ∈ rs17NBand n eps0,
      ((Finset.univ.filter (fun τ : Fin A → Fin n => rs17AndGatePred n A x τ = true)).card : ℝ) /
        (Fintype.card (Fin A → Fin n) : ℝ) ≤ pA := by
    intro x hx; rw [hfc, hfe]
    have h1 := rs17_initAndLayer_N_prob hn1 (γ₀ := γ₀) rfl h2γ0 (M_exp := 2 * x₀)
      (by dsimp only [x₀]; ring_nf; exact le_refl _) x hx
    have hsub := exp_neg_le_one_sub_half h2x0_nn (by dsimp only [x₀]; linarith only [hAγ_hi])
    rw [show (2 * x₀) / 2 = x₀ by ring] at hsub
    exact h1.trans (by rw [hρ1]; exact mul_le_mul_of_nonneg_left hsub hρ_nn)
  have hB_dens : ∀ x ∈ rs17YBand n eps0,
      pB ≤ ((Finset.univ.filter (fun τ : Fin A → Fin n => rs17AndGatePred n A x τ = true)).card : ℝ) /
        (Fintype.card (Fin A → Fin n) : ℝ) := by
    intro x hx; rw [hfc, hfe]
    have h1 := rs17_initAndLayer_Y_prob hn1 hγ₀_pos rfl h2γ0 (M_exp := x₀)
      (by dsimp only [x₀]; exact le_refl _) x hx
    refine le_trans ?_ h1
    rw [hρ1]; exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp x₀]) hρ_nn
  have _ : Nonempty (Fin A → Fin n) := ⟨fun _ => ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩⟩
  have hn_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ1 : (1 / (n : ℝ) ^ 3 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith only [hn_r])
  obtain ⟨T, hT_N, hT_Y⟩ := chernoff_upper_lower_stage (rs17NBand n eps0) (rs17YBand n eps0)
    (rs17Bands_props hn1 heps_pos).1 (rs17AndGatePred n A) (pA := pA) (pB := pB)
    (δ := 1 / (n : ℝ) ^ 3) (K := 4 * (n : ℝ)) (le_trans (by positivity) hpA_pos)
    ((le_trans (by positivity) hpA_pos).trans hpA_le_pB) (by positivity) hδ1
    hA_dens hB_dens hKA hKB (lt_one_of_two_pow_exp_mul hn1 (by norm_num))
  have hgap : (7 / 16 : ℝ) * x₀ ^ 2 ≤ x₀ - x₀ * Real.exp (-2 * x₀) := by
    have hsub := exp_neg_le_one_sub_half h2x0_nn (by dsimp only [x₀]; linarith only [hAγ_hi])
    rw [show (2 * x₀) / 2 = x₀ by ring, show -(2 * x₀) = -2 * x₀ by ring] at hsub
    have hmul : x₀ * Real.exp (-2 * x₀) ≤ x₀ - x₀ ^ 2 := by
      calc x₀ * Real.exp (-2 * x₀) ≤ x₀ * (1 - x₀) := mul_le_mul_of_nonneg_left hsub hx0_nn
        _ = x₀ - x₀ ^ 2 := by ring
    linarith only [hmul, sq_nonneg x₀]
  obtain ⟨habU, habL⟩ := rs17_delta_absorb hn hAγ_lo hx0_nn (by dsimp only [x₀]; linarith only [hAγ_hi]) hgap
  have hγ1_eq : gammaSeq A n eps0 1 = x₀ * Real.exp (-2 * x₀) := by dsimp [gammaSeq, x₀, γ₀]; ring_nf
  let S := MonoStage.initAndLayer n M A T
  obtain ⟨hnum, hdep, hev⟩ := MonoStage.initAndLayer_spec n M A T
  have hpt : ∀ x j, S.evalVec x j = rs17AndGatePred n A x (T j) := fun x j => by
    simp [S, rs17AndGatePred, hev x j]
  refine ⟨S, hnum, hdep, ?_⟩
  simp only [StageSep]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [card_filter_eq_of_pointwise _ _ (hpt x)]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habU hρ_nn) hM_pos.le
    rw [← hγ1_eq] at hmul
    have hid : (1 + 1 / (n : ℝ) ^ 3) * pA * (M : ℝ) =
        stageRho A 1 * ((1 - x₀) * (1 + 1 / (n : ℝ) ^ 3)) * (M : ℝ) := by dsimp only [pA]; ring
    exact (hT_N x hx).le.trans (hid ▸ hmul)
  · rw [card_filter_eq_of_pointwise _ _ (hpt x)]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habL hρ_nn) hM_pos.le
    rw [← hγ1_eq] at hmul
    have hid : (1 - 1 / (n : ℝ) ^ 3) * pB * (M : ℝ) =
        stageRho A 1 * ((1 + x₀) * (1 - 1 / (n : ℝ) ^ 3)) * (M : ℝ) := by dsimp only [pB]; ring
    exact (hid ▸ hmul).trans (hT_Y x hx).le

private theorem rs17_step_chernoff_apply {n A M : Nat} {α : Type*} [Fintype α] [Nonempty α]
    (hn : 11 ≤ n) (hM : 1 ≤ M) (A_set B_set : Finset (Cube n)) (hdisj : Disjoint A_set B_set)
    (pred : Cube n → α → Bool) {γ : ℝ}
    (hA_lo : 10 * Real.log (n : ℝ) ≤ (A : ℝ)) (hM_ge : Real.exp (10 * (A : ℝ)) ≤ (M : ℝ))
    (hAγ_lo : 2 / (n : ℝ) ≤ (A : ℝ) * γ) (hAγ_hi : (A : ℝ) * γ ≤ 1 / 8)
    (hA_dens : ∀ w ∈ A_set,
      ((Finset.univ.filter (fun a : α => pred w a = true)).card : ℝ) / (Fintype.card α : ℝ) ≤
        Real.exp (-(A : ℝ)) * (1 - (A : ℝ) * γ * Real.exp (-((A : ℝ) * γ))))
    (hB_dens : ∀ w ∈ B_set,
      Real.exp (-(A : ℝ)) * (1 + (A : ℝ) * γ * Real.exp (-((A : ℝ) * γ))) ≤
        ((Finset.univ.filter (fun a : α => pred w a = true)).card : ℝ) / (Fintype.card α : ℝ)) :
    ∃ ch : Fin M → α,
      (∀ w ∈ A_set, ((Finset.univ.filter (fun j' : Fin M => pred w (ch j') = true)).card : ℝ) ≤
        Real.exp (-(A : ℝ)) * (1 - (A : ℝ) * γ * Real.exp (-2 * (A : ℝ) * γ)) * (M : ℝ)) ∧
      (∀ w ∈ B_set,
        Real.exp (-(A : ℝ)) * (1 + (A : ℝ) * γ * Real.exp (-2 * (A : ℝ) * γ)) * (M : ℝ) ≤
          ((Finset.univ.filter (fun j' : Fin M => pred w (ch j') = true)).card : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let x := (A : ℝ) * γ
  have hx_nn : 0 ≤ x := le_trans (by positivity) hAγ_lo
  let y₁ := x * Real.exp (-x)
  have hy1_nn : 0 ≤ y₁ := by dsimp only [y₁]; positivity
  have hy1_le_18 : y₁ ≤ 1 / 8 :=
    (mul_le_of_le_one_right hx_nn (Real.exp_le_one_iff.mpr (by linarith only [hx_nn]))).trans hAγ_hi
  let pA := Real.exp (-(A : ℝ)) * (1 - y₁)
  let pB := Real.exp (-(A : ℝ)) * (1 + y₁)
  have heA_pos : (0 : ℝ) < Real.exp (-(A : ℝ)) := Real.exp_pos (-(A : ℝ))
  have hpA_pos : (1 / 2 : ℝ) * Real.exp (-(A : ℝ)) ≤ pA := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith only [hy1_le_18] : (7 / 8 : ℝ) ≤ 1 - y₁) heA_pos.le
    dsimp only [pA]; linarith only [h1, heA_pos]
  have hpA_le_pB : pA ≤ pB := mul_le_mul_of_nonneg_left (by linarith only [hy1_nn]) heA_pos.le
  have hKA := chernoff_k_condition hn hA_lo hM_ge hpA_pos
  have hKB := hKA.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpA_le_pB (by positivity)) hM_pos.le) (by norm_num))
  have hn_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ1 : (1 / (n : ℝ) ^ 3 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith only [hn_r])
  obtain ⟨ch, hch_A, hch_B⟩ := chernoff_upper_lower_stage A_set B_set hdisj pred
    (pA := pA) (pB := pB) (δ := 1 / (n : ℝ) ^ 3) (K := 4 * (n : ℝ))
    (le_trans (by positivity) hpA_pos) ((le_trans (by positivity) hpA_pos).trans hpA_le_pB)
    (by positivity) hδ1 hA_dens hB_dens hKA hKB (lt_one_of_two_pow_exp_mul hn1 (by norm_num))
  have hgap : (7 / 16 : ℝ) * x ^ 2 ≤ y₁ - x * Real.exp (-2 * x) := by
    have hdiff : y₁ - x * Real.exp (-2 * x) = (x * Real.exp (-x)) * (1 - Real.exp (-x)) := by
      dsimp only [y₁]; rw [show -2 * x = -x + -x by ring, Real.exp_add]; ring
    have h78 : (7 / 8 : ℝ) ≤ 1 - x := by dsimp only [x]; linarith only [hAγ_hi]
    have h1x : 1 - x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
    have hA_bd : (7 / 8 : ℝ) * x ≤ x * Real.exp (-x) :=
      (mul_le_mul_of_nonneg_right (h78.trans h1x) hx_nn).trans_eq (by ring)
    have hB_bd : x / 2 ≤ 1 - Real.exp (-x) := by
      linarith only [exp_neg_le_one_sub_half hx_nn (by dsimp only [x]; linarith only [hAγ_hi])]
    linarith only [hdiff, mul_le_mul hA_bd hB_bd (by positivity) (by positivity)]
  obtain ⟨habU, habL⟩ := rs17_delta_absorb hn hAγ_lo hy1_nn (by linarith only [hy1_le_18]) hgap
  refine ⟨ch, fun w hw => ?_, fun w hw => ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habU heA_pos.le) hM_pos.le
    have hid : (1 + 1 / (n : ℝ) ^ 3) * pA * (M : ℝ) =
        Real.exp (-(A : ℝ)) * ((1 - y₁) * (1 + 1 / (n : ℝ) ^ 3)) * (M : ℝ) := by dsimp only [pA]; ring
    rw [← hid] at hmul
    exact (hch_A w hw).le.trans (by simpa only [x, show -2 * (A : ℝ) * γ = -2 * ((A : ℝ) * γ) by ring] using hmul)
  · have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habL heA_pos.le) hM_pos.le
    have hid : (1 - 1 / (n : ℝ) ^ 3) * pB * (M : ℝ) =
        Real.exp (-(A : ℝ)) * ((1 + y₁) * (1 - 1 / (n : ℝ) ^ 3)) * (M : ℝ) := by dsimp only [pB]; ring
    rw [← hid] at hmul
    have hmul' : Real.exp (-(A : ℝ)) * (1 + (A : ℝ) * γ * Real.exp (-2 * (A : ℝ) * γ)) * (M : ℝ) ≤
        (1 - 1 / (n : ℝ) ^ 3) * pB * (M : ℝ) := by
      simpa only [x, show -2 * (A : ℝ) * γ = -2 * ((A : ℝ) * γ) by ring] using hmul
    exact hmul'.trans (hch_B w hw).le

private theorem rs17_ge3_step_exists {n A M t i : Nat} (hn : 11 ≤ n) (hM : 1 ≤ M)
    (_hi : 1 ≤ i) {eps0 : ℝ} (heps_pos : 0 < eps0)
    (hA_lo : 10 * Real.log (n : ℝ) ≤ (A : ℝ))
    (hM_ge : Real.exp (10 * (A : ℝ)) ≤ (M : ℝ))
    (hγ_lo : 1 / (n : ℝ) ≤ gammaSeq A n eps0 i)
    (hγ_hi : gammaSeq A n eps0 i ≤ 1 / 10)
    (hAγ_lo : 2 / (n : ℝ) ≤ (A : ℝ) * gammaSeq A n eps0 i)
    (hAγ_hi : (A : ℝ) * gammaSeq A n eps0 i ≤ 1 / 8)
    (ht : t = Nat.ceil ((A : ℝ) / stageRho A i))
    (S : MonoStage n M)
    (hS : StageSep n M S eps0 (stageRho A i) (gammaSeq A n eps0 i) (decide (i % 2 = 1))) :
    ∃ S' : MonoStage n M,
      S'.numGates = S.numGates + M ∧
      S'.maxDepth ≤ S.maxDepth + 1 ∧
      StageSep n M S' eps0 (stageRho A (i + 1)) (gammaSeq A n eps0 (i + 1))
        (decide ((i + 1) % 2 = 1)) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨_, hρ_le⟩ := stageRho_bounds (i := i) hn hA_lo
  have hρ_pos : 0 < stageRho A i := by dsimp [stageRho]; positivity
  have hA21 : 21 ≤ A := a_ge21_of_log hn hA_lo
  have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
  have hρ_next : stageRho A (i + 1) = Real.exp (-(A : ℝ)) := by
    rw [stageRho, ite_eq_right_iff]; exact fun h => absurd h (by omega)
  have hγ_next : gammaSeq A n eps0 (i + 1) =
      (A : ℝ) * gammaSeq A n eps0 i * Real.exp (-2 * (A : ℝ) * gammaSeq A n eps0 i) := rfl
  have _ : Nonempty (Fin t → Fin M) := ⟨fun _ => ⟨0, hM⟩⟩
  have hfc : (Fintype.card (Fin t → Fin M) : ℝ) = (M : ℝ) ^ t := by
    rw [Fintype.card_fun]; simp only [Fintype.card_fin]; push_cast; rfl
  by_cases hodd : i % 2 = 1
  · have hdt : decide (i % 2 = 1) = true := decide_eq_true hodd
    have hdf : decide ((i + 1) % 2 = 1) = false := decide_eq_false (by omega)
    rw [hdt] at hS; simp only [StageSep, ↓reduceIte] at hS
    obtain ⟨ch, hY, hN⟩ := rs17_step_chernoff_apply hn hM (rs17YBand n eps0) (rs17NBand n eps0)
      (rs17Bands_props hn1 heps_pos).1.symm (fun w u => rs17AllFalsePred M t (S.evalVec w) u)
      hA_lo hM_ge hAγ_lo hAγ_hi
      (fun w hw => hfc ▸ (rs17_sampler_allFalse_param hM hn hρ_pos hρ_le hA_ge1 hγ_lo hγ_hi ht (S.evalVec w)).2
        (hS.2 w hw) |>.2)
      (fun w hw => hfc ▸ (rs17_sampler_allFalse_param hM hn hρ_pos hρ_le hA_ge1 hγ_lo hγ_hi ht (S.evalVec w)).1
        (hS.1 w hw) |>.2)
    let S' := S.appendLayer true ch
    obtain ⟨hnum, hdep, hev⟩ := S.appendLayer_spec true ch
    have hpt : ∀ w j', (!(S'.evalVec w j')) = rs17AllFalsePred M t (S.evalVec w) (ch j') := by
      intro w j'; have he := hev w j'; simp only [↓reduceIte] at he
      simp only [S', he, rs17AllFalsePred]; rw [Bool.eq_iff_iff]; simp
    refine ⟨S', hnum, hdep, ?_⟩
    rw [hdf, hρ_next, hγ_next]; simp only [StageSep, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun w hw => card_filter_false_eq_pointwise _ _ (hpt w) ▸ hN w hw,
      fun w hw => card_filter_false_eq_pointwise _ _ (hpt w) ▸ hY w hw⟩
  · have hdf : decide (i % 2 = 1) = false := decide_eq_false hodd
    have hdt : decide ((i + 1) % 2 = 1) = true := decide_eq_true (by omega)
    rw [hdf] at hS; simp only [StageSep, Bool.false_eq_true, ↓reduceIte] at hS
    obtain ⟨ch, hN, hY⟩ := rs17_step_chernoff_apply hn hM (rs17NBand n eps0) (rs17YBand n eps0)
      (rs17Bands_props hn1 heps_pos).1 (fun w u => rs17AndChildPred M t (S.evalVec w) u)
      hA_lo hM_ge hAγ_lo hAγ_hi
      (fun w hw => hfc ▸ (rs17_sampler_allTrue_param hM hn hρ_pos hρ_le hA_ge1 hγ_lo hγ_hi ht (S.evalVec w)).2
        (hS.1 w hw) |>.2)
      (fun w hw => hfc ▸ (rs17_sampler_allTrue_param hM hn hρ_pos hρ_le hA_ge1 hγ_lo hγ_hi ht (S.evalVec w)).1
        (hS.2 w hw) |>.2)
    let S' := S.appendLayer false ch
    obtain ⟨hnum, hdep, hev⟩ := S.appendLayer_spec false ch
    have hpt : ∀ w j', S'.evalVec w j' = rs17AndChildPred M t (S.evalVec w) (ch j') := by
      intro w j'; have he := hev w j'; simp only [Bool.false_eq_true, ↓reduceIte] at he; simp [S', he, rs17AndChildPred]
    refine ⟨S', hnum, hdep, ?_⟩
    rw [hdt, hρ_next, hγ_next]; simp only [StageSep, ↓reduceIte]
    exact ⟨fun w hw => card_filter_eq_of_pointwise _ _ (hpt w) ▸ hN w hw,
      fun w hw => card_filter_eq_of_pointwise _ _ (hpt w) ▸ hY w hw⟩

private theorem rs17_stage_chain_exists {n A M m : Nat} (hn : 11 ≤ n) (hM : 1 ≤ M) (hm : 1 ≤ m)
    {eps0 : ℝ} (heps_pos : 0 < eps0) (heps_hi : eps0 ≤ 1 / 8)
    (heps_n : 1 ≤ eps0 ^ 2 * ((n : ℝ) + 1))
    (hA_lo : 10 * Real.log (n : ℝ) ≤ (A : ℝ))
    (hA_pow_lo : Real.sqrt (n : ℝ) / 2 ≤ (A : ℝ) ^ (m + 1))
    (hA_pow_hi : (A : ℝ) ^ (m + 1) ≤ Real.sqrt (n : ℝ))
    (hM_ge : Real.exp (10 * (A : ℝ)) ≤ (M : ℝ)) :
    ∀ i, 1 ≤ i → i ≤ m →
      ∃ S : MonoStage n M, S.numGates = i * M ∧ S.maxDepth ≤ i ∧
        StageSep n M S eps0 (stageRho A i) (gammaSeq A n eps0 i) (decide (i % 2 = 1)) := by
  obtain ⟨hup, _, hmid, hstep_lo, _⟩ := gammaSeq_bounds hn hm heps_pos heps_hi heps_n hA_lo hA_pow_lo hA_pow_hi
  have h2γ0 : 2 * (eps0 / Real.sqrt (n : ℝ)) ≤ 1 := by
    have hn_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : (3 : ℝ) < Real.sqrt (n : ℝ) := Real.lt_sqrt_of_sq_lt (by linarith only [hn_r])
    rw [show 2 * (eps0 / Real.sqrt (n : ℝ)) = (2 * eps0) / Real.sqrt (n : ℝ) by ring, div_le_one (by positivity)]
    linarith only [heps_hi, hsq]
  intro i hi1 him
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0
      simpa using rs17_ge3_stage1_exists hn heps_pos hA_lo hM_ge
        (hstep_lo 0 hm) ((hup 0 (Nat.zero_le m)).trans heps_hi) h2γ0
    · obtain ⟨S, hnum, hdep, hS⟩ := ih (by omega) (by omega)
      have hmid_i := hmid i (by omega) (by omega)
      obtain ⟨S', hnum', hdep', hS'⟩ := rs17_ge3_step_exists hn hM (by omega) heps_pos hA_lo hM_ge
        hmid_i.1 hmid_i.2 (hstep_lo i (by omega)) ((hup i (by omega)).trans heps_hi) rfl S hS
      exact ⟨S', by rw [hnum', hnum, Nat.succ_mul], hdep'.trans (Nat.add_le_add_right hdep 1), hS'⟩

private theorem topGate_eval_eq_isOr {n M t : Nat} (S : MonoStage n M) (isOr : Bool)
    (ch : Fin t → Fin M) (x : Cube n) :
    ((S.topGate isOr ch).eval x = isOr) ↔ ∃ k : Fin t, decide (S.evalVec x (ch k) = isOr) = true := by
  have hsp := (S.topGate_spec isOr ch).2.2 x
  cases isOr <;> rw [hsp]
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_forall, Bool.not_eq_true, decide_eq_true_eq]
  · simp only [↓reduceIte, decide_eq_true_eq]

private theorem topGate_eval_eq_not_isOr {n M t : Nat} (S : MonoStage n M) (isOr : Bool)
    (ch : Fin t → Fin M) (x : Cube n) :
    ((S.topGate isOr ch).eval x = !isOr) ↔ ∀ k : Fin t, decide (S.evalVec x (ch k) = isOr) = false := by
  have hsp := (S.topGate_spec isOr ch).2.2 x
  cases isOr <;> rw [hsp]
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, decide_eq_true_eq,
      decide_eq_false_iff_not, Bool.not_eq_false]
  · simp only [↓reduceIte, Bool.not_true, decide_eq_false_iff_not, not_exists, Bool.not_eq_true]

private theorem rs17_top_pair_bound {n M' t2 : Nat} (hn : 1 ≤ n) (hM' : 1 ≤ M') (ht2 : 1 ≤ t2)
    (isOr : Bool) (S' : MonoStage n M') {eps0 s γ : ℝ}
    (heps_pos : 0 < eps0) (heps_hi : eps0 ≤ 1 / 8)
    (hsγ_lo : 6 * Real.log (1 / eps0) ≤ s * γ)
    (ht2_lo : Real.exp s ≤ (t2 : ℝ)) (ht2_hi : (t2 : ℝ) ≤ 2 * Real.exp s)
    (hA : ∀ x ∈ (if isOr then rs17NBand n eps0 else rs17YBand n eps0),
      ((Finset.univ.filter (fun j : Fin M' => S'.evalVec x j = isOr)).card : ℝ) ≤
        (3 / 2 : ℝ) * (Real.exp (-s) * Real.exp (-(s * γ))) * (M' : ℝ))
    (hB : ∀ x ∈ (if isOr then rs17YBand n eps0 else rs17NBand n eps0),
      (1 / 2 : ℝ) * (Real.exp (-s) * Real.exp (s * γ / 2)) * (M' : ℝ) ≤
        ((Finset.univ.filter (fun j : Fin M' => S'.evalVec x j = isOr)).card : ℝ)) :
    ∃ ch2 : Fin t2 → Fin M',
      (((rs17NBand n eps0).filter (fun x => (S'.topGate isOr ch2).eval x = true)).card : ℝ) +
      (((rs17YBand n eps0).filter (fun x => (S'.topGate isOr ch2).eval x = false)).card : ℝ) ≤
        (4 * eps0 ^ 2 + Real.exp (-(1 / (2 * eps0 ^ 2)))) * (2 ^ n : ℝ) := by
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'
  let p0 : ℝ := Real.exp (-s) * Real.exp (-(s * γ))
  let p1 : ℝ := Real.exp (-s) * Real.exp (s * γ / 2)
  let η : ℝ := 4 * eps0 ^ 2 + Real.exp (-(1 / (2 * eps0 ^ 2)))
  have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
  have h1_eps_ge8 : 8 ≤ 1 / eps0 := by rw [le_div_iff₀ heps_pos]; linarith only [heps_hi]
  have hA_prob : ∀ x ∈ (if isOr then rs17NBand n eps0 else rs17YBand n eps0),
      ((Finset.univ.filter (fun ch : Fin t2 → Fin M' => (S'.topGate isOr ch).eval x = isOr)).card : ℝ) ≤
        η * (M' : ℝ) ^ t2 := by
    intro x hx
    let P : Fin M' → Bool := fun j => decide (S'.evalVec x j = isOr)
    have hcard_eq : (Finset.univ.filter (fun ch : Fin t2 → Fin M' => (S'.topGate isOr ch).eval x = isOr)).card =
        (Finset.univ.filter (fun ch : Fin t2 → Fin M' => ∃ k : Fin t2, P (ch k) = true)).card := by
      classical
      rw [Finset.card_filter, Finset.card_filter]
      exact Finset.sum_congr rfl fun ch _ => by simp only [topGate_eval_eq_isOr S' isOr ch x, P]
    rw [hcard_eq]
    have hP_cnt : ((Finset.univ.filter (fun j : Fin M' => P j = true)).card : ℝ) ≤ (3 / 2 : ℝ) * p0 * (M' : ℝ) := by
      have hfeq : Finset.univ.filter (fun j : Fin M' => P j = true) =
          Finset.univ.filter (fun j : Fin M' => S'.evalVec x j = isOr) := by ext j; simp [P]
      exact hfeq ▸ hA x hx
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP_cnt (Nat.cast_nonneg t2)) (by positivity : 0 ≤ (M' : ℝ) ^ (t2 - 1))
    have hpow_M : (M' : ℝ) * (M' : ℝ) ^ (t2 - 1) = (M' : ℝ) ^ t2 := by rw [← pow_succ', Nat.sub_add_cancel ht2]
    have hexp_sg : Real.exp (-(s * γ)) ≤ eps0 ^ 6 := by
      have h2 : Real.exp (-(6 * Real.log (1 / eps0))) = eps0 ^ 6 := by
        rw [show -(6 * Real.log (1 / eps0)) = ((6 : Nat) : ℝ) * Real.log eps0 by
          rw [one_div, Real.log_inv]; ring, Real.exp_nat_mul, Real.exp_log heps_pos]
      exact (Real.exp_le_exp.mpr (by linarith only [hsγ_lo])).trans_eq h2
    have ht_p0 : (t2 : ℝ) * Real.exp (-s) ≤ 2 := by
      have h1 := mul_le_mul_of_nonneg_right ht2_hi (Real.exp_pos (-s)).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
    have hcoeff : (t2 : ℝ) * ((3 / 2 : ℝ) * p0) ≤ 3 * eps0 ^ 6 := by
      calc (t2 : ℝ) * ((3 / 2 : ℝ) * p0) = ((t2 : ℝ) * Real.exp (-s)) * ((3 / 2 : ℝ) * Real.exp (-(s * γ))) := by
            dsimp only [p0]; ring
        _ ≤ 2 * ((3 / 2 : ℝ) * eps0 ^ 6) :=
            mul_le_mul ht_p0 (mul_le_mul_of_nonneg_left hexp_sg (by norm_num)) (by positivity) (by positivity)
        _ = 3 * eps0 ^ 6 := by ring
    have heps6_le : 3 * eps0 ^ 6 ≤ η := by
      have h6 : eps0 ^ 6 ≤ eps0 ^ 2 := (show eps0 ^ 6 = eps0 ^ 2 * eps0 ^ 4 by ring) ▸
        mul_le_of_le_one_right (sq_nonneg eps0) (pow_le_one₀ heps_pos.le (by linarith only [heps_hi]))
      dsimp only [η]; linarith only [mul_le_mul_of_nonneg_left h6 (by norm_num : (0 : ℝ) ≤ 3),
        Real.exp_pos (-(1 / (2 * eps0 ^ 2))), sq_nonneg eps0]
    calc ((Finset.univ.filter (fun ch : Fin t2 → Fin M' => ∃ k : Fin t2, P (ch k) = true)).card : ℝ)
        ≤ (t2 : ℝ) * ((Finset.univ.filter (fun j : Fin M' => P j = true)).card : ℝ) * (M' : ℝ) ^ (t2 - 1) :=
          card_exists_true_top_le ht2 P
      _ ≤ ((t2 : ℝ) * ((3 / 2 : ℝ) * p0)) * ((M' : ℝ) * (M' : ℝ) ^ (t2 - 1)) := by linarith only [hmul]
      _ ≤ (3 * eps0 ^ 6) * (M' : ℝ) ^ t2 := by
          rw [hpow_M]; exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ ≤ η * (M' : ℝ) ^ t2 := mul_le_mul_of_nonneg_right heps6_le (by positivity)
  have hB_prob : ∀ x ∈ (if isOr then rs17YBand n eps0 else rs17NBand n eps0),
      ((Finset.univ.filter (fun ch : Fin t2 → Fin M' => (S'.topGate isOr ch).eval x = !isOr)).card : ℝ) ≤
        η * (M' : ℝ) ^ t2 := by
    intro x hx
    let Q : Fin M' → Bool := fun j => decide (S'.evalVec x j = isOr)
    have hcard_eq : (Finset.univ.filter (fun ch : Fin t2 → Fin M' => (S'.topGate isOr ch).eval x = !isOr)).card =
        (Finset.univ.filter (fun ch : Fin t2 → Fin M' => ∀ k : Fin t2, Q (ch k) = false)).card := by
      classical
      rw [Finset.card_filter, Finset.card_filter]
      exact Finset.sum_congr rfl fun ch _ => by simp only [topGate_eval_eq_not_isOr S' isOr ch x, Q]
    rw [hcard_eq, card_all_false_eq_pow]
    have hQ_false : ((Finset.univ.filter (fun j : Fin M' => Q j = false)).card : ℝ) ≤
        (1 - (1 / 2 : ℝ) * p1) * (M' : ℝ) := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin M'))) (p := fun j => Q j = true)
      have hnot : Finset.univ.filter (fun j : Fin M' => ¬ Q j = true) =
          Finset.univ.filter (fun j : Fin M' => Q j = false) := by ext j; simp [Bool.not_eq_true]
      rw [hnot, Finset.card_univ, Fintype.card_fin] at h1
      have hsum : ((Finset.univ.filter (fun j : Fin M' => Q j = true)).card : ℝ) +
          ((Finset.univ.filter (fun j : Fin M' => Q j = false)).card : ℝ) = (M' : ℝ) := by exact_mod_cast h1
      have hfeq : Finset.univ.filter (fun j : Fin M' => Q j = true) =
          Finset.univ.filter (fun j : Fin M' => S'.evalVec x j = isOr) := by ext j; simp [Q]
      have hge := hB x hx; rw [← hfeq] at hge; linarith only [hge, hsum]
    have hbase : ((Finset.univ.filter (fun j : Fin M' => Q j = false)).card : ℝ) ≤
        Real.exp (-((1 / 2 : ℝ) * p1)) * (M' : ℝ) :=
      hQ_false.trans (mul_le_mul_of_nonneg_right
        (by linarith only [Real.add_one_le_exp (-((1 / 2 : ℝ) * p1))]) hM'_pos.le)
    have hpow_le : ((Finset.univ.filter (fun j : Fin M' => Q j = false)).card : ℝ) ^ t2 ≤
        Real.exp (-((1 / 2 : ℝ) * p1) * (t2 : ℝ)) * (M' : ℝ) ^ t2 := by
      calc ((Finset.univ.filter (fun j : Fin M' => Q j = false)).card : ℝ) ^ t2
          ≤ (Real.exp (-((1 / 2 : ℝ) * p1)) * (M' : ℝ)) ^ t2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase t2
        _ = (Real.exp (-((1 / 2 : ℝ) * p1))) ^ t2 * (M' : ℝ) ^ t2 := mul_pow _ _ t2
        _ = Real.exp (-((1 / 2 : ℝ) * p1) * (t2 : ℝ)) * (M' : ℝ) ^ t2 := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp_sg : (1 / eps0) ^ 3 ≤ Real.exp (s * γ / 2) := by
      have hpow : (1 / eps0) ^ 3 = Real.exp (3 * Real.log (1 / eps0)) := by
        rw [show (3 : ℝ) * Real.log (1 / eps0) = ((3 : Nat) : ℝ) * Real.log (1 / eps0) by norm_num,
          Real.exp_nat_mul, Real.exp_log (by positivity)]
      exact hpow ▸ Real.exp_le_exp.mpr (by linarith only [hsγ_lo])
    have hprod_ge : 1 / (2 * eps0 ^ 2) ≤ (1 / 2 : ℝ) * p1 * (t2 : ℝ) := by
      have ht_exp : 1 ≤ Real.exp (-s) * (t2 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left ht2_lo (Real.exp_pos (-s)).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
      have h3_ge : 1 / eps0 ^ 2 ≤ (1 / eps0) ^ 3 :=
        (show 1 / eps0 ^ 2 = (1 / eps0) ^ 2 by ring) ▸ pow_le_pow_right₀ (by linarith only [h1_eps_ge8]) (by decide)
      calc 1 / (2 * eps0 ^ 2) = (1 / 2 : ℝ) * (1 / eps0 ^ 2) * 1 := by ring
        _ ≤ (1 / 2 : ℝ) * Real.exp (s * γ / 2) * (Real.exp (-s) * (t2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (h3_ge.trans hexp_sg) (by norm_num))
              ht_exp (by norm_num) (by positivity)
        _ = (1 / 2 : ℝ) * p1 * (t2 : ℝ) := by dsimp only [p1]; ring
    have hexp_le_η : Real.exp (-((1 / 2 : ℝ) * p1) * (t2 : ℝ)) ≤ η := by
      have h1 := Real.exp_le_exp.mpr
        (by linarith only [hprod_ge] : -((1 / 2 : ℝ) * p1) * (t2 : ℝ) ≤ -(1 / (2 * eps0 ^ 2)))
      dsimp only [η]; linarith only [h1, sq_nonneg eps0]
    exact hpow_le.trans (mul_le_mul_of_nonneg_right hexp_le_η (by positivity))
  have hdisj := (rs17Bands_props hn heps_pos).1
  cases isOr
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hA_prob hB_prob
    exact exists_children_bounded_err hM' (rs17NBand n eps0) (rs17YBand n eps0) hdisj S' false hη_nn hB_prob hA_prob
  · simp only [↓reduceIte, Bool.not_true] at hA_prob hB_prob
    exact exists_children_bounded_err hM' (rs17NBand n eps0) (rs17YBand n eps0) hdisj S' true hη_nn hA_prob hB_prob

private theorem rs17_top_two_layers {n M t1 M' t2 m : Nat}
    (hn : 11 ≤ n) (hM : 1 ≤ M) (_hm : 1 ≤ m) (hM' : 1 ≤ M')
    {eps0 ρ γ s : ℝ} (heps_pos : 0 < eps0) (heps_hi : eps0 ≤ 1 / 8)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / (n : ℝ) ^ 3)
    (hγ_lo : 1 / (n : ℝ) ≤ γ) (hγ_hi : γ ≤ 1 / 10)
    (hs_ge1 : 1 ≤ s) (hsγ_lo : 6 * Real.log (1 / eps0) ≤ s * γ)
    (ht1 : t1 = Nat.ceil (s / ρ))
    (ht2_lo : Real.exp s ≤ (t2 : ℝ)) (ht2_hi : (t2 : ℝ) ≤ 2 * Real.exp s) (ht2 : 1 ≤ t2)
    (hKM' : 4 * (n : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * (Real.exp (-s) * Real.exp (-(s * γ))) * (M' : ℝ) / 4)
    (S : MonoStage n M) (hS : StageSep n M S eps0 ρ γ (decide (m % 2 = 1))) :
    ∃ C : MonoAC0Circuit n,
      C.depth ≤ S.maxDepth + 2 ∧ C.numGates = S.numGates + M' + 1 ∧
      (((rs17NBand n eps0).filter (fun x => C.eval x = true)).card : ℝ) +
      (((rs17YBand n eps0).filter (fun x => C.eval x = false)).card : ℝ) ≤
        (4 * eps0 ^ 2 + Real.exp (-(1 / (2 * eps0 ^ 2)))) * (2 ^ n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'
  let p0 := Real.exp (-s) * Real.exp (-(s * γ))
  let p1 := Real.exp (-s) * Real.exp (s * γ / 2)
  have hp0_nn : 0 ≤ p0 := by dsimp only [p0]; positivity
  have hp0_le_p1 : p0 ≤ p1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_nonneg (by linarith only [hs_ge1] : 0 ≤ s) (le_trans (by positivity) hγ_lo)]))
    (Real.exp_pos (-s)).le
  have hKM'_B : 4 * (n : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * p1 * (M' : ℝ) / 4 :=
    hKM'.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp0_le_p1 (by positivity)) hM'_pos.le) (by norm_num))
  have _ : Nonempty (Fin t1 → Fin M) := ⟨fun _ => ⟨0, hM⟩⟩
  have hfc : (Fintype.card (Fin t1 → Fin M) : ℝ) = (M : ℝ) ^ t1 := by
    rw [Fintype.card_fun]; simp only [Fintype.card_fin]; push_cast; rfl
  by_cases hodd : m % 2 = 1
  · have hdt : decide (m % 2 = 1) = true := by simp [hodd]
    rw [hdt] at hS; simp only [StageSep, ↓reduceIte] at hS
    obtain ⟨ch1, hY1, hN1⟩ := chernoff_upper_lower_stage (rs17YBand n eps0) (rs17NBand n eps0)
      (rs17Bands_props hn1 heps_pos).1.symm (fun w u => rs17AllFalsePred M t1 (S.evalVec w) u)
      (pA := p0) (pB := p1) (δ := 1 / 2) (K := 4 * (n : ℝ)) hp0_nn (hp0_nn.trans hp0_le_p1)
      (by norm_num) (by norm_num)
      (fun w hw => hfc ▸ (rs17_sampler_allFalse_param hM hn hρ_pos hρ_le hs_ge1 hγ_lo hγ_hi ht1 (S.evalVec w)).2
        (hS.2 w hw) |>.1)
      (fun w hw => hfc ▸ (rs17_sampler_allFalse_param hM hn hρ_pos hρ_le hs_ge1 hγ_lo hγ_hi ht1 (S.evalVec w)).1
        (hS.1 w hw) |>.1)
      hKM' hKM'_B (lt_one_of_two_pow_exp_mul hn1 (by norm_num))
    let S' := S.appendLayer true ch1
    obtain ⟨hnum', hdep', hev'⟩ := S.appendLayer_spec true ch1
    have hpt : ∀ w j', (!(S'.evalVec w j')) = rs17AllFalsePred M t1 (S.evalVec w) (ch1 j') := by
      intro w j'; have he := hev' w j'; simp only [↓reduceIte] at he
      simp only [S', he, rs17AllFalsePred]; rw [Bool.eq_iff_iff]; simp
    have hA' : ∀ w ∈ rs17YBand n eps0,
        ((Finset.univ.filter (fun j : Fin M' => S'.evalVec w j = false)).card : ℝ) ≤ (3 / 2 : ℝ) * p0 * (M' : ℝ) := by
      intro w hw; rw [card_filter_false_eq_pointwise _ _ (hpt w)]
      have h1 := (hY1 w hw).le; rwa [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num] at h1
    have hB' : ∀ w ∈ rs17NBand n eps0,
        (1 / 2 : ℝ) * p1 * (M' : ℝ) ≤ ((Finset.univ.filter (fun j : Fin M' => S'.evalVec w j = false)).card : ℝ) := by
      intro w hw; rw [card_filter_false_eq_pointwise _ _ (hpt w)]
      have h1 := (hN1 w hw).le; rwa [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h1
    obtain ⟨ch2, hch2⟩ := rs17_top_pair_bound hn1 hM' ht2 false S' heps_pos heps_hi hsγ_lo ht2_lo ht2_hi hA' hB'
    exact ⟨S'.topGate false ch2, (S'.topGate_spec false ch2).2.1.trans (Nat.add_le_add_right hdep' 1),
      by rw [(S'.topGate_spec false ch2).1, hnum'], hch2⟩
  · have hdf : decide (m % 2 = 1) = false := by simp [hodd]
    rw [hdf] at hS; simp only [StageSep, Bool.false_eq_true, ↓reduceIte] at hS
    obtain ⟨ch1, hN1, hY1⟩ := chernoff_upper_lower_stage (rs17NBand n eps0) (rs17YBand n eps0)
      (rs17Bands_props hn1 heps_pos).1 (fun w u => rs17AndChildPred M t1 (S.evalVec w) u)
      (pA := p0) (pB := p1) (δ := 1 / 2) (K := 4 * (n : ℝ)) hp0_nn (hp0_nn.trans hp0_le_p1)
      (by norm_num) (by norm_num)
      (fun w hw => hfc ▸ (rs17_sampler_allTrue_param hM hn hρ_pos hρ_le hs_ge1 hγ_lo hγ_hi ht1 (S.evalVec w)).2
        (hS.1 w hw) |>.1)
      (fun w hw => hfc ▸ (rs17_sampler_allTrue_param hM hn hρ_pos hρ_le hs_ge1 hγ_lo hγ_hi ht1 (S.evalVec w)).1
        (hS.2 w hw) |>.1)
      hKM' hKM'_B (lt_one_of_two_pow_exp_mul hn1 (by norm_num))
    let S' := S.appendLayer false ch1
    obtain ⟨hnum', hdep', hev'⟩ := S.appendLayer_spec false ch1
    have hpt : ∀ w j', S'.evalVec w j' = rs17AndChildPred M t1 (S.evalVec w) (ch1 j') := by
      intro w j'; have he := hev' w j'
      simp only [Bool.false_eq_true, ↓reduceIte] at he; simp [S', he, rs17AndChildPred]
    have hA' : ∀ w ∈ rs17NBand n eps0,
        ((Finset.univ.filter (fun j : Fin M' => S'.evalVec w j = true)).card : ℝ) ≤ (3 / 2 : ℝ) * p0 * (M' : ℝ) := by
      intro w hw; rw [card_filter_eq_of_pointwise _ _ (hpt w)]
      have h1 := (hN1 w hw).le; rwa [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num] at h1
    have hB' : ∀ w ∈ rs17YBand n eps0,
        (1 / 2 : ℝ) * p1 * (M' : ℝ) ≤ ((Finset.univ.filter (fun j : Fin M' => S'.evalVec w j = true)).card : ℝ) := by
      intro w hw; rw [card_filter_eq_of_pointwise _ _ (hpt w)]
      have h1 := (hY1 w hw).le; rwa [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h1
    obtain ⟨ch2, hch2⟩ := rs17_top_pair_bound hn1 hM' ht2 true S' heps_pos heps_hi hsγ_lo ht2_lo ht2_hi hA' hB'
    exact ⟨S'.topGate true ch2, (S'.topGate_spec true ch2).2.1.trans (Nat.add_le_add_right hdep' 1),
      by rw [(S'.topGate_spec true ch2).1, hnum'], hch2⟩

private theorem rs17_ge3_monotone_ac0_ub {n d : Nat} (hn : 11 ≤ n) (hd : 3 ≤ d)
    {eps0 : ℝ} (heps_pos : 0 < eps0) (heps_hi : eps0 ≤ 1 / 8)
    (heps_n : 1 ≤ eps0 ^ 2 * ((n : ℝ) + 1))
    (hd_ub : 10 * Real.log (n : ℝ) + 1 ≤ (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ)))) :
    ∃ C : MonoAC0Circuit n, C.depth ≤ d ∧
      (C.numGates : ℝ) ≤ Real.exp (25 * (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) * Real.log (1 / eps0) / eps0) ∧
      (((rs17NBand n eps0).filter (fun x => C.eval x = true)).card : ℝ) +
      (((rs17YBand n eps0).filter (fun x => C.eval x = false)).card : ℝ) ≤
        (4 * eps0 ^ 2 + Real.exp (-(1 / (2 * eps0 ^ 2)))) * (2 ^ n : ℝ) := by
  have hn_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let m : Nat := d - 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hm1_eq : m + 1 = d - 1 := by dsimp [m]; omega
  let X : ℝ := (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ)))
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hn_pos _
  let A : Nat := Nat.floor X
  have hA_le_X : (A : ℝ) ≤ X := Nat.floor_le hX_pos.le
  have hX_lt_A1 : X < (A : ℝ) + 1 := Nat.lt_floor_add_one X
  have hA_lo : 10 * Real.log (n : ℝ) ≤ (A : ℝ) := by linarith only [hd_ub, hX_lt_A1]
  have hA_ge21 : 21 ≤ A := a_ge21_of_log hn hA_lo
  have hX_pow : X ^ (m + 1) = Real.sqrt (n : ℝ) := by
    have hd1_pos : ((d - 1 : Nat) : ℝ) ≠ 0 :=
      (by exact_mod_cast (by omega : 1 ≤ d - 1) : (0 : ℝ) < ((d - 1 : Nat) : ℝ)).ne'
    rw [hm1_eq, ← Real.rpow_natCast, show X = (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) by rfl,
      ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]
    congr 1; field_simp [hd1_pos]
  have hA_pow_hi : (A : ℝ) ^ (m + 1) ≤ Real.sqrt (n : ℝ) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg A) hA_le_X (m + 1)).trans_eq hX_pow
  have hm1_le_A40 : ((m + 1 : Nat) : ℝ) ≤ (A : ℝ) / 40 := by
    have hlog_pow : ((m + 1 : Nat) : ℝ) * Real.log (A : ℝ) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hA_pow_hi
      rw [Real.log_pow, Real.sqrt_eq_rpow, Real.log_rpow hn_pos] at h1; linarith only [h1]
    have h2m1 : 2 * ((m + 1 : Nat) : ℝ) ≤ ((m + 1 : Nat) : ℝ) * Real.log (A : ℝ) :=
      by nlinarith only [log_n_gt_two (by omega : 11 ≤ A), (by positivity : (0 : ℝ) ≤ ((m + 1 : Nat) : ℝ))]
    linarith only [h2m1, hlog_pow, hA_lo]
  have hA_pow_lo : Real.sqrt (n : ℝ) / 2 ≤ (A : ℝ) ^ (m + 1) := by
    have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
    have hdiv_le : X / (A : ℝ) ≤ 1 + 1 / (A : ℝ) := by
      rw [div_le_iff₀ hA_pos, show (1 + 1 / (A : ℝ)) * (A : ℝ) = (A : ℝ) + 1 by field_simp [hA_pos.ne']]
      linarith only [hX_lt_A1]
    have hlog_pow : Real.log (Real.sqrt (n : ℝ) / (A : ℝ) ^ (m + 1)) ≤ 1 / 40 := by
      have hlog_div : Real.log (X / (A : ℝ)) ≤ 1 / (A : ℝ) := by
        linarith only [Real.log_le_sub_one_of_pos (div_pos hX_pos hA_pos), hdiv_le]
      rw [show Real.sqrt (n : ℝ) / (A : ℝ) ^ (m + 1) = (X / (A : ℝ)) ^ (m + 1) by rw [← hX_pow, div_pow], Real.log_pow]
      have h1 := mul_le_mul_of_nonneg_left hlog_div (by positivity : 0 ≤ ((m + 1 : Nat) : ℝ))
      exact h1.trans (by rw [← div_eq_mul_one_div, div_le_iff₀ hA_pos]; linarith only [hm1_le_A40])
    have hexp_le2 : Real.sqrt (n : ℝ) / (A : ℝ) ^ (m + 1) ≤ 2 := by
      have h1 := Real.exp_le_exp.mpr hlog_pow
      rw [Real.exp_log (div_pos (Real.sqrt_pos.mpr hn_pos) (by positivity))] at h1
      have h := exp_half_le_one_add (u := (1 / 20 : ℝ)) (by norm_num) (by norm_num)
      norm_num at h; linarith only [h1, h]
    rw [div_le_iff₀ (by positivity)] at hexp_le2; linarith only [hexp_le2]
  let M : Nat := Nat.ceil (Real.exp (10 * (A : ℝ)))
  have hM_ge : Real.exp (10 * (A : ℝ)) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_lt : (M : ℝ) < Real.exp (10 * (A : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1_le_e10A : 1 ≤ Real.exp (10 * (A : ℝ)) := Real.one_le_exp (by positivity)
  have hM_ge1 : 1 ≤ M := by exact_mod_cast h1_le_e10A.trans hM_ge
  obtain ⟨S, hS_num, hS_dep, hS_sep⟩ :=
    rs17_stage_chain_exists hn hM_ge1 hm heps_pos heps_hi heps_n hA_lo hA_pow_lo hA_pow_hi hM_ge m hm (le_refl m)
  obtain ⟨hup, _, hmid, _, hm_lo⟩ := gammaSeq_bounds hn hm heps_pos heps_hi heps_n hA_lo hA_pow_lo hA_pow_hi
  have h1_eps_ge8 : 8 ≤ 1 / eps0 := by rw [le_div_iff₀ heps_pos]; linarith only [heps_hi]
  have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog_eps_ge2 : 2 ≤ Real.log (1 / eps0) := two_le_log_inv_eps heps_pos heps_hi
  let P : ℝ := (A : ℝ) * Real.log (1 / eps0) / eps0
  have hA_ge21_r : (21 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge21
  have hP_ge : 336 ≤ P := by
    have h1 := mul_le_mul hA_ge21_r hlog_eps_ge2 (by norm_num) (by positivity)
    rw [show P = ((A : ℝ) * Real.log (1 / eps0)) * (1 / eps0) by dsimp only [P]; ring]
    exact le_trans (by norm_num) (mul_le_mul h1 h1_eps_ge8 (by norm_num) (by positivity))
  let s : ℝ := 24 * P
  have hs_ge1 : 1 ≤ s := by dsimp only [s]; linarith only [hP_ge]
  let γ : ℝ := gammaSeq A n eps0 m
  have hsγ_lo : 6 * Real.log (1 / eps0) ≤ s * γ := by
    have hmul := mul_le_mul_of_nonneg_left hm_lo (by linarith only [hs_ge1] : 0 ≤ s)
    have hid : s * (eps0 / (4 * (A : ℝ))) = 6 * Real.log (1 / eps0) := by
      dsimp only [s, P]; field_simp [heps_pos.ne', show (A : ℝ) ≠ 0 by positivity]; ring
    linarith only [hmul, hid]
  have hsγ_hi : s * γ ≤ 24 * Real.log (1 / eps0) := by
    rw [show s * γ = 24 * Real.log (1 / eps0) * (((A : ℝ) * γ) / eps0) by
      dsimp only [s, P]; field_simp [heps_pos.ne', show (A : ℝ) ≠ 0 by positivity]]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one heps_pos).mpr (hup m (le_refl m)))
  let R' : ℝ := Real.exp (s + 10 * (A : ℝ)) / eps0 ^ 24
  have heps24_le1 : eps0 ^ 24 ≤ 1 := pow_le_one₀ heps_pos.le (by linarith only [heps_hi])
  have h1_le_R' : 1 ≤ R' := by
    dsimp only [R']; rw [le_div_iff₀ (by positivity), one_mul]; exact heps24_le1.trans (Real.one_le_exp (by positivity))
  let M' : Nat := Nat.ceil R'
  have hM'_ge : R' ≤ (M' : ℝ) := Nat.le_ceil R'
  have hM'_lt : (M' : ℝ) < R' + 1 := Nat.ceil_lt_add_one (by positivity)
  let t2 : Nat := Nat.ceil (Real.exp s)
  have ht2_lo : Real.exp s ≤ (t2 : ℝ) := Nat.le_ceil _
  have h1_le_es : 1 ≤ Real.exp s := Real.one_le_exp (by positivity)
  have ht2_hi : (t2 : ℝ) ≤ 2 * Real.exp s := by linarith only [Nat.ceil_lt_add_one (Real.exp_pos s).le, h1_le_es]
  have hKM' : 4 * (n : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * (Real.exp (-s) * Real.exp (-(s * γ))) * (M' : ℝ) / 4 := by
    have heps24_eq : eps0 ^ 24 = Real.exp (-(24 * Real.log (1 / eps0))) := by
      rw [show -(24 * Real.log (1 / eps0)) = ((24 : Nat) : ℝ) * Real.log eps0 by
        rw [one_div, Real.log_inv]; ring, Real.exp_nat_mul, Real.exp_log heps_pos]
    have hp0_ge := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hsγ_hi] : -(24 * Real.log (1 / eps0)) ≤ -(s * γ))) (Real.exp_pos (-s)).le
    rw [← heps24_eq] at hp0_ge
    have hid : Real.exp (-s) * eps0 ^ 24 * R' = Real.exp (10 * (A : ℝ)) := by
      dsimp only [R']; rw [Real.exp_add]; field_simp [heps_pos.ne']; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hprod : Real.exp (10 * (A : ℝ)) ≤ (Real.exp (-s) * Real.exp (-(s * γ))) * (M' : ℝ) := by
      linarith only [mul_le_mul hp0_ge hM'_ge (by positivity) (by positivity), hid]
    have hn2 : (64 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r]
    have h64 : 64 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn2, hn_pos]
    have hpow : (n : ℝ) ^ 3 = Real.exp (3 * Real.log (n : ℝ)) := by
      rw [show (3 : ℝ) * Real.log (n : ℝ) = ((3 : Nat) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    have hexp10A : 64 * (n : ℝ) ≤ Real.exp (10 * (A : ℝ)) :=
      h64.trans (hpow ▸ Real.exp_le_exp.mpr (by nlinarith only [hA_lo, log_n_gt_two hn]))
    have h16 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp10A.trans hprod)
      (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2)) (by norm_num : (0 : ℝ) ≤ 4)
    linarith only [h16]
  obtain ⟨_, hρ_le⟩ := stageRho_bounds (i := m) hn hA_lo
  have hmid_m := hmid m hm (le_refl m)
  obtain ⟨C, hC_dep, hC_num, hC_err⟩ := rs17_top_two_layers hn hM_ge1 hm
    (by exact_mod_cast h1_le_R'.trans hM'_ge) heps_pos heps_hi (by dsimp [stageRho]; positivity) hρ_le
    hmid_m.1 hmid_m.2 hs_ge1 hsγ_lo rfl ht2_lo ht2_hi (by exact_mod_cast h1_le_es.trans ht2_lo) hKM' S hS_sep
  refine ⟨C, hC_dep.trans (by omega), ?_, hC_err⟩; rw [hC_num, hS_num]
  have hR'_eq : R' = Real.exp (s + 10 * (A : ℝ) + 24 * Real.log (1 / eps0)) := by
    have h24 : Real.exp (24 * Real.log (1 / eps0)) = 1 / eps0 ^ 24 := by
      rw [show (24 : ℝ) * Real.log (1 / eps0) = ((24 : Nat) : ℝ) * Real.log (1 / eps0) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity), one_div, inv_pow, ← one_div]
    calc R' = Real.exp (s + 10 * (A : ℝ)) * (1 / eps0 ^ 24) := by dsimp only [R']; ring
      _ = Real.exp (s + 10 * (A : ℝ)) * Real.exp (24 * Real.log (1 / eps0)) := by rw [h24]
      _ = Real.exp (s + 10 * (A : ℝ) + 24 * Real.log (1 / eps0)) := (Real.exp_add _ _).symm
  have h16 : (16 : ℝ) ≤ Real.log (1 / eps0) / eps0 := by
    rw [show Real.log (1 / eps0) / eps0 = Real.log (1 / eps0) * (1 / eps0) by ring]
    exact le_trans (by norm_num) (mul_le_mul hlog_eps_ge2 h1_eps_ge8 (by norm_num) (by positivity))
  have hmM_le : ((m * M : Nat) : ℝ) ≤ R' := by
    have hm_le_A : (m : ℝ) ≤ (A : ℝ) := by
      have : (m : ℝ) ≤ ((m + 1 : Nat) : ℝ) := by push_cast; linarith
      linarith only [this, hm1_le_A40, (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
    have h2A_le_exp : 2 * (A : ℝ) ≤ Real.exp (A : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg A) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one] at h
      exact (by nlinarith only [hA_ge21_r] : 2 * (A : ℝ) ≤ 1 + (A : ℝ) + (A : ℝ) ^ 2 / 2).trans h
    have hAs : (A : ℝ) ≤ s := by
      have hmul := mul_le_mul_of_nonneg_left h16 (Nat.cast_nonneg A)
      rw [show (A : ℝ) * (Real.log (1 / eps0) / eps0) = P by dsimp only [P]; ring] at hmul
      dsimp only [s]; linarith only [hmul, hP_ge]
    have h11A : ((m * M : Nat) : ℝ) ≤ Real.exp (s + 10 * (A : ℝ)) := by
      calc ((m * M : Nat) : ℝ) = (m : ℝ) * (M : ℝ) := by push_cast; ring
        _ ≤ (A : ℝ) * (2 * Real.exp (10 * (A : ℝ))) :=
            mul_le_mul hm_le_A (by linarith only [hM_lt, h1_le_e10A]) (by positivity) (by positivity)
        _ = (2 * (A : ℝ)) * Real.exp (10 * (A : ℝ)) := by ring
        _ ≤ Real.exp (A : ℝ) * Real.exp (10 * (A : ℝ)) := mul_le_mul_of_nonneg_right h2A_le_exp (by positivity)
        _ = Real.exp (11 * (A : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (s + 10 * (A : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hAs])
    exact h11A.trans ((le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right (Real.exp_pos _).le heps24_le1))
  have htot_le : ((m * M + M' + 1 : Nat) : ℝ) ≤ 4 * R' := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith only [hmM_le, hM'_lt, h1_le_R']
  have hrhs_eq : 4 * R' = Real.exp (Real.log 4 + s + 10 * (A : ℝ) + 24 * Real.log (1 / eps0)) := by
    rw [show Real.log 4 + s + 10 * (A : ℝ) + 24 * Real.log (1 / eps0) =
        Real.log 4 + (s + 10 * (A : ℝ) + 24 * Real.log (1 / eps0)) by ring,
      Real.exp_add, Real.exp_log (by norm_num), ← hR'_eq]
  have hlog4_lt2 : Real.log 4 ≤ 2 := by
    have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : Nat) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (Real.log_le_log (by norm_num) (by nlinarith only [he2, he_gt2])).trans_eq (Real.log_exp 2)
  have hexp_le : Real.log 4 + s + 10 * (A : ℝ) + 24 * Real.log (1 / eps0) ≤ 25 * X * Real.log (1 / eps0) / eps0 := by
    have h10A : 10 * (A : ℝ) ≤ (5 / 8 : ℝ) * P := by
      have hmul := mul_le_mul_of_nonneg_left h16 (Nat.cast_nonneg A)
      rw [show (A : ℝ) * (Real.log (1 / eps0) / eps0) = P by dsimp only [P]; ring] at hmul; linarith only [hmul]
    have h24log : 24 * Real.log (1 / eps0) ≤ (1 / 7 : ℝ) * P := by
      have h168 : (168 : ℝ) ≤ (A : ℝ) / eps0 := by
        rw [show (A : ℝ) / eps0 = (A : ℝ) * (1 / eps0) by ring]
        exact le_trans (by norm_num) (mul_le_mul hA_ge21_r h1_eps_ge8 (by norm_num) (by positivity))
      have hmul := mul_le_mul_of_nonneg_right h168 (by positivity : 0 ≤ Real.log (1 / eps0))
      rw [show ((A : ℝ) / eps0) * Real.log (1 / eps0) = P by dsimp only [P]; ring] at hmul; linarith only [hmul]
    have hP_le_X : 25 * P ≤ 25 * X * Real.log (1 / eps0) / eps0 := by
      rw [show 25 * P = 25 * (A : ℝ) * (Real.log (1 / eps0) / eps0) by dsimp only [P]; ring,
        show 25 * X * Real.log (1 / eps0) / eps0 = 25 * X * (Real.log (1 / eps0) / eps0) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le_X (by norm_num)) (by positivity)
    dsimp only [s]; linarith only [hlog4_lt2, h10A, h24log, hP_ge, hP_le_X]
  exact htot_le.trans (hrhs_eq ▸ Real.exp_le_exp.mpr hexp_le)

/-- **Core Unified Monotone `AC⁰` Approximate Majority Theorem (`rs17_monotone_ac0_approx_maj_core`):**
For `11 ≤ n`, `2 ≤ d` (with either `d = 2` or `10 * Real.log n + 1 ≤ n ^ (1 / (2 * (d - 1)))`),
`0 < eps0 ≤ 1 / 8`, and `1 ≤ eps0² * (n + 1)`, constructs `C : MonoAC0Circuit n` of depth `≤ d`
and gate count `≤ exp(25 * n^{1/(2*(d-1))} * ln(1/eps0) / eps0)` computing `IsApproxMaj eps C.eval`
and `IsApproxMajStrict eps C.eval` for every `eps : ℚ` with `4 * eps0 ≤ (eps : ℝ)`. -/
theorem rs17_monotone_ac0_approx_maj_core {n d : Nat} (hn : 11 ≤ n) (hd : 2 ≤ d)
    (hd_ub : d = 2 ∨ 10 * Real.log (n : ℝ) + 1 ≤ (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))))
    {eps0 : ℝ} (heps_pos : 0 < eps0) (heps_hi : eps0 ≤ 1 / 8)
    (heps_n : 1 ≤ eps0 ^ 2 * ((n : ℝ) + 1)) :
    ∃ C : MonoAC0Circuit n, C.depth ≤ d ∧
      (C.numGates : ℝ) ≤ Real.exp (25 * (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) * Real.log (1 / eps0) / eps0) ∧
      ∀ {eps : ℚ}, 4 * eps0 ≤ (eps : ℝ) → IsApproxMaj eps C.eval ∧ IsApproxMajStrict eps C.eval := by
  have hn1 : 1 ≤ n := by omega
  have hsqrt : (n : ℝ) ^ (1 / (2 * ((2 - 1 : Nat) : ℝ))) = Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow]; congr 1; norm_num
  rcases hd_ub with rfl | hd_ge
  · obtain ⟨C, hdep, hnum, herr⟩ := rs17_d2_monotone_ac0_ub hn heps_pos heps_hi heps_n
    exact ⟨C, hdep, hsqrt ▸ hnum, fun heps_q => rs17_approxMaj_of_band hn1 heps_pos heps_hi heps_n C.eval herr heps_q⟩
  · by_cases hd2 : d = 2
    · subst hd2
      obtain ⟨C, hdep, hnum, herr⟩ := rs17_d2_monotone_ac0_ub hn heps_pos heps_hi heps_n
      exact ⟨C, hdep, hsqrt ▸ hnum, fun heps_q => rs17_approxMaj_of_band hn1 heps_pos heps_hi heps_n C.eval herr heps_q⟩
    · obtain ⟨C, hdep, hnum, herr⟩ := rs17_ge3_monotone_ac0_ub hn (by omega : 3 ≤ d) heps_pos heps_hi heps_n hd_ge
      exact ⟨C, hdep, hnum, fun heps_q => rs17_approxMaj_of_band hn1 heps_pos heps_hi heps_n C.eval herr heps_q⟩

/-- **`Theorem 13` (Rossman–Srinivasan, ICALP 2017, §4.1):**
There exist absolute constants `0 < c_d` (`1 / 12`) and `0 < c_sz` (`300`) such that for every
`n ≥ ⌈exp 16⌉`, every depth `2 ≤ d ≤ c_d * (log n / log (log n))`, and every `0 < eps ≤ 1 / 2`
with `16 ≤ eps² * (n + 1)`, there exists a monotone `AC⁰` circuit `C : MonoAC0Circuit n` of
depth `≤ d` and gate count `≤ exp(c_sz * n^{1/(2(d-1))} * log(1 / eps) / eps)` computing an
`(eps, n)`-Approximate Majority (both `IsApproxMaj` and `IsApproxMajStrict`). -/
theorem rs17_monotone_ac0_approx_maj_ub :
    ∃ (c_d c_sz : ℝ) (N₀ : Nat), 0 < c_d ∧ 0 < c_sz ∧
      ∀ (n d : Nat) (eps : ℚ), N₀ ≤ n → 2 ≤ d →
        (d : ℝ) ≤ c_d * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) →
        (0 : ℝ) < (eps : ℝ) → (eps : ℝ) ≤ 1 / 2 → (16 : ℝ) ≤ (eps : ℝ) ^ 2 * ((n : ℝ) + 1) →
        ∃ C : MonoAC0Circuit n, C.depth ≤ d ∧
          (C.numGates : ℝ) ≤ Real.exp (c_sz * (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) *
            Real.log (1 / (eps : ℝ)) / (eps : ℝ)) ∧
          IsApproxMaj eps C.eval ∧ IsApproxMajStrict eps C.eval := by
  refine ⟨1 / 12, 300, Nat.ceil (Real.exp 16), by norm_num, by norm_num,
    fun n d eps hn hd hd_log heps_pos heps_hi heps_n => ?_⟩
  have hexp16_lt : Real.exp 16 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hlog_n_ge16 : 16 ≤ Real.log (n : ℝ) :=
    (Real.log_exp 16).symm.le.trans (Real.log_le_log (Real.exp_pos 16) hexp16_lt)
  have hn11 : 11 ≤ n := by
    have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h16 : (2 : ℝ) ^ (16 : Nat) < Real.exp 16 :=
      (pow_lt_pow_left₀ he_gt2 (by norm_num) (by decide)).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    by_contra hlt; have hle : (n : ℝ) ≤ 10 := by exact_mod_cast (by omega : n ≤ 10)
    linarith only [hexp16_lt, h16, (show (11 : ℝ) ≤ (2 : ℝ) ^ (16 : Nat) by norm_num), hle]
  let eps0 : ℝ := (eps : ℝ) / 4
  have heps0_pos : 0 < eps0 := by dsimp only [eps0]; positivity
  have heps0_hi : eps0 ≤ 1 / 8 := by dsimp only [eps0]; linarith only [heps_hi]
  have heps0_n : 1 ≤ eps0 ^ 2 * ((n : ℝ) + 1) := by dsimp only [eps0]; linarith only [heps_n]
  have hd_ub : d = 2 ∨ 10 * Real.log (n : ℝ) + 1 ≤ (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) := by
    by_cases hd2 : d = 2
    · exact Or.inl hd2
    · right
      have hloglog_ge := Real.log_le_log (by norm_num) (by linarith only [hlog_n_ge16] : (11 : ℝ) ≤ Real.log (n : ℝ))
      have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hloglog_ge
      have hlog11n : Real.log (11 * Real.log (n : ℝ)) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
        rw [Real.log_mul (by norm_num) (by positivity)]; linarith only [hloglog_ge]
      have hd1_pos : (0 : ℝ) < ((d - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
      have hd1_le : ((d - 1 : Nat) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      have hprod_le : ((d - 1 : Nat) : ℝ) * Real.log (11 * Real.log (n : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
        calc ((d - 1 : Nat) : ℝ) * Real.log (11 * Real.log (n : ℝ))
            ≤ ((1 / 12 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) *
                (2 * Real.log (Real.log (n : ℝ))) := mul_le_mul (hd1_le.trans hd_log) hlog11n
                  (Real.log_nonneg (by linarith only [hlog_n_ge16])) (by positivity)
          _ = (1 / 6 : ℝ) * Real.log (n : ℝ) := by field_simp [hloglog_pos.ne']; ring
          _ ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by linarith only [hlog_n_ge16]
      have hdiv_le : Real.log (11 * Real.log (n : ℝ)) ≤ (1 / (2 * ((d - 1 : Nat) : ℝ))) * Real.log (n : ℝ) := by
        rw [show (1 / (2 * ((d - 1 : Nat) : ℝ))) * Real.log (n : ℝ) =
            ((1 / 2 : ℝ) * Real.log (n : ℝ)) / ((d - 1 : Nat) : ℝ) by ring, le_div_iff₀ hd1_pos, mul_comm]
        exact hprod_le
      have hexp_le := Real.exp_le_exp.mpr hdiv_le
      rw [Real.exp_log (by positivity), mul_comm (1 / (2 * ((d - 1 : Nat) : ℝ))),
        ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ))] at hexp_le
      linarith only [hexp_le, hlog_n_ge16]
  obtain ⟨C, hdep, hnum, hmaj⟩ := rs17_monotone_ac0_approx_maj_core hn11 hd hd_ub heps0_pos heps0_hi heps0_n
  obtain ⟨hm1, hm2⟩ := hmaj (by dsimp only [eps0]; ring_nf; exact le_refl _)
  refine ⟨C, hdep, hnum.trans (Real.exp_le_exp.mpr ?_), hm1, hm2⟩
  have hlog_4_eps : Real.log (1 / eps0) ≤ 3 * Real.log (1 / (eps : ℝ)) := by
    have hlog2_pos : Real.log 2 ≤ Real.log (1 / (eps : ℝ)) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ heps_pos]; linarith only [heps_hi])
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) by norm_num, Real.log_pow]; push_cast; ring
    rw [show 1 / eps0 = 4 * (1 / (eps : ℝ)) by dsimp only [eps0]; ring,
      Real.log_mul (by norm_num) (by positivity), hlog4]; linarith only [hlog2_pos]
  have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_4_eps
    (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / (2 * ((d - 1 : Nat) : ℝ))))) heps0_pos.le
  have hmul25 := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 25)
  calc 25 * (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) * Real.log (1 / eps0) / eps0
      = 25 * ((n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) * Real.log (1 / eps0) / eps0) := by ring
    _ ≤ 25 * ((n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) * (3 * Real.log (1 / (eps : ℝ))) / eps0) := hmul25
    _ = 300 * (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) * Real.log (1 / (eps : ℝ)) / (eps : ℝ) := by
        dsimp only [eps0]; ring

/-- **Pure-`AC⁰` Lifting of `Theorem 13` (`rs17_monotone_ac0_approx_maj_pure_ac0`):**
Packages the monotone `AC⁰` circuit from `rs17_monotone_ac0_approx_maj_ub` into a well-formed,
`mod3`-free `AC0ParityLowerBound.AC0Circuit` via `MonoAC0Circuit.toAC0Circuit_spec`. -/
theorem rs17_monotone_ac0_approx_maj_pure_ac0 :
    ∃ (c_d c_sz : ℝ) (N₀ : Nat), 0 < c_d ∧ 0 < c_sz ∧
      ∀ (n d : Nat) (eps : ℚ), N₀ ≤ n → 2 ≤ d →
        (d : ℝ) ≤ c_d * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) →
        (0 : ℝ) < (eps : ℝ) → (eps : ℝ) ≤ 1 / 2 → (16 : ℝ) ≤ (eps : ℝ) ^ 2 * ((n : ℝ) + 1) →
        ∃ C : AC0ParityLowerBound.AC0Circuit,
          C.WellFormed ∧ AC0DepthHierarchyHRST17Atlas.isPureAC0 C ∧
          C.varCount = n ∧ C.depth ≤ d ∧
          (C.gates.length : ℝ) ≤ (n : ℝ) + Real.exp (c_sz *
            (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) * Real.log (1 / (eps : ℝ)) / (eps : ℝ)) ∧
          IsApproxMaj eps (fun x : Cube n => C.eval (AC0DepthHierarchyHRST17Atlas.wordOfFun x)) ∧
          IsApproxMajStrict eps (fun x : Cube n => C.eval (AC0DepthHierarchyHRST17Atlas.wordOfFun x)) := by
  obtain ⟨c_d, c_sz, N₀, hc_d, hc_sz, hmain⟩ := rs17_monotone_ac0_approx_maj_ub
  refine ⟨c_d, c_sz, N₀, hc_d, hc_sz, fun n d eps hn hd hd_log heps_pos heps_hi heps_n => ?_⟩
  obtain ⟨C, hdep, hnum, hm1, hm2⟩ := hmain n d eps hn hd hd_log heps_pos heps_hi heps_n
  obtain ⟨hwf, hpure, hvar, hlen, hdep_eq, heval⟩ := C.toAC0Circuit_spec
  have hlen_r : (C.toAC0Circuit.gates.length : ℝ) = (n : ℝ) + (C.numGates : ℝ) := by exact_mod_cast hlen
  exact ⟨C.toAC0Circuit, hwf, hpure, hvar, hdep_eq.symm ▸ hdep, by linarith only [hlen_r, hnum],
    by simpa only [heval] using hm1, by simpa only [heval] using hm2⟩

/-! ## Section 5: Projected Variable Regimes (`Theorem 1(i)/(ii)`) -/

private theorem exp_2_pow_42_pos_props {n : Nat} (hn : Nat.ceil (Real.exp ((2 : ℝ) ^ 42)) ≤ n) :
    (2 : ℝ) ^ 42 ≤ Real.log (n : ℝ) ∧ (0 : ℝ) < (n : ℝ) ∧ 11 ≤ n ∧
    21 ≤ Real.log (Real.log (n : ℝ)) ∧ 2000 ≤ Real.sqrt (Real.log (n : ℝ)) ∧
    4 ≤ (1 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  have hexp_le : Real.exp ((2 : ℝ) ^ 42) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h11_lt : (11 : ℝ) < (n : ℝ) := by
    linarith only [Real.add_one_le_exp ((2 : ℝ) ^ 42), (by norm_num : (11 : ℝ) < 1 + (2 : ℝ) ^ 42), hexp_le]
  have hn11 : 11 ≤ n := by
    have h10_lt : (10 : ℝ) < (n : ℝ) := by linarith only [h11_lt]
    by_contra hlt; have hle : (n : ℝ) ≤ 10 := by exact_mod_cast (by omega : n ≤ 10)
    linarith only [h10_lt, hle]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [h11_lt]
  have hL_ge : (2 : ℝ) ^ 42 ≤ Real.log (n : ℝ) :=
    (Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) hexp_le)
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith only [hL_ge, (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 42)]
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogL_ge21 : 21 ≤ Real.log (Real.log (n : ℝ)) := by
    have h42 := Real.log_le_log (by positivity) (by simpa using hL_ge : (2 : ℝ) ^ (42 : Nat) ≤ Real.log (n : ℝ))
    rw [Real.log_pow] at h42; push_cast at h42; linarith only [h42, hlog2_half]
  have hsqL_ge : 2000 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hL_ge)
  have hlim4 : 4 ≤ (1 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
    have hsq21 : (2 : ℝ) ^ 21 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hL_ge)
    have h800k : (800000 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := le_trans (by norm_num) hsq21
    have hmul := mul_le_mul_of_nonneg_right h800k (Real.sqrt_nonneg (Real.log (n : ℝ)))
    rw [Real.mul_self_sqrt hL_pos.le] at hmul
    have h400k : 400000 * Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      linarith only [rs17_real_log_le_two_sqrt hL_pos, hmul]
    rw [show (1 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) =
        Real.log (n : ℝ) / (100000 * Real.log (Real.log (n : ℝ))) by ring, le_div_iff₀ (by positivity)]
    linarith only [h400k]
  exact ⟨hL_ge, hn_pos, hn11, hlogL_ge21, hsqL_ge, hlim4⟩

private theorem rs17_proj_k_core {n d' : Nat} (hn : Nat.ceil (Real.exp ((2 : ℝ) ^ 42)) ≤ n) (hd' : 2 ≤ d')
    (hd'_log : (d' : ℝ) ≤ (1 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) :
    let L : ℝ := Real.log (n : ℝ)
    let k : Nat := Nat.floor (((1 / 2000 : ℝ) * L) ^ (2 * (d' - 1)))
    11 ≤ k ∧ k ≤ n ∧ (2 : ℝ) ^ (26 * d') ≤ (k : ℝ) ∧
    (1 / 4000 : ℝ) * L ≤ (k : ℝ) ^ (1 / (2 * ((d' - 1 : Nat) : ℝ))) ∧
    Real.sqrt L ≤ (1 / 2000 : ℝ) * L ∧
    ((2 * (d' - 1) : Nat) : ℝ) * Real.log ((1 / 2000 : ℝ) * L) - Real.log 2 ≤ Real.log (k : ℝ) ∧
    ∃ C_k : MonoAC0Circuit k, C_k.depth ≤ d' ∧ C_k.numGates ≤ n ∧
      IsApproxMaj ((1 : ℚ) / 4) C_k.eval ∧ IsApproxMajStrict ((1 : ℚ) / 4) C_k.eval := by
  intro L k
  obtain ⟨hL_ge, hn_pos, _, hlogL_ge21, hsqL_ge, _⟩ := exp_2_pow_42_pos_props hn
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL_ge
  let X : ℝ := (1 / 2000 : ℝ) * L
  have hX_ge31 : (2 : ℝ) ^ 31 ≤ X := by dsimp only [X]; linarith only [hL_ge]
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge31
  let e_exp : Nat := 2 * (d' - 1)
  have hpow26 : (2 : ℝ) ^ (26 * d' + 1) ≤ X ^ e_exp := calc
    (2 : ℝ) ^ (26 * d' + 1) ≤ (2 : ℝ) ^ (31 * e_exp) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp [e_exp]; omega)
    _ = ((2 : ℝ) ^ 31) ^ e_exp := by rw [pow_mul]
    _ ≤ X ^ e_exp := pow_le_pow_left₀ (by positivity) hX_ge31 e_exp
  have hXpow_ge4 : 4 ≤ X ^ e_exp := by
    have h4_le := (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 53).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 53 ≤ 26 * d' + 1))
    linarith only [h4_le, hpow26]
  have hk_le_pow : (k : ℝ) ≤ X ^ e_exp := Nat.floor_le (by positivity)
  have hk_ge_half : (1 / 2 : ℝ) * X ^ e_exp ≤ (k : ℝ) := by
    linarith only [Nat.lt_floor_add_one (X ^ e_exp), hXpow_ge4]
  have hk_ge_pow26 : (2 : ℝ) ^ (26 * d') ≤ (k : ℝ) := by
    have h2 : (2 : ℝ) ^ (26 * d' + 1) = 2 * (2 : ℝ) ^ (26 * d') := by rw [pow_succ']
    linarith only [hk_ge_half, hpow26, h2]
  have hk256 : 256 ≤ k := by
    have h52 := (by norm_num : (256 : ℝ) ≤ (2 : ℝ) ^ 8).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 8 ≤ 26 * d'))
    by_contra hlt; have hle : (k : ℝ) ≤ 255 := by exact_mod_cast (by omega : k ≤ 255)
    linarith only [h52, hk_ge_pow26, hle]
  have hk11 : 11 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk_le : Real.log (k : ℝ) ≤ (1 / 50000 : ℝ) * L := by
    have h1 := Real.log_le_log hk_pos hk_le_pow; rw [Real.log_pow] at h1
    have h2 := mul_le_mul (by exact_mod_cast (by dsimp [e_exp]; omega) : (e_exp : ℝ) ≤ 2 * (d' : ℝ))
      (Real.log_le_log hX_pos (by dsimp only [X]; linarith only [hL_pos] : X ≤ L))
      (Real.log_nonneg (le_trans (by norm_num) hX_ge31)) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hd'_log (by linarith only [hlogL_ge21] : 0 ≤ Real.log L)
    have hid : (1 / 100000 : ℝ) * (L / Real.log L) * Real.log L = (1 / 100000 : ℝ) * L := by
      field_simp [show Real.log L ≠ 0 by linarith only [hlogL_ge21]]
    linarith only [h1, h2, hmul, hid]
  have hk_le_n : k ≤ n := by
    exact_mod_cast (calc (k : ℝ) = Real.exp (Real.log (k : ℝ)) := (Real.exp_log hk_pos).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith only [hlogk_le, hL_pos])
      _ = (n : ℝ) := Real.exp_log hn_pos)
  let e : ℝ := 1 / (2 * ((d' - 1 : Nat) : ℝ))
  have hd1_pos : (0 : ℝ) < ((d' - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d' - 1)
  have he_pos : 0 < e := by dsimp only [e]; positivity
  have he_le1 : e ≤ 1 := by
    dsimp only [e]; rw [div_le_one (by exact_mod_cast (by omega : 0 < 2 * (d' - 1)))]
    exact_mod_cast (by omega : 1 ≤ 2 * (d' - 1))
  have hee_mul : ((e_exp : ℝ) * e) = 1 := by dsimp only [e_exp, e]; push_cast; field_simp [hd1_pos.ne']
  have hXpow_rpow : (X ^ e_exp) ^ e = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le, hee_mul, Real.rpow_one]
  have hkrpow_le : (k : ℝ) ^ e ≤ X := (Real.rpow_le_rpow hk_pos.le hk_le_pow he_pos.le).trans_eq hXpow_rpow
  have hkrpow_ge : (1 / 4000 : ℝ) * L ≤ (k : ℝ) ^ e := by
    have hhalf_le : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ e := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he_le1
    have h1 : (1 / 2 : ℝ) * X ≤ ((1 / 2 : ℝ) * X ^ e_exp) ^ e := by
      rw [Real.mul_rpow (by norm_num) (by positivity), hXpow_rpow]; exact mul_le_mul_of_nonneg_right hhalf_le hX_pos.le
    have h2 : ((1 / 2 : ℝ) * X ^ e_exp) ^ e ≤ (k : ℝ) ^ e := Real.rpow_le_rpow (by positivity) hk_ge_half he_pos.le
    linarith only [h1, h2, (by dsimp only [X]; ring : (1 / 2 : ℝ) * X = (1 / 4000 : ℝ) * L)]
  have hsq_le_X : Real.sqrt L ≤ X := by
    have hid := mul_le_mul_of_nonneg_left hsqL_ge (Real.sqrt_nonneg L)
    rw [Real.mul_self_sqrt hL_pos.le] at hid; dsimp only [X]; linarith only [hid]
  have hlogk_lo : ((e_exp : Nat) : ℝ) * Real.log X - Real.log 2 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hk_ge_half
    rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv, Real.log_pow] at h1; linarith only [h1]
  have hd_ub : d' = 2 ∨ 10 * Real.log (k : ℝ) + 1 ≤ (k : ℝ) ^ e :=
    Or.inr (by linarith only [hlogk_le, hkrpow_ge, hL_ge])
  have hk256_r : (256 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk256
  obtain ⟨C_k, hC_dep, hC_num, hC_maj⟩ := rs17_monotone_ac0_approx_maj_core hk11 hd' hd_ub
    (eps0 := (1 / 16 : ℝ)) (by norm_num) (by norm_num) (by linarith only [hk256_r])
  obtain ⟨hm1, hm2⟩ := hC_maj (eps := (1 / 4 : ℚ)) (by norm_num)
  have hC_num_n : C_k.numGates ≤ n := by
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) he_gt2.le
    have hlog16 : Real.log (1 / (1 / 16 : ℝ)) ≤ 4 := by
      rw [show (1 / (1 / 16 : ℝ)) = (2 : ℝ) ^ (4 : Nat) by norm_num, Real.log_pow]
      push_cast; linarith only [hlog2_lt1]
    have hexp_bd : 25 * (k : ℝ) ^ e * Real.log (1 / (1 / 16 : ℝ)) / (1 / 16 : ℝ) ≤ L := by
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hkrpow_le (by norm_num : (0 : ℝ) ≤ 400))
        hlog16 (Real.log_nonneg (by norm_num)) (by positivity)
      have h3 : 400 * X * 4 = (4 / 5 : ℝ) * L := by dsimp only [X]; ring
      linarith only [(by ring : 25 * (k : ℝ) ^ e * Real.log (1 / (1 / 16 : ℝ)) / (1 / 16 : ℝ) =
        400 * (k : ℝ) ^ e * Real.log (1 / (1 / 16 : ℝ))), h2, h3, hL_pos]
    exact by exact_mod_cast hC_num.trans ((Real.exp_le_exp.mpr hexp_bd).trans_eq (Real.exp_log hn_pos))
  exact ⟨hk11, hk_le_n, hk_ge_pow26, hkrpow_ge, hsq_le_X, hlogk_lo, C_k, hC_dep, hC_num_n, hm1, hm2⟩

/-- **Projected Monotone Circuit & Formula Separation Regime (`Theorem 1(i)` Parameter Helper):**
For `n ≥ ⌈exp (2^42)⌉` and depth `2 ≤ d ≤ (1 / 100000) * (ln n / ln (ln n))`, selects projection
arity `k = ⌊((1 / 2000) * ln n)^(2 * (d - 1))⌋` (`11 ≤ k ≤ n`) and constructs `C_k : MonoAC0Circuit k`
of depth `≤ d` and `C_k.numGates ≤ n` computing `(1 / 4, k)`-Approximate Majority, while every
depth-`≤ d` `AC⁰[⊕]` formula `F_k : RS17ProbPolyFormulaCore.RS17Formula k 2` computing a
`(1 / 4, k)`-Approximate Majority satisfies `n ^ ((1 / 10^8) * d) ≤ F_k.leafSize`. -/
theorem rs17_proj_circuit_regime_k {n d : Nat} (hn : Nat.ceil (Real.exp ((2 : ℝ) ^ 42)) ≤ n) (hd : 2 ≤ d)
    (hd_log : (d : ℝ) ≤ (1 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) :
    ∃ (k : Nat) (C_k : MonoAC0Circuit k), 11 ≤ k ∧ k ≤ n ∧ C_k.depth ≤ d ∧ C_k.numGates ≤ n ∧
      IsApproxMaj ((1 : ℚ) / 4) C_k.eval ∧ IsApproxMajStrict ((1 : ℚ) / 4) C_k.eval ∧
      ∀ F_k : RS17ProbPolyFormulaCore.RS17Formula k 2, F_k.depth ≤ d → IsApproxMaj ((1 : ℚ) / 4) F_k.eval →
        (n : ℝ) ^ ((1 / 10 ^ 8 : ℝ) * (d : ℝ)) ≤ (F_k.leafSize : ℝ) := by
  obtain ⟨_, hn_pos, hn11, _, _, _⟩ := exp_2_pow_42_pos_props hn
  let k : Nat := Nat.floor (((1 / 2000 : ℝ) * Real.log (n : ℝ)) ^ (2 * (d - 1)))
  obtain ⟨hk11, hk_le_n, hk_pow26, hkrpow_ge, _, _, C_k, hdep, hnum, hm1, hm2⟩ := rs17_proj_k_core hn hd hd_log
  refine ⟨k, C_k, hk11, hk_le_n, hdep, hnum, hm1, hm2, fun F_k hF_dep hF_maj => ?_⟩
  have hd_logb : (d : ℝ) ≤ (1 / 26 : ℝ) * Real.logb 2 (k : ℝ) := by
    have hlb : Real.logb 2 ((2 : ℝ) ^ (26 * d)) ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hk_pow26
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num), Nat.cast_mul, Nat.cast_ofNat] at hlb
    linarith only [hlb]
  have hlb_exp := rs17_approx_maj_ac0xor_formula_exp_lb hd hd_logb F_k hF_dep hF_maj
  have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hexp_le : (1 / 10 ^ 8 : ℝ) * (d : ℝ) * Real.log (n : ℝ) ≤
      (Real.log 2 / 10800) * (d : ℝ) * (k : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) := by
    have hmul1 := mul_le_mul_of_nonneg_left hkrpow_ge (by positivity : 0 ≤ (Real.log 2 / 10800) * (d : ℝ))
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hmul2 := mul_le_mul_of_nonneg_right
      (by linarith only [hlog2] : (1 / 10 ^ 8 : ℝ) ≤ (Real.log 2 / 10800) * (1 / 4000 : ℝ))
      (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg h1n))
    linarith only [hmul1, hmul2]
  rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
  exact (Real.exp_le_exp.mpr hexp_le).trans hlb_exp

/-- **Sub-Logarithmic Super-Polynomial Separation Helper (`Theorem 1(ii)` Regime):**
For any depth function `d : Nat → Nat`, at `N₀ := ⌈exp (2^42)⌉` every `n ≥ N₀` with `4 ≤ d n`
admits a fixed projection arity `11 ≤ k ≤ n` and monotone witness `C_k : MonoAC0Circuit k`
(`C_k.depth ≤ d n`, `C_k.numGates ≤ n`) computing `(1 / 4, k)`-Approximate Majority, such that
for every polynomial bound `(A_sz, p_exp)` (`1 ≤ A_sz`), whenever
`10^9 * (p_exp + A_sz + 10) ≤ d n ≤ ((1 / 10^18) / (p_exp + A_sz + 10)) * ln n`, every depth-`≤ d n`
`AC⁰[⊕]` formula `F_k : RS17ProbPolyFormulaCore.RS17Formula k 2` approximating `C_k` satisfies
`A_sz * (n + 2)^p_exp < F_k.leafSize`. -/
theorem rs17_sublog_effective_depth_regime (d : Nat → Nat) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, 4 ≤ d n →
      ∃ (k : Nat) (C_k : MonoAC0Circuit k), 11 ≤ k ∧ k ≤ n ∧ C_k.depth ≤ d n ∧ C_k.numGates ≤ n ∧
        IsApproxMaj ((1 : ℚ) / 4) C_k.eval ∧ IsApproxMajStrict ((1 : ℚ) / 4) C_k.eval ∧
        ∀ (A_sz p_exp : Nat), 1 ≤ A_sz → 10 ^ 9 * (p_exp + A_sz + 10) ≤ d n →
          (d n : ℝ) ≤ ((1 / 10 ^ 18 : ℝ) / ((p_exp + A_sz + 10 : Nat) : ℝ)) * Real.log (n : ℝ) →
          ∀ F_k : RS17ProbPolyFormulaCore.RS17Formula k 2,
            F_k.depth ≤ d n → IsApproxMaj ((1 : ℚ) / 4) F_k.eval →
              A_sz * (n + 2) ^ p_exp < F_k.leafSize := by
  refine ⟨Nat.ceil (Real.exp ((2 : ℝ) ^ 42)), fun n hn hd4 => ?_⟩
  obtain ⟨hL_ge, hn_pos, hn11, hlogL_ge21, _, hlim4⟩ := exp_2_pow_42_pos_props hn
  have hL_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hL_ge
  let d_lim : Nat := Nat.floor ((1 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
  have hd_lim_ge4 : 4 ≤ d_lim := Nat.le_floor hlim4
  let d' : Nat := min (d n) d_lim
  have hd'_ge4 : 4 ≤ d' := le_min hd4 hd_lim_ge4
  have hd'_log : (d' : ℝ) ≤ (1 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
    (by exact_mod_cast min_le_right (d n) d_lim : (d' : ℝ) ≤ (d_lim : ℝ)).trans (Nat.floor_le (by positivity))
  let k : Nat := Nat.floor (((1 / 2000 : ℝ) * Real.log (n : ℝ)) ^ (2 * (d' - 1)))
  obtain ⟨hk11, hk_le_n, hk_pow26, hkrpow_ge, hsq_le_X, hlogk_lo,
      C_k, hC_dep, hC_num, hm1, hm2⟩ := rs17_proj_k_core hn (by omega : 2 ≤ d') hd'_log
  refine ⟨k, C_k, hk11, hk_le_n, hC_dep.trans (min_le_left _ _), hC_num, hm1, hm2, ?_⟩
  intro A_sz p_exp _ hd_lo hd_hi F_k hF_dep hF_maj
  let K₀ : Nat := p_exp + A_sz + 10
  let eta : ℝ := (1 / 10 ^ 18 : ℝ) / (K₀ : ℝ)
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (by omega : 0 < K₀)
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) he_gt2.le
  have hpoly_exp : ((A_sz * (n + 2) ^ p_exp : Nat) : ℝ) ≤ Real.exp (2 * (K₀ : ℝ) * Real.log (n : ℝ)) := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hA_pow := (by exact_mod_cast Nat.lt_two_pow_self.le : (A_sz : ℝ) ≤ (2 : ℝ) ^ A_sz).trans
      (pow_le_pow_left₀ (by norm_num) h2n A_sz)
    have hn11_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
    have hn2_sq : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn11_r]
    have hprod : ((A_sz * (n + 2) ^ p_exp : Nat) : ℝ) ≤ (n : ℝ) ^ (A_sz + 2 * p_exp) := by
      push_cast; rw [pow_add, pow_mul]
      exact mul_le_mul hA_pow (pow_le_pow_left₀ (by positivity) hn2_sq p_exp) (by positivity) (by positivity)
    have heq : (n : ℝ) ^ (2 * K₀) = Real.exp (2 * (K₀ : ℝ) * Real.log (n : ℝ)) := by
      rw [show 2 * (K₀ : ℝ) * Real.log (n : ℝ) = ((2 * K₀ : Nat) : ℝ) * Real.log (n : ℝ) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact hprod.trans ((pow_le_pow_right₀ h1n (by dsimp [K₀]; omega)).trans_eq heq)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hexp_gap_to_nat : ∀ {val : ℝ}, 2 * (K₀ : ℝ) * Real.log (n : ℝ) < val →
      Real.exp val ≤ (F_k.leafSize : ℝ) → A_sz * (n + 2) ^ p_exp < F_k.leafSize :=
    fun hlt hle => by exact_mod_cast (hpoly_exp.trans_lt ((Real.exp_lt_exp.mpr hlt).trans_le hle))
  by_cases hcase : d n ≤ d_lim
  · have hd'_eq : d' = d n := min_eq_left hcase
    have hlogb_lb : (d n : ℝ) ≤ (1 / 26 : ℝ) * Real.logb 2 (k : ℝ) := by
      have hlb : Real.logb 2 ((2 : ℝ) ^ (26 * d')) ≤ Real.logb 2 (k : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hk_pow26
      rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num),
        Nat.cast_mul, Nat.cast_ofNat, hd'_eq] at hlb
      linarith only [hlb]
    have hlb_exp := rs17_approx_maj_ac0xor_formula_exp_lb (by omega : 2 ≤ d n) hlogb_lb F_k hF_dep hF_maj
    have hkrpow' : (1 / 4000 : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ) ^ (1 / (2 * ((d n - 1 : Nat) : ℝ))) := by
      simpa only [k, hd'_eq] using hkrpow_ge
    have hval_lt : 2 * (K₀ : ℝ) * Real.log (n : ℝ) <
        (Real.log 2 / 10800) * (d n : ℝ) * (k : ℝ) ^ (1 / (2 * ((d n - 1 : Nat) : ℝ))) := by
      have hdn_ge : (10 ^ 9 : ℝ) * (K₀ : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hd_lo
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hdn_ge (by positivity : (0 : ℝ) ≤ Real.log 2 / 10800))
        hkrpow' (by positivity) (by positivity)
      have h1 : 2 * (K₀ : ℝ) * Real.log (n : ℝ) <
          ((1 / 2 / 10800) * (10 ^ 9 * (K₀ : ℝ)) * (1 / 4000)) * Real.log (n : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith only [hK₀_pos]) hL_pos
      have hdiv : (1 / 2 / 10800 : ℝ) ≤ Real.log 2 / 10800 := div_le_div_of_nonneg_right hlog2_half (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right hdiv
        (by positivity : 0 ≤ (10 ^ 9 * (K₀ : ℝ)) * ((1 / 4000 : ℝ) * Real.log (n : ℝ)))
      have hid1 : ((1 / 2 / 10800 : ℝ) * (10 ^ 9 * (K₀ : ℝ)) * (1 / 4000)) * Real.log (n : ℝ) =
          (1 / 2 / 10800 : ℝ) * ((10 ^ 9 * (K₀ : ℝ)) * ((1 / 4000 : ℝ) * Real.log (n : ℝ))) := by ring
      have hid2 : (Real.log 2 / 10800) * ((10 ^ 9 : ℝ) * (K₀ : ℝ)) * ((1 / 4000 : ℝ) * Real.log (n : ℝ)) =
          (Real.log 2 / 10800) * ((10 ^ 9 * (K₀ : ℝ)) * ((1 / 4000 : ℝ) * Real.log (n : ℝ))) := by ring
      linarith only [h1, h2, hmul, hid1, hid2]
    exact hexp_gap_to_nat hval_lt hlb_exp
  · have hd'_eq : d' = d_lim := min_eq_right (le_of_not_ge hcase)
    have hdlim_lt : (1 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) <
        ((d' + 1 : Nat) : ℝ) := by
      rw [hd'_eq]; push_cast; exact Nat.lt_floor_add_one _
    have hlogk_400k : (1 / 400000 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
      have hlogX_ge : (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          Real.log ((1 / 2000 : ℝ) * Real.log (n : ℝ)) := by
        have h1 := Real.log_le_log (Real.sqrt_pos.mpr hL_pos) hsq_le_X
        rwa [Real.sqrt_eq_rpow, Real.log_rpow hL_pos] at h1
      have hdp1_le : ((d' + 1 : Nat) : ℝ) ≤ ((2 * (d' - 1) : Nat) : ℝ) := by
        exact_mod_cast (by omega : d' + 1 ≤ 2 * (d' - 1))
      have hprod := mul_le_mul (hdlim_lt.le.trans hdp1_le) hlogX_ge
        (by linarith only [hlogL_ge21] : 0 ≤ (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ))) (by positivity)
      have hid_cancel : (1 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
          ((1 / 2 : ℝ) * Real.log (Real.log (n : ℝ))) = (1 / 200000 : ℝ) * Real.log (n : ℝ) := by
        field_simp [show Real.log (Real.log (n : ℝ)) ≠ 0 by linarith only [hlogL_ge21]]
        ring
      have hlog2_small : Real.log 2 ≤ (1 / 400000 : ℝ) * Real.log (n : ℝ) := by linarith only [hlog2_le1, hL_ge]
      linarith only [hlogk_lo, hprod, hid_cancel, hlog2_small]
    have hlogb_lb : (d n : ℝ) ≤ (1 / 26 : ℝ) * Real.logb 2 (k : ℝ) := by
      have h26d : 26 * (d n : ℝ) ≤ (26 * eta) * Real.log (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hd_hi (by norm_num)).trans_eq (by ring)
      have heta_sm : 26 * eta ≤ 1 / 400000 := by
        have hK1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ K₀)
        dsimp only [eta]
        rw [show 26 * ((1 / 10 ^ 18 : ℝ) / (K₀ : ℝ)) = 26 / (10 ^ 18 * (K₀ : ℝ)) by ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hK1]
      have h_cmp := mul_le_mul_of_nonneg_right heta_sm hL_pos.le
      have hlog_le_logb : Real.log (k : ℝ) ≤ Real.logb 2 (k : ℝ) := by
        rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
        exact mul_le_of_le_one_right (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))) hlog2_le1
      linarith only [h26d, h_cmp, hlogk_400k, hlog_le_logb]
    have hlb_exp := rs17_approx_maj_ac0xor_formula_exp_lb (by omega : 2 ≤ d n) hlogb_lb F_k hF_dep hF_maj
    let e_n : ℝ := 1 / (2 * ((d n - 1 : Nat) : ℝ))
    let u : ℝ := Real.log (k : ℝ) * e_n
    have hd_sub_pos : (0 : ℝ) < ((d n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d n - 1)
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hu_pos : 0 < u := by dsimp only [u, e_n]; positivity
    have hu_ge : (125 * 10 ^ 10 : ℝ) * (K₀ : ℝ) ≤ u := by
      have hdn_le : (d n : ℝ) ≤ eta * Real.log (n : ℝ) := hd_hi
      have hden_le : 2 * ((d n - 1 : Nat) : ℝ) ≤ 2 * (eta * Real.log (n : ℝ)) := by
        linarith only [(by exact_mod_cast Nat.sub_le (d n) 1 : ((d n - 1 : Nat) : ℝ) ≤ (d n : ℝ)), hdn_le]
      have hdiv : ((1 / 400000 : ℝ) * Real.log (n : ℝ)) / (2 * (eta * Real.log (n : ℝ))) ≤ u := by
        dsimp only [u, e_n]; rw [mul_one_div]; exact div_le_div₀ (by positivity) hlogk_400k (by positivity) hden_le
      have hid : ((1 / 400000 : ℝ) * Real.log (n : ℝ)) / (2 * (eta * Real.log (n : ℝ))) =
          (125 * 10 ^ 10 : ℝ) * (K₀ : ℝ) := by
        dsimp only [eta]; field_simp [hL_pos.ne', hK₀_pos.ne']; ring
      linarith only [hdiv, hid]
    have hexp_u : u ^ 2 / 2 ≤ (k : ℝ) ^ e_n := by
      have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one] at hsum
      rw [Real.rpow_def_of_pos hk_pos]; exact (by nlinarith only [hu_pos] : u ^ 2 / 2 ≤ 1 + u + u ^ 2 / 2).trans hsum
    have hdu_ge : (1 / 2 : ℝ) * Real.log (k : ℝ) ≤ (d n : ℝ) * u := by
      have hid : ((d n - 1 : Nat) : ℝ) * u = (1 / 2 : ℝ) * Real.log (k : ℝ) := by
        dsimp only [u, e_n]; field_simp [hd_sub_pos.ne']
      linarith only [mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (d n) 1 :
        ((d n - 1 : Nat) : ℝ) ≤ (d n : ℝ)) hu_pos.le, hid]
    have h1 : (1 / 4 : ℝ) * Real.log (k : ℝ) * u ≤ (d n : ℝ) * (k : ℝ) ^ e_n := calc
      (1 / 4 : ℝ) * Real.log (k : ℝ) * u = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.log (k : ℝ)) * u := by ring
      _ ≤ (1 / 2 : ℝ) * ((d n : ℝ) * u) * u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdu_ge (by norm_num)) hu_pos.le
      _ = (d n : ℝ) * (u ^ 2 / 2) := by ring
      _ ≤ (d n : ℝ) * (k : ℝ) ^ e_n := mul_le_mul_of_nonneg_left hexp_u (Nat.cast_nonneg _)
    have h2 : (1 / 4 : ℝ) * ((1 / 400000 : ℝ) * Real.log (n : ℝ)) * ((125 * 10 ^ 10 : ℝ) * (K₀ : ℝ)) ≤
        (1 / 4 : ℝ) * Real.log (k : ℝ) * u :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlogk_400k (by norm_num : (0 : ℝ) ≤ 1 / 4))
        hu_ge (by positivity) (by positivity)
    have hdiv2 : (1 / 2 / 10800 : ℝ) ≤ Real.log 2 / 10800 := div_le_div_of_nonneg_right hlog2_half (by norm_num)
    have h3 : (1 / 2 / 10800 : ℝ) * ((1 / 4 : ℝ) * ((1 / 400000 : ℝ) * Real.log (n : ℝ)) *
          ((125 * 10 ^ 10 : ℝ) * (K₀ : ℝ))) ≤
        (Real.log 2 / 10800) * ((d n : ℝ) * (k : ℝ) ^ e_n) :=
      mul_le_mul hdiv2 (h2.trans h1) (by positivity) (by positivity)
    have h4 : 2 * (K₀ : ℝ) * Real.log (n : ℝ) <
        (1 / 2 / 10800 : ℝ) * ((1 / 4 : ℝ) * ((1 / 400000 : ℝ) * Real.log (n : ℝ)) *
          ((125 * 10 ^ 10 : ℝ) * (K₀ : ℝ))) := by
      linarith only [mul_pos hK₀_pos hL_pos]
    exact hexp_gap_to_nat (by linarith only [h3, h4]) hlb_exp

end PNP.RS17MonotoneApproxMajCircuitCore
