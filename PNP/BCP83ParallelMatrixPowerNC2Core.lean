/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BCP83MarkovLogSpaceCore

/-!
# Borodin–Cook–Pippenger (1983) Core: Parallel `NC²` Repeated-Squaring Circuits

This module formalizes concrete fan-in-2 arithmetic and Boolean DAG circuits with explicit `size`,
`depth`, and executable evaluators, and constructs the `O(log² n)`-depth, polynomial-size repeated
matrix-squaring circuits at the heart of Borodin, Cook, and Pippenger, *Parallel computation for
well-endowed rings and space-bounded probabilistic machines* (*Information and Control*
58(1–3):113–136, 1983, `doi:10.1016/s0019-9958(83)80060-6`).

## Main Components

1. **Fan-in-2 Arithmetic DAG Circuits (`ArithCirc R n m`):** Straight-line DAG circuits over an
   arbitrary commutative ring `R` with wire-routing (`wire`), sequential composition (`comp`),
   and parallel product (`par`, `parVec`), preserving exact evaluation, additive `size`, and
   additive/max `depth`.
2. **Parallel Ring Matrix Multiplication & Powering (`parMatMul`, `parMatPow2`, `parMatProdTree`,
   `parMatPow`):** Constructs division-free `O(log m)`-depth, `O(m³)`-size matrix multiplication
   and `O(k · log m)`-depth, `O(k · m³)`-size repeated squaring `M ↦ M^{2^k}` (plus balanced
   matrix-product trees and general binary-exponent matrix powering `M ↦ M^T`) over any
   commutative ring `R`.
3. **Fan-in-2 Boolean DAG Circuits (`BoolCirc n m`):** De Morgan basis `{const, not, and, or}`
   DAG circuits with both a clean structural semantics (`eval`) and a verified linear-time array
   evaluator (`evalFast`, `evalFast_eq_eval`) for fast kernel-checked execution.
4. **`O(log B)`-Depth Parallel Binary Arithmetic (`addPow2Circ`, `csa4to2Circ`, `csaReducePow2`,
   `parSumBoolCirc`, `parMulPow2Circ`, `parCmpPow2Circ`):**
   - 3-way recursive carry-select adder (`depth ≤ 3 r + 6`, `size ≤ 30 · 3^r ≤ 30 · (2^r)²`),
   - constant-depth 3-to-2 and 4-to-2 carry-save compressors (`depth ≤ 12`),
   - carry-save reduction tree + final carry-select adder (`depth = O(log L + log B)`),
   - parallel `2^r`-bit multiplication (`depth = O(log B)`, `size = O(B²)`), and
   - parallel `2^r`-bit equality/comparison (`depth = O(log B)`, `size = O(B)`).
5. **Boolean `NC²` Iterated Matrix Squaring (`parMatPow2Bool`, `parMatPow2Bool_natTransMat`):**
   Compiles `M ↦ M^{2^k}` on `2^r`-bit nonnegative integers into a pure fan-in-2 Boolean DAG
   circuit of depth `≤ k * (12 * clog₂ m + 18 * r + 13)` and polynomial size `O(k · m³ · (2^r)²)`.
   For a stochastic doubled transition matrix `2P = natTransMat M` at `r = k + 1` (`2^r = 2 · 2^k`),
   no intermediate product or sum ever overflows, yielding true `O(log² n)` Boolean depth.
-/

set_option autoImplicit false

namespace PNP.BCP83ParallelMatrixPowerNC2Core

open Finset BigOperators Matrix
open PNP.BCP83MarkovLogSpaceCore

/-! ## Section 1: Fan-in-2 Arithmetic DAG Circuits Over Any Commutative Ring -/

/-- A single fan-in-2 arithmetic gate over a ring `R`, referring to wire indices. -/
inductive ArithGate (R : Type*) : Type _
  | const : R → ArithGate R
  | add : ℕ → ℕ → ArithGate R
  | mul : ℕ → ℕ → ArithGate R
  | neg : ℕ → ArithGate R

/-- Well-formedness of an arithmetic gate: all input wire indices are strictly below `bound`. -/
def ArithGate.InputsLt {R : Type*} (bound : ℕ) : ArithGate R → Prop
  | .const _ => True
  | .add i j => i < bound ∧ j < bound
  | .mul i j => i < bound ∧ j < bound
  | .neg i => i < bound

/-- Evaluates a single arithmetic gate given a wire-value assignment `w`. -/
def ArithGate.evalWith {R : Type*} [Ring R] (w : ℕ → R) : ArithGate R → R
  | .const c => c
  | .add i j => w i + w j
  | .mul i j => w i * w j
  | .neg i => -w i

/-- Computes the depth of a single arithmetic gate given wire depths `d`. -/
def ArithGate.depthWith {R : Type*} (d : ℕ → ℕ) : ArithGate R → ℕ
  | .const _ => 0
  | .add i j => max (d i) (d j) + 1
  | .mul i j => max (d i) (d j) + 1
  | .neg i => d i + 1

/-- Remaps all wire indices inside an arithmetic gate by `f`. -/
def ArithGate.remap {R : Type*} (f : ℕ → ℕ) : ArithGate R → ArithGate R
  | .const c => .const c
  | .add i j => .add (f i) (f j)
  | .mul i j => .mul (f i) (f j)
  | .neg i => .neg (f i)

/-- Well-formedness of a reverse-ordered (newest-first) arithmetic gate list on `n` inputs:
each gate `g :: gs` only references wires `< n + gs.length`. -/
def ArithGatesWF {R : Type*} (n : ℕ) : List (ArithGate R) → Prop
  | [] => True
  | g :: gs => g.InputsLt (n + gs.length) ∧ ArithGatesWF n gs

/-- Evaluates wire `i` of a newest-first arithmetic gate list on `n` inputs `x`. -/
def arithEvalWire {R : Type*} [Ring R] (n : ℕ) (x : Fin n → R) :
    List (ArithGate R) → ℕ → R
  | [], i => if h : i < n then x ⟨i, h⟩ else 0
  | g :: gs, i =>
      let w := arithEvalWire n x gs
      if i = n + gs.length then g.evalWith w else w i

/-- Depth of wire `i` in a newest-first arithmetic gate list on `n` inputs (inputs have depth `0`). -/
def arithDepthWire {R : Type*} (n : ℕ) : List (ArithGate R) → ℕ → ℕ
  | [], _ => 0
  | g :: gs, i =>
      let d := arithDepthWire n gs
      if i = n + gs.length then g.depthWith d else d i

/-- A concrete fan-in-2 arithmetic DAG circuit over `R` with `n` input wires and `m` output wires. -/
structure ArithCirc (R : Type*) (n m : ℕ) where
  -- Newest-first list of fan-in-2 arithmetic gates.
  gates : List (ArithGate R)
  -- Output wire indices.
  out : Fin m → ℕ
  -- Every gate references strictly earlier wires.
  wf : ArithGatesWF n gates
  -- Every output index is a valid wire `< n + gates.length`.
  out_lt : ∀ i : Fin m, out i < n + gates.length

/-- Gate count (size) of an arithmetic DAG circuit. -/
def ArithCirc.size {R : Type*} {n m : ℕ} (C : ArithCirc R n m) : ℕ :=
  C.gates.length

/-- Output depth of an arithmetic DAG circuit (maximum wire depth over all outputs). -/
def ArithCirc.depth {R : Type*} {n m : ℕ} (C : ArithCirc R n m) : ℕ :=
  Finset.univ.sup fun i : Fin m => arithDepthWire n C.gates (C.out i)

/-- Evaluates an arithmetic DAG circuit on input vector `x : Fin n → R`. -/
def ArithCirc.eval {R : Type*} [Ring R] {n m : ℕ} (C : ArithCirc R n m) (x : Fin n → R) :
    Fin m → R :=
  fun i => arithEvalWire n x C.gates (C.out i)

private theorem arithEvalWire_append_of_lt {R : Type*} [Ring R] {n : ℕ} (x : Fin n → R)
    (gs₂ gs₁ : List (ArithGate R)) {i : ℕ} (hi : i < n + gs₁.length) :
    arithEvalWire n x (gs₂ ++ gs₁) i = arithEvalWire n x gs₁ i := by
  induction gs₂ with
  | nil => rfl
  | cons g gs₂ ih =>
      simp only [List.cons_append, arithEvalWire, List.length_append]
      have hne : i ≠ n + (gs₂.length + gs₁.length) := by omega
      simp only [hne, ↓reduceIte]
      exact ih

private theorem arithDepthWire_append_of_lt {R : Type*} {n : ℕ}
    (gs₂ gs₁ : List (ArithGate R)) {i : ℕ} (hi : i < n + gs₁.length) :
    arithDepthWire n (gs₂ ++ gs₁) i = arithDepthWire n gs₁ i := by
  induction gs₂ with
  | nil => rfl
  | cons g gs₂ ih =>
      simp only [List.cons_append, arithDepthWire, List.length_append]
      have hne : i ≠ n + (gs₂.length + gs₁.length) := by omega
      simp only [hne, ↓reduceIte]
      exact ih

/-- Wire-index remapping helper for grafting a `k`-input subcircuit onto base offset `base`
with input wire map `inp : Fin k → ℕ`. -/
def remapWire (k base : ℕ) (inp : Fin k → ℕ) (w : ℕ) : ℕ :=
  if h : w < k then inp ⟨w, h⟩ else base + (w - k)

private theorem arithGate_evalWith_remap {R : Type*} [Ring R] (f : ℕ → ℕ) (w : ℕ → R)
    (g : ArithGate R) :
    (g.remap f).evalWith w = g.evalWith (fun i => w (f i)) := by
  cases g <;> rfl

private theorem arithGate_evalWith_congr {R : Type*} [Ring R] {b : ℕ} {w₁ w₂ : ℕ → R}
    {g : ArithGate R} (hg : g.InputsLt b) (heq : ∀ i < b, w₁ i = w₂ i) :
    g.evalWith w₁ = g.evalWith w₂ := by
  cases g with
  | const c => rfl
  | add i j => simp only [ArithGate.evalWith, heq i hg.1, heq j hg.2]
  | mul i j => simp only [ArithGate.evalWith, heq i hg.1, heq j hg.2]
  | neg i => simp only [ArithGate.evalWith, heq i hg]

private theorem arithGate_depthWith_le {R : Type*} {b D : ℕ} {d₁ d₂ : ℕ → ℕ}
    {g : ArithGate R} (hg : g.InputsLt b) (hle : ∀ i < b, d₁ i ≤ d₂ i + D) :
    g.depthWith d₁ ≤ g.depthWith d₂ + D := by
  cases g with
  | const c => simp [ArithGate.depthWith]
  | add i j => simp only [ArithGate.depthWith]; have := hle i hg.1; have := hle j hg.2; omega
  | mul i j => simp only [ArithGate.depthWith]; have := hle i hg.1; have := hle j hg.2; omega
  | neg i => simp only [ArithGate.depthWith]; have := hle i hg; omega

private theorem arithGate_inputsLt_remap {R : Type*} {k base len : ℕ} {inp : Fin k → ℕ}
    (hinp : ∀ j : Fin k, inp j < base) {g : ArithGate R} (hg : g.InputsLt (k + len)) :
    (g.remap (remapWire k base inp)).InputsLt (base + len) := by
  have hlt : ∀ w, w < k + len → remapWire k base inp w < base + len := by
    intro w hw
    unfold remapWire
    split_ifs with h
    · exact Nat.lt_of_lt_of_le (hinp ⟨w, h⟩) (Nat.le_add_right _ _)
    · omega
  cases g with
  | const c => trivial
  | add i j => exact ⟨hlt i hg.1, hlt j hg.2⟩
  | mul i j => exact ⟨hlt i hg.1, hlt j hg.2⟩
  | neg i => exact hlt i hg

private theorem arithGraft_props {R : Type*} [Ring R] {n k : ℕ} (x : Fin n → R)
    (gs₁ gs₂ : List (ArithGate R)) (inp : Fin k → ℕ) (D : ℕ)
    (hwf₁ : ArithGatesWF n gs₁) (hwf₂ : ArithGatesWF k gs₂)
    (hinp : ∀ j : Fin k, inp j < n + gs₁.length)
    (hD : ∀ j : Fin k, arithDepthWire n gs₁ (inp j) ≤ D) :
    let σ := remapWire k (n + gs₁.length) inp
    let gs' := gs₂.map (ArithGate.remap σ) ++ gs₁
    ArithGatesWF n gs' ∧
      (∀ w < k + gs₂.length,
        arithEvalWire n x gs' (σ w) =
          arithEvalWire k (fun j => arithEvalWire n x gs₁ (inp j)) gs₂ w) ∧
      (∀ w < k + gs₂.length,
        arithDepthWire n gs' (σ w) ≤ arithDepthWire k gs₂ w + D) := by
  induction gs₂ with
  | nil =>
      refine ⟨hwf₁, ?_, ?_⟩
      · intro w hw
        simp only [List.length_nil, Nat.add_zero] at hw
        simp only [List.map_nil, List.nil_append, arithEvalWire, hw, ↓reduceDIte, remapWire]
      · intro w hw
        simp only [List.length_nil, Nat.add_zero] at hw
        simp only [List.map_nil, List.nil_append, arithDepthWire, Nat.zero_add, remapWire, hw,
          ↓reduceDIte]
        exact hD ⟨w, hw⟩
  | cons g gs₂ ih =>
      obtain ⟨hg, hwf₂'⟩ := hwf₂
      obtain ⟨hwf', heval', hdepth'⟩ := ih hwf₂'
      let σ := remapWire k (n + gs₁.length) inp
      have hlen : (gs₂.map (ArithGate.remap σ) ++ gs₁).length = gs₂.length + gs₁.length := by
        simp
      have hwf_cons : ArithGatesWF n ((g.remap σ) :: (gs₂.map (ArithGate.remap σ) ++ gs₁)) := by
        refine ⟨?_, hwf'⟩
        rw [hlen, ← Nat.add_assoc, show n + gs₂.length + gs₁.length = (n + gs₁.length) + gs₂.length
          by omega]
        exact arithGate_inputsLt_remap hinp hg
      refine ⟨hwf_cons, ?_, ?_⟩
      · intro w hw
        simp only [List.map_cons, List.cons_append, arithEvalWire, List.length_append,
          List.length_map]
        by_cases hweq : w = k + gs₂.length
        · subst hweq
          have hσ : remapWire k (n + gs₁.length) inp (k + gs₂.length) =
              n + (gs₂.length + gs₁.length) := by
            unfold remapWire; have hnot : ¬(k + gs₂.length < k) := by omega
            simp only [hnot, ↓reduceDIte]; omega
          simp only [hσ, ↓reduceIte]; rw [arithGate_evalWith_remap]
          exact arithGate_evalWith_congr hg (fun i hi => heval' i hi)
        · have hwlt : w < k + gs₂.length := by simp only [List.length_cons] at hw; omega
          have hσne : remapWire k (n + gs₁.length) inp w ≠ n + (gs₂.length + gs₁.length) := by
            unfold remapWire; split_ifs with h
            · have := hinp ⟨w, h⟩; omega
            · omega
          simp only [hσne, hweq, ↓reduceIte]; exact heval' w hwlt
      · intro w hw
        simp only [List.map_cons, List.cons_append, arithDepthWire, List.length_append,
          List.length_map]
        by_cases hweq : w = k + gs₂.length
        · subst hweq
          have hσ : remapWire k (n + gs₁.length) inp (k + gs₂.length) =
              n + (gs₂.length + gs₁.length) := by
            unfold remapWire; have hnot : ¬(k + gs₂.length < k) := by omega
            simp only [hnot, ↓reduceDIte]; omega
          simp only [hσ, ↓reduceIte]
          have hremap_d : (g.remap σ).depthWith (arithDepthWire n (gs₂.map (ArithGate.remap σ) ++ gs₁)) =
              g.depthWith (fun i => arithDepthWire n (gs₂.map (ArithGate.remap σ) ++ gs₁) (σ i)) := by
            cases g <;> rfl
          rw [hremap_d]; exact arithGate_depthWith_le hg (fun i hi => hdepth' i hi)
        · have hwlt : w < k + gs₂.length := by simp only [List.length_cons] at hw; omega
          have hσne : remapWire k (n + gs₁.length) inp w ≠ n + (gs₂.length + gs₁.length) := by
            unfold remapWire; split_ifs with h
            · have := hinp ⟨w, h⟩; omega
            · omega
          simp only [hσne, hweq, ↓reduceIte]; exact hdepth' w hwlt

/-- Pure wire-routing arithmetic circuit with `0` gates and depth `0`. -/
def ArithCirc.wire {R : Type*} {n m : ℕ} (f : Fin m → Fin n) : ArithCirc R n m where
  gates := []
  out i := (f i).1
  wf := trivial
  out_lt i := by simp [(f i).2]

/-- Evaluation of `ArithCirc.wire`. -/
@[simp] theorem ArithCirc.eval_wire {R : Type*} [Ring R] {n m : ℕ} (f : Fin m → Fin n)
    (x : Fin n → R) (i : Fin m) : (ArithCirc.wire (R := R) f).eval x i = x (f i) := by
  simp [ArithCirc.eval, ArithCirc.wire, arithEvalWire]

/-- Size of `ArithCirc.wire` is `0`. -/
@[simp] theorem ArithCirc.size_wire {R : Type*} {n m : ℕ} (f : Fin m → Fin n) :
    (ArithCirc.wire (R := R) f).size = 0 := rfl

/-- Depth of `ArithCirc.wire` is `0`. -/
@[simp] theorem ArithCirc.depth_wire {R : Type*} {n m : ℕ} (f : Fin m → Fin n) :
    (ArithCirc.wire (R := R) f).depth = 0 := by
  simp [ArithCirc.depth, ArithCirc.wire, arithDepthWire]

/-- Single-gate arithmetic circuit producing one constant `c : R` (`size = 1`, `depth = 0`). -/
def ArithCirc.const1 {R : Type*} (n : ℕ) (c : R) : ArithCirc R n 1 where
  gates := [.const c]
  out _ := n
  wf := ⟨trivial, trivial⟩
  out_lt _ := by simp

/-- Evaluation of `ArithCirc.const1`. -/
@[simp] theorem ArithCirc.eval_const1 {R : Type*} [Ring R] (n : ℕ) (c : R) (x : Fin n → R)
    (i : Fin 1) : (ArithCirc.const1 n c).eval x i = c := by
  simp [ArithCirc.eval, ArithCirc.const1, arithEvalWire, ArithGate.evalWith]

/-- Depth of `ArithCirc.const1` is `0`. -/
@[simp] theorem ArithCirc.depth_const1 {R : Type*} (n : ℕ) (c : R) :
    (ArithCirc.const1 n c).depth = 0 := by
  simp [ArithCirc.depth, ArithCirc.const1, arithDepthWire, ArithGate.depthWith]

/-- Size of `ArithCirc.const1` is `1`. -/
@[simp] theorem ArithCirc.size_const1 {R : Type*} (n : ℕ) (c : R) :
    (ArithCirc.const1 n c).size = 1 := rfl

/-- Single binary addition gate `x₀ + x₁` (`size = 1`, `depth = 1`). -/
def ArithCirc.add2 (R : Type*) : ArithCirc R 2 1 where
  gates := [.add 0 1]
  out _ := 2
  wf := ⟨⟨by omega, by omega⟩, trivial⟩
  out_lt _ := by simp

/-- Single binary multiplication gate `x₀ * x₁` (`size = 1`, `depth = 1`). -/
def ArithCirc.mul2 (R : Type*) : ArithCirc R 2 1 where
  gates := [.mul 0 1]
  out _ := 2
  wf := ⟨⟨by omega, by omega⟩, trivial⟩
  out_lt _ := by simp

/-- Single unary negation gate `-x₀` (`size = 1`, `depth = 1`). -/
def ArithCirc.neg1 (R : Type*) : ArithCirc R 1 1 where
  gates := [.neg 0]
  out _ := 1
  wf := ⟨by simp [ArithGate.InputsLt], trivial⟩
  out_lt _ := by simp

/-- Exact evaluation of `ArithCirc.add2`. -/
@[simp] theorem ArithCirc.eval_add2 {R : Type*} [Ring R] (x : Fin 2 → R) (i : Fin 1) :
    (ArithCirc.add2 R).eval x i = x 0 + x 1 := by
  simp [ArithCirc.eval, ArithCirc.add2, arithEvalWire, ArithGate.evalWith]

/-- Exact evaluation of `ArithCirc.mul2`. -/
@[simp] theorem ArithCirc.eval_mul2 {R : Type*} [Ring R] (x : Fin 2 → R) (i : Fin 1) :
    (ArithCirc.mul2 R).eval x i = x 0 * x 1 := by
  simp [ArithCirc.eval, ArithCirc.mul2, arithEvalWire, ArithGate.evalWith]

/-- Exact evaluation of `ArithCirc.neg1`. -/
@[simp] theorem ArithCirc.eval_neg1 {R : Type*} [Ring R] (x : Fin 1 → R) (i : Fin 1) :
    (ArithCirc.neg1 R).eval x i = -x 0 := by
  simp [ArithCirc.eval, ArithCirc.neg1, arithEvalWire, ArithGate.evalWith]

/-- Depth of `ArithCirc.add2` is `1`. -/
@[simp] theorem ArithCirc.depth_add2 (R : Type*) : (ArithCirc.add2 R).depth = 1 := by
  simp [ArithCirc.depth, ArithCirc.add2, arithDepthWire, ArithGate.depthWith]

/-- Depth of `ArithCirc.mul2` is `1`. -/
@[simp] theorem ArithCirc.depth_mul2 (R : Type*) : (ArithCirc.mul2 R).depth = 1 := by
  simp [ArithCirc.depth, ArithCirc.mul2, arithDepthWire, ArithGate.depthWith]

/-- Depth of `ArithCirc.neg1` is `1`. -/
@[simp] theorem ArithCirc.depth_neg1 (R : Type*) : (ArithCirc.neg1 R).depth = 1 := by
  simp [ArithCirc.depth, ArithCirc.neg1, arithDepthWire, ArithGate.depthWith]

/-- Sequential composition `C₁ ≫ C₂` of arithmetic DAG circuits. -/
def ArithCirc.comp {R : Type*} [Ring R] {n k m : ℕ} (C₁ : ArithCirc R n k)
    (C₂ : ArithCirc R k m) : ArithCirc R n m where
  gates := C₂.gates.map (ArithGate.remap (remapWire k (n + C₁.gates.length) C₁.out)) ++ C₁.gates
  out i := remapWire k (n + C₁.gates.length) C₁.out (C₂.out i)
  wf := (arithGraft_props (fun _ => 0) C₁.gates C₂.gates C₁.out C₁.depth C₁.wf C₂.wf C₁.out_lt
    (fun j => Finset.le_sup (f := fun j => arithDepthWire n C₁.gates (C₁.out j))
      (Finset.mem_univ j))).1
  out_lt i := by
    have ho := C₂.out_lt i
    simp only [List.length_append, List.length_map]
    unfold remapWire
    split_ifs with h
    · have := C₁.out_lt ⟨C₂.out i, h⟩; omega
    · omega

/-- Exact semantics of sequential composition `ArithCirc.comp`. -/
@[simp] theorem ArithCirc.eval_comp {R : Type*} [Ring R] {n k m : ℕ} (C₁ : ArithCirc R n k)
    (C₂ : ArithCirc R k m) (x : Fin n → R) (i : Fin m) :
    (C₁.comp C₂).eval x i = C₂.eval (C₁.eval x) i := by
  have h := (arithGraft_props x C₁.gates C₂.gates C₁.out C₁.depth C₁.wf C₂.wf C₁.out_lt
    (fun j => Finset.le_sup (f := fun j => arithDepthWire n C₁.gates (C₁.out j))
      (Finset.mem_univ j))).2.1 (C₂.out i) (C₂.out_lt i)
  exact h

/-- Exact size of sequential composition `ArithCirc.comp`. -/
@[simp] theorem ArithCirc.size_comp {R : Type*} [Ring R] {n k m : ℕ} (C₁ : ArithCirc R n k)
    (C₂ : ArithCirc R k m) : (C₁.comp C₂).size = C₁.size + C₂.size := by
  simp [ArithCirc.size, ArithCirc.comp, Nat.add_comm]

/-- Depth bound for sequential composition `ArithCirc.comp`. -/
theorem ArithCirc.depth_comp_le {R : Type*} [Ring R] {n k m : ℕ} (C₁ : ArithCirc R n k)
    (C₂ : ArithCirc R k m) : (C₁.comp C₂).depth ≤ C₁.depth + C₂.depth := by
  unfold ArithCirc.depth
  refine Finset.sup_le fun i _ => ?_
  have h := (arithGraft_props (fun _ => 0) C₁.gates C₂.gates C₁.out C₁.depth C₁.wf C₂.wf C₁.out_lt
    (fun j => Finset.le_sup (f := fun j => arithDepthWire n C₁.gates (C₁.out j))
      (Finset.mem_univ j))).2.2 (C₂.out i) (C₂.out_lt i)
  have h2 : arithDepthWire k C₂.gates (C₂.out i) ≤ C₂.depth :=
    Finset.le_sup (f := fun j => arithDepthWire k C₂.gates (C₂.out j)) (Finset.mem_univ i)
  calc arithDepthWire n (C₁.comp C₂).gates ((C₁.comp C₂).out i)
      ≤ arithDepthWire k C₂.gates (C₂.out i) + C₁.depth := h
    _ ≤ C₂.depth + C₁.depth := Nat.add_le_add_right h2 C₁.depth
    _ = C₁.depth + C₂.depth := Nat.add_comm _ _

/-- Parallel product of two arithmetic DAG circuits sharing the same `n` input wires. -/
def ArithCirc.par {R : Type*} [Ring R] {n m₁ m₂ : ℕ} (C₁ : ArithCirc R n m₁)
    (C₂ : ArithCirc R n m₂) : ArithCirc R n (m₁ + m₂) where
  gates := C₂.gates.map (ArithGate.remap (remapWire n (n + C₁.gates.length) Fin.val)) ++ C₁.gates
  out i :=
    if h : i.1 < m₁ then
      C₁.out ⟨i.1, h⟩
    else
      remapWire n (n + C₁.gates.length) Fin.val (C₂.out ⟨i.1 - m₁, by omega⟩)
  wf := (arithGraft_props (fun _ => 0) C₁.gates C₂.gates Fin.val 0 C₁.wf C₂.wf
    (fun j => Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _))
    (fun j => by
      have h0 := arithDepthWire_append_of_lt (R := R) C₁.gates [] j.2
      simp only [List.append_nil, arithDepthWire] at h0
      omega)).1
  out_lt i := by
    simp only [List.length_append, List.length_map]
    split_ifs with h
    · have := C₁.out_lt ⟨i.1, h⟩; omega
    · have ho := C₂.out_lt ⟨i.1 - m₁, by omega⟩
      unfold remapWire
      split_ifs with h2
      · omega
      · omega

/-- Evaluation of `ArithCirc.par` on the left output block (`i < m₁`). -/
theorem ArithCirc.eval_par_left {R : Type*} [Ring R] {n m₁ m₂ : ℕ} (C₁ : ArithCirc R n m₁)
    (C₂ : ArithCirc R n m₂) (x : Fin n → R) (i : Fin (m₁ + m₂)) (hi : i.1 < m₁) :
    (C₁.par C₂).eval x i = C₁.eval x ⟨i.1, hi⟩ := by
  simp only [ArithCirc.eval, ArithCirc.par, hi, ↓reduceDIte]
  exact arithEvalWire_append_of_lt x _ C₁.gates (C₁.out_lt ⟨i.1, hi⟩)

/-- Evaluation of `ArithCirc.par` on the right output block (`m₁ ≤ i`). -/
theorem ArithCirc.eval_par_right {R : Type*} [Ring R] {n m₁ m₂ : ℕ} (C₁ : ArithCirc R n m₁)
    (C₂ : ArithCirc R n m₂) (x : Fin n → R) (i : Fin (m₁ + m₂)) (hi : ¬i.1 < m₁) :
    (C₁.par C₂).eval x i = C₂.eval x ⟨i.1 - m₁, by omega⟩ := by
  simp only [ArithCirc.eval, ArithCirc.par, hi, ↓reduceDIte]
  have h := (arithGraft_props x C₁.gates C₂.gates Fin.val 0 C₁.wf C₂.wf
    (fun j => Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _))
    (fun j => by
      have h0 := arithDepthWire_append_of_lt (R := R) C₁.gates [] j.2
      simp only [List.append_nil, arithDepthWire] at h0
      omega)).2.1 (C₂.out ⟨i.1 - m₁, by omega⟩) (C₂.out_lt _)
  rw [h]
  congr 1
  ext j
  have h0 := arithEvalWire_append_of_lt x C₁.gates [] j.2
  simpa [arithEvalWire] using h0

/-- Exact size of `ArithCirc.par`. -/
@[simp] theorem ArithCirc.size_par {R : Type*} [Ring R] {n m₁ m₂ : ℕ} (C₁ : ArithCirc R n m₁)
    (C₂ : ArithCirc R n m₂) : (C₁.par C₂).size = C₁.size + C₂.size := by
  simp [ArithCirc.size, ArithCirc.par, Nat.add_comm]

/-- Depth bound of `ArithCirc.par`: `max C₁.depth C₂.depth`. -/
theorem ArithCirc.depth_par_le {R : Type*} [Ring R] {n m₁ m₂ : ℕ} (C₁ : ArithCirc R n m₁)
    (C₂ : ArithCirc R n m₂) : (C₁.par C₂).depth ≤ max C₁.depth C₂.depth := by
  unfold ArithCirc.depth
  refine Finset.sup_le fun i _ => ?_
  dsimp only [ArithCirc.par]
  split_ifs with hi
  · rw [arithDepthWire_append_of_lt _ C₁.gates (C₁.out_lt ⟨i.1, hi⟩)]
    exact le_trans (Finset.le_sup (f := fun j => arithDepthWire n C₁.gates (C₁.out j))
      (Finset.mem_univ (⟨i.1, hi⟩ : Fin m₁))) (le_max_left _ _)
  · have h := (arithGraft_props (fun _ => 0) C₁.gates C₂.gates Fin.val 0 C₁.wf C₂.wf
      (fun j => Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _))
      (fun j => by
        have h0 := arithDepthWire_append_of_lt (R := R) C₁.gates [] j.2
        simp only [List.append_nil, arithDepthWire] at h0
        omega)).2.2 (C₂.out ⟨i.1 - m₁, by omega⟩) (C₂.out_lt _)
    have h2 : arithDepthWire n C₂.gates (C₂.out ⟨i.1 - m₁, by omega⟩) ≤ C₂.depth :=
      Finset.le_sup (f := fun j => arithDepthWire n C₂.gates (C₂.out j))
        (Finset.mem_univ (⟨i.1 - m₁, by omega⟩ : Fin m₂))
    rw [Nat.add_zero] at h
    exact le_trans (le_trans h h2) (le_max_right _ _)

/-- Reindexes the outputs of an arithmetic circuit along an explicit equality `m₁ = m₂`
with zero gates and zero depth overhead. -/
def ArithCirc.castOut {R : Type*} {n m₁ m₂ : ℕ} (h : m₁ = m₂) (C : ArithCirc R n m₁) :
    ArithCirc R n m₂ :=
  h ▸ C

/-- Evaluation of `ArithCirc.castOut`. -/
@[simp] theorem ArithCirc.eval_castOut {R : Type*} [Ring R] {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (C : ArithCirc R n m₁) (x : Fin n → R) (k : Fin m₂) :
    (ArithCirc.castOut h C).eval x k = C.eval x ⟨k.1, h ▸ k.2⟩ := by
  cases h; rfl

/-- Size of `ArithCirc.castOut`. -/
@[simp] theorem ArithCirc.size_castOut {R : Type*} {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (C : ArithCirc R n m₁) : (ArithCirc.castOut h C).size = C.size := by
  cases h; rfl

/-- Depth of `ArithCirc.castOut`. -/
@[simp] theorem ArithCirc.depth_castOut {R : Type*} {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (C : ArithCirc R n m₁) : (ArithCirc.castOut h C).depth = C.depth := by
  cases h; rfl

/-- Indexed parallel fan-out of `r` arithmetic circuits `Cs : Fin r → ArithCirc R n 1`,
producing an `r`-output circuit with size `∑ i, (Cs i).size` and depth `≤ sup_i (Cs i).depth`. -/
def ArithCirc.parVec {R : Type*} [Ring R] {n : ℕ} :
    ∀ {r : ℕ}, (Fin r → ArithCirc R n 1) → ArithCirc R n r
  | 0, _ => { gates := [], out := Fin.elim0, wf := trivial, out_lt := fun i => Fin.elim0 i }
  | r + 1, Cs =>
      (ArithCirc.parVec (fun i : Fin r => Cs i.castSucc)).par (Cs (Fin.last r))

/-- Exact evaluation of `ArithCirc.parVec`. -/
theorem ArithCirc.eval_parVec {R : Type*} [Ring R] {n : ℕ} :
    ∀ {r : ℕ} (Cs : Fin r → ArithCirc R n 1) (x : Fin n → R) (i : Fin r),
      (ArithCirc.parVec Cs).eval x i = (Cs i).eval x 0
  | 0, _, _, i => Fin.elim0 i
  | r + 1, Cs, x, i => by
      dsimp only [ArithCirc.parVec]
      by_cases hi : i.1 < r
      · rw [ArithCirc.eval_par_left _ _ x i hi, ArithCirc.eval_parVec]
        rfl
      · rw [ArithCirc.eval_par_right _ _ x i hi]
        have hiEq : i = Fin.last r := Fin.ext (by have := i.2; simp [Fin.last]; omega)
        subst hiEq
        congr 1; exact Fin.ext (by simp)

/-- Exact size of `ArithCirc.parVec`. -/
theorem ArithCirc.size_parVec {R : Type*} [Ring R] {n : ℕ} :
    ∀ {r : ℕ} (Cs : Fin r → ArithCirc R n 1),
      (ArithCirc.parVec Cs).size = ∑ i : Fin r, (Cs i).size
  | 0, _ => rfl
  | r + 1, Cs => by
      simp only [ArithCirc.parVec, ArithCirc.size_par, ArithCirc.size_parVec,
        Fin.sum_univ_castSucc]

/-- Depth bound of `ArithCirc.parVec`: if every component has depth `≤ D`, the parallel vector
has depth `≤ D`. -/
theorem ArithCirc.depth_parVec_le {R : Type*} [Ring R] {n D : ℕ} :
    ∀ {r : ℕ} (Cs : Fin r → ArithCirc R n 1),
      (∀ i : Fin r, (Cs i).depth ≤ D) → (ArithCirc.parVec Cs).depth ≤ D
  | 0, _, _ => by simp [ArithCirc.parVec, ArithCirc.depth]
  | r + 1, Cs, hD => by
      dsimp only [ArithCirc.parVec]
      refine le_trans (ArithCirc.depth_par_le _ _) (max_le ?_ (hD (Fin.last r)))
      exact ArithCirc.depth_parVec_le _ (fun i => hD i.castSucc)

/-! ## Section 2: Parallel Matrix Multiplication & Repeated Squaring Over Any Commutative Ring -/

/-- Balanced binary addition tree over `2 ^ d` inputs in any commutative ring `R`
(`depth ≤ d`, `size = 2^d - 1`). -/
def arithAddTree (R : Type*) [Ring R] : ∀ d : ℕ, ArithCirc R (2 ^ d) 1
  | 0 => ArithCirc.wire (fun _ => 0)
  | d + 1 =>
      let leftWire : ArithCirc R (2 ^ (d + 1)) (2 ^ d) :=
        ArithCirc.wire (fun i => ⟨i.1, by rw [pow_succ]; omega⟩)
      let rightWire : ArithCirc R (2 ^ (d + 1)) (2 ^ d) :=
        ArithCirc.wire (fun i => ⟨2 ^ d + i.1, by rw [pow_succ]; omega⟩)
      let both := (leftWire.comp (arithAddTree R d)).par (rightWire.comp (arithAddTree R d))
      both.comp (ArithCirc.add2 R)

/-- Exact evaluation of `arithAddTree`: sums all `2 ^ d` inputs. -/
theorem arithAddTree_eval {R : Type*} [CommRing R] :
    ∀ (d : ℕ) (x : Fin (2 ^ d) → R),
      (arithAddTree R d).eval x 0 = ∑ i : Fin (2 ^ d), x i
  | 0, x => by
      simp [arithAddTree]
  | d + 1, x => by
      dsimp only [arithAddTree]
      rw [ArithCirc.eval_comp, ArithCirc.eval_add2]
      have h0 : (0 : Fin 2).1 < 1 := by omega
      have h1 : ¬(1 : Fin 2).1 < 1 := by omega
      rw [ArithCirc.eval_par_left _ _ _ 0 h0, ArithCirc.eval_par_right _ _ _ 1 h1]
      have h0' : (⟨(0 : Fin 2).1, h0⟩ : Fin 1) = 0 := rfl
      have h1' : (⟨(1 : Fin 2).1 - 1, by omega⟩ : Fin 1) = 0 := rfl
      rw [h0', h1', ArithCirc.eval_comp, ArithCirc.eval_comp, arithAddTree_eval d, arithAddTree_eval d]
      simp only [ArithCirc.eval_wire]
      have hsplit : ∑ i : Fin (2 ^ (d + 1)), x i =
          (∑ i : Fin (2 ^ d), x ⟨i.1, by rw [pow_succ]; omega⟩) +
          (∑ i : Fin (2 ^ d), x ⟨2 ^ d + i.1, by rw [pow_succ]; omega⟩) := by
        have hcast : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
        let e : Fin (2 ^ d + 2 ^ d) ≃ Fin (2 ^ (d + 1)) := finCongr hcast.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_add]
        rfl
      exact hsplit.symm

/-- Depth bound of `arithAddTree`: `depth ≤ d`. -/
theorem arithAddTree_depth_le {R : Type*} [Ring R] :
    ∀ d : ℕ, (arithAddTree R d).depth ≤ d
  | 0 => by simp [arithAddTree]
  | d + 1 => by
      dsimp only [arithAddTree]
      refine le_trans (ArithCirc.depth_comp_le _ _) ?_
      rw [ArithCirc.depth_add2]
      refine Nat.add_le_add_right (le_trans (ArithCirc.depth_par_le _ _) (max_le ?_ ?_)) 1
      · refine le_trans (ArithCirc.depth_comp_le _ _) ?_
        simp only [ArithCirc.depth_wire, Nat.zero_add]; exact arithAddTree_depth_le d
      · refine le_trans (ArithCirc.depth_comp_le _ _) ?_
        simp only [ArithCirc.depth_wire, Nat.zero_add]; exact arithAddTree_depth_le d

/-- Exact size of `arithAddTree`: `(arithAddTree R d).size = 2 ^ d - 1`. -/
theorem arithAddTree_size_eq {R : Type*} [Ring R] :
    ∀ d : ℕ, (arithAddTree R d).size = 2 ^ d - 1
  | 0 => by simp [arithAddTree]
  | d + 1 => by
      dsimp only [arithAddTree]
      simp only [ArithCirc.size_comp, ArithCirc.size_par, ArithCirc.size_wire, Nat.zero_add]
      have ih := arithAddTree_size_eq (R := R) d
      have hadd : (ArithCirc.add2 R).size = 1 := rfl
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      rw [ih, hadd, pow_succ]
      omega

/-- Parallel sum of `m` elements of `R` via zero-padding to `2 ^ (Nat.clog 2 m)` and
`arithAddTree` (`depth ≤ Nat.clog 2 m`, `size ≤ 4 * m + 2`). -/
def arithSumCirc (R : Type*) [Ring R] (m : ℕ) : ArithCirc R m 1 :=
  let d := Nat.clog 2 m
  let pad : ArithCirc R m (2 ^ d) :=
    ArithCirc.parVec fun i : Fin (2 ^ d) =>
      if h : i.1 < m then ArithCirc.wire (fun _ => ⟨i.1, h⟩) else ArithCirc.const1 m 0
  pad.comp (arithAddTree R d)

/-- Exact evaluation of `arithSumCirc`: sums all `m` inputs. -/
theorem arithSumCirc_eval {R : Type*} [CommRing R] (m : ℕ) (x : Fin m → R) :
    (arithSumCirc R m).eval x 0 = ∑ i : Fin m, x i := by
  dsimp only [arithSumCirc]
  rw [ArithCirc.eval_comp, arithAddTree_eval]
  have hm_le : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by omega) m
  have hterm : ∀ i : Fin (2 ^ Nat.clog 2 m),
      (ArithCirc.parVec fun j : Fin (2 ^ Nat.clog 2 m) =>
        if h : j.1 < m then ArithCirc.wire (fun _ => ⟨j.1, h⟩) else ArithCirc.const1 m 0).eval x i =
        if h : i.1 < m then x ⟨i.1, h⟩ else 0 := by
    intro i
    rw [ArithCirc.eval_parVec]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_filter_of_ne (p := fun i : Fin (2 ^ Nat.clog 2 m) => i.1 < m) (by
    intro i _ hne; by_contra h; simp [h] at hne)]
  symm
  refine Finset.sum_bij (fun i _ => ⟨i.1, Nat.lt_of_lt_of_le i.2 hm_le⟩) ?_ ?_ ?_ ?_
  · intro i _; simp [i.2]
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _; simp [i.2]

/-- Depth bound of `arithSumCirc`: `depth ≤ Nat.clog 2 m`. -/
theorem arithSumCirc_depth_le {R : Type*} [Ring R] (m : ℕ) :
    (arithSumCirc R m).depth ≤ Nat.clog 2 m := by
  dsimp only [arithSumCirc]
  refine le_trans (ArithCirc.depth_comp_le _ _) ?_
  have hpad : (ArithCirc.parVec (R := R) (n := m) fun i : Fin (2 ^ Nat.clog 2 m) =>
      if h : i.1 < m then ArithCirc.wire (fun _ => ⟨i.1, h⟩) else ArithCirc.const1 m 0).depth ≤ 0 := by
    refine ArithCirc.depth_parVec_le _ fun i => ?_
    split_ifs <;> simp
  have ht := arithAddTree_depth_le (R := R) (Nat.clog 2 m)
  omega

/-- Auxiliary bound: `2 ^ Nat.clog 2 m ≤ 2 * m + 1` for every `m : ℕ`. -/
theorem pow_clog_two_le (m : ℕ) : 2 ^ Nat.clog 2 m ≤ 2 * m + 1 := by
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · have hpos : 0 < Nat.clog 2 (m + 1 + 1) := Nat.clog_pos (by omega) (by omega)
      have hlt : 2 ^ (Nat.clog 2 (m + 1 + 1) - 1) < m + 1 + 1 := by
        by_contra hge
        have hle : m + 1 + 1 ≤ 2 ^ (Nat.clog 2 (m + 1 + 1) - 1) := by omega
        have hc := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hle
        omega
      have hpow : 2 ^ Nat.clog 2 (m + 1 + 1) = 2 * 2 ^ (Nat.clog 2 (m + 1 + 1) - 1) := by
        cases hc : Nat.clog 2 (m + 1 + 1) with
        | zero => omega
        | succ c => simp [pow_succ']
      rw [hpow]; omega

/-- Size bound of `arithSumCirc`: `size ≤ 4 * m + 2`. -/
theorem arithSumCirc_size_le {R : Type*} [Ring R] (m : ℕ) :
    (arithSumCirc R m).size ≤ 4 * m + 2 := by
  dsimp only [arithSumCirc]
  rw [ArithCirc.size_comp, ArithCirc.size_parVec, arithAddTree_size_eq]
  have hpow := pow_clog_two_le m
  have hsum : ∑ i : Fin (2 ^ Nat.clog 2 m),
      (if h : i.1 < m then ArithCirc.wire (R := R) (fun _ => ⟨i.1, h⟩)
       else ArithCirc.const1 m 0).size ≤ 2 ^ Nat.clog 2 m := by
    calc ∑ i : Fin (2 ^ Nat.clog 2 m),
          (if h : i.1 < m then ArithCirc.wire (R := R) (fun _ => ⟨i.1, h⟩)
           else ArithCirc.const1 m 0).size
        ≤ ∑ _i : Fin (2 ^ Nat.clog 2 m), 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs <;> simp
      _ = 2 ^ Nat.clog 2 m := by simp
  have hsub : 2 ^ Nat.clog 2 m - 1 ≤ 2 ^ Nat.clog 2 m := Nat.sub_le _ _
  omega

/-- Parallel dot-product circuit over `R` on two `m`-vectors (`depth ≤ Nat.clog 2 m + 1`,
`size ≤ 5 * m + 2`). -/
def parDotProd (R : Type*) [Ring R] (m : ℕ) : ArithCirc R (2 * m) 1 :=
  let prods : ArithCirc R (2 * m) m :=
    ArithCirc.parVec fun k : Fin m =>
      (ArithCirc.wire (fun b : Fin 2 =>
        if b.1 = 0 then ⟨k.1, by omega⟩ else ⟨m + k.1, by omega⟩)).comp (ArithCirc.mul2 R)
  prods.comp (arithSumCirc R m)

/-- Exact evaluation of `parDotProd`. -/
theorem parDotProd_eval {R : Type*} [CommRing R] (m : ℕ) (x : Fin (2 * m) → R) :
    (parDotProd R m).eval x 0 =
      ∑ k : Fin m, x ⟨k.1, by omega⟩ * x ⟨m + k.1, by omega⟩ := by
  dsimp only [parDotProd]
  rw [ArithCirc.eval_comp, arithSumCirc_eval]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ArithCirc.eval_parVec, ArithCirc.eval_comp, ArithCirc.eval_mul2]
  simp

/-- Depth bound of `parDotProd`: `depth ≤ Nat.clog 2 m + 1`. -/
theorem parDotProd_depth_le {R : Type*} [Ring R] (m : ℕ) :
    (parDotProd R m).depth ≤ Nat.clog 2 m + 1 := by
  dsimp only [parDotProd]
  refine le_trans (ArithCirc.depth_comp_le _ _) ?_
  have hp : (ArithCirc.parVec (R := R) (n := 2 * m) fun k : Fin m =>
      (ArithCirc.wire (fun b : Fin 2 =>
        if b.1 = 0 then ⟨k.1, by omega⟩ else ⟨m + k.1, by omega⟩)).comp
          (ArithCirc.mul2 R)).depth ≤ 1 := by
    refine ArithCirc.depth_parVec_le _ fun k => ?_
    refine le_trans (ArithCirc.depth_comp_le _ _) ?_
    simp
  have hs := arithSumCirc_depth_le (R := R) m
  omega

/-- Size bound of `parDotProd`: `size ≤ 5 * m + 2`. -/
theorem parDotProd_size_le {R : Type*} [Ring R] (m : ℕ) :
    (parDotProd R m).size ≤ 5 * m + 2 := by
  dsimp only [parDotProd]
  rw [ArithCirc.size_comp, ArithCirc.size_parVec]
  have hp : ∑ k : Fin m,
      ((ArithCirc.wire (R := R) (n := 2 * m) (fun b : Fin 2 =>
        if b.1 = 0 then ⟨k.1, by omega⟩ else ⟨m + k.1, by omega⟩)).comp
          (ArithCirc.mul2 R)).size = m := by
    have hmul : (ArithCirc.mul2 R).size = 1 := rfl
    simp [hmul]
  have hs := arithSumCirc_size_le (R := R) m
  omega

/-- Flattens an `m × m` matrix into a vector of length `m * m` in row-major order. -/
def matToVec {α : Type*} {m : ℕ} (M : Matrix (Fin m) (Fin m) α) : Fin (m * m) → α :=
  fun idx =>
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd idx.2 (by simp)
      · exact h
    M ⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr idx.2⟩
      ⟨idx.1 % m, Nat.mod_lt _ hm⟩

/-- Unflattens a vector of length `m * m` back into an `m × m` matrix. -/
def vecToMat {α : Type*} {m : ℕ} (v : Fin (m * m) → α) : Matrix (Fin m) (Fin m) α :=
  fun i j => v ⟨i.1 * m + j.1, by have := i.2; have := j.2; nlinarith⟩

/-- `vecToMat` is a left inverse to `matToVec`. -/
@[simp] theorem vecToMat_matToVec {α : Type*} {m : ℕ} (M : Matrix (Fin m) (Fin m) α) :
    vecToMat (matToVec M) = M := by
  ext i j
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  simp only [vecToMat, matToVec]
  congr 1
  · ext
    simp only
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.2, Nat.add_zero]
  · ext
    simp only
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

/-- `matToVec` is a left inverse to `vecToMat`. -/
@[simp] theorem matToVec_vecToMat {α : Type*} {m : ℕ} (v : Fin (m * m) → α) :
    matToVec (vecToMat v) = v := by
  ext idx
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd idx.2 (by simp)
    · exact h
  simp only [matToVec, vecToMat]
  congr 1
  ext
  exact Nat.div_add_mod' idx.1 m

/-- Concatenates two flattened `m × m` matrices into a single `2 * (m * m)` vector. -/
def pairMatVec {α : Type*} {m : ℕ} (A B : Matrix (Fin m) (Fin m) α) :
    Fin (2 * (m * m)) → α :=
  fun idx =>
    if h : idx.1 < m * m then matToVec A ⟨idx.1, h⟩
    else matToVec B ⟨idx.1 - m * m, by omega⟩

/-- Parallel `m × m` matrix multiplication circuit over `R` (`depth ≤ Nat.clog 2 m + 1`,
`size ≤ m^2 * (5 * m + 2)`). -/
def parMatMul (R : Type*) [Ring R] (m : ℕ) : ArithCirc R (2 * (m * m)) (m * m) :=
  ArithCirc.parVec fun idx : Fin (m * m) =>
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd idx.2 (by simp)
      · exact h
    let i := idx.1 / m
    let j := idx.1 % m
    have hi : i < m := (Nat.div_lt_iff_lt_mul hm).mpr idx.2
    have hj : j < m := Nat.mod_lt _ hm
    let route : ArithCirc R (2 * (m * m)) (2 * m) :=
      ArithCirc.wire fun t : Fin (2 * m) =>
        if ht : t.1 < m then ⟨i * m + t.1, by nlinarith⟩
        else ⟨m * m + ((t.1 - m) * m + j), by have hsub : t.1 - m < m := (by omega); nlinarith⟩
    route.comp (parDotProd R m)

/-- Exact semantic correctness of `parMatMul`: computes `A * B`. -/
theorem parMatMul_eval {R : Type*} [CommRing R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    (parMatMul R m).eval (pairMatVec A B) = matToVec (A * B) := by
  ext idx
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd idx.2 (by simp)
    · exact h
  dsimp only [parMatMul]
  rw [ArithCirc.eval_parVec, ArithCirc.eval_comp, parDotProd_eval]
  simp only [ArithCirc.eval_wire, matToVec, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hi : idx.1 / m < m := (Nat.div_lt_iff_lt_mul hm).mpr idx.2
  have hj : idx.1 % m < m := Nat.mod_lt _ hm
  have h1 : (idx.1 / m) * m + k.1 < m * m := by have := k.2; nlinarith
  have hnot : ¬(m + k.1 < m) := by omega
  simp only [k.2, ↓reduceDIte, hnot, pairMatVec, h1, Nat.add_sub_cancel_left]
  have hnot2 : ¬(m * m + (k.1 * m + idx.1 % m) < m * m) := by omega
  simp only [hnot2, ↓reduceDIte, matToVec]
  congr 1
  · congr 1
    · exact Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt k.2, Nat.add_zero])
    · exact Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2])
  · congr 1
    · exact Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, Nat.add_zero])
    · exact Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj])

/-- Depth bound of `parMatMul`: `depth ≤ Nat.clog 2 m + 1`. -/
theorem parMatMul_depth_le {R : Type*} [Ring R] (m : ℕ) :
    (parMatMul R m).depth ≤ Nat.clog 2 m + 1 := by
  dsimp only [parMatMul]
  refine ArithCirc.depth_parVec_le _ fun idx => ?_
  refine le_trans (ArithCirc.depth_comp_le _ _) ?_
  simp only [ArithCirc.depth_wire, Nat.zero_add]
  exact parDotProd_depth_le (R := R) m

/-- Size bound of `parMatMul`: `size ≤ m ^ 2 * (5 * m + 2)`. -/
theorem parMatMul_size_le {R : Type*} [Ring R] (m : ℕ) :
    (parMatMul R m).size ≤ m ^ 2 * (5 * m + 2) := by
  dsimp only [parMatMul]
  rw [ArithCirc.size_parVec]
  calc ∑ idx : Fin (m * m), _
      ≤ ∑ _idx : Fin (m * m), (5 * m + 2) := by
        refine Finset.sum_le_sum fun _ _ => ?_
        simp only [ArithCirc.size_comp, ArithCirc.size_wire, Nat.zero_add]
        exact parDotProd_size_le (R := R) m
    _ = m ^ 2 * (5 * m + 2) := by simp [pow_two]

/-- Parallel matrix squaring circuit `M ↦ M * M` (`depth ≤ Nat.clog 2 m + 1`,
`size ≤ m ^ 2 * (5 * m + 2)`). -/
def parMatSquare (R : Type*) [Ring R] (m : ℕ) : ArithCirc R (m * m) (m * m) :=
  let dup : ArithCirc R (m * m) (2 * (m * m)) :=
    ArithCirc.wire fun idx =>
      if h : idx.1 < m * m then ⟨idx.1, h⟩ else ⟨idx.1 - m * m, by omega⟩
  dup.comp (parMatMul R m)

/-- Exact semantic correctness of `parMatSquare`: computes `M * M`. -/
theorem parMatSquare_eval {R : Type*} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    (parMatSquare R m).eval (matToVec M) = matToVec (M * M) := by
  dsimp only [parMatSquare]
  ext idx
  rw [ArithCirc.eval_comp]
  have hdup : (ArithCirc.wire (R := R) (fun j : Fin (2 * (m * m)) =>
      if h : j.1 < m * m then (⟨j.1, h⟩ : Fin (m * m)) else ⟨j.1 - m * m, by omega⟩)).eval
        (matToVec M) = pairMatVec M M := by
    ext j
    simp only [ArithCirc.eval_wire, pairMatVec]
    split_ifs <;> rfl
  rw [hdup, parMatMul_eval]

/-- Depth bound of `parMatSquare`: `depth ≤ Nat.clog 2 m + 1`. -/
theorem parMatSquare_depth_le {R : Type*} [Ring R] (m : ℕ) :
    (parMatSquare R m).depth ≤ Nat.clog 2 m + 1 := by
  dsimp only [parMatSquare]
  refine le_trans (ArithCirc.depth_comp_le _ _) ?_
  simp only [ArithCirc.depth_wire, Nat.zero_add]
  exact parMatMul_depth_le (R := R) m

/-- Size bound of `parMatSquare`: `size ≤ m ^ 2 * (5 * m + 2)`. -/
theorem parMatSquare_size_le {R : Type*} [Ring R] (m : ℕ) :
    (parMatSquare R m).size ≤ m ^ 2 * (5 * m + 2) := by
  dsimp only [parMatSquare]
  simp only [ArithCirc.size_comp, ArithCirc.size_wire, Nat.zero_add]
  exact parMatMul_size_le (R := R) m

/-- **Parallel Repeated-Squaring Circuit (`parMatPow2`):** Computes `M ↦ M ^ (2 ^ k)` over any
commutative ring `R` in depth `≤ k * (Nat.clog 2 m + 1)` and size `≤ k * m ^ 2 * (5 * m + 2)`. -/
def parMatPow2 (R : Type*) [Ring R] (m : ℕ) : ℕ → ArithCirc R (m * m) (m * m)
  | 0 => ArithCirc.wire id
  | k + 1 => (parMatPow2 R m k).comp (parMatSquare R m)

/-- Exact semantic correctness of `parMatPow2`: computes `M ^ (2 ^ k)`. -/
theorem parMatPow2_eval {R : Type*} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    ∀ k : ℕ, (parMatPow2 R m k).eval (matToVec M) = matToVec (M ^ (2 ^ k))
  | 0 => by
      ext idx
      simp [parMatPow2]
  | k + 1 => by
      dsimp only [parMatPow2]
      ext idx
      rw [ArithCirc.eval_comp]
      have ih := parMatPow2_eval M k
      rw [ih, parMatSquare_eval, pow_succ, pow_mul, sq]

/-- Depth bound of `parMatPow2`: `depth ≤ k * (Nat.clog 2 m + 1)`. -/
theorem parMatPow2_depth_le {R : Type*} [Ring R] (m : ℕ) :
    ∀ k : ℕ, (parMatPow2 R m k).depth ≤ k * (Nat.clog 2 m + 1)
  | 0 => by simp [parMatPow2]
  | k + 1 => by
      dsimp only [parMatPow2]
      have h1 := ArithCirc.depth_comp_le (parMatPow2 R m k) (parMatSquare R m)
      have h2 := parMatPow2_depth_le (R := R) m k
      have h3 := parMatSquare_depth_le (R := R) m
      rw [Nat.add_mul, one_mul]
      omega

/-- Size bound of `parMatPow2`: `size ≤ k * (m ^ 2 * (5 * m + 2))`. -/
theorem parMatPow2_size_le {R : Type*} [Ring R] (m : ℕ) :
    ∀ k : ℕ, (parMatPow2 R m k).size ≤ k * (m ^ 2 * (5 * m + 2))
  | 0 => by simp [parMatPow2]
  | k + 1 => by
      dsimp only [parMatPow2]
      rw [ArithCirc.size_comp]
      have h2 := parMatPow2_size_le (R := R) m k
      have h3 := parMatSquare_size_le (R := R) m
      rw [Nat.add_mul, one_mul]
      omega

/-- Balanced binary product tree multiplying `2 ^ d` square `m × m` matrices over `R` in
depth `≤ d * (Nat.clog 2 m + 1)` and size `≤ (2 ^ d - 1) * (m ^ 2 * (5 * m + 2))`. -/
def parMatProdTree (R : Type*) [Ring R] (m : ℕ) :
    ∀ d : ℕ, ArithCirc R (2 ^ d * (m * m)) (m * m)
  | 0 => ArithCirc.wire (fun i => ⟨i.1, by simp [i.2]⟩)
  | d + 1 =>
      let leftW : ArithCirc R (2 ^ (d + 1) * (m * m)) (2 ^ d * (m * m)) :=
        ArithCirc.wire fun i => ⟨i.1, by
          have : 2 ^ (d + 1) * (m * m) = 2 ^ d * (m * m) + 2 ^ d * (m * m) := by
            rw [pow_succ]; ring
          omega⟩
      let rightW : ArithCirc R (2 ^ (d + 1) * (m * m)) (2 ^ d * (m * m)) :=
        ArithCirc.wire fun i => ⟨2 ^ d * (m * m) + i.1, by
          have : 2 ^ (d + 1) * (m * m) = 2 ^ d * (m * m) + 2 ^ d * (m * m) := by
            rw [pow_succ]; ring
          omega⟩
      let both : ArithCirc R (2 ^ (d + 1) * (m * m)) (2 * (m * m)) :=
        ArithCirc.castOut (by ring)
          ((leftW.comp (parMatProdTree R m d)).par (rightW.comp (parMatProdTree R m d)))
      both.comp (parMatMul R m)

/-- Depth bound of `parMatProdTree`: `depth ≤ d * (Nat.clog 2 m + 1)`. -/
theorem parMatProdTree_depth_le {R : Type*} [Ring R] (m : ℕ) :
    ∀ d : ℕ, (parMatProdTree R m d).depth ≤ d * (Nat.clog 2 m + 1)
  | 0 => by simp [parMatProdTree]
  | d + 1 => by
      dsimp only [parMatProdTree]
      refine le_trans (ArithCirc.depth_comp_le _ _) ?_
      rw [ArithCirc.depth_castOut, Nat.add_mul, one_mul]
      refine Nat.add_le_add ?_ (parMatMul_depth_le (R := R) m)
      refine le_trans (ArithCirc.depth_par_le _ _) (max_le ?_ ?_)
      · refine le_trans (ArithCirc.depth_comp_le _ _) ?_
        simp only [ArithCirc.depth_wire, Nat.zero_add]; exact parMatProdTree_depth_le m d
      · refine le_trans (ArithCirc.depth_comp_le _ _) ?_
        simp only [ArithCirc.depth_wire, Nat.zero_add]; exact parMatProdTree_depth_le m d

/-- Size bound of `parMatProdTree`: `size ≤ (2 ^ d - 1) * (m ^ 2 * (5 * m + 2))`. -/
theorem parMatProdTree_size_le {R : Type*} [Ring R] (m : ℕ) :
    ∀ d : ℕ, (parMatProdTree R m d).size ≤ (2 ^ d - 1) * (m ^ 2 * (5 * m + 2))
  | 0 => by simp [parMatProdTree]
  | d + 1 => by
      dsimp only [parMatProdTree]
      simp only [ArithCirc.size_comp, ArithCirc.size_castOut, ArithCirc.size_par,
        ArithCirc.size_wire, Nat.zero_add]
      have ih := parMatProdTree_size_le (R := R) m d
      have hmul := parMatMul_size_le (R := R) m
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      have hsub : 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 := by rw [pow_succ]; omega
      rw [hsub, Nat.add_mul, one_mul, Nat.mul_assoc]
      omega

/-- Evaluates `parMatProdTree` on a family of `2 ^ d` matrices `Ms : Fin (2 ^ d) → Matrix ...`
to their ordered product `List.prod`. -/
def packMatVec {α : Type*} {m r : ℕ} (Ms : Fin r → Matrix (Fin m) (Fin m) α) :
    Fin (r * (m * m)) → α :=
  fun idx =>
    have hmm : 0 < m * m := by
      rcases Nat.eq_zero_or_pos (m * m) with h | h
      · rw [h, Nat.mul_zero] at idx; exact absurd idx.2 (by omega)
      · exact h
    matToVec (Ms ⟨idx.1 / (m * m), (Nat.div_lt_iff_lt_mul hmm).mpr idx.2⟩)
      ⟨idx.1 % (m * m), Nat.mod_lt _ hmm⟩

/-- Ordered matrix product of a finite list of `m × m` matrices over `R`. -/
def listMatProd {R : Type*} [Ring R] {m : ℕ} : List (Matrix (Fin m) (Fin m) R) →
    Matrix (Fin m) (Fin m) R
  | [] => 1
  | A :: As => A * listMatProd As

/-- `listMatProd` distributes over list append. -/
theorem listMatProd_append {R : Type*} [Ring R] {m : ℕ}
    (As Bs : List (Matrix (Fin m) (Fin m) R)) :
    listMatProd (As ++ Bs) = listMatProd As * listMatProd Bs := by
  induction As with
  | nil => simp [listMatProd]
  | cons A As ih => simp [listMatProd, ih, Matrix.mul_assoc]

/-- Exact semantic correctness of `parMatProdTree`: multiplies `2 ^ d` matrices in order. -/
theorem parMatProdTree_eval {R : Type*} [CommRing R] {m : ℕ} :
    ∀ (d : ℕ) (Ms : Fin (2 ^ d) → Matrix (Fin m) (Fin m) R),
      (parMatProdTree R m d).eval (packMatVec Ms) = matToVec (listMatProd (List.ofFn Ms))
  | 0, Ms => by
      ext idx
      simp only [parMatProdTree, ArithCirc.eval_wire, packMatVec, listMatProd, List.ofFn_succ,
        List.ofFn_zero, Matrix.mul_one]
      have hmm : 0 < m * m := Nat.lt_of_le_of_lt (Nat.zero_le idx.1) idx.2
      have hdiv : idx.1 / (m * m) = 0 := Nat.div_eq_of_lt idx.2
      have hmod : idx.1 % (m * m) = idx.1 := Nat.mod_eq_of_lt idx.2
      congr 1
      · congr 1; exact Fin.ext hdiv
      · exact Fin.ext hmod
  | d + 1, Ms => by
      let MsL : Fin (2 ^ d) → Matrix (Fin m) (Fin m) R :=
        fun j => Ms ⟨j.1, by rw [pow_succ]; omega⟩
      let MsR : Fin (2 ^ d) → Matrix (Fin m) (Fin m) R :=
        fun j => Ms ⟨2 ^ d + j.1, by rw [pow_succ]; omega⟩
      have hL_pack : ∀ i : Fin (2 ^ d * (m * m)),
          packMatVec Ms ⟨i.1, by
            have : 2 ^ (d + 1) * (m * m) = 2 ^ d * (m * m) + 2 ^ d * (m * m) := by
              rw [pow_succ]; ring
            omega⟩ = packMatVec MsL i := by
        intro i; rfl
      have hR_pack : ∀ i : Fin (2 ^ d * (m * m)),
          packMatVec Ms ⟨2 ^ d * (m * m) + i.1, by
            have : 2 ^ (d + 1) * (m * m) = 2 ^ d * (m * m) + 2 ^ d * (m * m) := by
              rw [pow_succ]; ring
            omega⟩ = packMatVec MsR i := by
        intro i
        have hmm : 0 < m * m := by
          rcases Nat.eq_zero_or_pos (m * m) with h | h
          · rw [h, Nat.mul_zero] at i; exact absurd i.2 (by omega)
          · exact h
        simp only [packMatVec, MsR]
        have hdiv : (2 ^ d * (m * m) + i.1) / (m * m) = 2 ^ d + i.1 / (m * m) := by
          simpa [Nat.mul_comm (2 ^ d) (m * m)] using Nat.mul_add_div hmm (2 ^ d) i.1
        have hmod : (2 ^ d * (m * m) + i.1) % (m * m) = i.1 % (m * m) := by
          rw [Nat.add_comm]; exact Nat.add_mul_mod_self_right i.1 (2 ^ d) (m * m)
        congr 1
        · congr 1; exact Fin.ext hdiv
        · exact Fin.ext hmod
      have hofFn : List.ofFn Ms = List.ofFn MsL ++ List.ofFn MsR := by
        apply List.ext_getElem
        · simp [pow_succ]; omega
        · intro idx h1 h2
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
          split_ifs with hlt
          · rfl
          · simp only [MsR]
            congr 1; apply Fin.ext; dsimp only; omega
      rw [hofFn, listMatProd_append]
      dsimp only [parMatProdTree]
      ext idx
      rw [ArithCirc.eval_comp]
      have hpair :
          (ArithCirc.castOut (by ring : m * m + m * m = 2 * (m * m))
            (((ArithCirc.wire (R := R) fun i : Fin (2 ^ d * (m * m)) =>
                (⟨i.1, by
                  have : 2 ^ (d + 1) * (m * m) = 2 ^ d * (m * m) + 2 ^ d * (m * m) := by
                    rw [pow_succ]; ring
                  omega⟩ : Fin (2 ^ (d + 1) * (m * m)))).comp (parMatProdTree R m d)).par
              ((ArithCirc.wire (R := R) fun i : Fin (2 ^ d * (m * m)) =>
                (⟨2 ^ d * (m * m) + i.1, by
                  have : 2 ^ (d + 1) * (m * m) = 2 ^ d * (m * m) + 2 ^ d * (m * m) := by
                    rw [pow_succ]; ring
                  omega⟩ : Fin (2 ^ (d + 1) * (m * m)))).comp (parMatProdTree R m d)))).eval
            (packMatVec Ms) =
          pairMatVec (listMatProd (List.ofFn MsL)) (listMatProd (List.ofFn MsR)) := by
        ext j
        rw [ArithCirc.eval_castOut]
        by_cases hj : j.1 < m * m
        · rw [ArithCirc.eval_par_left _ _ _ _ hj, ArithCirc.eval_comp]
          have hw : (ArithCirc.wire (R := R) (fun i : Fin (2 ^ d * (m * m)) =>
              (⟨i.1, by
                have : 2 ^ (d + 1) * (m * m) = 2 ^ d * (m * m) + 2 ^ d * (m * m) := by
                  rw [pow_succ]; ring
                omega⟩ : Fin (2 ^ (d + 1) * (m * m))))).eval (packMatVec Ms) = packMatVec MsL := by
            ext i; rw [ArithCirc.eval_wire]; exact hL_pack i
          rw [hw, parMatProdTree_eval d MsL]
          simp [pairMatVec, hj]
        · rw [ArithCirc.eval_par_right _ _ _ _ hj, ArithCirc.eval_comp]
          have hw : (ArithCirc.wire (R := R) (fun i : Fin (2 ^ d * (m * m)) =>
              (⟨2 ^ d * (m * m) + i.1, by
                have : 2 ^ (d + 1) * (m * m) = 2 ^ d * (m * m) + 2 ^ d * (m * m) := by
                  rw [pow_succ]; ring
                omega⟩ : Fin (2 ^ (d + 1) * (m * m))))).eval (packMatVec Ms) = packMatVec MsR := by
            ext i; rw [ArithCirc.eval_wire]; exact hR_pack i
          rw [hw, parMatProdTree_eval d MsR]
          simp [pairMatVec, hj]
      rw [hpair, parMatMul_eval]

/-! ## Section 3: Fan-in-2 Boolean DAG Circuits (`BoolCirc`) & Linear-Time Evaluator -/

/-- A single fan-in-2 Boolean gate in the De Morgan basis `{const, not, and, or}`. -/
inductive BoolGate : Type
  | const : Bool → BoolGate
  | not : ℕ → BoolGate
  | and : ℕ → ℕ → BoolGate
  | or : ℕ → ℕ → BoolGate
  deriving DecidableEq, Repr

/-- Well-formedness of a Boolean gate: all input wire indices are `< bound`. -/
def BoolGate.InputsLt (bound : ℕ) : BoolGate → Prop
  | .const _ => True
  | .not i => i < bound
  | .and i j => i < bound ∧ j < bound
  | .or i j => i < bound ∧ j < bound

/-- Evaluates a single Boolean gate given wire assignment `w`. -/
def BoolGate.evalWith (w : ℕ → Bool) : BoolGate → Bool
  | .const b => b
  | .not i => !w i
  | .and i j => w i && w j
  | .or i j => w i || w j

/-- Depth of a single Boolean gate given wire depths `d`. -/
def BoolGate.depthWith (d : ℕ → ℕ) : BoolGate → ℕ
  | .const _ => 0
  | .not i => d i + 1
  | .and i j => max (d i) (d j) + 1
  | .or i j => max (d i) (d j) + 1

/-- Remaps wire indices inside a Boolean gate by `f`. -/
def BoolGate.remap (f : ℕ → ℕ) : BoolGate → BoolGate
  | .const b => .const b
  | .not i => .not (f i)
  | .and i j => .and (f i) (f j)
  | .or i j => .or (f i) (f j)

/-- Well-formedness of a newest-first Boolean gate list on `n` inputs. -/
def BoolGatesWF (n : ℕ) : List BoolGate → Prop
  | [] => True
  | g :: gs => g.InputsLt (n + gs.length) ∧ BoolGatesWF n gs

/-- Evaluates wire `i` of a newest-first Boolean gate list on `n` inputs `x`. -/
def boolEvalWire (n : ℕ) (x : Fin n → Bool) : List BoolGate → ℕ → Bool
  | [], i => if h : i < n then x ⟨i, h⟩ else false
  | g :: gs, i =>
      let w := boolEvalWire n x gs
      if i = n + gs.length then g.evalWith w else w i

/-- Depth of wire `i` of a newest-first Boolean gate list on `n` inputs. -/
def boolDepthWire (n : ℕ) : List BoolGate → ℕ → ℕ
  | [], _ => 0
  | g :: gs, i =>
      let d := boolDepthWire n gs
      if i = n + gs.length then g.depthWith d else d i

/-- A concrete fan-in-2 De Morgan Boolean DAG circuit with `n` input wires and `m` output wires. -/
structure BoolCirc (n m : ℕ) where
  -- Newest-first list of fan-in-2 Boolean gates.
  gates : List BoolGate
  -- Output wire indices.
  out : Fin m → ℕ
  -- Every gate references strictly earlier wires.
  wf : BoolGatesWF n gates
  -- Every output wire index is `< n + gates.length`.
  out_lt : ∀ i : Fin m, out i < n + gates.length

/-- Gate count (size) of a Boolean DAG circuit. -/
def BoolCirc.size {n m : ℕ} (C : BoolCirc n m) : ℕ := C.gates.length

/-- Depth of a Boolean DAG circuit (maximum wire depth over all outputs). -/
def BoolCirc.depth {n m : ℕ} (C : BoolCirc n m) : ℕ :=
  Finset.univ.sup fun i : Fin m => boolDepthWire n C.gates (C.out i)

/-- Structural Boolean evaluation of `C` on input `x : Fin n → Bool`. -/
def BoolCirc.eval {n m : ℕ} (C : BoolCirc n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => boolEvalWire n x C.gates (C.out i)

/-- Linear-time array-backed wire evaluation for fast kernel-checked execution (`decide`). -/
def boolEvalArrAux (n : ℕ) (x : Fin n → Bool) : List BoolGate → Array Bool
  | [] => Array.ofFn x
  | g :: gs =>
      let arr := boolEvalArrAux n x gs
      arr.push (g.evalWith fun i => arr.getD i false)

/-- Linear-time executable evaluator for `BoolCirc`. -/
def BoolCirc.evalFast {n m : ℕ} (C : BoolCirc n m) (x : Fin n → Bool) : Fin m → Bool :=
  let arr := boolEvalArrAux n x C.gates
  fun i => arr.getD (C.out i) false

private theorem boolEvalArrAux_props (n : ℕ) (x : Fin n → Bool) (gs : List BoolGate) :
    (boolEvalArrAux n x gs).size = n + gs.length ∧
      ∀ i : ℕ, (boolEvalArrAux n x gs).getD i false = boolEvalWire n x gs i := by
  induction gs with
  | nil =>
      refine ⟨by simp [boolEvalArrAux], fun i => ?_⟩
      simp only [boolEvalArrAux, boolEvalWire, Array.getD, Array.size_ofFn]
      split_ifs with h <;> simp
  | cons g gs ih =>
      obtain ⟨hsz, hget⟩ := ih
      refine ⟨by simp [boolEvalArrAux, hsz]; omega, fun i => ?_⟩
      simp only [boolEvalArrAux, boolEvalWire]
      have hgate : g.evalWith (fun k => (boolEvalArrAux n x gs).getD k false) =
          g.evalWith (boolEvalWire n x gs) := by
        cases g <;> simp [BoolGate.evalWith, hget]
      rw [hgate]
      by_cases hi : i = n + gs.length
      · subst hi
        simp only [↓reduceIte, Array.getD, Array.size_push, hsz, Nat.lt_succ_self, ↓reduceDIte]
        have hpe := Array.getElem_push_eq (xs := boolEvalArrAux n x gs)
          (x := g.evalWith (boolEvalWire n x gs))
        simpa [hsz] using hpe
      · simp only [hi, ↓reduceIte, Array.getD, Array.size_push, hsz]
        by_cases hlt : i < n + gs.length
        · have hlt1 : i < n + gs.length + 1 := by omega
          simp only [hlt1, ↓reduceDIte]
          have hlt' : i < (boolEvalArrAux n x gs).size := by omega
          have hpl := Array.getElem_push_lt (xs := boolEvalArrAux n x gs)
            (x := g.evalWith (boolEvalWire n x gs)) hlt'
          have hg := hget i
          simp only [Array.getD, hsz, hlt, ↓reduceDIte] at hg
          simpa [hpl] using hg
        · have hnot : ¬(i < n + gs.length + 1) := by omega
          simp only [hnot, ↓reduceDIte]
          have hg := hget i
          simp only [Array.getD, hsz, hlt, ↓reduceDIte] at hg
          exact hg

/-- **Linear-Time Evaluator Soundness:** `C.evalFast x = C.eval x` for every circuit and input. -/
theorem BoolCirc.evalFast_eq_eval {n m : ℕ} (C : BoolCirc n m) (x : Fin n → Bool) :
    C.evalFast x = C.eval x := by
  ext i
  exact (boolEvalArrAux_props n x C.gates).2 (C.out i)

private theorem boolEvalWire_append_of_lt {n : ℕ} (x : Fin n → Bool)
    (gs₂ gs₁ : List BoolGate) {i : ℕ} (hi : i < n + gs₁.length) :
    boolEvalWire n x (gs₂ ++ gs₁) i = boolEvalWire n x gs₁ i := by
  induction gs₂ with
  | nil => rfl
  | cons g gs₂ ih =>
      simp only [List.cons_append, boolEvalWire, List.length_append]
      have hne : i ≠ n + (gs₂.length + gs₁.length) := by omega
      simp only [hne, ↓reduceIte]
      exact ih

private theorem boolDepthWire_append_of_lt {n : ℕ}
    (gs₂ gs₁ : List BoolGate) {i : ℕ} (hi : i < n + gs₁.length) :
    boolDepthWire n (gs₂ ++ gs₁) i = boolDepthWire n gs₁ i := by
  induction gs₂ with
  | nil => rfl
  | cons g gs₂ ih =>
      simp only [List.cons_append, boolDepthWire, List.length_append]
      have hne : i ≠ n + (gs₂.length + gs₁.length) := by omega
      simp only [hne, ↓reduceIte]
      exact ih

private theorem boolGate_evalWith_remap (f : ℕ → ℕ) (w : ℕ → Bool) (g : BoolGate) :
    (g.remap f).evalWith w = g.evalWith (fun i => w (f i)) := by
  cases g <;> rfl

private theorem boolGate_evalWith_congr {b : ℕ} {w₁ w₂ : ℕ → Bool} {g : BoolGate}
    (hg : g.InputsLt b) (heq : ∀ i < b, w₁ i = w₂ i) :
    g.evalWith w₁ = g.evalWith w₂ := by
  cases g with
  | const _ => rfl
  | not i => simp only [BoolGate.evalWith, heq i hg]
  | and i j => simp only [BoolGate.evalWith, heq i hg.1, heq j hg.2]
  | or i j => simp only [BoolGate.evalWith, heq i hg.1, heq j hg.2]

private theorem boolGate_depthWith_le {b D : ℕ} {d₁ d₂ : ℕ → ℕ} {g : BoolGate}
    (hg : g.InputsLt b) (hle : ∀ i < b, d₁ i ≤ d₂ i + D) :
    g.depthWith d₁ ≤ g.depthWith d₂ + D := by
  cases g with
  | const _ => simp [BoolGate.depthWith]
  | not i => simp only [BoolGate.depthWith]; have := hle i hg; omega
  | and i j => simp only [BoolGate.depthWith]; have := hle i hg.1; have := hle j hg.2; omega
  | or i j => simp only [BoolGate.depthWith]; have := hle i hg.1; have := hle j hg.2; omega

private theorem boolGate_inputsLt_remap {k base len : ℕ} {inp : Fin k → ℕ}
    (hinp : ∀ j : Fin k, inp j < base) {g : BoolGate} (hg : g.InputsLt (k + len)) :
    (g.remap (remapWire k base inp)).InputsLt (base + len) := by
  have hlt : ∀ w, w < k + len → remapWire k base inp w < base + len := by
    intro w hw
    unfold remapWire
    split_ifs with h
    · exact Nat.lt_of_lt_of_le (hinp ⟨w, h⟩) (Nat.le_add_right _ _)
    · omega
  cases g with
  | const _ => trivial
  | not i => exact hlt i hg
  | and i j => exact ⟨hlt i hg.1, hlt j hg.2⟩
  | or i j => exact ⟨hlt i hg.1, hlt j hg.2⟩

private theorem boolGraft_props {n k : ℕ} (x : Fin n → Bool)
    (gs₁ gs₂ : List BoolGate) (inp : Fin k → ℕ) (D : ℕ)
    (hwf₁ : BoolGatesWF n gs₁) (hwf₂ : BoolGatesWF k gs₂)
    (hinp : ∀ j : Fin k, inp j < n + gs₁.length)
    (hD : ∀ j : Fin k, boolDepthWire n gs₁ (inp j) ≤ D) :
    let σ := remapWire k (n + gs₁.length) inp
    let gs' := gs₂.map (BoolGate.remap σ) ++ gs₁
    BoolGatesWF n gs' ∧
      (∀ w < k + gs₂.length,
        boolEvalWire n x gs' (σ w) =
          boolEvalWire k (fun j => boolEvalWire n x gs₁ (inp j)) gs₂ w) ∧
      (∀ w < k + gs₂.length,
        boolDepthWire n gs' (σ w) ≤ boolDepthWire k gs₂ w + D) := by
  induction gs₂ with
  | nil =>
      refine ⟨hwf₁, ?_, ?_⟩
      · intro w hw
        simp only [List.length_nil, Nat.add_zero] at hw
        simp only [List.map_nil, List.nil_append, boolEvalWire, hw, ↓reduceDIte, remapWire]
      · intro w hw
        simp only [List.length_nil, Nat.add_zero] at hw
        simp only [List.map_nil, List.nil_append, boolDepthWire, Nat.zero_add, remapWire, hw,
          ↓reduceDIte]
        exact hD ⟨w, hw⟩
  | cons g gs₂ ih =>
      obtain ⟨hg, hwf₂'⟩ := hwf₂
      obtain ⟨hwf', heval', hdepth'⟩ := ih hwf₂'
      let σ := remapWire k (n + gs₁.length) inp
      have hlen : (gs₂.map (BoolGate.remap σ) ++ gs₁).length = gs₂.length + gs₁.length := by simp
      have hwf_cons : BoolGatesWF n ((g.remap σ) :: (gs₂.map (BoolGate.remap σ) ++ gs₁)) := by
        refine ⟨?_, hwf'⟩
        rw [hlen, ← Nat.add_assoc, show n + gs₂.length + gs₁.length = (n + gs₁.length) + gs₂.length
          by omega]
        exact boolGate_inputsLt_remap hinp hg
      refine ⟨hwf_cons, ?_, ?_⟩
      · intro w hw
        simp only [List.map_cons, List.cons_append, boolEvalWire, List.length_append,
          List.length_map]
        by_cases hweq : w = k + gs₂.length
        · subst hweq
          have hσ : remapWire k (n + gs₁.length) inp (k + gs₂.length) =
              n + (gs₂.length + gs₁.length) := by
            unfold remapWire; have hnot : ¬(k + gs₂.length < k) := by omega
            simp only [hnot, ↓reduceDIte]; omega
          simp only [hσ, ↓reduceIte]; rw [boolGate_evalWith_remap]
          exact boolGate_evalWith_congr hg (fun i hi => heval' i hi)
        · have hwlt : w < k + gs₂.length := by simp only [List.length_cons] at hw; omega
          have hσne : remapWire k (n + gs₁.length) inp w ≠ n + (gs₂.length + gs₁.length) := by
            unfold remapWire; split_ifs with h
            · have := hinp ⟨w, h⟩; omega
            · omega
          simp only [hσne, hweq, ↓reduceIte]; exact heval' w hwlt
      · intro w hw
        simp only [List.map_cons, List.cons_append, boolDepthWire, List.length_append,
          List.length_map]
        by_cases hweq : w = k + gs₂.length
        · subst hweq
          have hσ : remapWire k (n + gs₁.length) inp (k + gs₂.length) =
              n + (gs₂.length + gs₁.length) := by
            unfold remapWire; have hnot : ¬(k + gs₂.length < k) := by omega
            simp only [hnot, ↓reduceDIte]; omega
          simp only [hσ, ↓reduceIte]
          have hremap_d : (g.remap σ).depthWith (boolDepthWire n (gs₂.map (BoolGate.remap σ) ++ gs₁)) =
              g.depthWith (fun i => boolDepthWire n (gs₂.map (BoolGate.remap σ) ++ gs₁) (σ i)) := by
            cases g <;> rfl
          rw [hremap_d]; exact boolGate_depthWith_le hg (fun i hi => hdepth' i hi)
        · have hwlt : w < k + gs₂.length := by simp only [List.length_cons] at hw; omega
          have hσne : remapWire k (n + gs₁.length) inp w ≠ n + (gs₂.length + gs₁.length) := by
            unfold remapWire; split_ifs with h
            · have := hinp ⟨w, h⟩; omega
            · omega
          simp only [hσne, hweq, ↓reduceIte]; exact hdepth' w hwlt

/-- Pure wire-routing Boolean circuit (`size = 0`, `depth = 0`). -/
def BoolCirc.wire {n m : ℕ} (f : Fin m → Fin n) : BoolCirc n m where
  gates := []
  out i := (f i).1
  wf := trivial
  out_lt i := by simp [(f i).2]

/-- Evaluation of `BoolCirc.wire`. -/
@[simp] theorem BoolCirc.eval_wire {n m : ℕ} (f : Fin m → Fin n) (x : Fin n → Bool) (i : Fin m) :
    (BoolCirc.wire f).eval x i = x (f i) := by
  simp [BoolCirc.eval, BoolCirc.wire, boolEvalWire]

/-- Size of `BoolCirc.wire` is `0`. -/
@[simp] theorem BoolCirc.size_wire {n m : ℕ} (f : Fin m → Fin n) : (BoolCirc.wire f).size = 0 := rfl

/-- Depth of `BoolCirc.wire` is `0`. -/
@[simp] theorem BoolCirc.depth_wire {n m : ℕ} (f : Fin m → Fin n) :
    (BoolCirc.wire f).depth = 0 := by
  simp [BoolCirc.depth, BoolCirc.wire, boolDepthWire]

/-- Single constant Boolean gate (`size = 1`, `depth = 0`). -/
def BoolCirc.const1 (n : ℕ) (b : Bool) : BoolCirc n 1 where
  gates := [.const b]
  out _ := n
  wf := ⟨trivial, trivial⟩
  out_lt _ := by simp

/-- Evaluation of `BoolCirc.const1`. -/
@[simp] theorem BoolCirc.eval_const1 (n : ℕ) (b : Bool) (x : Fin n → Bool) (i : Fin 1) :
    (BoolCirc.const1 n b).eval x i = b := by
  simp [BoolCirc.eval, BoolCirc.const1, boolEvalWire, BoolGate.evalWith]

/-- Depth of `BoolCirc.const1` is `0`. -/
@[simp] theorem BoolCirc.depth_const1 (n : ℕ) (b : Bool) : (BoolCirc.const1 n b).depth = 0 := by
  simp [BoolCirc.depth, BoolCirc.const1, boolDepthWire, BoolGate.depthWith]

/-- Size of `BoolCirc.const1` is `1`. -/
@[simp] theorem BoolCirc.size_const1 (n : ℕ) (b : Bool) : (BoolCirc.const1 n b).size = 1 := rfl

/-- Single NOT gate (`size = 1`, `depth = 1`). -/
def BoolCirc.not1 : BoolCirc 1 1 where
  gates := [.not 0]
  out _ := 1
  wf := ⟨by simp [BoolGate.InputsLt], trivial⟩
  out_lt _ := by simp

/-- Single AND gate (`size = 1`, `depth = 1`). -/
def BoolCirc.and2 : BoolCirc 2 1 where
  gates := [.and 0 1]
  out _ := 2
  wf := ⟨⟨by omega, by omega⟩, trivial⟩
  out_lt _ := by simp

/-- Single OR gate (`size = 1`, `depth = 1`). -/
def BoolCirc.or2 : BoolCirc 2 1 where
  gates := [.or 0 1]
  out _ := 2
  wf := ⟨⟨by omega, by omega⟩, trivial⟩
  out_lt _ := by simp

/-- Evaluation of `BoolCirc.not1`. -/
@[simp] theorem BoolCirc.eval_not1 (x : Fin 1 → Bool) (i : Fin 1) :
    BoolCirc.not1.eval x i = !x 0 := by
  simp [BoolCirc.eval, BoolCirc.not1, boolEvalWire, BoolGate.evalWith]

/-- Evaluation of `BoolCirc.and2`. -/
@[simp] theorem BoolCirc.eval_and2 (x : Fin 2 → Bool) (i : Fin 1) :
    BoolCirc.and2.eval x i = (x 0 && x 1) := by
  simp [BoolCirc.eval, BoolCirc.and2, boolEvalWire, BoolGate.evalWith]

/-- Evaluation of `BoolCirc.or2`. -/
@[simp] theorem BoolCirc.eval_or2 (x : Fin 2 → Bool) (i : Fin 1) :
    BoolCirc.or2.eval x i = (x 0 || x 1) := by
  simp [BoolCirc.eval, BoolCirc.or2, boolEvalWire, BoolGate.evalWith]

/-- Depth of `BoolCirc.not1` is `1`. -/
@[simp] theorem BoolCirc.depth_not1 : BoolCirc.not1.depth = 1 := by
  simp [BoolCirc.depth, BoolCirc.not1, boolDepthWire, BoolGate.depthWith]

/-- Depth of `BoolCirc.and2` is `1`. -/
@[simp] theorem BoolCirc.depth_and2 : BoolCirc.and2.depth = 1 := by
  simp [BoolCirc.depth, BoolCirc.and2, boolDepthWire, BoolGate.depthWith]

/-- Depth of `BoolCirc.or2` is `1`. -/
@[simp] theorem BoolCirc.depth_or2 : BoolCirc.or2.depth = 1 := by
  simp [BoolCirc.depth, BoolCirc.or2, boolDepthWire, BoolGate.depthWith]

/-- Sequential composition of Boolean DAG circuits. -/
def BoolCirc.comp {n k m : ℕ} (C₁ : BoolCirc n k) (C₂ : BoolCirc k m) : BoolCirc n m where
  gates := C₂.gates.map (BoolGate.remap (remapWire k (n + C₁.gates.length) C₁.out)) ++ C₁.gates
  out i := remapWire k (n + C₁.gates.length) C₁.out (C₂.out i)
  wf := (boolGraft_props (fun _ => false) C₁.gates C₂.gates C₁.out C₁.depth C₁.wf C₂.wf C₁.out_lt
    (fun j => Finset.le_sup (f := fun j => boolDepthWire n C₁.gates (C₁.out j))
      (Finset.mem_univ j))).1
  out_lt i := by
    have ho := C₂.out_lt i
    simp only [List.length_append, List.length_map]
    unfold remapWire
    split_ifs with h
    · have := C₁.out_lt ⟨C₂.out i, h⟩; omega
    · omega

/-- Exact semantics of `BoolCirc.comp`. -/
@[simp] theorem BoolCirc.eval_comp {n k m : ℕ} (C₁ : BoolCirc n k) (C₂ : BoolCirc k m)
    (x : Fin n → Bool) (i : Fin m) : (C₁.comp C₂).eval x i = C₂.eval (C₁.eval x) i :=
  (boolGraft_props x C₁.gates C₂.gates C₁.out C₁.depth C₁.wf C₂.wf C₁.out_lt
    (fun j => Finset.le_sup (f := fun j => boolDepthWire n C₁.gates (C₁.out j))
      (Finset.mem_univ j))).2.1 (C₂.out i) (C₂.out_lt i)

/-- Exact function-level semantics of `BoolCirc.comp`. -/
theorem BoolCirc.eval_comp_fun {n k m : ℕ} (C₁ : BoolCirc n k) (C₂ : BoolCirc k m)
    (x : Fin n → Bool) : (C₁.comp C₂).eval x = C₂.eval (C₁.eval x) :=
  funext fun i => BoolCirc.eval_comp C₁ C₂ x i

/-- Exact size of `BoolCirc.comp`. -/
@[simp] theorem BoolCirc.size_comp {n k m : ℕ} (C₁ : BoolCirc n k) (C₂ : BoolCirc k m) :
    (C₁.comp C₂).size = C₁.size + C₂.size := by
  simp [BoolCirc.size, BoolCirc.comp, Nat.add_comm]

/-- Depth bound of `BoolCirc.comp`. -/
theorem BoolCirc.depth_comp_le {n k m : ℕ} (C₁ : BoolCirc n k) (C₂ : BoolCirc k m) :
    (C₁.comp C₂).depth ≤ C₁.depth + C₂.depth := by
  unfold BoolCirc.depth
  refine Finset.sup_le fun i _ => ?_
  have h := (boolGraft_props (fun _ => false) C₁.gates C₂.gates C₁.out C₁.depth C₁.wf C₂.wf
    C₁.out_lt (fun j => Finset.le_sup (f := fun j => boolDepthWire n C₁.gates (C₁.out j))
      (Finset.mem_univ j))).2.2 (C₂.out i) (C₂.out_lt i)
  have h2 : boolDepthWire k C₂.gates (C₂.out i) ≤ C₂.depth :=
    Finset.le_sup (f := fun j => boolDepthWire k C₂.gates (C₂.out j)) (Finset.mem_univ i)
  calc boolDepthWire n (C₁.comp C₂).gates ((C₁.comp C₂).out i)
      ≤ boolDepthWire k C₂.gates (C₂.out i) + C₁.depth := h
    _ ≤ C₂.depth + C₁.depth := Nat.add_le_add_right h2 C₁.depth
    _ = C₁.depth + C₂.depth := Nat.add_comm _ _

/-- Parallel product of two Boolean DAG circuits sharing the same `n` inputs. -/
def BoolCirc.par {n m₁ m₂ : ℕ} (C₁ : BoolCirc n m₁) (C₂ : BoolCirc n m₂) :
    BoolCirc n (m₁ + m₂) where
  gates := C₂.gates.map (BoolGate.remap (remapWire n (n + C₁.gates.length) Fin.val)) ++ C₁.gates
  out i :=
    if h : i.1 < m₁ then C₁.out ⟨i.1, h⟩
    else remapWire n (n + C₁.gates.length) Fin.val (C₂.out ⟨i.1 - m₁, by omega⟩)
  wf := (boolGraft_props (fun _ => false) C₁.gates C₂.gates Fin.val 0 C₁.wf C₂.wf
    (fun j => Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _))
    (fun j => by
      have h0 := boolDepthWire_append_of_lt C₁.gates [] j.2
      simp only [List.append_nil, boolDepthWire] at h0; omega)).1
  out_lt i := by
    simp only [List.length_append, List.length_map]
    split_ifs with h
    · have := C₁.out_lt ⟨i.1, h⟩; omega
    · have ho := C₂.out_lt ⟨i.1 - m₁, by omega⟩
      unfold remapWire; split_ifs <;> omega

/-- Left output block evaluation of `BoolCirc.par`. -/
theorem BoolCirc.eval_par_left {n m₁ m₂ : ℕ} (C₁ : BoolCirc n m₁) (C₂ : BoolCirc n m₂)
    (x : Fin n → Bool) (i : Fin (m₁ + m₂)) (hi : i.1 < m₁) :
    (C₁.par C₂).eval x i = C₁.eval x ⟨i.1, hi⟩ := by
  simp only [BoolCirc.eval, BoolCirc.par, hi, ↓reduceDIte]
  exact boolEvalWire_append_of_lt x _ C₁.gates (C₁.out_lt ⟨i.1, hi⟩)

/-- Right output block evaluation of `BoolCirc.par`. -/
theorem BoolCirc.eval_par_right {n m₁ m₂ : ℕ} (C₁ : BoolCirc n m₁) (C₂ : BoolCirc n m₂)
    (x : Fin n → Bool) (i : Fin (m₁ + m₂)) (hi : ¬i.1 < m₁) :
    (C₁.par C₂).eval x i = C₂.eval x ⟨i.1 - m₁, by omega⟩ := by
  simp only [BoolCirc.eval, BoolCirc.par, hi, ↓reduceDIte]
  have h := (boolGraft_props x C₁.gates C₂.gates Fin.val 0 C₁.wf C₂.wf
    (fun j => Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _))
    (fun j => by
      have h0 := boolDepthWire_append_of_lt C₁.gates [] j.2
      simp only [List.append_nil, boolDepthWire] at h0; omega)).2.1
    (C₂.out ⟨i.1 - m₁, by omega⟩) (C₂.out_lt _)
  rw [h]; congr 1; ext j
  have h0 := boolEvalWire_append_of_lt x C₁.gates [] j.2
  simpa [boolEvalWire] using h0

/-- Exact size of `BoolCirc.par`. -/
@[simp] theorem BoolCirc.size_par {n m₁ m₂ : ℕ} (C₁ : BoolCirc n m₁) (C₂ : BoolCirc n m₂) :
    (C₁.par C₂).size = C₁.size + C₂.size := by
  simp [BoolCirc.size, BoolCirc.par, Nat.add_comm]

/-- Depth bound of `BoolCirc.par`: `max C₁.depth C₂.depth`. -/
theorem BoolCirc.depth_par_le {n m₁ m₂ : ℕ} (C₁ : BoolCirc n m₁) (C₂ : BoolCirc n m₂) :
    (C₁.par C₂).depth ≤ max C₁.depth C₂.depth := by
  unfold BoolCirc.depth
  refine Finset.sup_le fun i _ => ?_
  dsimp only [BoolCirc.par]
  split_ifs with hi
  · rw [boolDepthWire_append_of_lt _ C₁.gates (C₁.out_lt ⟨i.1, hi⟩)]
    exact le_trans (Finset.le_sup (f := fun j => boolDepthWire n C₁.gates (C₁.out j))
      (Finset.mem_univ (⟨i.1, hi⟩ : Fin m₁))) (le_max_left _ _)
  · have h := (boolGraft_props (fun _ => false) C₁.gates C₂.gates Fin.val 0 C₁.wf C₂.wf
      (fun j => Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _))
      (fun j => by
        have h0 := boolDepthWire_append_of_lt C₁.gates [] j.2
        simp only [List.append_nil, boolDepthWire] at h0; omega)).2.2
      (C₂.out ⟨i.1 - m₁, by omega⟩) (C₂.out_lt _)
    have h2 : boolDepthWire n C₂.gates (C₂.out ⟨i.1 - m₁, by omega⟩) ≤ C₂.depth :=
      Finset.le_sup (f := fun j => boolDepthWire n C₂.gates (C₂.out j))
        (Finset.mem_univ (⟨i.1 - m₁, by omega⟩ : Fin m₂))
    rw [Nat.add_zero] at h
    exact le_trans (le_trans h h2) (le_max_right _ _)

/-- Zero-cost output-arity cast for `BoolCirc`. -/
def BoolCirc.castOut {n m₁ m₂ : ℕ} (h : m₁ = m₂) (C : BoolCirc n m₁) : BoolCirc n m₂ := h ▸ C

/-- Evaluation of `BoolCirc.castOut`. -/
@[simp] theorem BoolCirc.eval_castOut {n m₁ m₂ : ℕ} (h : m₁ = m₂) (C : BoolCirc n m₁)
    (x : Fin n → Bool) (k : Fin m₂) :
    (BoolCirc.castOut h C).eval x k = C.eval x ⟨k.1, h ▸ k.2⟩ := by
  cases h; rfl

/-- Size of `BoolCirc.castOut`. -/
@[simp] theorem BoolCirc.size_castOut {n m₁ m₂ : ℕ} (h : m₁ = m₂) (C : BoolCirc n m₁) :
    (BoolCirc.castOut h C).size = C.size := by
  cases h; rfl

/-- Depth of `BoolCirc.castOut`. -/
@[simp] theorem BoolCirc.depth_castOut {n m₁ m₂ : ℕ} (h : m₁ = m₂) (C : BoolCirc n m₁) :
    (BoolCirc.castOut h C).depth = C.depth := by
  cases h; rfl

/-- Indexed parallel fan-out of `r` single-output Boolean circuits. -/
def BoolCirc.parVec {n : ℕ} : ∀ {r : ℕ}, (Fin r → BoolCirc n 1) → BoolCirc n r
  | 0, _ => { gates := [], out := Fin.elim0, wf := trivial, out_lt := fun i => Fin.elim0 i }
  | r + 1, Cs => (BoolCirc.parVec (fun i : Fin r => Cs i.castSucc)).par (Cs (Fin.last r))

/-- Exact evaluation of `BoolCirc.parVec`. -/
theorem BoolCirc.eval_parVec {n : ℕ} :
    ∀ {r : ℕ} (Cs : Fin r → BoolCirc n 1) (x : Fin n → Bool) (i : Fin r),
      (BoolCirc.parVec Cs).eval x i = (Cs i).eval x 0
  | 0, _, _, i => Fin.elim0 i
  | r + 1, Cs, x, i => by
      dsimp only [BoolCirc.parVec]
      by_cases hi : i.1 < r
      · rw [BoolCirc.eval_par_left _ _ x i hi, BoolCirc.eval_parVec]; rfl
      · rw [BoolCirc.eval_par_right _ _ x i hi]
        have hiEq : i = Fin.last r := Fin.ext (by have := i.2; simp [Fin.last]; omega)
        subst hiEq; congr 1; exact Fin.ext (by simp)

/-- Exact size of `BoolCirc.parVec`. -/
theorem BoolCirc.size_parVec {n : ℕ} :
    ∀ {r : ℕ} (Cs : Fin r → BoolCirc n 1),
      (BoolCirc.parVec Cs).size = ∑ i : Fin r, (Cs i).size
  | 0, _ => rfl
  | r + 1, Cs => by
      simp only [BoolCirc.parVec, BoolCirc.size_par, BoolCirc.size_parVec, Fin.sum_univ_castSucc]

/-- Depth bound of `BoolCirc.parVec`. -/
theorem BoolCirc.depth_parVec_le {n D : ℕ} :
    ∀ {r : ℕ} (Cs : Fin r → BoolCirc n 1),
      (∀ i : Fin r, (Cs i).depth ≤ D) → (BoolCirc.parVec Cs).depth ≤ D
  | 0, _, _ => by simp [BoolCirc.parVec, BoolCirc.depth]
  | r + 1, Cs, hD => by
      dsimp only [BoolCirc.parVec]
      refine le_trans (BoolCirc.depth_par_le _ _) (max_le ?_ (hD (Fin.last r)))
      exact BoolCirc.depth_parVec_le _ (fun i => hD i.castSucc)

/-- Indexed parallel fan-out of `r` multi-output Boolean circuits `Fin r → BoolCirc n w`. -/
def BoolCirc.parBlocks {n w : ℕ} : ∀ {r : ℕ}, (Fin r → BoolCirc n w) → BoolCirc n (r * w)
  | 0, _ => BoolCirc.castOut (by simp)
      { gates := [], out := Fin.elim0, wf := trivial, out_lt := fun i => Fin.elim0 i }
  | r + 1, Cs =>
      BoolCirc.castOut (by ring)
        ((BoolCirc.parBlocks (fun i : Fin r => Cs i.castSucc)).par (Cs (Fin.last r)))

/-- Exact evaluation of `BoolCirc.parBlocks` at block `b : Fin r`, offset `j : Fin w`. -/
theorem BoolCirc.eval_parBlocks {n w : ℕ} :
    ∀ {r : ℕ} (Cs : Fin r → BoolCirc n w) (x : Fin n → Bool) (b : Fin r) (j : Fin w),
      (BoolCirc.parBlocks Cs).eval x
        ⟨b.1 * w + j.1, by have := b.2; have := j.2; nlinarith⟩ = (Cs b).eval x j
  | 0, _, _, b, _ => Fin.elim0 b
  | r + 1, Cs, x, b, j => by
      dsimp only [BoolCirc.parBlocks]
      rw [BoolCirc.eval_castOut]
      by_cases hb : b.1 < r
      · have hlt : b.1 * w + j.1 < r * w := by have := j.2; nlinarith
        rw [BoolCirc.eval_par_left _ _ x _ hlt]
        exact BoolCirc.eval_parBlocks (fun i : Fin r => Cs i.castSucc) x ⟨b.1, hb⟩ j
      · have hbEq : b = Fin.last r := Fin.ext (by have := b.2; simp [Fin.last]; omega)
        subst hbEq
        have hnot : ¬(r * w + j.1 < r * w) := by omega
        rw [BoolCirc.eval_par_right _ _ x _ hnot]
        congr 1; exact Fin.ext (by simp)

/-- Exact size of `BoolCirc.parBlocks`. -/
theorem BoolCirc.size_parBlocks {n w : ℕ} :
    ∀ {r : ℕ} (Cs : Fin r → BoolCirc n w),
      (BoolCirc.parBlocks Cs).size = ∑ i : Fin r, (Cs i).size
  | 0, _ => by simp only [BoolCirc.parBlocks, BoolCirc.size_castOut]; rfl
  | r + 1, Cs => by
      simp only [BoolCirc.parBlocks, BoolCirc.size_castOut, BoolCirc.size_par,
        BoolCirc.size_parBlocks, Fin.sum_univ_castSucc]

/-- Depth bound of `BoolCirc.parBlocks`. -/
theorem BoolCirc.depth_parBlocks_le {n w D : ℕ} :
    ∀ {r : ℕ} (Cs : Fin r → BoolCirc n w),
      (∀ i : Fin r, (Cs i).depth ≤ D) → (BoolCirc.parBlocks Cs).depth ≤ D
  | 0, _, _ => by simp [BoolCirc.parBlocks, BoolCirc.depth]
  | r + 1, Cs, hD => by
      dsimp only [BoolCirc.parBlocks]
      rw [BoolCirc.depth_castOut]
      refine le_trans (BoolCirc.depth_par_le _ _) (max_le ?_ (hD (Fin.last r)))
      exact BoolCirc.depth_parBlocks_le _ (fun i => hD i.castSucc)

/-! ### Section 3.1: Constant-Depth Boolean Gadgets (`muxCirc`, `fullAdderCirc`, `cmpBitCirc`) -/

/-- 2-to-1 Boolean multiplexer: inputs `(sel, a, b) ↦ if sel then b else a`.
Uses `4` gates (`(!sel && a) || (sel && b)`) and depth `3`. -/
def muxCirc : BoolCirc 3 1 where
  -- wires: 0=sel, 1=a, 2=b, 3=!sel, 4=(!sel && a), 5=(sel && b), 6=(4 || 5)
  gates := [.or 4 5, .and 0 2, .and 3 1, .not 0]
  out _ := 6
  wf := by simp [BoolGatesWF, BoolGate.InputsLt]
  out_lt _ := by simp

/-- Exact semantics of `muxCirc`. -/
@[simp] theorem eval_muxCirc (x : Fin 3 → Bool) (i : Fin 1) :
    muxCirc.eval x i = if x 0 then x 2 else x 1 := by
  have h0 := Bool.eq_false_or_eq_true (x 0)
  have h1 := Bool.eq_false_or_eq_true (x 1)
  have h2 := Bool.eq_false_or_eq_true (x 2)
  simp only [BoolCirc.eval, muxCirc, boolEvalWire, BoolGate.evalWith, List.length_cons,
    List.length_nil]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [h0, h1, h2]

/-- Depth of `muxCirc` is `3`. -/
@[simp] theorem depth_muxCirc : muxCirc.depth = 3 := by decide

/-- Size of `muxCirc` is `4`. -/
@[simp] theorem size_muxCirc : muxCirc.size = 4 := rfl

/-- Full 1-bit adder: inputs `(a, b, cin)` → outputs `(sum, cout)` satisfying
`sum.toNat + 2 * cout.toNat = a.toNat + b.toNat + cin.toNat`.
Uses `14` gates and depth `6`. -/
def fullAdderCirc : BoolCirc 3 2 where
  -- wires: 0=a, 1=b, 2=cin
  -- 3=!a, 4=!b, 5=(a && !b), 6=(!a && b), 7=p=(5 || 6) [a xor b]
  -- 8=!p, 9=!cin, 10=(p && !cin), 11=(!p && cin), 12=sum=(10 || 11)
  -- 13=(a && b), 14=(cin && p), 15=cout=(13 || 14)
  gates := [.or 13 14, .and 2 7, .and 0 1,
            .or 10 11, .and 8 2, .and 7 9, .not 2, .not 7,
            .or 5 6, .and 3 1, .and 0 4, .not 1, .not 0]
  out i := if i.1 = 0 then 12 else 15
  wf := by simp [BoolGatesWF, BoolGate.InputsLt]
  out_lt i := by fin_cases i <;> simp

/-- Exact arithmetic specification of `fullAdderCirc`. -/
theorem eval_fullAdderCirc (x : Fin 3 → Bool) :
    (fullAdderCirc.eval x 0).toNat + 2 * (fullAdderCirc.eval x 1).toNat =
      (x 0).toNat + (x 1).toNat + (x 2).toNat := by
  have h0 := Bool.eq_false_or_eq_true (x 0)
  have h1 := Bool.eq_false_or_eq_true (x 1)
  have h2 := Bool.eq_false_or_eq_true (x 2)
  simp only [BoolCirc.eval, fullAdderCirc, boolEvalWire, BoolGate.evalWith, List.length_cons,
    List.length_nil]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [h0, h1, h2]

/-- Depth of `fullAdderCirc` is `6`. -/
@[simp] theorem depth_fullAdderCirc : fullAdderCirc.depth = 6 := by decide

/-- Size of `fullAdderCirc` is `13`. -/
@[simp] theorem size_fullAdderCirc : fullAdderCirc.size = 13 := rfl

/-- 1-bit comparator: inputs `(a, b)` → outputs `(eq, gt)` where `eq = (a == b)` and
`gt = (a && !b)`. Uses `5` gates and depth `3`. -/
def cmpBitCirc : BoolCirc 2 2 where
  -- wires: 0=a, 1=b, 2=!a, 3=!b, 4=(a && b), 5=(!a && !b), 6=eq=(4 || 5), 7=gt=(a && !b)
  gates := [.and 0 3, .or 4 5, .and 2 3, .and 0 1, .not 1, .not 0]
  out i := if i.1 = 0 then 6 else 7
  wf := by simp [BoolGatesWF, BoolGate.InputsLt]
  out_lt i := by fin_cases i <;> simp

/-- Exact specification of `cmpBitCirc`. -/
theorem eval_cmpBitCirc (x : Fin 2 → Bool) :
    cmpBitCirc.eval x 0 = decide ((x 0).toNat = (x 1).toNat) ∧
    cmpBitCirc.eval x 1 = decide ((x 1).toNat < (x 0).toNat) := by
  have h0 := Bool.eq_false_or_eq_true (x 0)
  have h1 := Bool.eq_false_or_eq_true (x 1)
  simp only [BoolCirc.eval, cmpBitCirc, boolEvalWire, BoolGate.evalWith, List.length_cons,
    List.length_nil]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [h0, h1]

/-- Depth of `cmpBitCirc` is `3`. -/
@[simp] theorem depth_cmpBitCirc : cmpBitCirc.depth = 3 := by decide

/-- Size of `cmpBitCirc` is `6`. -/
@[simp] theorem size_cmpBitCirc : cmpBitCirc.size = 6 := rfl

/-- Comparator combine gadget: inputs `(eqHi, gtHi, eqLo, gtLo)` → outputs
`(eqHi && eqLo, gtHi || (eqHi && gtLo))`. Uses `3` gates and depth `2`. -/
def cmpCombineCirc : BoolCirc 4 2 where
  -- wires: 0=eqHi, 1=gtHi, 2=eqLo, 3=gtLo, 4=(0 && 2), 5=(0 && 3), 6=(1 || 5)
  gates := [.or 1 5, .and 0 3, .and 0 2]
  out i := if i.1 = 0 then 4 else 6
  wf := by simp [BoolGatesWF, BoolGate.InputsLt]
  out_lt i := by fin_cases i <;> simp

/-- Exact evaluation of `cmpCombineCirc`. -/
theorem eval_cmpCombineCirc (x : Fin 4 → Bool) :
    cmpCombineCirc.eval x 0 = (x 0 && x 2) ∧
    cmpCombineCirc.eval x 1 = (x 1 || (x 0 && x 3)) := by
  simp [BoolCirc.eval, cmpCombineCirc, boolEvalWire, BoolGate.evalWith]

/-- Depth of `cmpCombineCirc` is `2`. -/
@[simp] theorem depth_cmpCombineCirc : cmpCombineCirc.depth = 2 := by decide

/-- Size of `cmpCombineCirc` is `3`. -/
@[simp] theorem size_cmpCombineCirc : cmpCombineCirc.size = 3 := rfl

/-! ## Section 4: `O(log B)`-Depth Parallel Binary Arithmetic & Comparison -/

/-- Decodes a `B`-bit little-endian Boolean vector to a natural number `< 2 ^ B`. -/
def bitsToNat {B : ℕ} (v : Fin B → Bool) : ℕ :=
  ∑ i : Fin B, (v i).toNat * 2 ^ i.1

/-- Encodes a natural number `x` as its `B` least-significant bits (little-endian). -/
def natToBits (B x : ℕ) : Fin B → Bool :=
  fun i => x.testBit i.1

/-- Every `B`-bit binary vector decodes to a number strictly less than `2 ^ B`. -/
theorem bitsToNat_lt {B : ℕ} (v : Fin B → Bool) : bitsToNat v < 2 ^ B := by
  induction B with
  | zero => simp [bitsToNat]
  | succ B ih =>
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      have hlo : ∑ i : Fin B, (v i.castSucc).toNat * 2 ^ i.1 < 2 ^ B := ih (fun i => v i.castSucc)
      have hhi : (v (Fin.last B)).toNat ≤ 1 := by cases v (Fin.last B) <;> simp
      have hmul : (v (Fin.last B)).toNat * 2 ^ B ≤ 2 ^ B := by
        calc (v (Fin.last B)).toNat * 2 ^ B ≤ 1 * 2 ^ B := Nat.mul_le_mul_right _ hhi
          _ = 2 ^ B := one_mul _
      rw [pow_succ]; simp only [Fin.val_castSucc, Fin.val_last] at *; omega

/-- Splitting a `(B + B)`-bit vector into low `B` bits and high `B` bits. -/
theorem bitsToNat_double {B : ℕ} (v : Fin (2 * B) → Bool) :
    bitsToNat v =
      bitsToNat (fun i : Fin B => v ⟨i.1, by omega⟩) +
        2 ^ B * bitsToNat (fun i : Fin B => v ⟨B + i.1, by omega⟩) := by
  unfold bitsToNat
  let e : Fin (B + B) ≃ Fin (2 * B) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (v ⟨B + i.1, by omega⟩).toNat * 2 ^ (B + i.1) = 2 ^ B * ((v ⟨B + i.1, by omega⟩).toNat * 2 ^ i.1)
  rw [pow_add]; ring

/-- Decoding `natToBits B x` yields `x % 2 ^ B`. -/
theorem bitsToNat_natToBits_mod (B x : ℕ) : bitsToNat (natToBits B x) = x % 2 ^ B := by
  induction B generalizing x with
  | zero => simp [bitsToNat, Nat.mod_one]
  | succ B ih =>
      unfold bitsToNat
      rw [Fin.sum_univ_succ]
      simp only [natToBits, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Nat.testBit_zero]
      have hsum : ∑ i : Fin B, (x.testBit (i.1 + 1)).toNat * 2 ^ (i.1 + 1) =
          2 * bitsToNat (natToBits B (x / 2)) := by
        unfold bitsToNat natToBits
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.testBit_succ, pow_succ]; ring
      rw [hsum, ih (x / 2)]
      have hmod : x % 2 ^ (B + 1) = x % 2 + 2 * ((x / 2) % 2 ^ B) := by
        have h1 : x = x % 2 + 2 * (x / 2) := (Nat.mod_add_div x 2).symm
        have h2 : x / 2 = (x / 2) % 2 ^ B + 2 ^ B * ((x / 2) / 2 ^ B) :=
          (Nat.mod_add_div (x / 2) (2 ^ B)).symm
        have hlt : x % 2 + 2 * ((x / 2) % 2 ^ B) < 2 ^ (B + 1) := by
          have := Nat.mod_lt x (by omega : 0 < 2)
          have := Nat.mod_lt (x / 2) (Nat.pos_of_ne_zero (by positivity : 2 ^ B ≠ 0))
          rw [pow_succ']; omega
        calc x % 2 ^ (B + 1)
            = (x % 2 + 2 * ((x / 2) % 2 ^ B) + 2 ^ (B + 1) * ((x / 2) / 2 ^ B)) % 2 ^ (B + 1) := by
              congr 1; rw [pow_succ']; nlinarith
          _ = (x % 2 + 2 * ((x / 2) % 2 ^ B)) % 2 ^ (B + 1) := Nat.add_mul_mod_self_left _ _ _
          _ = x % 2 + 2 * ((x / 2) % 2 ^ B) := Nat.mod_eq_of_lt hlt
      rw [hmod]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

/-- Exact round-trip decoding for `x < 2 ^ B`. -/
theorem bitsToNat_natToBits {B x : ℕ} (hx : x < 2 ^ B) : bitsToNat (natToBits B x) = x := by
  rw [bitsToNat_natToBits_mod, Nat.mod_eq_of_lt hx]

/-- Exact round-trip encoding: `natToBits B (bitsToNat f) = f` for any `B`-bit vector `f`. -/
theorem natToBits_bitsToNat : ∀ {B : ℕ} (f : Fin B → Bool), natToBits B (bitsToNat f) = f
  | 0, _ => funext fun i => Fin.elim0 i
  | B + 1, f => by
      ext i
      unfold natToBits bitsToNat
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      have htail : ∑ j : Fin B, (f j.succ).toNat * 2 ^ (j.1 + 1) =
          2 * bitsToNat (fun j : Fin B => f j.succ) := by
        unfold bitsToNat
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]; ring
      rw [htail]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero, Nat.testBit_zero]
        cases h0 : f 0 <;> simp [Nat.add_mul_mod_self_left]
      · simp only [Fin.val_succ, Nat.testBit_succ]
        have hdiv : ((f 0).toNat + 2 * bitsToNat (fun k : Fin B => f k.succ)) / 2 =
            bitsToNat (fun k : Fin B => f k.succ) := by
          cases f 0 with
          | false => simp
          | true => simp; omega
        rw [hdiv]
        exact congrFun (natToBits_bitsToNat (fun k : Fin B => f k.succ)) j

/-- All-zero bit vector decodes to `0`. -/
@[simp] theorem bitsToNat_zero (B : ℕ) : bitsToNat (fun _ : Fin B => false) = 0 := by
  simp [bitsToNat]

/-! ### Section 4.1: 3-Way Recursive Carry-Select Adder (`addPow2Circ`, `depth = O(log B)`) -/

/-- Recursive carry-select parallel adder on `2 ^ r`-bit unsigned integers:
inputs `(a : 2^r, b : 2^r, cin : 1)` → outputs `(sum : 2^r, cout : 1)`.
Achieves exact logarithmic depth `≤ 3 * r + 6` and quadratic size `≤ 30 * 3 ^ r ≤ 30 * (2 ^ r) ^ 2`. -/
def addPow2Circ : ∀ r : ℕ, BoolCirc (2 * 2 ^ r + 1) (2 ^ r + 1)
  | 0 => fullAdderCirc
  | r + 1 =>
      let B := 2 ^ r
      let N := 2 * 2 ^ (r + 1) + 1
      -- Route low half `(a_lo, b_lo, cin)`, high half with `cin = 0`, high half with `cin = 1`
      let loIn : BoolCirc N (2 * B + 1) :=
        BoolCirc.wire fun i =>
          if h1 : i.1 < B then ⟨i.1, by simp [N, B, pow_succ]; omega⟩
          else if h2 : i.1 < 2 * B then ⟨2 * B + (i.1 - B), by simp [N, B, pow_succ]; omega⟩
          else ⟨4 * B, by simp [N, B, pow_succ]; omega⟩
      let hiBase : BoolCirc N (2 * B) :=
        BoolCirc.wire fun i =>
          if h1 : i.1 < B then ⟨B + i.1, by simp [N, B, pow_succ]; omega⟩
          else ⟨3 * B + (i.1 - B), by have hi := i.2; simp [N, B, pow_succ] at hi ⊢; omega⟩
      let hi0In : BoolCirc N (2 * B + 1) := hiBase.par (BoolCirc.const1 N false)
      let hi1In : BoolCirc N (2 * B + 1) := hiBase.par (BoolCirc.const1 N true)
      let loRun := loIn.comp (addPow2Circ r)
      let hi0Run := hi0In.comp (addPow2Circ r)
      let hi1Run := hi1In.comp (addPow2Circ r)
      let stage1 : BoolCirc N ((B + 1) + (B + 1) + (B + 1)) := (loRun.par hi0Run).par hi1Run
      -- Select `(s_hi, cout)` via `B + 1` parallel 2-to-1 MUXes controlled by `c_mid = wire B`
      let muxes : BoolCirc ((B + 1) + (B + 1) + (B + 1)) (B + 1) :=
        BoolCirc.parVec fun k : Fin (B + 1) =>
          (BoolCirc.wire (n := (B + 1) + (B + 1) + (B + 1)) (m := 3) fun t : Fin 3 =>
            if t.1 = 0 then
              ⟨B, Nat.lt_of_lt_of_le (Nat.lt_succ_self B)
                ((Nat.le_add_right (B + 1) _).trans (Nat.le_add_right _ _))⟩
            else if t.1 = 1 then ⟨(B + 1) + k.1, by have := k.2; omega⟩
            else ⟨2 * (B + 1) + k.1, by have := k.2; omega⟩).comp muxCirc
      let loPass : BoolCirc ((B + 1) + (B + 1) + (B + 1)) B :=
        BoolCirc.wire fun k : Fin B => ⟨k.1, by have := k.2; omega⟩
      let stage2 : BoolCirc ((B + 1) + (B + 1) + (B + 1)) (2 ^ (r + 1) + 1) :=
        BoolCirc.castOut (by simp [B, pow_succ]; omega) (loPass.par muxes)
      stage1.comp stage2

/-- Exact arithmetic specification of `addPow2Circ`. -/
theorem eval_addPow2Circ :
    ∀ (r : ℕ) (x : Fin (2 * 2 ^ r + 1) → Bool),
      let out := (addPow2Circ r).eval x
      bitsToNat (fun i : Fin (2 ^ r) => out ⟨i.1, by omega⟩) +
        2 ^ (2 ^ r) * (out ⟨2 ^ r, by omega⟩).toNat =
      bitsToNat (fun i : Fin (2 ^ r) => x ⟨i.1, by omega⟩) +
        bitsToNat (fun i : Fin (2 ^ r) => x ⟨2 ^ r + i.1, by omega⟩) +
        (x ⟨2 * 2 ^ r, by omega⟩).toNat
  | 0, x => by
      simp only [addPow2Circ, pow_zero, bitsToNat, mul_one, pow_one]
      have h := eval_fullAdderCirc x
      simpa [Nat.mul_comm] using h
  | r + 1, x => by
      dsimp only
      let B := 2 ^ r
      let N := 2 * 2 ^ (r + 1) + 1
      let aLo : Fin B → Bool := fun i => x ⟨i.1, by simp [B, pow_succ]; omega⟩
      let aHi : Fin B → Bool := fun i => x ⟨B + i.1, by simp [B, pow_succ]; omega⟩
      let bLo : Fin B → Bool := fun i => x ⟨2 * B + i.1, by simp [B, pow_succ]; omega⟩
      let bHi : Fin B → Bool := fun i => x ⟨3 * B + i.1, by simp [B, pow_succ]; omega⟩
      let cin : Bool := x ⟨4 * B, by simp [B, pow_succ]; omega⟩
      have ha : bitsToNat (fun i : Fin (2 ^ (r + 1)) => x ⟨i.1, by omega⟩) =
          bitsToNat aLo + 2 ^ B * bitsToNat aHi := by
        have h := bitsToNat_double (B := B)
          (fun i : Fin (2 * B) => x ⟨i.1, by simp [B, pow_succ]; omega⟩)
        have hcast : bitsToNat (fun i : Fin (2 ^ (r + 1)) => x ⟨i.1, by omega⟩) =
            bitsToNat (fun i : Fin (2 * B) => x ⟨i.1, by simp [B, pow_succ]; omega⟩) := by
          unfold bitsToNat
          let e : Fin (2 * B) ≃ Fin (2 ^ (r + 1)) := finCongr (by simp [B, pow_succ]; omega)
          rw [← Equiv.sum_comp e]; rfl
        rw [hcast, h]
      have hb : bitsToNat (fun i : Fin (2 ^ (r + 1)) => x ⟨2 ^ (r + 1) + i.1, by omega⟩) =
          bitsToNat bLo + 2 ^ B * bitsToNat bHi := by
        have h := bitsToNat_double (B := B)
          (fun i : Fin (2 * B) => x ⟨2 * B + i.1, by simp [B, pow_succ]; omega⟩)
        have hcast : bitsToNat (fun i : Fin (2 ^ (r + 1)) => x ⟨2 ^ (r + 1) + i.1, by omega⟩) =
            bitsToNat (fun i : Fin (2 * B) => x ⟨2 * B + i.1, by simp [B, pow_succ]; omega⟩) := by
          unfold bitsToNat
          let e : Fin (2 * B) ≃ Fin (2 ^ (r + 1)) := finCongr (by simp [B, pow_succ]; omega)
          rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h2 : 2 ^ (r + 1) + i.1 = 2 * B + i.1 := by simp [B, pow_succ]; omega
          simp [e, h2]
        rw [hcast, h]
        congr 1; congr 1
        refine congrArg bitsToNat (funext fun i => congrArg x (Fin.ext (by
          change 2 * B + (B + i.1) = 3 * B + i.1; omega)))
      let xLo : Fin (2 * B + 1) → Bool := fun i =>
        if h1 : i.1 < B then aLo ⟨i.1, h1⟩
        else if h2 : i.1 < 2 * B then bLo ⟨i.1 - B, by omega⟩
        else cin
      let xHi0 : Fin (2 * B + 1) → Bool := fun i =>
        if h1 : i.1 < B then aHi ⟨i.1, h1⟩
        else if h2 : i.1 < 2 * B then bHi ⟨i.1 - B, by omega⟩
        else false
      let xHi1 : Fin (2 * B + 1) → Bool := fun i =>
        if h1 : i.1 < B then aHi ⟨i.1, h1⟩
        else if h2 : i.1 < 2 * B then bHi ⟨i.1 - B, by omega⟩
        else true
      have hihLo := eval_addPow2Circ r xLo
      have hihHi0 := eval_addPow2Circ r xHi0
      have hihHi1 := eval_addPow2Circ r xHi1
      let oLo := (addPow2Circ r).eval xLo
      let oHi0 := (addPow2Circ r).eval xHi0
      let oHi1 := (addPow2Circ r).eval xHi1
      let cmid := oLo ⟨B, by omega⟩
      have hEqLo : (BoolCirc.wire (n := N) (m := 2 * B + 1) fun i =>
          if h1 : i.1 < B then ⟨i.1, by simp [N, B, pow_succ]; omega⟩
          else if h2 : i.1 < 2 * B then ⟨2 * B + (i.1 - B), by simp [N, B, pow_succ]; omega⟩
          else ⟨4 * B, by simp [N, B, pow_succ]; omega⟩).eval x = xLo := by
        ext j; simp only [BoolCirc.eval_wire, xLo, aLo, bLo, cin]; split_ifs <;> rfl
      have hEqHi : ∀ c : Bool, ((BoolCirc.wire (n := N) (m := 2 * B) fun i =>
          if h1 : i.1 < B then ⟨B + i.1, by simp [N, B, pow_succ]; omega⟩
          else ⟨3 * B + (i.1 - B), by have hi := i.2; simp [N, B, pow_succ] at hi ⊢; omega⟩).par
          (BoolCirc.const1 N c)).eval x =
          fun i : Fin (2 * B + 1) =>
            if h1 : i.1 < B then aHi ⟨i.1, h1⟩
            else if h2 : i.1 < 2 * B then bHi ⟨i.1 - B, by omega⟩ else c := by
        intro c; ext j
        by_cases h2 : j.1 < 2 * B
        · rw [BoolCirc.eval_par_left _ _ _ _ h2, BoolCirc.eval_wire]
          simp only [aHi, bHi]; split_ifs <;> rfl
        · rw [BoolCirc.eval_par_right _ _ _ _ h2, BoolCirc.eval_const1]
          have h1 : ¬j.1 < B := by omega
          simp [h1, h2]
      have hEqHi0 : ((BoolCirc.wire (n := N) (m := 2 * B) fun i =>
          if h1 : i.1 < B then ⟨B + i.1, by simp [N, B, pow_succ]; omega⟩
          else ⟨3 * B + (i.1 - B), by have hi := i.2; simp [N, B, pow_succ] at hi ⊢; omega⟩).par
          (BoolCirc.const1 N false)).eval x = xHi0 := hEqHi false
      have hEqHi1 : ((BoolCirc.wire (n := N) (m := 2 * B) fun i =>
          if h1 : i.1 < B then ⟨B + i.1, by simp [N, B, pow_succ]; omega⟩
          else ⟨3 * B + (i.1 - B), by have hi := i.2; simp [N, B, pow_succ] at hi ⊢; omega⟩).par
          (BoolCirc.const1 N true)).eval x = xHi1 := hEqHi true
      have hstage1_lo : ∀ k : Fin B,
          ((addPow2Circ (r + 1)).eval x) ⟨k.1, by simp [B, pow_succ]; omega⟩ = oLo ⟨k.1, by omega⟩ := by
        intro k
        have hk : k.1 < B := k.2
        have hlt1 : k.1 < (B + 1) + (B + 1) := by omega
        have hlt2 : k.1 < B + 1 := by omega
        dsimp only [addPow2Circ]
        rw [BoolCirc.eval_comp, BoolCirc.eval_castOut, BoolCirc.eval_par_left _ _ _ _ hk,
          BoolCirc.eval_wire, BoolCirc.eval_par_left _ _ _ _ hlt1,
          BoolCirc.eval_par_left _ _ _ _ hlt2, BoolCirc.eval_comp, hEqLo]
      have hstage1_hi : ∀ k : Fin (B + 1),
          ((addPow2Circ (r + 1)).eval x) ⟨B + k.1, by simp [B, pow_succ]; omega⟩ =
            if cmid then oHi1 k else oHi0 k := by
        intro k
        have hk : k.1 < B + 1 := k.2
        dsimp only [addPow2Circ]
        rw [BoolCirc.eval_comp, BoolCirc.eval_castOut]
        have hnot : ¬(B + k.1 < B) := by omega
        rw [BoolCirc.eval_par_right _ _ _ _ hnot, BoolCirc.eval_parVec, BoolCirc.eval_comp,
          eval_muxCirc]
        simp only [BoolCirc.eval_wire]
        have hc0 : (0 : Fin 3).1 = 0 := rfl
        have hc1 : (1 : Fin 3).1 = 1 := rfl
        have hc2 : (2 : Fin 3).1 ≠ 0 ∧ (2 : Fin 3).1 ≠ 1 := ⟨by decide, by decide⟩
        simp only [hc0, hc1, hc2.1, hc2.2, ↓reduceIte]
        have hsub0 : B + k.1 - B = k.1 := by omega
        have hlt1 : B < (B + 1) + (B + 1) := by omega
        have hlt2 : B < B + 1 := by omega
        have hnot2 : ¬(2 * (B + 1) + (B + k.1 - B) < (B + 1) + (B + 1)) := by omega
        have hlt3 : (B + 1) + (B + k.1 - B) < (B + 1) + (B + 1) := by omega
        have hnot3 : ¬((B + 1) + (B + k.1 - B) < B + 1) := by omega
        rw [BoolCirc.eval_par_left _ _ _ _ hlt1, BoolCirc.eval_par_left _ _ _ _ hlt2,
          BoolCirc.eval_comp]
        rw [BoolCirc.eval_par_right _ _ _ _ hnot2, BoolCirc.eval_comp]
        rw [BoolCirc.eval_par_left _ _ _ _ hlt3, BoolCirc.eval_par_right _ _ _ _ hnot3,
          BoolCirc.eval_comp, hEqLo, hEqHi0, hEqHi1]
        have hsub1 : (B + 1 + (B + k.1 - B)) - (B + 1) = k.1 := by omega
        have hsub2 : (2 * (B + 1) + (B + k.1 - B)) - ((B + 1) + (B + 1)) = k.1 := by omega
        change (if cmid then oHi1 ⟨_, _⟩ else oHi0 ⟨_, _⟩) = if cmid then oHi1 k else oHi0 k
        congr 1
        · exact congrArg oHi1 (Fin.ext hsub2)
        · exact congrArg oHi0 (Fin.ext hsub1)
      have hout_split :
          bitsToNat (fun i : Fin (2 ^ (r + 1)) => (addPow2Circ (r + 1)).eval x ⟨i.1, by omega⟩) =
            bitsToNat (fun i : Fin B => oLo ⟨i.1, by omega⟩) +
              2 ^ B * bitsToNat (fun i : Fin B =>
                if cmid then oHi1 ⟨i.1, by omega⟩ else oHi0 ⟨i.1, by omega⟩) := by
        have h := bitsToNat_double (B := B)
          (fun i : Fin (2 * B) => (addPow2Circ (r + 1)).eval x ⟨i.1, by simp [B, pow_succ]; omega⟩)
        have hcast :
            bitsToNat (fun i : Fin (2 ^ (r + 1)) => (addPow2Circ (r + 1)).eval x ⟨i.1, by omega⟩) =
            bitsToNat (fun i : Fin (2 * B) =>
              (addPow2Circ (r + 1)).eval x ⟨i.1, by simp [B, pow_succ]; omega⟩) := by
          unfold bitsToNat
          let e : Fin (2 * B) ≃ Fin (2 ^ (r + 1)) := finCongr (by simp [B, pow_succ]; omega)
          rw [← Equiv.sum_comp e]; rfl
        rw [hcast, h]
        congr 1
        · unfold bitsToNat
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only; rw [hstage1_lo i]
        · congr 1
          unfold bitsToNat
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only; rw [hstage1_hi ⟨i.1, by omega⟩]
      have hcout : (addPow2Circ (r + 1)).eval x ⟨2 ^ (r + 1), by omega⟩ =
          if cmid then oHi1 ⟨B, by omega⟩ else oHi0 ⟨B, by omega⟩ := by
        have h := hstage1_hi ⟨B, by omega⟩
        have hEq : (⟨2 ^ (r + 1), by omega⟩ : Fin (2 ^ (r + 1) + 1)) =
            ⟨B + B, by simp [B, pow_succ]; omega⟩ := Fin.ext (by simp [B, pow_succ]; omega)
        rw [hEq, h]
      have hpow2 : 2 ^ (2 ^ (r + 1)) = 2 ^ B * 2 ^ B := by
        rw [← pow_add]; congr 1; simp [B, pow_succ]; omega
      have hLoEq :
          bitsToNat (fun i : Fin B => oLo ⟨i.1, by omega⟩) + 2 ^ B * cmid.toNat =
            bitsToNat aLo + bitsToNat bLo + cin.toNat := by
        have hxLoA : (fun i : Fin B => xLo ⟨i.1, by omega⟩) = aLo := by ext i; simp [xLo, i.2]
        have hxLoB : (fun i : Fin B => xLo ⟨B + i.1, by omega⟩) = bLo := by
          ext i
          have h1 : ¬B + i.1 < B := by omega
          have h2 : B + i.1 < 2 * B := by omega
          simp [xLo, h1, h2]
        have hxLoC : xLo ⟨2 * B, by omega⟩ = cin := by
          have h1 : ¬2 * B < B := by omega
          simp [xLo, h1]
        simpa [oLo, cmid, hxLoA, hxLoB, hxLoC, B] using hihLo
      have hHi0Eq :
          bitsToNat (fun i : Fin B => oHi0 ⟨i.1, by omega⟩) + 2 ^ B * (oHi0 ⟨B, by omega⟩).toNat =
            bitsToNat aHi + bitsToNat bHi := by
        have hxA : (fun i : Fin B => xHi0 ⟨i.1, by omega⟩) = aHi := by ext i; simp [xHi0, i.2]
        have hxB : (fun i : Fin B => xHi0 ⟨B + i.1, by omega⟩) = bHi := by
          ext i
          have h1 : ¬B + i.1 < B := by omega
          have h2 : B + i.1 < 2 * B := by omega
          simp [xHi0, h1, h2]
        have hxC : xHi0 ⟨2 * B, by omega⟩ = false := by
          have h1 : ¬2 * B < B := by omega
          simp [xHi0, h1]
        simpa [oHi0, hxA, hxB, hxC, B] using hihHi0
      have hHi1Eq :
          bitsToNat (fun i : Fin B => oHi1 ⟨i.1, by omega⟩) + 2 ^ B * (oHi1 ⟨B, by omega⟩).toNat =
            bitsToNat aHi + bitsToNat bHi + 1 := by
        have hxA : (fun i : Fin B => xHi1 ⟨i.1, by omega⟩) = aHi := by ext i; simp [xHi1, i.2]
        have hxB : (fun i : Fin B => xHi1 ⟨B + i.1, by omega⟩) = bHi := by
          ext i
          have h1 : ¬B + i.1 < B := by omega
          have h2 : B + i.1 < 2 * B := by omega
          simp [xHi1, h1, h2]
        have hxC : xHi1 ⟨2 * B, by omega⟩ = true := by
          have h1 : ¬2 * B < B := by omega
          simp [xHi1, h1]
        simpa [oHi1, hxA, hxB, hxC, B] using hihHi1
      have hcinEq : x ⟨2 * 2 ^ (r + 1), by omega⟩ = cin := by
        congr 1; exact Fin.ext (by simp [B, pow_succ]; omega)
      rw [hout_split, hcout, hpow2, ha, hb, hcinEq]
      cases hcm : cmid
      · rw [hcm] at hLoEq
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, mul_zero, add_zero] at hLoEq ⊢
        have hm0 := congrArg (2 ^ B * ·) hHi0Eq
        linarith
      · rw [hcm] at hLoEq
        simp only [↓reduceIte, Bool.toNat_true, mul_one] at hLoEq ⊢
        have hm1 := congrArg (2 ^ B * ·) hHi1Eq
        linarith

/-- Exact logarithmic depth bound of `addPow2Circ`: `depth ≤ 3 * r + 6`. -/
theorem depth_addPow2Circ_le : ∀ r : ℕ, (addPow2Circ r).depth ≤ 3 * r + 6
  | 0 => by simp [addPow2Circ]
  | r + 1 => by
      dsimp only [addPow2Circ]
      refine le_trans (BoolCirc.depth_comp_le _ _) ?_
      have ih := depth_addPow2Circ_le r
      refine le_trans (Nat.add_le_add ?_ ?_) (by omega : (3 * r + 6) + 3 ≤ 3 * (r + 1) + 6)
      · refine le_trans (BoolCirc.depth_par_le _ _) (max_le ?_ ?_)
        · refine le_trans (BoolCirc.depth_par_le _ _) (max_le ?_ ?_)
          · refine le_trans (BoolCirc.depth_comp_le _ _) ?_
            simp only [BoolCirc.depth_wire, Nat.zero_add]; exact ih
          · refine le_trans (BoolCirc.depth_comp_le _ _) ?_
            refine le_trans (Nat.add_le_add ?_ ih) (by omega : 0 + (3 * r + 6) ≤ 3 * r + 6)
            exact le_trans (BoolCirc.depth_par_le _ _) (max_le (by simp) (by simp))
        · refine le_trans (BoolCirc.depth_comp_le _ _) ?_
          refine le_trans (Nat.add_le_add ?_ ih) (by omega : 0 + (3 * r + 6) ≤ 3 * r + 6)
          exact le_trans (BoolCirc.depth_par_le _ _) (max_le (by simp) (by simp))
      · rw [BoolCirc.depth_castOut]
        refine le_trans (BoolCirc.depth_par_le _ _) (max_le (by simp) ?_)
        refine BoolCirc.depth_parVec_le _ fun _ => ?_
        refine le_trans (BoolCirc.depth_comp_le _ _) ?_
        simp

private theorem size_addPow2Circ_aux : ∀ r : ℕ, (addPow2Circ r).size + 8 * 2 ^ r + 4 ≤ 25 * 3 ^ r
  | 0 => by simp [addPow2Circ]
  | r + 1 => by
      dsimp only [addPow2Circ]
      simp only [BoolCirc.size_comp, BoolCirc.size_castOut, BoolCirc.size_par, BoolCirc.size_wire,
        BoolCirc.size_const1, BoolCirc.size_parVec, size_muxCirc, Nat.zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have ih := size_addPow2Circ_aux r
      rw [pow_succ, pow_succ]
      omega

/-- Polynomial (quadratic) size bound of `addPow2Circ`: `size ≤ 25 * (2 ^ r) ^ 2`. -/
theorem size_addPow2Circ_le (r : ℕ) : (addPow2Circ r).size ≤ 25 * (2 ^ r) ^ 2 := by
  have h1 := size_addPow2Circ_aux r
  have h34 : 3 ^ r ≤ (2 ^ r) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by omega) r
  have hmul : 25 * 3 ^ r ≤ 25 * (2 ^ r) ^ 2 := Nat.mul_le_mul_left 25 h34
  omega

/-! ### Section 4.2: Constant-Depth 3-to-2 & 4-to-2 Carry-Save Compressors and Trees -/

/-- Constant-depth 3-to-2 carry-save adder on `B`-bit integers:
inputs `(x : B, y : B, z : B)` → outputs `(s : B, c : B)` with `c_0 = false`,
`s_i = x_i ⊕ y_i ⊕ z_i`, `c_{i+1} = maj(x_i, y_i, z_i)`.
Depth `≤ 6`, size `≤ 13 * B + 1`. -/
def csa3to2Circ (B : ℕ) : BoolCirc (3 * B) (2 * B) :=
  let fas : BoolCirc (3 * B) (B * 2) :=
    BoolCirc.parBlocks fun i : Fin B =>
      (BoolCirc.wire fun t : Fin 3 =>
        if t.1 = 0 then ⟨i.1, by omega⟩
        else if t.1 = 1 then ⟨B + i.1, by omega⟩
        else ⟨2 * B + i.1, by omega⟩).comp fullAdderCirc
  let sWire : BoolCirc (B * 2) B :=
    BoolCirc.wire fun i : Fin B => ⟨i.1 * 2, by omega⟩
  let cWire : BoolCirc (B * 2) B :=
    BoolCirc.parVec fun i : Fin B =>
      if h : i.1 = 0 then BoolCirc.const1 (B * 2) false
      else BoolCirc.wire fun _ => ⟨(i.1 - 1) * 2 + 1, by omega⟩
  fas.comp (BoolCirc.castOut (by omega) (sWire.par cWire))

/-- Exact carry-save invariant of `csa3to2Circ`: when `x + y + z < 2 ^ B`,
`bitsToNat s + bitsToNat c = bitsToNat x + bitsToNat y + bitsToNat z` with zero carry overflow. -/
theorem eval_csa3to2Circ {B : ℕ} (v : Fin (3 * B) → Bool)
    (hno : bitsToNat (fun i : Fin B => v ⟨i.1, by omega⟩) +
           bitsToNat (fun i : Fin B => v ⟨B + i.1, by omega⟩) +
           bitsToNat (fun i : Fin B => v ⟨2 * B + i.1, by omega⟩) < 2 ^ B) :
    let out := (csa3to2Circ B).eval v
    bitsToNat (fun i : Fin B => out ⟨i.1, by omega⟩) +
      bitsToNat (fun i : Fin B => out ⟨B + i.1, by omega⟩) =
    bitsToNat (fun i : Fin B => v ⟨i.1, by omega⟩) +
      bitsToNat (fun i : Fin B => v ⟨B + i.1, by omega⟩) +
      bitsToNat (fun i : Fin B => v ⟨2 * B + i.1, by omega⟩) := by
  dsimp only
  let faOut : Fin B → Fin 2 → Bool := fun i =>
    fullAdderCirc.eval fun t : Fin 3 =>
      if t.1 = 0 then v ⟨i.1, by omega⟩
      else if t.1 = 1 then v ⟨B + i.1, by omega⟩
      else v ⟨2 * B + i.1, by omega⟩
  have hcast : ∀ {a c : ℕ} (h : a = c) (C : BoolCirc (B * 2) a) (w) (k : Fin c),
      (BoolCirc.castOut h C).eval w k = C.eval w ⟨k.1, h ▸ k.2⟩ := by
    intro a c h C w k; cases h; rfl
  have hs : ∀ i : Fin B, (csa3to2Circ B).eval v ⟨i.1, by omega⟩ = faOut i 0 := by
    intro i
    dsimp only [csa3to2Circ]
    rw [BoolCirc.eval_comp, BoolCirc.eval_castOut, BoolCirc.eval_par_left _ _ _ _ i.2,
      BoolCirc.eval_wire]
    have hpb := BoolCirc.eval_parBlocks (n := 3 * B) (w := 2) (r := B)
      (fun k : Fin B => (BoolCirc.wire fun t : Fin 3 =>
        if t.1 = 0 then ⟨k.1, by omega⟩
        else if t.1 = 1 then ⟨B + k.1, by omega⟩
        else ⟨2 * B + k.1, by omega⟩).comp fullAdderCirc) v i 0
    have hidx : (⟨i.1 * 2, by omega⟩ : Fin (B * 2)) = ⟨i.1 * 2 + (0 : Fin 2).1, by omega⟩ :=
      Fin.ext (by simp)
    rw [hidx, hpb]
    simp only [BoolCirc.eval_comp, faOut]
    congr 1; ext t; simp only [BoolCirc.eval_wire]; split_ifs <;> rfl
  have hc : ∀ i : Fin B, (csa3to2Circ B).eval v ⟨B + i.1, by omega⟩ =
      if h : i.1 = 0 then false else faOut ⟨i.1 - 1, by omega⟩ 1 := by
    intro i
    dsimp only [csa3to2Circ]
    have hnot : ¬(B + i.1 < B) := by omega
    rw [BoolCirc.eval_comp, BoolCirc.eval_castOut, BoolCirc.eval_par_right _ _ _ _ hnot,
      BoolCirc.eval_parVec]
    have hsub : B + i.1 - B = i.1 := by omega
    simp only [hsub]
    split_ifs with h0
    · simp
    · simp only [BoolCirc.eval_wire]
      have hpb := BoolCirc.eval_parBlocks (n := 3 * B) (w := 2) (r := B)
        (fun k : Fin B => (BoolCirc.wire fun t : Fin 3 =>
          if t.1 = 0 then ⟨k.1, by omega⟩
          else if t.1 = 1 then ⟨B + k.1, by omega⟩
          else ⟨2 * B + k.1, by omega⟩).comp fullAdderCirc) v ⟨i.1 - 1, by omega⟩ 1
      have hidx : (⟨(i.1 - 1) * 2 + 1, by omega⟩ : Fin (B * 2)) =
          ⟨(⟨i.1 - 1, by omega⟩ : Fin B).1 * 2 + (1 : Fin 2).1, by omega⟩ := Fin.ext rfl
      rw [hidx, hpb]
      simp only [BoolCirc.eval_comp, faOut]
      congr 1; ext t; simp only [BoolCirc.eval_wire]; split_ifs <;> rfl
  have hbit : ∀ i : Fin B,
      (faOut i 0).toNat + 2 * (faOut i 1).toNat =
        (v ⟨i.1, by omega⟩).toNat + (v ⟨B + i.1, by omega⟩).toNat +
          (v ⟨2 * B + i.1, by omega⟩).toNat := by
    intro i
    have h := eval_fullAdderCirc (fun t : Fin 3 =>
      if t.1 = 0 then v ⟨i.1, by omega⟩
      else if t.1 = 1 then v ⟨B + i.1, by omega⟩
      else v ⟨2 * B + i.1, by omega⟩)
    simpa [faOut] using h
  have htotal :
      (∑ i : Fin B, (faOut i 0).toNat * 2 ^ i.1) +
        (∑ i : Fin B, (faOut i 1).toNat * 2 ^ (i.1 + 1)) =
      bitsToNat (fun i : Fin B => v ⟨i.1, by omega⟩) +
        bitsToNat (fun i : Fin B => v ⟨B + i.1, by omega⟩) +
        bitsToNat (fun i : Fin B => v ⟨2 * B + i.1, by omega⟩) := by
    unfold bitsToNat
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hb := hbit i
    rw [pow_succ]
    calc (faOut i 0).toNat * 2 ^ i.1 + (faOut i 1).toNat * (2 ^ i.1 * 2)
        = ((faOut i 0).toNat + 2 * (faOut i 1).toNat) * 2 ^ i.1 := by ring
      _ = ((v ⟨i.1, by omega⟩).toNat + (v ⟨B + i.1, by omega⟩).toNat +
            (v ⟨2 * B + i.1, by omega⟩).toNat) * 2 ^ i.1 := by rw [hb]
      _ = (v ⟨i.1, by omega⟩).toNat * 2 ^ i.1 + (v ⟨B + i.1, by omega⟩).toNat * 2 ^ i.1 +
            (v ⟨2 * B + i.1, by omega⟩).toNat * 2 ^ i.1 := by ring
  cases B with
  | zero => simp [bitsToNat]
  | succ B' =>
      have htop_zero : (faOut (Fin.last B') 1).toNat = 0 := by
        by_contra hne
        have h1 : 1 ≤ (faOut (Fin.last B') 1).toNat := by omega
        have hge : 2 ^ (B' + 1) ≤ ∑ i : Fin (B' + 1), (faOut i 1).toNat * 2 ^ (i.1 + 1) := by
          have hmem := Finset.single_le_sum
            (f := fun i : Fin (B' + 1) => (faOut i 1).toNat * 2 ^ (i.1 + 1))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last B'))
          have hlast : 2 ^ (B' + 1) ≤ (faOut (Fin.last B') 1).toNat * 2 ^ (B' + 1) := by
            calc 2 ^ (B' + 1) = 1 * 2 ^ (B' + 1) := (one_mul _).symm
              _ ≤ (faOut (Fin.last B') 1).toNat * 2 ^ (B' + 1) := Nat.mul_le_mul_right _ h1
          exact le_trans hlast (by simpa using hmem)
        omega
      have hcSum :
          bitsToNat (fun i : Fin (B' + 1) => (csa3to2Circ (B' + 1)).eval v ⟨B' + 1 + i.1, by omega⟩) =
            ∑ i : Fin (B' + 1), (faOut i 1).toNat * 2 ^ (i.1 + 1) := by
        unfold bitsToNat
        simp_rw [hc]
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [Fin.val_zero, ↓reduceDIte, Bool.toNat_false, zero_mul, Nat.zero_add,
          Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
          Fin.val_castSucc, htop_zero, Nat.add_zero]
        rfl
      have hsSum :
          bitsToNat (fun i : Fin (B' + 1) => (csa3to2Circ (B' + 1)).eval v ⟨i.1, by omega⟩) =
            ∑ i : Fin (B' + 1), (faOut i 0).toNat * 2 ^ i.1 := by
        unfold bitsToNat
        simp_rw [hs]
      rw [hsSum, hcSum, htotal]

/-- Constant depth of `csa3to2Circ`: `depth ≤ 6`. -/
theorem depth_csa3to2Circ_le (B : ℕ) : (csa3to2Circ B).depth ≤ 6 := by
  dsimp only [csa3to2Circ]
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  refine le_trans (Nat.add_le_add ?_ ?_) (by omega : 6 + 0 ≤ 6)
  · refine BoolCirc.depth_parBlocks_le _ fun i => ?_
    refine le_trans (BoolCirc.depth_comp_le _ _) ?_
    simp
  · rw [BoolCirc.depth_castOut]
    refine le_trans (BoolCirc.depth_par_le _ _) (max_le (by simp) ?_)
    refine BoolCirc.depth_parVec_le _ fun i => ?_
    split_ifs <;> simp

/-- Linear size of `csa3to2Circ`: `size ≤ 14 * B`. -/
theorem size_csa3to2Circ_le (B : ℕ) : (csa3to2Circ B).size ≤ 14 * B := by
  dsimp only [csa3to2Circ]
  simp only [BoolCirc.size_comp, BoolCirc.size_castOut, BoolCirc.size_par, BoolCirc.size_wire,
    BoolCirc.size_parBlocks, BoolCirc.size_parVec, size_fullAdderCirc, Nat.zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hc : ∑ i : Fin B,
      (if h : i.1 = 0 then BoolCirc.const1 (B * 2) false
       else BoolCirc.wire fun _ => ⟨(i.1 - 1) * 2 + 1, by omega⟩).size ≤ B := by
    calc ∑ i : Fin B, _ ≤ ∑ _i : Fin B, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs <;> simp
      _ = B := by simp
  omega

/-- Constant-depth 4-to-2 carry-save compressor: composes two `csa3to2Circ` layers to reduce
four `B`-bit numbers `(a, b, c, d)` to two `B`-bit numbers `(s, carry)` with `depth ≤ 12` and
`size ≤ 28 * B`. -/
def csa4to2Circ (B : ℕ) : BoolCirc (4 * B) (2 * B) :=
  let first3 : BoolCirc (4 * B) (3 * B) := BoolCirc.wire fun i => ⟨i.1, by omega⟩
  let fourth : BoolCirc (4 * B) B := BoolCirc.wire fun i => ⟨3 * B + i.1, by omega⟩
  let stage1 : BoolCirc (4 * B) (3 * B) :=
    BoolCirc.castOut (by omega) ((first3.comp (csa3to2Circ B)).par fourth)
  stage1.comp (csa3to2Circ B)

/-- Exact arithmetic invariant of `csa4to2Circ` (when the 4-term sum is `< 2 ^ B`). -/
theorem eval_csa4to2Circ {B : ℕ} (v : Fin (4 * B) → Bool)
    (hno : bitsToNat (fun i : Fin B => v ⟨i.1, by omega⟩) +
           bitsToNat (fun i : Fin B => v ⟨B + i.1, by omega⟩) +
           bitsToNat (fun i : Fin B => v ⟨2 * B + i.1, by omega⟩) +
           bitsToNat (fun i : Fin B => v ⟨3 * B + i.1, by omega⟩) < 2 ^ B) :
    let out := (csa4to2Circ B).eval v
    bitsToNat (fun i : Fin B => out ⟨i.1, by omega⟩) +
      bitsToNat (fun i : Fin B => out ⟨B + i.1, by omega⟩) =
    bitsToNat (fun i : Fin B => v ⟨i.1, by omega⟩) +
      bitsToNat (fun i : Fin B => v ⟨B + i.1, by omega⟩) +
      bitsToNat (fun i : Fin B => v ⟨2 * B + i.1, by omega⟩) +
      bitsToNat (fun i : Fin B => v ⟨3 * B + i.1, by omega⟩) := by
  dsimp only [csa4to2Circ]
  rw [BoolCirc.eval_comp_fun]
  let v3 : Fin (3 * B) → Bool := fun i => v ⟨i.1, by omega⟩
  have h1 := eval_csa3to2Circ v3 (by simpa [v3] using Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hno)
  let mid := (BoolCirc.castOut (by omega : 2 * B + B = 3 * B)
      (((BoolCirc.wire fun i : Fin (3 * B) => (⟨i.1, by omega⟩ : Fin (4 * B))).comp
          (csa3to2Circ B)).par
        (BoolCirc.wire fun i : Fin B => (⟨3 * B + i.1, by omega⟩ : Fin (4 * B))))).eval v
  have hmid0 : (fun i : Fin B => mid ⟨i.1, by omega⟩) =
      fun i : Fin B => (csa3to2Circ B).eval v3 ⟨i.1, by omega⟩ := by
    ext i; dsimp only [mid]
    rw [BoolCirc.eval_castOut, BoolCirc.eval_par_left _ _ _ _ (show i.1 < 2 * B by have := i.2; omega),
      BoolCirc.eval_comp]
    congr 1; ext j; exact BoolCirc.eval_wire _ _ _
  have hmid1 : (fun i : Fin B => mid ⟨B + i.1, by omega⟩) =
      fun i : Fin B => (csa3to2Circ B).eval v3 ⟨B + i.1, by omega⟩ := by
    ext i; dsimp only [mid]
    rw [BoolCirc.eval_castOut,
      BoolCirc.eval_par_left _ _ _ _ (show B + i.1 < 2 * B by have := i.2; omega),
      BoolCirc.eval_comp]
    congr 1; ext j; exact BoolCirc.eval_wire _ _ _
  have hmid2 : (fun i : Fin B => mid ⟨2 * B + i.1, by omega⟩) =
      fun i : Fin B => v ⟨3 * B + i.1, by omega⟩ := by
    ext i; dsimp only [mid]
    rw [BoolCirc.eval_castOut,
      BoolCirc.eval_par_right _ _ _ _ (show ¬(2 * B + i.1 < 2 * B) by omega), BoolCirc.eval_wire]
    congr 1; exact Fin.ext (show 3 * B + (2 * B + i.1 - 2 * B) = 3 * B + i.1 by omega)
  have hmidSum :
      bitsToNat (fun i : Fin B => mid ⟨i.1, by omega⟩) +
        bitsToNat (fun i : Fin B => mid ⟨B + i.1, by omega⟩) +
        bitsToNat (fun i : Fin B => mid ⟨2 * B + i.1, by omega⟩) =
      bitsToNat (fun i : Fin B => v ⟨i.1, by omega⟩) +
        bitsToNat (fun i : Fin B => v ⟨B + i.1, by omega⟩) +
        bitsToNat (fun i : Fin B => v ⟨2 * B + i.1, by omega⟩) +
        bitsToNat (fun i : Fin B => v ⟨3 * B + i.1, by omega⟩) := by
    rw [hmid0, hmid1, hmid2, h1]
  have h2 := eval_csa3to2Circ mid (by omega)
  rw [h2, hmidSum]

/-- Constant depth of `csa4to2Circ`: `depth ≤ 12`. -/
theorem depth_csa4to2Circ_le (B : ℕ) : (csa4to2Circ B).depth ≤ 12 := by
  dsimp only [csa4to2Circ]
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  refine le_trans (Nat.add_le_add ?_ (depth_csa3to2Circ_le B)) (by omega : 6 + 6 ≤ 12)
  rw [BoolCirc.depth_castOut]
  refine le_trans (BoolCirc.depth_par_le _ _) (max_le ?_ (by simp))
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  simp only [BoolCirc.depth_wire, Nat.zero_add]
  exact depth_csa3to2Circ_le B

/-- Linear size of `csa4to2Circ`: `size ≤ 28 * B`. -/
theorem size_csa4to2Circ_le (B : ℕ) : (csa4to2Circ B).size ≤ 28 * B := by
  dsimp only [csa4to2Circ]
  simp only [BoolCirc.size_comp, BoolCirc.size_castOut, BoolCirc.size_par, BoolCirc.size_wire,
    Nat.zero_add, Nat.add_zero]
  have h := size_csa3to2Circ_le B
  omega

/-- Balanced carry-save tree reducing `2 ^ d` `B`-bit integers to `2` `B`-bit integers
with `depth ≤ 12 * d` and `size ≤ 28 * B * 2 ^ d + B`. -/
def csaReducePow2 (B : ℕ) : ∀ d : ℕ, BoolCirc (2 ^ d * B) (2 * B)
  | 0 =>
      let pass : BoolCirc (1 * B) B := BoolCirc.wire fun i => ⟨i.1, by omega⟩
      let zeros : BoolCirc (1 * B) B := BoolCirc.parVec fun _ => BoolCirc.const1 (1 * B) false
      BoolCirc.castOut (by omega) (pass.par zeros)
  | 1 => BoolCirc.wire fun i => ⟨i.1, by simp [i.2]⟩
  | d + 2 =>
      let half := 2 ^ (d + 1) * B
      let leftW : BoolCirc (2 ^ (d + 2) * B) half :=
        BoolCirc.wire fun i => ⟨i.1, by
          have : 2 ^ (d + 2) * B = half + half := by dsimp [half]; rw [pow_succ]; ring
          omega⟩
      let rightW : BoolCirc (2 ^ (d + 2) * B) half :=
        BoolCirc.wire fun i => ⟨half + i.1, by
          have : 2 ^ (d + 2) * B = half + half := by dsimp [half]; rw [pow_succ]; ring
          omega⟩
      let stage1 : BoolCirc (2 ^ (d + 2) * B) (4 * B) :=
        BoolCirc.castOut (by omega)
          ((leftW.comp (csaReducePow2 B (d + 1))).par (rightW.comp (csaReducePow2 B (d + 1))))
      stage1.comp (csa4to2Circ B)

/-- Unpacks the `k`-th `B`-bit operand from a packed `(L * B)`-bit vector. -/
def sliceBits {L B : ℕ} (v : Fin (L * B) → Bool) (k : Fin L) : Fin B → Bool :=
  fun i => v ⟨k.1 * B + i.1, by have := k.2; have := i.2; nlinarith⟩

/-- Exact carry-save tree reduction invariant: if `∑ k, bitsToNat (sliceBits v k) < 2 ^ B`,
then the two `B`-bit outputs of `csaReducePow2 B d` sum to `∑ k, bitsToNat (sliceBits v k)`. -/
theorem eval_csaReducePow2 (B : ℕ) :
    ∀ (d : ℕ) (v : Fin (2 ^ d * B) → Bool),
      (∑ k : Fin (2 ^ d), bitsToNat (sliceBits v k)) < 2 ^ B →
      let out := (csaReducePow2 B d).eval v
      bitsToNat (fun i : Fin B => out ⟨i.1, by omega⟩) +
        bitsToNat (fun i : Fin B => out ⟨B + i.1, by omega⟩) =
      ∑ k : Fin (2 ^ d), bitsToNat (sliceBits v k)
  | 0, v, _ => by
      dsimp only [csaReducePow2]
      have h0 : (fun i : Fin B => (csaReducePow2 B 0).eval v ⟨i.1, by omega⟩) =
          sliceBits v 0 := by
        ext i; dsimp only [csaReducePow2]
        rw [BoolCirc.eval_castOut, BoolCirc.eval_par_left _ _ _ _ i.2, BoolCirc.eval_wire]
        simp [sliceBits]
      have h1 : (fun i : Fin B => (csaReducePow2 B 0).eval v ⟨B + i.1, by omega⟩) =
          fun _ => false := by
        ext i; dsimp only [csaReducePow2]
        rw [BoolCirc.eval_castOut,
          BoolCirc.eval_par_right _ _ _ _ (show ¬(B + i.1 < B) by omega),
          BoolCirc.eval_parVec]
        exact BoolCirc.eval_const1 _ _ _ 0
      change bitsToNat (fun i : Fin B => (csaReducePow2 B 0).eval v ⟨i.1, by omega⟩) +
        bitsToNat (fun i : Fin B => (csaReducePow2 B 0).eval v ⟨B + i.1, by omega⟩) = _
      rw [h0, h1, bitsToNat_zero, Nat.add_zero]
      simp
  | 1, v, _ => by
      dsimp only [csaReducePow2]
      have hsum : (∑ k : Fin (2 ^ 1), bitsToNat (sliceBits v k)) =
          bitsToNat (sliceBits v ⟨0, by decide⟩) + bitsToNat (sliceBits v ⟨1, by decide⟩) := by
        exact Fin.sum_univ_two _
      rw [hsum]
      congr 1 <;> (congr 1; ext i; simp [sliceBits])
  | d + 2, v, hno => by
      let half := 2 ^ (d + 1) * B
      let vL : Fin half → Bool := fun i => v ⟨i.1, by
        have : 2 ^ (d + 2) * B = half + half := by dsimp [half]; rw [pow_succ]; ring
        have := i.2; omega⟩
      let vR : Fin half → Bool := fun i => v ⟨half + i.1, by
        have : 2 ^ (d + 2) * B = half + half := by dsimp [half]; rw [pow_succ]; ring
        have := i.2; omega⟩
      have hsplit : (∑ k : Fin (2 ^ (d + 2)), bitsToNat (sliceBits v k)) =
          (∑ k : Fin (2 ^ (d + 1)), bitsToNat (sliceBits vL k)) +
          (∑ k : Fin (2 ^ (d + 1)), bitsToNat (sliceBits vR k)) := by
        let e : Fin (2 ^ (d + 1) + 2 ^ (d + 1)) ≃ Fin (2 ^ (d + 2)) :=
          finCongr (by rw [pow_succ]; ring)
        rw [← Equiv.sum_comp e, Fin.sum_univ_add]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; ext i
        simp only [sliceBits, vR, e, half, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        congr 1; exact Fin.ext (by ring)
      have ihL := eval_csaReducePow2 B (d + 1) vL (by omega)
      have ihR := eval_csaReducePow2 B (d + 1) vR (by omega)
      dsimp only [csaReducePow2]
      rw [BoolCirc.eval_comp_fun]
      let mid := (BoolCirc.castOut (by omega : 2 * B + 2 * B = 4 * B)
          (((BoolCirc.wire fun i : Fin half => (⟨i.1, by
              have : 2 ^ (d + 2) * B = half + half := by dsimp [half]; rw [pow_succ]; ring
              have := i.2; omega⟩ : Fin (2 ^ (d + 2) * B))).comp (csaReducePow2 B (d + 1))).par
            ((BoolCirc.wire fun i : Fin half => (⟨half + i.1, by
              have : 2 ^ (d + 2) * B = half + half := by dsimp [half]; rw [pow_succ]; ring
              have := i.2; omega⟩ : Fin (2 ^ (d + 2) * B))).comp (csaReducePow2 B (d + 1))))).eval v
      have hm0 : (fun i : Fin B => mid ⟨i.1, by omega⟩) =
          fun i : Fin B => (csaReducePow2 B (d + 1)).eval vL ⟨i.1, by omega⟩ := by
        ext i; dsimp only [mid]
        rw [BoolCirc.eval_castOut,
          BoolCirc.eval_par_left _ _ _ _ (show i.1 < 2 * B by have := i.2; omega),
          BoolCirc.eval_comp]
        congr 1; ext j; exact BoolCirc.eval_wire _ _ _
      have hm1 : (fun i : Fin B => mid ⟨B + i.1, by omega⟩) =
          fun i : Fin B => (csaReducePow2 B (d + 1)).eval vL ⟨B + i.1, by omega⟩ := by
        ext i; dsimp only [mid]
        rw [BoolCirc.eval_castOut,
          BoolCirc.eval_par_left _ _ _ _ (show B + i.1 < 2 * B by have := i.2; omega),
          BoolCirc.eval_comp]
        congr 1; ext j; exact BoolCirc.eval_wire _ _ _
      have hm2 : (fun i : Fin B => mid ⟨2 * B + i.1, by omega⟩) =
          fun i : Fin B => (csaReducePow2 B (d + 1)).eval vR ⟨i.1, by omega⟩ := by
        ext i; dsimp only [mid]
        rw [BoolCirc.eval_castOut,
          BoolCirc.eval_par_right _ _ _ _ (show ¬(2 * B + i.1 < 2 * B) by omega),
          BoolCirc.eval_comp]
        congr 1
        · ext j; exact BoolCirc.eval_wire _ _ _
        · exact Fin.ext (show 2 * B + i.1 - 2 * B = i.1 by omega)
      have hm3 : (fun i : Fin B => mid ⟨3 * B + i.1, by omega⟩) =
          fun i : Fin B => (csaReducePow2 B (d + 1)).eval vR ⟨B + i.1, by omega⟩ := by
        ext i; dsimp only [mid]
        rw [BoolCirc.eval_castOut,
          BoolCirc.eval_par_right _ _ _ _ (show ¬(3 * B + i.1 < 2 * B) by omega),
          BoolCirc.eval_comp]
        congr 1
        · ext j; exact BoolCirc.eval_wire _ _ _
        · exact Fin.ext (show 3 * B + i.1 - 2 * B = B + i.1 by omega)
      have hmidSum :
          bitsToNat (fun i : Fin B => mid ⟨i.1, by omega⟩) +
            bitsToNat (fun i : Fin B => mid ⟨B + i.1, by omega⟩) +
            bitsToNat (fun i : Fin B => mid ⟨2 * B + i.1, by omega⟩) +
            bitsToNat (fun i : Fin B => mid ⟨3 * B + i.1, by omega⟩) =
          ∑ k : Fin (2 ^ (d + 2)), bitsToNat (sliceBits v k) := by
        rw [hm0, hm1, hm2, hm3, hsplit]
        omega
      have h4 := eval_csa4to2Circ mid (by omega)
      rw [h4, hmidSum]

/-- Logarithmic depth bound of `csaReducePow2`: `depth ≤ 12 * d`. -/
theorem depth_csaReducePow2_le (B : ℕ) : ∀ d : ℕ, (csaReducePow2 B d).depth ≤ 12 * d
  | 0 => by
      dsimp only [csaReducePow2]
      rw [BoolCirc.depth_castOut]
      refine le_trans (BoolCirc.depth_par_le _ _) (max_le (by simp) ?_)
      exact BoolCirc.depth_parVec_le _ fun _ => by simp
  | 1 => by simp [csaReducePow2]
  | d + 2 => by
      dsimp only [csaReducePow2]
      refine le_trans (BoolCirc.depth_comp_le _ _) ?_
      refine le_trans (Nat.add_le_add ?_ (depth_csa4to2Circ_le B))
        (by omega : 12 * (d + 1) + 12 ≤ 12 * (d + 2))
      rw [BoolCirc.depth_castOut]
      refine le_trans (BoolCirc.depth_par_le _ _) (max_le ?_ ?_)
      · refine le_trans (BoolCirc.depth_comp_le _ _) ?_
        simp only [BoolCirc.depth_wire, Nat.zero_add]; exact depth_csaReducePow2_le B (d + 1)
      · refine le_trans (BoolCirc.depth_comp_le _ _) ?_
        simp only [BoolCirc.depth_wire, Nat.zero_add]; exact depth_csaReducePow2_le B (d + 1)

private theorem size_csaReducePow2_succ_aux (B : ℕ) :
    ∀ d : ℕ, (csaReducePow2 B (d + 1)).size + 28 * B ≤ 28 * B * 2 ^ d
  | 0 => by simp [csaReducePow2]
  | d + 1 => by
      dsimp only [csaReducePow2]
      simp only [BoolCirc.size_comp, BoolCirc.size_castOut, BoolCirc.size_par, BoolCirc.size_wire,
        Nat.zero_add]
      have ih := size_csaReducePow2_succ_aux B d
      have h4 := size_csa4to2Circ_le B
      have hpow : 28 * B * 2 ^ (d + 1) = 2 * (28 * B * 2 ^ d) := by rw [pow_succ]; ring
      omega

/-- Linear size bound of `csaReducePow2`: `size ≤ 28 * B * 2 ^ d`. -/
theorem size_csaReducePow2_le (B : ℕ) : ∀ d : ℕ, (csaReducePow2 B d).size ≤ 28 * B * 2 ^ d
  | 0 => by
      dsimp only [csaReducePow2]
      simp only [BoolCirc.size_castOut, BoolCirc.size_par, BoolCirc.size_wire, BoolCirc.size_parVec,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.zero_add, pow_zero]
      change B * 1 ≤ 28 * B * 1
      omega
  | d + 1 => by
      have h := size_csaReducePow2_succ_aux B d
      have hpow : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
      have hmul : 28 * B * 2 ^ d ≤ 28 * B * 2 ^ (d + 1) := Nat.mul_le_mul_left _ hpow
      omega

/-! ### Section 4.3: Parallel `L`-Operand Adder, `2^r`-Bit Multiplier, & Comparator -/

/-- Parallel `L`-operand `2^r`-bit unsigned adder: pads `L` operands to `2 ^ (Nat.clog 2 L)`,
reduces them to `2` operands via `csaReducePow2`, and adds the final pair via `addPow2Circ r`.
Depth `≤ 12 * Nat.clog 2 L + 3 * r + 6`. -/
def parSumBoolCirc (r L : ℕ) : BoolCirc (L * 2 ^ r) (2 ^ r) :=
  let B := 2 ^ r
  let d := Nat.clog 2 L
  let pad : BoolCirc (L * B) (2 ^ d * B) :=
    BoolCirc.parBlocks fun k : Fin (2 ^ d) =>
      if h : k.1 < L then
        BoolCirc.wire fun i : Fin B => ⟨k.1 * B + i.1, by have := i.2; nlinarith⟩
      else
        BoolCirc.parVec fun _ : Fin B => BoolCirc.const1 (L * B) false
  let red : BoolCirc (L * B) (2 * B) := pad.comp (csaReducePow2 B d)
  let addIn : BoolCirc (L * B) (2 * B + 1) := red.par (BoolCirc.const1 (L * B) false)
  let dropCout : BoolCirc (B + 1) B := BoolCirc.wire fun i => ⟨i.1, by omega⟩
  (addIn.comp (addPow2Circ r)).comp dropCout

/-- Exact semantics of `parSumBoolCirc`: sums all `L` `2^r`-bit operands whenever their sum
fits in `2^r` bits (`< 2 ^ (2 ^ r)`). -/
theorem eval_parSumBoolCirc (r L : ℕ) (v : Fin (L * 2 ^ r) → Bool)
    (hno : (∑ k : Fin L, bitsToNat (sliceBits v k)) < 2 ^ (2 ^ r)) :
    bitsToNat ((parSumBoolCirc r L).eval v) = ∑ k : Fin L, bitsToNat (sliceBits v k) := by
  let B := 2 ^ r
  let d := Nat.clog 2 L
  have hL_le : L ≤ 2 ^ d := Nat.le_pow_clog (by omega) L
  let padCirc : BoolCirc (L * B) (2 ^ d * B) :=
    BoolCirc.parBlocks fun k : Fin (2 ^ d) =>
      if h : k.1 < L then
        BoolCirc.wire fun i : Fin B => ⟨k.1 * B + i.1, by have := i.2; nlinarith⟩
      else
        BoolCirc.parVec fun _ : Fin B => BoolCirc.const1 (L * B) false
  have hpadSlice : ∀ k : Fin (2 ^ d),
      bitsToNat (sliceBits (padCirc.eval v) k) =
        if h : k.1 < L then bitsToNat (sliceBits v ⟨k.1, h⟩) else 0 := by
    intro k
    by_cases hk : k.1 < L
    · simp only [hk, ↓reduceDIte]
      congr 1; ext i
      change (padCirc.eval v) ⟨k.1 * B + i.1, _⟩ = _
      dsimp only [padCirc]
      rw [BoolCirc.eval_parBlocks]
      simp only [hk, ↓reduceDIte, BoolCirc.eval_wire, sliceBits]
      rfl
    · simp only [hk, ↓reduceDIte]
      have hzero : sliceBits (padCirc.eval v) k = fun _ => false := by
        ext i
        change (padCirc.eval v) ⟨k.1 * B + i.1, _⟩ = false
        dsimp only [padCirc]
        rw [BoolCirc.eval_parBlocks]
        simp only [hk, ↓reduceDIte, BoolCirc.eval_parVec, BoolCirc.eval_const1]
      rw [hzero, bitsToNat_zero]
  have hpadSum : (∑ k : Fin (2 ^ d), bitsToNat (sliceBits (padCirc.eval v) k)) =
      ∑ k : Fin L, bitsToNat (sliceBits v k) := by
    simp_rw [hpadSlice]
    rw [← Finset.sum_filter_of_ne (p := fun k : Fin (2 ^ d) => k.1 < L) (by
      intro k _ hne; by_contra h; simp [h] at hne)]
    symm
    refine Finset.sum_bij (fun k _ => ⟨k.1, Nat.lt_of_lt_of_le k.2 hL_le⟩) ?_ ?_ ?_ ?_
    · intro k _; simp [k.2]
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro k _; simp [k.2]
  have hred := eval_csaReducePow2 B d (padCirc.eval v) (by rw [hpadSum]; exact hno)
  dsimp only [parSumBoolCirc]
  let redVec := (padCirc.comp (csaReducePow2 B d)).eval v
  let addVec := ((padCirc.comp (csaReducePow2 B d)).par (BoolCirc.const1 (L * B) false)).eval v
  have hadd := eval_addPow2Circ r addVec
  dsimp only at hadd
  have hcin : addVec ⟨2 * B, by omega⟩ = false := by
    dsimp only [addVec]
    rw [BoolCirc.eval_par_right _ _ _ _ (by omega : ¬(2 * B < 2 * B)), BoolCirc.eval_const1]
  have hA : (fun i : Fin B => addVec ⟨i.1, by omega⟩) =
      fun i : Fin B => redVec ⟨i.1, by omega⟩ := by
    ext i; dsimp only [addVec]
    rw [BoolCirc.eval_par_left _ _ _ _ (by have := i.2; dsimp only [B] at this ⊢; omega)]
  have hB : (fun i : Fin B => addVec ⟨B + i.1, by omega⟩) =
      fun i : Fin B => redVec ⟨B + i.1, by omega⟩ := by
    ext i; dsimp only [addVec]
    rw [BoolCirc.eval_par_left _ _ _ _ (by have := i.2; dsimp only [B] at this ⊢; omega)]
  have hredSum :
      bitsToNat (fun i : Fin B => redVec ⟨i.1, by omega⟩) +
        bitsToNat (fun i : Fin B => redVec ⟨B + i.1, by omega⟩) =
      ∑ k : Fin L, bitsToNat (sliceBits v k) := by
    have hEq : redVec = (csaReducePow2 B d).eval (padCirc.eval v) := by
      ext i; exact BoolCirc.eval_comp padCirc (csaReducePow2 B d) v i
    rw [hEq, hred, hpadSum]
  have hadd' :
      bitsToNat (fun i : Fin B => (addPow2Circ r).eval addVec ⟨i.1, by omega⟩) +
        2 ^ B * ((addPow2Circ r).eval addVec ⟨B, by omega⟩).toNat =
      ∑ k : Fin L, bitsToNat (sliceBits v k) := by
    have h1 : bitsToNat (fun i : Fin B => addVec ⟨i.1, by omega⟩) +
        bitsToNat (fun i : Fin B => addVec ⟨B + i.1, by omega⟩) +
        (addVec ⟨2 * B, by omega⟩).toNat = ∑ k : Fin L, bitsToNat (sliceBits v k) := by
      rw [hA, hB, hcin, Bool.toNat_false, Nat.add_zero, hredSum]
    simpa [B] using hadd.trans h1
  have hcout0 : ((addPow2Circ r).eval addVec ⟨B, by omega⟩).toNat = 0 := by
    by_contra hne
    have h1 : 1 ≤ ((addPow2Circ r).eval addVec ⟨B, by omega⟩).toNat := by omega
    have hge : 2 ^ B ≤ 2 ^ B * ((addPow2Circ r).eval addVec ⟨B, by omega⟩).toNat :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hno' : (∑ k : Fin L, bitsToNat (sliceBits v k)) < 2 ^ B := hno
    omega
  rw [hcout0, mul_zero, Nat.add_zero] at hadd'
  have hout : (((padCirc.comp (csaReducePow2 B d)).par (BoolCirc.const1 (L * B) false)).comp
      (addPow2Circ r) |>.comp (BoolCirc.wire fun i : Fin B => (⟨i.1, by omega⟩ : Fin (B + 1)))).eval v =
      fun i : Fin B => (addPow2Circ r).eval addVec ⟨i.1, by omega⟩ := by
    ext i
    rw [BoolCirc.eval_comp, BoolCirc.eval_wire, BoolCirc.eval_comp]
  change bitsToNat _ = _
  rw [hout, hadd']

/-- Logarithmic depth bound of `parSumBoolCirc`: `depth ≤ 12 * Nat.clog 2 L + 3 * r + 6`. -/
theorem depth_parSumBoolCirc_le (r L : ℕ) :
    (parSumBoolCirc r L).depth ≤ 12 * Nat.clog 2 L + 3 * r + 6 := by
  dsimp only [parSumBoolCirc]
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  simp only [BoolCirc.depth_wire, Nat.add_zero]
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  refine le_trans (Nat.add_le_add ?_ (depth_addPow2Circ_le r))
    (by omega : 12 * Nat.clog 2 L + (3 * r + 6) ≤ 12 * Nat.clog 2 L + 3 * r + 6)
  refine le_trans (BoolCirc.depth_par_le _ _) (max_le ?_ (by simp))
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  refine le_trans (Nat.add_le_add ?_ (depth_csaReducePow2_le (2 ^ r) (Nat.clog 2 L)))
    (by omega : 0 + 12 * Nat.clog 2 L ≤ 12 * Nat.clog 2 L)
  exact BoolCirc.depth_parBlocks_le _ fun k => by
    split_ifs
    · simp
    · exact BoolCirc.depth_parVec_le _ fun _ => by simp

/-- Polynomial size bound of `parSumBoolCirc`:
`size ≤ 29 * (2 * L + 1) * 2 ^ r + 25 * (2 ^ r) ^ 2 + 1`. -/
theorem size_parSumBoolCirc_le (r L : ℕ) :
    (parSumBoolCirc r L).size ≤ 29 * (2 * L + 1) * 2 ^ r + 25 * (2 ^ r) ^ 2 + 1 := by
  dsimp only [parSumBoolCirc]
  simp only [BoolCirc.size_comp, BoolCirc.size_par, BoolCirc.size_wire, BoolCirc.size_const1,
    BoolCirc.size_parBlocks, Nat.add_zero]
  have hpad : (∑ k : Fin (2 ^ Nat.clog 2 L),
      (if h : k.1 < L then
        BoolCirc.wire (n := L * 2 ^ r) (m := 2 ^ r) fun i =>
          ⟨k.1 * 2 ^ r + i.1, by have := i.2; nlinarith⟩
      else BoolCirc.parVec fun _ : Fin (2 ^ r) => BoolCirc.const1 (L * 2 ^ r) false).size) ≤
      2 ^ Nat.clog 2 L * 2 ^ r := by
    calc _ ≤ ∑ _k : Fin (2 ^ Nat.clog 2 L), 2 ^ r := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · simp
          · simp [BoolCirc.size_parVec]
      _ = 2 ^ Nat.clog 2 L * 2 ^ r := by simp
  have hcsa := size_csaReducePow2_le (2 ^ r) (Nat.clog 2 L)
  have hadd := size_addPow2Circ_le r
  have hpow := pow_clog_two_le L
  have hmul : 29 * 2 ^ Nat.clog 2 L * 2 ^ r ≤ 29 * (2 * L + 1) * 2 ^ r :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 29 hpow)
  have hcomb : 2 ^ Nat.clog 2 L * 2 ^ r + 28 * 2 ^ r * 2 ^ Nat.clog 2 L =
      29 * 2 ^ Nat.clog 2 L * 2 ^ r := by ring
  omega

/-- Parallel `2^r`-bit unsigned multiplier: generates `2^r` shifted partial products in `1`
parallel AND layer and sums them with `parSumBoolCirc r (2^r)`.
Depth `≤ 15 * r + 7` (`O(log B)`), polynomial size `O((2^r)^2)`. -/
def parMulPow2Circ (r : ℕ) : BoolCirc (2 * 2 ^ r) (2 ^ r) :=
  let B := 2 ^ r
  let partials : BoolCirc (2 * B) (B * B) :=
    BoolCirc.parBlocks fun s : Fin B =>
      BoolCirc.parVec fun j : Fin B =>
        if h : s.1 ≤ j.1 then
          (BoolCirc.wire fun t : Fin 2 =>
            if t.1 = 0 then ⟨j.1 - s.1, by omega⟩ else ⟨B + s.1, by omega⟩).comp BoolCirc.and2
        else
          BoolCirc.const1 (2 * B) false
  partials.comp (parSumBoolCirc r B)

/-- Exact multiplication semantics of `parMulPow2Circ`: whenever `a * b < 2 ^ (2 ^ r)`,
`bitsToNat ((parMulPow2Circ r).eval (a, b)) = bitsToNat a * bitsToNat b`. -/
theorem eval_parMulPow2Circ (r : ℕ) (v : Fin (2 * 2 ^ r) → Bool)
    (hno : bitsToNat (fun i : Fin (2 ^ r) => v ⟨i.1, by omega⟩) *
           bitsToNat (fun i : Fin (2 ^ r) => v ⟨2 ^ r + i.1, by omega⟩) < 2 ^ (2 ^ r)) :
    bitsToNat ((parMulPow2Circ r).eval v) =
      bitsToNat (fun i : Fin (2 ^ r) => v ⟨i.1, by omega⟩) *
        bitsToNat (fun i : Fin (2 ^ r) => v ⟨2 ^ r + i.1, by omega⟩) := by
  let B := 2 ^ r
  let a : Fin B → Bool := fun i => v ⟨i.1, by omega⟩
  let b : Fin B → Bool := fun i => v ⟨B + i.1, by omega⟩
  let partialsCirc : BoolCirc (2 * B) (B * B) :=
    BoolCirc.parBlocks fun s : Fin B =>
      BoolCirc.parVec fun j : Fin B =>
        if h : s.1 ≤ j.1 then
          (BoolCirc.wire fun t : Fin 2 =>
            if t.1 = 0 then ⟨j.1 - s.1, by omega⟩ else ⟨B + s.1, by omega⟩).comp BoolCirc.and2
        else
          BoolCirc.const1 (2 * B) false
  have hrow : ∀ s : Fin B,
      bitsToNat (sliceBits (partialsCirc.eval v) s) =
        (b s).toNat * (bitsToNat a * 2 ^ s.1) := by
    intro s
    cases hbs : b s
    · simp only [Bool.toNat_false, zero_mul]
      have hzero : sliceBits (partialsCirc.eval v) s = fun _ => false := by
        ext j
        change (partialsCirc.eval v) ⟨s.1 * B + j.1, _⟩ = false
        dsimp only [partialsCirc]
        rw [BoolCirc.eval_parBlocks, BoolCirc.eval_parVec]
        split_ifs
        · rw [BoolCirc.eval_comp, BoolCirc.eval_and2]
          simp [hbs, b]
        · simp
      rw [hzero, bitsToNat_zero]
    · simp only [Bool.toNat_true, one_mul]
      have hprod_lt : bitsToNat a * 2 ^ s.1 < 2 ^ B := by
        have hle : 2 ^ s.1 ≤ bitsToNat b := by
          unfold bitsToNat
          have hmem := Finset.single_le_sum (f := fun i : Fin B => (b i).toNat * 2 ^ i.1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
          simpa [hbs] using hmem
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (bitsToNat a) hle) hno
      have hhigh_zero : ∀ i : Fin B, B ≤ i.1 + s.1 → a i = false := by
        intro i hi
        by_contra hne
        have hai : a i = true := by cases h : a i <;> simp_all
        have hia : 2 ^ i.1 ≤ bitsToNat a := by
          unfold bitsToNat
          have hmem := Finset.single_le_sum (f := fun k : Fin B => (a k).toNat * 2 ^ k.1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simpa [hai] using hmem
        have hpow_ge : 2 ^ B ≤ bitsToNat a * 2 ^ s.1 := by
          calc 2 ^ B ≤ 2 ^ (i.1 + s.1) := Nat.pow_le_pow_right (by omega) hi
            _ = 2 ^ i.1 * 2 ^ s.1 := pow_add 2 i.1 s.1
            _ ≤ bitsToNat a * 2 ^ s.1 := Nat.mul_le_mul_right _ hia
        omega
      have hbit : ∀ j : Fin B,
          sliceBits (partialsCirc.eval v) s j =
            if h : s.1 ≤ j.1 then a ⟨j.1 - s.1, by omega⟩ else false := by
        intro j
        change (partialsCirc.eval v) ⟨s.1 * B + j.1, _⟩ = _
        dsimp only [partialsCirc]
        rw [BoolCirc.eval_parBlocks, BoolCirc.eval_parVec]
        split_ifs with hsj
        · rw [BoolCirc.eval_comp, BoolCirc.eval_and2]
          simp [hbs, a, b]
        · simp
      unfold bitsToNat
      rw [Finset.sum_mul]
      simp_rw [hbit]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin B => i.1 + s.1 < B)]
      have hhi0 : ∑ i ∈ Finset.univ.filter (fun i : Fin B => ¬(i.1 + s.1 < B)),
          (a i).toNat * 2 ^ i.1 * 2 ^ s.1 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        rw [hhigh_zero i hi]; simp
      rw [hhi0, Nat.add_zero]
      symm
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin B => s.1 ≤ j.1) (by
        intro j _ hne; by_contra h; simp [h] at hne)]
      refine Finset.sum_bij (fun j hj => ⟨j.1 - s.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have hv : j₁.1 - s.1 = j₂.1 - s.1 := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨i.1 + s.1, hi⟩, ?_, Fin.ext (by simp)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [hj, ↓reduceDIte]
        rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  have hsum : (∑ s : Fin B, bitsToNat (sliceBits (partialsCirc.eval v) s)) =
      bitsToNat a * bitsToNat b := by
    simp_rw [hrow]
    unfold bitsToNat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  dsimp only [parMulPow2Circ]
  rw [BoolCirc.eval_comp_fun]
  rw [eval_parSumBoolCirc r B (partialsCirc.eval v) (by rw [hsum]; exact hno), hsum]

/-- Logarithmic depth bound of `parMulPow2Circ`: `depth ≤ 15 * r + 7`. -/
theorem depth_parMulPow2Circ_le (r : ℕ) : (parMulPow2Circ r).depth ≤ 15 * r + 7 := by
  dsimp only [parMulPow2Circ]
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  have h2 := depth_parSumBoolCirc_le r (2 ^ r)
  have hclog : Nat.clog 2 (2 ^ r) = r := Nat.clog_pow 2 r (by omega)
  rw [hclog] at h2
  refine le_trans (Nat.add_le_add ?_ h2) (by omega : 1 + (12 * r + 3 * r + 6) ≤ 15 * r + 7)
  refine BoolCirc.depth_parBlocks_le _ fun s => BoolCirc.depth_parVec_le _ fun j => ?_
  split_ifs
  · exact le_trans (BoolCirc.depth_comp_le _ _) (by simp)
  · simp

/-- Quadratic size bound of `parMulPow2Circ`: `size ≤ 114 * (2 ^ r) ^ 2`. -/
theorem size_parMulPow2Circ_le (r : ℕ) : (parMulPow2Circ r).size ≤ 114 * (2 ^ r) ^ 2 := by
  dsimp only [parMulPow2Circ]
  rw [BoolCirc.size_comp, BoolCirc.size_parBlocks]
  have hpart : (∑ s : Fin (2 ^ r),
      (BoolCirc.parVec fun j : Fin (2 ^ r) =>
        if h : s.1 ≤ j.1 then
          (BoolCirc.wire (n := 2 * 2 ^ r) (m := 2) fun t =>
            if t.1 = 0 then ⟨j.1 - s.1, by omega⟩ else ⟨2 ^ r + s.1, by omega⟩).comp BoolCirc.and2
        else BoolCirc.const1 (2 * 2 ^ r) false).size) ≤ (2 ^ r) ^ 2 := by
    calc _ ≤ ∑ _s : Fin (2 ^ r), 2 ^ r := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [BoolCirc.size_parVec]
          calc _ ≤ ∑ _j : Fin (2 ^ r), 1 := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hand : BoolCirc.and2.size = 1 := rfl
                split_ifs <;> simp [hand]
            _ = 2 ^ r := by simp
      _ = (2 ^ r) ^ 2 := by simp [pow_two]
  have hsum := size_parSumBoolCirc_le r (2 ^ r)
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have hsq : 2 ^ r ≤ (2 ^ r) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hpos
  have hexp : 29 * (2 * 2 ^ r + 1) * 2 ^ r = 58 * (2 ^ r) ^ 2 + 29 * 2 ^ r := by ring
  omega

/-- Parallel `2^r`-bit comparator circuit: inputs `(a : 2^r, b : 2^r)` → outputs `(eq, gt)`
where `eq = decide (bitsToNat a = bitsToNat b)` and `gt = decide (bitsToNat b < bitsToNat a)`.
Depth `≤ 2 * r + 3`, size `≤ 9 * 2 ^ r`. -/
def parCmpPow2Circ : ∀ r : ℕ, BoolCirc (2 * 2 ^ r) 2
  | 0 => cmpBitCirc
  | r + 1 =>
      let B := 2 ^ r
      let hiIn : BoolCirc (2 * 2 ^ (r + 1)) (2 * B) :=
        BoolCirc.wire fun i =>
          if h : i.1 < B then ⟨B + i.1, by simp [B, pow_succ]; omega⟩
          else ⟨3 * B + (i.1 - B), by simp [B, pow_succ]; omega⟩
      let loIn : BoolCirc (2 * 2 ^ (r + 1)) (2 * B) :=
        BoolCirc.wire fun i =>
          if h : i.1 < B then ⟨i.1, by simp [B, pow_succ]; omega⟩
          else ⟨2 * B + (i.1 - B), by simp [B, pow_succ]; omega⟩
      let stage1 := (hiIn.comp (parCmpPow2Circ r)).par (loIn.comp (parCmpPow2Circ r))
      stage1.comp cmpCombineCirc

/-- Exact specification of `parCmpPow2Circ`. -/
theorem eval_parCmpPow2Circ :
    ∀ (r : ℕ) (v : Fin (2 * 2 ^ r) → Bool),
      let a := bitsToNat (fun i : Fin (2 ^ r) => v ⟨i.1, by omega⟩)
      let b := bitsToNat (fun i : Fin (2 ^ r) => v ⟨2 ^ r + i.1, by omega⟩)
      (parCmpPow2Circ r).eval v 0 = decide (a = b) ∧
      (parCmpPow2Circ r).eval v 1 = decide (b < a)
  | 0, v => by
      simp only [parCmpPow2Circ, pow_zero, bitsToNat]
      have h := eval_cmpBitCirc v
      simpa using h
  | r + 1, v => by
      let B := 2 ^ r
      let aLo : Fin B → Bool := fun i => v ⟨i.1, by simp [B, pow_succ]; omega⟩
      let aHi : Fin B → Bool := fun i => v ⟨B + i.1, by simp [B, pow_succ]; omega⟩
      let bLo : Fin B → Bool := fun i => v ⟨2 * B + i.1, by simp [B, pow_succ]; omega⟩
      let bHi : Fin B → Bool := fun i => v ⟨3 * B + i.1, by simp [B, pow_succ]; omega⟩
      have ha : bitsToNat (fun i : Fin (2 ^ (r + 1)) => v ⟨i.1, by omega⟩) =
          bitsToNat aLo + 2 ^ B * bitsToNat aHi := by
        have h := bitsToNat_double (B := B)
          (fun i : Fin (2 * B) => v ⟨i.1, by simp [B, pow_succ]; omega⟩)
        have hcast : bitsToNat (fun i : Fin (2 ^ (r + 1)) => v ⟨i.1, by omega⟩) =
            bitsToNat (fun i : Fin (2 * B) => v ⟨i.1, by simp [B, pow_succ]; omega⟩) := by
          unfold bitsToNat
          let e : Fin (2 * B) ≃ Fin (2 ^ (r + 1)) := finCongr (by simp [B, pow_succ]; omega)
          rw [← Equiv.sum_comp e]; rfl
        rw [hcast, h]
      have hb : bitsToNat (fun i : Fin (2 ^ (r + 1)) => v ⟨2 ^ (r + 1) + i.1, by omega⟩) =
          bitsToNat bLo + 2 ^ B * bitsToNat bHi := by
        have h := bitsToNat_double (B := B)
          (fun i : Fin (2 * B) => v ⟨2 * B + i.1, by simp [B, pow_succ]; omega⟩)
        have hcast : bitsToNat (fun i : Fin (2 ^ (r + 1)) => v ⟨2 ^ (r + 1) + i.1, by omega⟩) =
            bitsToNat (fun i : Fin (2 * B) => v ⟨2 * B + i.1, by simp [B, pow_succ]; omega⟩) := by
          unfold bitsToNat
          let e : Fin (2 * B) ≃ Fin (2 ^ (r + 1)) := finCongr (by simp [B, pow_succ]; omega)
          rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h2 : 2 ^ (r + 1) + i.1 = 2 * B + i.1 := by simp [B, pow_succ]; omega
          simp [e, h2]
        rw [hcast, h]
        congr 1; congr 1
        refine congrArg bitsToNat (funext fun i => congrArg v (Fin.ext (by
          change 2 * B + (B + i.1) = 3 * B + i.1; omega)))
      let vHi : Fin (2 * B) → Bool := fun i =>
        if h : i.1 < B then aHi ⟨i.1, h⟩ else bHi ⟨i.1 - B, by omega⟩
      let vLo : Fin (2 * B) → Bool := fun i =>
        if h : i.1 < B then aLo ⟨i.1, h⟩ else bLo ⟨i.1 - B, by omega⟩
      have ihHi := eval_parCmpPow2Circ r vHi
      have ihLo := eval_parCmpPow2Circ r vLo
      have haLo_lt := bitsToNat_lt aLo
      have hbLo_lt := bitsToNat_lt bLo
      let hiIn : BoolCirc (2 * 2 ^ (r + 1)) (2 * B) := BoolCirc.wire fun i =>
        if h : i.1 < B then ⟨B + i.1, by simp [B, pow_succ]; omega⟩
        else ⟨3 * B + (i.1 - B), by simp [B, pow_succ]; omega⟩
      let loIn : BoolCirc (2 * 2 ^ (r + 1)) (2 * B) := BoolCirc.wire fun i =>
        if h : i.1 < B then ⟨i.1, by simp [B, pow_succ]; omega⟩
        else ⟨2 * B + (i.1 - B), by simp [B, pow_succ]; omega⟩
      let stage1 := (hiIn.comp (parCmpPow2Circ r)).par (loIn.comp (parCmpPow2Circ r))
      have hhiIn : hiIn.eval v = vHi := by
        ext i; simp only [hiIn, BoolCirc.eval_wire, vHi, aHi, bHi]; split_ifs <;> rfl
      have hloIn : loIn.eval v = vLo := by
        ext i; simp only [loIn, BoolCirc.eval_wire, vLo, aLo, bLo]; split_ifs <;> rfl
      have h0 : stage1.eval v 0 = (parCmpPow2Circ r).eval vHi 0 := by
        rw [BoolCirc.eval_par_left _ _ _ _ (by decide), BoolCirc.eval_comp, hhiIn]; rfl
      have h1 : stage1.eval v 1 = (parCmpPow2Circ r).eval vHi 1 := by
        rw [BoolCirc.eval_par_left _ _ _ _ (by decide), BoolCirc.eval_comp, hhiIn]; rfl
      have h2 : stage1.eval v 2 = (parCmpPow2Circ r).eval vLo 0 := by
        rw [BoolCirc.eval_par_right _ _ _ _ (by decide), BoolCirc.eval_comp, hloIn]; rfl
      have h3 : stage1.eval v 3 = (parCmpPow2Circ r).eval vLo 1 := by
        rw [BoolCirc.eval_par_right _ _ _ _ (by decide), BoolCirc.eval_comp, hloIn]; rfl
      have hcomb := eval_cmpCombineCirc (stage1.eval v)
      have hHiA : (fun i : Fin B => vHi ⟨i.1, by omega⟩) = aHi := by ext i; simp [vHi, i.2]
      have hHiB : (fun i : Fin B => vHi ⟨B + i.1, by omega⟩) = bHi := by ext i; simp [vHi]
      have hLoA : (fun i : Fin B => vLo ⟨i.1, by omega⟩) = aLo := by ext i; simp [vLo, i.2]
      have hLoB : (fun i : Fin B => vLo ⟨B + i.1, by omega⟩) = bLo := by ext i; simp [vLo]
      have hHi_eq : (parCmpPow2Circ r).eval vHi 0 = decide (bitsToNat aHi = bitsToNat bHi) := by
        simpa [hHiA, hHiB, B] using ihHi.1
      have hHi_gt : (parCmpPow2Circ r).eval vHi 1 = decide (bitsToNat bHi < bitsToNat aHi) := by
        simpa [hHiA, hHiB, B] using ihHi.2
      have hLo_eq : (parCmpPow2Circ r).eval vLo 0 = decide (bitsToNat aLo = bitsToNat bLo) := by
        simpa [hLoA, hLoB, B] using ihLo.1
      have hLo_gt : (parCmpPow2Circ r).eval vLo 1 = decide (bitsToNat bLo < bitsToNat aLo) := by
        simpa [hLoA, hLoB, B] using ihLo.2
      change (stage1.comp cmpCombineCirc).eval v 0 = _ ∧
        (stage1.comp cmpCombineCirc).eval v 1 = _
      rw [BoolCirc.eval_comp, BoolCirc.eval_comp, hcomb.1, hcomb.2, h0, h1, h2, h3,
        hHi_eq, hHi_gt, hLo_eq, hLo_gt, ha, hb]
      constructor
      · apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hA, hB⟩; rw [hA, hB]
        · intro heq
          have hhi : bitsToNat aHi = bitsToNat bHi := by nlinarith
          exact ⟨hhi, by nlinarith⟩
      · apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro (hgt | ⟨heq, hgt⟩) <;> nlinarith
        · intro hlt
          by_cases hhi : bitsToNat bHi < bitsToNat aHi
          · exact Or.inl hhi
          · right; have heq : bitsToNat aHi = bitsToNat bHi := by nlinarith
            exact ⟨heq, by nlinarith⟩

/-- Logarithmic depth bound of `parCmpPow2Circ`: `depth ≤ 2 * r + 3`. -/
theorem depth_parCmpPow2Circ_le : ∀ r : ℕ, (parCmpPow2Circ r).depth ≤ 2 * r + 3
  | 0 => by simp [parCmpPow2Circ]
  | r + 1 => by
      dsimp only [parCmpPow2Circ]
      refine le_trans (BoolCirc.depth_comp_le _ _) ?_
      rw [depth_cmpCombineCirc]
      refine le_trans (Nat.add_le_add_right (le_trans (BoolCirc.depth_par_le _ _) (max_le ?_ ?_)) 2)
        (by omega : (2 * r + 3) + 2 ≤ 2 * (r + 1) + 3)
      · refine le_trans (BoolCirc.depth_comp_le _ _) ?_
        simp only [BoolCirc.depth_wire, Nat.zero_add]; exact depth_parCmpPow2Circ_le r
      · refine le_trans (BoolCirc.depth_comp_le _ _) ?_
        simp only [BoolCirc.depth_wire, Nat.zero_add]; exact depth_parCmpPow2Circ_le r

/-- Linear size bound of `parCmpPow2Circ`: `size ≤ 9 * 2 ^ r`. -/
theorem size_parCmpPow2Circ_le : ∀ r : ℕ, (parCmpPow2Circ r).size + 3 ≤ 9 * 2 ^ r
  | 0 => by simp [parCmpPow2Circ]
  | r + 1 => by
      dsimp only [parCmpPow2Circ]
      simp only [BoolCirc.size_comp, BoolCirc.size_par, BoolCirc.size_wire, size_cmpCombineCirc,
        Nat.zero_add]
      have ih := size_parCmpPow2Circ_le r
      rw [pow_succ]
      omega

/-! ## Section 5: Boolean `NC²` Parallel Matrix Multiplication & Repeated Squaring -/

/-- Encodes an `m × m` nonnegative integer matrix into `m * m * 2 ^ r` bits (little-endian per
entry in row-major order). -/
def encodeMatBits {m : ℕ} (r : ℕ) (A : Matrix (Fin m) (Fin m) ℕ) :
    Fin (m * m * 2 ^ r) → Bool :=
  fun idx =>
    let B := 2 ^ r
    have hB : 0 < B := Nat.pos_of_ne_zero (by positivity)
    let entryIdx := idx.1 / B
    let bitIdx := idx.1 % B
    have he : entryIdx < m * m := (Nat.div_lt_iff_lt_mul hB).mpr idx.2
    natToBits B (matToVec A ⟨entryIdx, he⟩) ⟨bitIdx, Nat.mod_lt _ hB⟩

/-- Decodes `m * m * 2 ^ r` bits back into an `m × m` matrix over `ℕ`. -/
def decodeMatBits {m : ℕ} (r : ℕ) (v : Fin (m * m * 2 ^ r) → Bool) :
    Matrix (Fin m) (Fin m) ℕ :=
  vecToMat fun e : Fin (m * m) =>
    bitsToNat (sliceBits v e)

/-- `decodeMatBits` is a left inverse to `encodeMatBits` whenever every entry is `< 2 ^ (2 ^ r)`. -/
theorem decodeMatBits_encodeMatBits {m : ℕ} (r : ℕ) (A : Matrix (Fin m) (Fin m) ℕ)
    (hA : ∀ i j : Fin m, A i j < 2 ^ (2 ^ r)) :
    decodeMatBits r (encodeMatBits r A) = A := by
  have hB : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  have hvec : (fun e : Fin (m * m) => bitsToNat (sliceBits (encodeMatBits r A) e)) = matToVec A := by
    ext e
    have hsl : sliceBits (encodeMatBits r A) e = natToBits (2 ^ r) (matToVec A e) := by
      ext b
      simp only [sliceBits, encodeMatBits]
      have hdiv : (e.1 * 2 ^ r + b.1) / 2 ^ r = e.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt b.2, Nat.add_zero]
      have hmod : (e.1 * 2 ^ r + b.1) % 2 ^ r = b.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      simp only [hdiv, hmod, Fin.eta]
    rw [hsl]
    apply bitsToNat_natToBits
    unfold matToVec
    exact hA _ _
  unfold decodeMatBits
  rw [hvec, vecToMat_matToVec]

/-- Parallel `m`-term dot product of `2 ^ r`-bit unsigned integers:
computes `m` products in parallel with `parMulPow2Circ r`, then sums them with
`parSumBoolCirc r m`. Depth `≤ 12 * Nat.clog 2 m + 18 * r + 13`. -/
def parDotProdBool (m r : ℕ) : BoolCirc (2 * (m * 2 ^ r)) (2 ^ r) :=
  let B := 2 ^ r
  let prods : BoolCirc (2 * (m * B)) (m * B) :=
    BoolCirc.parBlocks fun k : Fin m =>
      let pick : BoolCirc (2 * (m * B)) (2 * B) :=
        BoolCirc.wire fun t : Fin (2 * B) =>
          if h : t.1 < B then ⟨k.1 * B + t.1, by have := k.2; nlinarith⟩
          else ⟨m * B + (k.1 * B + (t.1 - B)), by
            have := k.2
            have hsub : t.1 - B < B := by omega
            nlinarith⟩
      pick.comp (parMulPow2Circ r)
  prods.comp (parSumBoolCirc r m)

/-- Exact dot-product semantics of `parDotProdBool` whenever the full dot product is `< 2 ^ (2 ^ r)`. -/
theorem eval_parDotProdBool (m r : ℕ) (v : Fin (2 * (m * 2 ^ r)) → Bool)
    (hno : (∑ k : Fin m,
        bitsToNat (sliceBits (fun i : Fin (m * 2 ^ r) => v ⟨i.1, by omega⟩) k) *
        bitsToNat (sliceBits (fun i : Fin (m * 2 ^ r) => v ⟨m * 2 ^ r + i.1, by omega⟩) k)) <
      2 ^ (2 ^ r)) :
    bitsToNat ((parDotProdBool m r).eval v) =
      ∑ k : Fin m,
        bitsToNat (sliceBits (fun i : Fin (m * 2 ^ r) => v ⟨i.1, by omega⟩) k) *
        bitsToNat (sliceBits (fun i : Fin (m * 2 ^ r) => v ⟨m * 2 ^ r + i.1, by omega⟩) k) := by
  let B := 2 ^ r
  let vL : Fin (m * B) → Bool := fun i => v ⟨i.1, by have := i.2; dsimp only [B] at this ⊢; omega⟩
  let vR : Fin (m * B) → Bool := fun i => v ⟨m * B + i.1, by have := i.2; dsimp only [B] at this ⊢; omega⟩
  let prodsCirc : BoolCirc (2 * (m * B)) (m * B) :=
    BoolCirc.parBlocks fun k : Fin m =>
      (BoolCirc.wire fun t : Fin (2 * B) =>
        if h : t.1 < B then ⟨k.1 * B + t.1, by have := k.2; nlinarith⟩
        else ⟨m * B + (k.1 * B + (t.1 - B)), by
          have := k.2
          have hsub : t.1 - B < B := by omega
          nlinarith⟩).comp (parMulPow2Circ r)
  have hprod_k : ∀ k : Fin m,
      bitsToNat (sliceBits (prodsCirc.eval v) k) =
        bitsToNat (sliceBits vL k) * bitsToNat (sliceBits vR k) := by
    intro k
    have hk_le : bitsToNat (sliceBits vL k) * bitsToNat (sliceBits vR k) ≤
        ∑ j : Fin m, bitsToNat (sliceBits vL j) * bitsToNat (sliceBits vR j) :=
      Finset.single_le_sum (f := fun j : Fin m =>
        bitsToNat (sliceBits vL j) * bitsToNat (sliceBits vR j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have hk_lt : bitsToNat (sliceBits vL k) * bitsToNat (sliceBits vR k) < 2 ^ B :=
      Nat.lt_of_le_of_lt hk_le hno
    let wk : Fin (2 * B) → Bool := fun t =>
      if h : t.1 < B then sliceBits vL k ⟨t.1, h⟩ else sliceBits vR k ⟨t.1 - B, by omega⟩
    have hsl : sliceBits (prodsCirc.eval v) k = (parMulPow2Circ r).eval wk := by
      ext j
      change (prodsCirc.eval v) ⟨k.1 * B + j.1, _⟩ = _
      dsimp only [prodsCirc]
      rw [BoolCirc.eval_parBlocks, BoolCirc.eval_comp]
      congr 1; ext t; simp only [BoolCirc.eval_wire, wk, sliceBits, vL, vR]
      split_ifs <;> rfl
    rw [hsl]
    have h1 : (fun i : Fin (2 ^ r) => wk ⟨i.1, by omega⟩) = sliceBits vL k := by
      ext i; simp only [wk, B, i.2, ↓reduceDIte]
    have h2 : (fun i : Fin (2 ^ r) => wk ⟨2 ^ r + i.1, by omega⟩) = sliceBits vR k := by
      ext i
      have hnot : ¬(2 ^ r + i.1 < 2 ^ r) := by omega
      simp only [wk, B, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hm := eval_parMulPow2Circ r wk (by rw [h1, h2]; exact hk_lt)
    rw [h1, h2] at hm
    exact hm
  have hsum : (∑ k : Fin m, bitsToNat (sliceBits (prodsCirc.eval v) k)) =
      ∑ k : Fin m, bitsToNat (sliceBits vL k) * bitsToNat (sliceBits vR k) :=
    Finset.sum_congr rfl fun k _ => hprod_k k
  dsimp only [parDotProdBool]
  rw [BoolCirc.eval_comp_fun]
  rw [eval_parSumBoolCirc r m (prodsCirc.eval v) (by rw [hsum]; exact hno), hsum]

/-- Logarithmic depth bound of `parDotProdBool`: `depth ≤ 12 * Nat.clog 2 m + 18 * r + 13`. -/
theorem depth_parDotProdBool_le (m r : ℕ) :
    (parDotProdBool m r).depth ≤ 12 * Nat.clog 2 m + 18 * r + 13 := by
  dsimp only [parDotProdBool]
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  refine le_trans (Nat.add_le_add ?_ (depth_parSumBoolCirc_le r m))
    (by omega : (15 * r + 7) + (12 * Nat.clog 2 m + 3 * r + 6) ≤ 12 * Nat.clog 2 m + 18 * r + 13)
  refine BoolCirc.depth_parBlocks_le _ fun k => ?_
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  simp only [BoolCirc.depth_wire, Nat.zero_add]
  exact depth_parMulPow2Circ_le r

/-- Polynomial size bound of `parDotProdBool`:
`size ≤ (172 * m + 55) * (2 ^ r) ^ 2`. -/
theorem size_parDotProdBool_le (m r : ℕ) :
    (parDotProdBool m r).size ≤ (172 * m + 55) * (2 ^ r) ^ 2 := by
  dsimp only [parDotProdBool]
  rw [BoolCirc.size_comp, BoolCirc.size_parBlocks]
  have hprods : (∑ k : Fin m,
      ((BoolCirc.wire (n := 2 * (m * 2 ^ r)) (m := 2 * 2 ^ r) fun t =>
        if h : t.1 < 2 ^ r then ⟨k.1 * 2 ^ r + t.1, by have := k.2; nlinarith⟩
        else ⟨m * 2 ^ r + (k.1 * 2 ^ r + (t.1 - 2 ^ r)), by
          have := k.2
          have hsub : t.1 - 2 ^ r < 2 ^ r := by omega
          nlinarith⟩).comp
        (parMulPow2Circ r)).size) ≤ m * (114 * (2 ^ r) ^ 2) := by
    calc _ ≤ ∑ _k : Fin m, (114 * (2 ^ r) ^ 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          simp only [BoolCirc.size_comp, BoolCirc.size_wire, Nat.zero_add]
          exact size_parMulPow2Circ_le r
      _ = m * (114 * (2 ^ r) ^ 2) := by simp
  have hsum := size_parSumBoolCirc_le r m
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have hsq : 2 ^ r ≤ (2 ^ r) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hpos
  have hmul : 29 * (2 * m + 1) * 2 ^ r ≤ 29 * (2 * m + 1) * (2 ^ r) ^ 2 :=
    Nat.mul_le_mul_left _ hsq
  have h1 : 1 ≤ (2 ^ r) ^ 2 := le_trans hpos hsq
  have hlin : m * (114 * (2 ^ r) ^ 2) + 29 * (2 * m + 1) * (2 ^ r) ^ 2 +
      25 * (2 ^ r) ^ 2 + (2 ^ r) ^ 2 = (172 * m + 55) * (2 ^ r) ^ 2 := by ring
  omega

/-- Parallel Boolean `m × m` matrix squaring circuit `A ↦ A * A` on `2 ^ r`-bit nonnegative
integer entries (`depth ≤ 12 * Nat.clog 2 m + 18 * r + 13`). -/
def parMatSquareBool (m r : ℕ) : BoolCirc (m * m * 2 ^ r) (m * m * 2 ^ r) :=
  let B := 2 ^ r
  BoolCirc.parBlocks fun idx : Fin (m * m) =>
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd idx.2 (by simp)
      · exact h
    let i := idx.1 / m
    let j := idx.1 % m
    have hi : i < m := (Nat.div_lt_iff_lt_mul hm).mpr idx.2
    have hj : j < m := Nat.mod_lt _ hm
    let route : BoolCirc (m * m * B) (2 * (m * B)) :=
      BoolCirc.wire fun t : Fin (2 * (m * B)) =>
        have hB : 0 < B := Nat.pos_of_ne_zero (by positivity)
        if ht : t.1 < m * B then
          let k := t.1 / B
          let b := t.1 % B
          have hk : k < m := (Nat.div_lt_iff_lt_mul hB).mpr ht
          ⟨(i * m + k) * B + b, by
            have h1 : i * m + k < m * m := by nlinarith
            have hblt : b < B := Nat.mod_lt _ hB
            nlinarith⟩
        else
          let u := t.1 - m * B
          let k := u / B
          let b := u % B
          have hk : k < m := (Nat.div_lt_iff_lt_mul hB).mpr (by have := t.2; omega)
          ⟨(k * m + j) * B + b, by
            have h1 : k * m + j < m * m := by nlinarith
            have hblt : b < B := Nat.mod_lt _ hB
            nlinarith⟩
    route.comp (parDotProdBool m r)

/-- Exact semantic correctness of `parMatSquareBool`: whenever all entries of `A` and `A * A`
are strictly below `2 ^ (2 ^ r)`, `parMatSquareBool m r` computes `encodeMatBits r (A * A)`. -/
theorem eval_parMatSquareBool {m : ℕ} (r : ℕ) (A : Matrix (Fin m) (Fin m) ℕ)
    (hA : ∀ i j : Fin m, A i j < 2 ^ (2 ^ r))
    (hA2 : ∀ i j : Fin m, (A * A) i j < 2 ^ (2 ^ r)) :
    (parMatSquareBool m r).eval (encodeMatBits r A) = encodeMatBits r (A * A) := by
  let B := 2 ^ r
  have hB : 0 < B := Nat.pos_of_ne_zero (by positivity)
  have hslice_eq : ∀ idx : Fin (m * m),
      sliceBits ((parMatSquareBool m r).eval (encodeMatBits r A)) idx =
        natToBits B (matToVec (A * A) idx) := by
    intro idx
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd idx.2 (by simp)
      · exact h
    let i : Fin m := ⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr idx.2⟩
    let j : Fin m := ⟨idx.1 % m, Nat.mod_lt _ hm⟩
    let w : Fin (2 * (m * B)) → Bool := fun t =>
      if ht : t.1 < m * B then
        natToBits B (A i ⟨t.1 / B, (Nat.div_lt_iff_lt_mul hB).mpr ht⟩) ⟨t.1 % B, Nat.mod_lt _ hB⟩
      else
        natToBits B (A ⟨(t.1 - m * B) / B, (Nat.div_lt_iff_lt_mul hB).mpr (by have := t.2; omega)⟩ j)
          ⟨(t.1 - m * B) % B, Nat.mod_lt _ hB⟩
    have hsl : sliceBits ((parMatSquareBool m r).eval (encodeMatBits r A)) idx =
        (parDotProdBool m r).eval w := by
      ext b
      change ((parMatSquareBool m r).eval (encodeMatBits r A)) ⟨idx.1 * B + b.1, _⟩ = _
      dsimp only [parMatSquareBool]
      rw [BoolCirc.eval_parBlocks, BoolCirc.eval_comp]
      congr 1; ext t
      simp only [BoolCirc.eval_wire, encodeMatBits, w]
      split_ifs with ht
      · have hdiv : ((i.1 * m + t.1 / B) * B + t.1 % B) / B = i.1 * m + t.1 / B := by
          rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (Nat.mod_lt _ hB), Nat.add_zero]
        have hmod : ((i.1 * m + t.1 / B) * B + t.1 % B) % B = t.1 % B := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hB)]
        have hk : t.1 / B < m := (Nat.div_lt_iff_lt_mul hB).mpr ht
        congr 1
        · simp only [matToVec]
          congr 1
          · exact Fin.ext (by
              dsimp only
              rw [hdiv, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hk, Nat.add_zero])
          · exact Fin.ext (by dsimp only; rw [hdiv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk])
        · exact Fin.ext hmod
      · have hdiv : (((t.1 - m * B) / B * m + j.1) * B + (t.1 - m * B) % B) / B =
            (t.1 - m * B) / B * m + j.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (Nat.mod_lt _ hB), Nat.add_zero]
        have hmod : (((t.1 - m * B) / B * m + j.1) * B + (t.1 - m * B) % B) % B =
            (t.1 - m * B) % B := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hB)]
        have hk : (t.1 - m * B) / B < m :=
          (Nat.div_lt_iff_lt_mul hB).mpr (by have := t.2; dsimp only [B] at this ⊢; omega)
        congr 1
        · simp only [matToVec]
          congr 1
          · exact Fin.ext (by
              dsimp only
              rw [hdiv, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.2, Nat.add_zero])
          · exact Fin.ext (by dsimp only; rw [hdiv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2])
        · exact Fin.ext hmod
    have hL : ∀ k : Fin m,
        bitsToNat (sliceBits (fun u : Fin (m * B) => w ⟨u.1, by omega⟩) k) = A i k := by
      intro k
      have heq : sliceBits (fun u : Fin (m * B) => w ⟨u.1, by omega⟩) k = natToBits B (A i k) := by
        ext b
        have hlt : k.1 * B + b.1 < m * B := by have := k.2; have := b.2; nlinarith
        simp only [sliceBits, w, hlt, ↓reduceDIte]
        have hdiv : (k.1 * B + b.1) / B = k.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt b.2, Nat.add_zero]
        have hmod : (k.1 * B + b.1) % B = b.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
        simp only [hdiv, hmod, Fin.eta]
      rw [heq, bitsToNat_natToBits (hA i k)]
    have hR : ∀ k : Fin m,
        bitsToNat (sliceBits (fun u : Fin (m * B) => w ⟨m * B + u.1, by omega⟩) k) = A k j := by
      intro k
      have heq : sliceBits (fun u : Fin (m * B) => w ⟨m * B + u.1, by omega⟩) k = natToBits B (A k j) := by
        ext b
        have hnot : ¬(m * B + (k.1 * B + b.1) < m * B) := by omega
        simp only [sliceBits, w, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        have hdiv : (k.1 * B + b.1) / B = k.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt b.2, Nat.add_zero]
        have hmod : (k.1 * B + b.1) % B = b.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
        simp only [hdiv, hmod, Fin.eta]
      rw [heq, bitsToNat_natToBits (hA k j)]
    have hdot_val : bitsToNat ((parDotProdBool m r).eval w) = (A * A) i j := by
      have hsum : (∑ k : Fin m,
          bitsToNat (sliceBits (fun u : Fin (m * B) => w ⟨u.1, by omega⟩) k) *
          bitsToNat (sliceBits (fun u : Fin (m * B) => w ⟨m * B + u.1, by omega⟩) k)) =
          (A * A) i j := by
        simp only [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [hL k, hR k]
      rw [eval_parDotProdBool m r w (by rw [hsum]; exact hA2 i j), hsum]
    have hbits_eq : ∀ (u v : Fin B → Bool), bitsToNat u = bitsToNat v → u = v := by
      intro u v heq
      rw [← natToBits_bitsToNat u, ← natToBits_bitsToNat v, heq]
    rw [hsl]
    apply hbits_eq
    rw [hdot_val, bitsToNat_natToBits (by unfold matToVec; exact hA2 i j)]
    rfl
  ext pos
  let e : Fin (m * m) := ⟨pos.1 / B, (Nat.div_lt_iff_lt_mul hB).mpr pos.2⟩
  let b : Fin B := ⟨pos.1 % B, Nat.mod_lt _ hB⟩
  have hpos : e.1 * B + b.1 = pos.1 := Nat.div_add_mod' pos.1 B
  have h1 := congrFun (hslice_eq e) b
  simp only [sliceBits, encodeMatBits] at h1 ⊢
  convert h1 using 2
  exact Fin.ext hpos.symm

/-- Depth bound of `parMatSquareBool`: `depth ≤ 12 * Nat.clog 2 m + 18 * r + 13`. -/
theorem depth_parMatSquareBool_le (m r : ℕ) :
    (parMatSquareBool m r).depth ≤ 12 * Nat.clog 2 m + 18 * r + 13 := by
  dsimp only [parMatSquareBool]
  refine BoolCirc.depth_parBlocks_le _ fun idx => ?_
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  simp only [BoolCirc.depth_wire, Nat.zero_add]
  exact depth_parDotProdBool_le m r

/-- Polynomial size bound of `parMatSquareBool`:
`size ≤ m ^ 2 * ((172 * m + 55) * (2 ^ r) ^ 2)`. -/
theorem size_parMatSquareBool_le (m r : ℕ) :
    (parMatSquareBool m r).size ≤ m ^ 2 * ((172 * m + 55) * (2 ^ r) ^ 2) := by
  dsimp only [parMatSquareBool]
  rw [BoolCirc.size_parBlocks]
  calc _ ≤ ∑ _idx : Fin (m * m), ((172 * m + 55) * (2 ^ r) ^ 2) := by
        refine Finset.sum_le_sum fun idx _ => ?_
        simp only [BoolCirc.size_comp, BoolCirc.size_wire, Nat.zero_add]
        exact size_parDotProdBool_le m r
    _ = m ^ 2 * ((172 * m + 55) * (2 ^ r) ^ 2) := by simp [pow_two]

/-- **Boolean `NC²` Iterated Matrix Squaring (`parMatPow2Bool`):**
Computes `A ↦ A ^ (2 ^ k)` on `2 ^ r`-bit unsigned integers by `k` sequential compositions of
`parMatSquareBool m r`. Depth `≤ k * (12 * Nat.clog 2 m + 18 * r + 13)`. -/
def parMatPow2Bool (m r : ℕ) : ℕ → BoolCirc (m * m * 2 ^ r) (m * m * 2 ^ r)
  | 0 => BoolCirc.wire id
  | k + 1 => (parMatPow2Bool m r k).comp (parMatSquareBool m r)

/-- Exact semantic correctness of `parMatPow2Bool` whenever all intermediate powers `A ^ (2 ^ j)`
(`j ≤ k`) have entries `< 2 ^ (2 ^ r)`. -/
theorem eval_parMatPow2Bool {m : ℕ} (r : ℕ) (A : Matrix (Fin m) (Fin m) ℕ) :
    ∀ k : ℕ,
      (∀ j ≤ k, ∀ i l : Fin m, (A ^ (2 ^ j)) i l < 2 ^ (2 ^ r)) →
      (parMatPow2Bool m r k).eval (encodeMatBits r A) = encodeMatBits r (A ^ (2 ^ k))
  | 0, _ => by
      ext pos; simp [parMatPow2Bool]
  | k + 1, hbound => by
      dsimp only [parMatPow2Bool]
      ext pos
      rw [BoolCirc.eval_comp]
      have ih := eval_parMatPow2Bool r A k (fun j hj => hbound j (Nat.le_succ_of_le hj))
      rw [ih]
      have hsq := eval_parMatSquareBool r (A ^ (2 ^ k))
        (hbound k (Nat.le_succ k))
        (by
          intro i l
          have hpow : A ^ (2 ^ k) * A ^ (2 ^ k) = A ^ (2 ^ (k + 1)) := by
            rw [← pow_add, pow_succ]; congr 1; omega
          rw [hpow]
          exact hbound (k + 1) (le_refl _) i l)
      have hpow : A ^ (2 ^ k) * A ^ (2 ^ k) = A ^ (2 ^ (k + 1)) := by
        rw [← pow_add, pow_succ]; congr 1; omega
      rw [hpow] at hsq
      exact congrFun hsq pos

/-- Depth bound of `parMatPow2Bool`: `depth ≤ k * (12 * Nat.clog 2 m + 18 * r + 13)`. -/
theorem depth_parMatPow2Bool_le (m r : ℕ) :
    ∀ k : ℕ, (parMatPow2Bool m r k).depth ≤ k * (12 * Nat.clog 2 m + 18 * r + 13)
  | 0 => by simp [parMatPow2Bool]
  | k + 1 => by
      dsimp only [parMatPow2Bool]
      have h1 := BoolCirc.depth_comp_le (parMatPow2Bool m r k) (parMatSquareBool m r)
      have h2 := depth_parMatPow2Bool_le m r k
      have h3 := depth_parMatSquareBool_le m r
      rw [Nat.add_mul, one_mul]
      omega

/-- Polynomial size bound of `parMatPow2Bool`:
`size ≤ k * (m ^ 2 * ((172 * m + 55) * (2 ^ r) ^ 2))`. -/
theorem size_parMatPow2Bool_le (m r : ℕ) :
    ∀ k : ℕ, (parMatPow2Bool m r k).size ≤ k * (m ^ 2 * ((172 * m + 55) * (2 ^ r) ^ 2))
  | 0 => by simp [parMatPow2Bool]
  | k + 1 => by
      dsimp only [parMatPow2Bool]
      rw [BoolCirc.size_comp]
      have h2 := size_parMatPow2Bool_le m r k
      have h3 := size_parMatSquareBool_le m r
      rw [Nat.add_mul, one_mul]
      omega

/-- **Stochastic Specialization (`parMatPow2Bool_natTransMat`):**
For any `m`-state fair-coin machine `M` and `k : ℕ`, choosing bit-width `2 ^ (k + 1)`
guarantees zero overflow across all `k` squaring rounds, so `parMatPow2Bool m (k + 1) k`
computes `encodeMatBits (k + 1) (natTransMat M ^ (2 ^ k))` exactly. -/
theorem parMatPow2Bool_natTransMat {m : ℕ} (M : ProbLogSpaceMachine m) (k : ℕ) :
    (parMatPow2Bool m (k + 1) k).eval (encodeMatBits (k + 1) (natTransMat M)) =
      encodeMatBits (k + 1) (natTransMat M ^ (2 ^ k)) := by
  refine eval_parMatPow2Bool (k + 1) (natTransMat M) k fun j hj i l => ?_
  have h1 : (natTransMat M ^ (2 ^ j)) i l ≤ 2 ^ (2 ^ j) := natTransMat_pow_le M (2 ^ j) i l
  have h2 : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hj
  have h3 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
  exact Nat.lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by omega) (Nat.lt_of_le_of_lt h2 h3))

end PNP.BCP83ParallelMatrixPowerNC2Core
