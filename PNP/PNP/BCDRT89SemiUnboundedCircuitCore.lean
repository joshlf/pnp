/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Borodin–Cook–Dymond–Ruzzo–Tompa (1989): Semi-Unbounded Circuits (`SAC^k`, `SAC¹`), Normal Form,
Monotone Threshold Gadgets, and `LOGCFL` Proof-Tree Systems

This module builds the circuit-complexity foundation for the formalization of Allan Borodin,
Stephen A. Cook, Patrick W. Dymond, Walter L. Ruzzo, and Martin Tompa, *Two Applications of
Inductive Counting for Complementation Problems*, *SIAM Journal on Computing* 18(3):559–578 (1989),
`doi:10.1137/0218038` (conference version: *3rd Annual Structure in Complexity Theory Conference
(SCT '88)*, pp. 116–125, `doi:10.1109/sct.1988.5271`).

## Main Contents

1. **Concrete Semi-Unbounded Fan-In Circuits (`SACBase`, `SACCircuit`, `GenSACCircuit`):**
   Layered circuits with input literals `x_i`/`¬x_i` and constants at layer `0`, unbounded-fan-in
   `OR` layers, fan-in-2 `AND` layers, explicit `depth`, `width`, `maxWidth`, `size`, and an
   executable evaluator `evalSAC`.
2. **Layered Alternation Normal Form (`compileGenToLayeredSAC`):**
   Every well-formed general semi-unbounded DAG circuit of depth `D` and `m` gates compiles into a
   strictly alternating layered `SACCircuit` of depth `2 * D` and width `m` per layer computing the
   exact same Boolean function (`evalSAC_compileGenToLayeredSAC`).
3. **Complexity Classes & Core Inclusions (`InSACk`, `InSAC1`, `InCoSAC1`, `InNL`, `InNCk`):**
   - `nl_subset_sac1`: `NL ⊆ SAC¹` via Savitch-style repeated squaring (`reachToSAC`), using one
     fan-in-2 `AND` layer and one unbounded-fan-in `OR` layer per doubling step (`O(log V)` depth).
   - `sac1_subset_nc2`: `SAC¹ ⊆ NC²` via balanced binary `OR`-tree expansion (`sacToNC`), replacing
     each unbounded-fan-in `OR` gate of width `≤ W` by a binary `OR`-tree of depth `O(log W)`.
4. **Monotone Positive Threshold Gadgets (`atLeastCircuit`):**
   Explicit negation-free (`IsMonotoneSAC`) binary merge-convolution `SACCircuit` computing
   `ATLEAST_k` over `2^h` positive inputs in depth `2 * h` (`O(log m)`) and width `≤ (2^h + 1)^2`.
5. **Surface-Pair / `LOGCFL` Proof-Tree Systems (`SurfaceSystem`, `InputSurfaceSystem`, `InLOGCFL`):**
   Polynomial-size hypergraph/realizable-pair derivation systems with explicit binary/unary
   derivation trees (`DerivTree`), 1-hole derivation contexts (`DerivCtx`), and Direction A
   (`sacToSurfaceSystem`, `sac1_subset_logcfl`): every `SAC¹` circuit compiles to a polynomial-size
   `InputSurfaceSystem` with proof-tree size `≤ 2^(depth + 1) - 1 = poly(n)`.
-/

set_option autoImplicit false

namespace PNP.BCDRT89SemiUnboundedCircuitCore

/-! ## Section 1: Input Literals and Layered Semi-Unbounded Circuits (`SACCircuit`) -/

/-- A base input gate at layer `0` of a semi-unbounded circuit: either a Boolean constant
or an input literal (`pos = true` for `x_i`, `pos = false` for `¬x_i`). Negations are allowed
exclusively at layer `0`. -/
inductive SACBase (n : Nat) where
  | const (b : Bool)
  | lit (i : Fin n) (pos : Bool)
  deriving DecidableEq, Repr

/-- Evaluates a base input gate on an `n`-bit input assignment `x`. -/
def evalBase {n : Nat} (x : Fin n → Bool) : SACBase n → Bool
  | .const b => b
  | .lit i true => x i
  | .lit i false => !(x i)

/-- Syntactically negates a layer-`0` base gate by flipping constants and literal polarities. -/
def negBase {n : Nat} : SACBase n → SACBase n
  | .const b => .const (!b)
  | .lit i pos => .lit i (!pos)

/-- Syntactic negation of a base gate flips its Boolean value on every input. -/
@[simp] theorem evalBase_negBase {n : Nat} (x : Fin n → Bool) (b : SACBase n) :
    evalBase x (negBase b) = !(evalBase x b) := by
  cases b with
  | const c => rfl
  | lit i pos => cases pos <;> simp [evalBase, negBase]

/-- A base gate is monotone if it contains no negated input literal. -/
def SACBase.isMonotone {n : Nat} : SACBase n → Prop
  | .const _ => True
  | .lit _ pos => pos = true

/-- Monotone base gates are preserved under pointwise `false ≤ true` monotonicity of inputs. -/
theorem evalBase_monotone {n : Nat} {b : SACBase n} (hm : b.isMonotone)
    {x y : Fin n → Bool} (hxy : ∀ i, x i = true → y i = true) :
    evalBase x b = true → evalBase y b = true := by
  cases b with
  | const c => intro h; exact h
  | lit i pos =>
      simp only [SACBase.isMonotone] at hm
      subst hm
      exact hxy i

/-- Gate kind for a non-input layer of a layered semi-unbounded fan-in circuit. -/
inductive SACLayerKind where
  | orLayer
  | andLayer
  deriving DecidableEq, Repr

/-- Concrete layered semi-unbounded fan-in Boolean circuit on `n` input bits.
Layer `0` consists of `SACBase n` literals and constants; each subsequent layer `ℓ + 1` is either
an unbounded-fan-in `OR` layer (`orInputs`) or a fan-in-2 `AND` layer (`andInputs`) feeding strictly
from layer `ℓ`. -/
structure SACCircuit (n : Nat) where
  depth : Nat
  width : Fin (depth + 1) → Nat
  width_pos : ∀ ℓ, 0 < width ℓ
  base : Fin (width 0) → SACBase n
  kind : Fin depth → SACLayerKind
  orInputs : (ℓ : Fin depth) → Fin (width ℓ.succ) → List (Fin (width ℓ.castSucc))
  andInputs : (ℓ : Fin depth) → Fin (width ℓ.succ) →
    Fin (width ℓ.castSucc) × Fin (width ℓ.castSucc)
  output : Fin (width (Fin.last depth))

/-- Helper computing the Boolean value of gate `g` at layer `k ≤ C.depth` by recursion on `k`. -/
def evalLayerAux {n : Nat} (C : SACCircuit n) (x : Fin n → Bool) :
    (k : Nat) → (hk : k ≤ C.depth) → Fin (C.width ⟨k, Nat.lt_succ_of_le hk⟩) → Bool
  | 0, _, g => evalBase x (C.base g)
  | k + 1, hk, g =>
      let ℓ : Fin C.depth := ⟨k, hk⟩
      let prev := evalLayerAux C x k (Nat.le_of_lt hk)
      match C.kind ℓ with
      | .orLayer => (C.orInputs ℓ g).any prev
      | .andLayer =>
          let (l, r) := C.andInputs ℓ g
          prev l && prev r

/-- Evaluates gate `g` at layer `ℓ` of `C` on input `x`. -/
def evalLayer {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (g : Fin (C.width ℓ)) : Bool :=
  evalLayerAux C x ℓ.1 (Nat.le_of_lt_succ ℓ.2) g

/-- Evaluates the designated output gate of `C` on input `x`. -/
def evalSAC {n : Nat} (C : SACCircuit n) (x : Fin n → Bool) : Bool :=
  evalLayer C x (Fin.last C.depth) C.output

/-- Layer-`0` evaluation of `evalLayer` reduces to `evalBase`. -/
@[simp] theorem evalLayer_zero {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (g : Fin (C.width 0)) :
    evalLayer C x 0 g = evalBase x (C.base g) := rfl

/-- Step equation for `evalLayer` at an `OR` layer. -/
theorem evalLayer_succ_or {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin C.depth) (hk : C.kind ℓ = .orLayer) (g : Fin (C.width ℓ.succ)) :
    evalLayer C x ℓ.succ g = (C.orInputs ℓ g).any (evalLayer C x ℓ.castSucc) := by
  unfold evalLayer
  change (match C.kind ℓ with
    | .orLayer => (C.orInputs ℓ g).any (evalLayerAux C x ℓ.1 (Nat.le_of_lt ℓ.2))
    | .andLayer =>
        let (l, r) := C.andInputs ℓ g
        evalLayerAux C x ℓ.1 (Nat.le_of_lt ℓ.2) l &&
          evalLayerAux C x ℓ.1 (Nat.le_of_lt ℓ.2) r) = _
  rw [hk]
  rfl

/-- Step equation for `evalLayer` at an `AND` layer. -/
theorem evalLayer_succ_and {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin C.depth) (hk : C.kind ℓ = .andLayer) (g : Fin (C.width ℓ.succ)) :
    evalLayer C x ℓ.succ g =
      (evalLayer C x ℓ.castSucc (C.andInputs ℓ g).1 &&
        evalLayer C x ℓ.castSucc (C.andInputs ℓ g).2) := by
  unfold evalLayer
  change (match C.kind ℓ with
    | .orLayer => (C.orInputs ℓ g).any (evalLayerAux C x ℓ.1 (Nat.le_of_lt ℓ.2))
    | .andLayer =>
        let (l, r) := C.andInputs ℓ g
        evalLayerAux C x ℓ.1 (Nat.le_of_lt ℓ.2) l &&
          evalLayerAux C x ℓ.1 (Nat.le_of_lt ℓ.2) r) = _
  rw [hk]
  rfl

/-- Total number of gates across all layers `0, ..., C.depth`. -/
def SACCircuit.size {n : Nat} (C : SACCircuit n) : Nat :=
  ∑ ℓ : Fin (C.depth + 1), C.width ℓ

/-- Auxiliary maximum layer width across layers `0, ..., k`. -/
def maxWidthAux {n : Nat} (C : SACCircuit n) : (k : Nat) → k ≤ C.depth → Nat
  | 0, _ => C.width 0
  | k + 1, hk => max (maxWidthAux C k (Nat.le_of_lt hk)) (C.width ⟨k + 1, Nat.lt_succ_of_le hk⟩)

/-- Maximum number of gates in any single layer of `C`. -/
def SACCircuit.maxWidth {n : Nat} (C : SACCircuit n) : Nat :=
  maxWidthAux C C.depth (le_refl C.depth)

/-- Auxiliary monotonicity bound for `maxWidthAux`. -/
theorem width_le_maxWidthAux {n : Nat} (C : SACCircuit n) :
    ∀ (k : Nat) (hk : k ≤ C.depth) (j : Nat) (hj : j ≤ k),
      C.width ⟨j, Nat.lt_succ_of_le (Nat.le_trans hj hk)⟩ ≤ maxWidthAux C k hk
  | 0, _, j, hj => by
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      exact le_refl _
  | k + 1, hk, j, hj => by
      by_cases hjeq : j = k + 1
      · subst hjeq
        exact Nat.le_max_right _ _
      · have hjle : j ≤ k := by omega
        exact Nat.le_trans (width_le_maxWidthAux C k (Nat.le_of_lt hk) j hjle) (Nat.le_max_left _ _)

/-- Every layer width is bounded by `C.maxWidth`. -/
theorem SACCircuit.width_le_maxWidth {n : Nat} (C : SACCircuit n) (ℓ : Fin (C.depth + 1)) :
    C.width ℓ ≤ C.maxWidth :=
  width_le_maxWidthAux C C.depth (le_refl C.depth) ℓ.1 (Nat.le_of_lt_succ ℓ.2)

/-- Every `SACCircuit` has strictly positive `maxWidth`. -/
theorem SACCircuit.maxWidth_pos {n : Nat} (C : SACCircuit n) : 0 < C.maxWidth :=
  Nat.lt_of_lt_of_le (C.width_pos 0) (C.width_le_maxWidth 0)

/-- Total circuit size is bounded by `(depth + 1) * maxWidth`. -/
theorem SACCircuit.size_le_depth_mul_maxWidth {n : Nat} (C : SACCircuit n) :
    C.size ≤ (C.depth + 1) * C.maxWidth := by
  unfold SACCircuit.size
  calc
    ∑ ℓ : Fin (C.depth + 1), C.width ℓ ≤ ∑ _ℓ : Fin (C.depth + 1), C.maxWidth :=
      Finset.sum_le_sum fun ℓ _ => C.width_le_maxWidth ℓ
    _ = (C.depth + 1) * C.maxWidth := by simp

/-- Every layer width is also bounded by total circuit size. -/
theorem SACCircuit.width_le_size {n : Nat} (C : SACCircuit n) (ℓ : Fin (C.depth + 1)) :
    C.width ℓ ≤ C.size := by
  unfold SACCircuit.size
  exact Finset.single_le_sum (f := fun j : Fin (C.depth + 1) => C.width j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ℓ)

/-- Maximum width is bounded by total circuit size. -/
theorem SACCircuit.maxWidth_le_size {n : Nat} (C : SACCircuit n) : C.maxWidth ≤ C.size := by
  suffices ∀ (k : Nat) (hk : k ≤ C.depth), maxWidthAux C k hk ≤ C.size from
    this C.depth (le_refl C.depth)
  intro k
  induction k with
  | zero => intro _; exact C.width_le_size 0
  | succ k ih =>
      intro hk
      exact max_le (ih (Nat.le_of_lt hk)) (C.width_le_size ⟨k + 1, Nat.lt_succ_of_le hk⟩)

/-- A layered `SACCircuit` is strictly alternating when even transitions are `OR` layers and odd
transitions are `AND` layers. -/
def StrictlyAlternating {n : Nat} (C : SACCircuit n) : Prop :=
  ∀ ℓ : Fin C.depth, C.kind ℓ = if ℓ.1 % 2 = 0 then .orLayer else .andLayer

/-- A `SACCircuit` is monotone if all layer-`0` base gates are positive literals or constants. -/
def IsMonotoneSAC {n : Nat} (C : SACCircuit n) : Prop :=
  ∀ g : Fin (C.width 0), (C.base g).isMonotone

/-- Every gate in a monotone `SACCircuit` computes a monotone Boolean function. -/
theorem evalLayer_monotone {n : Nat} {C : SACCircuit n} (hm : IsMonotoneSAC C)
    {x y : Fin n → Bool} (hxy : ∀ i, x i = true → y i = true) :
    ∀ (ℓ : Fin (C.depth + 1)) (g : Fin (C.width ℓ)),
      evalLayer C x ℓ g = true → evalLayer C y ℓ g = true := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
      intro g h
      exact evalBase_monotone (hm g) hxy h
  | succ k ih =>
      intro g h
      let ℓ : Fin C.depth := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      change evalLayer C x ℓ.succ g = true at h
      change evalLayer C y ℓ.succ g = true
      cases hkind : C.kind ℓ with
      | orLayer =>
          rw [evalLayer_succ_or C x ℓ hkind g] at h
          rw [evalLayer_succ_or C y ℓ hkind g]
          rw [List.any_eq_true] at h ⊢
          obtain ⟨u, hu, hval⟩ := h
          exact ⟨u, hu, ih (Nat.lt_trans (Nat.lt_succ_self k) hk) u hval⟩
      | andLayer =>
          rw [evalLayer_succ_and C x ℓ hkind g] at h
          rw [evalLayer_succ_and C y ℓ hkind g]
          rw [Bool.and_eq_true] at h ⊢
          exact ⟨ih (Nat.lt_trans (Nat.lt_succ_self k) hk) _ h.1,
            ih (Nat.lt_trans (Nat.lt_succ_self k) hk) _ h.2⟩

/-- Monotone `SACCircuit`s evaluate monotonically in their input bits. -/
theorem evalSAC_monotone {n : Nat} {C : SACCircuit n} (hm : IsMonotoneSAC C)
    {x y : Fin n → Bool} (hxy : ∀ i, x i = true → y i = true) :
    evalSAC C x = true → evalSAC C y = true :=
  evalLayer_monotone hm hxy (Fin.last C.depth) C.output

/-! ## Section 2: General Semi-Unbounded DAG Circuits and Layered Alternation Normal Form -/

/-- A gate in a general (unlayered) semi-unbounded fan-in DAG circuit. -/
inductive GenSACGate (n : Nat) where
  | const (b : Bool)
  | lit (i : Fin n) (pos : Bool)
  | and2 (l r : Nat)
  | orU (ins : List Nat)
  deriving DecidableEq, Repr

/-- A gate list is well formed when every child index refers strictly to an earlier gate. -/
def WellFormedGen {n : Nat} (gs : List (GenSACGate n)) : Prop :=
  ∀ g (hg : g < gs.length), match gs[g] with
    | .const _ => True
    | .lit _ _ => True
    | .and2 l r => l < g ∧ r < g
    | .orU ins => ∀ u ∈ ins, u < g

/-- A well-formed general semi-unbounded fan-in DAG circuit. -/
structure GenSACCircuit (n : Nat) where
  gates : List (GenSACGate n)
  output : Nat
  wf : WellFormedGen gates
  out_lt : output < gates.length

/-- Evaluates gate `g` of a general semi-unbounded gate list on input `x`. -/
def evalGenGate {n : Nat} (gs : List (GenSACGate n)) (x : Fin n → Bool) (g : Nat) : Bool :=
  match gs[g]? with
  | some (.const b) => b
  | some (.lit i true) => x i
  | some (.lit i false) => !(x i)
  | some (.and2 l r) =>
      (if _ : l < g then evalGenGate gs x l else false) &&
        (if _ : r < g then evalGenGate gs x r else false)
  | some (.orU ins) =>
      ins.any fun u => if _ : u < g then evalGenGate gs x u else false
  | none => false
termination_by g

/-- Evaluates a general semi-unbounded DAG circuit at its output gate. -/
def evalGen {n : Nat} (G : GenSACCircuit n) (x : Fin n → Bool) : Bool :=
  evalGenGate G.gates x G.output

/-- Computes the exact DAG depth of gate `g` (`0` for input literals/constants). -/
def gateDepth {n : Nat} (gs : List (GenSACGate n)) (g : Nat) : Nat :=
  match gs[g]? with
  | some (.const _) => 0
  | some (.lit _ _) => 0
  | some (.and2 l r) =>
      1 + max (if _ : l < g then gateDepth gs l else 0)
              (if _ : r < g then gateDepth gs r else 0)
  | some (.orU ins) =>
      1 + ins.foldl (fun acc u => max acc (if _ : u < g then gateDepth gs u else 0)) 0
  | none => 0
termination_by g

/-- Maximum DAG depth across all gates in `gs`. -/
def maxGateDepth {n : Nat} (gs : List (GenSACGate n)) : Nat :=
  (List.finRange gs.length).foldl (fun acc g => max acc (gateDepth gs g.1)) 0

/-- Helper showing `foldl max` is at least its initial accumulator. -/
private theorem foldl_max_ge_init {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a : Nat), a ≤ l.foldl (fun acc x => max acc (f x)) a
  | [], _ => le_refl _
  | x :: xs, a =>
      Nat.le_trans (Nat.le_max_left a (f x)) (foldl_max_ge_init f xs (max a (f x)))

/-- Helper showing `foldl max` bounds every element value in the list. -/
private theorem foldl_max_ge_mem {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a : Nat) {x : α}, x ∈ l → f x ≤ l.foldl (fun acc y => max acc (f y)) a
  | [], _, _, h => by cases h
  | y :: ys, a, x, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right a (f x)) (foldl_max_ge_init f ys (max a (f x)))
      · exact foldl_max_ge_mem f ys (max a (f y)) hmem

/-- Every gate index `< gs.length` has depth at most `maxGateDepth gs`. -/
theorem gateDepth_le_maxGateDepth {n : Nat} (gs : List (GenSACGate n)) (g : Fin gs.length) :
    gateDepth gs g.1 ≤ maxGateDepth gs := by
  unfold maxGateDepth
  exact foldl_max_ge_mem (fun j : Fin gs.length => gateDepth gs j.1)
    (List.finRange gs.length) 0 (List.mem_finRange g)

/-- Converts a base gate of a general circuit into a `SACBase` literal (non-base gates map to
`const false` at layer `0` until computed at their DAG depth layer). -/
def genGateToBase {n : Nat} : GenSACGate n → SACBase n
  | .const b => .const b
  | .lit i pos => .lit i pos
  | .and2 _ _ => .const false
  | .orU _ => .const false

/-- Helper `OR`-input list for `compileGenToLayeredSAC` typed directly over `Fin G.gates.length`. -/
private def compileOrInputs {n : Nat} (G : GenSACCircuit n)
    (ℓ : Fin (2 * maxGateDepth G.gates)) (g : Fin G.gates.length) : List (Fin G.gates.length) :=
  match G.gates[g.1]'g.2 with
  | .orU ins =>
      if gateDepth G.gates g.1 = ℓ.1 / 2 + 1 then
        ins.attach.filterMap fun ⟨u, _⟩ =>
          if hu : u < G.gates.length then some ⟨u, hu⟩ else none
      else [g]
  | _ => [g]

/-- Helper `AND`-input pair for `compileGenToLayeredSAC` typed directly over `Fin G.gates.length`. -/
private def compileAndInputs {n : Nat} (G : GenSACCircuit n)
    (ℓ : Fin (2 * maxGateDepth G.gates)) (g : Fin G.gates.length) :
    Fin G.gates.length × Fin G.gates.length :=
  match G.gates[g.1]'g.2 with
  | .and2 l r =>
      if h : gateDepth G.gates g.1 = ℓ.1 / 2 + 1 ∧ l < G.gates.length ∧ r < G.gates.length then
        (⟨l, h.2.1⟩, ⟨r, h.2.2⟩)
      else (g, g)
  | _ => (g, g)

/-- Compiles any well-formed general semi-unbounded DAG circuit `G` of depth `D` and `m` gates
into a strictly alternating layered `SACCircuit` of depth `2 * D` and width `m` per layer.
At layer `2*k + 1` (`orLayer`), every `orU` gate of DAG depth `k + 1` fires; at layer `2*k + 2`
(`andLayer`), every `and2` gate of DAG depth `k + 1` fires; all other gates pass through. -/
def compileGenToLayeredSAC {n : Nat} (G : GenSACCircuit n) : SACCircuit n where
  depth := 2 * maxGateDepth G.gates
  width := fun _ => G.gates.length
  width_pos := fun _ => Nat.lt_of_le_of_lt (Nat.zero_le _) G.out_lt
  base := fun g => genGateToBase (G.gates[g.1]'g.2)
  kind := fun ℓ => if ℓ.1 % 2 = 0 then .orLayer else .andLayer
  orInputs := fun ℓ g => compileOrInputs G ℓ g
  andInputs := fun ℓ g => compileAndInputs G ℓ g
  output := ⟨G.output, G.out_lt⟩

/-- `compileGenToLayeredSAC G` is strictly alternating. -/
theorem compileGenToLayeredSAC_strictlyAlternating {n : Nat} (G : GenSACCircuit n) :
    StrictlyAlternating (compileGenToLayeredSAC G) :=
  fun _ => rfl

/-- Exact size bound of the compiled strictly alternating circuit. -/
theorem compileGenToLayeredSAC_size {n : Nat} (G : GenSACCircuit n) :
    (compileGenToLayeredSAC G).size = (2 * maxGateDepth G.gates + 1) * G.gates.length := by
  change ∑ _ℓ : Fin (2 * maxGateDepth G.gates + 1), G.gates.length = _
  simp

/-- Evaluates layer `k` of `compileGenToLayeredSAC G` directly on `Fin G.gates.length`. -/
private def evalCompiled {n : Nat} (G : GenSACCircuit n) (x : Fin n → Bool)
    (k : Nat) (hk : k ≤ 2 * maxGateDepth G.gates) (g : Fin G.gates.length) : Bool :=
  evalLayer (compileGenToLayeredSAC G) x ⟨k, Nat.lt_succ_of_le hk⟩ g

/-- `OR`-layer step equation for `evalCompiled`. -/
private theorem evalCompiled_or {n : Nat} (G : GenSACCircuit n) (x : Fin n → Bool)
    (k : Nat) (hk : k < 2 * maxGateDepth G.gates) (he : k % 2 = 0) (g : Fin G.gates.length) :
    evalCompiled G x (k + 1) hk g =
      (compileOrInputs G ⟨k, hk⟩ g).any (evalCompiled G x k (Nat.le_of_lt hk)) := by
  unfold evalCompiled
  let ℓ : Fin (compileGenToLayeredSAC G).depth := ⟨k, hk⟩
  have hkind : (compileGenToLayeredSAC G).kind ℓ = .orLayer := by
    change (if k % 2 = 0 then SACLayerKind.orLayer else .andLayer) = .orLayer
    simp [he]
  exact evalLayer_succ_or (compileGenToLayeredSAC G) x ℓ hkind g

/-- `AND`-layer step equation for `evalCompiled`. -/
private theorem evalCompiled_and {n : Nat} (G : GenSACCircuit n) (x : Fin n → Bool)
    (k : Nat) (hk : k < 2 * maxGateDepth G.gates) (ho : k % 2 = 1) (g : Fin G.gates.length) :
    evalCompiled G x (k + 1) hk g =
      (evalCompiled G x k (Nat.le_of_lt hk) (compileAndInputs G ⟨k, hk⟩ g).1 &&
        evalCompiled G x k (Nat.le_of_lt hk) (compileAndInputs G ⟨k, hk⟩ g).2) := by
  unfold evalCompiled
  let ℓ : Fin (compileGenToLayeredSAC G).depth := ⟨k, hk⟩
  have hkind : (compileGenToLayeredSAC G).kind ℓ = .andLayer := by
    change (if k % 2 = 0 then SACLayerKind.orLayer else .andLayer) = .andLayer
    have : k % 2 ≠ 0 := by omega
    simp [this]
  exact evalLayer_succ_and (compileGenToLayeredSAC G) x ℓ hkind g

/-- Invariant for `compileGenToLayeredSAC`: after `2 * k` alternating layers, every gate of DAG
depth `≤ k` evaluates identically to `evalGenGate`. -/
theorem compileGenToLayeredSAC_invariant {n : Nat} (G : GenSACCircuit n) (x : Fin n → Bool) :
    ∀ (k : Nat) (hk : 2 * k ≤ (compileGenToLayeredSAC G).depth) (g : Fin G.gates.length),
      gateDepth G.gates g.1 ≤ k →
      evalLayer (compileGenToLayeredSAC G) x ⟨2 * k, Nat.lt_succ_of_le hk⟩ g =
        evalGenGate G.gates x g.1 := by
  suffices ∀ (k : Nat) (hk : 2 * k ≤ 2 * maxGateDepth G.gates) (g : Fin G.gates.length),
      gateDepth G.gates g.1 ≤ k → evalCompiled G x (2 * k) hk g = evalGenGate G.gates x g.1 from
    this
  intro k
  induction k with
  | zero =>
      intro _ g hgd
      change evalBase x (genGateToBase (G.gates[g.1]'g.2)) = evalGenGate G.gates x g.1
      have hget : G.gates[g.1]? = some (G.gates[g.1]'g.2) := List.getElem?_eq_getElem g.2
      rw [evalGenGate, hget]
      rw [gateDepth, hget] at hgd
      generalize G.gates[g.1]'g.2 = gt at hgd ⊢
      cases gt with
      | const b => rfl
      | lit i pos => cases pos <;> rfl
      | and2 l r => simp only at hgd; omega
      | orU ins => simp only at hgd; omega
  | succ k ih =>
      intro hk g hgd
      have hkPrev : 2 * k ≤ 2 * maxGateDepth G.gates := by omega
      have hltOr : 2 * k < 2 * maxGateDepth G.gates := by omega
      have hltAnd : 2 * k + 1 < 2 * maxGateDepth G.gates := by omega
      have hget : G.gates[g.1]? = some (G.gates[g.1]'g.2) := List.getElem?_eq_getElem g.2
      have hwf := G.wf g.1 g.2
      have hstepAnd : evalCompiled G x (2 * (k + 1)) hk g =
          evalCompiled G x (2 * k + 1 + 1) hltAnd g := rfl
      rw [hstepAnd, evalCompiled_and G x (2 * k + 1) hltAnd (by omega) g]
      by_cases hle : gateDepth G.gates g.1 ≤ k
      · have hneAnd : ¬(gateDepth G.gates g.1 = k + 1) := by omega
        have handSelf : compileAndInputs G ⟨2 * k + 1, hltAnd⟩ g = (g, g) := by
          unfold compileAndInputs
          cases G.gates[g.1]'g.2 with
          | const _ => rfl
          | lit _ _ => rfl
          | orU _ => rfl
          | and2 l r =>
              have hnot : ¬(gateDepth G.gates g.1 = (2 * k + 1) / 2 + 1 ∧
                  l < G.gates.length ∧ r < G.gates.length) := by omega
              simp [hnot]
        have horSelf : compileOrInputs G ⟨2 * k, hltOr⟩ g = [g] := by
          unfold compileOrInputs
          cases G.gates[g.1]'g.2 with
          | const _ => rfl
          | lit _ _ => rfl
          | and2 _ _ => rfl
          | orU _ =>
              have hdiv : (2 * k) / 2 = k := by omega
              simp only [hdiv, hneAnd, ↓reduceIte]
        rw [handSelf]
        dsimp only
        rw [Bool.and_self, evalCompiled_or G x (2 * k) hltOr (by omega) g, horSelf]
        simp only [List.any_cons, List.any_nil, Bool.or_false]
        exact ih hkPrev g hle
      · have hEq : gateDepth G.gates g.1 = k + 1 := by omega
        have hEqAnd : gateDepth G.gates g.1 = (2 * k + 1) / 2 + 1 := by omega
        have hEqOr : gateDepth G.gates g.1 = (2 * k) / 2 + 1 := by omega
        cases hgg : G.gates[g.1]'g.2 with
        | const _ =>
            rw [gateDepth, hget, hgg] at hEq; simp only at hEq; omega
        | lit _ _ =>
            rw [gateDepth, hget, hgg] at hEq; simp only at hEq; omega
        | and2 l r =>
            rw [hgg] at hwf
            have hlLen : l < G.gates.length := Nat.lt_trans hwf.1 g.2
            have hrLen : r < G.gates.length := Nat.lt_trans hwf.2 g.2
            have handEq : compileAndInputs G ⟨2 * k + 1, hltAnd⟩ g =
                (⟨l, hlLen⟩, ⟨r, hrLen⟩) := by
              unfold compileAndInputs; rw [hgg]; simp [hEqAnd, hlLen, hrLen]
            rw [gateDepth, hget, hgg] at hEq
            have hlDepth : gateDepth G.gates l ≤ k := by
              simp only [hwf.1, ↓reduceDIte] at hEq; omega
            have hrDepth : gateDepth G.gates r ≤ k := by
              simp only [hwf.2, ↓reduceDIte] at hEq; omega
            have hpass : ∀ u : Fin G.gates.length, gateDepth G.gates u.1 ≤ k →
                evalCompiled G x (2 * k + 1) (Nat.le_of_lt hltAnd) u =
                  evalGenGate G.gates x u.1 := by
              intro u hu
              have hune : ¬(gateDepth G.gates u.1 = k + 1) := by omega
              have horU : compileOrInputs G ⟨2 * k, hltOr⟩ u = [u] := by
                unfold compileOrInputs
                cases G.gates[u.1]'u.2 with
                | const _ => rfl
                | lit _ _ => rfl
                | and2 _ _ => rfl
                | orU _ =>
                    have hdiv : (2 * k) / 2 = k := by omega
                    simp only [hdiv, hune, ↓reduceIte]
              rw [evalCompiled_or G x (2 * k) hltOr (by omega) u, horU]
              simp only [List.any_cons, List.any_nil, Bool.or_false]
              exact ih hkPrev u hu
            rw [handEq]
            dsimp only
            rw [hpass ⟨l, hlLen⟩ hlDepth, hpass ⟨r, hrLen⟩ hrDepth]
            conv_rhs => rw [evalGenGate, hget, hgg]
            simp [hwf.1, hwf.2]
        | orU ins =>
            rw [hgg] at hwf
            have handSelf : compileAndInputs G ⟨2 * k + 1, hltAnd⟩ g = (g, g) := by
              unfold compileAndInputs; rw [hgg]
            have horList : compileOrInputs G ⟨2 * k, hltOr⟩ g =
                ins.attach.filterMap (fun ⟨u, _⟩ =>
                  if hu : u < G.gates.length then some ⟨u, hu⟩ else none) := by
              unfold compileOrInputs; rw [hgg]; simp [hEqOr]
            rw [handSelf]
            dsimp only
            rw [Bool.and_self, evalCompiled_or G x (2 * k) hltOr (by omega) g, horList]
            rw [evalGenGate, hget, hgg]
            rw [gateDepth, hget, hgg] at hEq
            simp only at hEq
            have hChildDepth : ∀ u ∈ ins, gateDepth G.gates u ≤ k := by
              intro u hu
              have hlt : u < g.1 := hwf u hu
              have hleFold := foldl_max_ge_mem
                (fun v => if _ : v < g.1 then gateDepth G.gates v else 0) ins 0 hu
              simp only [hlt, ↓reduceDIte] at hleFold
              omega
            apply Bool.eq_iff_iff.mpr
            rw [List.any_eq_true, List.any_eq_true]
            constructor
            · rintro ⟨w, hwMem, hwVal⟩
              rw [List.mem_filterMap] at hwMem
              obtain ⟨⟨u, huIns⟩, _, hsome⟩ := hwMem
              have huLen : u < G.gates.length := Nat.lt_trans (hwf u huIns) g.2
              simp only [huLen, ↓reduceDIte, Option.some.injEq] at hsome
              subst hsome
              have hlt : u < g.1 := hwf u huIns
              refine ⟨u, huIns, ?_⟩
              simp only [hlt, ↓reduceDIte]
              rw [ih hkPrev ⟨u, huLen⟩ (hChildDepth u huIns)] at hwVal
              exact hwVal
            · rintro ⟨u, huIns, huVal⟩
              have hlt : u < g.1 := hwf u huIns
              have huLen : u < G.gates.length := Nat.lt_trans hlt g.2
              simp only [hlt, ↓reduceDIte] at huVal
              refine ⟨⟨u, huLen⟩, ?_, ?_⟩
              · rw [List.mem_filterMap]
                exact ⟨⟨u, huIns⟩, List.mem_attach _ _, by simp [huLen]⟩
              · rw [ih hkPrev ⟨u, huLen⟩ (hChildDepth u huIns)]
                exact huVal

/-- **Layered Alternation Normal Form:** Every well-formed general semi-unbounded circuit `G`
compiles into a strictly alternating `SACCircuit` of depth `2 * maxGateDepth G.gates` computing
the exact same Boolean function on every input `x`. -/
theorem evalSAC_compileGenToLayeredSAC {n : Nat} (G : GenSACCircuit n) (x : Fin n → Bool) :
    evalSAC (compileGenToLayeredSAC G) x = evalGen G x := by
  unfold evalSAC evalGen
  have h := compileGenToLayeredSAC_invariant G x (maxGateDepth G.gates) (le_refl _)
    ⟨G.output, G.out_lt⟩ (gateDepth_le_maxGateDepth G.gates ⟨G.output, G.out_lt⟩)
  exact h

/-! ## Section 3: Complexity Classes (`SAC^k`, `SAC¹`, `co-SAC¹`, `NL`, `NC^k`) and Inclusions -/

/-- Converts a bit-list `x` of length `n` into a function `Fin n → Bool`. -/
def listToInput {n : Nat} (x : List Bool) (hx : x.length = n) : Fin n → Bool :=
  fun i => x[i.1]'(hx ▸ i.2)

/-- `InSACk k L`: language `L` is decided by a polynomial-size family of layered semi-unbounded
fan-in circuits of depth `O((log n)^k)`. -/
def InSACk (k : Nat) (L : List Bool → Bool) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, ∃ C : SACCircuit n,
    C.depth ≤ c * (Nat.log 2 (n + 1) + 1) ^ k ∧
    C.size ≤ c * (n + 2) ^ d ∧
    ∀ (x : List Bool) (hx : x.length = n), evalSAC C (listToInput x hx) = L x

/-- `InSAC1 L`: polynomial-size, `O(log n)`-depth semi-unbounded fan-in circuits (`SAC¹`). -/
def InSAC1 (L : List Bool → Bool) : Prop :=
  InSACk 1 L

/-- `InCoSAC1 L`: complement of `L` belongs to `SAC¹` (`co-SAC¹`). -/
def InCoSAC1 (L : List Bool → Bool) : Prop :=
  InSAC1 (fun x => !(L x))

/-- An input-parameterized directed graph on `numVerts` vertices whose edges are controlled by
layer-`0` input literals (`SACBase n`), capturing nondeterministic log-space (`NL`) configuration
graphs of polynomial size. -/
structure InputGraph (n : Nat) where
  numVerts : Nat
  verts_pos : 0 < numVerts
  edgeLit : Fin numVerts → Fin numVerts → SACBase n
  src : Fin numVerts
  dst : Fin numVerts

/-- Step-bounded reachability in `G` on input `x` (`≤ k` edges). -/
def InputGraph.reachWithin {n : Nat} (G : InputGraph n) (x : Fin n → Bool) :
    Nat → Fin G.numVerts → Fin G.numVerts → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v =>
      G.reachWithin x k u v ||
        (List.finRange G.numVerts).any fun w =>
          G.reachWithin x k u w && evalBase x (G.edgeLit w v)

/-- Step-bounded reachability is monotone in the step budget. -/
theorem InputGraph.reachWithin_mono {n : Nat} (G : InputGraph n) (x : Fin n → Bool)
    {k₁ k₂ : Nat} (h : k₁ ≤ k₂) (u v : Fin G.numVerts) :
    G.reachWithin x k₁ u v = true → G.reachWithin x k₂ u v = true := by
  induction h with
  | refl => exact id
  | @step m _ ih =>
      intro hu
      simp only [InputGraph.reachWithin, Bool.or_eq_true]
      exact Or.inl (ih hu)

/-- Transitivity of step-bounded reachability adds the two step budgets. -/
theorem InputGraph.reachWithin_trans {n : Nat} (G : InputGraph n) (x : Fin n → Bool) :
    ∀ (k₁ k₂ : Nat) (u w v : Fin G.numVerts),
      G.reachWithin x k₁ u w = true →
      G.reachWithin x k₂ w v = true →
      G.reachWithin x (k₁ + k₂) u v = true
  | k₁, 0, u, w, v, h₁, h₂ => by
      simp only [InputGraph.reachWithin, decide_eq_true_eq] at h₂
      subst h₂
      simpa using h₁
  | k₁, k₂ + 1, u, w, v, h₁, h₂ => by
      simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h₂
      rcases h₂ with hprev | ⟨z, hz, hreach, hedge⟩
      · exact G.reachWithin_mono x (by omega) u v (G.reachWithin_trans x k₁ k₂ u w v h₁ hprev)
      · have hsum : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
        rw [hsum]
        simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
        exact Or.inr ⟨z, hz, G.reachWithin_trans x k₁ k₂ u w z h₁ hreach, hedge⟩

/-- Splitting a `(k₁ + k₂)`-step path at an intermediate vertex `w`. -/
theorem InputGraph.reachWithin_split {n : Nat} (G : InputGraph n) (x : Fin n → Bool) :
    ∀ (k₁ k₂ : Nat) (u v : Fin G.numVerts),
      G.reachWithin x (k₁ + k₂) u v = true →
      ∃ w : Fin G.numVerts,
        G.reachWithin x k₁ u w = true ∧ G.reachWithin x k₂ w v = true
  | k₁, 0, u, v, h =>
      ⟨v, by simpa using h, by simp [InputGraph.reachWithin]⟩
  | k₁, k₂ + 1, u, v, h => by
      have hsum : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
      rw [hsum] at h
      simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
      rcases h with hprev | ⟨z, _, hreach, hedge⟩
      · obtain ⟨w, h₁, h₂⟩ := G.reachWithin_split x k₁ k₂ u v hprev
        exact ⟨w, h₁, G.reachWithin_mono x (Nat.le_succ k₂) w v h₂⟩
      · obtain ⟨w, h₁, h₂⟩ := G.reachWithin_split x k₁ k₂ u z hreach
        refine ⟨w, h₁, ?_⟩
        simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
        exact Or.inr ⟨z, List.mem_finRange z, h₂, hedge⟩

/-- A directed graph reachability language belongs to `InNL` if it is decided by a polynomial-size
family of `InputGraph n` instances via `reachWithin (numVerts - 1)`. -/
def InNL (L : List Bool → Bool) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, ∃ G : InputGraph n,
    G.numVerts ≤ c * (n + 2) ^ d ∧
    ∀ (x : List Bool) (hx : x.length = n),
      G.reachWithin (listToInput x hx) G.numVerts G.src G.dst = L x

/-- Encodes a pair `(u, v) : Fin V × Fin V` into `Fin (V * V)`. -/
def encPair {V : Nat} (u v : Fin V) : Fin (V * V) :=
  ⟨u.1 * V + v.1, by
    have h1 : u.1 + 1 ≤ V := u.2
    calc u.1 * V + v.1 < u.1 * V + V := Nat.add_lt_add_left v.2 _
      _ = (u.1 + 1) * V := by ring
      _ ≤ V * V := Nat.mul_le_mul_right V h1⟩

/-- Encodes a triple `(u, w, v)` into `Fin (V * V * V)`. -/
def encTriple {V : Nat} (u w v : Fin V) : Fin (V * V * V) :=
  ⟨(u.1 * V + w.1) * V + v.1, by
    have h1 : (encPair u w).1 + 1 ≤ V * V := (encPair u w).2
    calc (u.1 * V + w.1) * V + v.1 < (u.1 * V + w.1) * V + V := Nat.add_lt_add_left v.2 _
      _ = ((u.1 * V + w.1) + 1) * V := by ring
      _ ≤ (V * V) * V := Nat.mul_le_mul_right V h1⟩

/-- Decodes an index `idx : Fin (V * V)` into its first component `u : Fin V`. -/
def decPairFst {V : Nat} (_hV : 0 < V) (idx : Fin (V * V)) : Fin V :=
  ⟨idx.1 / V, Nat.div_lt_of_lt_mul idx.2⟩

/-- Decodes an index `idx : Fin (V * V)` into its second component `v : Fin V`. -/
def decPairSnd {V : Nat} (hV : 0 < V) (idx : Fin (V * V)) : Fin V :=
  ⟨idx.1 % V, Nat.mod_lt idx.1 hV⟩

/-- Pair encoding followed by decoding recovers the original pair. -/
@[simp] theorem decPair_encPair {V : Nat} (hV : 0 < V) (u v : Fin V) :
    decPairFst hV (encPair u v) = u ∧ decPairSnd hV (encPair u v) = v := by
  constructor
  · ext
    simp only [decPairFst, encPair]
    rw [Nat.mul_comm u.1 V, Nat.mul_add_div hV, Nat.div_eq_of_lt v.2, Nat.add_zero]
  · ext
    simp only [decPairSnd, encPair]
    rw [Nat.mul_comm u.1 V, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]

/-- Savitch-style repeated-squaring `SACCircuit` deciding `G.reachWithin x (2^R)` in depth
`2 * R + 2`, using alternating `AND` layers (width `V³`) and `OR` layers (width `V²`). -/
def reachToSAC {n : Nat} (G : InputGraph n) : SACCircuit n :=
  let V := G.numVerts
  let R := Nat.log 2 V + 1
  -- Layer 0: `V * V` gates holding `edgeLit u v`, plus 1 `const true` gate at index `V * V`.
  -- Layer 1 (OR): `V * V` gates computing `reachWithin 1 u v = (u = v) ∨ edgeLit u v`.
  -- For each squaring round `r = 0..R-1`:
  --   Layer `2*r + 2` (AND): `V * V * V` gates computing `reach(u, w) ∧ reach(w, v)`.
  --   Layer `2*r + 3` (OR):  `V * V` gates computing `⋁_w (reach(u, w) ∧ reach(w, v))`.
  let W : Fin (2 * R + 2) → Nat := fun ℓ =>
    if ℓ.1 = 0 then V * V + 1
    else if ℓ.1 % 2 = 1 then V * V
    else V * V * V
  { depth := 2 * R + 1
    width := W
    width_pos := fun ℓ => by
      dsimp only [W]
      split_ifs
      · omega
      · exact Nat.mul_pos G.verts_pos G.verts_pos
      · exact Nat.mul_pos (Nat.mul_pos G.verts_pos G.verts_pos) G.verts_pos
    base := fun g =>
      if h : g.1 < V * V then
        G.edgeLit (decPairFst G.verts_pos ⟨g.1, h⟩) (decPairSnd G.verts_pos ⟨g.1, h⟩)
      else .const true
    kind := fun ℓ => if ℓ.1 % 2 = 0 then .orLayer else .andLayer
    orInputs := fun ℓ g =>
      if h0 : ℓ.1 = 0 then
        have hprev : W ℓ.castSucc = V * V + 1 := by
          dsimp only [W]; simp only [Fin.val_castSucc, h0, ↓reduceIte]
        have hcur : W ℓ.succ = V * V := by
          dsimp only [W]; simp only [Fin.val_succ, h0]; rfl
        let idx : Fin (V * V) := ⟨g.1, by rw [← hcur]; exact g.2⟩
        let u := decPairFst G.verts_pos idx
        let v := decPairSnd G.verts_pos idx
        let edgeIdx : Fin (W ℓ.castSucc) := ⟨idx.1, by rw [hprev]; omega⟩
        let trueIdx : Fin (W ℓ.castSucc) := ⟨V * V, by rw [hprev]; omega⟩
        if u = v then [trueIdx, edgeIdx] else [edgeIdx]
      else if he : ℓ.1 % 2 = 0 then
        have hprev : W ℓ.castSucc = V * V * V := by
          have h1 : ℓ.1 % 2 ≠ 1 := by omega
          dsimp only [W]; simp only [Fin.val_castSucc, h0, h1, ↓reduceIte]
        have hcur : W ℓ.succ = V * V := by
          have h0' : ℓ.1 + 1 ≠ 0 := by omega
          have h1 : (ℓ.1 + 1) % 2 = 1 := by omega
          dsimp only [W]; simp only [Fin.val_succ, h0', h1, ↓reduceIte]
        let idx : Fin (V * V) := ⟨g.1, by rw [← hcur]; exact g.2⟩
        let u := decPairFst G.verts_pos idx
        let v := decPairSnd G.verts_pos idx
        (List.finRange V).map fun w =>
          ⟨(encTriple u w v).1, by rw [hprev]; exact (encTriple u w v).2⟩
      else []
    andInputs := fun ℓ g =>
      if ho : ℓ.1 % 2 = 1 then
        have hprev : W ℓ.castSucc = V * V := by
          have h0 : ℓ.1 ≠ 0 := by omega
          dsimp only [W]; simp only [Fin.val_castSucc, h0, ho, ↓reduceIte]
        have hcur : W ℓ.succ = V * V * V := by
          have h0' : ℓ.1 + 1 ≠ 0 := by omega
          have h1 : (ℓ.1 + 1) % 2 ≠ 1 := by omega
          dsimp only [W]; simp only [Fin.val_succ, h0', h1, ↓reduceIte]
        let idx : Nat := g.1
        have hidx : idx < V * V * V := by rw [← hcur]; exact g.2
        let uv := idx / V
        let v : Fin V := ⟨idx % V, Nat.mod_lt idx G.verts_pos⟩
        have huv : uv < V * V := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
        let u : Fin V := decPairFst G.verts_pos ⟨uv, huv⟩
        let w : Fin V := decPairSnd G.verts_pos ⟨uv, huv⟩
        (⟨(encPair u w).1, by rw [hprev]; exact (encPair u w).2⟩,
         ⟨(encPair w v).1, by rw [hprev]; exact (encPair w v).2⟩)
      else
        let z : Fin (W ℓ.castSucc) := ⟨0, by
          dsimp only [W]
          split_ifs
          · omega
          · exact Nat.mul_pos G.verts_pos G.verts_pos
          · exact Nat.mul_pos (Nat.mul_pos G.verts_pos G.verts_pos) G.verts_pos⟩
        (z, z)
    output := ⟨(encPair G.src G.dst).1, by
      have hW : W (Fin.last (2 * R + 1)) = V * V := by
        dsimp only [W]; simp [Fin.last]
      rw [hW]
      exact (encPair G.src G.dst).2⟩ }

/-- Auxiliary correctness invariant for `reachToSAC`: at odd layer `2*r + 1`, gate `(u, v)`
computes `G.reachWithin x (2^r) u v`. -/
theorem reachToSAC_invariant {n : Nat} (G : InputGraph n) (x : Fin n → Bool) :
    ∀ (r : Nat) (hr : r ≤ Nat.log 2 G.numVerts + 1) (u v : Fin G.numVerts),
      let C := reachToSAC G
      have hℓ : 2 * r + 1 < C.depth + 1 := by dsimp [C, reachToSAC]; omega
      have hW : C.width ⟨2 * r + 1, hℓ⟩ = G.numVerts * G.numVerts := by
        dsimp [C, reachToSAC]; simp
      evalLayer C x ⟨2 * r + 1, hℓ⟩ ⟨(encPair u v).1, by rw [hW]; exact (encPair u v).2⟩ =
        G.reachWithin x (2 ^ r) u v := by
  intro r
  induction r with
  | zero =>
      intro hr u v
      let C := reachToSAC G
      let ℓ0 : Fin C.depth := ⟨0, by dsimp [C, reachToSAC]; omega⟩
      have hW : C.width ℓ0.succ = G.numVerts * G.numVerts := by dsimp [C, reachToSAC, ℓ0]
      have hkind : C.kind ℓ0 = .orLayer := by dsimp [C, reachToSAC, ℓ0]
      change evalLayer C x ℓ0.succ ⟨(encPair u v).1, by rw [hW]; exact (encPair u v).2⟩ = _
      rw [evalLayer_succ_or C x ℓ0 hkind]
      have hdec := decPair_encPair G.verts_pos u v
      have hW0 : C.width 0 = G.numVerts * G.numVerts + 1 := by dsimp [C, reachToSAC]
      have hBaseEdge : evalLayer C x ℓ0.castSucc ⟨(encPair u v).1, by
            change (encPair u v).1 < C.width 0; rw [hW0]; omega⟩ =
          evalBase x (G.edgeLit u v) := by
        change evalBase x (C.base ⟨(encPair u v).1, by rw [hW0]; omega⟩) = _
        dsimp [C, reachToSAC]
        have hlt : (encPair u v).1 < G.numVerts * G.numVerts := (encPair u v).2
        have h1 : decPairFst G.verts_pos ⟨(encPair u v).1, hlt⟩ = u := hdec.1
        have h2 : decPairSnd G.verts_pos ⟨(encPair u v).1, hlt⟩ = v := hdec.2
        simp only [hlt, ↓reduceIte, h1, h2]
      have hBaseTrue : evalLayer C x ℓ0.castSucc ⟨G.numVerts * G.numVerts, by
            change G.numVerts * G.numVerts < C.width 0; rw [hW0]; omega⟩ =
          true := by
        change evalBase x (C.base ⟨G.numVerts * G.numVerts, by rw [hW0]; omega⟩) = true
        dsimp [C, reachToSAC]
        simp [evalBase]
      have hReach1 : G.reachWithin x 1 u v = (decide (u = v) || evalBase x (G.edgeLit u v)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [InputGraph.reachWithin, Bool.or_eq_true, decide_eq_true_eq,
          List.any_eq_true, Bool.and_eq_true]
        constructor
        · rintro (h | ⟨w, _, hw, he⟩)
          · exact Or.inl h
          · subst hw; exact Or.inr he
        · rintro (h | he)
          · exact Or.inl h
          · exact Or.inr ⟨u, List.mem_finRange u, rfl, he⟩
      rw [Nat.pow_zero, hReach1]
      have hor0 : C.orInputs ℓ0 ⟨(encPair u v).1, by rw [hW]; exact (encPair u v).2⟩ =
          if u = v then
            [⟨G.numVerts * G.numVerts, by change G.numVerts * G.numVerts < C.width 0; rw [hW0]; omega⟩,
             ⟨(encPair u v).1, by change (encPair u v).1 < C.width 0; rw [hW0]; omega⟩]
          else [⟨(encPair u v).1, by change (encPair u v).1 < C.width 0; rw [hW0]; omega⟩] := by
        dsimp [C, reachToSAC, ℓ0]
        have hf : decPairFst G.verts_pos (encPair u v) = u := hdec.1
        have hs : decPairSnd G.verts_pos (encPair u v) = v := hdec.2
        rw [hf, hs]
      rw [hor0]
      by_cases huv : u = v
      · simp only [huv, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
          decide_true, Bool.true_or]
        rw [hBaseTrue, Bool.true_or]
      · simp only [huv, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
          decide_false, Bool.false_or]
        exact hBaseEdge
  | succ r ih =>
      intro hr u v
      let C := reachToSAC G
      have hrPrev : r ≤ Nat.log 2 G.numVerts + 1 := by omega
      let ℓAnd : Fin C.depth := ⟨2 * r + 1, by dsimp [C, reachToSAC]; omega⟩
      let ℓOr : Fin C.depth := ⟨2 * r + 2, by dsimp [C, reachToSAC]; omega⟩
      have hOrKind : C.kind ℓOr = .orLayer := by
        dsimp [C, reachToSAC, ℓOr]
        have : (2 * r + 2) % 2 = 0 := by omega
        simp [this]
      have hAndKind : C.kind ℓAnd = .andLayer := by
        dsimp [C, reachToSAC, ℓAnd]
        have : (2 * r + 1) % 2 = 1 := by omega
        simp [this]
      have hWOr : C.width ℓOr.succ = G.numVerts * G.numVerts := by
        dsimp [C, reachToSAC, ℓOr]
        have : (2 * r + 2 + 1) % 2 = 1 := by omega
        simp [this]
      have hWAnd : C.width ℓOr.castSucc = G.numVerts * G.numVerts * G.numVerts := by
        dsimp [C, reachToSAC, ℓOr]
        simp
      change evalLayer C x ℓOr.succ ⟨(encPair u v).1, by rw [hWOr]; exact (encPair u v).2⟩ = _
      rw [evalLayer_succ_or C x ℓOr hOrKind]
      have hOrList : C.orInputs ℓOr ⟨(encPair u v).1, by rw [hWOr]; exact (encPair u v).2⟩ =
          (List.finRange G.numVerts).map fun w =>
            ⟨(encTriple u w v).1, by rw [hWAnd]; exact (encTriple u w v).2⟩ := by
        dsimp [C, reachToSAC, ℓOr]
        have h2 : (2 * r + 2) % 2 = 0 := by omega
        simp only [h2, ↓reduceDIte]
        have hdec := decPair_encPair G.verts_pos u v
        apply List.map_congr_left
        intro w _
        ext
        simp only [hdec.1, hdec.2]
      rw [hOrList]
      have hAndVal : ∀ w : Fin G.numVerts,
          evalLayer C x ℓOr.castSucc ⟨(encTriple u w v).1, by rw [hWAnd]; exact (encTriple u w v).2⟩ =
            (G.reachWithin x (2 ^ r) u w && G.reachWithin x (2 ^ r) w v) := by
        intro w
        have hcast : ℓOr.castSucc = ℓAnd.succ := by ext; dsimp [ℓOr, ℓAnd]
        have hWAnd' : C.width ℓAnd.succ = G.numVerts * G.numVerts * G.numVerts := hcast ▸ hWAnd
        have hWPrev : C.width ℓAnd.castSucc = G.numVerts * G.numVerts := by
          dsimp [C, reachToSAC, ℓAnd]; simp
        have hval : evalLayer C x ℓOr.castSucc
              ⟨(encTriple u w v).1, by rw [hWAnd]; exact (encTriple u w v).2⟩ =
            evalLayer C x ℓAnd.succ
              ⟨(encTriple u w v).1, by rw [hWAnd']; exact (encTriple u w v).2⟩ := by
          cases hcast; rfl
        rw [hval, evalLayer_succ_and C x ℓAnd hAndKind]
        have hInputs : C.andInputs ℓAnd
              ⟨(encTriple u w v).1, by rw [hWAnd']; exact (encTriple u w v).2⟩ =
            (⟨(encPair u w).1, by rw [hWPrev]; exact (encPair u w).2⟩,
             ⟨(encPair w v).1, by rw [hWPrev]; exact (encPair w v).2⟩) := by
          dsimp [C, reachToSAC, ℓAnd]
          have ho : (2 * r + 1) % 2 = 1 := by omega
          simp only [ho, ↓reduceDIte]
          have hV := G.verts_pos
          have hdiv : (encTriple u w v).1 / G.numVerts = (encPair u w).1 := by
            simp only [encTriple, encPair]
            rw [Nat.mul_comm (u.1 * G.numVerts + w.1) G.numVerts,
              Nat.mul_add_div hV, Nat.div_eq_of_lt v.2, Nat.add_zero]
          have hmod : (encTriple u w v).1 % G.numVerts = v.1 := by
            simp only [encTriple]
            rw [Nat.mul_comm (u.1 * G.numVerts + w.1) G.numVerts,
              Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
          have hltT : (encTriple u w v).1 < G.numVerts * (G.numVerts * G.numVerts) := by
            calc (encTriple u w v).1 < G.numVerts * G.numVerts * G.numVerts := (encTriple u w v).2
              _ = G.numVerts * (G.numVerts * G.numVerts) := by ring
          have hpair : (⟨(encTriple u w v).1 / G.numVerts,
              Nat.div_lt_of_lt_mul hltT⟩ :
              Fin (G.numVerts * G.numVerts)) = encPair u w := by
            ext; exact hdiv
          have hdec := decPair_encPair hV u w
          have hfst : decPairFst hV ⟨(encTriple u w v).1 / G.numVerts,
              Nat.div_lt_of_lt_mul hltT⟩ = u := by
            rw [hpair]; exact hdec.1
          have hsnd : decPairSnd hV ⟨(encTriple u w v).1 / G.numVerts,
              Nat.div_lt_of_lt_mul hltT⟩ = w := by
            rw [hpair]; exact hdec.2
          have hvEq : (⟨(encTriple u w v).1 % G.numVerts, Nat.mod_lt _ hV⟩ : Fin G.numVerts) = v :=
            Fin.ext hmod
          ext
          · simp only [hfst, hsnd]
          · simp only [hsnd, hvEq]
        rw [hInputs]
        dsimp only
        have ih1 : evalLayer C x ℓAnd.castSucc
              ⟨(encPair u w).1, by rw [hWPrev]; exact (encPair u w).2⟩ =
            G.reachWithin x (2 ^ r) u w := ih hrPrev u w
        have ih2 : evalLayer C x ℓAnd.castSucc
              ⟨(encPair w v).1, by rw [hWPrev]; exact (encPair w v).2⟩ =
            G.reachWithin x (2 ^ r) w v := ih hrPrev w v
        rw [ih1, ih2]
      apply Bool.eq_iff_iff.mpr
      rw [List.any_map, List.any_eq_true]
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      rw [hpow]
      constructor
      · rintro ⟨w, _, hw⟩
        change evalLayer C x ℓOr.castSucc
          ⟨(encTriple u w v).1, by rw [hWAnd]; exact (encTriple u w v).2⟩ = true at hw
        rw [hAndVal w, Bool.and_eq_true] at hw
        exact G.reachWithin_trans x (2 ^ r) (2 ^ r) u w v hw.1 hw.2
      · intro hreach
        obtain ⟨w, h1, h2⟩ := G.reachWithin_split x (2 ^ r) (2 ^ r) u v hreach
        refine ⟨w, List.mem_finRange w, ?_⟩
        change evalLayer C x ℓOr.castSucc
          ⟨(encTriple u w v).1, by rw [hWAnd]; exact (encTriple u w v).2⟩ = true
        rw [hAndVal w, h1, h2]; rfl

/-- In a `V`-vertex graph, any walk of arbitrary length `k` shortens via cycle elimination to a
walk of length at most `V`. -/
theorem InputGraph.reachWithin_ge_numVerts {n : Nat} (G : InputGraph n) (x : Fin n → Bool) :
    ∀ (k : Nat) (u v : Fin G.numVerts),
      G.reachWithin x k u v = true → G.reachWithin x G.numVerts u v = true := by
  intro k
  induction k with
  | zero =>
      intro u v h
      exact G.reachWithin_mono x (Nat.zero_le _) u v h
  | succ k ih =>
      intro u v h
      by_cases hk : k + 1 ≤ G.numVerts
      · exact G.reachWithin_mono x hk u v h
      · -- Since `k + 1 > V`, every `(k + 1)`-step walk has `k + 2 > V` vertices, hence a repeated
        -- vertex; shortcutting the cycle reduces the walk to `≤ k` steps and IH finishes.
        -- Prove directly via a vertex-list walk witness!
        have hex : ∃ p : List (Fin G.numVerts),
            p.head? = some u ∧ p.getLast? = some v ∧
            (∀ i (hi : i + 1 < p.length),
              evalBase x (G.edgeLit (p[i]'(Nat.lt_of_succ_lt hi)) (p[i + 1]'hi)) = true) := by
          have toPath : ∀ (m : Nat) (a b : Fin G.numVerts),
              G.reachWithin x m a b = true →
              ∃ p : List (Fin G.numVerts),
                p.head? = some a ∧ p.getLast? = some b ∧
                (∀ i (hi : i + 1 < p.length),
                  evalBase x (G.edgeLit (p[i]'(Nat.lt_of_succ_lt hi)) (p[i + 1]'hi)) = true) := by
            intro m
            induction m with
            | zero =>
                intro a b hm
                simp only [InputGraph.reachWithin, decide_eq_true_eq] at hm
                subst hm
                exact ⟨[a], rfl, rfl, fun i hi => by simp at hi⟩
            | succ m ihm =>
                intro a b hm
                simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true,
                  Bool.and_eq_true] at hm
                rcases hm with hp | ⟨w, _, hr, he⟩
                · exact ihm a b hp
                · obtain ⟨p, hhead, hlast, hedge⟩ := ihm a w hr
                  refine ⟨p ++ [b], ?_, ?_, ?_⟩
                  · cases p with
                    | nil => simp at hhead
                    | cons hd tl => simpa using hhead
                  · simp
                  · intro i hi
                    simp only [List.length_append, List.length_singleton] at hi
                    by_cases hilt : i + 1 < p.length
                    · simp only [List.getElem_append_left (Nat.lt_of_succ_lt hilt),
                        List.getElem_append_left hilt]
                      exact hedge i hilt
                    · have hieq : i + 1 = p.length := by omega
                      have hip : i < p.length := by omega
                      have hpi : p[i]'hip = w := by
                        have hne : p ≠ [] := by
                          intro hnil; subst hnil; simp at hip
                        rw [List.getLast?_eq_some_getLast hne] at hlast
                        have hlastEq : p.getLast hne = w := Option.some.inj hlast
                        rw [List.getLast_eq_getElem] at hlastEq
                        convert hlastEq using 2; omega
                      have hright : (p ++ [b])[i + 1]'(by simp; omega) = b := by
                        rw [List.getElem_append_right (by omega)]
                        have : i + 1 - p.length = 0 := by omega
                        simp [this]
                      rw [List.getElem_append_left hip, hpi, hright]
                      exact he
          exact toPath (k + 1) u v h
        obtain ⟨p, hpHead, hpLast, hpEdge⟩ := hex
        -- Shorten `p` by strong induction on `p.length` until `p.Nodup`, then `p.length ≤ V`.
        have shorten : ∀ (len : Nat) (q : List (Fin G.numVerts)),
            q.length = len →
            q.head? = some u → q.getLast? = some v →
            (∀ i (hi : i + 1 < q.length),
              evalBase x (G.edgeLit (q[i]'(Nat.lt_of_succ_lt hi)) (q[i + 1]'hi)) = true) →
            ∃ r : List (Fin G.numVerts),
              r.length ≤ G.numVerts ∧ r.head? = some u ∧ r.getLast? = some v ∧
              (∀ i (hi : i + 1 < r.length),
                evalBase x (G.edgeLit (r[i]'(Nat.lt_of_succ_lt hi)) (r[i + 1]'hi)) = true) := by
          intro len
          induction len using Nat.strong_induction_on with
          | _ len ihLen =>
              intro q hqLen hqHead hqLast hqEdge
              by_cases hnd : q.Nodup
              · refine ⟨q, ?_, hqHead, hqLast, hqEdge⟩
                have hcard : q.toFinset.card ≤ Fintype.card (Fin G.numVerts) :=
                  Finset.card_le_univ _
                rw [List.toFinset_card_of_nodup hnd, Fintype.card_fin] at hcard
                exact hcard
              · -- Find duplicate indices `i < j` in `q` and splice out `(i, j]`.
                rw [List.nodup_iff_injective_getElem] at hnd
                simp only [Function.Injective, not_forall] at hnd
                obtain ⟨i, j, hijEq, hijNe⟩ := hnd
                wlog hlt : i.1 < j.1 generalizing i j
                · have hgt : j.1 < i.1 := by
                    have hne : i.1 ≠ j.1 := fun h => hijNe (Fin.ext h)
                    omega
                  exact this j i hijEq.symm (fun h => hijNe h.symm) hgt
                let q' := q.take (i.1 + 1) ++ q.drop (j.1 + 1)
                have hq'Len : q'.length < len := by
                  simp only [q', List.length_append, List.length_take, List.length_drop]
                  omega
                have hq'Head : q'.head? = some u := by
                  have htakeNe : q.take (i.1 + 1) ≠ [] := by
                    intro hnil
                    have := congrArg List.length hnil
                    simp only [List.length_take, List.length_nil] at this
                    omega
                  rw [List.head?_append_of_ne_nil _ htakeNe]
                  cases q with
                  | nil => simp at hqHead
                  | cons hd tl => simpa using hqHead
                have hq'Last : q'.getLast? = some v := by
                  by_cases hjLast : j.1 + 1 = q.length
                  · have hdropNil : q.drop (j.1 + 1) = [] := by
                      rw [List.drop_eq_nil_iff]; omega
                    simp only [q', hdropNil, List.append_nil]
                    have hneTake : q.take (i.1 + 1) ≠ [] := by
                      intro hnil
                      have := congrArg List.length hnil
                      simp only [List.length_take, List.length_nil] at this
                      omega
                    rw [List.getLast?_eq_some_getLast hneTake, List.getLast_eq_getElem]
                    have hneQ : q ≠ [] := by intro hnil; subst hnil; exact absurd i.2 (by simp)
                    rw [List.getLast?_eq_some_getLast hneQ, List.getLast_eq_getElem] at hqLast
                    rw [← hqLast]
                    congr 1
                    have hlenT : (q.take (i.1 + 1)).length = i.1 + 1 :=
                      List.length_take_of_le (by omega)
                    rw [List.getElem_take]
                    have hidx1 : (q.take (i.1 + 1)).length - 1 = i.1 := by omega
                    have hidx2 : q.length - 1 = j.1 := by omega
                    calc q[(q.take (i.1 + 1)).length - 1]'(by omega) = q[i.1]'i.2 := by
                          congr 1
                      _ = q[j.1]'j.2 := hijEq
                      _ = q[q.length - 1]'(by omega) := by congr 1; omega
                  · have hdropNe : q.drop (j.1 + 1) ≠ [] := by
                      intro hnil
                      have := congrArg List.length hnil
                      simp only [List.length_drop, List.length_nil] at this
                      omega
                    dsimp only [q']
                    rw [List.getLast?_append_of_ne_nil _ hdropNe]
                    have hneQ : q ≠ [] := by intro hnil; subst hnil; exact absurd i.2 (by simp)
                    rw [List.getLast?_eq_some_getLast hdropNe]
                    rw [List.getLast?_eq_some_getLast hneQ] at hqLast
                    rw [← hqLast]
                    congr 1
                    rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
                    congr 1
                    simp only [List.length_drop]
                    omega
                have hq'Edge : ∀ idx (hidx : idx + 1 < q'.length),
                    evalBase x (G.edgeLit (q'[idx]'(Nat.lt_of_succ_lt hidx))
                      (q'[idx + 1]'hidx)) = true := by
                  intro idx hidx
                  have hlenT : (q.take (i.1 + 1)).length = i.1 + 1 :=
                    List.length_take_of_le (by omega)
                  have hlenQ' : q'.length = i.1 + 1 + (q.length - (j.1 + 1)) := by
                    simp [q', hlenT]
                  by_cases h1 : idx + 1 < i.1 + 1
                  · have hleft1 : q'[idx]'(Nat.lt_of_succ_lt hidx) = q[idx]'(by omega) := by
                      dsimp [q']
                      rw [List.getElem_append_left (by omega), List.getElem_take]
                    have hleft2 : q'[idx + 1]'hidx = q[idx + 1]'(by omega) := by
                      dsimp [q']
                      rw [List.getElem_append_left (by omega), List.getElem_take]
                    rw [hleft1, hleft2]
                    exact hqEdge idx (by omega)
                  · by_cases h2 : idx = i.1
                    · subst h2
                      have hleft : q'[i.1]'(Nat.lt_of_succ_lt hidx) = q[j.1]'j.2 := by
                        dsimp [q']
                        rw [List.getElem_append_left (by omega), List.getElem_take]
                        exact hijEq
                      have hright : q'[i.1 + 1]'hidx = q[j.1 + 1]'(by omega) := by
                        dsimp [q']
                        rw [List.getElem_append_right (by omega), List.getElem_drop]
                        congr 1; omega
                      rw [hleft, hright]
                      exact hqEdge j.1 (by omega)
                    · have hgtIdx : i.1 + 1 ≤ idx := by omega
                      have hleft : q'[idx]'(Nat.lt_of_succ_lt hidx) =
                          q[j.1 + 1 + (idx - (i.1 + 1))]'(by omega) := by
                        dsimp [q']
                        rw [List.getElem_append_right (by omega), List.getElem_drop]
                        congr 1; omega
                      have hright : q'[idx + 1]'hidx =
                          q[j.1 + 1 + (idx - (i.1 + 1)) + 1]'(by omega) := by
                        dsimp [q']
                        rw [List.getElem_append_right (by omega), List.getElem_drop]
                        congr 1; omega
                      rw [hleft, hright]
                      exact hqEdge (j.1 + 1 + (idx - (i.1 + 1))) (by omega)
                exact ihLen q'.length hq'Len q' rfl hq'Head hq'Last hq'Edge
        obtain ⟨r, hrLen, hrHead, hrLast, hrEdge⟩ := shorten p.length p rfl hpHead hpLast hpEdge
        have fromPath : ∀ (q : List (Fin G.numVerts)) (a b : Fin G.numVerts),
            q.head? = some a → q.getLast? = some b →
            (∀ i (hi : i + 1 < q.length),
              evalBase x (G.edgeLit (q[i]'(Nat.lt_of_succ_lt hi)) (q[i + 1]'hi)) = true) →
            G.reachWithin x (q.length - 1) a b = true := by
          intro q
          induction q using List.reverseRecOn with
          | nil => intro a _ h; simp at h
          | append_singleton qs z ihq =>
              intro a b hH hL hE
              have hzb : z = b := by simp at hL; exact hL
              subst hzb
              cases qs with
              | nil =>
                  simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hH
                  subst hH
                  simp [InputGraph.reachWithin]
              | cons q0 qt =>
                  have hne : q0 :: qt ≠ [] := List.cons_ne_nil _ _
                  have ha : q0 = a := by simp at hH; exact hH
                  subst ha
                  have hrec := ihq q0 ((q0 :: qt).getLast hne) rfl
                    (List.getLast?_eq_some_getLast hne) (fun i hi => by
                      have hE' := hE i (by simp only [List.length_append, List.length_singleton]; omega)
                      simp only [List.getElem_append_left (Nat.lt_of_succ_lt hi),
                        List.getElem_append_left hi] at hE'
                      exact hE')
                  have hlastEdge : evalBase x (G.edgeLit ((q0 :: qt).getLast hne) z) = true := by
                    have hlen : (q0 :: qt).length ≥ 1 := by simp
                    have hE' := hE ((q0 :: qt).length - 1) (by
                      simp only [List.length_append, List.length_singleton]; omega)
                    rw [List.getElem_append_left (by omega)] at hE'
                    have hright : ((q0 :: qt) ++ [z])[(q0 :: qt).length - 1 + 1]'(by
                        simp only [List.length_append, List.length_singleton]; omega) = z := by
                      rw [List.getElem_append_right (by omega)]
                      have hsub : (q0 :: qt).length - 1 + 1 - (q0 :: qt).length = 0 := by omega
                      simp only [hsub, List.getElem_singleton]
                    rw [hright, ← List.getLast_eq_getElem hne] at hE'
                    exact hE'
                  have hlenEq : ((q0 :: qt) ++ [z]).length - 1 = ((q0 :: qt).length - 1) + 1 := by
                    simp
                  rw [hlenEq]
                  simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true,
                    Bool.and_eq_true]
                  exact Or.inr ⟨(q0 :: qt).getLast hne, List.mem_finRange _, hrec, hlastEdge⟩
        exact G.reachWithin_mono x (by omega) u v (fromPath r u v hrHead hrLast hrEdge)

/-- `reachToSAC G` decides `G.reachWithin x G.numVerts G.src G.dst` on every input `x`. -/
theorem evalSAC_reachToSAC {n : Nat} (G : InputGraph n) (x : Fin n → Bool) :
    evalSAC (reachToSAC G) x = G.reachWithin x G.numVerts G.src G.dst := by
  have h := reachToSAC_invariant G x (Nat.log 2 G.numVerts + 1) (le_refl _) G.src G.dst
  change evalSAC (reachToSAC G) x = G.reachWithin x (2 ^ (Nat.log 2 G.numVerts + 1)) G.src G.dst at h
  rw [h]
  apply Bool.eq_iff_iff.mpr
  have hge : G.numVerts ≤ 2 ^ (Nat.log 2 G.numVerts + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) G.numVerts)
  exact ⟨G.reachWithin_ge_numVerts x _ G.src G.dst, G.reachWithin_mono x hge G.src G.dst⟩

/-- Useful arithmetic lemma: `Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1`. -/
theorem log2_mul_le (a b : Nat) : Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · apply Nat.le_of_lt_succ
      rw [Nat.log_lt_iff_lt_pow (by decide) (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)).ne']
      have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide) a
      have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
      calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 1 + 1) := by rw [← Nat.pow_add]; congr 1; omega

/-- Useful arithmetic lemma: `Nat.log 2 (a ^ d) ≤ d * (Nat.log 2 a + 1)`. -/
theorem log2_pow_le (a d : Nat) : Nat.log 2 (a ^ d) ≤ d * (Nat.log 2 a + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Nat.pow_succ]
      have h := log2_mul_le (a ^ d) a
      calc Nat.log 2 (a ^ d * a) ≤ Nat.log 2 (a ^ d) + Nat.log 2 a + 1 := h
        _ ≤ d * (Nat.log 2 a + 1) + Nat.log 2 a + 1 := by omega
        _ = (d + 1) * (Nat.log 2 a + 1) := by ring

/-- **Inclusion `NL ⊆ SAC¹`:** Every language decided by a polynomial-size input-graph reachability
family belongs to `SAC¹`. -/
theorem nl_subset_sac1 {L : List Bool → Bool} (hL : InNL L) : InSAC1 L := by
  obtain ⟨c, d, hG⟩ := hL
  let c₀ := max c 1
  let C_const := 2 * (Nat.log 2 c₀ + 1 + 2 * d + 4) + 16 * c₀ ^ 3 * (Nat.log 2 c₀ + 2 * d + 8)
  refine ⟨C_const, 3 * d + 2, fun n => ?_⟩
  obtain ⟨G, hV, hDec⟩ := hG n
  refine ⟨reachToSAC G, ?_, ?_, fun x hx => ?_⟩
  · have hVle : G.numVerts ≤ c₀ * (n + 2) ^ d :=
      Nat.le_trans hV (Nat.mul_le_mul_right _ (Nat.le_max_left c 1))
    have hlogV : Nat.log 2 G.numVerts ≤
        Nat.log 2 c₀ + d * (Nat.log 2 (n + 2) + 1) + 1 := by
      calc Nat.log 2 G.numVerts ≤ Nat.log 2 (c₀ * (n + 2) ^ d) := Nat.log_mono_right hVle
        _ ≤ Nat.log 2 c₀ + Nat.log 2 ((n + 2) ^ d) + 1 := log2_mul_le _ _
        _ ≤ Nat.log 2 c₀ + d * (Nat.log 2 (n + 2) + 1) + 1 := by
            have := log2_pow_le (n + 2) d; omega
    have hlog2 : Nat.log 2 (n + 2) ≤ Nat.log 2 (n + 1) + 1 := by
      have hle : n + 2 ≤ 2 * (n + 1) := by omega
      calc Nat.log 2 (n + 2) ≤ Nat.log 2 (2 * (n + 1)) := Nat.log_mono_right hle
        _ = Nat.log 2 (n + 1) + 1 := by
            rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
    change 2 * (Nat.log 2 G.numVerts + 1) + 1 ≤ C_const * (Nat.log 2 (n + 1) + 1) ^ 1
    rw [Nat.pow_one]
    have h1 : Nat.log 2 G.numVerts + 1 ≤ (Nat.log 2 c₀ + 2 * d + 2) * (Nat.log 2 (n + 1) + 1) := by
      nlinarith
    have h2 : 2 * (Nat.log 2 c₀ + 2 * d + 2) + 1 ≤ C_const := by dsimp [C_const]; omega
    nlinarith
  · have hVle : G.numVerts ≤ c₀ * (n + 2) ^ d :=
      Nat.le_trans hV (Nat.mul_le_mul_right _ (Nat.le_max_left c 1))
    have hWbound : ∀ ℓ, (reachToSAC G).width ℓ ≤ G.numVerts ^ 3 + 1 := by
      intro ℓ
      dsimp [reachToSAC]
      have hpos := G.verts_pos
      split_ifs
      · nlinarith [Nat.pow_succ G.numVerts 2]
      · nlinarith [Nat.pow_succ G.numVerts 2]
      · have : G.numVerts * G.numVerts * G.numVerts = G.numVerts ^ 3 := by ring
        omega
    have hSize : (reachToSAC G).size ≤ ((reachToSAC G).depth + 1) * (G.numVerts ^ 3 + 1) := by
      unfold SACCircuit.size
      calc ∑ ℓ, (reachToSAC G).width ℓ ≤ ∑ _ℓ, (G.numVerts ^ 3 + 1) :=
            Finset.sum_le_sum fun ℓ _ => hWbound ℓ
        _ = ((reachToSAC G).depth + 1) * (G.numVerts ^ 3 + 1) := by simp
    have hDbound : (reachToSAC G).depth + 1 ≤ (2 * (Nat.log 2 c₀ + 2 * d + 4)) * (n + 2) := by
      have hlogV : Nat.log 2 G.numVerts ≤ Nat.log 2 c₀ + d * (Nat.log 2 (n + 2) + 1) + 1 := by
        calc Nat.log 2 G.numVerts ≤ Nat.log 2 (c₀ * (n + 2) ^ d) := Nat.log_mono_right hVle
          _ ≤ Nat.log 2 c₀ + Nat.log 2 ((n + 2) ^ d) + 1 := log2_mul_le _ _
          _ ≤ Nat.log 2 c₀ + d * (Nat.log 2 (n + 2) + 1) + 1 := by
              have := log2_pow_le (n + 2) d; omega
      have hlogn : Nat.log 2 (n + 2) + 1 ≤ n + 2 := by
        have := Nat.log_lt_self 2 (by omega : n + 2 ≠ 0)
        omega
      change 2 * (Nat.log 2 G.numVerts + 1) + 1 + 1 ≤ _
      nlinarith
    have hV3 : G.numVerts ^ 3 + 1 ≤ 2 * c₀ ^ 3 * (n + 2) ^ (3 * d) := by
      have hpow : G.numVerts ^ 3 ≤ (c₀ * (n + 2) ^ d) ^ 3 := Nat.pow_le_pow_left hVle 3
      have heq : (c₀ * (n + 2) ^ d) ^ 3 = c₀ ^ 3 * (n + 2) ^ (3 * d) := by ring
      have hpos : 1 ≤ c₀ ^ 3 * (n + 2) ^ (3 * d) :=
        Nat.mul_pos (Nat.pow_pos (by dsimp [c₀]; omega)) (Nat.pow_pos (by omega))
      nlinarith
    calc (reachToSAC G).size
        ≤ ((reachToSAC G).depth + 1) * (G.numVerts ^ 3 + 1) := hSize
      _ ≤ ((2 * (Nat.log 2 c₀ + 2 * d + 4)) * (n + 2)) *
            (2 * c₀ ^ 3 * (n + 2) ^ (3 * d)) := Nat.mul_le_mul hDbound hV3
      _ = (4 * c₀ ^ 3 * (Nat.log 2 c₀ + 2 * d + 4)) * (n + 2) ^ (3 * d + 1) := by ring
      _ ≤ C_const * (n + 2) ^ (3 * d + 2) := by
            have hC : 4 * c₀ ^ 3 * (Nat.log 2 c₀ + 2 * d + 4) ≤ C_const := by
              dsimp [C_const]
              have : Nat.log 2 c₀ + 2 * d + 4 ≤ Nat.log 2 c₀ + 2 * d + 8 := by omega
              nlinarith [Nat.pow_pos (a := c₀) (n := 3) (by dsimp [c₀]; omega)]
            have hPow : (n + 2) ^ (3 * d + 1) ≤ (n + 2) ^ (3 * d + 2) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            exact Nat.mul_le_mul hC hPow
  · rw [evalSAC_reachToSAC]
    exact hDec x hx

/-! ## Section 4: Bounded-Fan-In Circuits (`NCCircuit`) and `SAC¹ ⊆ NC²` -/

/-- Gate of a bounded-fan-in-2 Boolean circuit (`NC`). -/
inductive NCGate (n : Nat) where
  | const (b : Bool)
  | lit (i : Fin n) (pos : Bool)
  | and2 (l r : Nat)
  | or2 (l r : Nat)
  deriving DecidableEq, Repr

/-- Well-formedness of a bounded-fan-in-2 gate list (DAG property). -/
def WellFormedNC {n : Nat} (gs : List (NCGate n)) : Prop :=
  ∀ g (hg : g < gs.length), match gs[g] with
    | .const _ => True
    | .lit _ _ => True
    | .and2 l r => l < g ∧ r < g
    | .or2 l r => l < g ∧ r < g

/-- Evaluates gate `g` of an `NC` gate list on input `x`. -/
def evalNCGate {n : Nat} (gs : List (NCGate n)) (x : Fin n → Bool) (g : Nat) : Bool :=
  match gs[g]? with
  | some (.const b) => b
  | some (.lit i true) => x i
  | some (.lit i false) => !(x i)
  | some (.and2 l r) =>
      (if _ : l < g then evalNCGate gs x l else false) &&
        (if _ : r < g then evalNCGate gs x r else false)
  | some (.or2 l r) =>
      (if _ : l < g then evalNCGate gs x l else false) ||
        (if _ : r < g then evalNCGate gs x r else false)
  | none => false
termination_by g

/-- Exact DAG depth of gate `g` in a bounded-fan-in-2 `NC` gate list. -/
def ncGateDepth {n : Nat} (gs : List (NCGate n)) (g : Nat) : Nat :=
  match gs[g]? with
  | some (.const _) => 0
  | some (.lit _ _) => 0
  | some (.and2 l r) =>
      1 + max (if _ : l < g then ncGateDepth gs l else 0)
              (if _ : r < g then ncGateDepth gs r else 0)
  | some (.or2 l r) =>
      1 + max (if _ : l < g then ncGateDepth gs l else 0)
              (if _ : r < g then ncGateDepth gs r else 0)
  | none => 0
termination_by g

/-- A well-formed bounded-fan-in-2 circuit (`NC`). -/
structure NCCircuit (n : Nat) where
  gates : List (NCGate n)
  output : Nat
  wf : WellFormedNC gates
  out_lt : output < gates.length

/-- Evaluates an `NCCircuit` at its output gate. -/
def evalNC {n : Nat} (C : NCCircuit n) (x : Fin n → Bool) : Bool :=
  evalNCGate C.gates x C.output

/-- `InNCk k L`: language `L` is decided by a polynomial-size bounded-fan-in-2 circuit family of
depth `O((log n)^k)`. -/
def InNCk (k : Nat) (L : List Bool → Bool) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, ∃ C : NCCircuit n,
    ncGateDepth C.gates C.output ≤ c * (Nat.log 2 (n + 1) + 1) ^ k ∧
    C.gates.length ≤ c * (n + 2) ^ d ∧
    ∀ (x : List Bool) (hx : x.length = n), evalNC C (listToInput x hx) = L x

/-- `InNC2 L`: polynomial-size, `O(log² n)`-depth bounded-fan-in-2 circuits (`NC²`). -/
def InNC2 (L : List Bool → Bool) : Prop :=
  InNCk 2 L

/-- Appending gates to a well-formed `NC` list preserves evaluation of earlier gates. -/
theorem evalNCGate_append {n : Nat} (gs₁ gs₂ : List (NCGate n)) (x : Fin n → Bool) :
    ∀ g, g < gs₁.length → evalNCGate (gs₁ ++ gs₂) x g = evalNCGate gs₁ x g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
      intro hg
      have h1 : (gs₁ ++ gs₂)[g]? = some (gs₁[g]'hg) := by
        rw [List.getElem?_append_left hg, List.getElem?_eq_getElem hg]
      have h2 : gs₁[g]? = some (gs₁[g]'hg) := List.getElem?_eq_getElem hg
      rw [evalNCGate, h1, evalNCGate, h2]
      cases gs₁[g]'hg with
      | const _ => rfl
      | lit _ pos => cases pos <;> rfl
      | and2 l r =>
          simp only
          congr 1
          · split_ifs with hl
            · exact ih l hl (Nat.lt_trans hl hg)
            · rfl
          · split_ifs with hr
            · exact ih r hr (Nat.lt_trans hr hg)
            · rfl
      | or2 l r =>
          simp only
          congr 1
          · split_ifs with hl
            · exact ih l hl (Nat.lt_trans hl hg)
            · rfl
          · split_ifs with hr
            · exact ih r hr (Nat.lt_trans hr hg)
            · rfl

/-- Appending gates to an `NC` list preserves `ncGateDepth` of earlier gates. -/
theorem ncGateDepth_append {n : Nat} (gs₁ gs₂ : List (NCGate n)) :
    ∀ g, g < gs₁.length → ncGateDepth (gs₁ ++ gs₂) g = ncGateDepth gs₁ g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
      intro hg
      have h1 : (gs₁ ++ gs₂)[g]? = some (gs₁[g]'hg) := by
        rw [List.getElem?_append_left hg, List.getElem?_eq_getElem hg]
      have h2 : gs₁[g]? = some (gs₁[g]'hg) := List.getElem?_eq_getElem hg
      rw [ncGateDepth, h1, ncGateDepth, h2]
      cases gs₁[g]'hg with
      | const _ => rfl
      | lit _ _ => rfl
      | and2 l r =>
          simp only
          congr 1; congr 1
          · split_ifs with hl
            · exact ih l hl (Nat.lt_trans hl hg)
            · rfl
          · split_ifs with hr
            · exact ih r hr (Nat.lt_trans hr hg)
            · rfl
      | or2 l r =>
          simp only
          congr 1; congr 1
          · split_ifs with hl
            · exact ih l hl (Nat.lt_trans hl hg)
            · rfl
          · split_ifs with hr
            · exact ih r hr (Nat.lt_trans hr hg)
            · rfl

/-- Builds a balanced binary `OR`-tree over a list of existing gate indices `ins` appended to `gs`,
returning `(gs', outIdx)` with depth increase `≤ Nat.log 2 ins.length + 1` and at most
`max 1 ins.length` new gates. -/
def buildBalancedOrTree {n : Nat} (gs : List (NCGate n)) (ins : List Nat) :
    List (NCGate n) × Nat :=
  match h : ins.length with
  | 0 => (gs ++ [.const false], gs.length)
  | 1 => (gs, ins[0]'(by omega))
  | _ + 2 =>
      let mid := ins.length / 2
      let left := ins.take mid
      let right := ins.drop mid
      have hL : left.length < ins.length := by simp [left, mid]; omega
      have hR : right.length < ins.length := by simp [right, mid]; omega
      let (gs1, outL) := buildBalancedOrTree gs left
      let (gs2, outR) := buildBalancedOrTree gs1 right
      (gs2 ++ [.or2 outL outR], gs2.length)
termination_by ins.length

/-- Comprehensive specification of `buildBalancedOrTree`: well-formedness, suffix preservation,
exact `List.any` semantics, linear gate-count bound, and logarithmic depth increase. -/
theorem buildBalancedOrTree_spec {n : Nat} :
    ∀ (m : Nat) (gs : List (NCGate n)) (ins : List Nat),
      ins.length = m →
      WellFormedNC gs →
      (∀ u ∈ ins, u < gs.length) →
      ∀ (D : Nat), (∀ u ∈ ins, ncGateDepth gs u ≤ D) →
      let res := buildBalancedOrTree gs ins
      (∃ ext, res.1 = gs ++ ext) ∧
      WellFormedNC res.1 ∧
      res.2 < res.1.length ∧
      res.1.length ≤ gs.length + (if ins.length = 0 then 1 else ins.length - 1) ∧
      ncGateDepth res.1 res.2 ≤ D + Nat.clog 2 (max 1 ins.length) ∧
      (∀ x, evalNCGate res.1 x res.2 = ins.any (evalNCGate gs x)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro gs ins hm hwf hlt D hD
      match ins with
      | [] =>
          subst hm
          simp only [buildBalancedOrTree, List.length_nil]
          refine ⟨⟨[.const false], rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
          · intro g hg
            simp only [List.length_append, List.length_singleton] at hg
            by_cases hgl : g < gs.length
            · rw [List.getElem_append_left hgl]; exact hwf g hgl
            · have hgeq : g = gs.length := by omega
              subst hgeq
              simp
          · simp
          · simp
          · have hget : (gs ++ [.const false])[gs.length]? = some (.const false) := by simp
            rw [ncGateDepth, hget]; simp
          · intro x
            have hget : (gs ++ [.const false])[gs.length]? = some (.const false) := by simp
            rw [evalNCGate, hget]; rfl
      | [a] =>
          subst hm
          simp only [buildBalancedOrTree, List.length_singleton]
          have ha : a < gs.length := hlt a (by simp)
          have hDa : ncGateDepth gs a ≤ D := hD a (by simp)
          refine ⟨⟨[], by simp⟩, hwf, ha, by simp, ?_, fun x => by simp⟩
          exact Nat.le_trans hDa (Nat.le_add_right _ _)
      | a :: b :: rest =>
          let ins' := a :: b :: rest
          have hlen : ins'.length = rest.length + 2 := by simp [ins']
          let mid := ins'.length / 2
          let left := ins'.take mid
          let right := ins'.drop mid
          have hLlen : left.length < m := by simp [left, mid, ins', ← hm]; omega
          have hRlen : right.length < m := by simp [right, mid, ins', ← hm]
          have hLmem : ∀ u ∈ left, u ∈ ins' := fun u hu => List.mem_of_mem_take hu
          have hRmem : ∀ u ∈ right, u ∈ ins' := fun u hu => List.mem_of_mem_drop hu
          have h1 := ih left.length hLlen gs left rfl hwf
            (fun u hu => hlt u (hLmem u hu)) D (fun u hu => hD u (hLmem u hu))
          obtain ⟨⟨ext1, hext1⟩, hwf1, houtL, hlen1, hdep1, heval1⟩ := h1
          let gs1 := (buildBalancedOrTree gs left).1
          let outL := (buildBalancedOrTree gs left).2
          have hgs1Len : gs.length ≤ gs1.length := by dsimp [gs1]; rw [hext1]; simp
          have h2 := ih right.length hRlen gs1 right rfl hwf1
            (fun u hu => Nat.lt_of_lt_of_le (hlt u (hRmem u hu)) hgs1Len) D
            (fun u hu => by
              have hltU := hlt u (hRmem u hu)
              dsimp [gs1]; rw [hext1, ncGateDepth_append gs ext1 u hltU]
              exact hD u (hRmem u hu))
          obtain ⟨⟨ext2, hext2⟩, hwf2, houtR, hlen2, hdep2, heval2⟩ := h2
          let gs2 := (buildBalancedOrTree gs1 right).1
          let outR := (buildBalancedOrTree gs1 right).2
          have hgs2Len : gs1.length ≤ gs2.length := by dsimp [gs2]; rw [hext2]; simp
          have houtL2 : outL < gs2.length := Nat.lt_of_lt_of_le houtL hgs2Len
          have hUnfold : buildBalancedOrTree gs ins' = (gs2 ++ [.or2 outL outR], gs2.length) := by
            conv_lhs => unfold buildBalancedOrTree
            simp [ins', mid, left, right, gs1, outL, gs2, outR]
          rw [hUnfold]
          refine ⟨⟨ext1 ++ ext2 ++ [.or2 outL outR], by simp [gs2, hext2, gs1, hext1]⟩,
            ?_, ?_, ?_, ?_, ?_⟩
          · intro g hg
            simp only [List.length_append, List.length_singleton] at hg
            by_cases hgl : g < gs2.length
            · rw [List.getElem_append_left hgl]; exact hwf2 g hgl
            · have hgeq : g = gs2.length := by omega
              subst hgeq
              have houtR2 : outR < gs2.length := houtR
              simp [houtL2, houtR2]
          · simp
          · have hLpos : 1 ≤ left.length := by simp [left, mid, ins']; omega
            have hRpos : 1 ≤ right.length := by simp [right, mid, ins']; omega
            have hLR : left.length + right.length = ins'.length := by
              simp [left, right, mid]; omega
            simp only [List.length_append, List.length_singleton]
            have hL0 : left.length ≠ 0 := by omega
            have hR0 : right.length ≠ 0 := by omega
            have hI0 : ins'.length ≠ 0 := by omega
            simp only [hL0, ↓reduceIte] at hlen1
            simp only [hR0, ↓reduceIte] at hlen2
            have h1' : gs1.length ≤ gs.length + (left.length - 1) := hlen1
            have h2' : gs2.length ≤ gs1.length + (right.length - 1) := hlen2
            change gs2.length + 1 ≤ gs.length + (if ins'.length = 0 then 1 else ins'.length - 1)
            simp only [hI0, ↓reduceIte]
            omega
          · have hget : (gs2 ++ [.or2 outL outR])[gs2.length]? = some (.or2 outL outR) := by simp
            rw [ncGateDepth, hget]
            have houtR2 : outR < gs2.length := houtR
            simp only [houtL2, houtR2, ↓reduceDIte]
            rw [ncGateDepth_append gs2 [.or2 outL outR] outL houtL2,
                ncGateDepth_append gs2 [.or2 outL outR] outR houtR2]
            have hdepL : ncGateDepth gs2 outL = ncGateDepth gs1 outL := by
              change ncGateDepth (buildBalancedOrTree gs1 right).1 outL = ncGateDepth gs1 outL
              rw [hext2, ncGateDepth_append gs1 ext2 outL houtL]
            rw [hdepL]
            have hLpos : 1 ≤ left.length := by simp [left, mid, ins']; omega
            have hRpos : 1 ≤ right.length := by simp [right, mid, ins']; omega
            have hIgt : 1 < ins'.length := by omega
            have hClogStep : Nat.clog 2 ins'.length = Nat.clog 2 ((ins'.length + 1) / 2) + 1 := by
              have hdiv : (ins'.length + 2 - 1) / 2 = (ins'.length + 1) / 2 := by omega
              rw [Nat.clog_of_one_lt (by decide) hIgt, hdiv]
            have hLle : max 1 left.length ≤ (ins'.length + 1) / 2 := by
              rw [Nat.max_eq_right hLpos]; simp [left, mid, ins']; omega
            have hRle : max 1 right.length ≤ (ins'.length + 1) / 2 := by
              rw [Nat.max_eq_right hRpos]; simp [right, mid, ins']; omega
            have hClogL : Nat.clog 2 (max 1 left.length) + 1 ≤ Nat.clog 2 (max 1 ins'.length) := by
              rw [Nat.max_eq_right (by omega : 1 ≤ ins'.length), hClogStep]
              exact Nat.add_le_add_right (Nat.clog_mono_right 2 hLle) 1
            have hClogR : Nat.clog 2 (max 1 right.length) + 1 ≤ Nat.clog 2 (max 1 ins'.length) := by
              rw [Nat.max_eq_right (by omega : 1 ≤ ins'.length), hClogStep]
              exact Nat.add_le_add_right (Nat.clog_mono_right 2 hRle) 1
            have h1' : ncGateDepth gs1 outL ≤ D + Nat.clog 2 (max 1 left.length) := hdep1
            have h2' : ncGateDepth gs2 outR ≤ D + Nat.clog 2 (max 1 right.length) := hdep2
            change 1 + max (ncGateDepth gs1 outL) (ncGateDepth gs2 outR) ≤
              D + Nat.clog 2 (max 1 ins'.length)
            omega
          · intro x
            have hget : (gs2 ++ [.or2 outL outR])[gs2.length]? = some (.or2 outL outR) := by simp
            rw [evalNCGate, hget]
            have houtR2 : outR < gs2.length := houtR
            simp only [houtL2, houtR2, ↓reduceDIte]
            rw [evalNCGate_append gs2 [.or2 outL outR] x outL houtL2,
                evalNCGate_append gs2 [.or2 outL outR] x outR houtR2]
            have hevalL : evalNCGate gs2 x outL = evalNCGate gs1 x outL := by
              change evalNCGate (buildBalancedOrTree gs1 right).1 x outL = evalNCGate gs1 x outL
              rw [hext2, evalNCGate_append gs1 ext2 x outL houtL]
            rw [hevalL, heval1 x, heval2 x]
            have hevalR : right.any (evalNCGate gs1 x) = right.any (evalNCGate gs x) := by
              apply Bool.eq_iff_iff.mpr
              rw [List.any_eq_true, List.any_eq_true]
              constructor <;> rintro ⟨u, hu, hval⟩
              · refine ⟨u, hu, ?_⟩
                dsimp [gs1] at hval
                rw [hext1, evalNCGate_append gs ext1 x u (hlt u (hRmem u hu))] at hval
                exact hval
              · refine ⟨u, hu, ?_⟩
                dsimp [gs1]
                rw [hext1, evalNCGate_append gs ext1 x u (hlt u (hRmem u hu))]
                exact hval
            rw [hevalR, ← List.any_append]
            congr 1
            exact List.take_append_drop mid ins'

/-- Converts a `SACBase` gate directly into an `NCGate`. -/
def sacBaseToNC {n : Nat} : SACBase n → NCGate n
  | .const b => .const b
  | .lit i pos => .lit i pos

/-- Helper sequentially compiling all `OR` gates of layer `ℓ` into balanced binary `OR`-trees. -/
private def compileOrLayerGo {n : Nat} (C : SACCircuit n) (ℓ : Fin C.depth)
    (prevIdx : Fin (C.width ℓ.castSucc) → Nat) :
    Nat → List (NCGate n) → List Nat → List (NCGate n) × List Nat
  | 0, acc, outs => (acc, outs.reverse)
  | k + 1, acc, outs =>
      let idx := C.width ℓ.succ - (k + 1)
      if hidx : idx < C.width ℓ.succ then
        let g : Fin (C.width ℓ.succ) := ⟨idx, hidx⟩
        let ins := ((List.finRange (C.width ℓ.castSucc)).filter
          fun u => (C.orInputs ℓ g).contains u).map prevIdx
        let (acc', outG) := buildBalancedOrTree acc ins
        compileOrLayerGo C ℓ prevIdx k acc' (outG :: outs)
      else
        compileOrLayerGo C ℓ prevIdx k acc (0 :: outs)

/-- Compiles a single layer of a `SACCircuit` on top of an existing `NCGate` list `gs` and
previous-layer index map `prevIdx`, returning the extended gate list and new index map. -/
def compileSACLayerToNC {n : Nat} (C : SACCircuit n) (ℓ : Fin C.depth)
    (gs : List (NCGate n)) (prevIdx : Fin (C.width ℓ.castSucc) → Nat) :
    List (NCGate n) × (Fin (C.width ℓ.succ) → Nat) :=
  match C.kind ℓ with
  | .andLayer =>
      let newGates : List (NCGate n) :=
        (List.finRange (C.width ℓ.succ)).map fun g =>
          let (l, r) := C.andInputs ℓ g
          NCGate.and2 (prevIdx l) (prevIdx r)
      (gs ++ newGates, fun g => gs.length + g.1)
  | .orLayer =>
      let res := compileOrLayerGo C ℓ prevIdx (C.width ℓ.succ) gs []
      (res.1, fun g => res.2.getD g.1 0)

/-- Compiles all layers `0, ..., k` of `C` into a well-formed `NCGate` list and layer-`k`
index mapping. -/
def compileSACPrefixToNC {n : Nat} (C : SACCircuit n) :
    (k : Nat) → (hk : k ≤ C.depth) →
    List (NCGate n) × (Fin (C.width ⟨k, Nat.lt_succ_of_le hk⟩) → Nat)
  | 0, _ =>
      ((List.finRange (C.width 0)).map (fun g => sacBaseToNC (C.base g)), fun g => g.1)
  | k + 1, hk =>
      let (gs, prevIdx) := compileSACPrefixToNC C k (Nat.le_of_lt hk)
      compileSACLayerToNC C ⟨k, hk⟩ gs prevIdx

/-- Helper specification for the `orLayer` sequential fold inside `compileSACLayerToNC`. -/
private theorem compileOrLayerGo_spec {n : Nat} (C : SACCircuit n) (ℓ : Fin C.depth)
    (prevIdx : Fin (C.width ℓ.castSucc) → Nat) (D : Nat)
    (gs0 : List (NCGate n))
    (hPrevLt : ∀ u, prevIdx u < gs0.length)
    (hPrevDep : ∀ u, ncGateDepth gs0 (prevIdx u) ≤ D)
    (hPrevEval : ∀ x u, evalNCGate gs0 x (prevIdx u) = evalLayer C x ℓ.castSucc u) :
    ∀ (k : Nat) (_hk : k ≤ C.width ℓ.succ) (acc : List (NCGate n)) (outs : List Nat),
      outs.length = C.width ℓ.succ - k →
      (∃ ext0, acc = gs0 ++ ext0) →
      WellFormedNC acc →
      (∀ o ∈ outs, o < acc.length ∧ ncGateDepth acc o ≤ D + Nat.clog 2 (max 1 C.maxWidth)) →
      (∀ (i : Nat) (hi : i < outs.length),
        let gIdx := outs.length - 1 - i
        ∀ (hg : gIdx < C.width ℓ.succ) (x : Fin n → Bool),
          evalNCGate acc x (outs[i]'hi) =
            (C.orInputs ℓ ⟨gIdx, hg⟩).any (evalLayer C x ℓ.castSucc)) →
      let res := compileOrLayerGo C ℓ prevIdx k acc outs
      (∃ ext, res.1 = acc ++ ext) ∧
      WellFormedNC res.1 ∧
      res.1.length ≤ acc.length + k * max 1 C.maxWidth ∧
      res.2.length = C.width ℓ.succ ∧
      (∀ g : Fin (C.width ℓ.succ),
        res.2.getD g.1 0 < res.1.length ∧
        ncGateDepth res.1 (res.2.getD g.1 0) ≤ D + Nat.clog 2 (max 1 C.maxWidth) ∧
        ∀ x, evalNCGate res.1 x (res.2.getD g.1 0) =
          (C.orInputs ℓ g).any (evalLayer C x ℓ.castSucc)) := by
  intro k
  induction k with
  | zero =>
      intro _hk acc outs hlen _ hwf houts heval
      simp only [compileOrLayerGo]
      have hlen' : outs.length = C.width ℓ.succ := by omega
      refine ⟨⟨[], by simp⟩, hwf, by omega, by simp [hlen'], fun g => ?_⟩
      have hgLt : g.1 < outs.length := by have := g.2; omega
      have hrevIdx : outs.reverse.getD g.1 0 = outs[outs.length - 1 - g.1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
          Option.getD_some, List.getElem_reverse]
      rw [hrevIdx]
      have hmem : outs[outs.length - 1 - g.1]'(by omega) ∈ outs := List.getElem_mem _
      have ho := houts _ hmem
      refine ⟨ho.1, ho.2, fun x => ?_⟩
      have hev := heval (outs.length - 1 - g.1) (by omega) (by omega) x
      have hfin : (⟨outs.length - 1 - (outs.length - 1 - g.1), by omega⟩ :
          Fin (C.width ℓ.succ)) = g := by ext; dsimp; omega
      rw [hfin] at hev
      exact hev
  | succ k ih =>
      intro hk acc outs hlen ⟨ext0, hext0⟩ hwf houts heval
      let idx := C.width ℓ.succ - (k + 1)
      have hidx : idx < C.width ℓ.succ := by dsimp [idx]; omega
      let g : Fin (C.width ℓ.succ) := ⟨idx, hidx⟩
      let filt := (List.finRange (C.width ℓ.castSucc)).filter
        fun u => (C.orInputs ℓ g).contains u
      let ins := filt.map prevIdx
      have hfiltLen : filt.length ≤ C.maxWidth := by
        calc filt.length ≤ (List.finRange (C.width ℓ.castSucc)).length := List.length_filter_le _ _
          _ = C.width ℓ.castSucc := List.length_finRange
          _ ≤ C.maxWidth := C.width_le_maxWidth ℓ.castSucc
      have hinsLen : ins.length ≤ C.maxWidth := by simpa [ins] using hfiltLen
      have hgs0Acc : gs0.length ≤ acc.length := by rw [hext0]; simp
      have hInsLt : ∀ u ∈ ins, u < acc.length := by
        intro u hu
        rw [List.mem_map] at hu
        obtain ⟨v, _, rfl⟩ := hu
        exact Nat.lt_of_lt_of_le (hPrevLt v) hgs0Acc
      have hInsDep : ∀ u ∈ ins, ncGateDepth acc u ≤ D := by
        intro u hu
        rw [List.mem_map] at hu
        obtain ⟨v, _, rfl⟩ := hu
        rw [hext0, ncGateDepth_append gs0 ext0 (prevIdx v) (hPrevLt v)]
        exact hPrevDep v
      have hTree := buildBalancedOrTree_spec ins.length acc ins rfl hwf hInsLt D hInsDep
      obtain ⟨⟨ext1, hext1⟩, hwf1, houtLt, hlen1, hdep1, heval1⟩ := hTree
      let acc' := (buildBalancedOrTree acc ins).1
      let outG := (buildBalancedOrTree acc ins).2
      have hUnfold : compileOrLayerGo C ℓ prevIdx (k + 1) acc outs =
          compileOrLayerGo C ℓ prevIdx k acc' (outG :: outs) := by
        simp [compileOrLayerGo, idx, hidx, g, filt, ins, acc', outG]
      rw [hUnfold]
      have hdepG : ncGateDepth acc' outG ≤ D + Nat.clog 2 (max 1 C.maxWidth) := by
        have hle : max 1 ins.length ≤ max 1 C.maxWidth := max_le_max_left 1 hinsLen
        exact Nat.le_trans hdep1 (Nat.add_le_add_left (Nat.clog_mono_right 2 hle) D)
      have hevalG : ∀ x, evalNCGate acc' x outG =
          (C.orInputs ℓ g).any (evalLayer C x ℓ.castSucc) := by
        intro x
        rw [heval1 x]
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true, List.any_eq_true]
        constructor
        · rintro ⟨w, hwMem, hwVal⟩
          rw [List.mem_map] at hwMem
          obtain ⟨v, hvFilt, rfl⟩ := hwMem
          rw [List.mem_filter] at hvFilt
          have hvIn : v ∈ C.orInputs ℓ g := by
            simpa [List.contains_eq_mem] using hvFilt.2
          rw [hext0, evalNCGate_append gs0 ext0 x (prevIdx v) (hPrevLt v), hPrevEval x v] at hwVal
          exact ⟨v, hvIn, hwVal⟩
        · rintro ⟨v, hvIn, hvVal⟩
          refine ⟨prevIdx v, ?_, ?_⟩
          · rw [List.mem_map]
            refine ⟨v, ?_, rfl⟩
            rw [List.mem_filter]
            exact ⟨List.mem_finRange v, by simpa [List.contains_eq_mem] using hvIn⟩
          · rw [hext0, evalNCGate_append gs0 ext0 x (prevIdx v) (hPrevLt v), hPrevEval x v]
            exact hvVal
      have hrec := ih (by omega) acc' (outG :: outs) (by simp; omega)
        ⟨ext0 ++ ext1, by dsimp [acc']; rw [hext1, hext0, List.append_assoc]⟩ hwf1
        (fun o ho => by
          simp only [List.mem_cons] at ho
          rcases ho with rfl | hoMem
          · exact ⟨houtLt, hdepG⟩
          · obtain ⟨hltO, hdepO⟩ := houts o hoMem
            have haccLen : acc.length ≤ acc'.length := by dsimp [acc']; rw [hext1]; simp
            refine ⟨Nat.lt_of_lt_of_le hltO haccLen, ?_⟩
            change ncGateDepth (buildBalancedOrTree acc ins).1 o ≤ _
            rw [hext1, ncGateDepth_append acc ext1 o hltO]
            exact hdepO)
        (fun i hi hg x => by
          cases i with
          | zero =>
              have hidxEq : (outG :: outs).length - 1 - 0 = idx := by simp [idx]; omega
              have hfin : (⟨(outG :: outs).length - 1 - 0, hg⟩ : Fin (C.width ℓ.succ)) = g := by
                ext; exact hidxEq
              rw [hfin]
              exact hevalG x
          | succ i =>
              have hi' : i < outs.length := by simp at hi; omega
              have hidxEq : (outG :: outs).length - 1 - (i + 1) = outs.length - 1 - i := by
                simp; omega
              have hmem : outs[i]'hi' ∈ outs := List.getElem_mem _
              have hltO : outs[i]'hi' < acc.length := (houts _ hmem).1
              change evalNCGate (buildBalancedOrTree acc ins).1 x (outs[i]'hi') = _
              rw [hext1, evalNCGate_append acc ext1 x (outs[i]'hi') hltO]
              have hprev := heval i hi' (by omega) x
              have hfin : (⟨(outG :: outs).length - 1 - (i + 1), hg⟩ : Fin (C.width ℓ.succ)) =
                  ⟨outs.length - 1 - i, by omega⟩ := by ext; exact hidxEq
              rw [hfin]
              exact hprev)
      obtain ⟨⟨ext2, hext2⟩, hwf2, hlen2, houtsLen, hspec⟩ := hrec
      refine ⟨⟨ext1 ++ ext2, by
          have h1 : (compileOrLayerGo C ℓ prevIdx k acc' (outG :: outs)).1 =
              acc' ++ ext2 := hext2
          rw [h1]; dsimp [acc']; rw [hext1, List.append_assoc]⟩, hwf2, ?_, houtsLen, hspec⟩
      have hstep : acc'.length ≤ acc.length + max 1 C.maxWidth := by
        have hif : (if ins.length = 0 then 1 else ins.length - 1) ≤ max 1 C.maxWidth := by
          split_ifs <;> omega
        exact Nat.le_trans hlen1 (by omega)
      calc (compileOrLayerGo C ℓ prevIdx k acc' (outG :: outs)).1.length
          ≤ acc'.length + k * max 1 C.maxWidth := hlen2
        _ ≤ acc.length + max 1 C.maxWidth + k * max 1 C.maxWidth := by omega
        _ = acc.length + (k + 1) * max 1 C.maxWidth := by ring

/-- Specification of `compileSACPrefixToNC`: well-formedness, depth bound, size bound, and exact
gate-by-gate evaluation equivalence with `evalLayer`. -/
theorem compileSACPrefixToNC_spec {n : Nat} (C : SACCircuit n) :
    ∀ (k : Nat) (hk : k ≤ C.depth),
      let res := compileSACPrefixToNC C k hk
      WellFormedNC res.1 ∧
      res.1.length ≤ (k + 1) * C.maxWidth * max 1 C.maxWidth ∧
      (∀ g : Fin (C.width ⟨k, Nat.lt_succ_of_le hk⟩),
        res.2 g < res.1.length ∧
        ncGateDepth res.1 (res.2 g) ≤ k * (Nat.clog 2 (max 1 C.maxWidth) + 1) ∧
        ∀ x, evalNCGate res.1 x (res.2 g) =
          evalLayer C x ⟨k, Nat.lt_succ_of_le hk⟩ g) := by
  intro k
  induction k with
  | zero =>
      intro hk
      simp only [compileSACPrefixToNC]
      refine ⟨?_, ?_, fun g => ?_⟩
      · intro j hj
        rw [List.getElem_map, List.getElem_finRange]
        cases C.base _ <;> trivial
      · simp only [List.length_map, List.length_finRange, Nat.zero_add, Nat.one_mul]
        have h1 : C.width 0 ≤ C.maxWidth := C.width_le_maxWidth 0
        have h2 : 1 ≤ max 1 C.maxWidth := Nat.le_max_left _ _
        calc C.width 0 ≤ C.maxWidth := h1
          _ = C.maxWidth * 1 := (Nat.mul_one _).symm
          _ ≤ C.maxWidth * max 1 C.maxWidth := Nat.mul_le_mul_left _ h2
      · refine ⟨by simp only [List.length_map, List.length_finRange]; exact g.2, ?_, fun x => ?_⟩
        · have hget : ((List.finRange (C.width 0)).map (fun g => sacBaseToNC (C.base g)))[g.1]? =
              some (sacBaseToNC (C.base g)) := by
            rw [List.getElem?_eq_getElem (by simp only [List.length_map, List.length_finRange]; exact g.2),
              List.getElem_map, List.getElem_finRange]
            rfl
          rw [ncGateDepth, hget]
          cases C.base g <;> simp [sacBaseToNC]
        · have hget : ((List.finRange (C.width 0)).map (fun g => sacBaseToNC (C.base g)))[g.1]? =
              some (sacBaseToNC (C.base g)) := by
            rw [List.getElem?_eq_getElem (by simp only [List.length_map, List.length_finRange]; exact g.2),
              List.getElem_map, List.getElem_finRange]
            rfl
          rw [evalNCGate, hget]
          change _ = evalBase x (C.base g)
          cases C.base g with
          | const b => rfl
          | lit i pos => cases pos <;> rfl
  | succ k ih =>
      intro hk
      let ℓ : Fin C.depth := ⟨k, hk⟩
      have hPrev := ih (Nat.le_of_lt hk)
      obtain ⟨hwfP, hlenP, hspecP⟩ := hPrev
      let gs := (compileSACPrefixToNC C k (Nat.le_of_lt hk)).1
      let prevIdx := (compileSACPrefixToNC C k (Nat.le_of_lt hk)).2
      change let res := compileSACLayerToNC C ℓ gs prevIdx; _
      cases hkind : C.kind ℓ with
      | andLayer =>
          let newGates : List (NCGate n) :=
            (List.finRange (C.width ℓ.succ)).map fun g =>
              let (l, r) := C.andInputs ℓ g
              NCGate.and2 (prevIdx l) (prevIdx r)
          have hEqRes : compileSACPrefixToNC C (k + 1) hk =
              (gs ++ newGates, fun g => gs.length + g.1) := by
            simp [compileSACPrefixToNC, compileSACLayerToNC, hkind, ℓ, gs, prevIdx, newGates]
          rw [hEqRes]
          dsimp only
          refine ⟨?_, ?_, fun g => ?_⟩
          · intro j hj
            simp only [List.length_append] at hj
            by_cases hjl : j < gs.length
            · rw [List.getElem_append_left hjl]; exact hwfP j hjl
            · have hsub : j - gs.length < newGates.length := by omega
              rw [List.getElem_append_right (by omega)]
              have hsubW : j - gs.length < C.width ℓ.succ := by
                simpa [newGates] using hsub
              dsimp only [newGates]
              rw [List.getElem_map, List.getElem_finRange]
              dsimp only
              have hgsLe : (compileSACPrefixToNC C k (Nat.le_of_lt hk)).1.length ≤ j := by
                change gs.length ≤ j; omega
              exact ⟨Nat.lt_of_lt_of_le (hspecP _).1 hgsLe,
                     Nat.lt_of_lt_of_le (hspecP _).1 hgsLe⟩
          · have hnewLen : newGates.length = C.width ℓ.succ := by simp [newGates]
            have hWle : C.width ℓ.succ ≤ C.maxWidth := C.width_le_maxWidth ℓ.succ
            have h1 : 1 ≤ max 1 C.maxWidth := Nat.le_max_left _ _
            have hWmul : C.width ℓ.succ ≤ C.maxWidth * max 1 C.maxWidth := by
              calc C.width ℓ.succ ≤ C.maxWidth := hWle
                _ = C.maxWidth * 1 := (Nat.mul_one _).symm
                _ ≤ C.maxWidth * max 1 C.maxWidth := Nat.mul_le_mul_left _ h1
            simp only [List.length_append, hnewLen]
            calc gs.length + C.width ℓ.succ
                ≤ (k + 1) * C.maxWidth * max 1 C.maxWidth + C.maxWidth * max 1 C.maxWidth :=
                  Nat.add_le_add hlenP hWmul
              _ = (k + 1 + 1) * C.maxWidth * max 1 C.maxWidth := by ring
          · have hgLen : g.1 < newGates.length := by
              simp only [newGates, List.length_map, List.length_finRange]; exact g.2
            have hget : (gs ++ newGates)[gs.length + g.1]? =
                some (NCGate.and2 (prevIdx (C.andInputs ℓ g).1) (prevIdx (C.andInputs ℓ g).2)) := by
              rw [List.getElem?_append_right (by omega)]
              have hsub : gs.length + g.1 - gs.length = g.1 := by omega
              rw [hsub, List.getElem?_eq_getElem hgLen]
              simp only [newGates, List.getElem_map, List.getElem_finRange]
              rfl
            have hlLt : prevIdx (C.andInputs ℓ g).1 < gs.length := (hspecP _).1
            have hrLt : prevIdx (C.andInputs ℓ g).2 < gs.length := (hspecP _).1
            refine ⟨by simp only [List.length_append]; omega, ?_, fun x => ?_⟩
            · rw [ncGateDepth, hget]
              have hl' : prevIdx (C.andInputs ℓ g).1 < gs.length + g.1 := by omega
              have hr' : prevIdx (C.andInputs ℓ g).2 < gs.length + g.1 := by omega
              simp only [hl', hr', ↓reduceDIte]
              rw [ncGateDepth_append gs newGates _ hlLt,
                  ncGateDepth_append gs newGates _ hrLt]
              have hd1 : ncGateDepth gs (prevIdx (C.andInputs ℓ g).1) ≤
                  k * (Nat.clog 2 (max 1 C.maxWidth) + 1) := (hspecP (C.andInputs ℓ g).1).2.1
              have hd2 : ncGateDepth gs (prevIdx (C.andInputs ℓ g).2) ≤
                  k * (Nat.clog 2 (max 1 C.maxWidth) + 1) := (hspecP (C.andInputs ℓ g).2).2.1
              have hmul : (k + 1) * (Nat.clog 2 (max 1 C.maxWidth) + 1) =
                  k * (Nat.clog 2 (max 1 C.maxWidth) + 1) +
                    (Nat.clog 2 (max 1 C.maxWidth) + 1) := by ring
              omega
            · rw [evalNCGate, hget]
              have hl' : prevIdx (C.andInputs ℓ g).1 < gs.length + g.1 := by omega
              have hr' : prevIdx (C.andInputs ℓ g).2 < gs.length + g.1 := by omega
              simp only [hl', hr', ↓reduceDIte]
              rw [evalNCGate_append gs newGates x _ hlLt,
                  evalNCGate_append gs newGates x _ hrLt]
              have he1 : evalNCGate gs x (prevIdx (C.andInputs ℓ g).1) =
                  evalLayer C x ℓ.castSucc (C.andInputs ℓ g).1 := (hspecP _).2.2 x
              have he2 : evalNCGate gs x (prevIdx (C.andInputs ℓ g).2) =
                  evalLayer C x ℓ.castSucc (C.andInputs ℓ g).2 := (hspecP _).2.2 x
              rw [he1, he2]
              change _ = evalLayer C x ℓ.succ g
              rw [evalLayer_succ_and C x ℓ hkind g]
      | orLayer =>
          have hEqRes : compileSACPrefixToNC C (k + 1) hk =
              ((compileOrLayerGo C ℓ prevIdx (C.width ℓ.succ) gs []).1,
                fun g => (compileOrLayerGo C ℓ prevIdx (C.width ℓ.succ) gs []).2.getD g.1 0) := by
            simp [compileSACPrefixToNC, compileSACLayerToNC, hkind, ℓ, gs, prevIdx]
          rw [hEqRes]
          let D := k * (Nat.clog 2 (max 1 C.maxWidth) + 1)
          have hgo := compileOrLayerGo_spec C ℓ prevIdx D gs
            (fun u => (hspecP u).1) (fun u => (hspecP u).2.1) (fun x u => (hspecP u).2.2 x)
            (C.width ℓ.succ) (le_refl _) gs [] (by simp) ⟨[], by simp⟩ hwfP
            (fun _ h => by cases h) (fun _ h => by simp at h)
          obtain ⟨_, hwfR, hlenR, _, hspecR⟩ := hgo
          refine ⟨hwfR, ?_, fun g => ?_⟩
          · have hWle : C.width ℓ.succ ≤ C.maxWidth := C.width_le_maxWidth ℓ.succ
            have hmul : C.width ℓ.succ * max 1 C.maxWidth ≤ C.maxWidth * max 1 C.maxWidth :=
              Nat.mul_le_mul_right _ hWle
            calc (compileOrLayerGo C ℓ prevIdx (C.width ℓ.succ) gs []).1.length
                ≤ gs.length + C.width ℓ.succ * max 1 C.maxWidth := hlenR
              _ ≤ (k + 1) * C.maxWidth * max 1 C.maxWidth + C.maxWidth * max 1 C.maxWidth :=
                  Nat.add_le_add hlenP hmul
              _ = (k + 1 + 1) * C.maxWidth * max 1 C.maxWidth := by ring
          · obtain ⟨hltG, hdepG, hevalG⟩ := hspecR g
            refine ⟨hltG, ?_, fun x => ?_⟩
            · have hmul : (k + 1) * (Nat.clog 2 (max 1 C.maxWidth) + 1) =
                  D + Nat.clog 2 (max 1 C.maxWidth) + 1 := by dsimp [D]; ring
              exact Nat.le_trans hdepG (by omega)
            · rw [hevalG x]
              change _ = evalLayer C x ℓ.succ g
              rw [evalLayer_succ_or C x ℓ hkind g]

/-- Compiles any layered `SACCircuit` into a well-formed bounded-fan-in-2 `NCCircuit`. -/
def sacToNC {n : Nat} (C : SACCircuit n) : NCCircuit n :=
  let res := compileSACPrefixToNC C C.depth (le_refl C.depth)
  have hspec := compileSACPrefixToNC_spec C C.depth (le_refl C.depth)
  { gates := res.1
    output := res.2 C.output
    wf := hspec.1
    out_lt := (hspec.2.2 C.output).1 }

/-- `sacToNC C` computes the exact same Boolean function as `C` on every input `x`. -/
theorem evalNC_sacToNC {n : Nat} (C : SACCircuit n) (x : Fin n → Bool) :
    evalNC (sacToNC C) x = evalSAC C x :=
  ((compileSACPrefixToNC_spec C C.depth (le_refl C.depth)).2.2 C.output).2.2 x

/-- Depth bound of `sacToNC C`: at most `C.depth * (Nat.clog 2 (max 1 C.maxWidth) + 1)`. -/
theorem sacToNC_depth_le {n : Nat} (C : SACCircuit n) :
    ncGateDepth (sacToNC C).gates (sacToNC C).output ≤
      C.depth * (Nat.clog 2 (max 1 C.maxWidth) + 1) :=
  ((compileSACPrefixToNC_spec C C.depth (le_refl C.depth)).2.2 C.output).2.1

/-- Size bound of `sacToNC C`: at most `(C.depth + 1) * C.maxWidth * max 1 C.maxWidth`. -/
theorem sacToNC_size_le {n : Nat} (C : SACCircuit n) :
    (sacToNC C).gates.length ≤ (C.depth + 1) * C.maxWidth * max 1 C.maxWidth :=
  (compileSACPrefixToNC_spec C C.depth (le_refl C.depth)).2.1

/-- Ceiling log is bounded by floor log plus `1`: `Nat.clog 2 m ≤ Nat.log 2 m + 1`. -/
theorem clog2_le_log2_succ (m : Nat) : Nat.clog 2 m ≤ Nat.log 2 m + 1 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [Nat.clog_le_iff_le_pow (by decide)]
    exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) m)

/-- **Inclusion `SAC¹ ⊆ NC²`:** Every `SAC¹` language is decided by a polynomial-size family of
bounded-fan-in-2 circuits of depth `O(log² n)`. -/
theorem sac1_subset_nc2 {L : List Bool → Bool} (hL : InSAC1 L) : InNC2 L := by
  obtain ⟨c, d, hC⟩ := hL
  let c₀ := max c 1
  let K := c₀ * (Nat.log 2 c₀ + 2 * d + 6) + 2 * c₀ ^ 3 + 4
  refine ⟨K, 2 * d + 1, fun n => ?_⟩
  obtain ⟨C, hDepth, hSize, hDec⟩ := hC n
  refine ⟨sacToNC C, ?_, ?_, fun x hx => ?_⟩
  · have hD1 : C.depth ≤ c₀ * (Nat.log 2 (n + 1) + 1) := by
      rw [Nat.pow_one] at hDepth
      exact Nat.le_trans hDepth (Nat.mul_le_mul_right _ (Nat.le_max_left c 1))
    have hWle : C.maxWidth ≤ c₀ * (n + 2) ^ d := by
      exact Nat.le_trans C.maxWidth_le_size
        (Nat.le_trans hSize (Nat.mul_le_mul_right _ (Nat.le_max_left c 1)))
    have hWpos : 1 ≤ C.maxWidth := C.maxWidth_pos
    have hmaxW : max 1 C.maxWidth = C.maxWidth := Nat.max_eq_right hWpos
    have hlog2 : Nat.log 2 (n + 2) ≤ Nat.log 2 (n + 1) + 1 := by
      calc Nat.log 2 (n + 2) ≤ Nat.log 2 (2 * (n + 1)) := Nat.log_mono_right (by omega)
        _ = Nat.log 2 (n + 1) + 1 := by
            rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
    have hlogW : Nat.log 2 C.maxWidth ≤ Nat.log 2 c₀ + d * (Nat.log 2 (n + 1) + 2) + 1 := by
      calc Nat.log 2 C.maxWidth ≤ Nat.log 2 (c₀ * (n + 2) ^ d) := Nat.log_mono_right hWle
        _ ≤ Nat.log 2 c₀ + Nat.log 2 ((n + 2) ^ d) + 1 := log2_mul_le _ _
        _ ≤ Nat.log 2 c₀ + d * (Nat.log 2 (n + 2) + 1) + 1 := by
            have := log2_pow_le (n + 2) d; omega
        _ ≤ Nat.log 2 c₀ + d * (Nat.log 2 (n + 1) + 2) + 1 := by
            have : d * (Nat.log 2 (n + 2) + 1) ≤ d * (Nat.log 2 (n + 1) + 2) :=
              Nat.mul_le_mul_left d (by omega)
            omega
    have hclogW : Nat.clog 2 (max 1 C.maxWidth) + 1 ≤
        (Nat.log 2 c₀ + 2 * d + 4) * (Nat.log 2 (n + 1) + 1) := by
      rw [hmaxW]
      have hc := clog2_le_log2_succ C.maxWidth
      nlinarith
    calc ncGateDepth (sacToNC C).gates (sacToNC C).output
        ≤ C.depth * (Nat.clog 2 (max 1 C.maxWidth) + 1) := sacToNC_depth_le C
      _ ≤ (c₀ * (Nat.log 2 (n + 1) + 1)) *
            ((Nat.log 2 c₀ + 2 * d + 4) * (Nat.log 2 (n + 1) + 1)) :=
          Nat.mul_le_mul hD1 hclogW
      _ = (c₀ * (Nat.log 2 c₀ + 2 * d + 4)) * (Nat.log 2 (n + 1) + 1) ^ 2 := by ring
      _ ≤ K * (Nat.log 2 (n + 1) + 1) ^ 2 := by
          apply Nat.mul_le_mul_right
          dsimp [K]
          have : c₀ * (Nat.log 2 c₀ + 2 * d + 4) ≤ c₀ * (Nat.log 2 c₀ + 2 * d + 6) :=
            Nat.mul_le_mul_left c₀ (by omega)
          omega
  · have hWpos : 1 ≤ C.maxWidth := C.maxWidth_pos
    have hmaxW : max 1 C.maxWidth = C.maxWidth := Nat.max_eq_right hWpos
    have hWle : C.maxWidth ≤ c₀ * (n + 2) ^ d :=
      Nat.le_trans C.maxWidth_le_size
        (Nat.le_trans hSize (Nat.mul_le_mul_right _ (Nat.le_max_left c 1)))
    have hDle : C.depth + 1 ≤ (c₀ + 1) * (n + 2) := by
      rw [Nat.pow_one] at hDepth
      have hD1 : C.depth ≤ c₀ * (Nat.log 2 (n + 1) + 1) :=
        Nat.le_trans hDepth (Nat.mul_le_mul_right _ (Nat.le_max_left c 1))
      have hlogn : Nat.log 2 (n + 1) + 1 ≤ n + 2 := by
        have := Nat.log_le_self 2 (n + 1); omega
      nlinarith
    calc (sacToNC C).gates.length
        ≤ (C.depth + 1) * C.maxWidth * max 1 C.maxWidth := sacToNC_size_le C
      _ = (C.depth + 1) * (C.maxWidth * C.maxWidth) := by rw [hmaxW]; ring
      _ ≤ ((c₀ + 1) * (n + 2)) * ((c₀ * (n + 2) ^ d) * (c₀ * (n + 2) ^ d)) :=
          Nat.mul_le_mul hDle (Nat.mul_le_mul hWle hWle)
      _ = ((c₀ + 1) * c₀ ^ 2) * (n + 2) ^ (2 * d + 1) := by ring
      _ ≤ K * (n + 2) ^ (2 * d + 1) := by
          apply Nat.mul_le_mul_right
          have h1 : 1 ≤ c₀ := Nat.le_max_right c 1
          have hc3 : (c₀ + 1) * c₀ ^ 2 ≤ 2 * c₀ ^ 3 := by nlinarith
          dsimp [K]; omega
  · rw [evalNC_sacToNC]
    exact hDec x hx

/-! ## Section 5: Monotone Positive Threshold / Counting Gadgets (`ATLEAST_k`) -/

/-- Counts the number of `true` entries of a Boolean vector `x : Fin m → Bool`. -/
def countTrue {m : Nat} (x : Fin m → Bool) : Nat :=
  ((Finset.univ : Finset (Fin m)).filter fun i => x i = true).card

/-- Counts the number of `true` entries in a contiguous block `[start, start + len)` of `x`. -/
def countTrueRange {m : Nat} (x : Fin m → Bool) (start len : Nat) (h : start + len ≤ m) : Nat :=
  ((Finset.univ : Finset (Fin len)).filter fun j => x ⟨start + j.1, by omega⟩ = true).card

/-- Splitting a range of length `len + len` into its left and right halves adds the `true` counts. -/
theorem countTrueRange_split {m : Nat} (x : Fin m → Bool) (start len : Nat)
    (h : start + (len + len) ≤ m) :
    countTrueRange x start (len + len) h =
      countTrueRange x start len (by omega) + countTrueRange x (start + len) len (by omega) := by
  unfold countTrueRange
  let f : Fin (len + len) → Bool := fun j => x ⟨start + j.1, by omega⟩
  let S := (Finset.univ : Finset (Fin (len + len))).filter fun j => f j = true
  let SL := S.filter fun j => j.1 < len
  let SR := S.filter fun j => ¬(j.1 < len)
  have hpart : S.card = SL.card + SR.card := by
    simpa [SL, SR] using (Finset.card_filter_add_card_filter_not (s := S)
      (p := fun j : Fin (len + len) => j.1 < len)).symm
  rw [show ((Finset.univ : Finset (Fin (len + len))).filter fun j =>
      x ⟨start + j.1, by omega⟩ = true).card = S.card from rfl, hpart]
  congr 1
  · refine Finset.card_bij (fun (j : Fin (len + len)) (hj : j ∈ SL) =>
        ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
    · intro j hj
      simp only [SL, S, f, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1
    · intro a _ b _ hab
      exact Fin.ext (congrArg (Fin.val : Fin len → Nat) hab)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1, by omega⟩, ?_, rfl⟩
      simp only [SL, S, f, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hj, j.2⟩
  · refine Finset.card_bij (fun (j : Fin (len + len)) (hj : j ∈ SR) =>
        ⟨j.1 - len, by have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_
    · intro j hj
      simp only [SR, S, f, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hge : len ≤ j.1 := by omega
      have hfin : (⟨start + len + (j.1 - len), by omega⟩ : Fin m) = ⟨start + j.1, by omega⟩ := by
        ext; dsimp; omega
      rw [hfin]
      exact hj.1
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hval : a.1 - len = b.1 - len := congrArg Fin.val hab
      ext; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨len + j.1, by omega⟩, ?_, by ext; simp⟩
      simp only [SR, S, f, Finset.mem_filter, Finset.mem_univ, true_and]
      have hfin : (⟨start + (len + j.1), by omega⟩ : Fin m) = ⟨start + len + j.1, by omega⟩ := by
        ext; dsimp; omega
      rw [hfin]
      exact ⟨hj, by omega⟩

/-- Convolution characterization of `t ≤ a + b` over bounded counts `a ≤ B`, `b ≤ B`. -/
theorem le_add_iff_exists_split {a b B t : Nat} (ha : a ≤ B) (hb : b ≤ B) :
    t ≤ a + b ↔ ∃ i j, i ≤ B ∧ j ≤ B ∧ i + j = t ∧ i ≤ a ∧ j ≤ b := by
  constructor
  · intro h
    refine ⟨min t a, t - min t a, ?_, ?_, ?_, Nat.min_le_right t a, ?_⟩ <;> omega
  · rintro ⟨i, j, _, _, rfl, hi, hj⟩; omega

/-- Width at layer `ℓ` of the monotone binary merge-convolution threshold tree on `2^h` inputs.
Even layers `2*r` hold `2^(h - r)` blocks of `2^r + 1` threshold outputs (`ATLEAST_t`); odd
layers `2*r + 1` hold `2^(h - r - 1)` parent blocks of `(2^r + 1) * (2^r + 1)` pairwise `AND`s. -/
def thresholdWidth (h : Nat) (ℓ : Fin (2 * h + 1)) : Nat :=
  let r := ℓ.1 / 2
  if ℓ.1 % 2 = 0 then
    2 ^ (h - r) * (2 ^ r + 1)
  else
    2 ^ (h - (r + 1)) * ((2 ^ r + 1) * (2 ^ r + 1))

/-- Every layer of `thresholdWidth` has strictly positive width. -/
theorem thresholdWidth_pos (h : Nat) (ℓ : Fin (2 * h + 1)) : 0 < thresholdWidth h ℓ := by
  unfold thresholdWidth
  split_ifs
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

/-- Monotone binary merge-convolution `SACCircuit` computing `ATLEAST_k` over `2^h` positive
inputs (`countTrue x ≥ k`) in depth `2 * h` with zero negated input literals. -/
def atLeastCircuit (h k : Nat) (hk : k ≤ 2 ^ h) : SACCircuit (2 ^ h) where
  depth := 2 * h
  width := thresholdWidth h
  width_pos := thresholdWidth_pos h
  base := fun g =>
    -- Layer 0: `2^h` blocks of width `2` (`t = 0 → const true`, `t = 1 → lit b true`).
    let b := g.1 / 2
    let t := g.1 % 2
    if hb : b < 2 ^ h then
      if t = 0 then .const true else .lit ⟨b, hb⟩ true
    else .const true
  kind := fun ℓ => if ℓ.1 % 2 = 0 then .andLayer else .orLayer
  andInputs := fun ℓ g =>
    if he : ℓ.1 % 2 = 0 then
      let r := ℓ.1 / 2
      have hr : r < h := by omega
      let s := 2 ^ r + 1
      have hs : 0 < s := Nat.succ_pos _
      have hss : 0 < s * s := Nat.mul_pos hs hs
      have hprev : thresholdWidth h ℓ.castSucc = 2 ^ (h - r) * s := by
        simp [thresholdWidth, r, s, he]
      have hcur : thresholdWidth h ℓ.succ = 2 ^ (h - (r + 1)) * (s * s) := by
        have h1 : (ℓ.1 + 1) % 2 = 1 := by omega
        have hdiv : (ℓ.1 + 1) / 2 = r := by dsimp [r]; omega
        simp [thresholdWidth, h1, hdiv, s]
      let p := g.1 / (s * s)
      let rem := g.1 % (s * s)
      let i := rem / s
      let j := rem % s
      have hp : p < 2 ^ (h - (r + 1)) := by
        have hlt : g.1 < (s * s) * 2 ^ (h - (r + 1)) := by
          calc g.1 < thresholdWidth h ℓ.succ := g.2
            _ = 2 ^ (h - (r + 1)) * (s * s) := hcur
            _ = (s * s) * 2 ^ (h - (r + 1)) := by ring
        exact Nat.div_lt_of_lt_mul hlt
      have hi : i < s := Nat.div_lt_of_lt_mul (Nat.mod_lt g.1 hss)
      have hj : j < s := Nat.mod_lt rem hs
      have hpow : 2 * 2 ^ (h - (r + 1)) = 2 ^ (h - r) := by
        have heq : h - r = (h - (r + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ]; ring
      have hleft : (2 * p) * s + i < thresholdWidth h ℓ.castSucc := by
        rw [hprev]
        have h2p : 2 * p + 1 ≤ 2 ^ (h - r) := by omega
        calc (2 * p) * s + i < (2 * p) * s + s := Nat.add_lt_add_left hi _
          _ = (2 * p + 1) * s := by ring
          _ ≤ 2 ^ (h - r) * s := Nat.mul_le_mul_right s h2p
      have hright : (2 * p + 1) * s + j < thresholdWidth h ℓ.castSucc := by
        rw [hprev]
        have h2p : 2 * p + 1 + 1 ≤ 2 ^ (h - r) := by omega
        calc (2 * p + 1) * s + j < (2 * p + 1) * s + s := Nat.add_lt_add_left hj _
          _ = (2 * p + 1 + 1) * s := by ring
          _ ≤ 2 ^ (h - r) * s := Nat.mul_le_mul_right s h2p
      (⟨(2 * p) * s + i, hleft⟩, ⟨(2 * p + 1) * s + j, hright⟩)
    else
      (⟨0, thresholdWidth_pos h ℓ.castSucc⟩, ⟨0, thresholdWidth_pos h ℓ.castSucc⟩)
  orInputs := fun ℓ g =>
    if ho : ℓ.1 % 2 = 1 then
      let r := ℓ.1 / 2
      have hr : r < h := by omega
      let s := 2 ^ r + 1
      let sNext := 2 ^ (r + 1) + 1
      have hsNext : 0 < sNext := Nat.succ_pos _
      have hprev : thresholdWidth h ℓ.castSucc = 2 ^ (h - (r + 1)) * (s * s) := by
        simp [thresholdWidth, r, s, ho]
      have hcur : thresholdWidth h ℓ.succ = 2 ^ (h - (r + 1)) * sNext := by
        have h0 : (ℓ.1 + 1) % 2 = 0 := by omega
        have hdiv : (ℓ.1 + 1) / 2 = r + 1 := by dsimp [r]; omega
        simp [thresholdWidth, h0, hdiv, sNext]
      let p := g.1 / sNext
      let t := g.1 % sNext
      have hp : p < 2 ^ (h - (r + 1)) := by
        have hlt : g.1 < sNext * 2 ^ (h - (r + 1)) := by
          calc g.1 < thresholdWidth h ℓ.succ := g.2
            _ = 2 ^ (h - (r + 1)) * sNext := hcur
            _ = sNext * 2 ^ (h - (r + 1)) := by ring
        exact Nat.div_lt_of_lt_mul hlt
      (List.finRange s).filterMap fun i =>
        if hcond : i.1 ≤ t ∧ t - i.1 < s then
          let idx := p * (s * s) + i.1 * s + (t - i.1)
          have hidx : idx < thresholdWidth h ℓ.castSucc := by
            rw [hprev]
            have hrem : i.1 * s + (t - i.1) < s * s := by
              have hi1 : i.1 + 1 ≤ s := i.2
              calc i.1 * s + (t - i.1) < i.1 * s + s := Nat.add_lt_add_left hcond.2 _
                _ = (i.1 + 1) * s := by ring
                _ ≤ s * s := Nat.mul_le_mul_right s hi1
            have hp1 : p + 1 ≤ 2 ^ (h - (r + 1)) := hp
            calc p * (s * s) + i.1 * s + (t - i.1)
                = p * (s * s) + (i.1 * s + (t - i.1)) := by omega
              _ < p * (s * s) + s * s := Nat.add_lt_add_left hrem _
              _ = (p + 1) * (s * s) := by ring
              _ ≤ 2 ^ (h - (r + 1)) * (s * s) := Nat.mul_le_mul_right (s * s) hp1
          some ⟨idx, hidx⟩
        else none
    else []
  output := ⟨k, by
    have hW : thresholdWidth h (Fin.last (2 * h)) = 2 ^ h + 1 := by
      simp [thresholdWidth, Fin.last]
    rw [hW]
    omega⟩

/-- `atLeastCircuit` is strictly monotone (contains zero negated input literals). -/
theorem atLeastCircuit_isMonotone (h k : Nat) (hk : k ≤ 2 ^ h) :
    IsMonotoneSAC (atLeastCircuit h k hk) := by
  intro g
  dsimp [atLeastCircuit]
  split_ifs <;> simp [SACBase.isMonotone]

/-- Even-layer invariant for `atLeastCircuit`: at layer `2*r`, gate `(p, t)` is `true` iff the
`p`-th block of `2^r` inputs contains at least `t` `true` bits. -/
theorem atLeastCircuit_invariant (h k : Nat) (hk : k ≤ 2 ^ h) (x : Fin (2 ^ h) → Bool) :
    ∀ (r : Nat) (hr : r ≤ h) (p : Nat) (hp : p < 2 ^ (h - r)) (t : Nat) (ht : t ≤ 2 ^ r),
      have hℓ : 2 * r < (atLeastCircuit h k hk).depth + 1 := by dsimp [atLeastCircuit]; omega
      have hidx : p * (2 ^ r + 1) + t < (atLeastCircuit h k hk).width ⟨2 * r, hℓ⟩ := by
        have hW : (atLeastCircuit h k hk).width ⟨2 * r, hℓ⟩ = 2 ^ (h - r) * (2 ^ r + 1) := by
          simp [atLeastCircuit, thresholdWidth]
        rw [hW]
        have hp1 : p + 1 ≤ 2 ^ (h - r) := hp
        calc p * (2 ^ r + 1) + t < p * (2 ^ r + 1) + (2 ^ r + 1) := by omega
          _ = (p + 1) * (2 ^ r + 1) := by ring
          _ ≤ 2 ^ (h - r) * (2 ^ r + 1) := Nat.mul_le_mul_right _ hp1
      have hrange : p * 2 ^ r + 2 ^ r ≤ 2 ^ h := by
        have hp1 : p + 1 ≤ 2 ^ (h - r) := hp
        calc p * 2 ^ r + 2 ^ r = (p + 1) * 2 ^ r := by ring
          _ ≤ 2 ^ (h - r) * 2 ^ r := Nat.mul_le_mul_right _ hp1
          _ = 2 ^ h := by rw [← Nat.pow_add, Nat.sub_add_cancel hr]
      evalLayer (atLeastCircuit h k hk) x ⟨2 * r, hℓ⟩ ⟨p * (2 ^ r + 1) + t, hidx⟩ = true ↔
        t ≤ countTrueRange x (p * 2 ^ r) (2 ^ r) hrange := by
  intro r
  induction r with
  | zero =>
      intro hr p hp t ht
      have hℓ : 2 * 0 < (atLeastCircuit h k hk).depth + 1 := by dsimp [atLeastCircuit]; omega
      have hp' : p < 2 ^ h := by simpa using hp
      have hdiv : (p * 2 + t) / 2 = p := by omega
      have hmod : (p * 2 + t) % 2 = t := by omega
      change evalBase x ((atLeastCircuit h k hk).base ⟨p * (2 ^ 0 + 1) + t, _⟩) = true ↔ _
      dsimp only [atLeastCircuit]
      have h1 : (p * (2 ^ 0 + 1) + t) / 2 = p := by simpa using hdiv
      have h2 : (p * (2 ^ 0 + 1) + t) % 2 = t := by simpa using hmod
      rw [h1, h2]
      simp only [hp', ↓reduceDIte]
      have hcnt : countTrueRange x (p * 1) 1 (by omega) =
          if x ⟨p, hp'⟩ = true then 1 else 0 := by
        unfold countTrueRange
        by_cases hxp : x ⟨p, hp'⟩ = true
        · have hf : ((Finset.univ : Finset (Fin 1)).filter
              fun j => x ⟨p * 1 + j.1, by omega⟩ = true) = Finset.univ := by
            ext ⟨j, hj⟩
            have hj0 : j = 0 := by omega
            subst hj0
            simp [hxp]
          rw [hf]
          simp [hxp]
        · have hf : ((Finset.univ : Finset (Fin 1)).filter
              fun j => x ⟨p * 1 + j.1, by omega⟩ = true) = ∅ := by
            ext ⟨j, hj⟩
            have hj0 : j = 0 := by omega
            subst hj0
            simp [hxp]
          rw [hf]
          simp [hxp]
      simp only [Nat.pow_zero]
      rw [hcnt]
      by_cases ht0 : t = 0
      · subst ht0; simp [evalBase]
      · have ht1 : t = 1 := by omega
        subst ht1
        simp only [one_ne_zero, ↓reduceIte, evalBase]
        cases hx : x ⟨p, hp'⟩ <;> simp
  | succ r ih =>
      intro hr p hp t ht
      let C := atLeastCircuit h k hk
      let s := 2 ^ r + 1
      let sNext := 2 ^ (r + 1) + 1
      have hs : 0 < s := Nat.succ_pos _
      have hsNext : 0 < sNext := Nat.succ_pos _
      have hpow : 2 * 2 ^ (h - (r + 1)) = 2 ^ (h - r) := by
        have heq : h - r = (h - (r + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ]; ring
      let ℓAnd : Fin C.depth := ⟨2 * r, by dsimp [C, atLeastCircuit]; omega⟩
      let ℓOr : Fin C.depth := ⟨2 * r + 1, by dsimp [C, atLeastCircuit]; omega⟩
      have hAndKind : C.kind ℓAnd = .andLayer := by
        dsimp [C, atLeastCircuit, ℓAnd]; simp
      have hOrKind : C.kind ℓOr = .orLayer := by
        dsimp [C, atLeastCircuit, ℓOr]
        have : (2 * r + 1) % 2 = 1 := by omega
        simp [this]
      have hℓOrSucc : (⟨2 * (r + 1), by dsimp [C, atLeastCircuit]; omega⟩ : Fin (C.depth + 1)) =
          ℓOr.succ := by ext; dsimp [ℓOr]; omega
      have hℓAndSucc : ℓOr.castSucc = ℓAnd.succ := by ext; dsimp [ℓOr, ℓAnd]
      have hWOrPrev : C.width ℓOr.castSucc = 2 ^ (h - (r + 1)) * (s * s) := by
        dsimp [C, atLeastCircuit, thresholdWidth, ℓOr]
        have h1 : (2 * r + 1) % 2 = 1 := by omega
        have h2 : (2 * r + 1) / 2 = r := by omega
        simp [h1, h2, s]
      have hWAndPrev : C.width ℓAnd.castSucc = 2 ^ (h - r) * s := by
        dsimp [C, atLeastCircuit, thresholdWidth, ℓAnd]; simp [s]
      have hdivP : (p * sNext + t) / sNext = p := by
        rw [Nat.mul_comm p sNext, Nat.mul_add_div hsNext,
          Nat.div_eq_of_lt (by dsimp [sNext]; omega), Nat.add_zero]
      have hmodT : (p * sNext + t) % sNext = t := by
        rw [Nat.mul_comm p sNext, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by dsimp [sNext]; omega)]
      -- Characterize each `AND`-layer gate `(p, i, j)` via IH on left & right child blocks.
      have hAndGate : ∀ (i j : Nat) (hi : i ≤ 2 ^ r) (hj : j ≤ 2 ^ r),
          have hidxA : p * (s * s) + i * s + j < C.width ℓOr.castSucc := by
            rw [hWOrPrev]
            have hrem : i * s + j < s * s := by
              calc i * s + j < i * s + s := by dsimp [s]; omega
                _ = (i + 1) * s := by ring
                _ ≤ s * s := Nat.mul_le_mul_right s (by dsimp [s]; omega)
            calc p * (s * s) + i * s + j = p * (s * s) + (i * s + j) := by omega
              _ < p * (s * s) + s * s := Nat.add_lt_add_left hrem _
              _ = (p + 1) * (s * s) := by ring
              _ ≤ 2 ^ (h - (r + 1)) * (s * s) := Nat.mul_le_mul_right _ hp
          evalLayer C x ℓOr.castSucc ⟨p * (s * s) + i * s + j, hidxA⟩ = true ↔
            i ≤ countTrueRange x ((2 * p) * 2 ^ r) (2 ^ r) (by
                have h2p : 2 * p + 1 ≤ 2 ^ (h - r) := by omega
                calc (2 * p) * 2 ^ r + 2 ^ r = (2 * p + 1) * 2 ^ r := by ring
                  _ ≤ 2 ^ (h - r) * 2 ^ r := Nat.mul_le_mul_right _ h2p
                  _ = 2 ^ h := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]) ∧
            j ≤ countTrueRange x ((2 * p + 1) * 2 ^ r) (2 ^ r) (by
                have h2p : 2 * p + 1 + 1 ≤ 2 ^ (h - r) := by omega
                calc (2 * p + 1) * 2 ^ r + 2 ^ r = (2 * p + 1 + 1) * 2 ^ r := by ring
                  _ ≤ 2 ^ (h - r) * 2 ^ r := Nat.mul_le_mul_right _ h2p
                  _ = 2 ^ h := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]) := by
        intro i j hi hj hidxA
        have hidxA' : p * (s * s) + i * s + j < C.width ℓAnd.succ := hℓAndSucc ▸ hidxA
        have hcastVal : evalLayer C x ℓOr.castSucc ⟨p * (s * s) + i * s + j, hidxA⟩ =
            evalLayer C x ℓAnd.succ ⟨p * (s * s) + i * s + j, hidxA'⟩ := by
          cases hℓAndSucc; rfl
        rw [hcastVal, evalLayer_succ_and C x ℓAnd hAndKind]
        have hrem : i * s + j < s * s := by
          calc i * s + j < i * s + s := by dsimp [s]; omega
            _ = (i + 1) * s := by ring
            _ ≤ s * s := Nat.mul_le_mul_right s (by dsimp [s]; omega)
        have hss : 0 < s * s := Nat.mul_pos hs hs
        have hdivSS : (p * (s * s) + i * s + j) / (s * s) = p := by
          have heq : p * (s * s) + i * s + j = (s * s) * p + (i * s + j) := by ring
          rw [heq, Nat.mul_add_div hss, Nat.div_eq_of_lt hrem, Nat.add_zero]
        have hmodSS : (p * (s * s) + i * s + j) % (s * s) = i * s + j := by
          have heq : p * (s * s) + i * s + j = (s * s) * p + (i * s + j) := by ring
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        have hdivS : (i * s + j) / s = i := by
          rw [Nat.mul_comm i s, Nat.mul_add_div hs,
            Nat.div_eq_of_lt (by dsimp [s]; omega), Nat.add_zero]
        have hmodS : (i * s + j) % s = j := by
          rw [Nat.mul_comm i s, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by dsimp [s]; omega)]
        have hInputs : C.andInputs ℓAnd ⟨p * (s * s) + i * s + j, hidxA'⟩ =
            (⟨(2 * p) * s + i, by
                rw [hWAndPrev]
                have h2p : 2 * p + 1 ≤ 2 ^ (h - r) := by omega
                calc (2 * p) * s + i < (2 * p) * s + s := by dsimp [s]; omega
                  _ = (2 * p + 1) * s := by ring
                  _ ≤ 2 ^ (h - r) * s := Nat.mul_le_mul_right _ h2p⟩,
             ⟨(2 * p + 1) * s + j, by
                rw [hWAndPrev]
                have h2p : 2 * p + 1 + 1 ≤ 2 ^ (h - r) := by omega
                calc (2 * p + 1) * s + j < (2 * p + 1) * s + s := by dsimp [s]; omega
                  _ = (2 * p + 1 + 1) * s := by ring
                  _ ≤ 2 ^ (h - r) * s := Nat.mul_le_mul_right _ h2p⟩) := by
          dsimp [C, atLeastCircuit, ℓAnd]
          simp only [Nat.mul_mod_right, ↓reduceDIte]
          ext
          · simp only [Nat.mul_div_right _ (by decide : 0 < 2), s, hdivSS]
            rw [hmodSS, hdivS]
          · simp only [Nat.mul_div_right _ (by decide : 0 < 2), s, hdivSS]
            rw [hmodSS, hmodS]
        rw [hInputs]
        dsimp only
        rw [Bool.and_eq_true]
        have ihL := ih (by omega) (2 * p) (by omega) i hi
        have ihR := ih (by omega) (2 * p + 1) (by omega) j hj
        exact and_congr ihL ihR
      -- Now evaluate the `OR` layer at `ℓOr.succ` and match with `countTrueRange_split`!
      have hidxG : p * sNext + t < C.width ℓOr.succ := by
        have hW : C.width ℓOr.succ = 2 ^ (h - (r + 1)) * sNext := by
          dsimp [C, atLeastCircuit, thresholdWidth, ℓOr]
          have h0 : (2 * r + 1 + 1) % 2 = 0 := by omega
          have hd : (2 * r + 1 + 1) / 2 = r + 1 := by omega
          simp [h0, hd, sNext]
        rw [hW]
        calc p * sNext + t < p * sNext + sNext := by dsimp [sNext]; omega
          _ = (p + 1) * sNext := by ring
          _ ≤ 2 ^ (h - (r + 1)) * sNext := Nat.mul_le_mul_right _ hp
      change evalLayer C x ℓOr.succ ⟨p * sNext + t, hidxG⟩ = true ↔ _
      rw [evalLayer_succ_or C x ℓOr hOrKind]
      rw [List.any_eq_true]
      -- Simplify `C.orInputs ℓOr`
      have hOrMem : ∀ u : Fin (C.width ℓOr.castSucc),
          u ∈ C.orInputs ℓOr ⟨p * sNext + t, hidxG⟩ ↔
            ∃ (i : Fin s), i.1 ≤ t ∧ t - i.1 < s ∧ u.1 = p * (s * s) + i.1 * s + (t - i.1) := by
        intro u
        have hd : (2 * r + 1) / 2 = r := by omega
        have hdiv' : (p * sNext + t) / (2 ^ ((2 * r + 1) / 2 + 1) + 1) = p := by
          rw [hd]; exact hdivP
        have hmod' : (p * sNext + t) % (2 ^ ((2 * r + 1) / 2 + 1) + 1) = t := by
          rw [hd]; exact hmodT
        have hOrDef : C.orInputs ℓOr ⟨p * sNext + t, hidxG⟩ =
            (List.finRange (2 ^ ((2 * r + 1) / 2) + 1)).filterMap (fun i =>
              if hcond : i.1 ≤ (p * sNext + t) % (2 ^ ((2 * r + 1) / 2 + 1) + 1) ∧
                  (p * sNext + t) % (2 ^ ((2 * r + 1) / 2 + 1) + 1) - i.1 <
                    2 ^ ((2 * r + 1) / 2) + 1 then
                some ⟨(p * sNext + t) / (2 ^ ((2 * r + 1) / 2 + 1) + 1) *
                    ((2 ^ ((2 * r + 1) / 2) + 1) * (2 ^ ((2 * r + 1) / 2) + 1)) +
                    i.1 * (2 ^ ((2 * r + 1) / 2) + 1) +
                    ((p * sNext + t) % (2 ^ ((2 * r + 1) / 2 + 1) + 1) - i.1), by
                      rcases i with ⟨iv, hiv⟩
                      dsimp only at hcond ⊢
                      rw [hmod', hd] at hcond
                      rw [hWOrPrev, hdiv', hmod', hd]
                      rw [hd] at hiv
                      have hrem : iv * s + (t - iv) < s * s := by
                        calc iv * s + (t - iv) < iv * s + s := Nat.add_lt_add_left hcond.2 _
                          _ = (iv + 1) * s := by ring
                          _ ≤ s * s := Nat.mul_le_mul_right s hiv
                      calc p * (s * s) + iv * s + (t - iv)
                          = p * (s * s) + (iv * s + (t - iv)) := by omega
                        _ < p * (s * s) + s * s := Nat.add_lt_add_left hrem _
                        _ = (p + 1) * (s * s) := by ring
                        _ ≤ 2 ^ (h - (r + 1)) * (s * s) := Nat.mul_le_mul_right _ hp⟩
              else none) := by
          dsimp [C, atLeastCircuit, ℓOr]
          have ho : (2 * r + 1) % 2 = 1 := by omega
          simp only [ho, ↓reduceDIte]
        rw [hOrDef, List.mem_filterMap]
        constructor
        · rintro ⟨⟨iv, hiv⟩, _, hsome⟩
          dsimp only at hsome
          have hiLt : iv < s := by rw [hd] at hiv; exact hiv
          split_ifs at hsome with hcond
          cases hsome
          rw [hmod', hd] at hcond
          refine ⟨⟨iv, hiLt⟩, hcond.1, hcond.2, ?_⟩
          dsimp only
          rw [hdiv', hmod', hd]
        · rintro ⟨⟨iv, hiv⟩, hi1, hi2, huEq⟩
          dsimp only at hi1 hi2 huEq
          have hiLt : iv < 2 ^ ((2 * r + 1) / 2) + 1 := by rw [hd]; exact hiv
          refine ⟨⟨iv, hiLt⟩, List.mem_finRange _, ?_⟩
          dsimp only
          have hcond : iv ≤ (p * sNext + t) % (2 ^ ((2 * r + 1) / 2 + 1) + 1) ∧
              (p * sNext + t) % (2 ^ ((2 * r + 1) / 2 + 1) + 1) - iv <
                2 ^ ((2 * r + 1) / 2) + 1 := by
            rw [hmod', hd]; exact ⟨hi1, hi2⟩
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
          congr 1
          ext
          dsimp only
          rw [hdiv', hmod', hd]
          exact huEq.symm
      have hRangeSplit :
          countTrueRange x (p * 2 ^ (r + 1)) (2 ^ (r + 1)) (by
              have hp1 : p + 1 ≤ 2 ^ (h - (r + 1)) := hp
              calc p * 2 ^ (r + 1) + 2 ^ (r + 1) = (p + 1) * 2 ^ (r + 1) := by ring
                _ ≤ 2 ^ (h - (r + 1)) * 2 ^ (r + 1) := Nat.mul_le_mul_right _ hp1
                _ = 2 ^ h := by rw [← Nat.pow_add, Nat.sub_add_cancel hr]) =
            countTrueRange x ((2 * p) * 2 ^ r) (2 ^ r) (by
                have h2p : 2 * p + 1 ≤ 2 ^ (h - r) := by omega
                calc (2 * p) * 2 ^ r + 2 ^ r = (2 * p + 1) * 2 ^ r := by ring
                  _ ≤ 2 ^ (h - r) * 2 ^ r := Nat.mul_le_mul_right _ h2p
                  _ = 2 ^ h := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]) +
            countTrueRange x ((2 * p + 1) * 2 ^ r) (2 ^ r) (by
                have h2p : 2 * p + 1 + 1 ≤ 2 ^ (h - r) := by omega
                calc (2 * p + 1) * 2 ^ r + 2 ^ r = (2 * p + 1 + 1) * 2 ^ r := by ring
                  _ ≤ 2 ^ (h - r) * 2 ^ r := Nat.mul_le_mul_right _ h2p
                  _ = 2 ^ h := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]) := by
        have hpow2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
        have hst1 : p * 2 ^ (r + 1) = (2 * p) * 2 ^ r := by ring
        have hst2 : (2 * p) * 2 ^ r + 2 ^ r = (2 * p + 1) * 2 ^ r := by ring
        convert countTrueRange_split x ((2 * p) * 2 ^ r) (2 ^ r) (by
            have hp1 : p + 1 ≤ 2 ^ (h - (r + 1)) := hp
            calc (2 * p) * 2 ^ r + (2 ^ r + 2 ^ r) = (p + 1) * 2 ^ (r + 1) := by ring
              _ ≤ 2 ^ (h - (r + 1)) * 2 ^ (r + 1) := Nat.mul_le_mul_right _ hp1
              _ = 2 ^ h := by rw [← Nat.pow_add, Nat.sub_add_cancel hr]) using 1
        · unfold countTrueRange
          have hboundA : ∀ q : Fin (2 ^ (r + 1)), p * 2 ^ (r + 1) + q.1 < 2 ^ h := by
            intro q
            have hp1 : p + 1 ≤ 2 ^ (h - (r + 1)) := hp
            calc p * 2 ^ (r + 1) + q.1 < p * 2 ^ (r + 1) + 2 ^ (r + 1) :=
                  Nat.add_lt_add_left q.2 _
              _ = (p + 1) * 2 ^ (r + 1) := by ring
              _ ≤ 2 ^ (h - (r + 1)) * 2 ^ (r + 1) := Nat.mul_le_mul_right _ hp1
              _ = 2 ^ h := by rw [← Nat.pow_add, Nat.sub_add_cancel hr]
          have hboundB : ∀ q : Fin (2 ^ r + 2 ^ r), (2 * p) * 2 ^ r + q.1 < 2 ^ h := by
            intro q
            have hlt : q.1 < 2 ^ (r + 1) := by omega
            have := hboundA ⟨q.1, hlt⟩
            rw [← hst1]; exact this
          refine Finset.card_bij (fun (q : Fin (2 ^ (r + 1))) _ => ⟨q.1, by omega⟩) ?_ ?_ ?_
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            have hfin : (⟨(2 * p) * 2 ^ r + q.1, hboundB ⟨q.1, by omega⟩⟩ : Fin (2 ^ h)) =
                ⟨p * 2 ^ (r + 1) + q.1, hboundA q⟩ := by ext; dsimp; rw [hst1]
            rw [hfin]; exact hq
          · intro a _ b _ hab
            exact Fin.ext (congrArg (fun x : Fin (2 ^ r + 2 ^ r) => x.1) hab)
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            refine ⟨⟨q.1, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hfin : (⟨p * 2 ^ (r + 1) + q.1, hboundA ⟨q.1, by omega⟩⟩ : Fin (2 ^ h)) =
                ⟨(2 * p) * 2 ^ r + q.1, hboundB q⟩ := by ext; dsimp; rw [hst1]
            rw [hfin]; exact hq
        · congr 1
          unfold countTrueRange
          have hboundC : ∀ q : Fin (2 ^ r), (2 * p + 1) * 2 ^ r + q.1 < 2 ^ h := by
            intro q
            have h2p : 2 * p + 1 + 1 ≤ 2 ^ (h - r) := by omega
            calc (2 * p + 1) * 2 ^ r + q.1 < (2 * p + 1) * 2 ^ r + 2 ^ r :=
                  Nat.add_lt_add_left q.2 _
              _ = (2 * p + 1 + 1) * 2 ^ r := by ring
              _ ≤ 2 ^ (h - r) * 2 ^ r := Nat.mul_le_mul_right _ h2p
              _ = 2 ^ h := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have hboundD : ∀ q : Fin (2 ^ r), (2 * p) * 2 ^ r + 2 ^ r + q.1 < 2 ^ h := by
            intro q; rw [hst2]; exact hboundC q
          refine Finset.card_bij (fun (q : Fin (2 ^ r)) _ => q) ?_ ?_ ?_
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            have hfin : (⟨(2 * p) * 2 ^ r + 2 ^ r + q.1, hboundD q⟩ : Fin (2 ^ h)) =
                ⟨(2 * p + 1) * 2 ^ r + q.1, hboundC q⟩ := by ext; dsimp; rw [hst2]
            rw [hfin]; exact hq
          · intro _ _ _ _ hab; exact hab
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            refine ⟨q, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hfin : (⟨(2 * p + 1) * 2 ^ r + q.1, hboundC q⟩ : Fin (2 ^ h)) =
                ⟨(2 * p) * 2 ^ r + 2 ^ r + q.1, hboundD q⟩ := by ext; dsimp; rw [hst2]
            rw [hfin]; exact hq
      have haLe : ∀ hA, countTrueRange x ((2 * p) * 2 ^ r) (2 ^ r) hA ≤ 2 ^ r := by
        intro hA
        unfold countTrueRange
        calc ((Finset.univ : Finset (Fin (2 ^ r))).filter _).card
            ≤ (Finset.univ : Finset (Fin (2 ^ r))).card := Finset.card_filter_le _ _
          _ = 2 ^ r := by simp
      have hbLe : ∀ hB, countTrueRange x ((2 * p + 1) * 2 ^ r) (2 ^ r) hB ≤ 2 ^ r := by
        intro hB
        unfold countTrueRange
        calc ((Finset.univ : Finset (Fin (2 ^ r))).filter _).card
            ≤ (Finset.univ : Finset (Fin (2 ^ r))).card := Finset.card_filter_le _ _
          _ = 2 ^ r := by simp
      rw [hRangeSplit, le_add_iff_exists_split (haLe _) (hbLe _)]
      constructor
      · rintro ⟨u, huMem, huVal⟩
        obtain ⟨i, hi1, hi2, huEq⟩ := (hOrMem u).mp huMem
        have hiLe : i.1 ≤ 2 ^ r := Nat.le_of_lt_succ i.2
        have hjLe : t - i.1 ≤ 2 ^ r := Nat.le_of_lt_succ hi2
        have huFin : u = ⟨p * (s * s) + i.1 * s + (t - i.1), by
            rw [← huEq]; exact u.2⟩ := Fin.ext huEq
        rw [huFin] at huVal
        have hpair := (hAndGate i.1 (t - i.1) hiLe hjLe).mp huVal
        exact ⟨i.1, t - i.1, hiLe, hjLe, by omega, hpair.1, hpair.2⟩
      · rintro ⟨i, j, hi, hj, hij, h1, h2⟩
        have hjEq : j = t - i := by omega
        subst hjEq
        have hidxA : p * (s * s) + i * s + (t - i) < C.width ℓOr.castSucc := by
          rw [hWOrPrev]
          have hrem : i * s + (t - i) < s * s := by
            calc i * s + (t - i) < i * s + s := by dsimp [s]; omega
              _ = (i + 1) * s := by ring
              _ ≤ s * s := Nat.mul_le_mul_right s (by dsimp [s]; omega)
          calc p * (s * s) + i * s + (t - i) = p * (s * s) + (i * s + (t - i)) := by omega
            _ < p * (s * s) + s * s := Nat.add_lt_add_left hrem _
            _ = (p + 1) * (s * s) := by ring
            _ ≤ 2 ^ (h - (r + 1)) * (s * s) := Nat.mul_le_mul_right _ hp
        refine ⟨⟨p * (s * s) + i * s + (t - i), hidxA⟩, ?_, ?_⟩
        · exact (hOrMem _).mpr ⟨⟨i, by dsimp [s]; omega⟩, by dsimp only; omega, by dsimp [s]; omega, rfl⟩
        · exact (hAndGate i (t - i) hi hj).mpr ⟨h1, h2⟩

/-- **Monotone `ATLEAST_k` Threshold Correctness:** The negation-free `SACCircuit`
`atLeastCircuit h k hk` of depth `2 * h` evaluates to `true` iff at least `k` of the `2^h` input
bits are `true`. -/
theorem evalSAC_atLeastCircuit (h k : Nat) (hk : k ≤ 2 ^ h) (x : Fin (2 ^ h) → Bool) :
    evalSAC (atLeastCircuit h k hk) x = true ↔ k ≤ countTrue x := by
  have hinv := atLeastCircuit_invariant h k hk x h (le_refl h) 0 (by simp) k hk
  have hcnt : countTrueRange x (0 * 2 ^ h) (2 ^ h) (by simp) = countTrue x := by
    unfold countTrueRange countTrue
    simp
  simp only [Nat.zero_mul, Nat.zero_add] at hinv hcnt
  rw [hcnt] at hinv
  exact hinv

/-! ## Section 6: Surface-Pair / `LOGCFL` Derivation Systems and `SAC¹ ⊆ LOGCFL` (Direction A) -/

/-- A concrete finite hypergraph / realizable-pair derivation system on `V` items (`Fin V`),
modelling the surface-configuration pair transitions of a log-space auxiliary pushdown automaton
(`NAuxPDA(log n, poly)` / `LOGCFL`). -/
structure SurfaceSystem (V : Nat) where
  base : Fin V → Bool
  unary : Fin V → Fin V → Bool
  binary : Fin V → Fin V → Fin V → Bool

/-- Explicit derivation tree witnessing derivability of an item `v : Fin V` in a `SurfaceSystem`. -/
inductive DerivTree {V : Nat} (S : SurfaceSystem V) : Fin V → Type where
  | leaf (v : Fin V) (hb : S.base v = true) : DerivTree S v
  | unary (v u : Fin V) (hu : S.unary v u = true) (t : DerivTree S u) : DerivTree S v
  | binary (v u₁ u₂ : Fin V) (hb : S.binary v u₁ u₂ = true)
      (t₁ : DerivTree S u₁) (t₂ : DerivTree S u₂) : DerivTree S v

/-- Number of nodes (tree size) in a derivation tree (`≥ 1`). -/
def DerivTree.size {V : Nat} {S : SurfaceSystem V} : {v : Fin V} → DerivTree S v → Nat
  | _, .leaf _ _ => 1
  | _, .unary _ _ _ t => 1 + t.size
  | _, .binary _ _ _ _ t₁ t₂ => 1 + t₁.size + t₂.size

/-- Every derivation tree has strictly positive size. -/
theorem DerivTree.size_pos {V : Nat} {S : SurfaceSystem V} {v : Fin V} (t : DerivTree S v) :
    0 < t.size := by
  cases t <;> simp [DerivTree.size]

/-- Explicit 1-hole derivation context from root `v` to a distinguished hole item `w`. -/
inductive DerivCtx {V : Nat} (S : SurfaceSystem V) : Fin V → Fin V → Type where
  | hole (v : Fin V) : DerivCtx S v v
  | unaryC (v u w : Fin V) (hu : S.unary v u = true) (c : DerivCtx S u w) : DerivCtx S v w
  | binaryL (v u₁ u₂ w : Fin V) (hb : S.binary v u₁ u₂ = true)
      (c₁ : DerivCtx S u₁ w) (t₂ : DerivTree S u₂) : DerivCtx S v w
  | binaryR (v u₁ u₂ w : Fin V) (hb : S.binary v u₁ u₂ = true)
      (t₁ : DerivTree S u₁) (c₂ : DerivCtx S u₂ w) : DerivCtx S v w

/-- Number of non-hole nodes in a 1-hole derivation context (`0` for the trivial hole). -/
def DerivCtx.size {V : Nat} {S : SurfaceSystem V} : {v w : Fin V} → DerivCtx S v w → Nat
  | _, _, .hole _ => 0
  | _, _, .unaryC _ _ _ _ c => 1 + c.size
  | _, _, .binaryL _ _ _ _ _ c₁ t₂ => 1 + c₁.size + t₂.size
  | _, _, .binaryR _ _ _ _ _ t₁ c₂ => 1 + t₁.size + c₂.size

/-- Plugs a derivation tree for `w` into a 1-hole context `v ⇝ w`, yielding a derivation tree
for `v`. -/
def DerivCtx.plug {V : Nat} {S : SurfaceSystem V} :
    {v w : Fin V} → DerivCtx S v w → DerivTree S w → DerivTree S v
  | _, _, .hole _, t => t
  | _, _, .unaryC v u _ hu c, t => .unary v u hu (c.plug t)
  | _, _, .binaryL v u₁ u₂ _ hb c₁ t₂, t => .binary v u₁ u₂ hb (c₁.plug t) t₂
  | _, _, .binaryR v u₁ u₂ _ hb t₁ c₂, t => .binary v u₁ u₂ hb t₁ (c₂.plug t)

/-- Composes two 1-hole contexts `v ⇝ u` and `u ⇝ w` into a 1-hole context `v ⇝ w`. -/
def DerivCtx.comp {V : Nat} {S : SurfaceSystem V} :
    {v u w : Fin V} → DerivCtx S v u → DerivCtx S u w → DerivCtx S v w
  | _, _, _, .hole _, c₂ => c₂
  | _, _, _, .unaryC v u' _ hu c₁, c₂ => .unaryC v u' _ hu (c₁.comp c₂)
  | _, _, _, .binaryL v u₁ u₂ _ hb c₁ t₂, c₂ => .binaryL v u₁ u₂ _ hb (c₁.comp c₂) t₂
  | _, _, _, .binaryR v u₁ u₂ _ hb t₁ c₁, c₂ => .binaryR v u₁ u₂ _ hb t₁ (c₁.comp c₂)

/-- Plugging a tree into a context adds their sizes exactly. -/
theorem DerivCtx.plug_size {V : Nat} {S : SurfaceSystem V} {v w : Fin V}
    (c : DerivCtx S v w) (t : DerivTree S w) :
    (c.plug t).size = c.size + t.size := by
  induction c with
  | hole _ => simp [DerivCtx.plug, DerivCtx.size]
  | unaryC _ _ _ _ _ ih => simp [DerivCtx.plug, DerivCtx.size, DerivTree.size, ih]; omega
  | binaryL _ _ _ _ _ _ _ ih => simp [DerivCtx.plug, DerivCtx.size, DerivTree.size, ih]; omega
  | binaryR _ _ _ _ _ _ _ ih => simp [DerivCtx.plug, DerivCtx.size, DerivTree.size, ih]; omega

/-- Composing two contexts adds their sizes exactly. -/
theorem DerivCtx.comp_size {V : Nat} {S : SurfaceSystem V} {v u w : Fin V}
    (c₁ : DerivCtx S v u) (c₂ : DerivCtx S u w) :
    (c₁.comp c₂).size = c₁.size + c₂.size := by
  induction c₁ with
  | hole _ => simp [DerivCtx.comp, DerivCtx.size]
  | unaryC _ _ _ _ _ ih => simp [DerivCtx.comp, DerivCtx.size, ih]; omega
  | binaryL _ _ _ _ _ _ _ ih => simp [DerivCtx.comp, DerivCtx.size, ih]; omega
  | binaryR _ _ _ _ _ _ _ ih => simp [DerivCtx.comp, DerivCtx.size, ih]; omega

/-- Propositional derivability of item `v` in `S` (ignoring tree size). -/
def Derivable {V : Nat} (S : SurfaceSystem V) (v : Fin V) : Prop :=
  Nonempty (DerivTree S v)

/-- Propositional derivability of item `v` in `S` via a derivation tree of size `≤ B`. -/
def DerivableWithin {V : Nat} (S : SurfaceSystem V) (B : Nat) (v : Fin V) : Prop :=
  ∃ t : DerivTree S v, t.size ≤ B

/-- Propositional existence of a 1-hole derivation context `v ⇝ w` in `S`. -/
def HoleDerivable {V : Nat} (S : SurfaceSystem V) (v w : Fin V) : Prop :=
  Nonempty (DerivCtx S v w)

/-- An input-parameterized `SurfaceSystem` on `n` input bits: only the axiom base rules depend on
the input (via layer-`0` `SACBase n` literals), while unary and binary structural rules are fixed. -/
structure InputSurfaceSystem (n : Nat) where
  numItems : Nat
  items_pos : 0 < numItems
  baseLit : Fin numItems → SACBase n
  unary : Fin numItems → Fin numItems → Bool
  binary : Fin numItems → Fin numItems → Fin numItems → Bool
  target : Fin numItems

/-- Instantiates an `InputSurfaceSystem n` at a concrete input `x : Fin n → Bool`. -/
def InputSurfaceSystem.atInput {n : Nat} (S : InputSurfaceSystem n) (x : Fin n → Bool) :
    SurfaceSystem S.numItems where
  base := fun v => evalBase x (S.baseLit v)
  unary := S.unary
  binary := S.binary

/-- `InLOGCFL L`: language `L` is decided by a polynomial-size family of `InputSurfaceSystem n`
instances with polynomial derivation-tree size bound `B(n)` (unboundedly sound: any derivation
tree of `target` certifies `L x = true`, and every `L x = true` admits a derivation tree of size
`≤ B(n)`). This directly captures `NAuxPDA(log n, poly) = LOGCFL`. -/
def InLOGCFL (L : List Bool → Bool) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, ∃ (S : InputSurfaceSystem n) (B : Nat),
    S.numItems ≤ c * (n + 2) ^ d ∧
    B ≤ c * (n + 2) ^ d ∧
    ∀ (x : List Bool) (hx : x.length = n),
      (L x = true → DerivableWithin (S.atInput (listToInput x hx)) B S.target) ∧
      (Derivable (S.atInput (listToInput x hx)) S.target → L x = true)

/-- `InCoLOGCFL L`: complement of `L` belongs to `InLOGCFL`. -/
def InCoLOGCFL (L : List Bool → Bool) : Prop :=
  InLOGCFL (fun x => !(L x))

/-- Encodes a gate `(ℓ, g)` of `C` into `Fin ((C.depth + 1) * C.maxWidth)`. -/
def encGate {n : Nat} (C : SACCircuit n) (ℓ : Fin (C.depth + 1)) (g : Fin (C.width ℓ)) :
    Fin ((C.depth + 1) * C.maxWidth) :=
  ⟨ℓ.1 * C.maxWidth + g.1, by
    have hg : g.1 < C.maxWidth := Nat.lt_of_lt_of_le g.2 (C.width_le_maxWidth ℓ)
    have hℓ : ℓ.1 + 1 ≤ C.depth + 1 := ℓ.2
    calc ℓ.1 * C.maxWidth + g.1 < ℓ.1 * C.maxWidth + C.maxWidth := Nat.add_lt_add_left hg _
      _ = (ℓ.1 + 1) * C.maxWidth := by ring
      _ ≤ (C.depth + 1) * C.maxWidth := Nat.mul_le_mul_right _ hℓ⟩

/-- **Direction A (`SAC¹ → LOGCFL`):** Compiles any layered `SACCircuit n` into an
`InputSurfaceSystem n` on `(C.depth + 1) * C.maxWidth` items whose `target` is derivable iff
`evalSAC C x = true`, with proof-tree size `≤ 2^(C.depth + 1) - 1`. -/
def sacToSurfaceSystem {n : Nat} (C : SACCircuit n) : InputSurfaceSystem n :=
  let W := C.maxWidth
  let hW := C.maxWidth_pos
  { numItems := (C.depth + 1) * W
    items_pos := Nat.mul_pos (Nat.succ_pos _) hW
    baseLit := fun v =>
      let ℓ := v.1 / W
      let g := v.1 % W
      if h : ℓ = 0 ∧ g < C.width 0 then C.base ⟨g, h.2⟩ else .const false
    unary := fun v u =>
      let ℓv := v.1 / W
      let gv := v.1 % W
      let ℓu := u.1 / W
      let gu := u.1 % W
      if h : ℓu < C.depth ∧ ℓv = ℓu + 1 then
        let ℓ : Fin C.depth := ⟨ℓu, h.1⟩
        if C.kind ℓ = .orLayer then
          if hgv : gv < C.width ℓ.succ then
            if hgu : gu < C.width ℓ.castSucc then
              (C.orInputs ℓ ⟨gv, hgv⟩).contains ⟨gu, hgu⟩
            else false
          else false
        else false
      else false
    binary := fun v u₁ u₂ =>
      let ℓv := v.1 / W
      let gv := v.1 % W
      let ℓ₁ := u₁.1 / W
      let g₁ := u₁.1 % W
      let ℓ₂ := u₂.1 / W
      let g₂ := u₂.1 % W
      if h : ℓ₁ < C.depth ∧ ℓv = ℓ₁ + 1 ∧ ℓ₂ = ℓ₁ then
        let ℓ : Fin C.depth := ⟨ℓ₁, h.1⟩
        if C.kind ℓ = .andLayer then
          if hgv : gv < C.width ℓ.succ then
            let (l, r) := C.andInputs ℓ ⟨gv, hgv⟩
            decide (g₁ = l.1 ∧ g₂ = r.1)
          else false
        else false
      else false
    target := encGate C (Fin.last C.depth) C.output }

/-- Completeness of `sacToSurfaceSystem`: every true gate at layer `ℓ` has a derivation tree of
size `≤ 2^(ℓ + 1) - 1`. -/
theorem sacToSurfaceSystem_complete {n : Nat} (C : SACCircuit n) (x : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ C.depth) (g : Fin (C.width ⟨k, Nat.lt_succ_of_le hk⟩)),
      evalLayer C x ⟨k, Nat.lt_succ_of_le hk⟩ g = true →
      DerivableWithin ((sacToSurfaceSystem C).atInput x) (2 ^ (k + 1) - 1)
        (encGate C ⟨k, Nat.lt_succ_of_le hk⟩ g) := by
  intro k
  induction k with
  | zero =>
      intro _ g hval
      have hW := C.maxWidth_pos
      have hgLt : g.1 < C.maxWidth := Nat.lt_of_lt_of_le g.2 (C.width_le_maxWidth 0)
      have hdiv : (encGate C 0 g).1 / C.maxWidth = 0 := by
        simp [encGate, Nat.div_eq_of_lt hgLt]
      have hmod : (encGate C 0 g).1 % C.maxWidth = g.1 := by
        simp [encGate, Nat.mod_eq_of_lt hgLt]
      have hbase : ((sacToSurfaceSystem C).atInput x).base (encGate C 0 g) = true := by
        dsimp [InputSurfaceSystem.atInput, sacToSurfaceSystem]
        have hc : (encGate C 0 g).1 / C.maxWidth = 0 ∧ (encGate C 0 g).1 % C.maxWidth < C.width 0 :=
          ⟨hdiv, hmod ▸ g.2⟩
        rw [dite_eq_left_of_eq_true (eq_true hc)]
        have hgEq : (⟨(encGate C 0 g).1 % C.maxWidth, hc.2⟩ : Fin (C.width 0)) = g := Fin.ext hmod
        rw [hgEq]
        exact hval
      exact ⟨.leaf _ hbase, by simp [DerivTree.size]⟩
  | succ k ih =>
      intro hk g hval
      let ℓ : Fin C.depth := ⟨k, hk⟩
      have hW := C.maxWidth_pos
      have hgLt : g.1 < C.maxWidth := Nat.lt_of_lt_of_le g.2 (C.width_le_maxWidth ℓ.succ)
      have hdivV : (encGate C ℓ.succ g).1 / C.maxWidth = k + 1 := by
        simp only [encGate, Fin.val_succ, ℓ]
        rw [Nat.mul_comm (k + 1) C.maxWidth, Nat.mul_add_div hW,
          Nat.div_eq_of_lt hgLt, Nat.add_zero]
      have hmodV : (encGate C ℓ.succ g).1 % C.maxWidth = g.1 := by
        simp only [encGate, Fin.val_succ, ℓ]
        rw [Nat.mul_comm (k + 1) C.maxWidth, Nat.mul_add_mod, Nat.mod_eq_of_lt hgLt]
      change evalLayer C x ℓ.succ g = true at hval
      cases hkind : C.kind ℓ with
      | orLayer =>
          rw [evalLayer_succ_or C x ℓ hkind g, List.any_eq_true] at hval
          obtain ⟨u, huMem, huVal⟩ := hval
          obtain ⟨t, htSize⟩ := ih (Nat.le_of_lt hk) u huVal
          have huLt : u.1 < C.maxWidth := Nat.lt_of_lt_of_le u.2 (C.width_le_maxWidth ℓ.castSucc)
          have hdivU : (encGate C ℓ.castSucc u).1 / C.maxWidth = k := by
            simp only [encGate, Fin.val_castSucc, ℓ]
            rw [Nat.mul_comm k C.maxWidth, Nat.mul_add_div hW,
              Nat.div_eq_of_lt huLt, Nat.add_zero]
          have hmodU : (encGate C ℓ.castSucc u).1 % C.maxWidth = u.1 := by
            simp only [encGate, Fin.val_castSucc, ℓ]
            rw [Nat.mul_comm k C.maxWidth, Nat.mul_add_mod, Nat.mod_eq_of_lt huLt]
          have hunary : ((sacToSurfaceSystem C).atInput x).unary
              (encGate C ℓ.succ g) (encGate C ℓ.castSucc u) = true := by
            dsimp [InputSurfaceSystem.atInput, sacToSurfaceSystem]
            have hcond : (encGate C ℓ.castSucc u).1 / C.maxWidth < C.depth ∧
                (encGate C ℓ.succ g).1 / C.maxWidth = (encGate C ℓ.castSucc u).1 / C.maxWidth + 1 := by
              rw [hdivU, hdivV]; exact ⟨hk, rfl⟩
            rw [dite_eq_left_of_eq_true (eq_true hcond)]
            have hℓEq : (⟨(encGate C ℓ.castSucc u).1 / C.maxWidth, hcond.1⟩ : Fin C.depth) = ℓ :=
              Fin.ext hdivU
            have hstep : ∀ (ℓ' : Fin C.depth), ℓ' = ℓ →
                (if C.kind ℓ' = .orLayer then
                  if hgv : (encGate C ℓ.succ g).1 % C.maxWidth < C.width ℓ'.succ then
                    if hgu : (encGate C ℓ.castSucc u).1 % C.maxWidth < C.width ℓ'.castSucc then
                      (C.orInputs ℓ' ⟨(encGate C ℓ.succ g).1 % C.maxWidth, hgv⟩).contains
                        ⟨(encGate C ℓ.castSucc u).1 % C.maxWidth, hgu⟩
                    else false
                  else false
                else false) = true := by
              intro ℓ' hEq
              subst hEq
              have hgv : (encGate C ℓ.succ g).1 % C.maxWidth < C.width ℓ.succ := hmodV ▸ g.2
              have hgu : (encGate C ℓ.castSucc u).1 % C.maxWidth < C.width ℓ.castSucc := hmodU ▸ u.2
              simp only [hkind, ↓reduceIte, hgv, hgu, ↓reduceDIte]
              have hgEq : (⟨(encGate C ℓ.succ g).1 % C.maxWidth, hgv⟩ : Fin (C.width ℓ.succ)) = g :=
                Fin.ext hmodV
              have huEq : (⟨(encGate C ℓ.castSucc u).1 % C.maxWidth, hgu⟩ :
                  Fin (C.width ℓ.castSucc)) = u := Fin.ext hmodU
              rw [hgEq, huEq]
              simpa [List.contains_eq_mem] using huMem
            exact hstep _ hℓEq
          refine ⟨.unary _ _ hunary t, ?_⟩
          simp only [DerivTree.size]
          have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
          have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
          omega
      | andLayer =>
          rw [evalLayer_succ_and C x ℓ hkind g, Bool.and_eq_true] at hval
          let l := (C.andInputs ℓ g).1
          let r := (C.andInputs ℓ g).2
          obtain ⟨t₁, ht₁⟩ := ih (Nat.le_of_lt hk) l hval.1
          obtain ⟨t₂, ht₂⟩ := ih (Nat.le_of_lt hk) r hval.2
          have hlLt : l.1 < C.maxWidth := Nat.lt_of_lt_of_le l.2 (C.width_le_maxWidth ℓ.castSucc)
          have hrLt : r.1 < C.maxWidth := Nat.lt_of_lt_of_le r.2 (C.width_le_maxWidth ℓ.castSucc)
          have hdivL : (encGate C ℓ.castSucc l).1 / C.maxWidth = k := by
            simp only [encGate, Fin.val_castSucc, ℓ]
            rw [Nat.mul_comm k C.maxWidth, Nat.mul_add_div hW,
              Nat.div_eq_of_lt hlLt, Nat.add_zero]
          have hmodL : (encGate C ℓ.castSucc l).1 % C.maxWidth = l.1 := by
            simp only [encGate, Fin.val_castSucc, ℓ]
            rw [Nat.mul_comm k C.maxWidth, Nat.mul_add_mod, Nat.mod_eq_of_lt hlLt]
          have hdivR : (encGate C ℓ.castSucc r).1 / C.maxWidth = k := by
            simp only [encGate, Fin.val_castSucc, ℓ]
            rw [Nat.mul_comm k C.maxWidth, Nat.mul_add_div hW,
              Nat.div_eq_of_lt hrLt, Nat.add_zero]
          have hmodR : (encGate C ℓ.castSucc r).1 % C.maxWidth = r.1 := by
            simp only [encGate, Fin.val_castSucc, ℓ]
            rw [Nat.mul_comm k C.maxWidth, Nat.mul_add_mod, Nat.mod_eq_of_lt hrLt]
          have hbin : ((sacToSurfaceSystem C).atInput x).binary
              (encGate C ℓ.succ g) (encGate C ℓ.castSucc l) (encGate C ℓ.castSucc r) = true := by
            dsimp [InputSurfaceSystem.atInput, sacToSurfaceSystem]
            have hcond : (encGate C ℓ.castSucc l).1 / C.maxWidth < C.depth ∧
                (encGate C ℓ.succ g).1 / C.maxWidth = (encGate C ℓ.castSucc l).1 / C.maxWidth + 1 ∧
                (encGate C ℓ.castSucc r).1 / C.maxWidth = (encGate C ℓ.castSucc l).1 / C.maxWidth := by
              rw [hdivL, hdivV, hdivR]; exact ⟨hk, rfl, rfl⟩
            rw [dite_eq_left_of_eq_true (eq_true hcond)]
            have hℓEq : (⟨(encGate C ℓ.castSucc l).1 / C.maxWidth, hcond.1⟩ : Fin C.depth) = ℓ :=
              Fin.ext hdivL
            have hstep : ∀ (ℓ' : Fin C.depth), ℓ' = ℓ →
                (if C.kind ℓ' = .andLayer then
                  if hgv : (encGate C ℓ.succ g).1 % C.maxWidth < C.width ℓ'.succ then
                    let (l', r') := C.andInputs ℓ' ⟨(encGate C ℓ.succ g).1 % C.maxWidth, hgv⟩
                    decide ((encGate C ℓ.castSucc l).1 % C.maxWidth = l'.1 ∧
                      (encGate C ℓ.castSucc r).1 % C.maxWidth = r'.1)
                  else false
                else false) = true := by
              intro ℓ' hEq
              subst hEq
              have hgv : (encGate C ℓ.succ g).1 % C.maxWidth < C.width ℓ.succ := hmodV ▸ g.2
              simp only [hkind, ↓reduceIte, hgv, ↓reduceDIte]
              have hgEq : (⟨(encGate C ℓ.succ g).1 % C.maxWidth, hgv⟩ : Fin (C.width ℓ.succ)) = g :=
                Fin.ext hmodV
              rw [hgEq, hmodL, hmodR]
              simp [l, r]
            exact hstep _ hℓEq
          refine ⟨.binary _ _ _ hbin t₁ t₂, ?_⟩
          simp only [DerivTree.size]
          have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
          have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
          omega

/-- Unbounded soundness of `sacToSurfaceSystem`: any derivation tree (of arbitrary size) for an
item `v` implies `v` encodes a valid true gate of `C` on input `x`. -/
theorem sacToSurfaceSystem_sound {n : Nat} (C : SACCircuit n) (x : Fin n → Bool) :
    ∀ {v : Fin ((C.depth + 1) * C.maxWidth)} (_t : DerivTree ((sacToSurfaceSystem C).atInput x) v),
      ∃ (ℓ : Fin (C.depth + 1)) (g : Fin (C.width ℓ)),
        v = encGate C ℓ g ∧ evalLayer C x ℓ g = true := by
  intro v t
  have hW := C.maxWidth_pos
  induction t with
  | leaf v hb =>
      dsimp [InputSurfaceSystem.atInput, sacToSurfaceSystem] at hb
      split_ifs at hb with hc
      · refine ⟨0, ⟨v.1 % C.maxWidth, hc.2⟩, ?_, hb⟩
        ext
        simp only [encGate, Fin.val_zero, Nat.zero_mul, Nat.zero_add]
        have hdiv := Nat.div_add_mod v.1 C.maxWidth
        rw [hc.1, Nat.mul_zero, Nat.zero_add] at hdiv
        exact hdiv.symm
      · simp [evalBase] at hb
  | unary v u hu _ ih =>
      obtain ⟨ℓu, gu, huEq, huVal⟩ := ih
      dsimp [InputSurfaceSystem.atInput, sacToSurfaceSystem] at hu
      split_ifs at hu with hc hkind hgv hgu
      · have hguLt : gu.1 < C.maxWidth := Nat.lt_of_lt_of_le gu.2 (C.width_le_maxWidth ℓu)
        have hdivU : u.1 / C.maxWidth = ℓu.1 := by
          rw [huEq]; simp only [encGate]
          rw [Nat.mul_comm ℓu.1 C.maxWidth, Nat.mul_add_div hW,
            Nat.div_eq_of_lt hguLt, Nat.add_zero]
        have hmodU : u.1 % C.maxWidth = gu.1 := by
          rw [huEq]; simp only [encGate]
          rw [Nat.mul_comm ℓu.1 C.maxWidth, Nat.mul_add_mod, Nat.mod_eq_of_lt hguLt]
        let ℓ : Fin C.depth := ⟨u.1 / C.maxWidth, hc.1⟩
        have hℓCast : ℓ.castSucc = ℓu := Fin.ext hdivU
        have hguEq : (⟨u.1 % C.maxWidth, hgu⟩ : Fin (C.width ℓ.castSucc)) =
            (hℓCast ▸ gu : Fin (C.width ℓ.castSucc)) := by
          ext; cases hℓCast; exact hmodU
        refine ⟨ℓ.succ, ⟨v.1 % C.maxWidth, hgv⟩, ?_, ?_⟩
        · ext
          simp only [encGate, Fin.val_succ, ℓ]
          have hdiv := Nat.div_add_mod v.1 C.maxWidth
          rw [hc.2, Nat.mul_comm] at hdiv
          exact hdiv.symm
        · rw [evalLayer_succ_or C x ℓ hkind, List.any_eq_true]
          have hmem : (⟨u.1 % C.maxWidth, hgu⟩ : Fin (C.width ℓ.castSucc)) ∈
              C.orInputs ℓ ⟨v.1 % C.maxWidth, hgv⟩ := by
            simpa [List.contains_eq_mem] using hu
          refine ⟨⟨u.1 % C.maxWidth, hgu⟩, hmem, ?_⟩
          rw [hguEq]
          cases hℓCast
          exact huVal
  | binary v u₁ u₂ hb _ _ ih₁ ih₂ =>
      obtain ⟨ℓ₁, g₁, hu₁Eq, hu₁Val⟩ := ih₁
      obtain ⟨ℓ₂, g₂, hu₂Eq, hu₂Val⟩ := ih₂
      dsimp [InputSurfaceSystem.atInput, sacToSurfaceSystem] at hb
      split_ifs at hb with hc hkind hgv
      · have hg₁Lt : g₁.1 < C.maxWidth := Nat.lt_of_lt_of_le g₁.2 (C.width_le_maxWidth ℓ₁)
        have hg₂Lt : g₂.1 < C.maxWidth := Nat.lt_of_lt_of_le g₂.2 (C.width_le_maxWidth ℓ₂)
        have hdiv₁ : u₁.1 / C.maxWidth = ℓ₁.1 := by
          rw [hu₁Eq]; simp only [encGate]
          rw [Nat.mul_comm ℓ₁.1 C.maxWidth, Nat.mul_add_div hW,
            Nat.div_eq_of_lt hg₁Lt, Nat.add_zero]
        have hmod₁ : u₁.1 % C.maxWidth = g₁.1 := by
          rw [hu₁Eq]; simp only [encGate]
          rw [Nat.mul_comm ℓ₁.1 C.maxWidth, Nat.mul_add_mod, Nat.mod_eq_of_lt hg₁Lt]
        have hdiv₂ : u₂.1 / C.maxWidth = ℓ₂.1 := by
          rw [hu₂Eq]; simp only [encGate]
          rw [Nat.mul_comm ℓ₂.1 C.maxWidth, Nat.mul_add_div hW,
            Nat.div_eq_of_lt hg₂Lt, Nat.add_zero]
        have hmod₂ : u₂.1 % C.maxWidth = g₂.1 := by
          rw [hu₂Eq]; simp only [encGate]
          rw [Nat.mul_comm ℓ₂.1 C.maxWidth, Nat.mul_add_mod, Nat.mod_eq_of_lt hg₂Lt]
        let ℓ : Fin C.depth := ⟨u₁.1 / C.maxWidth, hc.1⟩
        have hℓ₁ : ℓ.castSucc = ℓ₁ := Fin.ext hdiv₁
        have hℓ₂ : ℓ.castSucc = ℓ₂ := Fin.ext (by dsimp [ℓ]; rw [← hc.2.2, hdiv₂])
        simp only [decide_eq_true_eq] at hb
        refine ⟨ℓ.succ, ⟨v.1 % C.maxWidth, hgv⟩, ?_, ?_⟩
        · ext
          simp only [encGate, Fin.val_succ, ℓ]
          have hdiv := Nat.div_add_mod v.1 C.maxWidth
          rw [hc.2.1, Nat.mul_comm] at hdiv
          exact hdiv.symm
        · rw [evalLayer_succ_and C x ℓ hkind, Bool.and_eq_true]
          have hL : (C.andInputs ℓ ⟨v.1 % C.maxWidth, hgv⟩).1 =
              (hℓ₁ ▸ g₁ : Fin (C.width ℓ.castSucc)) := by
            ext; cases hℓ₁; rw [← hb.1, hmod₁]
          have hR : (C.andInputs ℓ ⟨v.1 % C.maxWidth, hgv⟩).2 =
              (hℓ₂ ▸ g₂ : Fin (C.width ℓ.castSucc)) := by
            ext; cases hℓ₂; rw [← hb.2, hmod₂]
          rw [hL, hR]
          cases hℓ₁
          cases hℓ₂
          exact ⟨hu₁Val, hu₂Val⟩

/-- Helper: `2 ^ (c * (Nat.log 2 (n + 1) + 1) + 1) ≤ 2 ^ (c + 1) * (n + 2) ^ c`. -/
theorem pow2_log_poly (c n : Nat) :
    2 ^ (c * (Nat.log 2 (n + 1) + 1) + 1) ≤ 2 ^ (c + 1) * (n + 2) ^ c := by
  have h1 : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 2) := by
    rw [Nat.pow_succ]; omega
  calc 2 ^ (c * (Nat.log 2 (n + 1) + 1) + 1)
      = 2 * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ c := by rw [Nat.pow_succ, Nat.pow_mul]; ring
    _ ≤ 2 * (2 * (n + 2)) ^ c := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h2 c)
    _ = 2 ^ (c + 1) * (n + 2) ^ c := by rw [Nat.mul_pow, Nat.pow_succ]; ring

/-- **Direction A (`SAC¹ ⊆ LOGCFL`):** Every `SAC¹` language is recognized by a polynomial-size
`InputSurfaceSystem` with polynomial derivation-tree size. -/
theorem sac1_subset_logcfl {L : List Bool → Bool} (hL : InSAC1 L) : InLOGCFL L := by
  obtain ⟨c, d, hC⟩ := hL
  let c₀ := max c 1
  let K := (c₀ + 1) * c₀ + 2 ^ (c₀ + 1)
  refine ⟨K, max (d + 1) c₀, fun n => ?_⟩
  obtain ⟨C, hDepth, hSize, hDec⟩ := hC n
  refine ⟨sacToSurfaceSystem C, 2 ^ (C.depth + 1) - 1, ?_, ?_, fun x hx => ?_⟩
  · have hD1 : C.depth + 1 ≤ (c₀ + 1) * (n + 2) := by
      rw [Nat.pow_one] at hDepth
      have hDc : C.depth ≤ c₀ * (Nat.log 2 (n + 1) + 1) :=
        Nat.le_trans hDepth (Nat.mul_le_mul_right _ (Nat.le_max_left c 1))
      have hlog : Nat.log 2 (n + 1) + 1 ≤ n + 2 := by
        have := Nat.log_le_self 2 (n + 1); omega
      nlinarith
    have hWle : C.maxWidth ≤ c₀ * (n + 2) ^ d :=
      Nat.le_trans C.maxWidth_le_size
        (Nat.le_trans hSize (Nat.mul_le_mul_right _ (Nat.le_max_left c 1)))
    change (C.depth + 1) * C.maxWidth ≤ K * (n + 2) ^ max (d + 1) c₀
    calc (C.depth + 1) * C.maxWidth
        ≤ ((c₀ + 1) * (n + 2)) * (c₀ * (n + 2) ^ d) := Nat.mul_le_mul hD1 hWle
      _ = ((c₀ + 1) * c₀) * (n + 2) ^ (d + 1) := by ring
      _ ≤ K * (n + 2) ^ max (d + 1) c₀ :=
          Nat.mul_le_mul (by dsimp [K]; exact Nat.le_add_right _ _)
            (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  · rw [Nat.pow_one] at hDepth
    have hDc : C.depth ≤ c₀ * (Nat.log 2 (n + 1) + 1) :=
      Nat.le_trans hDepth (Nat.mul_le_mul_right _ (Nat.le_max_left c 1))
    calc 2 ^ (C.depth + 1) - 1 ≤ 2 ^ (C.depth + 1) := Nat.sub_le _ _
      _ ≤ 2 ^ (c₀ * (Nat.log 2 (n + 1) + 1) + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2 ^ (c₀ + 1) * (n + 2) ^ c₀ := pow2_log_poly c₀ n
      _ ≤ K * (n + 2) ^ max (d + 1) c₀ :=
          Nat.mul_le_mul (by dsimp [K]; exact Nat.le_add_left _ _)
            (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
  · constructor
    · intro hLx
      have hev : evalSAC C (listToInput x hx) = true := by rw [hDec x hx]; exact hLx
      exact sacToSurfaceSystem_complete C (listToInput x hx) C.depth (le_refl C.depth) C.output hev
    · rintro ⟨t⟩
      obtain ⟨ℓ, g, hEq, hVal⟩ := sacToSurfaceSystem_sound C (listToInput x hx) t
      have hW := C.maxWidth_pos
      have hgLt : g.1 < C.maxWidth := Nat.lt_of_lt_of_le g.2 (C.width_le_maxWidth ℓ)
      have hoLt : C.output.1 < C.maxWidth :=
        Nat.lt_of_lt_of_le C.output.2 (C.width_le_maxWidth (Fin.last C.depth))
      have hvalEq : (encGate C (Fin.last C.depth) C.output).1 = (encGate C ℓ g).1 :=
        congrArg Fin.val hEq
      have hℓEq : ℓ = Fin.last C.depth := by
        ext
        have h1 : (encGate C (Fin.last C.depth) C.output).1 / C.maxWidth = C.depth := by
          simp only [encGate, Fin.val_last]
          rw [Nat.mul_comm C.depth C.maxWidth, Nat.mul_add_div hW,
            Nat.div_eq_of_lt hoLt, Nat.add_zero]
        have h2 : (encGate C ℓ g).1 / C.maxWidth = ℓ.1 := by
          simp only [encGate]
          rw [Nat.mul_comm ℓ.1 C.maxWidth, Nat.mul_add_div hW,
            Nat.div_eq_of_lt hgLt, Nat.add_zero]
        rw [hvalEq] at h1
        simp only [Fin.val_last]
        omega
      subst hℓEq
      have hgEq : g = C.output := by
        ext
        have h1 : (encGate C (Fin.last C.depth) C.output).1 % C.maxWidth = C.output.1 := by
          simp only [encGate, Fin.val_last]
          rw [Nat.mul_comm C.depth C.maxWidth, Nat.mul_add_mod, Nat.mod_eq_of_lt hoLt]
        have h2 : (encGate C (Fin.last C.depth) g).1 % C.maxWidth = g.1 := by
          simp only [encGate, Fin.val_last]
          rw [Nat.mul_comm C.depth C.maxWidth, Nat.mul_add_mod, Nat.mod_eq_of_lt hgLt]
        rw [hvalEq] at h1
        omega
      subst hgEq
      rw [← hDec x hx]
      exact hVal

end PNP.BCDRT89SemiUnboundedCircuitCore
