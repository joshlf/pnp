/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import PNP.GKPV12ArbitraryGateCodeMatroid
import PNP.GKPV12Depth2And3CodeWireBounds

/-!
# Parity-Only Circuits (`XORCircuit`), Chernoff Bounds, & Top-Layer Combiner Core

This core module provides the algebraic circuit combinators and probabilistic foundations backing
the bounded-depth XOR range-detector constructions in `PNP.GKPV12HigherDepthRangeDetectors` and
the transpose-resilience / IKOS hashing theorems in `PNP.GKPV12DenselyRegularAndHash`, following:
- Anna Gál, Kristoffer Arnsfelt Hansen, Michal Koucký, Pavel Pudlák, and Emanuele Viola,
  *Tight bounds on computing error-correcting codes by bounded-depth circuits with arbitrary gates*,
  STOC 2012 (`https://doi.org/10.1145/2213977.2214023`) and IEEE Trans. Inf. Theory 59(10):6611–6627,
  2013 (`https://doi.org/10.1109/tit.2013.2270275`).

## Contents

1. **Parity-Only Circuits (`XORCircuit`) and Range Detectors (`Section 1`):**
   - `XORCircuit m n N`: directed acyclic parity-only circuit with disjoint `0`-indegree inputs and
     `0`-outdegree outputs, canonical embedding into `ArbitraryGateCircuit`, `𝔽₂`-linearity
     (`evalZ2_add`, `eval_xor`), `wireCount`, `HasDepth`, `topFanIn`, and exact combinators
     (`ofBipartite`, `idCircuit`, `comp`, `par`, `addTopLayerWithInputs`, `collapseTopLayer`,
     `transpose` with bilinear adjointness `transpose_dot_eq`).
   - `IsRangeDetector`: `(m, n, ℓ, k, r, s)`-range detectors and the linear-code bridge
     `rangeDetector_isGoodCode`.
2. **Probabilistic Toolkit, Base Depth-1 Code, & Top-Layer Combiner (`Section 2`):**
   - Independent Bernoulli product distribution (`bernoulliProdIndepDist`), **Lemma 35**
     multiplicative Chernoff upper and lower tails (`lemma35_chernoff_upper`,
     `lemma35_chernoff_lower`), **Lemma 36** exact odd-parity probability
     (`lemma36_parity_odd_prob`), **Proposition 37** (`proposition37_uniform_sample_odd_prob` and
     half-skip variant `proposition37_half_skip`), and the supermartingale collision MGF Chernoff
     engine (`collision_mgf_le`, `collision_chernoff_tail`).
   - **Proposition 17** (`proposition17_depth1_good_code`): unconditional depth-`1`
     `(m, 2 m, 1, m, ⌈m/16⌉)` linear range detector of exact wire count `≤ m ^ 2` for every `m ≥ 1`.
   - Reusable multi-block probabilistic top-layer XOR combiner (`xor_top_layer_combiner`).
-/

namespace PNP.GKPV12XORCircuitAndChernoffCore

open scoped BigOperators
open PNP.GKPV12ArbitraryGateCodeMatroid
open PNP.GKPV12Depth2And3CodeWireBounds

/-! ## Section 1: Parity-Only Circuits (`XORCircuit`) and Range Detectors -/

/-- Convert a Boolean bit into `𝔽₂` (`ZMod 2`). -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Convert an element of `𝔽₂` (`ZMod 2`) into a Boolean bit. -/
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

/-- Round-trip identity `z2ToBool (boolToZ2 b) = b`. -/
theorem z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> decide

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem z2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  rcases z with ⟨val, hlt⟩
  have h2 : val < 2 := hlt
  match val with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | _ + 2 => omega

/-- Round-trip identity `boolToZ2 (z2ToBool z) = z`. -/
theorem boolToZ2_z2ToBool (z : ZMod 2) : boolToZ2 (z2ToBool z) = z := by
  rcases z2_eq_zero_or_one z with rfl | rfl <;> rfl

/-- `boolToZ2` maps Boolean `xor` to addition in `ZMod 2`. -/
theorem boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

/-- `z2ToBool` maps addition in `ZMod 2` to Boolean `xor`. -/
theorem z2ToBool_add (a b : ZMod 2) : z2ToBool (a + b) = xor (z2ToBool a) (z2ToBool b) := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> rcases z2_eq_zero_or_one b with rfl | rfl <;> rfl

/-- In `ZMod 2`, every element is self-inverse (`a + a = 0`). -/
theorem z2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> rfl

/-- `z2ToBool` of a finite sum of `boolToZ2` indicators equals `true` iff the count of `true` terms
is odd. -/
theorem z2ToBool_sum_eq_odd {α : Type} (s : Finset α) (f : α → Bool) :
    z2ToBool (∑ a ∈ s, boolToZ2 (f a)) = decide ((s.filter (fun a => f a = true)).card % 2 = 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z2ToBool]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, z2ToBool_add, ih, Finset.filter_insert]
      cases hfa : f a
      · simp [boolToZ2, z2ToBool]
      · simp only [↓reduceIte, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
        have h1 : z2ToBool (boolToZ2 true) = true := by decide
        rw [h1]
        cases hmod : (s.filter (fun x => f x = true)).card % 2 with
        | zero =>
            have : ((s.filter (fun x => f x = true)).card + 1) % 2 = 1 := by omega
            simp [this]
        | succ r =>
            have hr : r = 0 := by omega
            subst hr
            have : ((s.filter (fun x => f x = true)).card + 1) % 2 = 0 := by omega
            simp [this]

/-- Hamming weight of a binary vector `x : Fin k → Bool`. -/
def hammingWeight {k : Nat} (x : Fin k → Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin k => x i = true)).card

/-- Hamming distance between `x` and `y` equals the Hamming weight of their bitwise XOR. -/
theorem hammingDist_eq_hammingWeight_xor {k : Nat} (x y : Fin k → Bool) :
    hammingDist x y = hammingWeight (fun i => xor (x i) (y i)) := by
  unfold hammingDist hammingWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases x i <;> cases y i <;> decide

/-- A vector is nonzero iff its Hamming weight is at least `1`. -/
theorem one_le_hammingWeight_iff {k : Nat} (x : Fin k → Bool) :
    1 ≤ hammingWeight x ↔ ∃ i : Fin k, x i = true := by
  unfold hammingWeight
  rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  simp [Finset.Nonempty]

/-- Hamming weight is always at most the ambient dimension `k`. -/
theorem hammingWeight_le {k : Nat} (x : Fin k → Bool) : hammingWeight x ≤ k := by
  unfold hammingWeight
  exact (Finset.card_le_univ _).trans (by simp)

/-- An unbounded-fan-in directed acyclic parity-only (`XOR`) circuit on `N` topologically ordered
vertices with `m` designated `0`-indegree inputs and `n` designated `0`-outdegree outputs disjoint
from the inputs. -/
structure XORCircuit (m n N : Nat) where
  -- Directed wire adjacency matrix on `Fin N`.
  edge : Fin N → Fin N → Bool
  -- Strict topological ordering ensuring acyclicity.
  dag : ∀ u v : Fin N, edge u v = true → u.val < v.val
  -- Injection selecting the `m` input vertices.
  inputs : Fin m ↪ Fin N
  -- Injection selecting the `n` output vertices.
  outputs : Fin n ↪ Fin N
  -- Input vertices have indegree `0`.
  inputs_indeg_zero : ∀ (i : Fin m) (u : Fin N), edge u (inputs i) = false
  -- Output vertices have outdegree `0`.
  outputs_outdeg_zero : ∀ (j : Fin n) (v : Fin N), edge (outputs j) v = false
  -- Input and output vertices are disjoint.
  inputs_outputs_disjoint : ∀ (i : Fin m) (j : Fin n), inputs i ≠ outputs j

namespace XORCircuit

variable {m n N : Nat}

/-- Canonical embedding of an `XORCircuit` into `ArbitraryGateCircuit` with XOR gates. -/
def toArbitraryGateCircuit (C : XORCircuit m n N) : ArbitraryGateCircuit m n N where
  edge := C.edge
  dag := C.dag
  inputs := C.inputs
  outputs := C.outputs
  inputs_indeg_zero := C.inputs_indeg_zero
  gate v f :=
    z2ToBool (∑ u : Fin N, if h : C.edge u v = true then boolToZ2 (f u h) else 0)

/-- Total number of wires in `C`. -/
def wireCount (C : XORCircuit m n N) : Nat := C.toArbitraryGateCircuit.wireCount

/-- Depth predicate for an `XORCircuit` (matching `ArbitraryGateCircuit.HasDepth`). -/
def HasDepth (C : XORCircuit m n N) (d : Nat) : Prop := C.toArbitraryGateCircuit.HasDepth d

/-- Indegree (fan-in) of vertex `v` in `C`. -/
def indeg (C : XORCircuit m n N) (v : Fin N) : Nat :=
  (Finset.univ.filter (fun u : Fin N => C.edge u v = true)).card

/-- Maximum fan-in across all output gates of `C`. -/
def topFanIn (C : XORCircuit m n N) : Nat :=
  (Finset.univ : Finset (Fin n)).sup (fun j => C.indeg (C.outputs j))

/-- Every output gate has indegree at most `C.topFanIn`. -/
theorem indeg_output_le_topFanIn (C : XORCircuit m n N) (j : Fin n) :
    C.indeg (C.outputs j) ≤ C.topFanIn :=
  Finset.le_sup (f := fun j => C.indeg (C.outputs j)) (Finset.mem_univ j)

/-- `C.topFanIn ≤ B` iff every output gate has indegree at most `B`. -/
theorem topFanIn_le_iff (C : XORCircuit m n N) (B : Nat) :
    C.topFanIn ≤ B ↔ ∀ j : Fin n, C.indeg (C.outputs j) ≤ B := by
  unfold topFanIn
  rw [Finset.sup_le_iff]
  simp

/-- `𝔽₂`-valued evaluation of vertex `v` in `C` on input `x : Fin m → ZMod 2`. -/
noncomputable def evalValZ2 (C : XORCircuit m n N) (x : Fin m → ZMod 2) (v : Fin N) : ZMod 2 := by
  classical
  exact if h : ∃ i : Fin m, C.inputs i = v then x h.choose
    else ∑ u : Fin N, if hu : C.edge u v = true then C.evalValZ2 x u else 0
termination_by v.val
decreasing_by exact C.dag u v hu

/-- On an input vertex `C.inputs i`, `evalValZ2` returns `x i`. -/
theorem evalValZ2_input (C : XORCircuit m n N) (x : Fin m → ZMod 2) (i : Fin m) :
    C.evalValZ2 x (C.inputs i) = x i := by
  rw [evalValZ2]
  have hex : ∃ j : Fin m, C.inputs j = C.inputs i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  rw [C.inputs.injective hex.choose_spec]

/-- On a non-input vertex `v`, `evalValZ2` sums incoming vertex values in `ZMod 2`. -/
theorem evalValZ2_nonInput (C : XORCircuit m n N) (x : Fin m → ZMod 2) {v : Fin N}
    (hv : ∀ i : Fin m, C.inputs i ≠ v) :
    C.evalValZ2 x v = ∑ u : Fin N, if C.edge u v = true then C.evalValZ2 x u else 0 := by
  rw [evalValZ2]
  have hno : ¬ ∃ i : Fin m, C.inputs i = v := by rintro ⟨i, hi⟩; exact hv i hi
  simp only [hno, ↓reduceDIte]
  apply Finset.sum_congr rfl; intro u _
  split_ifs <;> rfl

/-- `𝔽₂`-output vector of `C`. -/
noncomputable def evalZ2 (C : XORCircuit m n N) (x : Fin m → ZMod 2) : Fin n → ZMod 2 :=
  fun j => C.evalValZ2 x (C.outputs j)

/-- Boolean evaluation of `C` via its underlying `ArbitraryGateCircuit`. -/
noncomputable def eval (C : XORCircuit m n N) (x : Fin m → Bool) : Fin n → Bool :=
  C.toArbitraryGateCircuit.eval x

/-- Exact correspondence between Boolean evaluation and `𝔽₂` evaluation at every vertex `v`. -/
theorem evalVal_eq_z2ToBool (C : XORCircuit m n N) (x : Fin m → Bool) :
    ∀ v : Fin N, C.toArbitraryGateCircuit.evalVal x v = z2ToBool (C.evalValZ2 (fun i => boolToZ2 (x i)) v) := by
  intro v
  induction hv_idx : v.val using Nat.strong_induction_on generalizing v with
  | h k ih =>
      by_cases hex : ∃ i : Fin m, C.inputs i = v
      · rcases hex with ⟨i, rfl⟩
        change C.toArbitraryGateCircuit.evalVal x (C.toArbitraryGateCircuit.inputs i) = _
        rw [ArbitraryGateCircuit.evalVal_input, evalValZ2_input, z2ToBool_boolToZ2]
      · have hno : ∀ i : Fin m, C.inputs i ≠ v := fun i hi => hex ⟨i, hi⟩
        have hno' : ∀ i : Fin m, C.toArbitraryGateCircuit.inputs i ≠ v := hno
        rw [ArbitraryGateCircuit.evalVal_nonInput _ _ hno', evalValZ2_nonInput _ _ hno]
        have hgate : C.toArbitraryGateCircuit.gate v
            (fun u _ => C.toArbitraryGateCircuit.evalVal x u) =
            z2ToBool (∑ u : Fin N, if C.edge u v = true then
              boolToZ2 (C.toArbitraryGateCircuit.evalVal x u) else 0) := by
          change z2ToBool (∑ u : Fin N, if h : C.edge u v = true then
            boolToZ2 (C.toArbitraryGateCircuit.evalVal x u) else 0) = _
          simp only [dite_eq_ite]
        rw [hgate]
        congr 1
        apply Finset.sum_congr rfl; intro u _
        split_ifs with hu
        · rw [ih u.val (hv_idx ▸ C.dag u v hu) u rfl, boolToZ2_z2ToBool]
        · rfl

/-- Exact correspondence between `C.eval` and `C.evalZ2`. -/
theorem eval_eq_z2ToBool (C : XORCircuit m n N) (x : Fin m → Bool) (j : Fin n) :
    C.eval x j = z2ToBool (C.evalZ2 (fun i => boolToZ2 (x i)) j) :=
  C.evalVal_eq_z2ToBool x (C.outputs j)

/-- `𝔽₂`-linearity of `evalValZ2`: `evalValZ2 (x + y) v = evalValZ2 x v + evalValZ2 y v`. -/
theorem evalValZ2_add (C : XORCircuit m n N) (x y : Fin m → ZMod 2) :
    ∀ v : Fin N, C.evalValZ2 (fun i => x i + y i) v = C.evalValZ2 x v + C.evalValZ2 y v := by
  intro v
  induction hv_idx : v.val using Nat.strong_induction_on generalizing v with
  | h k ih =>
      by_cases hex : ∃ i : Fin m, C.inputs i = v
      · rcases hex with ⟨i, rfl⟩
        simp only [evalValZ2_input]
      · have hno : ∀ i : Fin m, C.inputs i ≠ v := fun i hi => hex ⟨i, hi⟩
        rw [evalValZ2_nonInput _ _ hno, evalValZ2_nonInput _ _ hno, evalValZ2_nonInput _ _ hno,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        split_ifs with hu
        · exact ih u.val (hv_idx ▸ C.dag u v hu) u rfl
        · simp

/-- `𝔽₂`-linearity of `C.evalZ2`. -/
theorem evalZ2_add (C : XORCircuit m n N) (x y : Fin m → ZMod 2) (j : Fin n) :
    C.evalZ2 (fun i => x i + y i) j = C.evalZ2 x j + C.evalZ2 y j :=
  C.evalValZ2_add x y (C.outputs j)

/-- Boolean XOR linearity of `C.eval`: `C.eval (x ^^ y) j = C.eval x j ^^ C.eval y j`. -/
theorem eval_xor (C : XORCircuit m n N) (x y : Fin m → Bool) (j : Fin n) :
    C.eval (fun i => xor (x i) (y i)) j = xor (C.eval x j) (C.eval y j) := by
  rw [eval_eq_z2ToBool, eval_eq_z2ToBool, eval_eq_z2ToBool, ← z2ToBool_add]
  congr 1
  have hfun : (fun i => boolToZ2 (xor (x i) (y i))) = fun i => boolToZ2 (x i) + boolToZ2 (y i) :=
    funext (fun i => boolToZ2_xor (x i) (y i))
  rw [hfun, evalZ2_add]

/-- Every `XORCircuit` maps the zero vector to the zero vector. -/
theorem evalValZ2_zero (C : XORCircuit m n N) :
    ∀ v : Fin N, C.evalValZ2 (fun _ => 0) v = 0 := by
  intro v
  induction hv_idx : v.val using Nat.strong_induction_on generalizing v with
  | h k ih =>
      by_cases hex : ∃ i : Fin m, C.inputs i = v
      · rcases hex with ⟨i, rfl⟩; simp [evalValZ2_input]
      · have hno : ∀ i : Fin m, C.inputs i ≠ v := fun i hi => hex ⟨i, hi⟩
        rw [evalValZ2_nonInput _ _ hno]
        apply Finset.sum_eq_zero; intro u _
        split_ifs with hu
        · exact ih u.val (hv_idx ▸ C.dag u v hu) u rfl
        · rfl

/-- Depth-1 `XORCircuit` constructed directly from an `n × m` bipartite adjacency matrix `M`. -/
def ofBipartite {m n : Nat} (M : Fin n → Fin m → Bool) : XORCircuit m n (m + n) where
  edge u v :=
    if hu : u.val < m then
      if hv : m ≤ v.val then M ⟨v.val - m, by omega⟩ ⟨u.val, hu⟩ else false
    else false
  dag u v he := by
    split_ifs at he with hu hv
    omega
  inputs := Fin.castAddEmb n
  outputs := Fin.natAddEmb m
  inputs_indeg_zero i u := by
    simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Nat.not_le.mpr i.isLt, ↓reduceDIte]
    split_ifs <;> rfl
  outputs_outdeg_zero j v := by
    simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right m j.val),
      ↓reduceDIte]
  inputs_outputs_disjoint i j h := by
    have hv := congrArg Fin.val h
    simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hv
    have := i.isLt; omega

/-- `ofBipartite M` always has depth at most `1`. -/
theorem ofBipartite_hasDepth {m n : Nat} (M : Fin n → Fin m → Bool) :
    (ofBipartite M).HasDepth 1 := by
  refine ⟨fun v => if v.val < m then 0 else 1, ?_, ?_⟩
  · intro u v he
    simp only [toArbitraryGateCircuit, ofBipartite] at he
    split_ifs at he with hu hv
    simp [hu, Nat.not_lt.mpr hv]
  · intro v; dsimp only; split_ifs <;> omega

/-- Exact wire count of `ofBipartite M`. -/
theorem ofBipartite_wireCount {m n : Nat} (M : Fin n → Fin m → Bool) :
    (ofBipartite M).wireCount = ∑ j : Fin n, ∑ i : Fin m, if M j i = true then 1 else 0 := by
  unfold wireCount ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph DiGraph.edgeCount
    toArbitraryGateCircuit
  rw [Finset.card_filter, Fintype.sum_prod_type]
  dsimp only
  rw [Fin.sum_univ_add]
  have hzero : ∑ u : Fin n, ∑ v : Fin (m + n),
      (if (ofBipartite M).edge (Fin.natAdd m u) v = true then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => by
      simp [ofBipartite, Nat.not_lt.mpr (Nat.le_add_right m u.val)]))
  rw [hzero, add_zero, Finset.sum_comm]
  rw [Fin.sum_univ_add]
  have hzero2 : ∑ v : Fin m, ∑ u : Fin m,
      (if (ofBipartite M).edge (Fin.castAdd n u) (Fin.castAdd n v) = true then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun v _ => Finset.sum_eq_zero (fun u _ => by
      simp [ofBipartite, u.isLt, Nat.not_le.mpr v.isLt]))
  rw [hzero2, zero_add]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  simp [ofBipartite, i.isLt]

/-- Exact output gate indegree of `ofBipartite M`. -/
theorem ofBipartite_indeg_output {m n : Nat} (M : Fin n → Fin m → Bool) (j : Fin n) :
    (ofBipartite M).indeg ((ofBipartite M).outputs j) =
      (Finset.univ.filter (fun i : Fin m => M j i = true)).card := by
  unfold indeg
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  have hzero : ∑ u : Fin n,
      (if (ofBipartite M).edge (Fin.natAdd m u) ((ofBipartite M).outputs j) = true then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun u _ => by
      simp [ofBipartite, Nat.not_lt.mpr (Nat.le_add_right m u.val)])
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl; intro i _
  simp [ofBipartite, i.isLt]

/-- Exact `𝔽₂` evaluation of `ofBipartite M`: `(M x)_j = ∑_{i : M j i} x i`. -/
theorem ofBipartite_evalZ2 {m n : Nat} (M : Fin n → Fin m → Bool)
    (x : Fin m → ZMod 2) (j : Fin n) :
    (ofBipartite M).evalZ2 x j = ∑ i : Fin m, if M j i = true then x i else 0 := by
  unfold evalZ2
  rw [evalValZ2_nonInput _ _ (fun i => (ofBipartite M).inputs_outputs_disjoint i j)]
  rw [Fin.sum_univ_add]
  have hzero : ∑ u : Fin n,
      (if (ofBipartite M).edge (Fin.natAdd m u) ((ofBipartite M).outputs j) = true
        then (ofBipartite M).evalValZ2 x (Fin.natAdd m u) else 0) = 0 :=
    Finset.sum_eq_zero (fun u _ => by
      simp [ofBipartite, Nat.not_lt.mpr (Nat.le_add_right m u.val)])
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl; intro i _
  have hedge : (ofBipartite M).edge (Fin.castAdd n i) ((ofBipartite M).outputs j) = M j i := by
    simp [ofBipartite, i.isLt]
  rw [hedge]
  have hin : (ofBipartite M).evalValZ2 x (Fin.castAdd n i) = x i :=
    (ofBipartite M).evalValZ2_input x i
  rw [hin]

/-- Exact Boolean evaluation of `ofBipartite M`: output `j` is `true` iff an odd number of active
inputs `i` satisfy `M j i = true`. -/
theorem ofBipartite_eval {m n : Nat} (M : Fin n → Fin m → Bool)
    (x : Fin m → Bool) (j : Fin n) :
    (ofBipartite M).eval x j =
      decide ((Finset.univ.filter (fun i : Fin m => M j i = true ∧ x i = true)).card % 2 = 1) := by
  rw [eval_eq_z2ToBool, ofBipartite_evalZ2]
  have hsum : (∑ i : Fin m, if M j i = true then boolToZ2 (x i) else 0) =
      ∑ i : Fin m, boolToZ2 (M j i && x i) := by
    apply Finset.sum_congr rfl; intro i _
    cases M j i <;> cases x i <;> decide
  rw [hsum, z2ToBool_sum_eq_odd]
  have hfilt : Finset.univ.filter (fun i : Fin m => (M j i && x i) = true) =
      Finset.univ.filter (fun i : Fin m => M j i = true ∧ x i = true) := by
    ext i; simp [Bool.and_eq_true]
  rw [hfilt]

/-- Depth-1 identity `XORCircuit` with `m` wires computing `id : {0,1}^m → {0,1}^m`. -/
def idCircuit (m : Nat) : XORCircuit m m (m + m) :=
  ofBipartite (fun j i => decide (j = i))

/-- `idCircuit m` has depth `1`, `m` wires, and computes the identity function. -/
theorem idCircuit_spec (m : Nat) :
    (idCircuit m).HasDepth 1 ∧ (idCircuit m).wireCount = m ∧
      ∀ (x : Fin m → Bool) (j : Fin m), (idCircuit m).eval x j = x j := by
  refine ⟨ofBipartite_hasDepth _, ?_, ?_⟩
  · unfold idCircuit
    rw [ofBipartite_wireCount]
    calc ∑ j : Fin m, ∑ i : Fin m, (if decide (j = i) = true then 1 else 0)
        = ∑ j : Fin m, 1 := by
          apply Finset.sum_congr rfl; intro j _
          have : (∑ i : Fin m, if decide (j = i) = true then 1 else 0) =
              ∑ i : Fin m, if i = j then 1 else 0 := by
            apply Finset.sum_congr rfl; intro i _; simp [eq_comm]
          rw [this, Finset.sum_ite_eq' Finset.univ j]; simp
      _ = m := by simp [Finset.sum_const, smul_eq_mul]
  · intro x j
    unfold idCircuit
    rw [eval_eq_z2ToBool, ofBipartite_evalZ2]
    have : (∑ i : Fin m, if decide (j = i) = true then boolToZ2 (x i) else 0) = boolToZ2 (x j) := by
      have h' : (∑ i : Fin m, if decide (j = i) = true then boolToZ2 (x i) else 0) =
          ∑ i : Fin m, if i = j then boolToZ2 (x i) else 0 := by
        apply Finset.sum_congr rfl; intro i _; simp [eq_comm]
      rw [h', Finset.sum_ite_eq' Finset.univ j]; simp
    rw [this, z2ToBool_boolToZ2]

/-- Sequential composition `C₁.comp C₂` of `C₁ : XORCircuit m k N₁` followed by
`C₂ : XORCircuit k n N₂`, rewiring `C₂`'s input edges directly from `C₁`'s outputs on
`Fin (N₁ + N₂)` with zero wire overhead. -/
noncomputable def comp {k N₁ N₂ : Nat} (C₁ : XORCircuit m k N₁) (C₂ : XORCircuit k n N₂) :
    XORCircuit m n (N₁ + N₂) := by
  classical
  exact
  { edge := fun u v =>
      if hu : u.val < N₁ then
        if hv : v.val < N₁ then C₁.edge ⟨u.val, hu⟩ ⟨v.val, hv⟩
        else
          if h : ∃ j : Fin k, C₁.outputs j = ⟨u.val, hu⟩ then
            C₂.edge (C₂.inputs h.choose) ⟨v.val - N₁, by omega⟩
          else false
      else
        if hv : v.val < N₁ then false
        else
          if ∃ j : Fin k, C₂.inputs j = ⟨u.val - N₁, by omega⟩ then false
          else C₂.edge ⟨u.val - N₁, by omega⟩ ⟨v.val - N₁, by omega⟩
    dag := fun u v he => by
      split_ifs at he with hu hv h1 hv2 h2
      · exact C₁.dag _ _ he
      · omega
      · have hlt := C₂.dag ⟨u.val - N₁, by omega⟩ ⟨v.val - N₁, by omega⟩ he
        dsimp only at hlt; omega
    inputs := C₁.inputs.trans (Fin.castAddEmb N₂)
    outputs := C₂.outputs.trans (Fin.natAddEmb N₁)
    inputs_indeg_zero := fun i u => by
      simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.val_castAdd,
        (C₁.inputs i).isLt, ↓reduceDIte]
      split_ifs with hu
      · exact C₁.inputs_indeg_zero i ⟨u.val, hu⟩
      · rfl
    outputs_outdeg_zero := fun j v => by
      simp only [Function.Embedding.trans_apply, Fin.natAddEmb_apply, Fin.val_natAdd,
        Nat.not_lt.mpr (Nat.le_add_right N₁ (C₂.outputs j).val), ↓reduceDIte]
      split_ifs with hv h2
      · rfl
      · rfl
      · have heq : (⟨N₁ + (C₂.outputs j).val - N₁, by omega⟩ : Fin N₂) = C₂.outputs j := by
          ext; simp
        rw [heq]
        exact C₂.outputs_outdeg_zero j _
    inputs_outputs_disjoint := fun i j h => by
      have hv := congrArg Fin.val h
      simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.natAddEmb_apply,
        Fin.val_castAdd, Fin.val_natAdd] at hv
      have := (C₁.inputs i).isLt; omega }

/-- Depth additivity for `XORCircuit.comp`: `d₁ + d₂`. -/
theorem comp_hasDepth {k N₁ N₂ d₁ d₂ : Nat} (C₁ : XORCircuit m k N₁) (C₂ : XORCircuit k n N₂)
    (h1 : C₁.HasDepth d₁) (h2 : C₂.HasDepth d₂) : (C₁.comp C₂).HasDepth (d₁ + d₂) := by
  classical
  rcases h1 with ⟨L₁, hs₁, hl₁⟩
  rcases h2 with ⟨L₂, hs₂, hl₂⟩
  refine ⟨fun v => if hv : v.val < N₁ then L₁ ⟨v.val, hv⟩ else d₁ + L₂ ⟨v.val - N₁, by omega⟩,
    ?_, ?_⟩
  · intro u v he
    simp only [toArbitraryGateCircuit, comp] at he
    split_ifs at he with hu hv hex hv2 h2in
    · simp only [hu, hv, ↓reduceDIte]
      exact hs₁ _ _ he
    · simp only [hu, hv, ↓reduceDIte]
      have hstep := hs₂ _ _ he
      have hle := hl₁ ⟨u.val, hu⟩
      omega
    · simp only [hu, hv2, ↓reduceDIte]
      have hstep := hs₂ _ _ he
      omega
  · intro v
    dsimp only
    split_ifs with hv
    · have := hl₁ ⟨v.val, hv⟩; omega
    · have := hl₂ ⟨v.val - N₁, by omega⟩; omega

/-- Exact wire-count additivity for `XORCircuit.comp`: `(C₁.comp C₂).wireCount = C₁.wireCount + C₂.wireCount`. -/
theorem comp_wireCount {k N₁ N₂ : Nat} (C₁ : XORCircuit m k N₁) (C₂ : XORCircuit k n N₂) :
    (C₁.comp C₂).wireCount = C₁.wireCount + C₂.wireCount := by
  classical
  unfold wireCount ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph DiGraph.edgeCount
    toArbitraryGateCircuit
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only
  rw [Fin.sum_univ_add]
  have hleft : ∑ u : Fin N₁, ∑ v : Fin (N₁ + N₂),
      (if (C₁.comp C₂).edge (Fin.castAdd N₂ u) v = true then 1 else 0) =
      (∑ u : Fin N₁, ∑ v : Fin N₁, if C₁.edge u v = true then 1 else 0) +
      (∑ j : Fin k, ∑ v : Fin N₂, if C₂.edge (C₂.inputs j) v = true then 1 else 0) := by
    trans (∑ u : Fin N₁, ∑ v : Fin N₁, if C₁.edge u v = true then 1 else 0) +
        (∑ u : Fin N₁, ∑ v : Fin N₂,
          if (C₁.comp C₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true then 1 else 0)
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      rw [Fin.sum_univ_add]
      congr 1
      apply Finset.sum_congr rfl; intro v _
      simp [comp, u.isLt, v.isLt]
    · congr 1
      have hsupp : ∑ u : Fin N₁, ∑ v : Fin N₂,
          (if (C₁.comp C₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true then 1 else 0) =
          ∑ u ∈ Finset.univ.image C₁.outputs, ∑ v : Fin N₂,
            if (C₁.comp C₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true then 1 else 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro u _ hnot
        apply Finset.sum_eq_zero; intro v _
        have hno : ¬ ∃ j : Fin k, C₁.outputs j = u := fun ⟨j, hj⟩ =>
          hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        simp [comp, u.isLt, Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), hno]
      rw [hsupp, Finset.sum_image (fun a _ b _ h => C₁.outputs.injective h)]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro v _
      have hex : ∃ j' : Fin k, C₁.outputs j' = C₁.outputs j := ⟨j, rfl⟩
      simp only [comp, Fin.val_castAdd, (C₁.outputs j).isLt, ↓reduceDIte, Fin.val_natAdd,
        Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), Nat.add_sub_cancel_left, hex]
      rw [C₁.outputs.injective hex.choose_spec]
  have hright : ∑ u : Fin N₂, ∑ v : Fin (N₁ + N₂),
      (if (C₁.comp C₂).edge (Fin.natAdd N₁ u) v = true then 1 else 0) =
      ∑ u ∈ (Finset.univ : Finset (Fin N₂)) \ Finset.univ.image C₂.inputs,
        ∑ v : Fin N₂, if C₂.edge u v = true then 1 else 0 := by
    have hstep1 : ∑ u : Fin N₂, ∑ v : Fin (N₁ + N₂),
        (if (C₁.comp C₂).edge (Fin.natAdd N₁ u) v = true then 1 else 0) =
        ∑ u : Fin N₂, ∑ v : Fin N₂,
          if (C₁.comp C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true then 1 else 0 := by
      apply Finset.sum_congr rfl; intro u _
      rw [Fin.sum_univ_add]
      have hz : ∑ v : Fin N₁,
          (if (C₁.comp C₂).edge (Fin.natAdd N₁ u) (Fin.castAdd N₂ v) = true then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun v _ => by
          simp [comp, v.isLt, Nat.not_lt.mpr (Nat.le_add_right N₁ u.val)])
      rw [hz, zero_add]
    rw [hstep1]
    have hsupp : ∑ u : Fin N₂, ∑ v : Fin N₂,
        (if (C₁.comp C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true then 1 else 0) =
        ∑ u ∈ (Finset.univ : Finset (Fin N₂)) \ Finset.univ.image C₂.inputs, ∑ v : Fin N₂,
          if (C₁.comp C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true then 1 else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hnot
      have hin : u ∈ Finset.univ.image C₂.inputs := by
        by_contra hc; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩)
      rcases Finset.mem_image.mp hin with ⟨j, _, rfl⟩
      apply Finset.sum_eq_zero; intro v _
      simp [comp, Nat.not_lt.mpr (Nat.le_add_right N₁ (C₂.inputs j).val),
        Nat.not_lt.mpr (Nat.le_add_right N₁ v.val)]
    rw [hsupp]
    apply Finset.sum_congr rfl; intro u hu
    have hno : ¬ ∃ j : Fin k, C₂.inputs j = u := fun ⟨j, hj⟩ =>
      (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    apply Finset.sum_congr rfl; intro v _
    simp [comp, Nat.not_lt.mpr (Nat.le_add_right N₁ u.val),
      Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), hno]
  rw [hleft, hright]
  have hpart : (∑ j : Fin k, ∑ v : Fin N₂, if C₂.edge (C₂.inputs j) v = true then 1 else 0) +
      (∑ u ∈ (Finset.univ : Finset (Fin N₂)) \ Finset.univ.image C₂.inputs,
        ∑ v : Fin N₂, if C₂.edge u v = true then 1 else 0) =
      ∑ u : Fin N₂, ∑ v : Fin N₂, if C₂.edge u v = true then 1 else 0 := by
    rw [← Finset.sum_image (f := fun u : Fin N₂ => ∑ v : Fin N₂, if C₂.edge u v = true then 1 else 0)
      (g := C₂.inputs) (fun a _ b _ h => C₂.inputs.injective h), add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  omega

/-- Semantic correctness of `XORCircuit.comp`: `(C₁.comp C₂).evalZ2 x = C₂.evalZ2 (C₁.evalZ2 x)`. -/
theorem comp_evalZ2 {k N₁ N₂ : Nat} (C₁ : XORCircuit m k N₁) (C₂ : XORCircuit k n N₂)
    (x : Fin m → ZMod 2) (j : Fin n) :
    (C₁.comp C₂).evalZ2 x j = C₂.evalZ2 (C₁.evalZ2 x) j := by
  classical
  have hleft : ∀ u : Fin N₁, (C₁.comp C₂).evalValZ2 x (Fin.castAdd N₂ u) = C₁.evalValZ2 x u := by
    intro u
    induction hu_idx : u.val using Nat.strong_induction_on generalizing u with
    | h idx ih =>
        by_cases hex : ∃ i : Fin m, C₁.inputs i = u
        · rcases hex with ⟨i, rfl⟩
          rw [C₁.evalValZ2_input]
          exact (C₁.comp C₂).evalValZ2_input x i
        · have hno1 : ∀ i : Fin m, C₁.inputs i ≠ u := fun i hi => hex ⟨i, hi⟩
          have hno2 : ∀ i : Fin m, (C₁.comp C₂).inputs i ≠ Fin.castAdd N₂ u := fun i hi =>
            hno1 i (Fin.castAdd_inj.mp hi)
          rw [evalValZ2_nonInput _ _ hno2, evalValZ2_nonInput _ _ hno1, Fin.sum_univ_add]
          have hz : ∑ w : Fin N₂, (if (C₁.comp C₂).edge (Fin.natAdd N₁ w) (Fin.castAdd N₂ u) = true
              then (C₁.comp C₂).evalValZ2 x (Fin.natAdd N₁ w) else 0) = 0 :=
            Finset.sum_eq_zero (fun w _ => by
              simp [comp, u.isLt, Nat.not_lt.mpr (Nat.le_add_right N₁ w.val)])
          rw [hz, add_zero]
          apply Finset.sum_congr rfl; intro w _
          have he : (C₁.comp C₂).edge (Fin.castAdd N₂ w) (Fin.castAdd N₂ u) = C₁.edge w u := by
            simp [comp, w.isLt, u.isLt]
          rw [he]
          split_ifs with hwu
          · exact ih w.val (hu_idx ▸ C₁.dag w u hwu) w rfl
          · rfl
  have hright : ∀ v : Fin N₂, (∀ r : Fin k, C₂.inputs r ≠ v) →
      (C₁.comp C₂).evalValZ2 x (Fin.natAdd N₁ v) = C₂.evalValZ2 (C₁.evalZ2 x) v := by
    intro v
    induction hv_idx : v.val using Nat.strong_induction_on generalizing v with
    | h idx ih =>
        intro hv_non
        have hno_comp : ∀ i : Fin m, (C₁.comp C₂).inputs i ≠ Fin.natAdd N₁ v := by
          intro i hi
          have hv := congrArg Fin.val hi
          simp only [comp, Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.val_castAdd,
            Fin.val_natAdd] at hv
          have := (C₁.inputs i).isLt; omega
        rw [evalValZ2_nonInput _ _ hno_comp, evalValZ2_nonInput _ _ hv_non, Fin.sum_univ_add]
        -- Left block sums over `C₁.outputs r` (matching `C₂.inputs r`).
        have hsum1 : ∑ u : Fin N₁,
            (if (C₁.comp C₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true
              then (C₁.comp C₂).evalValZ2 x (Fin.castAdd N₂ u) else 0) =
            ∑ r : Fin k, if C₂.edge (C₂.inputs r) v = true then C₂.evalValZ2 (C₁.evalZ2 x) (C₂.inputs r) else 0 := by
          have hsupp : ∑ u : Fin N₁,
              (if (C₁.comp C₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true
                then (C₁.comp C₂).evalValZ2 x (Fin.castAdd N₂ u) else 0) =
              ∑ u ∈ Finset.univ.image C₁.outputs,
                if (C₁.comp C₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true
                  then (C₁.comp C₂).evalValZ2 x (Fin.castAdd N₂ u) else 0 := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro u _ hnot
            have hno : ¬ ∃ r : Fin k, C₁.outputs r = u := fun ⟨r, hr⟩ =>
              hnot (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
            simp [comp, u.isLt, Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), hno]
          rw [hsupp, Finset.sum_image (fun a _ b _ h => C₁.outputs.injective h)]
          apply Finset.sum_congr rfl; intro r _
          have hex : ∃ r' : Fin k, C₁.outputs r' = C₁.outputs r := ⟨r, rfl⟩
          have hedge : (C₁.comp C₂).edge (Fin.castAdd N₂ (C₁.outputs r)) (Fin.natAdd N₁ v) =
              C₂.edge (C₂.inputs r) v := by
            simp only [comp, Fin.val_castAdd, (C₁.outputs r).isLt, ↓reduceDIte, Fin.val_natAdd,
              Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), Nat.add_sub_cancel_left, hex]
            rw [C₁.outputs.injective hex.choose_spec]
          rw [hedge, hleft (C₁.outputs r), C₂.evalValZ2_input]
          rfl
        have hsum2 : ∑ u : Fin N₂,
            (if (C₁.comp C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true
              then (C₁.comp C₂).evalValZ2 x (Fin.natAdd N₁ u) else 0) =
            ∑ u ∈ (Finset.univ : Finset (Fin N₂)) \ Finset.univ.image C₂.inputs,
              if C₂.edge u v = true then C₂.evalValZ2 (C₁.evalZ2 x) u else 0 := by
          have hsupp : ∑ u : Fin N₂,
              (if (C₁.comp C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true
                then (C₁.comp C₂).evalValZ2 x (Fin.natAdd N₁ u) else 0) =
              ∑ u ∈ (Finset.univ : Finset (Fin N₂)) \ Finset.univ.image C₂.inputs,
                if (C₁.comp C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true
                  then (C₁.comp C₂).evalValZ2 x (Fin.natAdd N₁ u) else 0 := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro u _ hnot
            have hin : u ∈ Finset.univ.image C₂.inputs := by
              by_contra hc; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩)
            rcases Finset.mem_image.mp hin with ⟨r, _, rfl⟩
            simp [comp, Nat.not_lt.mpr (Nat.le_add_right N₁ (C₂.inputs r).val),
              Nat.not_lt.mpr (Nat.le_add_right N₁ v.val)]
          rw [hsupp]
          apply Finset.sum_congr rfl; intro u hu
          have hno : ∀ r : Fin k, C₂.inputs r ≠ u := fun r hr =>
            (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
          have hno_ex : ¬ ∃ r : Fin k, C₂.inputs r = u := fun ⟨r, hr⟩ => hno r hr
          have hedge : (C₁.comp C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = C₂.edge u v := by
            simp [comp, Nat.not_lt.mpr (Nat.le_add_right N₁ u.val),
              Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), hno_ex]
          rw [hedge]
          split_ifs with huv
          · exact ih u.val (hv_idx ▸ C₂.dag u v huv) u rfl hno
          · rfl
        rw [hsum1, hsum2, ← Finset.sum_image
          (f := fun u : Fin N₂ => if C₂.edge u v = true then C₂.evalValZ2 (C₁.evalZ2 x) u else 0)
          (g := C₂.inputs) (fun a _ b _ h => C₂.inputs.injective h), add_comm]
        exact Finset.sum_sdiff (Finset.subset_univ _)
  exact hright (C₂.outputs j) (fun r => C₂.inputs_outputs_disjoint r j)

/-- Boolean semantic correctness of `XORCircuit.comp`. -/
theorem comp_eval {k N₁ N₂ : Nat} (C₁ : XORCircuit m k N₁) (C₂ : XORCircuit k n N₂)
    (x : Fin m → Bool) (j : Fin n) :
    (C₁.comp C₂).eval x j = C₂.eval (C₁.eval x) j := by
  rw [eval_eq_z2ToBool, comp_evalZ2, eval_eq_z2ToBool]
  congr 1
  have hfun : (fun r => boolToZ2 (C₁.eval x r)) = C₁.evalZ2 (fun i => boolToZ2 (x i)) :=
    funext (fun r => by rw [eval_eq_z2ToBool, boolToZ2_z2ToBool])
  rw [hfun]

/-- Helper output map for `XORCircuit.par`. -/
private def parOutputsFn {n₁ n₂ N₁ N₂ : Nat}
    (out₁ : Fin n₁ ↪ Fin N₁) (out₂ : Fin n₂ ↪ Fin N₂) (j : Fin (n₁ + n₂)) : Fin (N₁ + N₂) :=
  if h : j.val < n₁ then Fin.castAdd N₂ (out₁ ⟨j.val, h⟩)
  else Fin.natAdd N₁ (out₂ ⟨j.val - n₁, by omega⟩)

/-- Injectivity of `parOutputsFn`. -/
private theorem parOutputsFn_injective {n₁ n₂ N₁ N₂ : Nat}
    (out₁ : Fin n₁ ↪ Fin N₁) (out₂ : Fin n₂ ↪ Fin N₂) :
    Function.Injective (parOutputsFn out₁ out₂) := by
  intro j₁ j₂ heq
  unfold parOutputsFn at heq
  by_cases h1 : j₁.val < n₁ <;> by_cases h2 : j₂.val < n₁
  · simp only [h1, h2, ↓reduceDIte] at heq
    exact Fin.ext (congrArg (Fin.val : Fin n₁ → Nat) (out₁.injective (Fin.castAdd_inj.mp heq)))
  · simp only [h1, h2, ↓reduceDIte] at heq
    have hv := congrArg Fin.val heq; simp at hv; have := (out₁ ⟨j₁.val, h1⟩).isLt; omega
  · simp only [h1, h2, ↓reduceDIte] at heq
    have hv := congrArg Fin.val heq; simp at hv; have := (out₁ ⟨j₂.val, h2⟩).isLt; omega
  · simp only [h1, h2, ↓reduceDIte] at heq
    have hv := congrArg (Fin.val : Fin n₂ → Nat)
      (out₂.injective (Fin.ext (by have := congrArg Fin.val heq; simp at this; exact this)))
    dsimp only at hv
    exact Fin.ext (by omega)

/-- Output embedding for `XORCircuit.par`. -/
private def parOutputsEmb {n₁ n₂ N₁ N₂ : Nat}
    (out₁ : Fin n₁ ↪ Fin N₁) (out₂ : Fin n₂ ↪ Fin N₂) : Fin (n₁ + n₂) ↪ Fin (N₁ + N₂) :=
  ⟨parOutputsFn out₁ out₂, parOutputsFn_injective out₁ out₂⟩

/-- Parallel union `C₁.par C₂` sharing the `m` inputs of `C₁` and exposing `n₁ + n₂` outputs on
`Fin (N₁ + N₂)`, with exact wire additivity and depth `max d₁ d₂`. -/
noncomputable def par {n₁ n₂ N₁ N₂ : Nat} (C₁ : XORCircuit m n₁ N₁) (C₂ : XORCircuit m n₂ N₂) :
    XORCircuit m (n₁ + n₂) (N₁ + N₂) := by
  classical
  exact
  { edge := fun u v =>
      if hu : u.val < N₁ then
        if hv : v.val < N₁ then C₁.edge ⟨u.val, hu⟩ ⟨v.val, hv⟩
        else
          if h : ∃ i : Fin m, C₁.inputs i = ⟨u.val, hu⟩ then
            C₂.edge (C₂.inputs h.choose) ⟨v.val - N₁, by omega⟩
          else false
      else
        if hv : v.val < N₁ then false
        else
          if ∃ i : Fin m, C₂.inputs i = ⟨u.val - N₁, by omega⟩ then false
          else C₂.edge ⟨u.val - N₁, by omega⟩ ⟨v.val - N₁, by omega⟩
    dag := fun u v he => by
      split_ifs at he with hu hv h1 hv2 h2
      · exact C₁.dag _ _ he
      · omega
      · have hlt := C₂.dag ⟨u.val - N₁, by omega⟩ ⟨v.val - N₁, by omega⟩ he
        dsimp only at hlt; omega
    inputs := C₁.inputs.trans (Fin.castAddEmb N₂)
    outputs := parOutputsEmb C₁.outputs C₂.outputs
    inputs_indeg_zero := fun i u => by
      simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.val_castAdd,
        (C₁.inputs i).isLt, ↓reduceDIte]
      split_ifs with hu
      · exact C₁.inputs_indeg_zero i ⟨u.val, hu⟩
      · rfl
    outputs_outdeg_zero := fun j v => by
      have hout : (parOutputsEmb C₁.outputs C₂.outputs) j = parOutputsFn C₁.outputs C₂.outputs j := rfl
      rw [hout]; unfold parOutputsFn
      by_cases hj : j.val < n₁
      · simp only [hj, ↓reduceDIte, Fin.val_castAdd, (C₁.outputs ⟨j.val, hj⟩).isLt]
        by_cases hv : v.val < N₁
        · simp only [hv, ↓reduceDIte]
          exact C₁.outputs_outdeg_zero ⟨j.val, hj⟩ _
        · have hno : ¬ ∃ i : Fin m, C₁.inputs i = C₁.outputs ⟨j.val, hj⟩ := fun ⟨i, hi⟩ =>
            C₁.inputs_outputs_disjoint i ⟨j.val, hj⟩ hi
          simp [hv, hno]
      · simp only [hj, ↓reduceDIte, Fin.val_natAdd,
          Nat.not_lt.mpr (Nat.le_add_right N₁ (C₂.outputs ⟨j.val - n₁, by omega⟩).val)]
        by_cases hv : v.val < N₁
        · simp [hv]
        · have heq : (⟨N₁ + (C₂.outputs ⟨j.val - n₁, by omega⟩).val - N₁, by omega⟩ : Fin N₂) =
              C₂.outputs ⟨j.val - n₁, by omega⟩ := by ext; simp
          have hno : ¬ ∃ i : Fin m, C₂.inputs i = C₂.outputs ⟨j.val - n₁, by omega⟩ := fun ⟨i, hi⟩ =>
            C₂.inputs_outputs_disjoint i ⟨j.val - n₁, by omega⟩ hi
          simp only [hv, ↓reduceDIte, heq, hno, ↓reduceIte]
          exact C₂.outputs_outdeg_zero _ _
    inputs_outputs_disjoint := fun i j h => by
      change Fin.castAdd N₂ (C₁.inputs i) = parOutputsFn C₁.outputs C₂.outputs j at h
      unfold parOutputsFn at h
      by_cases hj : j.val < n₁
      · simp only [hj, ↓reduceDIte] at h
        exact C₁.inputs_outputs_disjoint i ⟨j.val, hj⟩ (Fin.castAdd_inj.mp h)
      · simp only [hj, ↓reduceDIte] at h
        have hv := congrArg Fin.val h; simp at hv; have := (C₁.inputs i).isLt; omega }

/-- Depth bound for `XORCircuit.par`: `max d₁ d₂`. -/
theorem par_hasDepth {n₁ n₂ N₁ N₂ d₁ d₂ : Nat} (C₁ : XORCircuit m n₁ N₁) (C₂ : XORCircuit m n₂ N₂)
    (h1 : C₁.HasDepth d₁) (h2 : C₂.HasDepth d₂) : (C₁.par C₂).HasDepth (max d₁ d₂) := by
  classical
  rcases h1 with ⟨L₁, hs₁, hl₁⟩
  rcases h2 with ⟨L₂, hs₂, hl₂⟩
  -- Normalize input layers of `C₁` to `0` (valid since inputs have indegree `0`).
  let L₁' (u : Fin N₁) : Nat := if ∃ i : Fin m, C₁.inputs i = u then 0 else L₁ u
  have hs₁' : ∀ u v : Fin N₁, C₁.edge u v = true → L₁' u < L₁' v := by
    intro u v he
    have hv_not : ¬ ∃ i : Fin m, C₁.inputs i = v := by
      rintro ⟨i, rfl⟩; rw [C₁.inputs_indeg_zero i u] at he; exact Bool.noConfusion he
    simp only [L₁', hv_not, ↓reduceIte]
    have hlt := hs₁ u v he
    split_ifs <;> omega
  refine ⟨fun v => if hv : v.val < N₁ then L₁' ⟨v.val, hv⟩ else L₂ ⟨v.val - N₁, by omega⟩, ?_, ?_⟩
  · intro u v he
    simp only [toArbitraryGateCircuit, par] at he
    split_ifs at he with hu hv hex hv2 h2in
    · simp only [hu, hv, ↓reduceDIte]
      exact hs₁' _ _ he
    · simp only [hu, hv, ↓reduceDIte, L₁', hex, ↓reduceIte]
      have hlt := hs₂ _ _ he; omega
    · simp only [hu, hv2, ↓reduceDIte]
      exact hs₂ _ _ he
  · intro v
    dsimp only
    split_ifs with hv
    · simp only [L₁']; split_ifs
      · exact Nat.zero_le _
      · exact le_trans (hl₁ _) (le_max_left _ _)
    · exact le_trans (hl₂ _) (le_max_right _ _)

/-- Exact wire-count additivity for `XORCircuit.par`: `(C₁.par C₂).wireCount = C₁.wireCount + C₂.wireCount`. -/
theorem par_wireCount {n₁ n₂ N₁ N₂ : Nat} (C₁ : XORCircuit m n₁ N₁) (C₂ : XORCircuit m n₂ N₂) :
    (C₁.par C₂).wireCount = C₁.wireCount + C₂.wireCount := by
  classical
  unfold wireCount ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph DiGraph.edgeCount
    toArbitraryGateCircuit
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only
  rw [Fin.sum_univ_add]
  have hleft : ∑ u : Fin N₁, ∑ v : Fin (N₁ + N₂),
      (if (C₁.par C₂).edge (Fin.castAdd N₂ u) v = true then 1 else 0) =
      (∑ u : Fin N₁, ∑ v : Fin N₁, if C₁.edge u v = true then 1 else 0) +
      (∑ i : Fin m, ∑ v : Fin N₂, if C₂.edge (C₂.inputs i) v = true then 1 else 0) := by
    trans (∑ u : Fin N₁, ∑ v : Fin N₁, if C₁.edge u v = true then 1 else 0) +
        (∑ u : Fin N₁, ∑ v : Fin N₂,
          if (C₁.par C₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true then 1 else 0)
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      rw [Fin.sum_univ_add]; congr 1
      apply Finset.sum_congr rfl; intro v _; simp [par, u.isLt, v.isLt]
    · congr 1
      have hsupp : ∑ u : Fin N₁, ∑ v : Fin N₂,
          (if (C₁.par C₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true then 1 else 0) =
          ∑ u ∈ Finset.univ.image C₁.inputs, ∑ v : Fin N₂,
            if (C₁.par C₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true then 1 else 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro u _ hnot
        apply Finset.sum_eq_zero; intro v _
        have hno : ¬ ∃ i : Fin m, C₁.inputs i = u := fun ⟨i, hi⟩ =>
          hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
        simp [par, u.isLt, Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), hno]
      rw [hsupp, Finset.sum_image (fun a _ b _ h => C₁.inputs.injective h)]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro v _
      have hex : ∃ i' : Fin m, C₁.inputs i' = C₁.inputs i := ⟨i, rfl⟩
      simp only [par, Fin.val_castAdd, (C₁.inputs i).isLt, ↓reduceDIte, Fin.val_natAdd,
        Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), Nat.add_sub_cancel_left, hex]
      rw [C₁.inputs.injective hex.choose_spec]
  have hright : ∑ u : Fin N₂, ∑ v : Fin (N₁ + N₂),
      (if (C₁.par C₂).edge (Fin.natAdd N₁ u) v = true then 1 else 0) =
      ∑ u ∈ (Finset.univ : Finset (Fin N₂)) \ Finset.univ.image C₂.inputs,
        ∑ v : Fin N₂, if C₂.edge u v = true then 1 else 0 := by
    have hstep1 : ∑ u : Fin N₂, ∑ v : Fin (N₁ + N₂),
        (if (C₁.par C₂).edge (Fin.natAdd N₁ u) v = true then 1 else 0) =
        ∑ u : Fin N₂, ∑ v : Fin N₂,
          if (C₁.par C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true then 1 else 0 := by
      apply Finset.sum_congr rfl; intro u _
      rw [Fin.sum_univ_add]
      have hz : ∑ v : Fin N₁,
          (if (C₁.par C₂).edge (Fin.natAdd N₁ u) (Fin.castAdd N₂ v) = true then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun v _ => by
          simp [par, v.isLt, Nat.not_lt.mpr (Nat.le_add_right N₁ u.val)])
      rw [hz, zero_add]
    rw [hstep1]
    have hsupp : ∑ u : Fin N₂, ∑ v : Fin N₂,
        (if (C₁.par C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true then 1 else 0) =
        ∑ u ∈ (Finset.univ : Finset (Fin N₂)) \ Finset.univ.image C₂.inputs, ∑ v : Fin N₂,
          if (C₁.par C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true then 1 else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hnot
      have hin : u ∈ Finset.univ.image C₂.inputs := by
        by_contra hc; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩)
      rcases Finset.mem_image.mp hin with ⟨i, _, rfl⟩
      apply Finset.sum_eq_zero; intro v _
      simp [par, Nat.not_lt.mpr (Nat.le_add_right N₁ (C₂.inputs i).val),
        Nat.not_lt.mpr (Nat.le_add_right N₁ v.val)]
    rw [hsupp]
    apply Finset.sum_congr rfl; intro u hu
    have hno : ¬ ∃ i : Fin m, C₂.inputs i = u := fun ⟨i, hi⟩ =>
      (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    apply Finset.sum_congr rfl; intro v _
    simp [par, Nat.not_lt.mpr (Nat.le_add_right N₁ u.val),
      Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), hno]
  rw [hleft, hright]
  have hpart : (∑ i : Fin m, ∑ v : Fin N₂, if C₂.edge (C₂.inputs i) v = true then 1 else 0) +
      (∑ u ∈ (Finset.univ : Finset (Fin N₂)) \ Finset.univ.image C₂.inputs,
        ∑ v : Fin N₂, if C₂.edge u v = true then 1 else 0) =
      ∑ u : Fin N₂, ∑ v : Fin N₂, if C₂.edge u v = true then 1 else 0 := by
    rw [← Finset.sum_image (f := fun u : Fin N₂ => ∑ v : Fin N₂, if C₂.edge u v = true then 1 else 0)
      (g := C₂.inputs) (fun a _ b _ h => C₂.inputs.injective h), add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  omega

/-- Semantic correctness of `XORCircuit.par`: first `n₁` outputs compute `C₁.eval`, remaining `n₂`
outputs compute `C₂.eval`. -/
theorem par_eval {n₁ n₂ N₁ N₂ : Nat} (C₁ : XORCircuit m n₁ N₁) (C₂ : XORCircuit m n₂ N₂)
    (x : Fin m → Bool) :
    (∀ j : Fin n₁, (C₁.par C₂).eval x (Fin.castAdd n₂ j) = C₁.eval x j) ∧
    (∀ j : Fin n₂, (C₁.par C₂).eval x (Fin.natAdd n₁ j) = C₂.eval x j) := by
  classical
  let xZ : Fin m → ZMod 2 := fun i => boolToZ2 (x i)
  have hleft : ∀ u : Fin N₁, (C₁.par C₂).evalValZ2 xZ (Fin.castAdd N₂ u) = C₁.evalValZ2 xZ u := by
    intro u
    induction hu_idx : u.val using Nat.strong_induction_on generalizing u with
    | h idx ih =>
        by_cases hex : ∃ i : Fin m, C₁.inputs i = u
        · rcases hex with ⟨i, rfl⟩
          rw [C₁.evalValZ2_input]; exact (C₁.par C₂).evalValZ2_input xZ i
        · have hno1 : ∀ i : Fin m, C₁.inputs i ≠ u := fun i hi => hex ⟨i, hi⟩
          have hno2 : ∀ i : Fin m, (C₁.par C₂).inputs i ≠ Fin.castAdd N₂ u := fun i hi =>
            hno1 i (Fin.castAdd_inj.mp hi)
          rw [evalValZ2_nonInput _ _ hno2, evalValZ2_nonInput _ _ hno1, Fin.sum_univ_add]
          have hz : ∑ w : Fin N₂, (if (C₁.par C₂).edge (Fin.natAdd N₁ w) (Fin.castAdd N₂ u) = true
              then (C₁.par C₂).evalValZ2 xZ (Fin.natAdd N₁ w) else 0) = 0 :=
            Finset.sum_eq_zero (fun w _ => by
              simp [par, u.isLt, Nat.not_lt.mpr (Nat.le_add_right N₁ w.val)])
          rw [hz, add_zero]
          apply Finset.sum_congr rfl; intro w _
          have he : (C₁.par C₂).edge (Fin.castAdd N₂ w) (Fin.castAdd N₂ u) = C₁.edge w u := by
            simp [par, w.isLt, u.isLt]
          rw [he]
          split_ifs with hwu
          · exact ih w.val (hu_idx ▸ C₁.dag w u hwu) w rfl
          · rfl
  have hright : ∀ v : Fin N₂, (∀ i : Fin m, C₂.inputs i ≠ v) →
      (C₁.par C₂).evalValZ2 xZ (Fin.natAdd N₁ v) = C₂.evalValZ2 xZ v := by
    intro v
    induction hv_idx : v.val using Nat.strong_induction_on generalizing v with
    | h idx ih =>
        intro hv_non
        have hno_par : ∀ i : Fin m, (C₁.par C₂).inputs i ≠ Fin.natAdd N₁ v := by
          intro i hi
          have hv := congrArg Fin.val hi
          simp only [par, Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.val_castAdd,
            Fin.val_natAdd] at hv
          have := (C₁.inputs i).isLt; omega
        rw [evalValZ2_nonInput _ _ hno_par, evalValZ2_nonInput _ _ hv_non, Fin.sum_univ_add]
        have hsum1 : ∑ u : Fin N₁,
            (if (C₁.par C₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true
              then (C₁.par C₂).evalValZ2 xZ (Fin.castAdd N₂ u) else 0) =
            ∑ i : Fin m, if C₂.edge (C₂.inputs i) v = true then C₂.evalValZ2 xZ (C₂.inputs i) else 0 := by
          have hsupp : ∑ u : Fin N₁,
              (if (C₁.par C₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true
                then (C₁.par C₂).evalValZ2 xZ (Fin.castAdd N₂ u) else 0) =
              ∑ u ∈ Finset.univ.image C₁.inputs,
                if (C₁.par C₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true
                  then (C₁.par C₂).evalValZ2 xZ (Fin.castAdd N₂ u) else 0 := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro u _ hnot
            have hno : ¬ ∃ i : Fin m, C₁.inputs i = u := fun ⟨i, hi⟩ =>
              hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
            simp [par, u.isLt, Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), hno]
          rw [hsupp, Finset.sum_image (fun a _ b _ h => C₁.inputs.injective h)]
          apply Finset.sum_congr rfl; intro i _
          have hex : ∃ i' : Fin m, C₁.inputs i' = C₁.inputs i := ⟨i, rfl⟩
          have hedge : (C₁.par C₂).edge (Fin.castAdd N₂ (C₁.inputs i)) (Fin.natAdd N₁ v) =
              C₂.edge (C₂.inputs i) v := by
            simp only [par, Fin.val_castAdd, (C₁.inputs i).isLt, ↓reduceDIte, Fin.val_natAdd,
              Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), Nat.add_sub_cancel_left, hex]
            rw [C₁.inputs.injective hex.choose_spec]
          rw [hedge, hleft (C₁.inputs i), C₁.evalValZ2_input, C₂.evalValZ2_input]
        have hsum2 : ∑ u : Fin N₂,
            (if (C₁.par C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true
              then (C₁.par C₂).evalValZ2 xZ (Fin.natAdd N₁ u) else 0) =
            ∑ u ∈ (Finset.univ : Finset (Fin N₂)) \ Finset.univ.image C₂.inputs,
              if C₂.edge u v = true then C₂.evalValZ2 xZ u else 0 := by
          have hsupp : ∑ u : Fin N₂,
              (if (C₁.par C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true
                then (C₁.par C₂).evalValZ2 xZ (Fin.natAdd N₁ u) else 0) =
              ∑ u ∈ (Finset.univ : Finset (Fin N₂)) \ Finset.univ.image C₂.inputs,
                if (C₁.par C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true
                  then (C₁.par C₂).evalValZ2 xZ (Fin.natAdd N₁ u) else 0 := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro u _ hnot
            have hin : u ∈ Finset.univ.image C₂.inputs := by
              by_contra hc; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩)
            rcases Finset.mem_image.mp hin with ⟨i, _, rfl⟩
            simp [par, Nat.not_lt.mpr (Nat.le_add_right N₁ (C₂.inputs i).val),
              Nat.not_lt.mpr (Nat.le_add_right N₁ v.val)]
          rw [hsupp]
          apply Finset.sum_congr rfl; intro u hu
          have hno : ∀ i : Fin m, C₂.inputs i ≠ u := fun i hi =>
            (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
          have hno_ex : ¬ ∃ i : Fin m, C₂.inputs i = u := fun ⟨i, hi⟩ => hno i hi
          have hedge : (C₁.par C₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = C₂.edge u v := by
            simp [par, Nat.not_lt.mpr (Nat.le_add_right N₁ u.val),
              Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), hno_ex]
          rw [hedge]
          split_ifs with huv
          · exact ih u.val (hv_idx ▸ C₂.dag u v huv) u rfl hno
          · rfl
        rw [hsum1, hsum2, ← Finset.sum_image
          (f := fun u : Fin N₂ => if C₂.edge u v = true then C₂.evalValZ2 xZ u else 0)
          (g := C₂.inputs) (fun a _ b _ h => C₂.inputs.injective h), add_comm]
        exact Finset.sum_sdiff (Finset.subset_univ _)
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [eval_eq_z2ToBool, eval_eq_z2ToBool]
    unfold evalZ2
    have hout : (C₁.par C₂).outputs (Fin.castAdd n₂ j) = Fin.castAdd N₂ (C₁.outputs j) := by
      change parOutputsFn C₁.outputs C₂.outputs (Fin.castAdd n₂ j) = _
      simp [parOutputsFn, j.isLt]
    rw [hout, hleft (C₁.outputs j)]
  · rw [eval_eq_z2ToBool, eval_eq_z2ToBool]
    unfold evalZ2
    have hout : (C₁.par C₂).outputs (Fin.natAdd n₁ j) = Fin.natAdd N₁ (C₂.outputs j) := by
      change parOutputsFn C₁.outputs C₂.outputs (Fin.natAdd n₁ j) = _
      simp [parOutputsFn, Nat.not_lt.mpr (Nat.le_add_right n₁ j.val)]
    rw [hout, hright (C₂.outputs j) (fun i => C₂.inputs_outputs_disjoint i j)]

/-- Depth-preserving top-layer collapse (`collapseTopLayer`, used in **Lemma 23**):
given `C : XORCircuit m n N` and a linear combination matrix `M : Fin n' → Fin n → Bool` specifying
each new output `j'` as the XOR of `{C.outputs j | M j' j = true}`, replaces `C`'s output layer
in-place on `Fin (N + n')` by wiring each new output directly to the mod-`2` symmetric difference
of the incoming neighborhoods of `{C.outputs j | M j' j = true}`, preserving depth `≤ d`. -/
def collapseTopLayer {n' : Nat} (C : XORCircuit m n N) (M : Fin n' → Fin n → Bool) :
    XORCircuit m n' (N + n') where
  edge u v :=
    if hu : u.val < N then
      if hv : v.val < N then
        -- Drop incoming edges to old output vertices (replaced by the collapsed top layer).
        if ∃ j : Fin n, C.outputs j = ⟨v.val, hv⟩ then false
        else C.edge ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else
        let j' : Fin n' := ⟨v.val - N, by omega⟩
        z2ToBool (∑ j : Fin n, if M j' j = true then boolToZ2 (C.edge ⟨u.val, hu⟩ (C.outputs j)) else 0)
    else false
  dag u v he := by
    split_ifs at he with hu hv h1
    · exact C.dag _ _ he
    · omega
  inputs := C.inputs.trans (Fin.castAddEmb n')
  outputs := Fin.natAddEmb N
  inputs_indeg_zero i u := by
    simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.val_castAdd,
      (C.inputs i).isLt, ↓reduceDIte]
    split_ifs with hu hex
    · rfl
    · exact C.inputs_indeg_zero i ⟨u.val, hu⟩
    · rfl
  outputs_outdeg_zero j' v := by
    simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right N j'.val),
      ↓reduceDIte]
  inputs_outputs_disjoint i j' h := by
    have hv := congrArg Fin.val h
    simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.natAddEmb_apply,
      Fin.val_castAdd, Fin.val_natAdd] at hv
    have := (C.inputs i).isLt; omega

/-- `collapseTopLayer` preserves circuit depth `d` without adding a new layer! -/
theorem collapseTopLayer_hasDepth {n' d : Nat} (C : XORCircuit m n N) (M : Fin n' → Fin n → Bool)
    (hdepth : C.HasDepth d) : (C.collapseTopLayer M).HasDepth d := by
  rcases hdepth with ⟨L, hstep, hle⟩
  refine ⟨fun v => if hv : v.val < N then L ⟨v.val, hv⟩ else d, ?_, ?_⟩
  · intro u v he
    simp only [toArbitraryGateCircuit, collapseTopLayer] at he
    split_ifs at he with hu hv hex
    · simp only [hu, hv, ↓reduceDIte]
      exact hstep _ _ he
    · simp only [hu, hv, ↓reduceDIte]
      -- Some `j` has `C.edge ⟨u.val, hu⟩ (C.outputs j) = true`, else sum is `0` (`z2ToBool 0 = false`).
      have hex_j : ∃ j : Fin n, C.edge ⟨u.val, hu⟩ (C.outputs j) = true := by
        by_contra hno
        push Not at hno
        have hz : (∑ j : Fin n, if M ⟨v.val - N, by omega⟩ j = true
            then boolToZ2 (C.edge ⟨u.val, hu⟩ (C.outputs j)) else 0) = 0 :=
          Finset.sum_eq_zero (fun j _ => by
            have hf : C.edge ⟨u.val, hu⟩ (C.outputs j) = false :=
              Bool.eq_false_iff.mpr (hno j)
            simp [hf, boolToZ2])
        rw [hz] at he; exact Bool.noConfusion he
      rcases hex_j with ⟨j, hj⟩
      have h1 := hstep ⟨u.val, hu⟩ (C.outputs j) hj
      have h2 := hle (C.outputs j)
      omega
  · intro v
    dsimp only
    split_ifs with hv
    · exact hle _
    · exact le_rfl

/-- Wire-count bound for `collapseTopLayer`: at most
`C.wireCount + ∑ j', ∑ j, if M j' j then C.indeg (C.outputs j) else 0`. -/
theorem collapseTopLayer_wireCount_le {n' : Nat} (C : XORCircuit m n N) (M : Fin n' → Fin n → Bool) :
    (C.collapseTopLayer M).wireCount ≤
      C.wireCount + ∑ j' : Fin n', ∑ j : Fin n, if M j' j = true then C.indeg (C.outputs j) else 0 := by
  unfold wireCount ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph DiGraph.edgeCount
    toArbitraryGateCircuit
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only
  rw [Fin.sum_univ_add]
  have hzero : ∑ u : Fin n', ∑ v : Fin (N + n'),
      (if (C.collapseTopLayer M).edge (Fin.natAdd N u) v = true then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => by
      simp [collapseTopLayer, Nat.not_lt.mpr (Nat.le_add_right N u.val)]))
  rw [hzero, add_zero]
  have hsplit : ∑ u : Fin N, ∑ v : Fin (N + n'),
      (if (C.collapseTopLayer M).edge (Fin.castAdd n' u) v = true then 1 else 0) =
      (∑ u : Fin N, ∑ v : Fin N,
        if (C.collapseTopLayer M).edge (Fin.castAdd n' u) (Fin.castAdd n' v) = true then 1 else 0) +
      (∑ j' : Fin n', ∑ u : Fin N,
        if (C.collapseTopLayer M).edge (Fin.castAdd n' u) (Fin.natAdd N j') = true then 1 else 0) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n'))), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    rw [Fin.sum_univ_add]
  rw [hsplit]
  apply Nat.add_le_add
  · apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    simp only [collapseTopLayer, Fin.val_castAdd, u.isLt, v.isLt, ↓reduceDIte]
    split_ifs <;> simp_all
  · apply Finset.sum_le_sum; intro j' _
    have hper : ∀ u : Fin N,
        (if (C.collapseTopLayer M).edge (Fin.castAdd n' u) (Fin.natAdd N j') = true then 1 else 0) ≤
        ∑ j : Fin n, if M j' j = true then (if C.edge u (C.outputs j) = true then 1 else 0) else 0 := by
      intro u
      by_cases he : (C.collapseTopLayer M).edge (Fin.castAdd n' u) (Fin.natAdd N j') = true
      · simp only [he, ↓reduceIte]
        -- Since `z2ToBool (∑ ...) = true`, some term has `M j' j = true` and `C.edge u (C.outputs j) = true`.
        have hex : ∃ j : Fin n, M j' j = true ∧ C.edge u (C.outputs j) = true := by
          by_contra hno
          push Not at hno
          have hz : (∑ j : Fin n, if M j' j = true then boolToZ2 (C.edge u (C.outputs j)) else 0) = 0 :=
            Finset.sum_eq_zero (fun j _ => by
              by_cases hmj : M j' j = true
              · have hf : C.edge u (C.outputs j) = false := Bool.eq_false_iff.mpr (hno j hmj)
                simp [hmj, hf, boolToZ2]
              · simp [hmj])
          simp only [collapseTopLayer, Fin.val_castAdd, u.isLt, Fin.val_natAdd,
            Nat.not_lt.mpr (Nat.le_add_right N j'.val), ↓reduceDIte, Nat.add_sub_cancel_left] at he
          rw [hz] at he; exact Bool.noConfusion he
        rcases hex with ⟨j, hmj, hej⟩
        calc 1 = (if M j' j = true then (if C.edge u (C.outputs j) = true then 1 else 0) else 0) := by
              simp [hmj, hej]
          _ ≤ ∑ j : Fin n, if M j' j = true then (if C.edge u (C.outputs j) = true then 1 else 0) else 0 :=
              Finset.single_le_sum (f := fun j => if M j' j = true then
                (if C.edge u (C.outputs j) = true then 1 else 0) else 0) (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ j)
      · simp [he]
    calc ∑ u : Fin N, (if (C.collapseTopLayer M).edge (Fin.castAdd n' u) (Fin.natAdd N j') = true then 1 else 0)
        ≤ ∑ u : Fin N, ∑ j : Fin n,
            if M j' j = true then (if C.edge u (C.outputs j) = true then 1 else 0) else 0 :=
          Finset.sum_le_sum (fun u _ => hper u)
      _ = ∑ j : Fin n, ∑ u : Fin N,
            if M j' j = true then (if C.edge u (C.outputs j) = true then 1 else 0) else 0 :=
          Finset.sum_comm
      _ = ∑ j : Fin n, if M j' j = true then C.indeg (C.outputs j) else 0 := by
          apply Finset.sum_congr rfl; intro j _
          by_cases hmj : M j' j = true
          · simp only [hmj, ↓reduceIte]
            unfold indeg
            rw [Finset.card_filter]
          · simp [hmj]

/-- Semantic correctness of `collapseTopLayer`: new output `j'` computes `⨁_{j : M j' j} C.eval x j`. -/
theorem collapseTopLayer_evalZ2 {n' : Nat} (C : XORCircuit m n N) (M : Fin n' → Fin n → Bool)
    (x : Fin m → ZMod 2) (j' : Fin n') :
    (C.collapseTopLayer M).evalZ2 x j' =
      ∑ j : Fin n, if M j' j = true then C.evalZ2 x j else 0 := by
  have hnon_out : ∀ v : Fin N, (∀ j : Fin n, C.outputs j ≠ v) →
      (C.collapseTopLayer M).evalValZ2 x (Fin.castAdd n' v) = C.evalValZ2 x v := by
    intro v
    induction hv_idx : v.val using Nat.strong_induction_on generalizing v with
    | h idx ih =>
        intro hv_no
        by_cases hex : ∃ i : Fin m, C.inputs i = v
        · rcases hex with ⟨i, rfl⟩
          rw [C.evalValZ2_input]; exact (C.collapseTopLayer M).evalValZ2_input x i
        · have hno1 : ∀ i : Fin m, C.inputs i ≠ v := fun i hi => hex ⟨i, hi⟩
          have hno2 : ∀ i : Fin m, (C.collapseTopLayer M).inputs i ≠ Fin.castAdd n' v := fun i hi =>
            hno1 i (Fin.castAdd_inj.mp hi)
          rw [evalValZ2_nonInput _ _ hno2, evalValZ2_nonInput _ _ hno1, Fin.sum_univ_add]
          have hz : ∑ w : Fin n',
              (if (C.collapseTopLayer M).edge (Fin.natAdd N w) (Fin.castAdd n' v) = true
                then (C.collapseTopLayer M).evalValZ2 x (Fin.natAdd N w) else 0) = 0 :=
            Finset.sum_eq_zero (fun w _ => by
              simp [collapseTopLayer, Nat.not_lt.mpr (Nat.le_add_right N w.val)])
          rw [hz, add_zero]
          apply Finset.sum_congr rfl; intro u _
          have hno_ex : ¬ ∃ j : Fin n, C.outputs j = v := fun ⟨j, hj⟩ => hv_no j hj
          have he : (C.collapseTopLayer M).edge (Fin.castAdd n' u) (Fin.castAdd n' v) = C.edge u v := by
            simp [collapseTopLayer, u.isLt, v.isLt, hno_ex]
          rw [he]
          split_ifs with huv
          · have hu_no : ∀ j : Fin n, C.outputs j ≠ u := by
              intro j hj; subst hj; rw [C.outputs_outdeg_zero j v] at huv; exact Bool.noConfusion huv
            exact ih u.val (hv_idx ▸ C.dag u v huv) u rfl hu_no
          · rfl
  unfold evalZ2
  rw [evalValZ2_nonInput _ _ (fun i => (C.collapseTopLayer M).inputs_outputs_disjoint i j'),
    Fin.sum_univ_add]
  have hz : ∑ w : Fin n',
      (if (C.collapseTopLayer M).edge (Fin.natAdd N w) ((C.collapseTopLayer M).outputs j') = true
        then (C.collapseTopLayer M).evalValZ2 x (Fin.natAdd N w) else 0) = 0 :=
    Finset.sum_eq_zero (fun w _ => by
      simp [collapseTopLayer, Nat.not_lt.mpr (Nat.le_add_right N w.val)])
  rw [hz, add_zero]
  -- Rewrite each term over `u : Fin N` via `boolToZ2 (edge) * evalValZ2 x u`.
  have hterm : ∀ u : Fin N,
      (if (C.collapseTopLayer M).edge (Fin.castAdd n' u) ((C.collapseTopLayer M).outputs j') = true
        then (C.collapseTopLayer M).evalValZ2 x (Fin.castAdd n' u) else 0) =
      ∑ j : Fin n, if M j' j = true then
        (if C.edge u (C.outputs j) = true then C.evalValZ2 x u else 0) else 0 := by
    intro u
    by_cases hu_out : ∃ j : Fin n, C.outputs j = u
    · rcases hu_out with ⟨j₀, rfl⟩
      have he0 : ∀ j : Fin n, C.edge (C.outputs j₀) (C.outputs j) = false :=
        fun j => C.outputs_outdeg_zero j₀ (C.outputs j)
      have hl : (C.collapseTopLayer M).edge (Fin.castAdd n' (C.outputs j₀))
          ((C.collapseTopLayer M).outputs j') = false := by
        simp only [collapseTopLayer, Fin.natAddEmb_apply, Fin.val_castAdd, (C.outputs j₀).isLt,
          Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right N j'.val), ↓reduceDIte, Nat.add_sub_cancel_left]
        have : (∑ j : Fin n, if M j' j = true then boolToZ2 (C.edge (C.outputs j₀) (C.outputs j)) else 0) = 0 :=
          Finset.sum_eq_zero (fun j _ => by simp [he0 j, boolToZ2])
        rw [this]; decide
      rw [hl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero; intro j _
      simp [he0 j]
    · have hu_no : ∀ j : Fin n, C.outputs j ≠ u := fun j hj => hu_out ⟨j, hj⟩
      rw [hnon_out u hu_no]
      have hmul : (if (C.collapseTopLayer M).edge (Fin.castAdd n' u)
          ((C.collapseTopLayer M).outputs j') = true then C.evalValZ2 x u else 0) =
          boolToZ2 ((C.collapseTopLayer M).edge (Fin.castAdd n' u)
            ((C.collapseTopLayer M).outputs j')) * C.evalValZ2 x u := by
        cases (C.collapseTopLayer M).edge (Fin.castAdd n' u) ((C.collapseTopLayer M).outputs j') <;>
          simp [boolToZ2]
      rw [hmul]
      simp only [collapseTopLayer, Fin.natAddEmb_apply, Fin.val_castAdd, u.isLt, Fin.val_natAdd,
        Nat.not_lt.mpr (Nat.le_add_right N j'.val), ↓reduceDIte, Nat.add_sub_cancel_left,
        boolToZ2_z2ToBool, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      by_cases hmj : M j' j = true
      · simp only [hmj, ↓reduceIte]
        cases C.edge u (C.outputs j) <;> simp [boolToZ2]
      · simp [hmj]
  calc ∑ u : Fin N, (if (C.collapseTopLayer M).edge (Fin.castAdd n' u) ((C.collapseTopLayer M).outputs j') = true
          then (C.collapseTopLayer M).evalValZ2 x (Fin.castAdd n' u) else 0)
      = ∑ u : Fin N, ∑ j : Fin n, if M j' j = true then
          (if C.edge u (C.outputs j) = true then C.evalValZ2 x u else 0) else 0 :=
        Finset.sum_congr rfl (fun u _ => hterm u)
    _ = ∑ j : Fin n, ∑ u : Fin N, if M j' j = true then
          (if C.edge u (C.outputs j) = true then C.evalValZ2 x u else 0) else 0 := Finset.sum_comm
    _ = ∑ j : Fin n, if M j' j = true then C.evalZ2 x j else 0 := by
        apply Finset.sum_congr rfl; intro j _
        by_cases hmj : M j' j = true
        · simp only [hmj, ↓reduceIte]
          exact (C.evalValZ2_nonInput x (fun i => C.inputs_outputs_disjoint i j)).symm
        · simp [hmj]

/-- Direct-skip top-layer extension (`addTopLayerWithInputs`, used in **Lemma 30**):
appends `n'` fresh top parity gates to `C : XORCircuit m n N` where each new output `j'` XORs both
selected outputs `{C.outputs j | MOut j' j}` and selected raw inputs `{C.inputs i | MIn j' i}`,
increasing depth by at most `1` and wire count by `∑ MOut + ∑ MIn` with zero relay overhead. -/
noncomputable def addTopLayerWithInputs {n' : Nat} (C : XORCircuit m n N)
    (MOut : Fin n' → Fin n → Bool) (MIn : Fin n' → Fin m → Bool) :
    XORCircuit m n' (N + n') := by
  classical
  exact
  { edge := fun u v =>
      if hu : u.val < N then
        if hv : v.val < N then C.edge ⟨u.val, hu⟩ ⟨v.val, hv⟩
        else
          let j' : Fin n' := ⟨v.val - N, by omega⟩
          let u' : Fin N := ⟨u.val, hu⟩
          if h1 : ∃ j : Fin n, C.outputs j = u' then MOut j' h1.choose
          else if h2 : ∃ i : Fin m, C.inputs i = u' then MIn j' h2.choose
          else false
      else false
    dag := fun u v he => by
      split_ifs at he with hu hv
      · exact C.dag _ _ he
      · omega
    inputs := C.inputs.trans (Fin.castAddEmb n')
    outputs := Fin.natAddEmb N
    inputs_indeg_zero := fun i u => by
      simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.val_castAdd,
        (C.inputs i).isLt, ↓reduceDIte]
      split_ifs with hu
      · exact C.inputs_indeg_zero i ⟨u.val, hu⟩
      · rfl
    outputs_outdeg_zero := fun j' v => by
      simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right N j'.val),
        ↓reduceDIte]
    inputs_outputs_disjoint := fun i j' h => by
      have hv := congrArg Fin.val h
      simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.natAddEmb_apply,
        Fin.val_castAdd, Fin.val_natAdd] at hv
      have := (C.inputs i).isLt; omega }

/-- Depth bound for `addTopLayerWithInputs`: at most `d + 1`. -/
theorem addTopLayerWithInputs_hasDepth {n' d : Nat} (C : XORCircuit m n N)
    (MOut : Fin n' → Fin n → Bool) (MIn : Fin n' → Fin m → Bool) (hdepth : C.HasDepth d) :
    (C.addTopLayerWithInputs MOut MIn).HasDepth (d + 1) := by
  rcases hdepth with ⟨L, hstep, hle⟩
  refine ⟨fun v => if hv : v.val < N then L ⟨v.val, hv⟩ else d + 1, ?_, ?_⟩
  · intro u v he
    simp only [toArbitraryGateCircuit, addTopLayerWithInputs] at he
    split_ifs at he with hu hv h1 h2
    · simp only [hu, hv, ↓reduceDIte]; exact hstep _ _ he
    · simp only [hu, hv, ↓reduceDIte]; have := hle ⟨u.val, hu⟩; omega
    · simp only [hu, hv, ↓reduceDIte]; have := hle ⟨u.val, hu⟩; omega
  · intro v; dsimp only; split_ifs with hv
    · have := hle ⟨v.val, hv⟩; omega
    · exact le_rfl

/-- Exact wire count of `addTopLayerWithInputs`. -/
theorem addTopLayerWithInputs_wireCount {n' : Nat} (C : XORCircuit m n N)
    (MOut : Fin n' → Fin n → Bool) (MIn : Fin n' → Fin m → Bool) :
    (C.addTopLayerWithInputs MOut MIn).wireCount =
      C.wireCount +
      (∑ j' : Fin n', ∑ j : Fin n, if MOut j' j = true then 1 else 0) +
      (∑ j' : Fin n', ∑ i : Fin m, if MIn j' i = true then 1 else 0) := by
  classical
  unfold wireCount ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph DiGraph.edgeCount
    toArbitraryGateCircuit
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only
  rw [Fin.sum_univ_add]
  have hz : ∑ u : Fin n', ∑ v : Fin (N + n'),
      (if (C.addTopLayerWithInputs MOut MIn).edge (Fin.natAdd N u) v = true then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => by
      simp [addTopLayerWithInputs, Nat.not_lt.mpr (Nat.le_add_right N u.val)]))
  rw [hz, add_zero]
  have hsplit : ∑ u : Fin N, ∑ v : Fin (N + n'),
      (if (C.addTopLayerWithInputs MOut MIn).edge (Fin.castAdd n' u) v = true then 1 else 0) =
      (∑ u : Fin N, ∑ v : Fin N, if C.edge u v = true then 1 else 0) +
      (∑ j' : Fin n', ∑ u : Fin N,
        if (C.addTopLayerWithInputs MOut MIn).edge (Fin.castAdd n' u) (Fin.natAdd N j') = true
        then 1 else 0) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n'))), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    rw [Fin.sum_univ_add]; congr 1
    apply Finset.sum_congr rfl; intro v _; simp [addTopLayerWithInputs, u.isLt, v.isLt]
  rw [hsplit, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j' _
  let SOut := Finset.univ.image C.outputs
  let SIn := Finset.univ.image C.inputs
  have hdisj : Disjoint SOut SIn := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
    exact C.inputs_outputs_disjoint i j hi
  have hsupp : ∑ u : Fin N,
      (if (C.addTopLayerWithInputs MOut MIn).edge (Fin.castAdd n' u) (Fin.natAdd N j') = true
        then 1 else 0) =
      ∑ u ∈ SOut ∪ SIn,
        if (C.addTopLayerWithInputs MOut MIn).edge (Fin.castAdd n' u) (Fin.natAdd N j') = true
        then 1 else 0 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hnot
    have hno1 : ¬ ∃ j : Fin n, C.outputs j = u := fun ⟨j, hj⟩ =>
      hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩))
    have hno2 : ¬ ∃ i : Fin m, C.inputs i = u := fun ⟨i, hi⟩ =>
      hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))
    simp [addTopLayerWithInputs, u.isLt, Nat.not_lt.mpr (Nat.le_add_right N j'.val), hno1, hno2]
  rw [hsupp, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h => C.outputs.injective h),
    Finset.sum_image (fun a _ b _ h => C.inputs.injective h)]
  congr 1
  · apply Finset.sum_congr rfl; intro j _
    have hex : ∃ j₁ : Fin n, C.outputs j₁ = C.outputs j := ⟨j, rfl⟩
    simp only [addTopLayerWithInputs, Fin.val_castAdd, (C.outputs j).isLt, Fin.val_natAdd,
      Nat.not_lt.mpr (Nat.le_add_right N j'.val), ↓reduceDIte, Nat.add_sub_cancel_left, hex]
    rw [C.outputs.injective hex.choose_spec]
  · apply Finset.sum_congr rfl; intro i _
    have hno1 : ¬ ∃ j : Fin n, C.outputs j = C.inputs i := fun ⟨j, hj⟩ =>
      C.inputs_outputs_disjoint i j hj.symm
    have hex2 : ∃ i₁ : Fin m, C.inputs i₁ = C.inputs i := ⟨i, rfl⟩
    simp only [addTopLayerWithInputs, Fin.val_castAdd, (C.inputs i).isLt, Fin.val_natAdd,
      Nat.not_lt.mpr (Nat.le_add_right N j'.val), ↓reduceDIte, Nat.add_sub_cancel_left, hno1, hex2]
    rw [C.inputs.injective hex2.choose_spec]

/-- Semantic correctness of `addTopLayerWithInputs`. -/
theorem addTopLayerWithInputs_evalZ2 {n' : Nat} (C : XORCircuit m n N)
    (MOut : Fin n' → Fin n → Bool) (MIn : Fin n' → Fin m → Bool)
    (x : Fin m → ZMod 2) (j' : Fin n') :
    (C.addTopLayerWithInputs MOut MIn).evalZ2 x j' =
      (∑ j : Fin n, if MOut j' j = true then C.evalZ2 x j else 0) +
      (∑ i : Fin m, if MIn j' i = true then x i else 0) := by
  classical
  have hsub : ∀ u : Fin N, (C.addTopLayerWithInputs MOut MIn).evalValZ2 x (Fin.castAdd n' u) =
      C.evalValZ2 x u := by
    intro u
    induction hu_idx : u.val using Nat.strong_induction_on generalizing u with
    | h idx ih =>
        by_cases hex : ∃ i : Fin m, C.inputs i = u
        · rcases hex with ⟨i, rfl⟩
          rw [C.evalValZ2_input]; exact (C.addTopLayerWithInputs MOut MIn).evalValZ2_input x i
        · have hno1 : ∀ i : Fin m, C.inputs i ≠ u := fun i hi => hex ⟨i, hi⟩
          have hno2 : ∀ i : Fin m, (C.addTopLayerWithInputs MOut MIn).inputs i ≠ Fin.castAdd n' u :=
            fun i hi => hno1 i (Fin.castAdd_inj.mp hi)
          rw [evalValZ2_nonInput _ _ hno2, evalValZ2_nonInput _ _ hno1, Fin.sum_univ_add]
          have hz : ∑ w : Fin n',
              (if (C.addTopLayerWithInputs MOut MIn).edge (Fin.natAdd N w) (Fin.castAdd n' u) = true
                then (C.addTopLayerWithInputs MOut MIn).evalValZ2 x (Fin.natAdd N w) else 0) = 0 :=
            Finset.sum_eq_zero (fun w _ => by
              simp [addTopLayerWithInputs, Nat.not_lt.mpr (Nat.le_add_right N w.val)])
          rw [hz, add_zero]
          apply Finset.sum_congr rfl; intro w _
          have he : (C.addTopLayerWithInputs MOut MIn).edge (Fin.castAdd n' w) (Fin.castAdd n' u) =
              C.edge w u := by simp [addTopLayerWithInputs, w.isLt, u.isLt]
          rw [he]
          split_ifs with hwu
          · exact ih w.val (hu_idx ▸ C.dag w u hwu) w rfl
          · rfl
  unfold evalZ2
  rw [evalValZ2_nonInput _ _ (fun i => (C.addTopLayerWithInputs MOut MIn).inputs_outputs_disjoint i j'),
    Fin.sum_univ_add]
  have hz : ∑ w : Fin n',
      (if (C.addTopLayerWithInputs MOut MIn).edge (Fin.natAdd N w)
          ((C.addTopLayerWithInputs MOut MIn).outputs j') = true
        then (C.addTopLayerWithInputs MOut MIn).evalValZ2 x (Fin.natAdd N w) else 0) = 0 :=
    Finset.sum_eq_zero (fun w _ => by
      simp [addTopLayerWithInputs, Nat.not_lt.mpr (Nat.le_add_right N w.val)])
  rw [hz, add_zero]
  let SOut := Finset.univ.image C.outputs
  let SIn := Finset.univ.image C.inputs
  have hdisj : Disjoint SOut SIn := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
    exact C.inputs_outputs_disjoint i j hi
  have hsupp : ∑ u : Fin N,
      (if (C.addTopLayerWithInputs MOut MIn).edge (Fin.castAdd n' u)
          ((C.addTopLayerWithInputs MOut MIn).outputs j') = true
        then (C.addTopLayerWithInputs MOut MIn).evalValZ2 x (Fin.castAdd n' u) else 0) =
      ∑ u ∈ SOut ∪ SIn,
        if (C.addTopLayerWithInputs MOut MIn).edge (Fin.castAdd n' u)
            ((C.addTopLayerWithInputs MOut MIn).outputs j') = true
          then (C.addTopLayerWithInputs MOut MIn).evalValZ2 x (Fin.castAdd n' u) else 0 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hnot
    have hno1 : ¬ ∃ j : Fin n, C.outputs j = u := fun ⟨j, hj⟩ =>
      hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩))
    have hno2 : ¬ ∃ i : Fin m, C.inputs i = u := fun ⟨i, hi⟩ =>
      hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))
    simp [addTopLayerWithInputs, Fin.natAddEmb_apply, u.isLt,
      Nat.not_lt.mpr (Nat.le_add_right N j'.val), hno1, hno2]
  rw [hsupp, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h => C.outputs.injective h),
    Finset.sum_image (fun a _ b _ h => C.inputs.injective h)]
  congr 1
  · apply Finset.sum_congr rfl; intro j _
    have hex : ∃ j₁ : Fin n, C.outputs j₁ = C.outputs j := ⟨j, rfl⟩
    have hedge : (C.addTopLayerWithInputs MOut MIn).edge (Fin.castAdd n' (C.outputs j))
        ((C.addTopLayerWithInputs MOut MIn).outputs j') = MOut j' j := by
      simp only [addTopLayerWithInputs, Fin.natAddEmb_apply, Fin.val_castAdd, (C.outputs j).isLt,
        Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right N j'.val), ↓reduceDIte, Nat.add_sub_cancel_left, hex]
      rw [C.outputs.injective hex.choose_spec]
    rw [hedge, hsub (C.outputs j)]
  · apply Finset.sum_congr rfl; intro i _
    have hno1 : ¬ ∃ j : Fin n, C.outputs j = C.inputs i := fun ⟨j, hj⟩ =>
      C.inputs_outputs_disjoint i j hj.symm
    have hex2 : ∃ i₁ : Fin m, C.inputs i₁ = C.inputs i := ⟨i, rfl⟩
    have hedge : (C.addTopLayerWithInputs MOut MIn).edge (Fin.castAdd n' (C.inputs i))
        ((C.addTopLayerWithInputs MOut MIn).outputs j') = MIn j' i := by
      simp only [addTopLayerWithInputs, Fin.natAddEmb_apply, Fin.val_castAdd, (C.inputs i).isLt,
        Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right N j'.val), ↓reduceDIte, Nat.add_sub_cancel_left,
        hno1, hex2]
      rw [C.inputs.injective hex2.choose_spec]
    rw [hedge, hsub (C.inputs i), C.evalValZ2_input]

/-- **Circuit Transpose (`XORCircuit.transpose`, used in Corollary 33 / IKOS '08):**
Reverses every wire of `C : XORCircuit m n N` via `Fin.rev` and swaps inputs with outputs,
preserving wire count and depth verbatim while transposing the linear map `G ↦ Gᵀ` over `𝔽₂`. -/
def transpose (C : XORCircuit m n N) : XORCircuit n m N where
  edge u v := C.edge (Fin.rev v) (Fin.rev u)
  dag u v he := by
    have h := C.dag (Fin.rev v) (Fin.rev u) he
    simp only [Fin.val_rev] at h
    omega
  inputs := C.outputs.trans Fin.revPerm.toEmbedding
  outputs := C.inputs.trans Fin.revPerm.toEmbedding
  inputs_indeg_zero j u := by
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Fin.revPerm_apply,
      Fin.rev_rev]
    exact C.outputs_outdeg_zero j (Fin.rev u)
  outputs_outdeg_zero i v := by
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Fin.revPerm_apply,
      Fin.rev_rev]
    exact C.inputs_indeg_zero i (Fin.rev v)
  inputs_outputs_disjoint j i h := by
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Fin.revPerm_apply] at h
    exact C.inputs_outputs_disjoint i j (Fin.rev_injective h).symm

/-- `transpose` preserves wire count exactly. -/
theorem transpose_wireCount (C : XORCircuit m n N) : C.transpose.wireCount = C.wireCount := by
  unfold wireCount ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph DiGraph.edgeCount
    toArbitraryGateCircuit transpose
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun v => ?_)
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun u => ?_)
  rfl

/-- `transpose` preserves circuit depth `d` exactly. -/
theorem transpose_hasDepth {d : Nat} (C : XORCircuit m n N) (hdepth : C.HasDepth d) :
    C.transpose.HasDepth d := by
  rcases hdepth with ⟨L, hstep, hle⟩
  refine ⟨fun v => d - L (Fin.rev v), ?_, fun v => Nat.sub_le d _⟩
  intro u v he
  simp only [toArbitraryGateCircuit, transpose] at he
  dsimp only
  have h1 := hstep (Fin.rev v) (Fin.rev u) he
  have h2 := hle (Fin.rev u)
  omega

/-- Adjointness / transpose bilinear identity over `𝔽₂`:
`∑ j, C.evalZ2 x j * y j = ∑ i, x i * C.transpose.evalZ2 y i`. -/
theorem transpose_dot_eq (C : XORCircuit m n N) (x : Fin m → ZMod 2) (y : Fin n → ZMod 2) :
    (∑ j : Fin n, C.evalZ2 x j * y j) = ∑ i : Fin m, x i * C.transpose.evalZ2 y i := by
  classical
  -- Prove the stronger vertex-level identity by telescoping over `Fin N`!
  -- For every vertex `v`, let `A v := C.evalValZ2 x v` and `B v := C.transpose.evalValZ2 y (Fin.rev v)`.
  let A (v : Fin N) : ZMod 2 := C.evalValZ2 x v
  let B (v : Fin N) : ZMod 2 := C.transpose.evalValZ2 y (Fin.rev v)
  -- Key identity: `∑ v, A v * B v` decomposes from both inputs and outputs of `C`.
  have hA_eq : ∀ v : Fin N, A v =
      (if h : ∃ i : Fin m, C.inputs i = v then x h.choose else 0) +
      ∑ u : Fin N, if C.edge u v = true then A u else 0 := by
    intro v
    by_cases hex : ∃ i : Fin m, C.inputs i = v
    · rcases hex with ⟨i, rfl⟩
      have hz : ∑ u : Fin N, (if C.edge u (C.inputs i) = true then A u else 0) = 0 :=
        Finset.sum_eq_zero (fun u _ => by simp [C.inputs_indeg_zero i u])
      have hex' : ∃ j : Fin m, C.inputs j = C.inputs i := ⟨i, rfl⟩
      simp only [A, C.evalValZ2_input, hex', ↓reduceDIte, hz, add_zero]
      rw [C.inputs.injective hex'.choose_spec]
    · have hno : ∀ i : Fin m, C.inputs i ≠ v := fun i hi => hex ⟨i, hi⟩
      simp only [A, hex, ↓reduceDIte, zero_add]
      exact C.evalValZ2_nonInput x hno
  have hB_eq : ∀ u : Fin N, B u =
      (if h : ∃ j : Fin n, C.outputs j = u then y h.choose else 0) +
      ∑ v : Fin N, if C.edge u v = true then B v else 0 := by
    intro u
    by_cases hex : ∃ j : Fin n, C.outputs j = u
    · rcases hex with ⟨j, rfl⟩
      have hz : ∑ v : Fin N, (if C.edge (C.outputs j) v = true then B v else 0) = 0 :=
        Finset.sum_eq_zero (fun v _ => by simp [C.outputs_outdeg_zero j v])
      have hex' : ∃ j' : Fin n, C.outputs j' = C.outputs j := ⟨j, rfl⟩
      simp only [B, hex', ↓reduceDIte, hz, add_zero]
      have hin : C.transpose.evalValZ2 y (Fin.rev (C.outputs j)) = y j :=
        C.transpose.evalValZ2_input y j
      rw [hin, C.outputs.injective hex'.choose_spec]
    · have hno : ∀ j : Fin n, C.transpose.inputs j ≠ Fin.rev u := fun j hj =>
        hex ⟨j, Fin.rev_injective hj⟩
      simp only [B, hex, ↓reduceDIte, zero_add]
      rw [C.transpose.evalValZ2_nonInput y hno]
      refine Fintype.sum_equiv Fin.revPerm _ _ (fun v => ?_)
      simp [transpose, Fin.revPerm]
  have hsum1 : ∑ v : Fin N, A v * B v =
      (∑ i : Fin m, x i * B (C.inputs i)) +
      ∑ v : Fin N, ∑ u : Fin N, if C.edge u v = true then A u * B v else 0 := by
    calc ∑ v : Fin N, A v * B v
        = ∑ v : Fin N, ((if h : ∃ i : Fin m, C.inputs i = v then x h.choose else 0) * B v +
            (∑ u : Fin N, if C.edge u v = true then A u else 0) * B v) := by
          apply Finset.sum_congr rfl; intro v _; rw [hA_eq v, add_mul]
      _ = (∑ v : Fin N, (if h : ∃ i : Fin m, C.inputs i = v then x h.choose else 0) * B v) +
          (∑ v : Fin N, ∑ u : Fin N, if C.edge u v = true then A u * B v else 0) := by
          rw [Finset.sum_add_distrib]; congr 1
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro u _; split_ifs <;> simp
      _ = (∑ i : Fin m, x i * B (C.inputs i)) +
          (∑ v : Fin N, ∑ u : Fin N, if C.edge u v = true then A u * B v else 0) := by
          congr 1
          have hsupp : ∑ v : Fin N, (if h : ∃ i : Fin m, C.inputs i = v then x h.choose else 0) * B v =
              ∑ v ∈ Finset.univ.image C.inputs,
                (if h : ∃ i : Fin m, C.inputs i = v then x h.choose else 0) * B v := by
            symm; apply Finset.sum_subset (Finset.subset_univ _)
            intro v _ hnot
            have hno : ¬ ∃ i : Fin m, C.inputs i = v := fun ⟨i, hi⟩ =>
              hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
            simp [hno]
          rw [hsupp, Finset.sum_image (fun a _ b _ h => C.inputs.injective h)]
          apply Finset.sum_congr rfl; intro i _
          have hex : ∃ i' : Fin m, C.inputs i' = C.inputs i := ⟨i, rfl⟩
          simp only [hex, ↓reduceDIte]; rw [C.inputs.injective hex.choose_spec]
  have hsum2 : ∑ u : Fin N, A u * B u =
      (∑ j : Fin n, A (C.outputs j) * y j) +
      ∑ u : Fin N, ∑ v : Fin N, if C.edge u v = true then A u * B v else 0 := by
    calc ∑ u : Fin N, A u * B u
        = ∑ u : Fin N, (A u * (if h : ∃ j : Fin n, C.outputs j = u then y h.choose else 0) +
            A u * ∑ v : Fin N, if C.edge u v = true then B v else 0) := by
          apply Finset.sum_congr rfl; intro u _; rw [hB_eq u, mul_add]
      _ = (∑ u : Fin N, A u * (if h : ∃ j : Fin n, C.outputs j = u then y h.choose else 0)) +
          (∑ u : Fin N, ∑ v : Fin N, if C.edge u v = true then A u * B v else 0) := by
          rw [Finset.sum_add_distrib]; congr 1
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp
      _ = (∑ j : Fin n, A (C.outputs j) * y j) +
          (∑ u : Fin N, ∑ v : Fin N, if C.edge u v = true then A u * B v else 0) := by
          congr 1
          have hsupp : ∑ u : Fin N, A u * (if h : ∃ j : Fin n, C.outputs j = u then y h.choose else 0) =
              ∑ u ∈ Finset.univ.image C.outputs,
                A u * (if h : ∃ j : Fin n, C.outputs j = u then y h.choose else 0) := by
            symm; apply Finset.sum_subset (Finset.subset_univ _)
            intro u _ hnot
            have hno : ¬ ∃ j : Fin n, C.outputs j = u := fun ⟨j, hj⟩ =>
              hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
            simp [hno]
          rw [hsupp, Finset.sum_image (fun a _ b _ h => C.outputs.injective h)]
          apply Finset.sum_congr rfl; intro j _
          have hex : ∃ j' : Fin n, C.outputs j' = C.outputs j := ⟨j, rfl⟩
          simp only [hex, ↓reduceDIte]; rw [C.outputs.injective hex.choose_spec]
  have hcomm : (∑ v : Fin N, ∑ u : Fin N, if C.edge u v = true then A u * B v else 0) =
      ∑ u : Fin N, ∑ v : Fin N, if C.edge u v = true then A u * B v else 0 := Finset.sum_comm
  have heq : (∑ j : Fin n, A (C.outputs j) * y j) +
      (∑ u : Fin N, ∑ v : Fin N, if C.edge u v = true then A u * B v else 0) =
      (∑ i : Fin m, x i * B (C.inputs i)) +
      (∑ u : Fin N, ∑ v : Fin N, if C.edge u v = true then A u * B v else 0) := by
    rw [← hsum2, hsum1, hcomm]
  exact add_right_cancel heq

/-- **Range Detector (`(m, n, ℓ, k, r, s)`-Range Detector, GKPV 2012/2013):**
An `XORCircuit` with `m` inputs and `n` outputs such that every input of Hamming weight in
`[ℓ, k]` produces an output of Hamming weight in `[r, s]`. -/
def IsRangeDetector (C : XORCircuit m n N) (l k r s : Nat) : Prop :=
  ∀ x : Fin m → Bool, l ≤ hammingWeight x → hammingWeight x ≤ k →
    r ≤ hammingWeight (C.eval x) ∧ hammingWeight (C.eval x) ≤ s

/-- Any `(m, n, 1, m, r, n)`-range detector with `ρ * n ≤ m` and `δ * n ≤ r` computes a
`(ρ, δ)`-good binary linear error-correcting code! -/
theorem rangeDetector_isGoodCode (C : XORCircuit m n N) {r s : Nat} {ρ δ : ℝ}
    (hdet : C.IsRangeDetector 1 m r s) (hρ : ρ * (n : ℝ) ≤ (m : ℝ)) (hδ : δ * (n : ℝ) ≤ (r : ℝ)) :
    IsGoodCode C.toArbitraryGateCircuit.eval ρ δ := by
  refine ⟨hρ, ?_⟩
  intro x₁ x₂ hne
  let d : Fin m → Bool := fun i => xor (x₁ i) (x₂ i)
  have hd_pos : 1 ≤ hammingWeight d := by
    rw [one_le_hammingWeight_iff]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨i, ?_⟩
    cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all [d]
  have hd_le : hammingWeight d ≤ m := hammingWeight_le d
  have hwt := (hdet d hd_pos hd_le).1
  have hdist_eq : hammingDist (C.toArbitraryGateCircuit.eval x₁) (C.toArbitraryGateCircuit.eval x₂) =
      hammingWeight (C.eval d) := by
    rw [hammingDist_eq_hammingWeight_xor]
    congr 1; funext j; exact (C.eval_xor x₁ x₂ j).symm
  rw [hdist_eq]
  exact hδ.trans (by exact_mod_cast hwt)

end XORCircuit

/-! ## Section 2: Chernoff (`Lem 35`), Odd-Parity (`Lem 36`, `Prop 37`), Collisions, `Prop 17` -/

/-- Independent (possibly non-identical) Bernoulli product distribution on `Fin M → Bool` with
coordinate probabilities `p : Fin M → ℝ`. -/
def bernoulliProdIndepDist (M : Nat) (p : Fin M → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    FinDist (Fin M → Bool) where
  wt ω := ∏ i : Fin M, if ω i = true then p i else 1 - p i
  nonneg ω := Finset.prod_nonneg (fun i _ => by split_ifs; exact hp0 i; linarith [hp1 i])
  sum_one := by
    have h := Fintype.prod_sum (fun (i : Fin M) (b : Bool) => if b = true then p i else 1 - p i)
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
      Finset.prod_const_one] at h
    exact h.symm

/-- Product expectation factorization under `bernoulliProdIndepDist`. -/
theorem bernoulliProdIndep_expect_prod {M : Nat} {p : Fin M → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (f : Fin M → Bool → ℝ) :
    (bernoulliProdIndepDist M p hp0 hp1).expect (fun ω => ∏ i : Fin M, f i (ω i)) =
      ∏ i : Fin M, (p i * f i true + (1 - p i) * f i false) := by
  unfold FinDist.expect bernoulliProdIndepDist
  simp only
  have h1 : (∑ ω : Fin M → Bool,
      (∏ i : Fin M, if ω i = true then p i else 1 - p i) * (∏ i : Fin M, f i (ω i))) =
      ∑ ω : Fin M → Bool, ∏ i : Fin M, (if ω i = true then p i else 1 - p i) * f i (ω i) :=
    Finset.sum_congr rfl (fun _ _ => (Finset.prod_mul_distrib).symm)
  rw [h1, ← Fintype.prod_sum (f := fun i b => (if b = true then p i else 1 - p i) * f i b)]
  apply Finset.prod_congr rfl; intro i _
  simp

/-- Pointwise product monotonicity for nonnegative real-valued functions on any `Finset`. -/
theorem prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
      have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hga0 : 0 ≤ g a := le_trans hfa0 hfga
      have hfs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      have hrec := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hfga hrec hfs0 hga0

/-- **Lemma 35 — Multiplicative Chernoff Upper Tail (GKPV 2012/2013, Appendix 7.1):**
For independent Bernoulli indicators `X_i ~ Ber(p_i)` with mean `μ = ∑ i, p_i` and any `ε > 0`:
`Pr[∑ X_i ≥ (1 + ε) μ] ≤ (e^ε / (1 + ε)^(1 + ε))^μ ≤ (e / (1 + ε))^((1 + ε) μ)`. -/
theorem lemma35_chernoff_upper {M : Nat} {p : Fin M → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let μ : ℝ := ∑ i : Fin M, p i
    let dist := bernoulliProdIndepDist M p hp0 hp1
    dist.prob (fun ω => (1 + ε) * μ ≤ ∑ i : Fin M, if ω i = true then (1 : ℝ) else 0) ≤
      (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ μ ∧
    (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ μ ≤ (Real.exp 1 / (1 + ε)) ^ ((1 + ε) * μ) := by
  intro μ dist
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg (fun i _ => hp0 i)
  have h1ε : 0 < 1 + ε := by linarith
  have hsecond : (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ μ ≤ (Real.exp 1 / (1 + ε)) ^ ((1 + ε) * μ) := by
    have hbase : Real.exp ε / (1 + ε) ^ (1 + ε) ≤ (Real.exp 1 / (1 + ε)) ^ (1 + ε) := by
      calc Real.exp ε / (1 + ε) ^ (1 + ε)
          ≤ Real.exp (1 + ε) / (1 + ε) ^ (1 + ε) :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
              (Real.rpow_nonneg (le_of_lt h1ε) _)
        _ = (Real.exp 1 / (1 + ε)) ^ (1 + ε) := by
            rw [Real.div_rpow (le_of_lt (Real.exp_pos 1)) (le_of_lt h1ε), ← Real.exp_one_rpow]
    calc (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ μ
        ≤ ((Real.exp 1 / (1 + ε)) ^ (1 + ε)) ^ μ :=
          Real.rpow_le_rpow (by positivity) hbase hμ0
      _ = (Real.exp 1 / (1 + ε)) ^ ((1 + ε) * μ) := (Real.rpow_mul (by positivity) _ _).symm
  refine ⟨?_, hsecond⟩
  let t : ℝ := Real.log (1 + ε)
  have ht0 : 0 < t := Real.log_pos (by linarith)
  have het : Real.exp t = 1 + ε := Real.exp_log h1ε
  let g (ω : Fin M → Bool) : ℝ := Real.exp (t * ∑ i : Fin M, if ω i = true then (1 : ℝ) else 0)
  have hmgf : dist.expect g ≤ Real.exp (ε * μ) := by
    have hg_prod : g = fun ω => ∏ i : Fin M, Real.exp (t * if ω i = true then (1 : ℝ) else 0) := by
      funext ω; unfold g; rw [Finset.mul_sum, Real.exp_sum]
    rw [hg_prod]
    unfold dist
    rw [bernoulliProdIndep_expect_prod hp0 hp1 (fun _ b => Real.exp (t * if b = true then (1 : ℝ) else 0))]
    calc ∏ i : Fin M, (p i * Real.exp (t * 1) + (1 - p i) * Real.exp (t * 0))
        = ∏ i : Fin M, (1 + p i * ε) := by
          apply Finset.prod_congr rfl; intro i _
          rw [mul_one, mul_zero, Real.exp_zero, het]; ring
      _ ≤ ∏ i : Fin M, Real.exp (p i * ε) := by
          apply prod_le_prod_real
          · intro i _; have := hp0 i; positivity
          · intro i _; linarith [Real.add_one_le_exp (p i * ε)]
      _ = Real.exp (ε * μ) := by
          rw [← Real.exp_sum, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro i _; ring
  let thr : ℝ := Real.exp (t * ((1 + ε) * μ))
  have hthr_pos : 0 < thr := Real.exp_pos _
  have hmono : dist.prob (fun ω => (1 + ε) * μ ≤ ∑ i : Fin M, if ω i = true then (1 : ℝ) else 0) ≤
      dist.prob (fun ω => thr ≤ g ω) := by
    unfold FinDist.prob
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (le_of_lt ht0))
    · intro ω _ _; exact dist.nonneg ω
  have hmark := dist.markov_ineq (f := g) (fun _ => le_of_lt (Real.exp_pos _)) hthr_pos
  have hthr_eq : thr = ((1 + ε) ^ (1 + ε)) ^ μ := by
    unfold thr t
    rw [← Real.rpow_def_of_pos h1ε, Real.rpow_mul (le_of_lt h1ε)]
  have hrhs_eq : Real.exp (ε * μ) / thr = (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ μ := by
    rw [hthr_eq, Real.div_rpow (le_of_lt (Real.exp_pos ε)) (Real.rpow_nonneg (le_of_lt h1ε) _),
      ← Real.exp_mul]
  calc dist.prob (fun ω => (1 + ε) * μ ≤ ∑ i : Fin M, if ω i = true then (1 : ℝ) else 0)
      ≤ dist.prob (fun ω => thr ≤ g ω) := hmono
    _ ≤ dist.expect g / thr := hmark
    _ ≤ Real.exp (ε * μ) / thr := div_le_div_of_nonneg_right hmgf (le_of_lt hthr_pos)
    _ = (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ μ := hrhs_eq

/-- Elementary calculus inequality for **Lemma 35** lower tail: for all `0 ≤ ε < 1`,
`0 ≤ (1 - ε) * log (1 - ε) + ε - ε ^ 2 / 2`. -/
theorem chernoff_lower_log_ineq {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 ≤ (1 - ε) * Real.log (1 - ε) + ε - ε ^ 2 / 2 := by
  let g (x : ℝ) : ℝ := (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (-Real.log (1 - x) - x) x := by
    intro x hx
    have h1x : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hval : (0 : ℝ) - 1 = -1 := by ring
      rwa [hval] at h
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - x)) x :=
      hsub.log h1x
    have hprod : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x))) x :=
      hsub.mul hlog
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have hcomb := (hprod.add (hasDerivAt_id x)).sub hsq
    have hfn : (fun t : ℝ => (1 - t) * Real.log (1 - t) + t - t ^ 2 / 2) = g := rfl
    have hval : (-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x)) + 1 - (2 * x ^ (2 - 1)) / 2 =
        -Real.log (1 - x) - x := by
      field_simp [h1x]; ring
    rw [← hval]; exact hcomb
  have hcont : ContinuousOn g (Set.Ico 0 1) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont
    · intro x hx
      rw [interior_Ico] at hx
      exact (hderiv x ⟨le_of_lt hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hderiv x ⟨le_of_lt hx.1, hx.2⟩).deriv]
      have hlog_le := Real.log_le_sub_one_of_pos (by linarith [hx.2] : 0 < 1 - x)
      linarith
  have h0 : g 0 = 0 := by simp [g]
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hε0, hε1⟩ hε0
  simpa [h0, g] using hle

/-- **Lemma 35 — Multiplicative Chernoff Lower Tail (GKPV 2012/2013, Appendix 7.1):**
For independent Bernoulli indicators `X_i ~ Ber(p_i)` with mean `μ = ∑ i, p_i` and any `0 < ε < 1`:
`Pr[∑ X_i ≤ (1 - ε) μ] ≤ (e^(-ε) / (1 - ε)^(1 - ε))^μ ≤ exp(-ε^2 μ / 2)`. -/
theorem lemma35_chernoff_lower {M : Nat} {p : Fin M → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let μ : ℝ := ∑ i : Fin M, p i
    let dist := bernoulliProdIndepDist M p hp0 hp1
    dist.prob (fun ω => (∑ i : Fin M, if ω i = true then (1 : ℝ) else 0) ≤ (1 - ε) * μ) ≤
      (Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ μ ∧
    (Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ μ ≤ Real.exp (-(ε ^ 2 * μ / 2)) := by
  intro μ dist
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg (fun i _ => hp0 i)
  have h1ε : 0 < 1 - ε := by linarith
  have hsecond : (Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ μ ≤ Real.exp (-(ε ^ 2 * μ / 2)) := by
    have hbase : Real.exp (-ε) / (1 - ε) ^ (1 - ε) ≤ Real.exp (-(ε ^ 2 / 2)) := by
      rw [Real.rpow_def_of_pos h1ε, ← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have hineq := chernoff_lower_log_ineq (le_of_lt hε0) hε1
      linarith
    calc (Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ μ
        ≤ (Real.exp (-(ε ^ 2 / 2))) ^ μ := Real.rpow_le_rpow (by positivity) hbase hμ0
      _ = Real.exp (-(ε ^ 2 * μ / 2)) := by rw [← Real.exp_mul]; congr 1; ring
  refine ⟨?_, hsecond⟩
  let t : ℝ := -Real.log (1 - ε)
  have ht0 : 0 < t := by
    have : Real.log (1 - ε) < 0 := Real.log_neg h1ε (by linarith)
    linarith
  have het : Real.exp (-t) = 1 - ε := by unfold t; rw [neg_neg, Real.exp_log h1ε]
  let g (ω : Fin M → Bool) : ℝ := Real.exp (-t * ∑ i : Fin M, if ω i = true then (1 : ℝ) else 0)
  have hmgf : dist.expect g ≤ Real.exp (-ε * μ) := by
    have hg_prod : g = fun ω => ∏ i : Fin M, Real.exp (-t * if ω i = true then (1 : ℝ) else 0) := by
      funext ω; unfold g; rw [Finset.mul_sum, Real.exp_sum]
    rw [hg_prod]
    unfold dist
    rw [bernoulliProdIndep_expect_prod hp0 hp1 (fun _ b => Real.exp (-t * if b = true then (1 : ℝ) else 0))]
    calc ∏ i : Fin M, (p i * Real.exp (-t * 1) + (1 - p i) * Real.exp (-t * 0))
        = ∏ i : Fin M, (1 + (-p i * ε)) := by
          apply Finset.prod_congr rfl; intro i _
          rw [mul_one, mul_zero, Real.exp_zero, het]; ring
      _ ≤ ∏ i : Fin M, Real.exp (-p i * ε) := by
          apply prod_le_prod_real
          · intro i _
            have h1 : p i * ε ≤ 1 := by
              calc p i * ε ≤ 1 * 1 := mul_le_mul (hp1 i) (le_of_lt hε1) (le_of_lt hε0) (by norm_num)
                _ = 1 := one_mul 1
            linarith
          · intro i _; linarith [Real.add_one_le_exp (-p i * ε)]
      _ = Real.exp (-ε * μ) := by
          rw [← Real.exp_sum, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro i _; ring
  let thr : ℝ := Real.exp (-t * ((1 - ε) * μ))
  have hthr_pos : 0 < thr := Real.exp_pos _
  have hmono : dist.prob (fun ω => (∑ i : Fin M, if ω i = true then (1 : ℝ) else 0) ≤ (1 - ε) * μ) ≤
      dist.prob (fun ω => thr ≤ g ω) := by
    unfold FinDist.prob
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact Real.exp_le_exp.mpr (by nlinarith)
    · intro ω _ _; exact dist.nonneg ω
  have hmark := dist.markov_ineq (f := g) (fun _ => le_of_lt (Real.exp_pos _)) hthr_pos
  have hthr_eq : thr = ((1 - ε) ^ (1 - ε)) ^ μ := by
    unfold thr t
    have h1 : - -Real.log (1 - ε) * ((1 - ε) * μ) = Real.log (1 - ε) * ((1 - ε) * μ) := by ring
    rw [h1, ← Real.rpow_def_of_pos h1ε, Real.rpow_mul (le_of_lt h1ε)]
  have hrhs_eq : Real.exp (-ε * μ) / thr = (Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ μ := by
    rw [hthr_eq, Real.div_rpow (le_of_lt (Real.exp_pos (-ε))) (Real.rpow_nonneg (le_of_lt h1ε) _),
      ← Real.exp_mul]
  calc dist.prob (fun ω => (∑ i : Fin M, if ω i = true then (1 : ℝ) else 0) ≤ (1 - ε) * μ)
      ≤ dist.prob (fun ω => thr ≤ g ω) := hmono
    _ ≤ dist.expect g / thr := hmark
    _ ≤ Real.exp (-ε * μ) / thr := div_le_div_of_nonneg_right hmgf (le_of_lt hthr_pos)
    _ = (Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ μ := hrhs_eq

/-- **Lemma 36 (Odd-Parity Probability of Independent Bernoullis, GKPV 2012/2013):**
For `ℓ` i.i.d. `Bernoulli(α)` variables, `Pr[∑ X_i ≡ 1 (mod 2)] = (1 - (1 - 2 α)^ℓ) / 2`. -/
theorem lemma36_parity_odd_prob (ℓ : Nat) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (bernoulliProdDist ℓ hα0 hα1).prob
      (fun ω => (Finset.univ.filter (fun i : Fin ℓ => ω i = true)).card % 2 = 1) =
      (1 - (1 - 2 * α) ^ ℓ) / 2 := by
  rw [FinDist.prob_eq_expect_ite]
  have hind : (fun ω : Fin ℓ → Bool =>
      if (Finset.univ.filter (fun i : Fin ℓ => ω i = true)).card % 2 = 1 then (1 : ℝ) else 0) =
      fun ω => (1 / 2 : ℝ) - (1 / 2 : ℝ) * ∏ i : Fin ℓ, if ω i = true then (-1 : ℝ) else 1 := by
    funext ω
    have hprod : (∏ i : Fin ℓ, if ω i = true then (-1 : ℝ) else 1) =
        (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin ℓ => ω i = true)).card := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [hprod]
    rcases Nat.even_or_odd (Finset.univ.filter (fun i : Fin ℓ => ω i = true)).card with hev | hodd
    · have hmod : (Finset.univ.filter (fun i : Fin ℓ => ω i = true)).card % 2 = 0 :=
        Nat.even_iff.mp hev
      rw [hev.neg_one_pow]
      simp [hmod]
    · have hmod : (Finset.univ.filter (fun i : Fin ℓ => ω i = true)).card % 2 = 1 :=
        Nat.odd_iff.mp hodd
      rw [hodd.neg_one_pow]
      simp [hmod]; ring
  rw [hind, FinDist.expect_sub, FinDist.expect_const, FinDist.expect_const_mul,
    bernoulliProd_expect_prod hα0 hα1 (fun _ b => if b = true then (-1 : ℝ) else 1)]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hterm : (∏ _i : Fin ℓ, (α * (-1 : ℝ) + (1 - α) * 1)) = (1 - 2 * α) ^ ℓ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; ring
  rw [hterm]; ring

/-- Uniform distribution over `L`-tuples `Fin L → Fin n` (`0 < n`). -/
noncomputable def uniformTupleDist (L n : Nat) (hn : 0 < n) : FinDist (Fin L → Fin n) where
  wt _ := 1 / (n : ℝ) ^ L
  nonneg _ := by positivity
  sum_one := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp

/-- Product expectation factorization under `uniformTupleDist`. -/
theorem uniformTuple_expect_prod {L n : Nat} (hn : 0 < n) (f : Fin L → Fin n → ℝ) :
    (uniformTupleDist L n hn).expect (fun y => ∏ i : Fin L, f i (y i)) =
      ∏ i : Fin L, ((∑ u : Fin n, f i u) / (n : ℝ)) := by
  unfold FinDist.expect uniformTupleDist
  simp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : ∑ y : Fin L → Fin n, (1 / (n : ℝ) ^ L) * (∏ i : Fin L, f i (y i)) =
      (1 / (n : ℝ) ^ L) * ∑ y : Fin L → Fin n, ∏ i : Fin L, f i (y i) := (Finset.mul_sum _ _ _).symm
  rw [h1, ← Fintype.prod_sum, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  field_simp

/-- **Proposition 37 (Uniform Sampling Odd-Parity Bounds, GKPV 2012/2013):**
For `n ≥ 1`, `S ⊆ Fin n` with `2 * S.card ≤ n` (`α = S.card / n`), and `ℓ ≥ 1`, choosing
`X ∈ (Fin n)^ℓ` uniformly gives `Pr[|{i | X i ∈ S}| odd] = (1 - (1 - 2 α)^ℓ) / 2 ≤ 1/2`,
bounded below by `min 1 (α * ℓ) / 4` (strictly `<` whenever `0 < S.card`). -/
theorem proposition37_uniform_sample_odd_prob {n ℓ : Nat} (hn : 0 < n) (hℓ : 1 ≤ ℓ)
    (S : Finset (Fin n)) (hS : 2 * S.card ≤ n) :
    let α : ℝ := (S.card : ℝ) / (n : ℝ)
    let pOdd := (uniformTupleDist ℓ n hn).prob
      (fun X => (Finset.univ.filter (fun i : Fin ℓ => X i ∈ S)).card % 2 = 1)
    pOdd = (1 - (1 - 2 * α) ^ ℓ) / 2 ∧
    min 1 (α * (ℓ : ℝ)) / 4 ≤ pOdd ∧ pOdd ≤ 1 / 2 ∧
    (0 < S.card → min 1 (α * (ℓ : ℝ)) / 4 < pOdd) := by
  intro α pOdd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hα0 : 0 ≤ α := by positivity
  have hαhalf : 2 * α ≤ 1 := by
    unfold α
    have hnat : (2 * S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hS
    rw [mul_div_assoc', div_le_one hn_pos]; linarith
  have h12α0 : 0 ≤ 1 - 2 * α := by linarith
  have hpOdd_eq : pOdd = (1 - (1 - 2 * α) ^ ℓ) / 2 := by
    unfold pOdd
    rw [FinDist.prob_eq_expect_ite]
    have hind : (fun X : Fin ℓ → Fin n =>
        if (Finset.univ.filter (fun i : Fin ℓ => X i ∈ S)).card % 2 = 1 then (1 : ℝ) else 0) =
        fun X => (1 / 2 : ℝ) - (1 / 2 : ℝ) * ∏ i : Fin ℓ, if X i ∈ S then (-1 : ℝ) else 1 := by
      funext X
      have hprod : (∏ i : Fin ℓ, if X i ∈ S then (-1 : ℝ) else 1) =
          (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin ℓ => X i ∈ S)).card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rw [hprod]
      rcases Nat.even_or_odd (Finset.univ.filter (fun i : Fin ℓ => X i ∈ S)).card with hev | hodd
      · have hmod := Nat.even_iff.mp hev; rw [hev.neg_one_pow]; simp [hmod]
      · have hmod := Nat.odd_iff.mp hodd; rw [hodd.neg_one_pow]; simp [hmod]; ring
    rw [hind, FinDist.expect_sub, FinDist.expect_const, FinDist.expect_const_mul,
      uniformTuple_expect_prod hn (fun _ u => if u ∈ S then (-1 : ℝ) else 1)]
    have hinner : ∀ _i : Fin ℓ,
        (∑ u : Fin n, if u ∈ S then (-1 : ℝ) else 1) / (n : ℝ) = 1 - 2 * α := by
      intro _
      have hsum : (∑ u : Fin n, if u ∈ S then (-1 : ℝ) else 1) = (n : ℝ) - 2 * (S.card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hf1 : (Finset.univ.filter (fun u : Fin n => u ∈ S)).card = S.card := by
          congr 1; ext u; simp
        have hf2 : (Finset.univ.filter (fun u : Fin n => u ∉ S)).card = n - S.card := by
          have : Finset.univ.filter (fun u : Fin n => u ∉ S) = Finset.univ \ S := by ext u; simp
          rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hSn : S.card ≤ n := by omega
        rw [hf1, hf2, Nat.cast_sub hSn]; ring
      rw [hsum]; unfold α; field_simp
    have hprod_eq : (∏ i : Fin ℓ, (∑ u : Fin n, if u ∈ S then (-1 : ℝ) else 1) / (n : ℝ)) =
        (1 - 2 * α) ^ ℓ := by
      calc ∏ i : Fin ℓ, (∑ u : Fin n, if u ∈ S then (-1 : ℝ) else 1) / (n : ℝ)
          = ∏ _i : Fin ℓ, (1 - 2 * α) := Finset.prod_congr rfl (fun i _ => hinner i)
        _ = (1 - 2 * α) ^ ℓ := by simp [Finset.prod_const]
    rw [hprod_eq]; ring
  have hle_half : pOdd ≤ 1 / 2 := by
    rw [hpOdd_eq]
    have hnn : 0 ≤ (1 - 2 * α) ^ ℓ := pow_nonneg h12α0 ℓ
    linarith
  have hstrict : 0 < S.card → min 1 (α * (ℓ : ℝ)) / 4 < pOdd := by
    intro hSpos
    have hα_pos : 0 < α := div_pos (by exact_mod_cast hSpos) hn_pos
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    have h1lt : 1 - 2 * α < Real.exp (-2 * α) := by
      have h := Real.add_one_lt_exp (by linarith : (-2 * α) ≠ 0)
      linarith
    have hpow_lt : (1 - 2 * α) ^ ℓ < Real.exp (-(2 * α * (ℓ : ℝ))) := by
      calc (1 - 2 * α) ^ ℓ < (Real.exp (-2 * α)) ^ ℓ :=
            pow_lt_pow_left₀ h1lt h12α0 (by omega)
        _ = Real.exp (-(2 * α * (ℓ : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpOdd_eq]
    by_cases hcase : α * (ℓ : ℝ) ≤ 1
    · rw [min_eq_right hcase]
      -- `exp (2 u) ≥ 1 + 2 u + 2 u^2` implies `exp (-2 u) < 1 - u / 2` for `0 < u ≤ 1`.
      set u : ℝ := α * (ℓ : ℝ)
      have hu_pos : 0 < u := mul_pos hα_pos hℓ_pos
      have hexp_ge : 1 + 2 * u + 2 * u ^ 2 ≤ Real.exp (2 * u) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * u) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hprod_gt : 1 < (1 - u / 2) * Real.exp (2 * u) := by
        have h1 : (1 - u / 2) * (1 + 2 * u + 2 * u ^ 2) = 1 + 3 * u / 2 + u ^ 2 * (1 - u) := by ring
        have h2 : 1 < (1 - u / 2) * (1 + 2 * u + 2 * u ^ 2) := by
          rw [h1]; nlinarith [sq_nonneg u]
        have h3 := mul_le_mul_of_nonneg_left hexp_ge (by linarith : 0 ≤ 1 - u / 2)
        linarith
      have hexp_lt : Real.exp (-(2 * u)) < 1 - u / 2 := by
        rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
        linarith
      have hpow_lt' : (1 - 2 * α) ^ ℓ < Real.exp (-(2 * u)) := by
        simpa [u, mul_assoc] using hpow_lt
      linarith
    · push Not at hcase
      rw [min_eq_left (le_of_lt hcase)]
      have hexp2 : (5 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hexp_lt : Real.exp (-(2 * α * (ℓ : ℝ))) < 1 / 4 := by
        have h1 : Real.exp (-(2 * α * (ℓ : ℝ))) ≤ Real.exp (-2) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-2) < 1 / 4 := by
          rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
          linarith
        linarith
      linarith
  have hweak : min 1 (α * (ℓ : ℝ)) / 4 ≤ pOdd := by
    by_cases hS0 : S.card = 0
    · have hαz : α = 0 := by simp [α, hS0]
      rw [hpOdd_eq, hαz]; norm_num
    · exact le_of_lt (hstrict (Nat.pos_of_ne_zero hS0))
  exact ⟨hpOdd_eq, hweak, hle_half, hstrict⟩

/-- Half-skip random sampling distribution on `Fin L → Option (Fin n)` (`0 < n`):
each coordinate independently picks `none` with probability `1 / 2` and `some u` with probability
`1 / (2 * n)` for each `u : Fin n`. -/
noncomputable def halfSkipDist (L n : Nat) (hn : 0 < n) : FinDist (Fin L → Option (Fin n)) where
  wt f := ∏ i : Fin L, match f i with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * (n : ℝ))
  nonneg f := Finset.prod_nonneg (fun i _ => by cases f i <;> positivity)
  sum_one := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h := Fintype.prod_sum (fun (_i : Fin L) (o : Option (Fin n)) =>
      match o with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * (n : ℝ)))
    have hinner :
        (∑ o : Option (Fin n), match o with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * (n : ℝ))) = 1 := by
      rw [Fintype.sum_option]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    simp only [hinner, Finset.prod_const_one] at h
    exact h.symm

/-- Product expectation factorization under `halfSkipDist`. -/
theorem halfSkip_expect_prod {L n : Nat} (hn : 0 < n) (g : Fin L → Option (Fin n) → ℝ) :
    (halfSkipDist L n hn).expect (fun f => ∏ i : Fin L, g i (f i)) =
      ∏ i : Fin L, ((1 / 2 : ℝ) * g i none + (1 / (2 * (n : ℝ))) * ∑ u : Fin n, g i (some u)) := by
  unfold FinDist.expect halfSkipDist
  simp only
  have h1 : ∑ f : Fin L → Option (Fin n),
      (∏ i : Fin L, match f i with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * (n : ℝ))) *
      (∏ i : Fin L, g i (f i)) =
      ∑ f : Fin L → Option (Fin n), ∏ i : Fin L,
        (match f i with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * (n : ℝ))) * g i (f i) :=
    Finset.sum_congr rfl (fun _ _ => (Finset.prod_mul_distrib).symm)
  rw [h1, ← Fintype.prod_sum (f := fun i o =>
    (match o with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * (n : ℝ))) * g i o)]
  apply Finset.prod_congr rfl; intro i _
  rw [Fintype.sum_option, Finset.mul_sum]

/-- **Half-Skip Odd-Parity Lemma (GKPV 2012/2013, used in Lemmas 23, 25, 30):**
For ANY `S ⊆ Fin n` (without needing `|S| ≤ n / 2`!) of density `α = S.card / n`, under
`halfSkipDist L n hn` the probability that `|{i | ∃ u ∈ S, f i = some u}|` is odd equals
`(1 - (1 - α)^L) / 2 ≤ 1 / 2`, and is at least `1 / 4` whenever `2 ≤ α * L`. -/
theorem proposition37_half_skip {L n : Nat} (hn : 0 < n) (S : Finset (Fin n)) :
    let α : ℝ := (S.card : ℝ) / (n : ℝ)
    let pOdd := (halfSkipDist L n hn).prob
      (fun f => (Finset.univ.filter (fun i : Fin L => (match f i with
        | none => false | some u => decide (u ∈ S)) = true)).card % 2 = 1)
    pOdd = (1 - (1 - α) ^ L) / 2 ∧ pOdd ≤ 1 / 2 ∧ (2 ≤ α * (L : ℝ) → 1 / 4 ≤ pOdd) := by
  intro α pOdd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    unfold α; rw [div_le_one hn_pos]
    exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  have hpOdd_eq : pOdd = (1 - (1 - α) ^ L) / 2 := by
    unfold pOdd
    rw [FinDist.prob_eq_expect_ite]
    have hind : (fun f : Fin L → Option (Fin n) =>
        if (Finset.univ.filter (fun i : Fin L => (match f i with
          | none => false | some u => decide (u ∈ S)) = true)).card % 2 = 1 then (1 : ℝ) else 0) =
        fun f => (1 / 2 : ℝ) - (1 / 2 : ℝ) * ∏ i : Fin L,
          match f i with | none => (1 : ℝ) | some u => if u ∈ S then (-1 : ℝ) else 1 := by
      funext f
      have hprod : (∏ i : Fin L, match f i with | none => (1 : ℝ) | some u => if u ∈ S then (-1 : ℝ) else 1) =
          (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin L => (match f i with
            | none => false | some u => decide (u ∈ S)) = true)).card := by
        have hstep : (∏ i : Fin L, match f i with | none => (1 : ℝ) | some u => if u ∈ S then (-1 : ℝ) else 1) =
            ∏ i : Fin L, if (match f i with | none => false | some u => decide (u ∈ S)) = true
              then (-1 : ℝ) else 1 := by
          apply Finset.prod_congr rfl; intro i _
          cases f i with
          | none => simp
          | some u => by_cases hu : u ∈ S <;> simp [hu]
        rw [hstep, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rw [hprod]
      rcases Nat.even_or_odd (Finset.univ.filter (fun i : Fin L => (match f i with
          | none => false | some u => decide (u ∈ S)) = true)).card with hev | hodd
      · have hmod := Nat.even_iff.mp hev; rw [hev.neg_one_pow]; simp [hmod]
      · have hmod := Nat.odd_iff.mp hodd; rw [hodd.neg_one_pow]; simp [hmod]; ring
    rw [hind, FinDist.expect_sub, FinDist.expect_const, FinDist.expect_const_mul,
      halfSkip_expect_prod hn (fun _ o => match o with
        | none => (1 : ℝ) | some u => if u ∈ S then (-1 : ℝ) else 1)]
    have hinner : ∀ _i : Fin L,
        (1 / 2 : ℝ) * 1 + 1 / (2 * (n : ℝ)) * (∑ u : Fin n, if u ∈ S then (-1 : ℝ) else 1) = 1 - α := by
      intro _
      have hsum : (∑ u : Fin n, if u ∈ S then (-1 : ℝ) else 1) = (n : ℝ) - 2 * (S.card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hf1 : (Finset.univ.filter (fun u : Fin n => u ∈ S)).card = S.card := by
          congr 1; ext u; simp
        have hf2 : (Finset.univ.filter (fun u : Fin n => u ∉ S)).card = n - S.card := by
          have : Finset.univ.filter (fun u : Fin n => u ∉ S) = Finset.univ \ S := by ext u; simp
          rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hSn : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
        rw [hf1, hf2, Nat.cast_sub hSn]; ring
      rw [hsum]; unfold α; field_simp; ring
    have hprod_eq : (∏ i : Fin L, ((1 / 2 : ℝ) * 1 +
        1 / (2 * (n : ℝ)) * ∑ u : Fin n, if u ∈ S then (-1 : ℝ) else 1)) = (1 - α) ^ L := by
      calc _ = ∏ _i : Fin L, (1 - α) := Finset.prod_congr rfl (fun i _ => hinner i)
        _ = (1 - α) ^ L := by simp [Finset.prod_const]
    rw [hprod_eq]; ring
  refine ⟨hpOdd_eq, ?_, ?_⟩
  · rw [hpOdd_eq]; linarith [pow_nonneg (by linarith : 0 ≤ 1 - α) L]
  · intro h2
    rw [hpOdd_eq]
    have h1 : (1 - α) ^ L ≤ Real.exp (-(α * (L : ℝ))) := by
      calc (1 - α) ^ L ≤ (Real.exp (-α)) ^ L :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-α)]) L
        _ = Real.exp (-(α * (L : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2' : Real.exp (-(α * (L : ℝ))) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-2) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 2)]
      have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      linarith
    linarith

/-- Number of sequential collisions in a tuple `y : Fin L → Fin n`: indices `i` whose value `y i`
already appeared at some strictly earlier index `j < i`. -/
def collisionCount {L n : Nat} (y : Fin L → Fin n) : Nat :=
  (Finset.univ.filter (fun i : Fin L => ∃ j : Fin L, j.val < i.val ∧ y j = y i)).card

/-- Distinct-image identity: `(Finset.univ.image y).card + collisionCount y = L`. -/
theorem card_image_add_collisionCount {L n : Nat} (y : Fin L → Fin n) :
    (Finset.univ.image y).card + collisionCount y = L := by
  classical
  let nonColl := Finset.univ.filter (fun i : Fin L => ¬ ∃ j : Fin L, j.val < i.val ∧ y j = y i)
  have hbij : nonColl.card = (Finset.univ.image y).card := by
    refine Finset.card_bij (fun i _ => y i) ?_ ?_ ?_
    · intro i _; exact Finset.mem_image_of_mem y (Finset.mem_univ i)
    · intro i₁ h1 i₂ h2 heq
      have hn1 := (Finset.mem_filter.mp h1).2
      have hn2 := (Finset.mem_filter.mp h2).2
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hn2 ⟨i₁, hlt, heq⟩
      · exact hn1 ⟨i₂, hgt, heq.symm⟩
    · intro u hu
      have hex : ∃ k : Nat, ∃ hk : k < L, y ⟨k, hk⟩ = u := by
        rcases Finset.mem_image.mp hu with ⟨i, _, hi⟩
        exact ⟨i.val, i.isLt, hi⟩
      let k₀ := Nat.find hex
      have hk₀ := Nat.find_spec hex
      refine ⟨⟨k₀, hk₀.1⟩, ?_, hk₀.2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨j, hjlt, hj_eq⟩
      exact Nat.find_min hex hjlt ⟨j.isLt, hj_eq.trans hk₀.2⟩
  rw [← hbij]
  unfold collisionCount
  dsimp only [nonColl]
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin L)))
    (p := fun i : Fin L => ∃ j : Fin L, j.val < i.val ∧ y j = y i)
  simp only [Finset.card_univ, Fintype.card_fin] at hcompl
  omega

/-- Unique-neighbor lower bound from `collisionCount`: at least `L - 2 * collisionCount y`
elements of `Fin n` appear **exactly once** in `y : Fin L → Fin n`. -/
theorem card_unique_occurrences_ge {L n : Nat} (y : Fin L → Fin n) :
    L ≤ (Finset.univ.filter (fun u : Fin n => (Finset.univ.filter (fun i : Fin L => y i = u)).card = 1)).card +
      2 * collisionCount y := by
  classical
  let img := Finset.univ.image y
  let uniq := Finset.univ.filter (fun u : Fin n => (Finset.univ.filter (fun i : Fin L => y i = u)).card = 1)
  let mult := img.filter (fun u : Fin n => 2 ≤ (Finset.univ.filter (fun i : Fin L => y i = u)).card)
  have hpart : img.card ≤ uniq.card + mult.card := by
    have hsub : img ⊆ uniq ∪ mult := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      have hpos : 0 < (Finset.univ.filter (fun j : Fin L => y j = y i)).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      rw [Finset.mem_union]
      by_cases h1 : (Finset.univ.filter (fun j : Fin L => y j = y i)).card = 1
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hu, by omega⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Every `u ∈ mult` contributes at least one collision (its second occurrence in `Fin L`).
  have hmult_le : mult.card ≤ collisionCount y := by
    have hsum_fiber : ∑ u ∈ img, (Finset.univ.filter (fun i : Fin L => y i = u)).card = L := by
      have h := Finset.card_eq_sum_card_fiberwise (f := y) (s := (Finset.univ : Finset (Fin L)))
        (t := img) (fun i _ => Finset.mem_image_of_mem y (Finset.mem_univ i))
      simpa [Finset.card_univ, Fintype.card_fin] using h.symm
    have hsum_lb : img.card + mult.card ≤ ∑ u ∈ img, (Finset.univ.filter (fun i : Fin L => y i = u)).card := by
      have hterm : ∀ u ∈ img, (1 + if u ∈ mult then 1 else 0) ≤
          (Finset.univ.filter (fun i : Fin L => y i = u)).card := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        have hpos : 0 < (Finset.univ.filter (fun j : Fin L => y j = y i)).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        by_cases hm : y i ∈ mult
        · have h2 := (Finset.mem_filter.mp hm).2; simp only [hm, ↓reduceIte]; omega
        · simp only [hm, ↓reduceIte, add_zero]; exact Nat.succ_le_of_lt hpos
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one] at h1
      have hfilt : img.filter (fun u => u ∈ mult) = mult := by
        ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro h; exact (Finset.mem_filter.mp h).1
      rwa [hfilt] at h1
    rw [hsum_fiber] at hsum_lb
    have htot := card_image_add_collisionCount y
    dsimp only [img] at hsum_lb
    omega
  have htot := card_image_add_collisionCount y
  dsimp only [img, uniq] at hpart
  omega

/-- Supermartingale MGF bound for sequential collisions: for `t ≥ 0` and uniform `y : Fin L → Fin n`,
`E[exp(t * collisionCount y)] ≤ (1 + (L / n) * (exp t - 1)) ^ L`. -/
theorem collision_mgf_le {n : Nat} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ∀ L : Nat, (uniformTupleDist L n hn).expect (fun y => Real.exp (t * (collisionCount y : ℝ))) ≤
      (1 + ((L : ℝ) / (n : ℝ)) * (Real.exp t - 1)) ^ L := by
  -- Prove the stronger bound with fixed cap `M` (`L ≤ M`) by induction on `L`.
  suffices hcap : ∀ (M L : Nat), L ≤ M →
      (uniformTupleDist L n hn).expect (fun y => Real.exp (t * (collisionCount y : ℝ))) ≤
        (1 + ((M : ℝ) / (n : ℝ)) * (Real.exp t - 1)) ^ L by
    intro L; exact hcap L L le_rfl
  intro M L
  induction L with
  | zero =>
      intro _
      have hz : ∀ y : Fin 0 → Fin n, collisionCount y = 0 := fun _ => by simp [collisionCount]
      simp [FinDist.expect, uniformTupleDist, hz]
  | succ r ih =>
      intro hrM
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hexp_ge1 : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht]
      -- Split `y : Fin (r + 1) → Fin n` into prefix `y' : Fin r → Fin n` and last entry `u : Fin n`.
      let e : (Fin (r + 1) → Fin n) ≃ (Fin r → Fin n) × Fin n :=
        { toFun := fun y => (fun i => y i.castSucc, y (Fin.last r))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun y => by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
          right_inv := fun ⟨y', u⟩ => by ext <;> simp }
      have hcoll_step : ∀ (y' : Fin r → Fin n) (u : Fin n),
          collisionCount (Fin.snoc y' u) =
            collisionCount y' + if u ∈ Finset.univ.image y' then 1 else 0 := by
        intro y' u
        let z : Fin (r + 1) → Fin n := Fin.snoc y' u
        change collisionCount z = _
        unfold collisionCount
        rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
        have hlast : (∃ j : Fin (r + 1), j.val < (Fin.last r).val ∧ z j = z (Fin.last r)) ↔
            u ∈ Finset.univ.image y' := by
          simp only [z, Fin.snoc_last, Fin.val_last, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hjlt, hj_eq⟩
            refine ⟨⟨j.val, hjlt⟩, ?_⟩
            have hcast : j = (⟨j.val, hjlt⟩ : Fin r).castSucc := by ext; rfl
            rw [hcast, Fin.snoc_castSucc] at hj_eq
            exact hj_eq
          · rintro ⟨j, rfl⟩
            exact ⟨j.castSucc, j.isLt, by simp⟩
        have hpref : (Finset.univ.filter (fun i : Fin r =>
            ∃ j : Fin (r + 1), j.val < i.castSucc.val ∧ z j = z i.castSucc)).card =
            (Finset.univ.filter (fun i : Fin r => ∃ j : Fin r, j.val < i.val ∧ y' j = y' i)).card := by
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, z, Fin.val_castSucc, Fin.snoc_castSucc]
          constructor
          · rintro ⟨j, hjlt, hjeq⟩
            have hjr : j.val < r := lt_trans hjlt i.isLt
            refine ⟨⟨j.val, hjr⟩, hjlt, ?_⟩
            have hcast : j = (⟨j.val, hjr⟩ : Fin r).castSucc := by ext; rfl
            rw [hcast, Fin.snoc_castSucc] at hjeq; exact hjeq
          · rintro ⟨j, hjlt, hjeq⟩
            exact ⟨j.castSucc, hjlt, by simp [hjeq]⟩
        rw [hpref]
        congr 1
        by_cases h : u ∈ Finset.univ.image y'
        · rw [ite_eq_left_iff.mpr (fun hn => absurd (hlast.mpr h) hn),
              ite_eq_left_iff.mpr (fun hn => absurd h hn)]
        · rw [ite_eq_right_iff.mpr (fun hp => absurd (hlast.mp hp) h),
              ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      have hfactor : (uniformTupleDist (r + 1) n hn).expect (fun y => Real.exp (t * (collisionCount y : ℝ))) =
          (uniformTupleDist r n hn).expect (fun y' =>
            Real.exp (t * (collisionCount y' : ℝ)) *
              ((1 / (n : ℝ)) * ∑ u : Fin n, Real.exp (t * if u ∈ Finset.univ.image y' then (1 : ℝ) else 0))) := by
        unfold FinDist.expect uniformTupleDist
        simp only
        rw [Fintype.sum_equiv e _
            (fun p => (1 / (n : ℝ) ^ (r + 1)) * Real.exp (t * (collisionCount (Fin.snoc p.1 p.2) : ℝ)))
          (fun y => by
            have hy : Fin.snoc (fun i : Fin r => y i.castSucc) (y (Fin.last r)) = y := e.left_inv y
            simp only [e, Equiv.coe_fn_mk, hy]), Fintype.sum_prod_type]
        dsimp only
        apply Finset.sum_congr rfl; intro y' _
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        rw [hcoll_step y' u, Nat.cast_add, mul_add, Real.exp_add, pow_succ]
        have hcast : ((if u ∈ Finset.univ.image y' then (1 : Nat) else 0 : Nat) : ℝ) =
            if u ∈ Finset.univ.image y' then (1 : ℝ) else 0 := by split_ifs <;> simp
        rw [hcast]
        field_simp
      rw [hfactor]
      have hinner_ub : ∀ y' : Fin r → Fin n,
          (1 / (n : ℝ)) * (∑ u : Fin n, Real.exp (t * if u ∈ Finset.univ.image y' then (1 : ℝ) else 0)) ≤
            1 + ((M : ℝ) / (n : ℝ)) * (Real.exp t - 1) := by
        intro y'
        let c := (Finset.univ.image y').card
        have hc_le_r : c ≤ r := (Finset.card_image_le).trans (by simp)
        have hc_le_n : c ≤ n := (Finset.card_le_univ _).trans (by simp)
        have hsum_eq : ∑ u : Fin n, Real.exp (t * if u ∈ Finset.univ.image y' then (1 : ℝ) else 0) =
            (n : ℝ) + (c : ℝ) * (Real.exp t - 1) := by
          have hrew : ∀ u : Fin n, Real.exp (t * if u ∈ Finset.univ.image y' then (1 : ℝ) else 0) =
              1 + if u ∈ Finset.univ.image y' then (Real.exp t - 1) else 0 := by
            intro u; split_ifs <;> simp
          simp_rw [hrew]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul]
          have hfilt : (Finset.univ.filter (fun u : Fin n => u ∈ Finset.univ.image y')).card = c := by
            congr 1; ext u; simp
          rw [hfilt]
        rw [hsum_eq]
        have hdiv : (1 / (n : ℝ)) * ((n : ℝ) + (c : ℝ) * (Real.exp t - 1)) =
            1 + ((c : ℝ) / (n : ℝ)) * (Real.exp t - 1) := by field_simp
        rw [hdiv]
        have hcM : (c : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans hc_le_r (by omega)
        have hratio : (c : ℝ) / (n : ℝ) ≤ (M : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right hcM (le_of_lt hn_pos)
        linarith [mul_le_mul_of_nonneg_right hratio hexp_ge1]
      have hstep : (uniformTupleDist r n hn).expect (fun y' =>
            Real.exp (t * (collisionCount y' : ℝ)) *
              ((1 / (n : ℝ)) * ∑ u : Fin n, Real.exp (t * if u ∈ Finset.univ.image y' then (1 : ℝ) else 0))) ≤
          (uniformTupleDist r n hn).expect (fun y' =>
            Real.exp (t * (collisionCount y' : ℝ)) * (1 + ((M : ℝ) / (n : ℝ)) * (Real.exp t - 1))) :=
        FinDist.expect_mono _ (fun y' => mul_le_mul_of_nonneg_left (hinner_ub y') (le_of_lt (Real.exp_pos _)))
      have hpull : (uniformTupleDist r n hn).expect (fun y' =>
            Real.exp (t * (collisionCount y' : ℝ)) * (1 + ((M : ℝ) / (n : ℝ)) * (Real.exp t - 1))) =
          (1 + ((M : ℝ) / (n : ℝ)) * (Real.exp t - 1)) *
            (uniformTupleDist r n hn).expect (fun y' => Real.exp (t * (collisionCount y' : ℝ))) := by
        rw [← FinDist.expect_const_mul]
        congr 1; funext y'; ring
      rw [hpull] at hstep
      have hih := ih (by omega)
      have hbase_nn : 0 ≤ 1 + ((M : ℝ) / (n : ℝ)) * (Real.exp t - 1) := by positivity
      calc _ ≤ (1 + ((M : ℝ) / (n : ℝ)) * (Real.exp t - 1)) *
              (uniformTupleDist r n hn).expect (fun y' => Real.exp (t * (collisionCount y' : ℝ))) := hstep
        _ ≤ (1 + ((M : ℝ) / (n : ℝ)) * (Real.exp t - 1)) *
              (1 + ((M : ℝ) / (n : ℝ)) * (Real.exp t - 1)) ^ r :=
            mul_le_mul_of_nonneg_left hih hbase_nn
        _ = (1 + ((M : ℝ) / (n : ℝ)) * (Real.exp t - 1)) ^ (r + 1) := (pow_succ' _ r).symm

/-- **Supermartingale Collision Chernoff Tail (used in Lemma 18 and Lemma 21):**
For `y : Fin L → Fin n` uniform (`0 < n`, `0 < L`) and any threshold `C > L^2 / n`,
`Pr[collisionCount y ≥ C] ≤ (e * L^2 / (C * n)) ^ C`. -/
theorem collision_chernoff_tail {L n : Nat} (hn : 0 < n) (hL : 0 < L) {C : ℝ}
    (hC : (L : ℝ) ^ 2 / (n : ℝ) < C) :
    (uniformTupleDist L n hn).prob (fun y => C ≤ (collisionCount y : ℝ)) ≤
      (Real.exp 1 * (L : ℝ) ^ 2 / (C * (n : ℝ))) ^ C := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hμ_pos : 0 < (L : ℝ) ^ 2 / (n : ℝ) := by positivity
  have hC_pos : 0 < C := lt_trans hμ_pos hC
  let μ : ℝ := (L : ℝ) ^ 2 / (n : ℝ)
  let α : ℝ := C / μ
  have hα_gt1 : 1 < α := (one_lt_div hμ_pos).mpr hC
  let t : ℝ := Real.log α
  have ht0 : 0 < t := Real.log_pos hα_gt1
  have het : Real.exp t = α := Real.exp_log (by linarith)
  have hmgf := collision_mgf_le hn (le_of_lt ht0) L
  have hmgf_exp : (uniformTupleDist L n hn).expect (fun y => Real.exp (t * (collisionCount y : ℝ))) ≤
      Real.exp (C - μ) := by
    calc _ ≤ (1 + ((L : ℝ) / (n : ℝ)) * (Real.exp t - 1)) ^ L := hmgf
      _ ≤ (Real.exp (((L : ℝ) / (n : ℝ)) * (Real.exp t - 1))) ^ L :=
          pow_le_pow_left₀ (by have := Real.one_le_exp (le_of_lt ht0); positivity)
            (by linarith [Real.add_one_le_exp (((L : ℝ) / (n : ℝ)) * (Real.exp t - 1))]) L
      _ = Real.exp ((L : ℝ) * (((L : ℝ) / (n : ℝ)) * (α - 1))) := by
          rw [← Real.exp_nat_mul, het]
      _ = Real.exp (C - μ) := by
          congr 1; unfold α μ; field_simp
  let thr : ℝ := Real.exp (t * C)
  have hthr_pos : 0 < thr := Real.exp_pos _
  have hmono : (uniformTupleDist L n hn).prob (fun y => C ≤ (collisionCount y : ℝ)) ≤
      (uniformTupleDist L n hn).prob (fun y => thr ≤ Real.exp (t * (collisionCount y : ℝ))) := by
    unfold FinDist.prob
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy (le_of_lt ht0))
    · intro y _ _; exact (uniformTupleDist L n hn).nonneg y
  have hmark := (uniformTupleDist L n hn).markov_ineq
    (f := fun y => Real.exp (t * (collisionCount y : ℝ))) (fun _ => le_of_lt (Real.exp_pos _)) hthr_pos
  have hrhs : Real.exp (C - μ) / thr ≤ (Real.exp 1 * (L : ℝ) ^ 2 / (C * (n : ℝ))) ^ C := by
    have h1 : Real.exp (C - μ) ≤ Real.exp C := Real.exp_le_exp.mpr (by linarith)
    have hthr_eq : thr = α ^ C := by
      unfold thr t; rw [← Real.rpow_def_of_pos (by linarith : 0 < α)]
    have hfrac : Real.exp 1 * (L : ℝ) ^ 2 / (C * (n : ℝ)) = Real.exp 1 / α := by
      unfold α μ; field_simp
    calc Real.exp (C - μ) / thr
        ≤ Real.exp C / thr := div_le_div_of_nonneg_right h1 (le_of_lt hthr_pos)
      _ = (Real.exp 1 * (L : ℝ) ^ 2 / (C * (n : ℝ))) ^ C := by
          rw [hfrac, Real.div_rpow (le_of_lt (Real.exp_pos 1)) (by linarith : 0 ≤ α),
            ← Real.exp_one_rpow, ← hthr_eq]
  calc (uniformTupleDist L n hn).prob (fun y => C ≤ (collisionCount y : ℝ))
      ≤ (uniformTupleDist L n hn).prob (fun y => thr ≤ Real.exp (t * (collisionCount y : ℝ))) := hmono
    _ ≤ (uniformTupleDist L n hn).expect (fun y => Real.exp (t * (collisionCount y : ℝ))) / thr := hmark
    _ ≤ Real.exp (C - μ) / thr := div_le_div_of_nonneg_right hmgf_exp (le_of_lt hthr_pos)
    _ ≤ (Real.exp 1 * (L : ℝ) ^ 2 / (C * (n : ℝ))) ^ C := hrhs

/-- **Proposition 17 (Base Depth-1 Good Linear Code with `≤ m²` Wires, GKPV 2012/2013):**
For every `m ≥ 1`, there exists a depth-`1` `XORCircuit` with `m` inputs, `2 * m` outputs
(`ρ₀ = 1/2`), at most `m ^ 2` wires, forming an `(m, 2 * m, 1, m, ⌈m / 16⌉, 2 * m)`-range
detector (a `(1/2, 1/32)`-good linear code). -/
theorem proposition17_depth1_good_code (m : Nat) (hm : 1 ≤ m) :
    ∃ (N : Nat) (C : XORCircuit m (2 * m) N),
      C.HasDepth 1 ∧ C.wireCount ≤ m ^ 2 ∧
      C.IsRangeDetector 1 m (Nat.ceil ((m : ℝ) / 16)) (2 * m) := by
  by_cases hm16 : m ≤ 16
  · -- For `1 ≤ m ≤ 16`, `⌈m / 16⌉ = 1`: pad the identity matrix with `m` zero rows (`m ≤ m^2` wires).
    let M : Fin (2 * m) → Fin m → Bool := fun j i =>
      if j.val < m then decide (j.val = i.val) else false
    refine ⟨m + 2 * m, XORCircuit.ofBipartite M, XORCircuit.ofBipartite_hasDepth M, ?_, ?_⟩
    · rw [XORCircuit.ofBipartite_wireCount, Finset.sum_comm]
      have hsum : (∑ i : Fin m, ∑ j : Fin (2 * m), if M j i = true then 1 else 0) = m := by
        calc _ = ∑ i : Fin m, 1 := by
              apply Finset.sum_congr rfl; intro i _
              have hinner : (∑ j : Fin (2 * m), if M j i = true then 1 else 0) =
                  ∑ j : Fin (2 * m), if j = ⟨i.val, by omega⟩ then 1 else 0 := by
                apply Finset.sum_congr rfl; intro j _
                by_cases hj : j = ⟨i.val, by omega⟩
                · subst hj; simp [M, i.isLt]
                · have hne : ¬ (j.val < m ∧ j.val = i.val) := by
                    rintro ⟨_, heq⟩; exact hj (Fin.ext heq)
                  simp only [M]
                  split_ifs <;> simp_all
              rw [hinner, Finset.sum_ite_eq' Finset.univ (⟨i.val, by omega⟩ : Fin (2 * m)) (fun _ => (1 : Nat))]; simp
          _ = m := by simp [Finset.sum_const, smul_eq_mul]
      rw [hsum]
      nlinarith
    · intro x hx1 _
      refine ⟨?_, hammingWeight_le _⟩
      have hceil : Nat.ceil ((m : ℝ) / 16) ≤ 1 := by
        apply Nat.ceil_le.mpr
        have : (m : ℝ) ≤ 16 := by exact_mod_cast hm16
        linarith
      obtain ⟨i₀, hi₀⟩ := (one_le_hammingWeight_iff x).mp hx1
      have hout1 : 1 ≤ hammingWeight ((XORCircuit.ofBipartite M).eval x) := by
        rw [one_le_hammingWeight_iff]
        refine ⟨⟨i₀.val, by omega⟩, ?_⟩
        rw [XORCircuit.ofBipartite_eval]
        have hfilt : Finset.univ.filter (fun i : Fin m => M ⟨i₀.val, by omega⟩ i = true ∧ x i = true) =
            {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, M,
            i₀.isLt, ↓reduceIte, decide_eq_true_eq]
          constructor
          · rintro ⟨heq, _⟩; exact Fin.ext heq.symm
          · rintro rfl; exact ⟨rfl, hi₀⟩
        rw [hfilt, Finset.card_singleton]; decide
      omega
  · -- For `m ≥ 17`, uniform random `(2 m) × m` matrix `M`: `Pr[wt(M) > m^2] ≤ 1/2` by symmetry
    -- (`M ↦ !M`), and for each `x ≠ 0`, `Pr[wt(M x) < ⌈m/16⌉] ≤ (e^(-15/16) * 16^(1/16))^m`,
    -- giving `(2^m - 1) * Pr < 1/2`.
    push Not at hm16
    let Ω := Fin (2 * m) × Fin m → Bool
    let dist : FinDist Ω :=
      { wt := fun _ => 1 / (2 : ℝ) ^ (2 * m * m)
        nonneg := fun _ => by positivity
        sum_one := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          have : (2 : ℝ) ^ (2 * m * m) ≠ 0 := by positivity
          field_simp }
    let wtM (M : Ω) : Nat := ∑ j : Fin (2 * m), ∑ i : Fin m, if M (j, i) = true then 1 else 0
    -- Symmetry `M ↦ fun p => !M p` maps `{wtM > m^2}` injectively into `{wtM < m^2}`, so prob `≤ 1/2`.
    have hprob_wire : dist.prob (fun M => m ^ 2 < wtM M) ≤ 1 / 2 := by
      let Sbig := Finset.univ.filter (fun M : Ω => m ^ 2 < wtM M)
      let Ssmall := Finset.univ.filter (fun M : Ω => wtM M < m ^ 2)
      have hflip : ∀ M : Ω, wtM M + wtM (fun p => !M p) = 2 * m * m := by
        intro M
        unfold wtM
        rw [← Finset.sum_add_distrib]
        calc ∑ j : Fin (2 * m), ((∑ i : Fin m, if M (j, i) = true then 1 else 0) +
                ∑ i : Fin m, if (!M (j, i)) = true then 1 else 0)
            = ∑ j : Fin (2 * m), m := by
              apply Finset.sum_congr rfl; intro j _
              rw [← Finset.sum_add_distrib]
              calc ∑ i : Fin m, ((if M (j, i) = true then 1 else 0) + if (!M (j, i)) = true then 1 else 0)
                  = ∑ _i : Fin m, 1 := Finset.sum_congr rfl (fun i _ => by cases M (j, i) <;> decide)
                _ = m := by simp [Finset.sum_const, smul_eq_mul]
          _ = 2 * m * m := by simp [Finset.sum_const, smul_eq_mul]
      have hcard_le : Sbig.card ≤ Ssmall.card := by
        have hbij : Sbig.card = (Sbig.image (fun M : Ω => fun p => !M p)).card :=
          (Finset.card_image_of_injective Sbig (fun M₁ M₂ h => by
            funext p; have := congrFun h p; cases h1 : M₁ p <;> cases h2 : M₂ p <;> simp_all)).symm
        rw [hbij]
        apply Finset.card_le_card
        intro M' hM'
        rcases Finset.mem_image.mp hM' with ⟨M, hM, rfl⟩
        have hgt := (Finset.mem_filter.mp hM).2
        have htot := hflip M
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hm2 : 2 * m * m = 2 * m ^ 2 := by ring
        omega
      have hdisj : Disjoint Sbig Ssmall := by
        rw [Finset.disjoint_left]; intro M h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
      have h2card : 2 * Sbig.card ≤ 2 ^ (2 * m * m) := by
        have hun : (Sbig ∪ Ssmall).card ≤ Fintype.card Ω := Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj] at hun
        have hcardΩ : Fintype.card Ω = 2 ^ (2 * m * m) := by
          simp [Ω, Fintype.card_prod]
        omega
      unfold FinDist.prob dist
      simp only [Finset.sum_const, nsmul_eq_mul]
      have h2card_r : 2 * (Sbig.card : ℝ) ≤ (2 : ℝ) ^ (2 * m * m) := by exact_mod_cast h2card
      have hden : (0 : ℝ) < (2 : ℝ) ^ (2 * m * m) := by positivity
      calc (Sbig.card : ℝ) * (1 / (2 : ℝ) ^ (2 * m * m))
          = (Sbig.card : ℝ) / (2 : ℝ) ^ (2 * m * m) := by ring
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hden (by norm_num)]; linarith
    -- For each nonzero `x : Fin m → Bool`, row outputs `(M x)_j` are i.i.d. `Bernoulli(1/2)`.
    have hprob_x : ∀ x : Fin m → Bool, 1 ≤ hammingWeight x →
        dist.prob (fun M => hammingWeight ((XORCircuit.ofBipartite (fun j i => M (j, i))).eval x) <
          Nat.ceil ((m : ℝ) / 16)) ≤
        (Real.exp (-(15 / 16 : ℝ)) / (1 / 16 : ℝ) ^ (1 / 16 : ℝ)) ^ m := by
      intro x hx1
      obtain ⟨i₀, hi₀⟩ := (one_le_hammingWeight_iff x).mp hx1
      -- Bijection re-indexing `M (j, i₀)` by the output bit `y j = (M x)_j`!
      let outBit (M : Ω) (j : Fin (2 * m)) : Bool :=
        (XORCircuit.ofBipartite (fun j' i' => M (j', i'))).eval x j
      let toggle (M : Ω) (j : Fin (2 * m)) (b : Bool) : Bool :=
        z2ToBool (boolToZ2 b + ∑ i ∈ Finset.univ.erase i₀, if M (j, i) = true then boolToZ2 (x i) else 0)
      have hout_eq : ∀ (M : Ω) (j : Fin (2 * m)),
          outBit M j = z2ToBool (boolToZ2 (M (j, i₀)) +
            ∑ i ∈ Finset.univ.erase i₀, if M (j, i) = true then boolToZ2 (x i) else 0) := by
        intro M j
        unfold outBit
        rw [XORCircuit.eval_eq_z2ToBool, XORCircuit.ofBipartite_evalZ2]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        congr 1
        simp [hi₀, boolToZ2]
      -- For fixed `M_rest` (all columns `i ≠ i₀`), `M (·, i₀) ↦ outBit M` is a bijection on `Fin (2m) → Bool`.
      let Rest := Fin (2 * m) × {i : Fin m // i ≠ i₀} → Bool
      have hsum_erase_eq : ∀ (f : Fin m → ZMod 2),
          (∑ i ∈ Finset.univ.erase i₀, f i) = ∑ k : {i : Fin m // i ≠ i₀}, f k.1 := by
        intro f
        rw [← Finset.sum_subtype (Finset.univ.erase i₀) (fun i => by simp)]
      let e : Ω ≃ (Fin (2 * m) → Bool) × Rest :=
        { toFun := fun M => (outBit M, fun p => M (p.1, p.2.1))
          invFun := fun ⟨y, R⟩ p =>
            if h : p.2 = i₀ then
              z2ToBool (boolToZ2 (y p.1) +
                ∑ k : {i : Fin m // i ≠ i₀}, if R (p.1, k) = true then boolToZ2 (x k.1) else 0)
            else R (p.1, ⟨p.2, h⟩)
          left_inv := fun M => by
            funext ⟨j, i⟩
            by_cases hi : i = i₀
            · subst hi
              simp only [↓reduceDIte, hout_eq, hsum_erase_eq]
              rw [boolToZ2_z2ToBool, add_assoc, z2_add_self, add_zero, z2ToBool_boolToZ2]
            · simp [hi]
          right_inv := fun ⟨y, R⟩ => by
            ext j
            · simp only [hout_eq, ↓reduceDIte, boolToZ2_z2ToBool, hsum_erase_eq]
              have hsum_same : (∑ k : {i : Fin m // i ≠ i₀},
                  if (if h : k.1 = i₀ then z2ToBool (boolToZ2 (y j) +
                      ∑ k' : {i : Fin m // i ≠ i₀}, if R (j, k') = true then boolToZ2 (x k'.1) else 0)
                    else R (j, ⟨k.1, h⟩)) = true then boolToZ2 (x k.1) else 0) =
                  ∑ k : {i : Fin m // i ≠ i₀}, if R (j, k) = true then boolToZ2 (x k.1) else 0 := by
                apply Finset.sum_congr rfl; intro k _
                simp [k.2]
              rw [hsum_same, add_assoc, z2_add_self, add_zero, z2ToBool_boolToZ2]
            · simp [j.2.2] }
      -- Push `dist.prob` through `e` to `bernoulliProdIndepDist (2*m) (fun _ => 1/2)`.
      let bDist := bernoulliProdIndepDist (2 * m) (fun _ => (1 / 2 : ℝ))
        (fun _ => by norm_num) (fun _ => by norm_num)
      have hprob_eq : dist.prob (fun M => hammingWeight (outBit M) < Nat.ceil ((m : ℝ) / 16)) =
          bDist.prob (fun y => hammingWeight y < Nat.ceil ((m : ℝ) / 16)) := by
        rw [FinDist.prob_eq_expect_ite, FinDist.prob_eq_expect_ite]
        unfold FinDist.expect dist bDist bernoulliProdIndepDist
        simp only
        rw [Fintype.sum_equiv e _ (fun p => (1 / (2 : ℝ) ^ (2 * m * m)) *
            if hammingWeight p.1 < Nat.ceil ((m : ℝ) / 16) then (1 : ℝ) else 0)
          (fun M => by simp [e]), Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro y _
        have hsum_c : (∑ _R : Rest, ((1 / (2 : ℝ) ^ (2 * m * m)) *
            if hammingWeight y < Nat.ceil ((m : ℝ) / 16) then (1 : ℝ) else 0)) =
            (Fintype.card Rest : ℝ) * ((1 / (2 : ℝ) ^ (2 * m * m)) *
            if hammingWeight y < Nat.ceil ((m : ℝ) / 16) then (1 : ℝ) else 0) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only
        rw [hsum_c]
        have hcardR : Fintype.card Rest = 2 ^ (2 * m * (m - 1)) := by
          simp [Rest, Fintype.card_prod, Fintype.card_subtype_compl,
            Fintype.card_fin]
        have hprod_half : (∏ _j : Fin (2 * m), (if y _j = true then (1 / 2 : ℝ) else 1 - 1 / 2)) =
            1 / (2 : ℝ) ^ (2 * m) := by
          have h1 : ∀ j : Fin (2 * m), (if y j = true then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := by
            intro j; split_ifs <;> norm_num
          simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
        rw [hcardR, hprod_half, Nat.cast_pow, Nat.cast_ofNat]
        have hexp : 2 * m * m = 2 * m + 2 * m * (m - 1) := by
          have : m = 1 + (m - 1) := by omega
          calc 2 * m * m = 2 * m * (1 + (m - 1)) := by rw [← this]
            _ = 2 * m + 2 * m * (m - 1) := by ring
        rw [hexp, pow_add]
        field_simp
      rw [hprob_eq]
      -- Apply `lemma35_chernoff_lower` with `p = 1/2`, `μ = m`, `ε = 15/16`.
      have hchern := (lemma35_chernoff_lower (M := 2 * m) (p := fun _ => (1 / 2 : ℝ))
        (fun _ => by norm_num) (fun _ => by norm_num) (ε := 15 / 16) (by norm_num) (by norm_num)).1
      have hμ : (∑ _j : Fin (2 * m), (1 / 2 : ℝ)) = (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      rw [hμ] at hchern
      have hsub : bDist.prob (fun y => hammingWeight y < Nat.ceil ((m : ℝ) / 16)) ≤
          bDist.prob (fun y => (∑ j : Fin (2 * m), if y j = true then (1 : ℝ) else 0) ≤
            (1 - 15 / 16 : ℝ) * (m : ℝ)) := by
        unfold FinDist.prob
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have hsum_wt : (∑ j : Fin (2 * m), if y j = true then (1 : ℝ) else 0) = (hammingWeight y : ℝ) := by
            unfold hammingWeight
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_wt]
          have hlt : (hammingWeight y : ℝ) < (m : ℝ) / 16 := by
            by_contra hge; push Not at hge
            have : Nat.ceil ((m : ℝ) / 16) ≤ hammingWeight y := Nat.ceil_le.mpr hge
            omega
          linarith
        · intro y _ _; exact bDist.nonneg y
      have hrew : ((Real.exp (-(15 / 16 : ℝ)) / (1 - 15 / 16 : ℝ) ^ (1 - 15 / 16 : ℝ)) ^ (m : ℝ)) =
          (Real.exp (-(15 / 16 : ℝ)) / (1 / 16 : ℝ) ^ (1 / 16 : ℝ)) ^ m := by
        rw [Real.rpow_natCast]; norm_num
      exact hsub.trans (hrew ▸ hchern)
    -- Union bound: `Pr[wtM > m^2] + ∑_{x ≠ 0} Pr[wt(M x) < ⌈m/16⌉] < 1`.
    have hbad_lt1 : dist.prob (fun M => m ^ 2 < wtM M ∨
        ∃ x : Fin m → Bool, 1 ≤ hammingWeight x ∧
          hammingWeight ((XORCircuit.ofBipartite (fun j i => M (j, i))).eval x) <
            Nat.ceil ((m : ℝ) / 16)) < 1 := by
      let NonZero := (Finset.univ : Finset (Fin m → Bool)).filter (fun x => 1 ≤ hammingWeight x)
      have hcard_nz : NonZero.card ≤ 2 ^ m := by
        exact (Finset.card_le_univ _).trans (by simp)
      have hunion : dist.prob (fun M => m ^ 2 < wtM M ∨
          ∃ x : Fin m → Bool, 1 ≤ hammingWeight x ∧
            hammingWeight ((XORCircuit.ofBipartite (fun j i => M (j, i))).eval x) <
              Nat.ceil ((m : ℝ) / 16)) ≤
          dist.prob (fun M => m ^ 2 < wtM M) +
          ∑ x ∈ NonZero, dist.prob (fun M =>
            hammingWeight ((XORCircuit.ofBipartite (fun j i => M (j, i))).eval x) <
              Nat.ceil ((m : ℝ) / 16)) := by
        have hstep1 := dist.prob_or_le (fun M => m ^ 2 < wtM M)
          (fun M => ∃ x : Fin m → Bool, 1 ≤ hammingWeight x ∧
            hammingWeight ((XORCircuit.ofBipartite (fun j i => M (j, i))).eval x) <
              Nat.ceil ((m : ℝ) / 16))
        have hstep2 : dist.prob (fun M => ∃ x : Fin m → Bool, 1 ≤ hammingWeight x ∧
            hammingWeight ((XORCircuit.ofBipartite (fun j i => M (j, i))).eval x) <
              Nat.ceil ((m : ℝ) / 16)) ≤
            ∑ x ∈ NonZero, dist.prob (fun M =>
              hammingWeight ((XORCircuit.ofBipartite (fun j i => M (j, i))).eval x) <
                Nat.ceil ((m : ℝ) / 16)) := by
          rw [FinDist.prob_eq_expect_ite]
          simp_rw [FinDist.prob_eq_expect_ite]
          rw [← FinDist.expect_sum]
          apply FinDist.expect_mono; intro M
          by_cases hex : ∃ x : Fin m → Bool, 1 ≤ hammingWeight x ∧
              hammingWeight ((XORCircuit.ofBipartite (fun j i => M (j, i))).eval x) <
                Nat.ceil ((m : ℝ) / 16)
          · rcases hex with ⟨x₀, hx₀1, hx₀lt⟩
            rw [ite_eq_left_iff.mpr (fun h => absurd ⟨x₀, hx₀1, hx₀lt⟩ h)]
            calc (1 : ℝ) = (if hammingWeight ((XORCircuit.ofBipartite (fun j i => M (j, i))).eval x₀) <
                    Nat.ceil ((m : ℝ) / 16) then (1 : ℝ) else 0) := by simp [hx₀lt]
              _ ≤ ∑ x ∈ NonZero, if hammingWeight ((XORCircuit.ofBipartite (fun j i => M (j, i))).eval x) <
                    Nat.ceil ((m : ℝ) / 16) then (1 : ℝ) else 0 :=
                  Finset.single_le_sum (f := fun x => if hammingWeight ((XORCircuit.ofBipartite
                    (fun j i => M (j, i))).eval x) < Nat.ceil ((m : ℝ) / 16) then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num)
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀1⟩)
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hex)]
            exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
        linarith
      -- Numerical bound: `(2 * exp(-15/16) / (1/16)^(1/16))^4 = 32 * exp(-15/4) < 32 / 40 = 4/5`,
      -- so for `m ≥ 17`, `2^m * (exp(-15/16) / (1/16)^(1/16))^m < (4/5)^4 = 256/625 < 1/2`!
      set q : ℝ := Real.exp (-(15 / 16 : ℝ)) / (1 / 16 : ℝ) ^ (1 / 16 : ℝ)
      have hq_nn : 0 ≤ q := by positivity
      have h2q4 : (2 * q) ^ 4 < 4 / 5 := by
        have h16 : ((1 / 16 : ℝ) ^ (1 / 16 : ℝ)) ^ 4 = (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have h1 : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℝ) := by norm_num
          rw [h1, ← Real.rpow_mul (by norm_num)]; norm_num
        have hq4 : (2 * q) ^ 4 = 32 * Real.exp (-(15 / 4 : ℝ)) := by
          unfold q
          rw [mul_pow, div_pow, h16, ← Real.exp_nat_mul]
          norm_num; ring
        have hexp : (41 : ℝ) ≤ Real.exp (15 / 4 : ℝ) := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 4) 9
          simp [Finset.sum_range_succ, Nat.factorial] at h
          norm_num at h
          linarith
        rw [hq4, Real.exp_neg]
        have hinv : (Real.exp (15 / 4 : ℝ))⁻¹ ≤ 1 / 41 := by
          rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith
        linarith
      have h2qm : (2 * q) ^ m < 1 / 2 := by
        have h2q_lt1 : 2 * q < 1 := by
          by_contra hge; push Not at hge
          have : (1 : ℝ) ≤ (2 * q) ^ 4 := one_le_pow₀ hge
          linarith
        have hle16 : (2 * q) ^ m ≤ (2 * q) ^ 16 :=
          pow_le_pow_of_le_one (by positivity) (le_of_lt h2q_lt1) (by omega)
        have h16_lt : (2 * q) ^ 16 < 1 / 2 := by
          have hrew : (2 * q) ^ 16 = ((2 * q) ^ 4) ^ 4 := by ring
          rw [hrew]
          have hlt := pow_lt_pow_left₀ h2q4 (by positivity) (by norm_num : 4 ≠ 0)
          norm_num at hlt; linarith
        linarith
      have hsum_nz : ∑ x ∈ NonZero, dist.prob (fun M =>
          hammingWeight ((XORCircuit.ofBipartite (fun j i => M (j, i))).eval x) <
            Nat.ceil ((m : ℝ) / 16)) < 1 / 2 := by
        calc _ ≤ ∑ _x ∈ NonZero, q ^ m :=
              Finset.sum_le_sum (fun x hx => hprob_x x (Finset.mem_filter.mp hx).2)
          _ = (NonZero.card : ℝ) * q ^ m := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ m * q ^ m :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_nz) (pow_nonneg hq_nn m)
          _ = (2 * q) ^ m := (mul_pow 2 q m).symm
          _ < 1 / 2 := h2qm
      linarith
    -- Since failure probability `< 1`, some deterministic `M₀ : Ω` succeeds!
    have hex_good : ∃ M₀ : Ω, ¬ (m ^ 2 < wtM M₀ ∨
        ∃ x : Fin m → Bool, 1 ≤ hammingWeight x ∧
          hammingWeight ((XORCircuit.ofBipartite (fun j i => M₀ (j, i))).eval x) <
            Nat.ceil ((m : ℝ) / 16)) := by
      by_contra hno; push Not at hno
      have hprob1 : dist.prob (fun M => m ^ 2 < wtM M ∨
          ∃ x : Fin m → Bool, 1 ≤ hammingWeight x ∧
            hammingWeight ((XORCircuit.ofBipartite (fun j i => M (j, i))).eval x) <
              Nat.ceil ((m : ℝ) / 16)) = 1 := by
        unfold FinDist.prob
        have hfilt : Finset.univ.filter (fun M : Ω => m ^ 2 < wtM M ∨
            ∃ x : Fin m → Bool, 1 ≤ hammingWeight x ∧
              hammingWeight ((XORCircuit.ofBipartite (fun j i => M (j, i))).eval x) <
                Nat.ceil ((m : ℝ) / 16)) = Finset.univ := by
          ext M; simp [hno M]
        rw [hfilt]; exact dist.sum_one
      linarith
    rcases hex_good with ⟨M₀, hM₀⟩
    push Not at hM₀
    refine ⟨m + 2 * m, XORCircuit.ofBipartite (fun j i => M₀ (j, i)),
      XORCircuit.ofBipartite_hasDepth _, ?_, ?_⟩
    · rw [XORCircuit.ofBipartite_wireCount]; exact hM₀.1
    · intro x hx1 _
      exact ⟨hM₀.2 x hx1, hammingWeight_le _⟩

/-- **Reusable Multi-Block Probabilistic Top-Layer XOR Combiner (`xor_top_layer_combiner`):**
Given `t` nonempty output blocks `B : Fin t → Finset (Fin n)` with per-block half-skip sample counts
`L : Fin t → Nat`, if for every input `x ∈ GoodInputs` (`GoodInputs.card < 2 ^ m`, `m ≥ 1`) at least
one block `r : Fin t` has density `α_r(x) = |{j ∈ B r | evalBlock x j = true}| / |B r|` satisfying
`2 ≤ α_r(x) * L r`, then there exists a `32 * m × n` binary matrix `M` whose every row has Hamming
weight at most `∑ r, L r` and such that for EVERY `x ∈ GoodInputs`, at least `4 * m` rows have odd
parity on `{j | evalBlock x j = true}`. -/
theorem xor_top_layer_combiner {m n t : Nat} (_hm : 1 ≤ m)
    (B : Fin t → Finset (Fin n)) (hB_pos : ∀ r : Fin t, 0 < (B r).card)
    (L : Fin t → Nat) (GoodInputs : Finset (Fin m → Bool)) (hGood : GoodInputs.card < 2 ^ m)
    (evalBlock : (Fin m → Bool) → Fin n → Bool)
    (hcover : ∀ x ∈ GoodInputs, ∃ r : Fin t,
      (2 : ℝ) ≤ (((B r).filter (fun j => evalBlock x j = true)).card : ℝ) / ((B r).card : ℝ) *
        (L r : ℝ)) :
    ∃ M : Fin (32 * m) → Fin n → Bool,
      (∀ q : Fin (32 * m), (Finset.univ.filter (fun j : Fin n => M q j = true)).card ≤ ∑ r : Fin t, L r) ∧
      (∀ x ∈ GoodInputs, 4 * m ≤
        (Finset.univ.filter (fun q : Fin (32 * m) =>
          (Finset.univ.filter (fun j : Fin n => M q j = true ∧ evalBlock x j = true)).card % 2 = 1)).card) := by
  classical
  -- Single-row sample space: for each block `r : Fin t` and step `s : Fin (L r)`, pick `none` (prob `1/2`)
  -- or `some j` uniformly from `B r` (prob `1 / (2 * |B r|)`).
  let RowSample := ∀ r : Fin t, Fin (L r) → Option {j : Fin n // j ∈ B r}
  let rowWt (f : RowSample) : ℝ :=
    ∏ r : Fin t, ∏ s : Fin (L r),
      match f r s with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * ((B r).card : ℝ))
  let hrow_dist : FinDist RowSample :=
    { wt := rowWt
      nonneg := fun f => Finset.prod_nonneg (fun r _ => Finset.prod_nonneg (fun s _ => by
        cases f r s <;> positivity))
      sum_one := by
        unfold rowWt
        have hps : (∑ ω : RowSample, ∏ r : Fin t, ∏ s : Fin (L r),
            match ω r s with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * ((B r).card : ℝ))) =
            ∏ r : Fin t, ∑ g : Fin (L r) → Option {j : Fin n // j ∈ B r},
              ∏ s : Fin (L r), match g s with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * ((B r).card : ℝ)) := by
          convert (Fintype.prod_sum (fun (r : Fin t) (g : Fin (L r) → Option {j : Fin n // j ∈ B r}) =>
            ∏ s : Fin (L r), match g s with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * ((B r).card : ℝ)))).symm
        rw [hps]
        apply Finset.prod_eq_one; intro r _
        have hcard_pos : (0 : ℝ) < ((B r).card : ℝ) := by exact_mod_cast hB_pos r
        have hps2 : (∑ g : Fin (L r) → Option {j : Fin n // j ∈ B r},
            ∏ s : Fin (L r), match g s with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * ((B r).card : ℝ))) =
            ∏ _s : Fin (L r), ∑ o : Option {j : Fin n // j ∈ B r},
              match o with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * ((B r).card : ℝ)) := by
          convert (Fintype.prod_sum (fun (_s : Fin (L r)) (o : Option {j : Fin n // j ∈ B r}) =>
            match o with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * ((B r).card : ℝ)))).symm
        rw [hps2]
        apply Finset.prod_eq_one; intro s _
        rw [Fintype.sum_option, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        field_simp; ring }
  -- Convert a `RowSample` into a row vector `Fin n → Bool` (mod-2 parity of selected coordinates).
  let rowVec (f : RowSample) (j : Fin n) : Bool :=
    z2ToBool (∑ r : Fin t, ∑ s : Fin (L r),
      match f r s with | none => 0 | some u => if u.val = j then 1 else 0)
  have hrow_deg : ∀ f : RowSample,
      (Finset.univ.filter (fun j : Fin n => rowVec f j = true)).card ≤ ∑ r : Fin t, L r := by
    intro f
    let S := (Finset.univ : Finset (Fin t)).biUnion (fun r =>
      (Finset.univ : Finset (Fin (L r))).biUnion (fun s =>
        match f r s with | none => ∅ | some u => {u.val}))
    have hsub : Finset.univ.filter (fun j : Fin n => rowVec f j = true) ⊆ S := by
      intro j hj
      have htrue := (Finset.mem_filter.mp hj).2
      by_contra hnot
      have hz : (∑ r : Fin t, ∑ s : Fin (L r),
          match f r s with | none => (0 : ZMod 2) | some u => if u.val = j then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun s _ => by
          cases hfrs : f r s with
          | none => rfl
          | some u =>
              have hne : u.val ≠ j := by
                intro heq; subst heq
                exact hnot (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
                  Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, by simp [hfrs]⟩⟩)
              simp [hne]))
      simp [rowVec, hz, z2ToBool] at htrue
    calc (Finset.univ.filter (fun j : Fin n => rowVec f j = true)).card
        ≤ S.card := Finset.card_le_card hsub
      _ ≤ ∑ r : Fin t, ((Finset.univ : Finset (Fin (L r))).biUnion (fun s =>
            match f r s with | none => ∅ | some u => {u.val})).card := Finset.card_biUnion_le
      _ ≤ ∑ r : Fin t, ∑ s : Fin (L r), (match f r s with | none => (∅ : Finset (Fin n)) | some u => {u.val}).card :=
          Finset.sum_le_sum (fun r _ => Finset.card_biUnion_le)
      _ ≤ ∑ r : Fin t, ∑ _s : Fin (L r), 1 :=
          Finset.sum_le_sum (fun r _ => Finset.sum_le_sum
            (f := fun s => (match f r s with | none => (∅ : Finset (Fin n)) | some u => {u.val}).card)
            (fun s _ => by cases f r s <;> simp))
      _ = ∑ r : Fin t, L r := by
          apply Finset.sum_congr rfl; intro r _; simp [Finset.sum_const, smul_eq_mul]
  -- Exact parity of `rowVec f` against `evalBlock x`: equals XOR across all `(r, s)` hits!
  have hrow_parity : ∀ (x : Fin m → Bool) (f : RowSample),
      ((Finset.univ.filter (fun j : Fin n => rowVec f j = true ∧ evalBlock x j = true)).card % 2 = 1) ↔
      z2ToBool (∑ r : Fin t, ∑ s : Fin (L r),
        match f r s with | none => 0 | some u => boolToZ2 (evalBlock x u.val)) = true := by
    intro x f
    have h1 : decide ((Finset.univ.filter (fun j : Fin n => rowVec f j = true ∧ evalBlock x j = true)).card % 2 = 1) =
        z2ToBool (∑ j : Fin n, boolToZ2 (rowVec f j) * boolToZ2 (evalBlock x j)) := by
      have hmul : (∑ j : Fin n, boolToZ2 (rowVec f j) * boolToZ2 (evalBlock x j)) =
          ∑ j : Fin n, boolToZ2 (rowVec f j && evalBlock x j) :=
        Finset.sum_congr rfl (fun j _ => by cases rowVec f j <;> cases evalBlock x j <;> decide)
      rw [hmul, z2ToBool_sum_eq_odd]
      have hfilt : Finset.univ.filter (fun j : Fin n => (rowVec f j && evalBlock x j) = true) =
          Finset.univ.filter (fun j : Fin n => rowVec f j = true ∧ evalBlock x j = true) := by
        ext j; simp [Bool.and_eq_true]
      rw [hfilt]
    have h2 : (∑ j : Fin n, boolToZ2 (rowVec f j) * boolToZ2 (evalBlock x j)) =
        ∑ r : Fin t, ∑ s : Fin (L r),
          match f r s with | none => 0 | some u => boolToZ2 (evalBlock x u.val) := by
      calc ∑ j : Fin n, boolToZ2 (rowVec f j) * boolToZ2 (evalBlock x j)
          = ∑ j : Fin n, (∑ r : Fin t, ∑ s : Fin (L r),
              match f r s with | none => (0 : ZMod 2) | some u => if u.val = j then 1 else 0) *
              boolToZ2 (evalBlock x j) := by
            apply Finset.sum_congr rfl; intro j _; unfold rowVec; rw [boolToZ2_z2ToBool]
        _ = ∑ j : Fin n, ∑ r : Fin t, ∑ s : Fin (L r),
              (match f r s with | none => (0 : ZMod 2) | some u => if u.val = j then 1 else 0) *
              boolToZ2 (evalBlock x j) := by
            apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro r _; rw [Finset.sum_mul]
        _ = ∑ r : Fin t, ∑ j : Fin n, ∑ s : Fin (L r),
              (match f r s with | none => (0 : ZMod 2) | some u => if u.val = j then 1 else 0) *
              boolToZ2 (evalBlock x j) := Finset.sum_comm
        _ = ∑ r : Fin t, ∑ s : Fin (L r), ∑ j : Fin n,
              (match f r s with | none => (0 : ZMod 2) | some u => if u.val = j then 1 else 0) *
              boolToZ2 (evalBlock x j) := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ r : Fin t, ∑ s : Fin (L r),
              match f r s with | none => 0 | some u => boolToZ2 (evalBlock x u.val) := by
            apply Finset.sum_congr rfl; intro r _
            apply Finset.sum_congr rfl; intro s _
            cases f r s with
            | none => simp
            | some u =>
                have : (∑ j : Fin n, (if u.val = j then (1 : ZMod 2) else 0) * boolToZ2 (evalBlock x j)) =
                    ∑ j : Fin n, if j = u.val then boolToZ2 (evalBlock x j) else 0 := by
                  apply Finset.sum_congr rfl; intro j _
                  by_cases hj : j = u.val <;> simp [hj, eq_comm]
                rw [this, Finset.sum_ite_eq' Finset.univ u.val]; simp
    have hdec : ((Finset.univ.filter (fun j : Fin n => rowVec f j = true ∧ evalBlock x j = true)).card % 2 = 1) ↔
        decide ((Finset.univ.filter (fun j : Fin n => rowVec f j = true ∧ evalBlock x j = true)).card % 2 = 1) = true :=
      Iff.of_eq decide_eq_true_eq.symm
    rw [hdec, h1, h2]
  -- For EVERY `x ∈ GoodInputs`, a single random `f ~ hrow_dist` has odd parity with prob `≥ 1 / 4`!
  have hsingle_prob : ∀ x ∈ GoodInputs,
      (1 / 4 : ℝ) ≤ hrow_dist.prob (fun f =>
        (Finset.univ.filter (fun j : Fin n => rowVec f j = true ∧ evalBlock x j = true)).card % 2 = 1) := by
    intro x hx
    rcases hcover x hx with ⟨r₀, hr₀⟩
    rw [FinDist.prob_eq_expect_ite]
    -- Use `(-1)^{sum} = ∏ r, ∏ s, (-1)^{hit(r,s)}`!
    have hind : (fun f : RowSample =>
        if (Finset.univ.filter (fun j : Fin n => rowVec f j = true ∧ evalBlock x j = true)).card % 2 = 1
          then (1 : ℝ) else 0) =
        fun f => (1 / 2 : ℝ) - (1 / 2 : ℝ) * ∏ r : Fin t, ∏ s : Fin (L r),
          match f r s with | none => (1 : ℝ) | some u => if evalBlock x u.val = true then -1 else 1 := by
      funext f
      have hiff := hrow_parity x f
      have hsign : ∀ z : ZMod 2, (if z2ToBool z = true then (1 : ℝ) else 0) =
          (1 / 2 : ℝ) - (1 / 2 : ℝ) * (if z = 1 then -1 else 1) := by
        intro z; rcases z2_eq_zero_or_one z with rfl | rfl <;> norm_num [z2ToBool]
      have hprod_sign : ∀ {ι : Type} (s : Finset ι) (g : ι → ZMod 2),
          (if (∑ a ∈ s, g a) = 1 then (-1 : ℝ) else 1) =
            ∏ a ∈ s, if g a = 1 then (-1 : ℝ) else 1 := by
        intro ι s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
            generalize g a = ga; generalize (∑ b ∈ s, g b) = gs
            have h11 : (1 : ZMod 2) + 1 = 0 := rfl
            rcases z2_eq_zero_or_one ga with rfl | rfl <;>
              rcases z2_eq_zero_or_one gs with rfl | rfl <;> simp [h11]
      have hlhs : (if (Finset.univ.filter (fun j : Fin n => rowVec f j = true ∧ evalBlock x j = true)).card % 2 = 1
            then (1 : ℝ) else 0) =
          if z2ToBool (∑ r : Fin t, ∑ s : Fin (L r),
            match f r s with | none => 0 | some u => boolToZ2 (evalBlock x u.val)) = true then 1 else 0 := by
        by_cases h : (Finset.univ.filter (fun j : Fin n => rowVec f j = true ∧ evalBlock x j = true)).card % 2 = 1
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
              ite_eq_left_iff.mpr (fun hn => absurd (hiff.mp h) hn)]
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h),
              ite_eq_right_iff.mpr (fun hp => absurd (hiff.mpr hp) h)]
      rw [hlhs, hsign, hprod_sign]
      congr 2
      apply Finset.prod_congr rfl; intro r _
      rw [hprod_sign]
      apply Finset.prod_congr rfl; intro s _
      cases f r s with
      | none => simp
      | some u => cases evalBlock x u.val <;> simp [boolToZ2]
    rw [hind, FinDist.expect_sub, FinDist.expect_const, FinDist.expect_const_mul]
    -- Compute `E[∏ r, ∏ s, sign(r, s)] = ∏ r, (1 - α_r)^{L r}`!
    let αOf (r : Fin t) : ℝ :=
      (((B r).filter (fun j => evalBlock x j = true)).card : ℝ) / ((B r).card : ℝ)
    have hEprod : hrow_dist.expect (fun f => ∏ r : Fin t, ∏ s : Fin (L r),
        match f r s with | none => (1 : ℝ) | some u => if evalBlock x u.val = true then -1 else 1) =
        ∏ r : Fin t, (1 - αOf r) ^ (L r) := by
      unfold FinDist.expect hrow_dist rowWt
      simp only
      have hmerge : ∀ f : RowSample,
          (∏ r : Fin t, ∏ s : Fin (L r),
            match f r s with | none => (1 / 2 : ℝ) | some _ => 1 / (2 * ((B r).card : ℝ))) *
          (∏ r : Fin t, ∏ s : Fin (L r),
            match f r s with | none => (1 : ℝ) | some u => if evalBlock x u.val = true then -1 else 1) =
          ∏ r : Fin t, ∏ s : Fin (L r),
            match f r s with
            | none => (1 / 2 : ℝ)
            | some u => (1 / (2 * ((B r).card : ℝ))) * (if evalBlock x u.val = true then -1 else 1) := by
        intro f
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro r _
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro s _
        cases f r s <;> simp
      simp_rw [hmerge]
      have hps : (∑ f : RowSample, ∏ r : Fin t, ∏ s : Fin (L r), match f r s with
          | none => (1 / 2 : ℝ)
          | some u => (1 / (2 * ((B r).card : ℝ))) * (if evalBlock x u.val = true then -1 else 1)) =
          ∏ r : Fin t, ∑ g : Fin (L r) → Option {j : Fin n // j ∈ B r},
            ∏ s : Fin (L r), match g s with
              | none => (1 / 2 : ℝ)
              | some u => (1 / (2 * ((B r).card : ℝ))) * (if evalBlock x u.val = true then -1 else 1) := by
        convert (Fintype.prod_sum (fun (r : Fin t) (g : Fin (L r) → Option {j : Fin n // j ∈ B r}) =>
          ∏ s : Fin (L r), match g s with
            | none => (1 / 2 : ℝ)
            | some u => (1 / (2 * ((B r).card : ℝ))) * (if evalBlock x u.val = true then -1 else 1))).symm
      rw [hps]
      apply Finset.prod_congr rfl; intro r _
      have hps2 : (∑ g : Fin (L r) → Option {j : Fin n // j ∈ B r},
          ∏ s : Fin (L r), match g s with
            | none => (1 / 2 : ℝ)
            | some u => (1 / (2 * ((B r).card : ℝ))) * (if evalBlock x u.val = true then -1 else 1)) =
          ∏ _s : Fin (L r), ∑ o : Option {j : Fin n // j ∈ B r}, match o with
            | none => (1 / 2 : ℝ)
            | some u => (1 / (2 * ((B r).card : ℝ))) * (if evalBlock x u.val = true then -1 else 1) := by
        convert (Fintype.prod_sum (fun (_s : Fin (L r)) (o : Option {j : Fin n // j ∈ B r}) =>
          match o with
            | none => (1 / 2 : ℝ)
            | some u => (1 / (2 * ((B r).card : ℝ))) * (if evalBlock x u.val = true then -1 else 1))).symm
      rw [hps2]
      have hstep_r : ∀ _s : Fin (L r),
          (∑ o : Option {j : Fin n // j ∈ B r},
            match o with
            | none => (1 / 2 : ℝ)
            | some u => (1 / (2 * ((B r).card : ℝ))) * (if evalBlock x u.val = true then -1 else 1)) =
          1 - αOf r := by
        intro _
        rw [Fintype.sum_option, ← Finset.mul_sum]
        have hcard_pos : (0 : ℝ) < ((B r).card : ℝ) := by exact_mod_cast hB_pos r
        have hsum_sub : (∑ u : {j : Fin n // j ∈ B r}, if evalBlock x u.val = true then (-1 : ℝ) else 1) =
            ((B r).card : ℝ) - 2 * (((B r).filter (fun j => evalBlock x j = true)).card : ℝ) := by
          rw [Finset.univ_eq_attach, Finset.sum_attach (B r) (fun j => if evalBlock x j = true then (-1 : ℝ) else 1)]
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have hc := Finset.card_filter_add_card_filter_not (s := B r) (p := fun j => evalBlock x j = true)
          have hcr : (((B r).filter (fun j => evalBlock x j = true)).card : ℝ) +
              (((B r).filter (fun j => ¬ evalBlock x j = true)).card : ℝ) = ((B r).card : ℝ) := by
            exact_mod_cast hc
          linarith
        rw [hsum_sub]; unfold αOf; field_simp; ring
      calc _ = ∏ _s : Fin (L r), (1 - αOf r) := Finset.prod_congr rfl (fun s _ => hstep_r s)
        _ = (1 - αOf r) ^ (L r) := by simp [Finset.prod_const]
    rw [hEprod]
    -- Every factor `0 ≤ (1 - αOf r)^(L r) ≤ 1`, and factor `r₀` is `≤ exp(-2) ≤ 1/2`!
    have hfac_bounds : ∀ r : Fin t, 0 ≤ (1 - αOf r) ^ (L r) ∧ (1 - αOf r) ^ (L r) ≤ 1 := by
      intro r
      have hcard_pos : (0 : ℝ) < ((B r).card : ℝ) := by exact_mod_cast hB_pos r
      have h0 : 0 ≤ αOf r := by positivity
      have h1 : αOf r ≤ 1 := by
        unfold αOf; rw [div_le_one hcard_pos]
        exact_mod_cast Finset.card_filter_le (B r) _
      exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
    have hprod_le_r0 : (∏ r : Fin t, (1 - αOf r) ^ (L r)) ≤ (1 - αOf r₀) ^ (L r₀) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
      have her_le1 : ∏ r ∈ Finset.univ.erase r₀, (1 - αOf r) ^ (L r) ≤ 1 := by
        calc _ ≤ ∏ _r ∈ Finset.univ.erase r₀, (1 : ℝ) :=
              prod_le_prod_real _ _ _ (fun r _ => (hfac_bounds r).1) (fun r _ => (hfac_bounds r).2)
          _ = 1 := Finset.prod_const_one
      have hnn := (hfac_bounds r₀).1
      nlinarith
    have hr0_le : (1 - αOf r₀) ^ (L r₀) ≤ 1 / 2 := by
      have hcard_pos : (0 : ℝ) < ((B r₀).card : ℝ) := by exact_mod_cast hB_pos r₀
      have h1 : (1 - αOf r₀) ^ (L r₀) ≤ Real.exp (-(αOf r₀ * (L r₀ : ℝ))) := by
        have h0 : 0 ≤ 1 - αOf r₀ := by
          unfold αOf
          have : (((B r₀).filter (fun j => evalBlock x j = true)).card : ℝ) ≤ ((B r₀).card : ℝ) := by
            exact_mod_cast Finset.card_filter_le (B r₀) _
          have : αOf r₀ ≤ 1 := (div_le_one hcard_pos).mpr this
          linarith
        calc (1 - αOf r₀) ^ (L r₀) ≤ (Real.exp (-αOf r₀)) ^ (L r₀) :=
              pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (-αOf r₀)]) (L r₀)
          _ = Real.exp (-(αOf r₀ * (L r₀ : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h2 : Real.exp (-(αOf r₀ * (L r₀ : ℝ))) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      have h3 : Real.exp (-2) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 2)]
        linarith [Real.add_one_le_exp (2 : ℝ)]
      linarith
    linarith
  -- Now take `32 * m` independent copies of `hrow_dist`: for each `x ∈ GoodInputs`, Chernoff lower
  -- tail (`ε = 1/2`, `μ ≥ 8 m`) gives `Pr[< 4 m] ≤ exp(-m) < 2^{-m}`!
  let ProdSample := Fin (32 * m) → RowSample
  let prodDist : FinDist ProdSample :=
    { wt := fun F => ∏ q : Fin (32 * m), hrow_dist.wt (F q)
      nonneg := fun F => Finset.prod_nonneg (fun q _ => hrow_dist.nonneg (F q))
      sum_one := by
        rw [← Fintype.prod_sum]
        apply Finset.prod_eq_one; intro q _; exact hrow_dist.sum_one }
  have hfail_x : ∀ x ∈ GoodInputs,
      prodDist.prob (fun F =>
        (Finset.univ.filter (fun q : Fin (32 * m) =>
          (Finset.univ.filter (fun j : Fin n => rowVec (F q) j = true ∧ evalBlock x j = true)).card % 2 = 1)).card <
          4 * m) ≤ Real.exp (-(m : ℝ)) := by
    intro x hx
    let ev (f : RowSample) : Bool :=
      decide ((Finset.univ.filter (fun j : Fin n => rowVec f j = true ∧ evalBlock x j = true)).card % 2 = 1)
    let px : ℝ := hrow_dist.prob (fun f => ev f = true)
    have hpx_ge : 1 / 4 ≤ px := by
      have := hsingle_prob x hx
      simpa [px, ev] using this
    have hpx0 : 0 ≤ px := hrow_dist.prob_nonneg _
    have hpx1 : px ≤ 1 := hrow_dist.prob_le_one _
    -- Push `prodDist` forward along `F ↦ (fun q => ev (F q))` to `bernoulliProdIndepDist (32*m) (fun _ => px)`.
    let bDist := bernoulliProdIndepDist (32 * m) (fun _ => px) (fun _ => hpx0) (fun _ => hpx1)
    have hpush : prodDist.prob (fun F =>
        (Finset.univ.filter (fun q : Fin (32 * m) => ev (F q) = true)).card < 4 * m) =
        bDist.prob (fun ω => (Finset.univ.filter (fun q : Fin (32 * m) => ω q = true)).card < 4 * m) := by
      unfold FinDist.prob
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun F : ProdSample => fun q => ev (F q))
        (t := (Finset.univ : Finset (Fin (32 * m) → Bool)).filter (fun ω =>
          (Finset.univ.filter (fun q : Fin (32 * m) => ω q = true)).card < 4 * m))
        (fun F hF => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢; exact hF)]
      apply Finset.sum_congr rfl; intro ω hω
      have hfib : (Finset.univ.filter (fun F : ProdSample =>
          (Finset.univ.filter (fun q : Fin (32 * m) => ev (F q) = true)).card < 4 * m)).filter
          (fun F => (fun q => ev (F q)) = ω) =
          Finset.univ.filter (fun F : ProdSample => ∀ q : Fin (32 * m), ev (F q) = ω q) := by
        ext F
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
        exact ⟨fun h => h.2, fun h => ⟨by
          have hfeq : Finset.univ.filter (fun q : Fin (32 * m) => ev (F q) = true) =
              Finset.univ.filter (fun q : Fin (32 * m) => ω q = true) := by
            ext q; simp [h q]
          rw [hfeq]; exact (Finset.mem_filter.mp hω).2, h⟩⟩
      rw [hfib]
      have hprod_sum : ∑ F ∈ Finset.univ.filter (fun F : ProdSample => ∀ q : Fin (32 * m), ev (F q) = ω q),
          prodDist.wt F =
          ∏ q : Fin (32 * m), ∑ f ∈ Finset.univ.filter (fun f : RowSample => ev f = ω q), hrow_dist.wt f := by
        have hrew : ∑ F ∈ Finset.univ.filter (fun F : ProdSample => ∀ q : Fin (32 * m), ev (F q) = ω q),
            prodDist.wt F =
            ∑ F : ProdSample, ∏ q : Fin (32 * m), if ev (F q) = ω q then hrow_dist.wt (F q) else 0 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro F _
          by_cases hall : ∀ q : Fin (32 * m), ev (F q) = ω q
          · rw [ite_eq_left_iff.mpr (fun hn => absurd hall hn)]
            dsimp only [prodDist]
            apply Finset.prod_congr rfl; intro q _; simp [hall q]
          · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hall)]
            push Not at hall; rcases hall with ⟨q₀, hq₀⟩
            symm; exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])
        rw [hrew, ← Fintype.prod_sum (f := fun (q : Fin (32 * m)) (f : RowSample) =>
          if ev f = ω q then hrow_dist.wt f else 0)]
        apply Finset.prod_congr rfl; intro q _
        rw [← Finset.sum_filter]
      rw [hprod_sum]
      unfold bDist bernoulliProdIndepDist; simp only
      apply Finset.prod_congr rfl; intro q _
      cases hωq : ω q
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnot := hrow_dist.prob_not (fun f => ev f = true)
        unfold px FinDist.prob at hnot ⊢
        have hfilt : Finset.univ.filter (fun f : RowSample => ev f = false) =
            Finset.univ.filter (fun f : RowSample => ¬ ev f = true) := by
          ext f; cases ev f <;> simp
        rw [hfilt]; linarith
      · simp only [↓reduceIte]; rfl
    have hprob_eq : prodDist.prob (fun F =>
        (Finset.univ.filter (fun q : Fin (32 * m) =>
          (Finset.univ.filter (fun j : Fin n => rowVec (F q) j = true ∧ evalBlock x j = true)).card % 2 = 1)).card <
          4 * m) =
        bDist.prob (fun ω => (Finset.univ.filter (fun q : Fin (32 * m) => ω q = true)).card < 4 * m) := by
      convert hpush using 2; ext F; simp [ev]
    rw [hprob_eq]
    have hch := lemma35_chernoff_lower (M := 32 * m) (p := fun _ => px)
      (fun _ => hpx0) (fun _ => hpx1) (ε := 1 / 2) (by norm_num) (by norm_num)
    have hμ : (∑ _q : Fin (32 * m), px) = 32 * (m : ℝ) * px := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hμ_ge : 8 * (m : ℝ) ≤ 32 * (m : ℝ) * px := by nlinarith
    have hsub : bDist.prob (fun ω => (Finset.univ.filter (fun q : Fin (32 * m) => ω q = true)).card < 4 * m) ≤
        bDist.prob (fun ω => (∑ q : Fin (32 * m), if ω q = true then (1 : ℝ) else 0) ≤
          (1 - 1 / 2 : ℝ) * (∑ _q : Fin (32 * m), px)) := by
      unfold FinDist.prob
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hμ]
        have hlt : ((Finset.univ.filter (fun q : Fin (32 * m) => ω q = true)).card : ℝ) < 4 * (m : ℝ) := by
          exact_mod_cast hω
        linarith
      · intro ω _ _; exact bDist.nonneg ω
    have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * (∑ _q : Fin (32 * m), px) / 2)) ≤ Real.exp (-(m : ℝ)) := by
      apply Real.exp_le_exp.mpr; rw [hμ]; linarith
    exact hsub.trans ((hch.1.trans hch.2).trans hexp_le)
  -- Union bound over `GoodInputs` (`|GoodInputs| < 2 ^ m`, `exp(-m) ≤ (1/2)^m` since `2 ≤ e`).
  have hbad_lt1 : prodDist.prob (fun F => ∃ x ∈ GoodInputs,
      (Finset.univ.filter (fun q : Fin (32 * m) =>
        (Finset.univ.filter (fun j : Fin n => rowVec (F q) j = true ∧ evalBlock x j = true)).card % 2 = 1)).card <
        4 * m) < 1 := by
    have hunion : prodDist.prob (fun F => ∃ x ∈ GoodInputs,
        (Finset.univ.filter (fun q : Fin (32 * m) =>
          (Finset.univ.filter (fun j : Fin n => rowVec (F q) j = true ∧ evalBlock x j = true)).card % 2 = 1)).card <
          4 * m) ≤
        ∑ x ∈ GoodInputs, prodDist.prob (fun F =>
          (Finset.univ.filter (fun q : Fin (32 * m) =>
            (Finset.univ.filter (fun j : Fin n => rowVec (F q) j = true ∧ evalBlock x j = true)).card % 2 = 1)).card <
            4 * m) := by
      rw [FinDist.prob_eq_expect_ite]
      simp_rw [FinDist.prob_eq_expect_ite]
      rw [← FinDist.expect_sum]
      apply FinDist.expect_mono; intro F
      by_cases hex : ∃ x ∈ GoodInputs,
          (Finset.univ.filter (fun q : Fin (32 * m) =>
            (Finset.univ.filter (fun j : Fin n => rowVec (F q) j = true ∧ evalBlock x j = true)).card % 2 = 1)).card <
            4 * m
      · rcases hex with ⟨x₀, hx₀, hlt⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd ⟨x₀, hx₀, hlt⟩ h)]
        calc (1 : ℝ) = (if (Finset.univ.filter (fun q : Fin (32 * m) =>
                (Finset.univ.filter (fun j : Fin n =>
                  rowVec (F q) j = true ∧ evalBlock x₀ j = true)).card % 2 = 1)).card <
                4 * m then (1 : ℝ) else 0) := by simp [hlt]
          _ ≤ _ := Finset.single_le_sum (f := fun x => if (Finset.univ.filter (fun q : Fin (32 * m) =>
                (Finset.univ.filter (fun j : Fin n =>
                  rowVec (F q) j = true ∧ evalBlock x j = true)).card % 2 = 1)).card <
                4 * m then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hx₀
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hex)]
        exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have hsum_lt : ∑ x ∈ GoodInputs, prodDist.prob (fun F =>
        (Finset.univ.filter (fun q : Fin (32 * m) =>
          (Finset.univ.filter (fun j : Fin n => rowVec (F q) j = true ∧ evalBlock x j = true)).card % 2 = 1)).card <
          4 * m) < 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexpm : Real.exp (-(m : ℝ)) ≤ 1 / (2 : ℝ) ^ m := by
        rw [Real.exp_neg, show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2e m)
      have hgood_r : (GoodInputs.card : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hGood
      calc _ ≤ ∑ _x ∈ GoodInputs, Real.exp (-(m : ℝ)) := Finset.sum_le_sum hfail_x
        _ = (GoodInputs.card : ℝ) * Real.exp (-(m : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (GoodInputs.card : ℝ) * (1 / (2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left hexpm (Nat.cast_nonneg _)
        _ < (2 : ℝ) ^ m * (1 / (2 : ℝ) ^ m) :=
            mul_lt_mul_of_pos_right hgood_r (by positivity)
        _ = 1 := by field_simp
    linarith
  have hex_good : ∃ F₀ : ProdSample, ¬ ∃ x ∈ GoodInputs,
      (Finset.univ.filter (fun q : Fin (32 * m) =>
        (Finset.univ.filter (fun j : Fin n => rowVec (F₀ q) j = true ∧ evalBlock x j = true)).card % 2 = 1)).card <
        4 * m := by
    by_contra hno; push Not at hno
    have hprob1 : prodDist.prob (fun F => ∃ x ∈ GoodInputs,
        (Finset.univ.filter (fun q : Fin (32 * m) =>
          (Finset.univ.filter (fun j : Fin n => rowVec (F q) j = true ∧ evalBlock x j = true)).card % 2 = 1)).card <
          4 * m) = 1 := by
      unfold FinDist.prob
      have hfilt : Finset.univ.filter (fun F : ProdSample => ∃ x ∈ GoodInputs,
          (Finset.univ.filter (fun q : Fin (32 * m) =>
            (Finset.univ.filter (fun j : Fin n => rowVec (F q) j = true ∧ evalBlock x j = true)).card % 2 = 1)).card <
            4 * m) = Finset.univ := by ext F; simp [hno F]
      rw [hfilt]; exact prodDist.sum_one
    linarith
  rcases hex_good with ⟨F₀, hF₀⟩
  push Not at hF₀
  exact ⟨fun q j => rowVec (F₀ q) j, fun q => hrow_deg (F₀ q), hF₀⟩

end PNP.GKPV12XORCircuitAndChernoffCore
