/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Monotone.Basic
import PNP.Raz92SubmodularMeasureCore

/-!
# Multi-Valued Logic Circuits, Monotone Gates, and Non-Monotone Bases

This module defines the foundational semantic and circuit model for V. V. Kochergin and
A. V. Mikhailovich, *Inversion Complexity of Functions of Multi-Valued Logic* (published as
*The minimum number of negations in circuits for systems of multi-valued functions*,
*Discrete Mathematics and Applications* 27(3):163–168, 2017, `doi:10.1515/dma-2017-0030`;
Russian original *Diskretnaya Matematika* 28(4):69–76, 2016, `doi:10.4213/dm1394`;
`arXiv:1510.05942`).

## Main Components

1. **Multi-Valued Functions and Monotonicity:**
   - `KValTuple k n := Fin n → Fin k`, `KValFn k n := KValTuple k n → Fin k`, and indexed
     `m`-output function systems `KValSys k n m := Fin m → KValFn k n`.
   - Coordinatewise monotonicity `IsMonotoneKVal`, system monotonicity `IsMonotoneSys`, and
     elementary monotone building blocks (`kValConst`, `kValProj`, `stepFn` including the
     threshold-zero constant `1` case, and `phiBoost`).
2. **Non-Monotone Bases and Acyclic Straight-Line Circuits:**
   - `NMGateSpec k` and `NMBasis k` representing bases `B = M_k ∪ {ω_1, ..., ω_p}` with all
     monotone functions `M_k` of weight `0` and finitely many non-monotone functions of weight `1`.
   - `GateSeq k B w w'` and `KValCircuit k n m B` with static wire-bound guarantees, non-monotone
     gate count `nmCost`, realization predicate `Computes`, and inversion complexity
     `invComplexity B F`.
   - Algebraic circuit combinators: `GateSeq.append`, `GateSeq.shiftLeft`, monotone block synthesis,
     circuit composition `KValCircuit.comp`, basis embedding `KValCircuit.embedSubbasis`, and the
     topologically first non-monotone gate decomposition `first_nm_decomp`.
3. **Post and Łukasiewicz Bases:**
   - Post negation `postNeg k hk` (`x ↦ (x + 1) mod k`), Łukasiewicz negation `lukNeg k hk`
     (`x ↦ k - 1 - x`), and the corresponding bases `basisPost k hk` and `basisLuk k hk`
     (combining all monotone functions `M_k` with the respective negation gate).
4. **Exact `k = 2` Bridge to Boolean Functions and DAG Circuits:**
   - Explicit equivalence `boolFnEquivKValFn` with `PNP.Raz92SubmodularMeasureCore.BoolFn`.
   - Cost-preserving bidirectional compilation between `PNP.Raz92SubmodularMeasureCore.BoolDAG`
     (counting non-monotone binary `B_2` gates via `boolDAGNmCount`) and
     `KValCircuit 2 n 1 (basisPost 2 _)`, establishing exact equality of minimum non-monotone
     gate counts at `k = 2`.
-/

namespace PNP.KM15MultiValuedCircuitCore

open PNP.Raz92SubmodularMeasureCore

/-! ## Section 1: Multi-Valued Tuples, Functions, and Monotonicity -/

/-- An `n`-tuple over `E_k = {0, 1, ..., k - 1}`. -/
abbrev KValTuple (k n : Nat) : Type := Fin n → Fin k

/-- A `k`-valued logic function of `n` variables `E_k^n → E_k`. -/
abbrev KValFn (k n : Nat) : Type := KValTuple k n → Fin k

/-- An indexed system of `m` `k`-valued logic functions of `n` variables. -/
abbrev KValSys (k n m : Nat) : Type := Fin m → KValFn k n

/-- Wrap a single `k`-valued function as a 1-output system. -/
def singleSys {k n : Nat} (f : KValFn k n) : KValSys k n 1 :=
  fun _ => f

/-- A `k`-valued function is monotone relative to the coordinatewise order `0 < 1 < ... < k - 1`. -/
abbrev IsMonotoneKVal {k n : Nat} (f : KValFn k n) : Prop :=
  Monotone f

/-- A system of `k`-valued functions is monotone if every component function is monotone. -/
abbrev IsMonotoneSys {k n m : Nat} (F : KValSys k n m) : Prop :=
  ∀ j : Fin m, IsMonotoneKVal (F j)

/-- Constant `k`-valued function returning `c`. -/
def kValConst {k n : Nat} (c : Fin k) : KValFn k n :=
  fun _ => c

/-- Coordinate projection `x ↦ x i`. -/
def kValProj {k n : Nat} (i : Fin n) : KValFn k n :=
  fun x => x i

/-- Constant functions are monotone. -/
theorem isMonotoneKVal_const {k n : Nat} (c : Fin k) : IsMonotoneKVal (kValConst (n := n) c) :=
  fun _ _ _ => le_rfl

/-- Coordinate projections are monotone. -/
theorem isMonotoneKVal_proj {k n : Nat} (i : Fin n) : IsMonotoneKVal (kValProj (k := k) i) :=
  fun _ _ h => h i

/-- Composition of a monotone function with a pointwise-monotone family of inputs is monotone. -/
theorem isMonotoneKVal_comp {k n m : Nat} {g : KValFn k m} {h : Fin m → KValFn k n}
    (hg : IsMonotoneKVal g) (hh : ∀ i, IsMonotoneKVal (h i)) :
    IsMonotoneKVal (fun x => g (fun i => h i x)) :=
  fun _ _ hxy => hg (fun i => hh i hxy)

/-- Pointwise minimum of two monotone `k`-valued functions is monotone. -/
theorem isMonotoneKVal_min {k n : Nat} {f g : KValFn k n}
    (hf : IsMonotoneKVal f) (hg : IsMonotoneKVal g) :
    IsMonotoneKVal (fun x => min (f x) (g x)) :=
  fun _ _ hxy => min_le_min (hf hxy) (hg hxy)

/-- Pointwise maximum of two monotone `k`-valued functions is monotone. -/
theorem isMonotoneKVal_max {k n : Nat} {f g : KValFn k n}
    (hf : IsMonotoneKVal f) (hg : IsMonotoneKVal g) :
    IsMonotoneKVal (fun x => max (f x) (g x)) :=
  fun _ _ hxy => max_le_max (hf hxy) (hg hxy)

/-- Threshold indicator `λ_j(x) = 1` if `j ≤ x` and `0` otherwise, defined for every `j : Fin k`
including `j = 0` (where `λ_0(x) = 1` identically). -/
def stepFn (k : Nat) (hk : 2 ≤ k) (j : Fin k) (x : Fin k) : Fin k :=
  if j ≤ x then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- Every threshold indicator `stepFn k hk j` is monotone, including `j = 0`. -/
theorem monotone_stepFn (k : Nat) (hk : 2 ≤ k) (j : Fin k) : Monotone (stepFn k hk j) := by
  intro x y hxy
  unfold stepFn
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (le_trans h1 hxy) h2
  · exact Fin.mk_le_mk.mpr (by omega)
  · exact le_rfl

/-- At threshold `0`, `stepFn k hk ⟨0, _⟩` is identically `1`. -/
@[simp] theorem stepFn_zero (k : Nat) (hk : 2 ≤ k) (x : Fin k) :
    stepFn k hk ⟨0, by omega⟩ x = ⟨1, by omega⟩ := by
  unfold stepFn
  have h : (⟨0, by omega⟩ : Fin k) ≤ x := Fin.mk_le_mk.mpr (Nat.zero_le x.val)
  simp [h]

/-- Multiplexer boost function `φ(z) = k - 1` if `z ≠ 0` and `0` if `z = 0`. -/
def phiBoost (k : Nat) (hk : 1 ≤ k) (z : Fin k) : Fin k :=
  if z.val ≠ 0 then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩

/-- `phiBoost k hk` is monotone on `Fin k`. -/
theorem monotone_phiBoost (k : Nat) (hk : 1 ≤ k) : Monotone (phiBoost k hk) := by
  intro x y hxy
  unfold phiBoost
  split_ifs with h1 h2 h2
  · exact le_rfl
  · have : y.val = 0 := by omega
    have hle : x.val ≤ y.val := hxy
    omega
  · exact Fin.mk_le_mk.mpr (by omega)
  · exact le_rfl

/-- `phiBoost` maps `0` to `0`. -/
@[simp] theorem phiBoost_zero (k : Nat) (hk : 1 ≤ k) :
    phiBoost k hk ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  simp [phiBoost]

/-- `phiBoost` maps `1` to `k - 1` whenever `2 ≤ k`. -/
@[simp] theorem phiBoost_one (k : Nat) (hk : 2 ≤ k) :
    phiBoost k (by omega) ⟨1, by omega⟩ = ⟨k - 1, by omega⟩ := by
  simp [phiBoost]

/-- Every element of `Fin k` is at most `⟨k - 1, _⟩`. -/
theorem fin_le_maxVal {k : Nat} (hk : 1 ≤ k) (x : Fin k) :
    x ≤ ⟨k - 1, by omega⟩ := by
  exact Fin.mk_le_mk.mpr (by omega)

/-- Concatenate a `KValTuple k s` and a `KValTuple k n` into `KValTuple k (s + n)`. -/
def appendTuple {k s n : Nat} (z : KValTuple k s) (x : KValTuple k n) : KValTuple k (s + n) :=
  Fin.addCases z x

/-- Left projection of `appendTuple`. -/
@[simp] theorem appendTuple_left {k s n : Nat} (z : KValTuple k s) (x : KValTuple k n)
    (i : Fin s) :
    appendTuple z x (Fin.castAdd n i) = z i :=
  Fin.addCases_left i

/-- Right projection of `appendTuple`. -/
@[simp] theorem appendTuple_right {k s n : Nat} (z : KValTuple k s) (x : KValTuple k n)
    (j : Fin n) :
    appendTuple z x (Fin.natAdd s j) = x j :=
  Fin.addCases_right j

/-- `appendTuple` is monotone in both arguments. -/
theorem appendTuple_mono {k s n : Nat} {z₁ z₂ : KValTuple k s} {x₁ x₂ : KValTuple k n}
    (hz : z₁ ≤ z₂) (hx : x₁ ≤ x₂) :
    appendTuple z₁ x₁ ≤ appendTuple z₂ x₂ := by
  intro p
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · simp [appendTuple, hz i]
  · simp [appendTuple, hx j]

/-- Append one element to the right of a `KValTuple k n`. -/
abbrev snocTuple {k n : Nat} (x : KValTuple k n) (a : Fin k) : KValTuple k (n + 1) :=
  Fin.snoc (α := fun _ => Fin k) x a

/-- `snocTuple` preserves coordinatewise order on `KValTuple`. -/
theorem snoc_mono {k n : Nat} {x₁ x₂ : KValTuple k n} {a₁ a₂ : Fin k}
    (hx : x₁ ≤ x₂) (ha : a₁ ≤ a₂) :
    snocTuple x₁ a₁ ≤ snocTuple x₂ a₂ := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [snocTuple, ha]
  · simp [snocTuple, hx j]

/-- `Fin.init` preserves coordinatewise order on `KValTuple`. -/
theorem init_mono {k n : Nat} {x₁ x₂ : KValTuple k (n + 1)} (hx : x₁ ≤ x₂) :
    Fin.init x₁ ≤ Fin.init x₂ :=
  fun j => hx j.castSucc

/-- `snocTuple` is strictly increasing when the prefix strictly increases and the last entry
does not decrease. -/
theorem snoc_lt_of_lt_of_le {k n : Nat} {x₁ x₂ : KValTuple k n} {a₁ a₂ : Fin k}
    (hx : x₁ < x₂) (ha : a₁ ≤ a₂) :
    snocTuple x₁ a₁ < snocTuple x₂ a₂ := by
  refine lt_of_le_of_ne (snoc_mono (le_of_lt hx) ha) ?_
  intro heq
  apply ne_of_lt hx
  funext j
  have hj := congrFun heq j.castSucc
  simpa [snocTuple] using hj

/-- Standard unit selector tuple `e_i ∈ {0, 1}^s ⊆ E_k^s` with `1` at `i` and `0` elsewhere. -/
def unitTuple (k : Nat) (hk : 2 ≤ k) {s : Nat} (i : Fin s) : KValTuple k s :=
  fun j => if j = i then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- Evaluating `unitTuple` at its active coordinate returns `1`. -/
@[simp] theorem unitTuple_self (k : Nat) (hk : 2 ≤ k) {s : Nat} (i : Fin s) :
    unitTuple k hk i i = ⟨1, by omega⟩ := by
  simp [unitTuple]

/-- Evaluating `unitTuple` at any other coordinate returns `0`. -/
@[simp] theorem unitTuple_ne (k : Nat) (hk : 2 ≤ k) {s : Nat} {i j : Fin s} (h : j ≠ i) :
    unitTuple k hk i j = ⟨0, by omega⟩ := by
  simp [unitTuple, h]

/-- Existence of a non-monotone `k`-valued function forces `2 ≤ k`. -/
theorem two_le_of_not_monotone {k n : Nat} {f : KValFn k n} (hf : ¬ IsMonotoneKVal f) :
    2 ≤ k := by
  by_contra hk
  apply hf
  intro x y _
  have hx := (f x).isLt
  have hy := (f y).isLt
  exact Fin.mk_le_mk.mpr (by omega)

/-! ## Section 2: Non-Monotone Bases and Straight-Line Circuits -/

/-- A non-monotone basis gate specification: arity and truth table. -/
structure NMGateSpec (k : Nat) : Type where
  -- Number of input arguments of the gate.
  arity : Nat
  -- Semantic function computed by the gate.
  fn : KValFn k arity

/-- A finite non-monotone basis `B = M_k ∪ {ω_1, ..., ω_p}` with `p ≥ 1` non-monotone gates
of unit cost and all monotone functions `M_k` available at zero cost. -/
structure NMBasis (k : Nat) : Type where
  -- Finite list of unit-cost non-monotone basis gates `{ω_1, ..., ω_p}`.
  gates : List (NMGateSpec k)
  -- The basis contains at least one non-monotone gate.
  nonempty : gates ≠ []
  -- Every listed basis gate is genuinely non-monotone.
  all_nonmonotone : ∀ g ∈ gates, ¬ IsMonotoneKVal g.fn

/-- Any `NMBasis k` witnesses `2 ≤ k`. -/
theorem NMBasis.two_le {k : Nat} (B : NMBasis k) : 2 ≤ k := by
  cases h : B.gates with
  | nil => exact absurd h B.nonempty
  | cons g gs =>
      exact two_le_of_not_monotone (B.all_nonmonotone g (by simp [h]))

/-- Construct a single-gate basis `B = M_k ∪ {ω}` from one non-monotone function `ω`. -/
def singleGateBasis {k q : Nat} (ω : KValFn k q) (hω : ¬ IsMonotoneKVal ω) : NMBasis k where
  gates := [⟨q, ω⟩]
  nonempty := by simp
  all_nonmonotone := by
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact hω

/-- Topologically ordered gate sequence starting with `w` available wires and ending with
`w'` available wires. Monotone gates have cost `0`; basis gates from `B.gates` have cost `1`. -/
inductive GateSeq (k : Nat) (B : NMBasis k) : Nat → Nat → Type where
  | nil {w : Nat} : GateSeq k B w w
  | mon {w w' : Nat} (f : KValFn k w) (hf : IsMonotoneKVal f)
      (rest : GateSeq k B (w + 1) w') : GateSeq k B w w'
  | nm {w w' : Nat} (idx : Fin B.gates.length)
      (args : Fin (B.gates[idx]).arity → Fin w)
      (rest : GateSeq k B (w + 1) w') : GateSeq k B w w'

/-- Evaluate a `GateSeq` starting from initial wire values `v`. -/
def GateSeq.eval {k : Nat} {B : NMBasis k} :
    ∀ {w w' : Nat}, GateSeq k B w w' → KValTuple k w → KValTuple k w'
  | _, _, .nil, v => v
  | _, _, .mon f _ rest, v => rest.eval (snocTuple v (f v))
  | _, _, .nm idx args rest, v =>
      rest.eval (snocTuple v ((B.gates[idx]).fn (fun a => v (args a))))

/-- Count of unit-cost non-monotone gates in a `GateSeq`. -/
def GateSeq.nmCost {k : Nat} {B : NMBasis k} :
    ∀ {w w' : Nat}, GateSeq k B w w' → Nat
  | _, _, .nil => 0
  | _, _, .mon _ _ rest => rest.nmCost
  | _, _, .nm _ _ rest => 1 + rest.nmCost

/-- A zero-cost `GateSeq` preserves coordinatewise order on wire assignments. -/
theorem GateSeq.eval_mono_of_nmCost_zero {k : Nat} {B : NMBasis k} :
    ∀ {w w' : Nat} (seq : GateSeq k B w w'), seq.nmCost = 0 → Monotone seq.eval
  | _, _, .nil, _ => fun _ _ h => h
  | _, _, .mon f hf rest, h0 => by
      intro v₁ v₂ hv
      exact GateSeq.eval_mono_of_nmCost_zero rest h0 (snoc_mono hv (hf hv))
  | _, _, .nm _ _ _, h0 => by simp [GateSeq.nmCost] at h0

/-- Sequential composition of two gate sequences. -/
def GateSeq.append {k : Nat} {B : NMBasis k} :
    ∀ {w₁ w₂ w₃ : Nat}, GateSeq k B w₁ w₂ → GateSeq k B w₂ w₃ → GateSeq k B w₁ w₃
  | _, _, _, .nil, s₂ => s₂
  | _, _, _, .mon f hf rest, s₂ => .mon f hf (rest.append s₂)
  | _, _, _, .nm idx args rest, s₂ => .nm idx args (rest.append s₂)

/-- Evaluation of `GateSeq.append` is function composition. -/
@[simp] theorem GateSeq.eval_append {k : Nat} {B : NMBasis k} :
    ∀ {w₁ w₂ w₃ : Nat} (s₁ : GateSeq k B w₁ w₂) (s₂ : GateSeq k B w₂ w₃) (v : KValTuple k w₁),
      (s₁.append s₂).eval v = s₂.eval (s₁.eval v)
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .mon _ _ rest, s₂, _ => GateSeq.eval_append rest s₂ _
  | _, _, _, .nm _ _ rest, s₂, _ => GateSeq.eval_append rest s₂ _

/-- `GateSeq.append` adds non-monotone gate costs. -/
@[simp] theorem GateSeq.nmCost_append {k : Nat} {B : NMBasis k} :
    ∀ {w₁ w₂ w₃ : Nat} (s₁ : GateSeq k B w₁ w₂) (s₂ : GateSeq k B w₂ w₃),
      (s₁.append s₂).nmCost = s₁.nmCost + s₂.nmCost
  | _, _, _, .nil, _ => by simp [GateSeq.append, GateSeq.nmCost]
  | _, _, _, .mon _ _ rest, s₂ => by simp [GateSeq.append, GateSeq.nmCost, GateSeq.nmCost_append]
  | _, _, _, .nm _ _ rest, s₂ => by
      simp [GateSeq.append, GateSeq.nmCost, GateSeq.nmCost_append, Nat.add_assoc]

/-- Shift a `GateSeq` to operate on the suffix wires `d .. d + w - 1`, leaving the prefix
wires `0 .. d - 1` untouched. -/
def GateSeq.shiftLeft {k : Nat} {B : NMBasis k} (d : Nat) :
    ∀ {w w' : Nat}, GateSeq k B w w' → GateSeq k B (d + w) (d + w')
  | _, _, .nil => .nil
  | _, _, .mon f hf rest =>
      .mon (fun v => f (fun j => v (Fin.natAdd d j)))
        (fun _ _ hv => hf (fun j => hv (Fin.natAdd d j)))
        (rest.shiftLeft d)
  | _, _, .nm idx args rest =>
      .nm idx (fun a => Fin.natAdd d (args a)) (rest.shiftLeft d)

/-- `GateSeq.shiftLeft` preserves non-monotone gate cost identically. -/
@[simp] theorem GateSeq.nmCost_shiftLeft {k : Nat} {B : NMBasis k} (d : Nat) :
    ∀ {w w' : Nat} (s : GateSeq k B w w'), (s.shiftLeft d).nmCost = s.nmCost
  | _, _, .nil => rfl
  | _, _, .mon _ _ rest => GateSeq.nmCost_shiftLeft d rest
  | _, _, .nm _ _ rest => by
      simp [GateSeq.shiftLeft, GateSeq.nmCost, GateSeq.nmCost_shiftLeft d rest]

private theorem snoc_appendTuple {k d w : Nat} (u : KValTuple k d) (v : KValTuple k w)
    (a : Fin k) :
    snocTuple (appendTuple u v) a = appendTuple u (snocTuple v a) := by
  funext p
  refine Fin.lastCases ?_ (fun j => ?_) p
  · have hlast : Fin.last (d + w) = Fin.natAdd d (Fin.last w) := by
      ext; simp
    change snocTuple (appendTuple u v) a (Fin.last (d + w)) =
      appendTuple u (snocTuple v a) (Fin.last (d + w))
    rw [snocTuple, Fin.snoc_last, hlast, appendTuple_right, snocTuple, Fin.snoc_last]
  · refine Fin.addCases (fun i => ?_) (fun l => ?_) j
    · have hcast : (Fin.castAdd w i).castSucc = Fin.castAdd (w + 1) i := by
        ext; simp
      change snocTuple (appendTuple u v) a (Fin.castAdd w i).castSucc =
        appendTuple u (snocTuple v a) (Fin.castAdd w i).castSucc
      rw [snocTuple, Fin.snoc_castSucc, hcast, appendTuple_left, appendTuple_left]
    · have hnat : (Fin.natAdd d l).castSucc = Fin.natAdd d l.castSucc := by
        ext; simp
      change snocTuple (appendTuple u v) a (Fin.natAdd d l).castSucc =
        appendTuple u (snocTuple v a) (Fin.natAdd d l).castSucc
      rw [snocTuple, Fin.snoc_castSucc, hnat, appendTuple_right, appendTuple_right,
        snocTuple, Fin.snoc_castSucc]

/-- Evaluation of `GateSeq.shiftLeft` acts on the right block and leaves the left block unchanged. -/
theorem GateSeq.eval_shiftLeft {k : Nat} {B : NMBasis k} (d : Nat) :
    ∀ {w w' : Nat} (s : GateSeq k B w w') (u : KValTuple k d) (v : KValTuple k w),
      (s.shiftLeft d).eval (appendTuple u v) = appendTuple u (s.eval v)
  | _, _, .nil, _, _ => rfl
  | _, _, .mon f _ rest, u, v => by
      simp only [GateSeq.shiftLeft, GateSeq.eval]
      have harg : (fun j => appendTuple u v (Fin.natAdd d j)) = v := by
        funext j; exact appendTuple_right u v j
      rw [harg, snoc_appendTuple]
      exact GateSeq.eval_shiftLeft d rest u (snocTuple v (f v))
  | _, _, .nm _ args rest, u, v => by
      simp only [GateSeq.shiftLeft, GateSeq.eval]
      have harg : (fun a => appendTuple u v (Fin.natAdd d (args a))) =
          (fun a => v (args a)) := by
        funext a; exact appendTuple_right u v (args a)
      rw [harg, snoc_appendTuple]
      exact GateSeq.eval_shiftLeft d rest u _

/-- Synthesize `m` monotone functions as a zero-cost `GateSeq` appending them to the `w` wires. -/
def GateSeq.monBlock {k : Nat} {B : NMBasis k} {w : Nat} :
    ∀ {m : Nat} (F : KValSys k w m), IsMonotoneSys F → GateSeq k B w (w + m)
  | 0, _, _ => .nil
  | m + 1, F, hF =>
      let initF : KValSys k w m := fun j => F j.castSucc
      let hinit : IsMonotoneSys initF := fun j => hF j.castSucc
      let lastGate : GateSeq k B (w + m) ((w + m) + 1) :=
        .mon (fun v => F (Fin.last m) (fun i => v (Fin.castAdd m i)))
          (fun _ _ hv => hF (Fin.last m) (fun i => hv (Fin.castAdd m i))) .nil
      (GateSeq.monBlock initF hinit).append lastGate

/-- `GateSeq.monBlock` has zero non-monotone cost. -/
@[simp] theorem GateSeq.nmCost_monBlock {k : Nat} {B : NMBasis k} {w : Nat} :
    ∀ {m : Nat} (F : KValSys k w m) (hF : IsMonotoneSys F),
      (GateSeq.monBlock (B := B) F hF).nmCost = 0
  | 0, _, _ => rfl
  | m + 1, F, hF => by
      simp only [GateSeq.monBlock, GateSeq.nmCost_append, GateSeq.nmCost, Nat.add_zero]
      exact GateSeq.nmCost_monBlock (fun j : Fin m => F j.castSucc) (fun j => hF j.castSucc)

/-- Evaluation of `GateSeq.monBlock` appends the vector `fun j => F j v` to `v`. -/
theorem GateSeq.eval_monBlock {k : Nat} {B : NMBasis k} {w : Nat} :
    ∀ {m : Nat} (F : KValSys k w m) (hF : IsMonotoneSys F) (v : KValTuple k w),
      (GateSeq.monBlock (B := B) F hF).eval v = appendTuple v (fun j => F j v)
  | 0, _, _, v => by
      funext p
      have hp : p = Fin.castAdd 0 p := by ext; simp
      conv_rhs => rw [hp]
      rw [appendTuple_left]
      rfl
  | m + 1, F, hF, v => by
      simp only [GateSeq.monBlock, GateSeq.eval_append, GateSeq.eval]
      rw [GateSeq.eval_monBlock (fun j : Fin m => F j.castSucc) (fun j => hF j.castSucc) v]
      have hpre : (fun i => appendTuple v (fun j : Fin m => F j.castSucc v)
          (Fin.castAdd m i)) = v := by
        funext i; exact appendTuple_left v _ i
      rw [hpre, snoc_appendTuple]
      congr 1
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [snocTuple]

/-- Map a `GateSeq` across an inclusion of bases `B₁ ⊆ B₂`. -/
def GateSeq.embedSubbasis {k : Nat} {B₁ B₂ : NMBasis k}
    (emb : Fin B₁.gates.length → Fin B₂.gates.length)
    (hemb : ∀ i, B₂.gates[emb i] = B₁.gates[i]) :
    ∀ {w w' : Nat}, GateSeq k B₁ w w' → GateSeq k B₂ w w'
  | _, _, .nil => .nil
  | _, _, .mon f hf rest => .mon f hf (rest.embedSubbasis emb hemb)
  | _, _, .nm idx args rest =>
      .nm (emb idx) (fun a => args (Fin.cast (congrArg NMGateSpec.arity (hemb idx)) a))
        (rest.embedSubbasis emb hemb)

/-- `GateSeq.embedSubbasis` preserves non-monotone gate cost identically. -/
@[simp] theorem GateSeq.nmCost_embedSubbasis {k : Nat} {B₁ B₂ : NMBasis k}
    (emb : Fin B₁.gates.length → Fin B₂.gates.length)
    (hemb : ∀ i, B₂.gates[emb i] = B₁.gates[i]) :
    ∀ {w w' : Nat} (s : GateSeq k B₁ w w'), (s.embedSubbasis emb hemb).nmCost = s.nmCost
  | _, _, .nil => rfl
  | _, _, .mon _ _ rest => GateSeq.nmCost_embedSubbasis emb hemb rest
  | _, _, .nm _ _ rest => by
      simp [GateSeq.embedSubbasis, GateSeq.nmCost, GateSeq.nmCost_embedSubbasis emb hemb rest]

private theorem gateSpec_eval_eq {k w : Nat} {g₁ g₂ : NMGateSpec k} (h : g₂ = g₁)
    (args : Fin g₁.arity → Fin w) (v : KValTuple k w) :
    g₂.fn (fun a => v (args (Fin.cast (congrArg NMGateSpec.arity h) a))) =
      g₁.fn (fun a => v (args a)) := by
  subst h
  rfl

/-- `GateSeq.embedSubbasis` preserves evaluation identically. -/
@[simp] theorem GateSeq.eval_embedSubbasis {k : Nat} {B₁ B₂ : NMBasis k}
    (emb : Fin B₁.gates.length → Fin B₂.gates.length)
    (hemb : ∀ i, B₂.gates[emb i] = B₁.gates[i]) :
    ∀ {w w' : Nat} (s : GateSeq k B₁ w w') (v : KValTuple k w),
      (s.embedSubbasis emb hemb).eval v = s.eval v
  | _, _, .nil, _ => rfl
  | _, _, .mon _ _ rest, v => GateSeq.eval_embedSubbasis emb hemb rest _
  | _, _, .nm idx args rest, v => by
      simp only [GateSeq.embedSubbasis, GateSeq.eval]
      rw [gateSpec_eval_eq (hemb idx) args v]
      exact GateSeq.eval_embedSubbasis emb hemb rest _

/-- A multi-output `k`-valued acyclic circuit over basis `B` with `n` inputs and `m` outputs. -/
structure KValCircuit (k n m : Nat) (B : NMBasis k) : Type where
  -- Total number of wires (inputs plus internal gates).
  wireCount : Nat
  -- Topologically ordered sequence of gates transforming `n` inputs into `wireCount` wires.
  seq : GateSeq k B n wireCount
  -- Wire index selected for each of the `m` outputs.
  outputs : Fin m → Fin wireCount

/-- Evaluate output `j` of circuit `C` on input tuple `x`. -/
def KValCircuit.eval {k n m : Nat} {B : NMBasis k} (C : KValCircuit k n m B)
    (x : KValTuple k n) (j : Fin m) : Fin k :=
  C.seq.eval x (C.outputs j)

/-- Non-monotone complexity `I_B(C)`: number of non-monotone gates in circuit `C`. -/
def KValCircuit.nmCost {k n m : Nat} {B : NMBasis k} (C : KValCircuit k n m B) : Nat :=
  C.seq.nmCost

/-- Circuit `C` realizes the `m`-output system `F`. -/
def KValCircuit.Computes {k n m : Nat} {B : NMBasis k} (C : KValCircuit k n m B)
    (F : KValSys k n m) : Prop :=
  ∀ (j : Fin m) (x : KValTuple k n), C.eval x j = F j x

/-- A system `F` is realizable over basis `B` if some circuit over `B` computes it. -/
def Realizable {k n m : Nat} (B : NMBasis k) (F : KValSys k n m) : Prop :=
  ∃ C : KValCircuit k n m B, C.Computes F

/-- Inversion complexity `I_B(F)`: minimum number of non-monotone gates in any circuit over `B`
realizing the system `F`. -/
noncomputable def invComplexity {k n m : Nat} (B : NMBasis k) (F : KValSys k n m) : Nat :=
  sInf { c : Nat | ∃ C : KValCircuit k n m B, C.Computes F ∧ C.nmCost = c }

/-- Any circuit computing `F` upper-bounds `invComplexity B F`. -/
theorem invComplexity_le_of_circuit {k n m : Nat} {B : NMBasis k} {F : KValSys k n m}
    (C : KValCircuit k n m B) (hC : C.Computes F) :
    invComplexity B F ≤ C.nmCost :=
  Nat.sInf_le ⟨C, hC, rfl⟩

/-- Any realizable system admits an optimal circuit attaining `invComplexity B F`. -/
theorem exists_optimal_circuit {k n m : Nat} {B : NMBasis k} {F : KValSys k n m}
    (hR : Realizable B F) :
    ∃ C : KValCircuit k n m B, C.Computes F ∧ C.nmCost = invComplexity B F := by
  rcases hR with ⟨C₀, hC₀⟩
  exact Nat.sInf_mem (s := { c | ∃ C : KValCircuit k n m B, C.Computes F ∧ C.nmCost = c })
    ⟨C₀.nmCost, C₀, hC₀, rfl⟩

/-- A zero-cost circuit computes a monotone system. -/
theorem isMonotoneSys_of_nmCost_zero {k n m : Nat} {B : NMBasis k} {F : KValSys k n m}
    (C : KValCircuit k n m B) (hC : C.Computes F) (h0 : C.nmCost = 0) :
    IsMonotoneSys F := by
  intro j x y hxy
  rw [← hC j x, ← hC j y]
  exact GateSeq.eval_mono_of_nmCost_zero C.seq h0 hxy (C.outputs j)

/-- Every monotone system is realized by a zero-cost circuit. -/
def KValCircuit.ofMonotoneSys {k n m : Nat} (B : NMBasis k)
    (F : KValSys k n m) (hF : IsMonotoneSys F) : KValCircuit k n m B where
  wireCount := n + m
  seq := GateSeq.monBlock F hF
  outputs := fun j => Fin.natAdd n j

/-- `KValCircuit.ofMonotoneSys` computes `F`. -/
theorem KValCircuit.computes_ofMonotoneSys {k n m : Nat} (B : NMBasis k)
    (F : KValSys k n m) (hF : IsMonotoneSys F) :
    (KValCircuit.ofMonotoneSys B F hF).Computes F := by
  intro j x
  simp [KValCircuit.ofMonotoneSys, KValCircuit.eval, GateSeq.eval_monBlock]

/-- `KValCircuit.ofMonotoneSys` has zero non-monotone cost. -/
@[simp] theorem KValCircuit.nmCost_ofMonotoneSys {k n m : Nat} (B : NMBasis k)
    (F : KValSys k n m) (hF : IsMonotoneSys F) :
    (KValCircuit.ofMonotoneSys B F hF).nmCost = 0 :=
  GateSeq.nmCost_monBlock F hF

/-- Monotone systems are realizable with inversion complexity `0`. -/
theorem invComplexity_eq_zero_of_monotone {k n m : Nat} (B : NMBasis k)
    {F : KValSys k n m} (hF : IsMonotoneSys F) :
    invComplexity B F = 0 := by
  have hle := invComplexity_le_of_circuit
    (KValCircuit.ofMonotoneSys B F hF) (KValCircuit.computes_ofMonotoneSys B F hF)
  simp only [KValCircuit.nmCost_ofMonotoneSys] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Compose `C₁ : n → m₁` into `C₂ : m₁ → m₂`, summing non-monotone gate costs. -/
def KValCircuit.comp {k n m₁ m₂ : Nat} {B : NMBasis k}
    (C₂ : KValCircuit k m₁ m₂ B) (C₁ : KValCircuit k n m₁ B) : KValCircuit k n m₂ B where
  wireCount := C₁.wireCount + C₂.wireCount
  seq :=
    let projSys : KValSys k C₁.wireCount m₁ := fun j => kValProj (C₁.outputs j)
    let hproj : IsMonotoneSys projSys := fun j => isMonotoneKVal_proj (C₁.outputs j)
    (C₁.seq.append (GateSeq.monBlock projSys hproj)).append (C₂.seq.shiftLeft C₁.wireCount)
  outputs := fun j => Fin.natAdd C₁.wireCount (C₂.outputs j)

/-- Cost of composed circuits equals the sum of component costs. -/
@[simp] theorem KValCircuit.nmCost_comp {k n m₁ m₂ : Nat} {B : NMBasis k}
    (C₂ : KValCircuit k m₁ m₂ B) (C₁ : KValCircuit k n m₁ B) :
    (C₂.comp C₁).nmCost = C₁.nmCost + C₂.nmCost := by
  simp [KValCircuit.comp, KValCircuit.nmCost]

/-- Evaluation of composed circuits equals composition of evaluations. -/
@[simp] theorem KValCircuit.eval_comp {k n m₁ m₂ : Nat} {B : NMBasis k}
    (C₂ : KValCircuit k m₁ m₂ B) (C₁ : KValCircuit k n m₁ B)
    (x : KValTuple k n) (j : Fin m₂) :
    (C₂.comp C₁).eval x j = C₂.eval (fun i => C₁.eval x i) j := by
  simp only [KValCircuit.comp, KValCircuit.eval, GateSeq.eval_append, GateSeq.eval_monBlock,
    GateSeq.eval_shiftLeft, appendTuple_right, kValProj]

/-- Lift a circuit from a subbasis `B₁` into `B₂`. -/
def KValCircuit.embedSubbasis {k n m : Nat} {B₁ B₂ : NMBasis k}
    (emb : Fin B₁.gates.length → Fin B₂.gates.length)
    (hemb : ∀ i, B₂.gates[emb i] = B₁.gates[i])
    (C : KValCircuit k n m B₁) : KValCircuit k n m B₂ where
  wireCount := C.wireCount
  seq := C.seq.embedSubbasis emb hemb
  outputs := C.outputs

/-- `KValCircuit.embedSubbasis` preserves evaluation and cost. -/
theorem KValCircuit.embedSubbasis_spec {k n m : Nat} {B₁ B₂ : NMBasis k}
    (emb : Fin B₁.gates.length → Fin B₂.gates.length)
    (hemb : ∀ i, B₂.gates[emb i] = B₁.gates[i])
    (C : KValCircuit k n m B₁) :
    (C.embedSubbasis emb hemb).nmCost = C.nmCost ∧
      ∀ x j, (C.embedSubbasis emb hemb).eval x j = C.eval x j := by
  constructor
  · exact GateSeq.nmCost_embedSubbasis emb hemb C.seq
  · intro x j
    simp [KValCircuit.embedSubbasis, KValCircuit.eval]

private def wrapPostFn {k n m q : Nat} (post : KValSys k (n + 1) m) : KValSys k (n + q + 1) m :=
  fun j v =>
    post j (snocTuple (fun i => v (Fin.castSucc (Fin.castAdd q i))) (v (Fin.last (n + q))))

private theorem wrapPostFn_mono {k n m q : Nat} (post : KValSys k (n + 1) m)
    (hpost : IsMonotoneSys post) : IsMonotoneSys (wrapPostFn (q := q) post) :=
  fun j _ _ hv => hpost j (snoc_mono (fun _ => hv _) (hv _))

/-- Build a 1-non-monotone-gate circuit computing `q` monotone inputs, one basis gate `idx`,
and `m` monotone post-processing functions of `(inputs, gate_output)`. -/
def KValCircuit.ofSingleNMGate {k n m : Nat} (B : NMBasis k)
    (idx : Fin B.gates.length)
    (h : Fin (B.gates[idx]).arity → KValFn k n)
    (hh : ∀ a, IsMonotoneKVal (h a))
    (post : KValSys k (n + 1) m) (hpost : IsMonotoneSys post) : KValCircuit k n m B :=
  let q := (B.gates[idx]).arity
  let s₁ : GateSeq k B n (n + q) := GateSeq.monBlock h hh
  let s₂ : GateSeq k B (n + q) (n + q + 1) :=
    .nm idx (fun a => Fin.natAdd n a) .nil
  let s₃ : GateSeq k B (n + q + 1) (n + q + 1 + m) :=
    GateSeq.monBlock (wrapPostFn (q := q) post) (wrapPostFn_mono (q := q) post hpost)
  { wireCount := n + q + 1 + m
    seq := (s₁.append s₂).append s₃
    outputs := fun j => Fin.natAdd (n + q + 1) j }

/-- `KValCircuit.ofSingleNMGate` uses exactly `1` non-monotone gate. -/
@[simp] theorem KValCircuit.nmCost_ofSingleNMGate {k n m : Nat} (B : NMBasis k)
    (idx : Fin B.gates.length)
    (h : Fin (B.gates[idx]).arity → KValFn k n)
    (hh : ∀ a, IsMonotoneKVal (h a))
    (post : KValSys k (n + 1) m) (hpost : IsMonotoneSys post) :
    (KValCircuit.ofSingleNMGate B idx h hh post hpost).nmCost = 1 := by
  unfold KValCircuit.ofSingleNMGate KValCircuit.nmCost
  simp only [GateSeq.nmCost_append, GateSeq.nmCost, GateSeq.nmCost_monBlock]

/-- Evaluation of `KValCircuit.ofSingleNMGate`. -/
@[simp] theorem KValCircuit.eval_ofSingleNMGate {k n m : Nat} (B : NMBasis k)
    (idx : Fin B.gates.length)
    (h : Fin (B.gates[idx]).arity → KValFn k n)
    (hh : ∀ a, IsMonotoneKVal (h a))
    (post : KValSys k (n + 1) m) (hpost : IsMonotoneSys post)
    (x : KValTuple k n) (j : Fin m) :
    (KValCircuit.ofSingleNMGate B idx h hh post hpost).eval x j =
      post j (snocTuple x ((B.gates[idx]).fn (fun a => h a x))) := by
  unfold KValCircuit.ofSingleNMGate KValCircuit.eval
  dsimp only
  simp only [GateSeq.eval_append, GateSeq.eval, GateSeq.eval_monBlock, appendTuple_right,
    wrapPostFn]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · simp [snocTuple]
  · simp [snocTuple, appendTuple_left]

-- Extract the topologically first non-monotone gate from a `GateSeq` of cost `r + 1`.
private theorem gateSeq_split_first_nm {k : Nat} {B : NMBasis k} :
    ∀ {w w' r : Nat} (seq : GateSeq k B w w'), seq.nmCost = r + 1 →
      ∃ (w₁ : Nat) (pre : GateSeq k B w w₁) (idx : Fin B.gates.length)
        (args : Fin (B.gates[idx]).arity → Fin w₁) (rest : GateSeq k B (w₁ + 1) w'),
        pre.nmCost = 0 ∧ rest.nmCost = r ∧
        ∀ v, seq.eval v =
          rest.eval (snocTuple (pre.eval v) ((B.gates[idx]).fn (fun a => pre.eval v (args a))))
  | _, _, _, .nil, h => by simp [GateSeq.nmCost] at h
  | _, _, _, .mon f hf rest, h => by
      have h' : rest.nmCost = _ + 1 := h
      rcases gateSeq_split_first_nm rest h' with ⟨w₁, pre, idx, args, rest', hpre, hrest, heval⟩
      refine ⟨w₁, .mon f hf pre, idx, args, rest', hpre, hrest, fun v => ?_⟩
      simpa [GateSeq.eval] using heval (snocTuple v (f v))
  | w, _, r, .nm idx args rest, h => by
      have hr : rest.nmCost = r := by
        simp [GateSeq.nmCost] at h
        omega
      exact ⟨w, .nil, idx, args, rest, rfl, hr, fun _ => rfl⟩

/-- Topologically first non-monotone gate decomposition: any circuit `C` with `nmCost = r + 1`
factors through a single basis gate `B.gates[idx]` fed by monotone functions `h` of the inputs,
and a reduced circuit `C'` on `n + 1` inputs `(x, y)` with `C'.nmCost = r`. -/
theorem first_nm_decomp {k n m r : Nat} {B : NMBasis k}
    (C : KValCircuit k n m B) (hcost : C.nmCost = r + 1) :
    ∃ (idx : Fin B.gates.length)
      (h : Fin (B.gates[idx]).arity → KValFn k n)
      (_ : ∀ a, IsMonotoneKVal (h a))
      (C' : KValCircuit k (n + 1) m B),
      C'.nmCost = r ∧
      ∀ (x : KValTuple k n) (j : Fin m),
        C.eval x j = C'.eval (snocTuple x ((B.gates[idx]).fn (fun a => h a x))) j := by
  rcases gateSeq_split_first_nm C.seq hcost with ⟨w₁, pre, idx, args, rest, hpre, hrest, heval⟩
  have hpreMono : Monotone pre.eval := GateSeq.eval_mono_of_nmCost_zero pre hpre
  let h : Fin (B.gates[idx]).arity → KValFn k n := fun a x => pre.eval x (args a)
  have hh : ∀ a, IsMonotoneKVal (h a) := fun a _ _ hxy => hpreMono hxy (args a)
  let liftSys : KValSys k (n + 1) (w₁ + 1) := fun i v =>
    snocTuple (pre.eval (Fin.init v)) (v (Fin.last n)) i
  have hliftMono : IsMonotoneSys liftSys := fun i _ _ hv =>
    snoc_mono (hpreMono (init_mono hv)) (hv (Fin.last n)) i
  let C' : KValCircuit k (n + 1) m B :=
    { wireCount := (n + 1) + C.wireCount
      seq := (GateSeq.monBlock liftSys hliftMono).append (rest.shiftLeft (n + 1))
      outputs := fun j => Fin.natAdd (n + 1) (C.outputs j) }
  refine ⟨idx, h, hh, C', ?_, ?_⟩
  · simp [C', KValCircuit.nmCost, hrest]
  · intro x j
    simp only [C', KValCircuit.eval, GateSeq.eval_append, GateSeq.eval_monBlock,
      GateSeq.eval_shiftLeft, appendTuple_right, liftSys, snocTuple, Fin.init_snoc, Fin.snoc_last]
    exact congrFun (heval x) (C.outputs j)

/-! ## Section 3: Post and Łukasiewicz Bases -/

/-- Post cyclic negation `x ↦ (x + 1) mod k` on `E_k`. -/
def postNeg (k : Nat) (hk : 2 ≤ k) : KValFn k 1 :=
  fun x => ⟨((x 0).val + 1) % k, Nat.mod_lt _ (by omega)⟩

/-- Łukasiewicz order-reversing negation `x ↦ k - 1 - x` on `E_k`. -/
def lukNeg (k : Nat) (_hk : 2 ≤ k) : KValFn k 1 :=
  fun x => ⟨k - 1 - (x 0).val, by omega⟩

/-- Post negation is non-monotone for every `k ≥ 2`. -/
theorem not_monotone_postNeg (k : Nat) (hk : 2 ≤ k) : ¬ IsMonotoneKVal (postNeg k hk) := by
  intro hm
  let x₀ : KValTuple k 1 := fun _ => ⟨0, by omega⟩
  let x₁ : KValTuple k 1 := fun _ => ⟨k - 1, by omega⟩
  have hle : x₀ ≤ x₁ := fun _ => Fin.mk_le_mk.mpr (by omega)
  have hval : (postNeg k hk x₀).val ≤ (postNeg k hk x₁).val := hm hle
  have h0 : (postNeg k hk x₀).val = 1 := by
    simp only [postNeg, x₀, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : (postNeg k hk x₁).val = 0 := by
    simp only [postNeg, x₁]
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1, Nat.mod_self]
  omega

/-- Łukasiewicz negation is non-monotone for every `k ≥ 2`. -/
theorem not_monotone_lukNeg (k : Nat) (hk : 2 ≤ k) : ¬ IsMonotoneKVal (lukNeg k hk) := by
  intro hm
  let x₀ : KValTuple k 1 := fun _ => ⟨0, by omega⟩
  let x₁ : KValTuple k 1 := fun _ => ⟨k - 1, by omega⟩
  have hle : x₀ ≤ x₁ := fun _ => Fin.mk_le_mk.mpr (by omega)
  have hval : (lukNeg k hk x₀).val ≤ (lukNeg k hk x₁).val := hm hle
  simp only [lukNeg, x₀, x₁] at hval
  omega

/-- Post basis `B_P = M_k ∪ {postNeg}` consisting of all monotone functions and Post negation. -/
def basisPost (k : Nat) (hk : 2 ≤ k) : NMBasis k :=
  singleGateBasis (postNeg k hk) (not_monotone_postNeg k hk)

/-- Łukasiewicz basis `B_L = M_k ∪ {lukNeg}` consisting of all monotone functions and
Łukasiewicz negation. -/
def basisLuk (k : Nat) (hk : 2 ≤ k) : NMBasis k :=
  singleGateBasis (lukNeg k hk) (not_monotone_lukNeg k hk)

/-- At `k = 2`, Post negation and Łukasiewicz negation coincide with Boolean `NOT`. -/
theorem postNeg_two_eq_lukNeg_two :
    postNeg 2 (by decide) = lukNeg 2 (by decide) := by
  funext x
  ext
  have hx := (x 0).isLt
  simp only [postNeg, lukNeg]
  omega

/-- At `k = 2`, the Post basis and Łukasiewicz basis are identical. -/
theorem basisPost_two_eq_basisLuk_two :
    basisPost 2 (by decide) = basisLuk 2 (by decide) := by
  unfold basisPost basisLuk singleGateBasis
  simp [postNeg_two_eq_lukNeg_two]

/-! ## Section 4: Explicit `k = 2` Equivalence with `Raz92SubmodularMeasureCore` -/

/-- Canonical encoding `Bool → Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToFin2 (b : Bool) : Fin 2 :=
  if b then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Canonical decoding `Fin 2 → Bool` (`0 ↦ false`, `1 ↦ true`). -/
def fin2ToBool (x : Fin 2) : Bool :=
  decide (x.val = 1)

/-- Left inverse `fin2ToBool (boolToFin2 b) = b`. -/
@[simp] theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> rfl

/-- Right inverse `boolToFin2 (fin2ToBool x) = x`. -/
@[simp] theorem boolToFin2_fin2ToBool (x : Fin 2) : boolToFin2 (fin2ToBool x) = x := by
  fin_cases x <;> rfl

/-- Order characterization of `boolToFin2`. -/
theorem boolToFin2_le_iff (a b : Bool) :
    boolToFin2 a ≤ boolToFin2 b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

/-- Convert a Boolean input vector to a `2`-valued tuple. -/
def boolVecToTuple {n : Nat} (x : Fin n → Bool) : KValTuple 2 n :=
  fun i => boolToFin2 (x i)

/-- Convert a `2`-valued tuple to a Boolean input vector. -/
def tupleToBoolVec {n : Nat} (x : KValTuple 2 n) : Fin n → Bool :=
  fun i => fin2ToBool (x i)

/-- Round-trip `tupleToBoolVec (boolVecToTuple x) = x`. -/
@[simp] theorem tupleToBoolVec_boolVecToTuple {n : Nat} (x : Fin n → Bool) :
    tupleToBoolVec (boolVecToTuple x) = x := by
  funext i; simp [tupleToBoolVec, boolVecToTuple]

/-- Round-trip `boolVecToTuple (tupleToBoolVec x) = x`. -/
@[simp] theorem boolVecToTuple_tupleToBoolVec {n : Nat} (x : KValTuple 2 n) :
    boolVecToTuple (tupleToBoolVec x) = x := by
  funext i; simp [tupleToBoolVec, boolVecToTuple]

/-- Convert a `Raz92SubmodularMeasureCore.BoolFn n` to a `KValFn 2 n`. -/
def boolFnToKVal {n : Nat} (f : BoolFn n) : KValFn 2 n :=
  fun x => boolToFin2 (f (tupleToBoolVec x))

/-- Convert a `KValFn 2 n` to a `Raz92SubmodularMeasureCore.BoolFn n`. -/
def kValToBoolFn {n : Nat} (f : KValFn 2 n) : BoolFn n :=
  fun x => fin2ToBool (f (boolVecToTuple x))

/-- Explicit bijection `BoolFn n ≃ KValFn 2 n`. -/
def boolFnEquivKValFn (n : Nat) : BoolFn n ≃ KValFn 2 n where
  toFun := boolFnToKVal
  invFun := kValToBoolFn
  left_inv := fun f => by
    funext x; simp [kValToBoolFn, boolFnToKVal]
  right_inv := fun f => by
    funext x; simp [kValToBoolFn, boolFnToKVal]

/-- `boolFnToKVal` preserves the pointwise implication order `fnLe`. -/
theorem fnLe_iff_kValLe {n : Nat} (f g : BoolFn n) :
    fnLe f g ↔ ∀ x : KValTuple 2 n, boolFnToKVal f x ≤ boolFnToKVal g x := by
  constructor
  · intro h x
    exact (boolToFin2_le_iff _ _).mpr (h (tupleToBoolVec x))
  · intro h x hx
    have hle := h (boolVecToTuple x)
    simp only [boolFnToKVal, tupleToBoolVec_boolVecToTuple] at hle
    exact (boolToFin2_le_iff _ _).mp hle hx

/-- Convert an `m`-output Boolean function system to a `2`-valued system. -/
def boolSysToKVal {n m : Nat} (F : Fin m → BoolFn n) : KValSys 2 n m :=
  fun j => boolFnToKVal (F j)

/-- Boolean monotonicity of a binary `B2Op` gate. -/
def b2OpIsMonotone (op : B2Op) : Bool :=
  (!op.f00 || op.f01) && (!op.f00 || op.f10) && (!op.f01 || op.f11) && (!op.f10 || op.f11)

/-- Number of non-monotone `B2Op` gates in a `Raz92SubmodularMeasureCore.BoolDAG n`. -/
def boolDAGNmCount {n : Nat} (C : BoolDAG n) : Nat :=
  (C.gates.filter (fun g => !b2OpIsMonotone g.1)).length

-- Every monotone `B2Op` is monotone on `Fin 2 × Fin 2`.
private theorem b2op_eval_mono (op : B2Op) (hm : b2OpIsMonotone op = true) :
    ∀ a₁ a₂ b₁ b₂ : Fin 2, a₁ ≤ a₂ → b₁ ≤ b₂ →
      boolToFin2 (op.eval (fin2ToBool a₁) (fin2ToBool b₁)) ≤
        boolToFin2 (op.eval (fin2ToBool a₂) (fin2ToBool b₂)) := by
  cases op with
  | mk f00 f01 f10 f11 =>
      intro a₁ a₂ b₁ b₂ ha hb
      cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
        fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        simp_all [b2OpIsMonotone, B2Op.eval, fin2ToBool, boolToFin2]

-- Every non-monotone `B2Op` factors as `M_2(a, b, ¬ M_1(a, b))` with monotone `M_1, M_2`.
private def b2opPreMon (op : B2Op) (a b : Fin 2) : Fin 2 :=
  match op.f00, op.f01, op.f10, op.f11 with
  | true, false, false, false => max a b
  | true, false, false, true => max a b
  | false, true, true, false => min a b
  | true, true, true, false => min a b
  | true, true, false, false => a
  | false, true, false, false => a
  | true, true, false, true => a
  | true, false, true, false => b
  | false, false, true, false => b
  | true, false, true, true => b
  | _, _, _, _ => ⟨0, by decide⟩

private def b2opPostMon (op : B2Op) (a b w : Fin 2) : Fin 2 :=
  match op.f00, op.f01, op.f10, op.f11 with
  | true, false, false, false => w
  | true, false, false, true => max (min a b) w
  | false, true, true, false => min (max a b) w
  | true, true, true, false => w
  | true, true, false, false => w
  | false, true, false, false => min b w
  | true, true, false, true => max b w
  | true, false, true, false => w
  | false, false, true, false => min a w
  | true, false, true, true => max a w
  | _, _, _, _ => ⟨0, by decide⟩

private theorem b2opPreMon_mono (op : B2Op) :
    ∀ a₁ a₂ b₁ b₂ : Fin 2, a₁ ≤ a₂ → b₁ ≤ b₂ →
      b2opPreMon op a₁ b₁ ≤ b2opPreMon op a₂ b₂ := by
  cases op with
  | mk f00 f01 f10 f11 =>
      intro a₁ a₂ b₁ b₂ ha hb
      cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
        fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        simp_all [b2opPreMon]

private theorem b2opPostMon_mono (op : B2Op) :
    ∀ a₁ a₂ b₁ b₂ w₁ w₂ : Fin 2, a₁ ≤ a₂ → b₁ ≤ b₂ → w₁ ≤ w₂ →
      b2opPostMon op a₁ b₁ w₁ ≤ b2opPostMon op a₂ b₂ w₂ := by
  cases op with
  | mk f00 f01 f10 f11 =>
      intro a₁ a₂ b₁ b₂ w₁ w₂ ha hb hw
      cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
        fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        fin_cases w₁ <;> fin_cases w₂ <;>
        simp_all [b2opPostMon]

private theorem b2op_decomp_eq (op : B2Op) (hnm : b2OpIsMonotone op = false) (a b : Fin 2) :
    b2opPostMon op a b (postNeg 2 (by decide) (fun _ => b2opPreMon op a b)) =
      boolToFin2 (op.eval (fin2ToBool a) (fin2ToBool b)) := by
  cases op with
  | mk f00 f01 f10 f11 =>
      cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
        fin_cases a <;> fin_cases b <;>
        simp_all [b2OpIsMonotone, B2Op.eval, b2opPreMon, b2opPostMon,
          postNeg, fin2ToBool, boolToFin2]

-- Compile a `BoolDAG` gate list into a `GateSeq` over `basisPost 2 _`.
private theorem compile_dag_gates :
    ∀ (gs : List (B2Op × Nat × Nat)) (w : Nat),
      (∀ (i : Nat) (hi : i < gs.length), gs[i].2.1 < w + i ∧ gs[i].2.2 < w + i) →
      ∃ (w' : Nat) (seq : GateSeq 2 (basisPost 2 (by decide)) w w')
        (wireMap : Fin (w + gs.length) → Fin w'),
        seq.nmCost = (gs.filter (fun g => !b2OpIsMonotone g.1)).length ∧
        ∀ (vals : List Bool), vals.length = w → ∀ (v : KValTuple 2 w),
          (∀ (i : Fin w), v i = boolToFin2 (vals.getD i.val false)) →
          ∀ (j : Fin (w + gs.length)),
            seq.eval v (wireMap j) = boolToFin2 ((evalDAGAux gs vals).getD j.val false)
  | [], w, _ => by
      refine ⟨w, .nil, id, rfl, fun vals _ v hmatch j => ?_⟩
      simpa [GateSeq.eval, evalDAGAux] using hmatch j
  | (op, l, r) :: gs, w, hwf => by
      have h0 := hwf 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h0
      rcases h0 with ⟨hl, hr⟩
      have hwf' : ∀ (i : Nat) (hi : i < gs.length),
          gs[i].2.1 < (w + 1) + i ∧ gs[i].2.2 < (w + 1) + i := by
        intro i hi
        have h := hwf (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        omega
      rcases compile_dag_gates gs (w + 1) hwf' with ⟨w', rest, wmap, hcost, heval⟩
      cases hm : b2OpIsMonotone op with
      | true =>
          let step : GateSeq 2 (basisPost 2 (by decide)) w (w + 1) :=
            .mon (fun v => boolToFin2 (op.eval (fin2ToBool (v ⟨l, hl⟩)) (fin2ToBool (v ⟨r, hr⟩))))
              (fun _ _ hv => b2op_eval_mono op hm _ _ _ _ (hv _) (hv _)) .nil
          refine ⟨w', step.append rest,
            fun j => wmap ⟨j.val, by have hj := j.isLt; simp only [List.length_cons] at hj; omega⟩,
            ?_, ?_⟩
          · simp [step, GateSeq.nmCost, hm, hcost]
          · intro vals hv v hmatch j
            simp only [GateSeq.eval_append, step, GateSeq.eval, evalDAGAux]
            have hnext : ∀ (i : Fin (w + 1)),
                snocTuple v
                  (boolToFin2 (op.eval (fin2ToBool (v ⟨l, hl⟩)) (fin2ToBool (v ⟨r, hr⟩)))) i =
                  boolToFin2
                    ((vals ++ [op.eval (vals.getD l false) (vals.getD r false)]).getD
                      i.val false) := by
              intro i
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · simp only [snocTuple, Fin.snoc_last, Fin.val_last, List.getD_eq_getElem?_getD]
                rw [hmatch ⟨l, hl⟩, hmatch ⟨r, hr⟩, fin2ToBool_boolToFin2, fin2ToBool_boolToFin2]
                rw [List.getElem?_append_right (by omega), hv, Nat.sub_self]
                simp [List.getD_eq_getElem?_getD]
              · simp only [snocTuple, Fin.snoc_castSucc, Fin.val_castSucc,
                  List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by omega)]
                simpa [List.getD_eq_getElem?_getD] using hmatch i'
            have hlen : (vals ++ [op.eval (vals.getD l false) (vals.getD r false)]).length =
                w + 1 := by simp [hv]
            exact heval _ hlen _ hnext
              ⟨j.val, by have hj := j.isLt; simp only [List.length_cons] at hj; omega⟩
      | false =>
          let step1 : GateSeq 2 (basisPost 2 (by decide)) w (w + 1) :=
            .mon (fun v => b2opPreMon op (v ⟨l, hl⟩) (v ⟨r, hr⟩))
              (fun _ _ hv => b2opPreMon_mono op _ _ _ _ (hv _) (hv _)) .nil
          let step2 : GateSeq 2 (basisPost 2 (by decide)) (w + 1) (w + 2) :=
            .nm ⟨0, by decide⟩ (fun _ => Fin.last w) .nil
          let step3 : GateSeq 2 (basisPost 2 (by decide)) (w + 2) (w + 3) :=
            .mon (fun v => b2opPostMon op
                (v ⟨l, by omega⟩) (v ⟨r, by omega⟩) (v (Fin.last (w + 1))))
              (fun _ _ hv => b2opPostMon_mono op _ _ _ _ _ _ (hv _) (hv _) (hv _)) .nil
          let projSys : KValSys 2 (w + 3) (w + 1) := fun i v =>
            Fin.lastCases (v (Fin.last (w + 2)))
              (fun i' => v ⟨i'.val, by omega⟩) i
          have hproj : IsMonotoneSys projSys := fun i _ _ hv => by
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · simp only [projSys, Fin.lastCases_last]; exact hv _
            · simp only [projSys, Fin.lastCases_castSucc]; exact hv _
          let step4 := GateSeq.monBlock (B := basisPost 2 (by decide)) projSys hproj
          let fullSeq := (((step1.append step2).append step3).append step4).append
            (rest.shiftLeft (w + 3))
          refine ⟨(w + 3) + w', fullSeq,
            fun j => Fin.natAdd (w + 3)
              (wmap ⟨j.val, by have hj := j.isLt; simp only [List.length_cons] at hj; omega⟩),
            ?_, ?_⟩
          · simp [fullSeq, step1, step2, step3, step4, GateSeq.nmCost, hm, hcost]
            omega
          · intro vals hv v hmatch j
            simp only [fullSeq, step4, GateSeq.eval_append, GateSeq.eval_monBlock,
              GateSeq.eval_shiftLeft, appendTuple_right]
            have hstep : (fun i : Fin (w + 1) =>
                projSys i (step3.eval (step2.eval (step1.eval v)))) =
                snocTuple v
                  (boolToFin2 (op.eval (fin2ToBool (v ⟨l, hl⟩)) (fin2ToBool (v ⟨r, hr⟩)))) := by
              funext i
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · simp only [projSys, Fin.lastCases_last, snocTuple, Fin.snoc_last,
                  step3, step2, step1, GateSeq.eval]
                have hl1 : (⟨l, by omega⟩ : Fin (w + 2)) =
                    (⟨l, by omega⟩ : Fin (w + 1)).castSucc := by ext; rfl
                have hr1 : (⟨r, by omega⟩ : Fin (w + 2)) =
                    (⟨r, by omega⟩ : Fin (w + 1)).castSucc := by ext; rfl
                have hl0 : (⟨l, by omega⟩ : Fin (w + 1)) = (⟨l, hl⟩ : Fin w).castSucc := by
                  ext; rfl
                have hr0 : (⟨r, by omega⟩ : Fin (w + 1)) = (⟨r, hr⟩ : Fin w).castSucc := by
                  ext; rfl
                rw [hl1, hr1, Fin.snoc_castSucc, Fin.snoc_castSucc, hl0, hr0,
                  Fin.snoc_castSucc, Fin.snoc_castSucc]
                change b2opPostMon op (v ⟨l, hl⟩) (v ⟨r, hr⟩)
                  (postNeg 2 (by decide) (fun _ => b2opPreMon op (v ⟨l, hl⟩) (v ⟨r, hr⟩))) = _
                exact b2op_decomp_eq op hm (v ⟨l, hl⟩) (v ⟨r, hr⟩)
              · simp only [projSys, Fin.lastCases_castSucc, snocTuple, Fin.snoc_castSucc,
                  step3, step2, step1, GateSeq.eval]
                have h3 : (⟨i'.val, by omega⟩ : Fin (w + 3)) =
                    (⟨i'.val, by omega⟩ : Fin (w + 2)).castSucc := by ext; rfl
                have h2 : (⟨i'.val, by omega⟩ : Fin (w + 2)) =
                    (⟨i'.val, by omega⟩ : Fin (w + 1)).castSucc := by ext; rfl
                have h1 : (⟨i'.val, by omega⟩ : Fin (w + 1)) = i'.castSucc := by ext; rfl
                rw [h3, Fin.snoc_castSucc, h2, Fin.snoc_castSucc, h1, Fin.snoc_castSucc]
            rw [hstep]
            have hnext : ∀ (i : Fin (w + 1)),
                snocTuple v
                  (boolToFin2 (op.eval (fin2ToBool (v ⟨l, hl⟩)) (fin2ToBool (v ⟨r, hr⟩)))) i =
                  boolToFin2
                    ((vals ++ [op.eval (vals.getD l false) (vals.getD r false)]).getD
                      i.val false) := by
              intro i
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · simp only [snocTuple, Fin.snoc_last, Fin.val_last, List.getD_eq_getElem?_getD]
                rw [hmatch ⟨l, hl⟩, hmatch ⟨r, hr⟩, fin2ToBool_boolToFin2, fin2ToBool_boolToFin2]
                rw [List.getElem?_append_right (by omega), hv, Nat.sub_self]
                simp [List.getD_eq_getElem?_getD]
              · simp only [snocTuple, Fin.snoc_castSucc, Fin.val_castSucc,
                  List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by omega)]
                simpa [List.getD_eq_getElem?_getD] using hmatch i'
            have hlen : (vals ++ [op.eval (vals.getD l false) (vals.getD r false)]).length =
                w + 1 := by simp [hv]
            exact heval _ hlen _ hnext
              ⟨j.val, by have hj := j.isLt; simp only [List.length_cons] at hj; omega⟩

/-- Every well-formed `Raz92SubmodularMeasureCore.BoolDAG n` compiles to a `2`-valued circuit
over `basisPost 2 _` with the exact same non-monotone gate count. -/
theorem boolDAG_to_kValCircuit {n : Nat} (C : BoolDAG n) (hwf : C.WellFormed) :
    ∃ C' : KValCircuit 2 n 1 (basisPost 2 (by decide)),
      C'.Computes (singleSys (boolFnToKVal C.eval)) ∧ C'.nmCost ≤ boolDAGNmCount C := by
  cases hc : C.outConst with
  | some b =>
      have hcm : IsMonotoneSys (singleSys (kValConst (n := n) (boolToFin2 b))) :=
        fun _ => isMonotoneKVal_const _
      refine ⟨KValCircuit.ofMonotoneSys (basisPost 2 (by decide))
        (singleSys (kValConst (boolToFin2 b))) hcm, ?_, ?_⟩
      · intro j x
        rw [KValCircuit.computes_ofMonotoneSys (basisPost 2 (by decide)) _ hcm j x]
        simp [singleSys, kValConst, boolFnToKVal, BoolDAG.eval, hc]
      · simp [KValCircuit.nmCost_ofMonotoneSys]
  | none =>
      rcases compile_dag_gates C.gates n hwf.2 with ⟨w', seq, wmap, hcost, heval⟩
      have hout : C.out < n + C.gates.length := hwf.1 hc
      refine ⟨⟨w', seq, fun _ => wmap ⟨C.out, hout⟩⟩, ?_, ?_⟩
      · intro _ x
        simp only [KValCircuit.eval, singleSys, boolFnToKVal, BoolDAG.eval, hc]
        let vals := (List.finRange n).map (tupleToBoolVec x)
        have hv : vals.length = n := by simp [vals]
        have hmatch : ∀ i : Fin n, x i = boolToFin2 (vals.getD i.val false) := by
          intro i
          simp only [vals, List.getD_eq_getElem?_getD, List.getElem?_map]
          have hi : i.val < (List.finRange n).length := by
            simp [List.length_finRange]
          rw [List.getElem?_eq_getElem hi, List.getElem_finRange]
          simp [tupleToBoolVec]
        exact heval vals hv x hmatch ⟨C.out, hout⟩
      · simp [KValCircuit.nmCost, boolDAGNmCount, hcost]

-- Helper: evaluate a `List` of `B2Op` gates appended to another list.
private theorem evalDAGAux_append (g₁ g₂ : List (B2Op × Nat × Nat)) (vals : List Bool) :
    evalDAGAux (g₁ ++ g₂) vals = evalDAGAux g₂ (evalDAGAux g₁ vals) := by
  induction g₁ generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.cons_append, evalDAGAux]
      exact ih _

private theorem evalDAGAux_len (gs : List (B2Op × Nat × Nat)) (vals : List Bool) :
    (evalDAGAux gs vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalDAGAux]
  | cons g gs ih =>
      simp only [evalDAGAux, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem evalDAGAux_prefix_getD (gs : List (B2Op × Nat × Nat)) (vals : List Bool)
    {i : Nat} (hi : i < vals.length) :
    (evalDAGAux gs vals).getD i false = vals.getD i false := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalDAGAux]
      rw [ih (vals ++ [_]) (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

-- Synthesize a conjunction of a list of wire indices into a monotone `B2Op` gate list.
private def buildAndGates (w : Nat) (base : Nat) :
    List (Fin w) → List (B2Op × Nat × Nat) × Nat
  | [] => ([(⟨true, true, true, true⟩, 0, 0)], base)
  | [i] => ([], i.val)
  | i :: j :: rest =>
      let first : B2Op × Nat × Nat := (B2Op.andOp, i.val, j.val)
      let rec go (acc : Nat) (cur : Nat) : List (Fin w) → List (B2Op × Nat × Nat) × Nat
        | [] => ([], acc)
        | k :: ks =>
            let (gs, out) := go cur (cur + 1) ks
            ((B2Op.andOp, acc, k.val) :: gs, out)
      let (gs, out) := go base (base + 1) rest
      (first :: gs, out)

private theorem buildAndGates_go_spec (w : Nat) :
    ∀ (ks : List (Fin w)) (acc cur : Nat),
      acc < cur → w ≤ cur →
      let res := buildAndGates.go w acc cur ks
      (∀ (idx : Nat) (hi : idx < res.1.length),
        b2OpIsMonotone res.1[idx].1 = true ∧
        res.1[idx].2.1 < cur + idx ∧ res.1[idx].2.2 < cur + idx) ∧
      res.2 < cur + res.1.length ∧
      ∀ (vals : List Bool), vals.length = cur →
        (evalDAGAux res.1 vals).getD res.2 false =
          ks.foldl (fun b i => b && vals.getD i.val false) (vals.getD acc false)
  | [], acc, cur, hacc, _ => by
      refine ⟨fun _ hi => by simp [buildAndGates.go] at hi, hacc, fun _ _ => rfl⟩
  | k :: ks, acc, cur, hacc, hw => by
      have ih := buildAndGates_go_spec w ks cur (cur + 1) (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro idx hi
        cases idx with
        | zero =>
            simp only [buildAndGates.go, List.getElem_cons_zero, Nat.add_zero]
            exact ⟨rfl, hacc, by have := k.isLt; omega⟩
        | succ m =>
            simp only [buildAndGates.go, List.getElem_cons_succ]
            have hm : m < (buildAndGates.go w cur (cur + 1) ks).1.length := by
              simp [buildAndGates.go] at hi; omega
            have h := ih.1 m hm
            exact ⟨h.1, by omega, by omega⟩
      · simp only [buildAndGates.go, List.length_cons]
        have := ih.2.1
        omega
      · intro vals hv
        simp only [buildAndGates.go, evalDAGAux, List.foldl_cons]
        set v0 := B2Op.andOp.eval (vals.getD acc false) (vals.getD k.val false)
        have hlen : (vals ++ [v0]).length = cur + 1 := by simp [hv]
        rw [ih.2.2 _ hlen]
        have hcur : (vals ++ [v0]).getD cur false =
            (vals.getD acc false && vals.getD k.val false) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hv, Nat.sub_self]
          simp only [List.getElem?_cons_zero, Option.getD_some, v0, B2Op.andOp, B2Op.eval]
          cases vals.getD acc false <;> cases vals.getD k.val false <;> rfl
        rw [hcur]
        have hfold : ∀ (l : List (Fin w)) (init : Bool),
            l.foldl (fun b i => b && (vals ++ [v0]).getD i.val false) init =
            l.foldl (fun b i => b && vals.getD i.val false) init := by
          intro l init
          induction l generalizing init with
          | nil => rfl
          | cons a as iha =>
              simp only [List.foldl_cons]
              have ha : (vals ++ [v0]).getD a.val false = vals.getD a.val false := by
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by have := a.isLt; omega)]
              rw [ha, iha]
        exact hfold ks _

private theorem buildAndGates_spec (w base : Nat) (hw : 1 ≤ w) (hwb : w ≤ base)
    (ks : List (Fin w)) :
    let res := buildAndGates w base ks
    (∀ (idx : Nat) (hi : idx < res.1.length),
      b2OpIsMonotone res.1[idx].1 = true ∧
      res.1[idx].2.1 < base + idx ∧ res.1[idx].2.2 < base + idx) ∧
    res.2 < base + res.1.length ∧
    ∀ (vals : List Bool), vals.length = base →
      (evalDAGAux res.1 vals).getD res.2 false =
        ks.all (fun i => vals.getD i.val false) := by
  cases ks with
  | nil =>
      refine ⟨?_, by simp [buildAndGates], ?_⟩
      · intro idx hi
        simp only [buildAndGates, List.length_singleton] at hi
        have : idx = 0 := by omega
        subst this
        simp [buildAndGates, b2OpIsMonotone]; omega
      · intro vals hv
        simp only [buildAndGates, evalDAGAux, List.all_nil]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hv, Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.getD_some, B2Op.eval]
        cases vals.getD 0 false <;> rfl
  | cons i rest =>
      cases rest with
      | nil =>
          refine ⟨fun _ hi => by simp [buildAndGates] at hi, by
            simp [buildAndGates]; have := i.isLt; omega, fun vals _ => by
            simp [buildAndGates, evalDAGAux]⟩
      | cons j rest' =>
          have ih := buildAndGates_go_spec w rest' base (base + 1) (by omega) (by omega)
          refine ⟨?_, ?_, ?_⟩
          · intro idx hi
            cases idx with
            | zero =>
                simp only [buildAndGates, List.getElem_cons_zero, Nat.add_zero]
                exact ⟨rfl, by have := i.isLt; omega, by have := j.isLt; omega⟩
            | succ m =>
                simp only [buildAndGates, List.getElem_cons_succ]
                have hm : m < (buildAndGates.go w base (base + 1) rest').1.length := by
                  simp [buildAndGates] at hi; omega
                have h := ih.1 m hm
                exact ⟨h.1, by omega, by omega⟩
          · simp only [buildAndGates, List.length_cons]
            have := ih.2.1; omega
          · intro vals hv
            simp only [buildAndGates, evalDAGAux]
            set v0 := B2Op.andOp.eval (vals.getD i.val false) (vals.getD j.val false)
            have hlen : (vals ++ [v0]).length = base + 1 := by simp [hv]
            rw [ih.2.2 _ hlen]
            have hbase : (vals ++ [v0]).getD base false =
                (vals.getD i.val false && vals.getD j.val false) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hv, Nat.sub_self]
              simp only [List.getElem?_cons_zero, Option.getD_some, v0, B2Op.andOp, B2Op.eval]
              cases vals.getD i.val false <;> cases vals.getD j.val false <;> rfl
            rw [hbase]
            have hfold : ∀ (l : List (Fin w)) (init : Bool),
                l.foldl (fun b a => b && (vals ++ [v0]).getD a.val false) init =
                (init && l.all (fun a => vals.getD a.val false)) := by
              intro l init
              induction l generalizing init with
              | nil => simp
              | cons a as iha =>
                  simp only [List.foldl_cons, List.all_cons]
                  have ha : (vals ++ [v0]).getD a.val false = vals.getD a.val false := by
                    simp only [List.getD_eq_getElem?_getD]
                    rw [List.getElem?_append_left (by have := a.isLt; omega)]
                  rw [ha, iha, Bool.and_assoc]
            rw [hfold, List.all_cons, List.all_cons, Bool.and_assoc]

-- Helper recursion for monotone DNF disjunction folding.
private def buildMonDNFGo (w : Nat) (acc : Nat) (cur : Nat) :
    List (List (Fin w)) → List (B2Op × Nat × Nat) × Nat
  | [] => ([], acc)
  | u :: us =>
      let (gu, ou) := buildAndGates w cur u
      let cur' := cur + gu.length
      let orGate : B2Op × Nat × Nat := (B2Op.orOp, acc, ou)
      let (grest, out) := buildMonDNFGo w cur' (cur' + 1) us
      (gu ++ orGate :: grest, out)

-- Synthesize any monotone Boolean function as a monotone `B2Op` DNF gate list.
private def buildMonDNF (w base : Nat) (terms : List (List (Fin w))) :
    List (B2Op × Nat × Nat) × Nat :=
  match terms with
  | [] => ([(⟨false, false, false, false⟩, 0, 0)], base)
  | t :: ts =>
      let (g₁, o₁) := buildAndGates w base t
      let (g₂, out) := buildMonDNFGo w o₁ (base + g₁.length) ts
      (g₁ ++ g₂, out)

private theorem buildMonDNFGo_spec (w : Nat) (hw : 1 ≤ w) :
    ∀ (ts : List (List (Fin w))) (acc cur : Nat),
      acc < cur → w ≤ cur →
      let res := buildMonDNFGo w acc cur ts
      (∀ (idx : Nat) (hi : idx < res.1.length),
        b2OpIsMonotone res.1[idx].1 = true ∧
        res.1[idx].2.1 < cur + idx ∧ res.1[idx].2.2 < cur + idx) ∧
      res.2 < cur + res.1.length ∧
      ∀ (vals : List Bool), vals.length = cur →
        (evalDAGAux res.1 vals).getD res.2 false =
          (vals.getD acc false || ts.any (fun t => t.all (fun i => vals.getD i.val false)))
  | [], acc, cur, hacc, _ => by
      dsimp only
      refine ⟨fun _ hi => by simp [buildMonDNFGo] at hi, hacc, fun _ _ => by
        simp [buildMonDNFGo, evalDAGAux]⟩
  | u :: us, acc, cur, hacc, hwc => by
      dsimp only
      have hu := buildAndGates_spec w cur hw hwc u
      dsimp only at hu
      have ih := buildMonDNFGo_spec w hw us (cur + (buildAndGates w cur u).1.length)
        (cur + (buildAndGates w cur u).1.length + 1) (by omega) (by omega)
      dsimp only at ih
      refine ⟨?_, ?_, ?_⟩
      · intro idx hi
        dsimp only [buildMonDNFGo] at hi ⊢
        simp only [List.length_append, List.length_cons] at hi
        by_cases h1 : idx < (buildAndGates w cur u).1.length
        · rw [List.getElem_append_left h1]
          exact hu.1 idx h1
        · by_cases h2 : idx = (buildAndGates w cur u).1.length
          · subst h2
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            exact ⟨rfl, by omega, hu.2.1⟩
          · obtain ⟨m, hpos⟩ : ∃ m, idx - (buildAndGates w cur u).1.length = m + 1 :=
              ⟨idx - (buildAndGates w cur u).1.length - 1, by omega⟩
            have hm : m <
                (buildMonDNFGo w (cur + (buildAndGates w cur u).1.length)
                  (cur + (buildAndGates w cur u).1.length + 1) us).1.length := by omega
            have hge : (buildAndGates w cur u).1.length ≤ idx := by omega
            rw [List.getElem_append_right hge]
            simp only [hpos, List.getElem_cons_succ]
            have h := ih.1 m hm
            exact ⟨h.1, by omega, by omega⟩
      · dsimp only [buildMonDNFGo]
        simp only [List.length_append, List.length_cons]
        have := ih.2.1
        omega
      · intro vals hv
        dsimp only [buildMonDNFGo]
        simp only [evalDAGAux_append, evalDAGAux]
        set gu := (buildAndGates w cur u).1
        set ou := (buildAndGates w cur u).2
        set vals1 := evalDAGAux gu vals
        set v0 := B2Op.orOp.eval (vals1.getD acc false) (vals1.getD ou false)
        have hv1 : vals1.length = cur + gu.length := by simp [vals1, evalDAGAux_len, hv]
        have hlen : (vals1 ++ [v0]).length = cur + gu.length + 1 := by simp [hv1]
        rw [ih.2.2 _ hlen]
        have hcur' : (vals1 ++ [v0]).getD (cur + gu.length) false =
            (vals.getD acc false || u.all (fun i => vals.getD i.val false)) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hv1, Nat.sub_self]
          simp only [List.getElem?_cons_zero, Option.getD_some, v0, B2Op.orOp, B2Op.eval]
          have hacc1 : vals1.getD acc false = vals.getD acc false :=
            evalDAGAux_prefix_getD gu vals (by omega)
          have hou1 : vals1.getD ou false = u.all (fun i => vals.getD i.val false) :=
            hu.2.2 vals hv
          rw [hacc1, hou1]
          cases vals.getD acc false <;> cases u.all (fun i => vals.getD i.val false) <;> rfl
        rw [hcur']
        have hany : us.any (fun t => t.all (fun i => (vals1 ++ [v0]).getD i.val false)) =
            us.any (fun t => t.all (fun i => vals.getD i.val false)) := by
          congr 1; funext t; congr 1; funext i
          have hpre1 : (vals1 ++ [v0]).getD i.val false = vals1.getD i.val false := by
            simp only [List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by have := i.isLt; omega)]
          rw [hpre1, evalDAGAux_prefix_getD gu vals (by have := i.isLt; omega)]
        rw [hany, List.any_cons, Bool.or_assoc]

private theorem buildMonDNF_spec (w base : Nat) (hw : 1 ≤ w) (hwb : w ≤ base)
    (terms : List (List (Fin w))) :
    let res := buildMonDNF w base terms
    (∀ (idx : Nat) (hi : idx < res.1.length),
      b2OpIsMonotone res.1[idx].1 = true ∧
      res.1[idx].2.1 < base + idx ∧ res.1[idx].2.2 < base + idx) ∧
    res.2 < base + res.1.length ∧
    ∀ (vals : List Bool), vals.length = base →
      (evalDAGAux res.1 vals).getD res.2 false =
        terms.any (fun t => t.all (fun i => vals.getD i.val false)) := by
  cases terms with
  | nil =>
      dsimp only
      refine ⟨?_, by simp [buildMonDNF], ?_⟩
      · intro idx hi
        simp only [buildMonDNF, List.length_singleton] at hi
        have : idx = 0 := by omega
        subst this
        simp [buildMonDNF, b2OpIsMonotone]; omega
      · intro vals hv
        simp only [buildMonDNF, evalDAGAux, List.any_nil]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hv, Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.getD_some, B2Op.eval]
        cases vals.getD 0 false <;> rfl
  | cons t ts =>
      dsimp only
      have ht := buildAndGates_spec w base hw hwb t
      dsimp only at ht
      have ih := buildMonDNFGo_spec w hw ts (buildAndGates w base t).2
        (base + (buildAndGates w base t).1.length) ht.2.1 (by omega)
      dsimp only at ih
      refine ⟨?_, ?_, ?_⟩
      · intro idx hi
        dsimp only [buildMonDNF] at hi ⊢
        simp only [List.length_append] at hi
        by_cases h1 : idx < (buildAndGates w base t).1.length
        · rw [List.getElem_append_left h1]
          exact ht.1 idx h1
        · have hm : idx - (buildAndGates w base t).1.length <
              (buildMonDNFGo w (buildAndGates w base t).2
                (base + (buildAndGates w base t).1.length) ts).1.length := by omega
          rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
          have h := ih.1 (idx - (buildAndGates w base t).1.length) hm
          exact ⟨h.1, by omega, by omega⟩
      · dsimp only [buildMonDNF]
        simp only [List.length_append]
        have := ih.2.1
        omega
      · intro vals hv
        dsimp only [buildMonDNF]
        simp only [evalDAGAux_append]
        set g₁ := (buildAndGates w base t).1
        set vals1 := evalDAGAux g₁ vals
        have hv1 : vals1.length = base + g₁.length := by simp [vals1, evalDAGAux_len, hv]
        rw [ih.2.2 vals1 hv1, ht.2.2 vals hv]
        have hany : ts.any (fun u => u.all (fun i => vals1.getD i.val false)) =
            ts.any (fun u => u.all (fun i => vals.getD i.val false)) := by
          congr 1; funext u; congr 1; funext i
          exact evalDAGAux_prefix_getD g₁ vals (by have := i.isLt; omega)
        rw [hany, List.any_cons]

-- Every monotone `KValFn 2 w` equals the DNF over its true inputs.
private theorem monotone_kValFn2_eq_dnf {w : Nat} (f : KValFn 2 w) (hf : IsMonotoneKVal f) :
    ∃ terms : List (List (Fin w)),
      ∀ (v : KValTuple 2 w),
        fin2ToBool (f v) = terms.any (fun t => t.all (fun i => fin2ToBool (v i))) := by
  classical
  let trueTuples : List (KValTuple 2 w) :=
    (Finset.univ.filter (fun u : KValTuple 2 w => fin2ToBool (f u) = true)).toList
  let terms : List (List (Fin w)) :=
    trueTuples.map (fun u => (List.finRange w).filter (fun i => fin2ToBool (u i)))
  refine ⟨terms, fun v => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, terms, trueTuples, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hfv
    refine ⟨(List.finRange w).filter (fun i => fin2ToBool (v i)), ⟨v, hfv, rfl⟩, ?_⟩
    simp only [List.all_eq_true, List.mem_filter, List.mem_finRange, true_and]
    intro i hi; exact hi
  · rintro ⟨_, ⟨u, hfu, rfl⟩, hall⟩
    simp only [List.all_eq_true, List.mem_filter, List.mem_finRange, true_and] at hall
    have huv : u ≤ v := by
      intro i
      rw [← boolToFin2_fin2ToBool (u i), ← boolToFin2_fin2ToBool (v i), boolToFin2_le_iff]
      exact hall i
    have hle := hf huv
    rw [← boolToFin2_fin2ToBool (f u), ← boolToFin2_fin2ToBool (f v), boolToFin2_le_iff] at hle
    exact hle hfu

-- Compile a `GateSeq` over `basisPost 2 _` (`w ≥ 1`) into a `B2Op` gate list.
private theorem compile_gateSeq_to_dag :
    ∀ {w w' : Nat} (seq : GateSeq 2 (basisPost 2 (by decide)) w w'),
      1 ≤ w → ∀ (base : Nat) (wmap : Fin w → Nat),
      (∀ i, wmap i < base) →
      ∃ (gs : List (B2Op × Nat × Nat)) (wmap' : Fin w' → Nat),
        (∀ i, wmap' i < base + gs.length) ∧
        (∀ (idx : Nat) (hi : idx < gs.length),
          gs[idx].2.1 < base + idx ∧ gs[idx].2.2 < base + idx) ∧
        (gs.filter (fun g => !b2OpIsMonotone g.1)).length = seq.nmCost ∧
        ∀ (vals : List Bool), vals.length = base →
          ∀ (v : KValTuple 2 w),
            (∀ i, vals.getD (wmap i) false = fin2ToBool (v i)) →
            ∀ j, (evalDAGAux gs vals).getD (wmap' j) false = fin2ToBool (seq.eval v j)
  | _, _, .nil, _, base, wmap, hwmap => by
      refine ⟨[], wmap, fun i => by simpa using hwmap i, fun _ hi => by simp at hi, rfl, ?_⟩
      intro vals _ v hmatch j
      exact hmatch j
  | w, w', .mon f hf rest, hw, base, wmap, hwmap => by
      rcases monotone_kValFn2_eq_dnf f hf with ⟨terms, hterms⟩
      have hbase_pos : 1 ≤ base := by
        have h0 := hwmap ⟨0, by omega⟩
        omega
      let mappedTerms : List (List (Fin base)) :=
        terms.map (fun t => t.map (fun i => ⟨wmap i, hwmap i⟩))
      have hd := buildMonDNF_spec base base hbase_pos (Nat.le_refl base) mappedTerms
      set g₁ := (buildMonDNF base base mappedTerms).1
      set o₁ := (buildMonDNF base base mappedTerms).2
      let wmap1 : Fin (w + 1) → Nat := Fin.lastCases o₁ wmap
      have hwmap1 : ∀ i, wmap1 i < base + g₁.length := by
        intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [wmap1, Fin.lastCases_last]; exact hd.2.1
        · simp only [wmap1, Fin.lastCases_castSucc]; have := hwmap i'; omega
      rcases compile_gateSeq_to_dag rest (by omega) (base + g₁.length) wmap1 hwmap1 with
        ⟨g₂, wmap', hwmap', hwf₂, hcost₂, heval₂⟩
      refine ⟨g₁ ++ g₂, wmap', ?_, ?_, ?_, ?_⟩
      · intro i; rw [List.length_append, ← Nat.add_assoc]; exact hwmap' i
      · intro idx hi
        rw [List.length_append] at hi
        by_cases h1 : idx < g₁.length
        · rw [List.getElem_append_left h1]
          exact ⟨(hd.1 idx h1).2.1, (hd.1 idx h1).2.2⟩
        · have hm : idx - g₁.length < g₂.length := by omega
          rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
          have h := hwf₂ (idx - g₁.length) hm
          exact ⟨by omega, by omega⟩
      · rw [List.filter_append, List.length_append, hcost₂]
        have hfilt : (g₁.filter (fun g => !b2OpIsMonotone g.1)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro g hg
          rcases List.mem_iff_getElem.mp hg with ⟨idx, hi, rfl⟩
          simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, not_not]
          exact (hd.1 idx hi).1
        simp [hfilt, GateSeq.nmCost]
      · intro vals hv v hmatch j
        rw [evalDAGAux_append]
        have hv1 : (evalDAGAux g₁ vals).length = base + g₁.length := by
          rw [evalDAGAux_len, hv]
        have hmatch1 : ∀ i : Fin (w + 1),
            (evalDAGAux g₁ vals).getD (wmap1 i) false = fin2ToBool (snocTuple v (f v) i) := by
          intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [wmap1, Fin.lastCases_last, snocTuple, Fin.snoc_last]
            rw [hd.2.2 vals hv, hterms v]
            simp only [mappedTerms, List.any_map]
            congr 1; funext t
            simp only [Function.comp_apply, List.all_map]
            congr 1; funext a
            exact hmatch a
          · simp only [wmap1, Fin.lastCases_castSucc, snocTuple, Fin.snoc_castSucc]
            rw [evalDAGAux_prefix_getD g₁ vals (by rw [hv]; exact hwmap i')]
            exact hmatch i'
        exact heval₂ _ hv1 _ hmatch1 j
  | w, w', .nm idx args rest, hw, base, wmap, hwmap => by
      have hidx : idx = ⟨0, by decide⟩ := by
        have := idx.isLt
        ext; simp [basisPost, singleGateBasis] at this ⊢; omega
      subst hidx
      let a0 := args ⟨0, by decide⟩
      let notOp : B2Op := ⟨true, true, false, false⟩
      let g₁ : List (B2Op × Nat × Nat) := [(notOp, wmap a0, wmap a0)]
      let wmap1 : Fin (w + 1) → Nat := Fin.lastCases base wmap
      have hwmap1 : ∀ i, wmap1 i < base + 1 := by
        intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [wmap1, Fin.lastCases_last]; omega
        · simp only [wmap1, Fin.lastCases_castSucc]; have := hwmap i'; omega
      rcases compile_gateSeq_to_dag rest (by omega) (base + 1) wmap1 hwmap1 with
        ⟨g₂, wmap', hwmap', hwf₂, hcost₂, heval₂⟩
      refine ⟨g₁ ++ g₂, wmap', ?_, ?_, ?_, ?_⟩
      · intro i
        simp only [g₁, List.length_append, List.length_singleton]
        have := hwmap' i; omega
      · intro i hi
        cases i with
        | zero =>
            simp only [g₁, List.cons_append, List.nil_append, List.getElem_cons_zero, Nat.add_zero]
            exact ⟨hwmap a0, hwmap a0⟩
        | succ m =>
            simp only [g₁, List.cons_append, List.nil_append, List.getElem_cons_succ]
            have hm : m < g₂.length := by simp [g₁] at hi; omega
            have h := hwf₂ m hm
            exact ⟨by omega, by omega⟩
      · have hnot : (!b2OpIsMonotone notOp) = true := rfl
        simp only [g₁, List.cons_append, List.nil_append, List.filter_cons, hnot, ↓reduceIte,
          List.length_cons, hcost₂, GateSeq.nmCost]
        omega
      · intro vals hv v hmatch j
        rw [evalDAGAux_append]
        have hv1 : (evalDAGAux g₁ vals).length = base + 1 := by
          simp [g₁, evalDAGAux_len, hv]
        let gOut : Fin 2 := ((basisPost 2 (by decide)).gates[0]'(by decide)).fn
          (fun a => v (args a))
        have hmatch1 : ∀ i : Fin (w + 1),
            (evalDAGAux g₁ vals).getD (wmap1 i) false = fin2ToBool (snocTuple v gOut i) := by
          intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [wmap1, Fin.lastCases_last, snocTuple, Fin.snoc_last, g₁, evalDAGAux]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hv, Nat.sub_self]
            simp only [List.getElem?_cons_zero, Option.getD_some, gOut]
            rw [hmatch a0]
            have ha0 : a0 = args ⟨0, by decide⟩ := rfl
            rw [ha0]
            have hfn : ((basisPost 2 (by decide)).gates[0]'(by decide)).fn (fun a => v (args a)) =
                postNeg 2 (by decide) (fun _ => v (args ⟨0, by decide⟩)) := by
              change postNeg 2 (by decide) (fun a => v (args a)) = _
              congr 1; funext a
              have ha : a = ⟨0, by decide⟩ := by ext; have := a.isLt; omega
              rw [ha]
              rfl
            rw [hfn]
            generalize v (args ⟨0, by decide⟩) = x0
            fin_cases x0 <;> rfl
          · simp only [wmap1, Fin.lastCases_castSucc, snocTuple, Fin.snoc_castSucc]
            rw [evalDAGAux_prefix_getD g₁ vals (by rw [hv]; exact hwmap i')]
            exact hmatch i'
        exact heval₂ _ hv1 _ hmatch1 j

/-- Every `2`-valued circuit over `basisPost 2 _` compiles to a well-formed
`Raz92SubmodularMeasureCore.BoolDAG n` with the exact same non-monotone gate count. -/
theorem kValCircuit_to_boolDAG {n : Nat} (C : KValCircuit 2 n 1 (basisPost 2 (by decide))) :
    ∃ D : BoolDAG n, D.WellFormed ∧
      (∀ x : Fin n → Bool, D.eval x = fin2ToBool (C.eval (boolVecToTuple x) 0)) ∧
      boolDAGNmCount D ≤ C.nmCost := by
  cases n with
  | zero =>
      let b := fin2ToBool (C.eval Fin.elim0 0)
      refine ⟨⟨[], 0, some b⟩, ⟨fun h => by simp at h, fun _ hi => by simp at hi⟩, ?_, ?_⟩
      · intro x
        have hx : boolVecToTuple x = Fin.elim0 := by funext i; exact Fin.elim0 i
        simp [BoolDAG.eval, b, hx]
      · simp [boolDAGNmCount]
  | succ m =>
      rcases compile_gateSeq_to_dag C.seq (by omega) (m + 1) (fun i => i.val) (fun i => i.isLt) with
        ⟨gs, wmap', hwmap', hwf, hcost, heval⟩
      refine ⟨⟨gs, wmap' (C.outputs 0), none⟩, ⟨fun _ => hwmap' (C.outputs 0), hwf⟩, ?_, ?_⟩
      · intro x
        simp only [BoolDAG.eval, KValCircuit.eval]
        let vals := (List.finRange (m + 1)).map x
        have hv : vals.length = m + 1 := by simp [vals]
        have hmatch : ∀ i : Fin (m + 1),
            vals.getD i.val false = fin2ToBool (boolVecToTuple x i) := by
          intro i
          simp only [vals, List.getD_eq_getElem?_getD, List.getElem?_map]
          have hi : i.val < (List.finRange (m + 1)).length := by
            simpa [List.length_finRange] using i.isLt
          rw [List.getElem?_eq_getElem hi, List.getElem_finRange]
          simp [boolVecToTuple]
        exact heval vals hv (boolVecToTuple x) hmatch (C.outputs 0)
      · simp [boolDAGNmCount, KValCircuit.nmCost, hcost]

/-- Minimum number of non-monotone `B2Op` gates in any well-formed
`Raz92SubmodularMeasureCore.BoolDAG n` computing `f : BoolFn n`. -/
noncomputable def boolDAGInvComplexity {n : Nat} (f : BoolFn n) : Nat :=
  sInf { c : Nat | ∃ D : BoolDAG n, D.WellFormed ∧ D.eval = f ∧ boolDAGNmCount D = c }

/-- Exact `k = 2` bridge: the minimum non-monotone `B2Op` gate count in a `BoolDAG n` equals
the multi-valued inversion complexity `invComplexity (basisPost 2 _) (singleSys (boolFnToKVal f))`. -/
theorem boolDAGInvComplexity_eq_invComplexity {n : Nat} (f : BoolFn n)
    (hR : Realizable (basisPost 2 (by decide)) (singleSys (boolFnToKVal f))) :
    boolDAGInvComplexity f =
      invComplexity (basisPost 2 (by decide)) (singleSys (boolFnToKVal f)) := by
  apply le_antisymm
  · rcases exists_optimal_circuit hR with ⟨C, hC, hcost⟩
    rcases kValCircuit_to_boolDAG C with ⟨D, hwf, heval, hnm⟩
    have hD : D.eval = f := by
      funext x
      rw [heval x, hC 0 (boolVecToTuple x)]
      simp [singleSys, boolFnToKVal]
    exact le_trans (Nat.sInf_le ⟨D, hwf, hD, rfl⟩) (hcost ▸ hnm)
  · rcases exists_optimal_circuit hR with ⟨C₀, hC₀, _⟩
    rcases kValCircuit_to_boolDAG C₀ with ⟨D₀, hwf₀, heval₀, _⟩
    have hD₀ : D₀.eval = f := by
      funext x
      rw [heval₀ x, hC₀ 0 (boolVecToTuple x)]
      simp [singleSys, boolFnToKVal]
    have hmem : ∃ D : BoolDAG n, D.WellFormed ∧ D.eval = f ∧
        boolDAGNmCount D = boolDAGInvComplexity f :=
      Nat.sInf_mem (s := { c | ∃ D : BoolDAG n, D.WellFormed ∧ D.eval = f ∧ boolDAGNmCount D = c })
        ⟨boolDAGNmCount D₀, D₀, hwf₀, hD₀, rfl⟩
    rcases hmem with ⟨D, hwf, hD, hcost⟩
    rcases boolDAG_to_kValCircuit D hwf with ⟨C, hC, hnm⟩
    rw [hD] at hC
    exact le_trans (invComplexity_le_of_circuit C hC) (hcost ▸ hnm)

end PNP.KM15MultiValuedCircuitCore
